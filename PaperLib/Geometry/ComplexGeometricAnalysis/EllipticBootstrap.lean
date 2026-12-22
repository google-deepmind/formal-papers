/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Geometry.ComplexGeometricAnalysis.LocalHolderSpaces

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Topology.MetricSpace.Holder

/-!
# Pure-Schauder Higher Regularity Bootstrap for Elliptic PDEs

This module proves interior `C^{2,α} → C^∞` elliptic regularity for linear and fully nonlinear
smooth second-order uniformly elliptic PDEs on open subsets of Euclidean space, using only
scaled interior Schauder estimates and difference quotients:

1. **Linear `C^{m,α}` Schauder bootstrap (`locallyContDiffHolderOn_add_two_of_linear_elliptic`)**:
   if `∑_{i,j} a_{ij} ∂_i ∂_j w = g` on an open set `Ω` with `a_{ij}, g ∈ C^{m,α}_loc(Ω)`
   and `a(x)` symmetric positive definite everywhere in `Ω`, then `w ∈ C^{2,α}_loc(Ω)` implies
   `w ∈ C^{m+2,α}_loc(Ω)`.
2. **Nonlinear smooth elliptic bootstrap (`contDiffOn_infty_of_nonlinear_elliptic`)**: if
   `u ∈ C^{2,α}_loc(Ω)` solves `G(x, D²u(x)) = f(x)` for smooth `G, f` whose Hessian
   linearization `∂_{M_{ij}} G(x, D²u(x))` is symmetric positive definite everywhere in `Ω`,
   then `u ∈ C^∞(Ω)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

/-! ### Part 1: Difference-quotient Schauder step -/

section DifferenceQuotientStep

private lemma norm_single_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 k

private lemma iteratedFDeriv_two_diffQuot {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (h : ℝ)
    (h1 : ContDiffAt ℝ 2 u (x + v)) (h2 : ContDiffAt ℝ 2 u x) :
    iteratedFDeriv ℝ 2 (fun z ↦ h⁻¹ * (u (z + v) - u z)) x =
      h⁻¹ • (iteratedFDeriv ℝ 2 u (x + v) - iteratedFDeriv ℝ 2 u x) := by
  have h1' : ContDiffAt ℝ 2 (fun z ↦ u (z + v)) x :=
    h1.comp x (contDiffAt_id.add contDiffAt_const)
  have h3 : iteratedFDeriv ℝ 2 (fun z ↦ u (z + v)) x = iteratedFDeriv ℝ 2 u (x + v) := by
    have htr := iteratedFDeriv_comp_add_left' (𝕜 := ℝ) (f := u) 2 v
    have hfun : (fun z ↦ u (z + v)) = fun z ↦ u (v + z) := funext fun z ↦ by rw [add_comm]
    rw [hfun, congrFun htr x, add_comm v x]
  have h12 : ContDiffAt ℝ 2 ((fun y ↦ u (y + v)) - u) x := h1'.sub h2
  have hsmul : (fun z ↦ h⁻¹ * (u (z + v) - u z)) =
      h⁻¹ • ((fun y ↦ u (y + v)) - u) := rfl
  rw [hsmul, iteratedFDeriv_const_smul_apply h12, iteratedFDeriv_sub_apply h1' h2, h3]

private lemma fderiv_fderiv_diffQuot_single {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} (h : ℝ)
    (h1 : ContDiffAt ℝ 2 u (x + v)) (h2 : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (u (z + v) - u z))) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      h⁻¹ * (fderiv ℝ (fderiv ℝ u) (x + v) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))) := by
  have h4 := iteratedFDeriv_two_diffQuot h h1 h2
  have h5 := congrArg (fun M ↦ M ![EuclideanSpace.single i (1 : ℝ),
    EuclideanSpace.single j (1 : ℝ)]) h4
  simpa only [smul_eq_mul, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, sub_apply] using h5

/-- **Core Schauder difference-quotient regularity gain**: if `u ∈ C^{2,α}` on
`ball x₀ (3 * r)` and the difference quotients `w h x = h⁻¹ * (u (x + h • e_k) - u x)`
satisfy uniformly elliptic equations with uniformly `α`-Hölder coefficients and right-hand
sides on `ball x₀ (2 * r)` for all small `h ≠ 0`, then `∂_k u` is `C^{2,α}` on
`ball x₀ r`. -/
private lemma differenceQuotient_step {n : ℕ} {α Ka Kg : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r r₀ lam Lam : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (k : Fin (n + 1)) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : LocallyContDiffHolderOn 2 α u (ball x₀ (3 * r)))
    {a : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hell : ∀ h, 0 < |h| → |h| < r₀ →
      UniformlyEllipticOn (ball x₀ (2 * r)) (a h) lam Lam)
    (ha : ∀ h, 0 < |h| → |h| < r₀ → ∀ i j,
      HolderOnWith Ka α (fun x ↦ a h x i j) (ball x₀ (2 * r)))
    (hg : ∀ h, 0 < |h| → |h| < r₀ → HolderOnWith Kg α (g h) (ball x₀ (2 * r)))
    (hpde : ∀ h, 0 < |h| → |h| < r₀ → ∀ x ∈ ball x₀ (2 * r),
      ∑ i, ∑ j, a h x i j * fderiv ℝ (fderiv ℝ (fun z ↦
          h⁻¹ * (u (z + h • EuclideanSpace.single k (1 : ℝ)) - u z))) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = g h x) :
    LocallyContDiffHolderOn 2 α
      (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))) (ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ek : E := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := norm_single_one k
  let w : ℝ → E → ℝ := fun h z ↦ h⁻¹ * (u (z + h • ek) - u z)
  have hcl_sub : closedBall x₀ (5 / 2 * r) ⊆ ball x₀ (3 * r) :=
    closedBall_subset_ball (by linarith)
  have hDu_cont : ContinuousOn (fderiv ℝ u) (closedBall x₀ (5 / 2 * r)) :=
    ((hu.1.of_le one_le_two).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcl_sub
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall x₀ (5 / 2 * r)).image_of_continuousOn
    hDu_cont.norm).bddAbove
  let Mu : ℝ≥0 := (max 0 M0).toNNReal
  have hDu_bd : ∀ z ∈ closedBall x₀ (5 / 2 * r), ‖fderiv ℝ u z‖ ≤ (Mu : ℝ) := by
    intro z hz
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM0 ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let r₁ : ℝ := min r₀ (r / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hr)
  -- Uniform `C⁰` bound `|w h x| ≤ Mu` on `ball x₀ (2 * r)` for `0 < |h| < r₁`.
  have hw_bd : ∀ h, 0 < |h| → |h| < r₁ → ∀ x ∈ ball x₀ (2 * r), |w h x| ≤ Mu := by
    intro h hh0 hhr x hx
    have hhr2 : |h| < r / 2 := lt_of_lt_of_le hhr (min_le_right _ _)
    have hseg : segment ℝ x (x + h • ek) ⊆ closedBall x₀ (5 / 2 * r) := fun z hz ↦ by
      rw [segment_eq_image] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_closedBall, dist_eq_norm]
      have heq : (1 - t) • x + t • (x + h • ek) - x₀ = (x - x₀) + (t * h) • ek := by
        module
      have hth : |t * h| ≤ |h| := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (abs_nonneg h) ht1
      rw [heq]
      calc ‖(x - x₀) + (t * h) • ek‖
          ≤ ‖x - x₀‖ + ‖(t * h) • ek‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + |t * h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
        _ ≤ 2 * r + |h| := add_le_add hx.le hth
        _ ≤ 5 / 2 * r := by linarith
    have hmvt := (convex_segment x (x + h • ek)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hu.1.contDiffAt (isOpen_ball.mem_nhds (hcl_sub (hseg hz)))).differentiableAt
        two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ hDu_bd z (hseg hz))
      (left_mem_segment ℝ x (x + h • ek)) (right_mem_segment ℝ x (x + h • ek))
    have hdiff_norm : ‖(x + h • ek) - x‖ = |h| := by
      simp [norm_smul, Real.norm_eq_abs, hek_norm]
    rw [hdiff_norm] at hmvt
    have hh_ne : h ≠ 0 := abs_pos.1 hh0
    change |h⁻¹ * (u (x + h • ek) - u x)| ≤ Mu
    rw [abs_mul, abs_inv]
    calc |h|⁻¹ * |u (x + h • ek) - u x|
        ≤ |h|⁻¹ * ((Mu : ℝ) * |h|) := by
          gcongr
          simpa [Real.norm_eq_abs] using hmvt
      _ = Mu := by field_simp [abs_ne_zero.2 hh_ne]
  -- Scaled interior Schauder estimate yields a uniform `C^{2,α}` bound on `closedBall x₀ r`.
  let M_a : ℝ≥0 := Ka * r.toNNReal ^ (α : ℝ)
  obtain ⟨C, -, hSchauder⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 lam Lam M_a
  let H : ℝ≥0 := (C * (r ^ (-(2 + (α : ℝ))) * Mu + Kg)).toNNReal
  have hw_hol : ∀ h, 0 < |h| → |h| < r₁ →
      HolderOnWith H α (fderiv ℝ (fderiv ℝ (w h))) (ball x₀ r) := by
    intro h hh0 hhr
    have hhr0 : |h| < r₀ := lt_of_lt_of_le hhr (min_le_left _ _)
    have hhr2 : |h| < r / 2 := lt_of_lt_of_le hhr (min_le_right _ _)
    have hshift : MapsTo (fun z : E ↦ z + h • ek) (ball x₀ (2 * r)) (ball x₀ (3 * r)) :=
      fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z + h • ek - x₀‖ = ‖(z - x₀) + h • ek‖ := by abel_nf
          _ ≤ ‖z - x₀‖ + ‖h • ek‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
          _ < 3 * r := by linarith
    have hw_c2 : ContDiffOn ℝ 2 (w h) (ball x₀ (2 * r)) :=
      contDiffOn_const.mul
        ((hu.1.comp (contDiffOn_id.add contDiffOn_const) hshift).sub
          (hu.1.mono (ball_subset_ball (by linarith))))
    have hM_le : (Ka : ℝ) * r ^ (α : ℝ) ≤ (M_a : ℝ) := by
      simp [M_a, Real.coe_toNNReal _ hr.le]
    have hKg_w : HolderOnWith Kg α
        (fun x ↦ ∑ i, ∑ j, a h x i j • fderiv ℝ (fderiv ℝ (w h)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) +
          fderiv ℝ (w h) x 0 + 0 * w h x)
        (ball x₀ (2 * r)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      simp only [map_zero, zero_mul, add_zero, smul_eq_mul]
      rw [hpde h hh0 hhr0 x hx, hpde h hh0 hhr0 y hy]
      exact (hg h hh0 hhr0).dist_le hx hy
    have hres := hSchauder (b := 0) (c := 0) (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0)
      hr (hell h hh0 hhr0) (ha h hh0 hhr0) hM_le
      (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (by simp) (by simp)
      (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (by simp) (by simp)
      hw_c2 (hw_bd h hh0 hhr) hKg_w
    exact (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two.2 hres).mono ball_subset_closedBall
  -- Pass to `h → 0` (`h ≠ 0`) in `fderiv ℝ (w h) → fderiv ℝ (∂_k u)`.
  let l : Filter ℝ := 𝓝[≠] (0 : ℝ)
  have hl_ev : ∀ᶠ h in l, 0 < |h| ∧ |h| < r₁ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₁)] with h hh0 hhr
    exact ⟨abs_pos.2 hh0, by simpa [Real.dist_eq] using hhr⟩
  have hdk_diff : DifferentiableOn ℝ (fun x ↦ fderiv ℝ u x ek) (ball x₀ r) := by
    have hDu_c1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball x₀ (3 * r)) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1 hu.1).2.2
    exact ((ContinuousLinearMap.apply ℝ ℝ ek).contDiff.comp_contDiffOn hDu_c1).differentiableOn
      one_ne_zero |>.mono (ball_subset_ball (by linarith))
  have hgw_diff : ∀ᶠ h in l, DifferentiableOn ℝ (fderiv ℝ (w h)) (ball x₀ r) := by
    filter_upwards [hl_ev] with h ⟨_, hhr⟩
    have hhr2 : |h| < r / 2 := lt_of_lt_of_le hhr (min_le_right _ _)
    have hshift : MapsTo (fun z : E ↦ z + h • ek) (ball x₀ r) (ball x₀ (3 * r)) :=
      fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z + h • ek - x₀‖ = ‖(z - x₀) + h • ek‖ := by abel_nf
          _ ≤ ‖z - x₀‖ + ‖h • ek‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
          _ < 3 * r := by linarith
    have hw_c2 : ContDiffOn ℝ 2 (w h) (ball x₀ r) :=
      contDiffOn_const.mul
        ((hu.1.comp (contDiffOn_id.add contDiffOn_const) hshift).sub
          (hu.1.mono (ball_subset_ball (by linarith))))
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1
      hw_c2).2.2.differentiableOn one_ne_zero
  have hgw_hol : ∀ᶠ h in l, HolderOnWith H α (fderiv ℝ (fderiv ℝ (w h))) (ball x₀ r) :=
    hl_ev.mono fun h ⟨hh0, hhr⟩ ↦ hw_hol h hh0 hhr
  have hgw_unif : TendstoLocallyUniformlyOn (fun h ↦ fderiv ℝ (w h))
      (fderiv ℝ (fun x ↦ fderiv ℝ u x ek)) l (ball x₀ r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ (2 * r)) := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball x₀ (3 * r)) :=
        ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1 hu.1).2.2
      exact (h1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball (by linarith))
    have huc := (isCompact_closedBall x₀ (2 * r)).uniformContinuousOn_of_continuous hD2_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    let δ' : ℝ := min r₁ δ
    have hδ' : 0 < δ' := lt_min hr₁ hδ
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ')] with h hh0 hhd
    intro x hxK
    have hx_r : x ∈ ball x₀ r := hK hxK
    have hh_abs : |h| < δ' := by simpa [Real.dist_eq] using hhd
    have hh_r2 : |h| < r / 2 :=
      lt_of_lt_of_le hh_abs ((min_le_left _ _).trans (min_le_right _ _))
    have hh_δ : |h| < δ := lt_of_lt_of_le hh_abs (min_le_right _ _)
    have hseg : segment ℝ x (x + h • ek) ⊆ closedBall x₀ (2 * r) := fun z hz ↦ by
      rw [segment_eq_image] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      rw [mem_ball, dist_eq_norm] at hx_r
      rw [mem_closedBall, dist_eq_norm]
      have heq : (1 - t) • x + t • (x + h • ek) - x₀ = (x - x₀) + (t * h) • ek := by
        module
      have hth : |t * h| ≤ |h| := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (abs_nonneg h) ht1
      rw [heq]
      calc ‖(x - x₀) + (t * h) • ek‖
          ≤ ‖x - x₀‖ + ‖(t * h) • ek‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + |t * h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
        _ ≤ r + |h| := add_le_add hx_r.le hth
        _ ≤ 2 * r := by linarith
    have hfw : fderiv ℝ (w h) x = h⁻¹ • (fderiv ℝ u (x + h • ek) - fderiv ℝ u x) := by
      have h1 : HasFDerivAt (fun y ↦ u (y + h • ek)) (fderiv ℝ u (x + h • ek)) x := by
        have hd := ((hu.1.contDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by linarith)
            (hseg (right_mem_segment _ _ _))))).differentiableAt two_ne_zero).hasFDerivAt
        simpa [Function.comp_def] using hd.comp x ((hasFDerivAt_id x).add_const (h • ek))
      have h2 : HasFDerivAt u (fderiv ℝ u x) x :=
        ((hu.1.contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by linarith) hx_r))).differentiableAt two_ne_zero).hasFDerivAt
      exact ((h1.sub h2).const_smul h⁻¹).fderiv
    have hfk : fderiv ℝ (fun y ↦ fderiv ℝ u y ek) x = fderiv ℝ (fderiv ℝ u) x ek := by
      have hDu_at : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
        ((((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1 hu.1).2.2.contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx_r))).differentiableAt
          one_ne_zero).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ek).hasFDerivAt.comp x hDu_at).fderiv
      ext v
      have hsymm : IsSymmSndFDerivAt ℝ u x :=
        (hu.1.contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by linarith) hx_r))).isSymmSndFDerivAt
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
      exact (congrArg (fun L ↦ L v) hcomp).trans (hsymm v ek)
    let ψ : E → (E →L[ℝ] ℝ) :=
      fun z ↦ fderiv ℝ u z - fderiv ℝ (fderiv ℝ u) x (z - x)
    have hψ_deriv : ∀ z ∈ segment ℝ x (x + h • ek),
        HasFDerivWithinAt ψ (fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
          (segment ℝ x (x + h • ek)) z := fun z hz ↦ by
      have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
        ((((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1 hu.1).2.2.contDiffAt
          (isOpen_ball.mem_nhds
            (closedBall_subset_ball (by linarith) (hseg hz)))).differentiableAt
          one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) x (y - x))
          (fderiv ℝ (fderiv ℝ u) x) z := by
        simpa [Function.comp_def] using
          (fderiv ℝ (fderiv ℝ u) x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
      exact (h1.sub h2).hasFDerivWithinAt
    have hψ_bd : ∀ z ∈ segment ℝ x (x + h • ek),
        ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ ε / 2 := by
      intro z hz
      have hzx : dist z x < δ := by
        have hle := segment_subset_closedBall_left x (x + h • ek) hz
        rw [mem_closedBall, dist_self_add_right, norm_smul, Real.norm_eq_abs,
          hek_norm, mul_one] at hle
        exact lt_of_le_of_lt hle hh_δ
      rw [← dist_eq_norm]
      exact (hδ_uc z (hseg hz) x (hseg (left_mem_segment _ _ _)) hzx).le
    have hmvt := (convex_segment x (x + h • ek)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hψ_deriv hψ_bd (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have hψ_sub : ψ (x + h • ek) - ψ x =
        (fderiv ℝ u (x + h • ek) - fderiv ℝ u x) - h • fderiv ℝ (fderiv ℝ u) x ek := by
      simp [ψ, map_smul]
      abel
    have hdiff_norm : ‖(x + h • ek) - x‖ = |h| := by
      simp [norm_smul, Real.norm_eq_abs, hek_norm]
    rw [hψ_sub, hdiff_norm] at hmvt
    rw [dist_comm, dist_eq_norm, hfw, hfk]
    have hrew : h⁻¹ • (fderiv ℝ u (x + h • ek) - fderiv ℝ u x) -
        fderiv ℝ (fderiv ℝ u) x ek =
        h⁻¹ • ((fderiv ℝ u (x + h • ek) - fderiv ℝ u x) -
          h • fderiv ℝ (fderiv ℝ u) x ek) := by
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hh0, one_smul]
    rw [hrew, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |h|⁻¹ * ‖(fderiv ℝ u (x + h • ek) - fderiv ℝ u x) -
            h • fderiv ℝ (fderiv ℝ u) x ek‖
        ≤ |h|⁻¹ * ((ε / 2) * |h|) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg h))
      _ = ε / 2 := by field_simp [abs_ne_zero.2 hh0]
      _ < ε := half_lt_self hε
  obtain ⟨hc2, hhol2⟩ :=
    contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn
      hα isOpen_ball hgw_diff hdk_diff hgw_unif hgw_hol
  exact ⟨hc2, fun S hS _ ↦
    ⟨H, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two.1 hhol2).mono hS⟩⟩

end DifferenceQuotientStep

/-! ### Part 2: Linear `C^{m,α}` Schauder bootstrap -/

section LinearBootstrap

/-- Symmetry of third partial derivatives for `C³` functions on an open subset of Euclidean
space. -/
private lemma fderiv_fderiv_coord_comm {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 3 w Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i j k : Fin d) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single k (1 : ℝ)))) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single k (1 : ℝ)) := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  let ek := EuclideanSpace.single k (1 : ℝ)
  have hDw_c2 : ContDiffOn ℝ 2 (fderiv ℝ w) Ω :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) hΩ).1 hw).2.2
  have hD2w_c1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ w)) Ω :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).1 hDw_c2).2.2
  have h1 : ∀ y ∈ Ω, fderiv ℝ (fun z ↦ fderiv ℝ w z ek) y ej =
      fderiv ℝ (fderiv ℝ w) y ek ej := fun y hy ↦ by
    have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) y :=
      ((hDw_c2.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
    have hc := ((ContinuousLinearMap.apply ℝ ℝ ek).hasFDerivAt.comp y hd).fderiv
    have hsymm : IsSymmSndFDerivAt ℝ w y :=
      ((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
        (hΩ.mem_nhds hy)).isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField])
    exact (congrArg (fun L ↦ L ej) hc).trans (hsymm ej ek)
  have hL : fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y ek)) x ei ej =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x ei ek ej := by
    have hdk_c2 : ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ w y ek) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ ek).contDiff.comp_contDiffOn hDw_c2
    have hdk_d : HasFDerivAt (fderiv ℝ (fun y ↦ fderiv ℝ w y ek))
        (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y ek)) x) x :=
      ((((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).1 hdk_c2).2.2.contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hL1 : fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y ek)) x ei ej =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ w z ek) y ej) x ei := by
      have hc := ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hdk_d).fderiv
      exact congrArg (fun L ↦ L ei) hc.symm
    have hL2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ w z ek) y ej) x =
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y ek ej) x :=
      Filter.EventuallyEq.fderiv_eq
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ.mem_nhds hx, h1⟩)
    have hD2_d : HasFDerivAt (fderiv ℝ (fderiv ℝ w))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x) x :=
      ((hD2w_c1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    let ev_kj := (ContinuousLinearMap.apply ℝ ℝ ej).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ek)
    have hL3 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y ek ej) x ei =
        fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x ei ek ej := by
      have hc := (ev_kj.hasFDerivAt.comp x hD2_d).fderiv
      exact congrArg (fun L ↦ L ei) hc
    rw [hL1, hL2, hL3]
  have hR : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y ei ej) x ek =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x ek ei ej := by
    have hD2_d : HasFDerivAt (fderiv ℝ (fderiv ℝ w))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x) x :=
      ((hD2w_c1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    let ev_ij := (ContinuousLinearMap.apply ℝ ℝ ej).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ei)
    have hc := (ev_ij.hasFDerivAt.comp x hD2_d).fderiv
    exact congrArg (fun L ↦ L ek) hc
  have hsymm3 : IsSymmSndFDerivAt ℝ (fderiv ℝ w) x :=
    (hDw_c2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hL, hR]
  exact congrArg (fun L ↦ L ej) (hsymm3 ei ek)

/-- One-step Schauder regularity gain for linear elliptic equations with `C^{1,α}` coefficients. -/
private lemma linear_one_step {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {g w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ∀ i j, LocallyContDiffHolderOn 1 α (fun x ↦ a x i j) Ω)
    (hg : LocallyContDiffHolderOn 1 α g Ω)
    (hpos : ∀ x ∈ Ω, (a x).PosDef)
    (hw : LocallyContDiffHolderOn 2 α w Ω)
    (hpde : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = g x)
    (k : Fin (n + 1)) :
    LocallyContDiffHolderOn 2 α
      (fun x ↦ fderiv ℝ w x (EuclideanSpace.single k (1 : ℝ))) Ω := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ek : E := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := norm_single_one k
  refine LocallyContDiffHolderOn.of_locally fun x₀ hx₀ ↦ ?_
  obtain ⟨R, hR, hclR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcl3 : closedBall x₀ (3 * r) ⊆ Ω :=
    (closedBall_subset_closedBall (by simp only [r]; linarith)).trans hclR
  have hb3 : ball x₀ (3 * r) ⊆ Ω := ball_subset_closedBall.trans hcl3
  have ha_cont : ContinuousOn a (closedBall x₀ (3 * r)) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha i j).1.continuousOn.mono hcl3
  obtain ⟨lam, Lam, hell3⟩ :=
    exists_uniformlyEllipticOn_of_isCompact_of_posDef
      (isCompact_closedBall x₀ (3 * r)) ha_cont (fun y hy ↦ hpos y (hcl3 hy))
  -- Uniform Hölder bounds on `a`, `∂_k a`, `∂_k g`, and `D²w` on `closedBall x₀ (3 * r)`.
  have hex_a : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ K : ℝ≥0,
      HolderOnWith K α (fun y ↦ a y p.1 p.2) (closedBall x₀ (3 * r)) := fun ⟨i, j⟩ ↦
    ((locallyContDiffHolderOn_zero_iff.1 ((ha i j).of_succ hα1.le hΩ)).2
      (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _))
  choose Ka_fn hKa_fn using hex_a
  let Ka : ℝ≥0 := Finset.univ.sup Ka_fn
  have hKa_all : ∀ i j, HolderOnWith Ka α (fun y ↦ a y i j) (closedBall x₀ (3 * r)) :=
    fun i j ↦ (hKa_fn (i, j)).mono_const (Finset.le_sup (Finset.mem_univ (i, j)))
  have hex_da : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ K : ℝ≥0,
      HolderOnWith K α (fun y ↦ fderiv ℝ (fun z ↦ a z p.1 p.2) y ek)
        (closedBall x₀ (3 * r)) := fun ⟨i, j⟩ ↦
    (locallyContDiffHolderOn_zero_iff.1
      (((locallyContDiffHolderOn_succ_iff_coord hΩ).1 (ha i j)).2 k)).2
      (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _)
  choose Kda_fn hKda_fn using hex_da
  let Kda : ℝ≥0 := Finset.univ.sup Kda_fn
  have hKda_all : ∀ i j,
      HolderOnWith Kda α (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y ek) (ball x₀ (3 * r)) :=
    fun i j ↦ ((hKda_fn (i, j)).mono_const
      (Finset.le_sup (Finset.mem_univ (i, j)))).mono ball_subset_closedBall
  obtain ⟨Kdg, hKdg⟩ := (locallyContDiffHolderOn_zero_iff.1
    (((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hg).2 k)).2
    (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _)
  obtain ⟨Kw, hKw⟩ := hw.2 (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _)
  -- Sup bounds on `∂_k a` and `D²w` on `closedBall x₀ (3 * r)`.
  have hda_bd_ex : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ M : ℝ≥0,
      ∀ y ∈ closedBall x₀ (3 * r),
        |fderiv ℝ (fun z ↦ a z p.1 p.2) y ek| ≤ M := fun ⟨i, j⟩ ↦ by
    have hc : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y ek)
        (closedBall x₀ (3 * r)) :=
      ((((locallyContDiffHolderOn_succ_iff_coord hΩ).1 (ha i j)).2 k).1.continuousOn).mono hcl3
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall x₀ (3 * r)).image_of_continuousOn hc.norm).bddAbove
    refine ⟨(max 0 M).toNNReal, fun y hy ↦ ?_⟩
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    have hyM : |fderiv ℝ (fun z ↦ a z i j) y ek| ≤ M := by
      simpa [Real.norm_eq_abs] using hM ⟨y, hy, rfl⟩
    exact hyM.trans (le_max_right _ _)
  choose Mda_fn hMda_fn using hda_bd_ex
  let Mda : ℝ≥0 := Finset.univ.sup Mda_fn
  have hD2w_cont : ContinuousOn (iteratedFDeriv ℝ 2 w) (closedBall x₀ (3 * r)) :=
    ((hw.1.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn).congr fun z hz ↦
      (iteratedFDerivWithin_of_isOpen 2 hΩ hz).symm).mono hcl3
  obtain ⟨Mw0, hMw0⟩ := ((isCompact_closedBall x₀ (3 * r)).image_of_continuousOn
    hD2w_cont.norm).bddAbove
  let Mw : ℝ≥0 := (max 0 Mw0).toNNReal
  have hMw_le : ∀ y ∈ closedBall x₀ (3 * r), ‖iteratedFDeriv ℝ 2 w y‖ ≤ (Mw : ℝ) :=
    fun y hy ↦ by
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hMw0 ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  let Kg : ℝ≥0 := Kdg + (n + 1 : ℝ≥0) * (n + 1 : ℝ≥0) * (Mda * Kw + Mw * Kda)
  let a_h : ℝ → E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun h x ↦ a (x + h • ek)
  let g_h : ℝ → E → ℝ := fun h x ↦
    h⁻¹ * (g (x + h • ek) - g x) -
      ∑ i, ∑ j, h⁻¹ * (a (x + h • ek) i j - a x i j) *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))
  have hshift : ∀ h, |h| < r → MapsTo (fun z : E ↦ z + h • ek)
      (ball x₀ (2 * r)) (closedBall x₀ (3 * r)) := fun h hhr z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z + h • ek - x₀‖ = ‖(z - x₀) + h • ek‖ := by abel_nf
      _ ≤ ‖z - x₀‖ + ‖h • ek‖ := norm_add_le _ _
      _ = ‖z - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
      _ ≤ 3 * r := by linarith
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, (ball_subset_ball (by linarith)).trans hb3,
    differenceQuotient_step (n := n) (lam := lam) (Lam := Lam) hα hα1 hr hr k (hw.mono hb3)
      (a := a_h) (g := g_h) (Ka := Ka) (Kg := Kg) ?_ ?_ ?_ ?_⟩
  · intro h _ hhr
    rw [TauCeti.PDE.uniformlyEllipticOn_iff] at hell3 ⊢
    exact ⟨hell3.1, hell3.2.1, fun x hx ↦ hell3.2.2 (hshift h hhr hx)⟩
  · intro h _ hhr i j
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd : dist (x + h • ek) (y + h • ek) = dist x y := by simp [dist_eq_norm]
    simpa [a_h, hd] using (hKa_all i j).dist_le (hshift h hhr hx) (hshift h hhr hy)
  · intro h hh0 hhr
    have hh_ne : h ≠ 0 := abs_pos.1 hh0
    have hdg_h : HolderOnWith Kdg α
        (fun x ↦ h⁻¹ * (g (x + h • ek) - g x)) (ball x₀ (2 * r)) :=
      holderOnWith_diffQuot_of_holderOnWith_fderiv hh_ne hhr k (hg.1.mono hb3)
        (hKdg.mono ball_subset_closedBall)
    have hterm : ∀ i j : Fin (n + 1),
        HolderOnWith (Mda * Kw + Mw * Kda) α
          (fun x ↦ h⁻¹ * (a (x + h • ek) i j - a x i j) *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ)))
          (ball x₀ (2 * r)) := fun i j ↦ by
      have hda_hol : HolderOnWith Kda α
          (fun x ↦ h⁻¹ * (a (x + h • ek) i j - a x i j)) (ball x₀ (2 * r)) :=
        holderOnWith_diffQuot_of_holderOnWith_fderiv hh_ne hhr k ((ha i j).1.mono hb3)
          (hKda_all i j)
      have hda_norm : ∀ x ∈ ball x₀ (2 * r),
          ‖h⁻¹ * (a (x + h • ek) i j - a x i j)‖ ≤ Mda := fun x hx ↦ by
        let η : ℝ → ℝ := fun s ↦ a (x + (s * h) • ek) i j
        have hmem : ∀ s ∈ Icc (0 : ℝ) 1,
            x + (s * h) • ek ∈ closedBall x₀ (3 * r) := fun s hs ↦ by
          rw [mem_ball, dist_eq_norm] at hx
          rw [mem_closedBall, dist_eq_norm]
          have hsh : |s * h| ≤ |h| := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (abs_nonneg h) hs.2
          calc ‖x + (s * h) • ek - x₀‖ = ‖(x - x₀) + (s * h) • ek‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖(s * h) • ek‖ := norm_add_le _ _
            _ = ‖x - x₀‖ + |s * h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
            _ ≤ 3 * r := by linarith
        have hder : ∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt η (h * fderiv ℝ (fun z ↦ a z i j) (x + (s * h) • ek) ek)
              (Icc (0 : ℝ) 1) s := fun s hs ↦ by
          have hline : HasDerivAt (fun t : ℝ ↦ x + (t * h) • ek) (h • ek) s := by
            have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
              simpa using (hasDerivAt_id s).mul_const h
            simpa using (h1.smul_const ek).const_add x
          have hfa := (((ha i j).1.contDiffAt (hΩ.mem_nhds (hcl3 (hmem s hs)))).differentiableAt
            one_ne_zero).hasFDerivAt.comp_hasDerivAt s hline
          simpa [η, Function.comp_def, map_smul, smul_eq_mul] using
            hfa.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
            ‖h * fderiv ℝ (fun z ↦ a z i j) (x + (s * h) • ek) ek‖ ≤
              |h| * (Mda : ℝ) := fun s hs ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
          exact (hMda_fn (i, j) _ (hmem s hs)).trans
            (by exact_mod_cast Finset.le_sup (f := Mda_fn) (Finset.mem_univ (i, j)))
        have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        have hη : η 1 - η 0 = a (x + h • ek) i j - a x i j := by simp [η]
        rw [hη, sub_zero, norm_one, mul_one] at hmvt
        rw [norm_mul, norm_inv, Real.norm_eq_abs]
        calc |h|⁻¹ * ‖a (x + h • ek) i j - a x i j‖
            ≤ |h|⁻¹ * (|h| * (Mda : ℝ)) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg h))
          _ = Mda := inv_mul_cancel_left₀ (abs_ne_zero.2 hh_ne) _
      have hw_ij_hol : HolderOnWith Kw α
          (fun x ↦ fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))) (ball x₀ (2 * r)) := by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        have h2 := holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two.2 hKw
        have hle := h2.dist_le (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
          (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
        rw [dist_eq_norm] at hle ⊢
        calc ‖fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖
            = ‖(fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := rfl
          _ ≤ ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ *
                ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (Kw : ℝ) * dist x y ^ (α : ℝ) := by
              simpa [norm_single_one i, norm_single_one j] using hle
      have hw_ij_norm : ∀ x ∈ ball x₀ (2 * r),
          ‖fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))‖ ≤ Mw := fun x hx ↦ by
        have h1 : ‖fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))‖ =
            ‖iteratedFDeriv ℝ 2 w x ![EuclideanSpace.single i (1 : ℝ),
              EuclideanSpace.single j (1 : ℝ)]‖ := by
          rw [iteratedFDeriv_two_apply]
          simp
        rw [h1]
        calc ‖iteratedFDeriv ℝ 2 w x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
            ≤ ‖iteratedFDeriv ℝ 2 w x‖ *
                ∏ m : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
                  EuclideanSpace.single j (1 : ℝ)] : Fin 2 → E) m‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 w x‖ := by
              rw [Fin.prod_univ_two]
              simp [norm_single_one i, norm_single_one j]
          _ ≤ Mw := hMw_le x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
      have hmul :=
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂
          hda_hol hw_ij_hol hda_norm hw_ij_norm
      refine hmul.mono_const ?_
      exact mul_le_of_le_one_left zero_le ContinuousLinearMap.opNNNorm_lsmul_le
    have hsum_hol : HolderOnWith ((n + 1 : ℝ≥0) * (n + 1 : ℝ≥0) * (Mda * Kw + Mw * Kda)) α
        (fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          h⁻¹ * (a (x + h • ek) i j - a x i j) *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ))) (ball x₀ (2 * r)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin (n + 1), (∑ j : Fin (n + 1), _ - ∑ j : Fin (n + 1), _)‖
          ≤ ∑ i : Fin (n + 1), ‖∑ j : Fin (n + 1),
              (h⁻¹ * (a (x + h • ek) i j - a x i j) *
                  fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1) -
                h⁻¹ * (a (y + h • ek) i j - a y i j) *
                  fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (((Mda * Kw + Mw * Kda : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)
            simpa only [← dist_eq_norm] using (hterm i j).dist_le hx hy
        _ = (((n + 1 : ℝ≥0) * (n + 1 : ℝ≥0) * (Mda * Kw + Mw * Kda) : ℝ≥0) : ℝ) *
              dist x y ^ (α : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    exact hdg_h.sub hsum_hol
  · intro h hh0 hhr x hx
    have hx_cl : x ∈ closedBall x₀ (3 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hx_h_cl : x + h • ek ∈ closedBall x₀ (3 * r) := hshift h hhr hx
    have hD2_w : ∀ i j : Fin (n + 1),
        fderiv ℝ (fderiv ℝ
            (fun z ↦ h⁻¹ * (w (z + h • EuclideanSpace.single k (1 : ℝ)) - w z))) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
          h⁻¹ * (fderiv ℝ (fderiv ℝ w) (x + h • ek) (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ)) -
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ))) := fun i j ↦
      fderiv_fderiv_diffQuot_single h
        (hw.1.contDiffAt (hΩ.mem_nhds (hcl3 hx_h_cl)))
        (hw.1.contDiffAt (hΩ.mem_nhds (hcl3 hx_cl))) i j
    simp_rw [hD2_w]
    have h1 := hpde (x + h • ek) (hcl3 hx_h_cl)
    have h2 := hpde x (hcl3 hx_cl)
    dsimp only [a_h, g_h]
    rw [← h1, ← h2, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Linear `C^{m,α}` Schauder bootstrap**: if `∑_{i,j} a_{ij} ∂_i ∂_j w = g` on an open
set `Ω` with `a_{ij}, g ∈ C^{m,α}_loc(Ω)` and `a(x)` symmetric positive definite everywhere
in `Ω`, then `w ∈ C^{2,α}_loc(Ω)` implies `w ∈ C^{m+2,α}_loc(Ω)`. -/
theorem locallyContDiffHolderOn_add_two_of_linear_elliptic {n m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {g w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ∀ i j, LocallyContDiffHolderOn m α (fun x ↦ a x i j) Ω)
    (hg : LocallyContDiffHolderOn m α g Ω)
    (hpos : ∀ x ∈ Ω, (a x).PosDef)
    (hw : LocallyContDiffHolderOn 2 α w Ω)
    (hpde : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = g x) :
    LocallyContDiffHolderOn (m + 2) α w Ω := by
  induction m generalizing g w with
  | zero => exact hw
  | succ m ih =>
    have ha_m : ∀ i j, LocallyContDiffHolderOn m α (fun x ↦ a x i j) Ω :=
      fun i j ↦ (ha i j).of_succ hα1.le hΩ
    have hg_m : LocallyContDiffHolderOn m α g Ω := hg.of_succ hα1.le hΩ
    have hw_m2 : LocallyContDiffHolderOn (m + 2) α w Ω := ih ha_m hg_m hw hpde
    have ha_1 : ∀ i j, LocallyContDiffHolderOn 1 α (fun x ↦ a x i j) Ω :=
      fun i j ↦ (ha i j).of_le hα1.le (Nat.succ_le_succ (Nat.zero_le m)) hΩ
    have hg_1 : LocallyContDiffHolderOn 1 α g Ω :=
      hg.of_le hα1.le (Nat.succ_le_succ (Nat.zero_le m)) hΩ
    have hdk_2 : ∀ k : Fin (n + 1), LocallyContDiffHolderOn 2 α
        (fun x ↦ fderiv ℝ w x (EuclideanSpace.single k (1 : ℝ))) Ω :=
      fun k ↦ linear_one_step hα hα1 hΩ ha_1 hg_1 hpos hw hpde k
    have hw_3 : LocallyContDiffHolderOn 3 α w Ω :=
      (locallyContDiffHolderOn_succ_iff_coord hΩ).2
        ⟨hw.1.differentiableOn two_ne_zero, hdk_2⟩
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, locallyContDiffHolderOn_succ_iff_coord hΩ]
    refine ⟨hw.1.differentiableOn two_ne_zero, fun k ↦ ?_⟩
    let ek := EuclideanSpace.single k (1 : ℝ)
    let rhs_k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      fderiv ℝ g x ek - ∑ i, ∑ j,
        fderiv ℝ (fun z ↦ a z i j) x ek *
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))
    have hdg_m : LocallyContDiffHolderOn m α (fun x ↦ fderiv ℝ g x ek) Ω :=
      ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hg).2 k
    have hda_m : ∀ i j, LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ (fun z ↦ a z i j) x ek) Ω := fun i j ↦
      ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 (ha i j)).2 k
    have hD2w_m : ∀ i j, LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))) Ω := fun i j ↦ by
      have h1 : LocallyContDiffHolderOn (m + 1) α (fderiv ℝ w) Ω :=
        ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hw_m2).2
      have h2 : LocallyContDiffHolderOn m α (fderiv ℝ (fderiv ℝ w)) Ω :=
        ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 h1).2
      exact h2.clm_comp hΩ
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))))
    have hrhs_m : LocallyContDiffHolderOn m α rhs_k Ω :=
      hdg_m.sub hΩ (LocallyContDiffHolderOn.sum hΩ fun i _ ↦
        LocallyContDiffHolderOn.sum hΩ fun j _ ↦
          (hda_m i j).mul hα1.le hΩ (hD2w_m i j))
    refine ih ha_m hrhs_m (hdk_2 k) fun x hx ↦ ?_
    have hdiff_lhs : HasFDerivAt
        (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
        (∑ i, ∑ j,
          (a x i j • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) x +
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ)) • fderiv ℝ (fun y ↦ a y i j) x)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasFDerivAt (fun y ↦ a y i j) (fderiv ℝ (fun y ↦ a y i j) x) x :=
        (((ha_1 i j).1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt
          (fun y ↦ fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)))
          (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))) x) x := by
        have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ w)) Ω :=
          ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).1
            (((contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) hΩ).1 hw_3.1).2.2)).2.2
        have hcomp := (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single i (1 : ℝ)))).contDiff.comp_contDiffOn
          hc1).contDiffAt (hΩ.mem_nhds hx)
        exact (hcomp.differentiableAt one_ne_zero).hasFDerivAt
      exact h1.fun_mul h2
    have hfd_eq : fderiv ℝ (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) x ek =
        fderiv ℝ g x ek :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L ek)
        (Filter.EventuallyEq.fderiv_eq
          (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ.mem_nhds hx, hpde⟩))
    rw [hdiff_lhs.fderiv] at hfd_eq
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib] at hfd_eq
    dsimp only [rhs_k]
    rw [← hfd_eq]
    have hcomm : ∀ i j : Fin (n + 1),
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y ek)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))) x ek :=
      fun i j ↦ fderiv_fderiv_coord_comm hΩ hw_3.1 hx i j k
    have hcomm_sum : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y ek)) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) x ek :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcomm i j]
    rw [hcomm_sum]
    have hswap : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ a y i j) x ek =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          fderiv ℝ (fun y ↦ a y i j) x ek *
            fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hswap]
    ring

end LinearBootstrap

/-! ### Part 3: Nonlinear smooth uniformly elliptic bootstrap (`C^{2,α} → C^∞`) -/

section NonlinearBootstrap

/-- The Hessian coordinate matrix `H_u(x)_{ij} = ∂_i ∂_j u(x)` of a real function on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def hessMat {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin d → ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem hessMat_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    hessMat u x i j = fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
  rfl

/-- Standard basis element `E_{ij}` of `Fin d → Fin d → ℝ`. -/
private def matBasis {d : ℕ} (i j : Fin d) : Fin d → Fin d → ℝ :=
  Pi.single i (Pi.single j (1 : ℝ))

private lemma mat_eq_sum_matBasis {d : ℕ} (M : Fin d → Fin d → ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • matBasis i j := by
  ext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matBasis]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [Pi.single_eq_of_ne hjb.symm]
    · simp
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Pi.single_eq_of_ne hia.symm]
  · simp

/-- Coordinate expansion of a continuous linear functional on `E × (Fin d → Fin d → ℝ)`. -/
private lemma clm_prod_mat_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) × (Fin d → Fin d → ℝ) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (M : Fin d → Fin d → ℝ) :
    L (v, M) = L (v, 0) + ∑ i : Fin d, ∑ j : Fin d, L (0, matBasis i j) * M i j := by
  have hsplit : (v, M) = (v, (0 : Fin d → Fin d → ℝ)) + (0, M) := by ext <;> simp
  rw [hsplit, map_add]
  congr 1
  have hM : ((0 : EuclideanSpace ℝ (Fin d)), M) =
      ∑ i : Fin d, ∑ j : Fin d, M i j • ((0 : EuclideanSpace ℝ (Fin d)), matBasis i j) := by
    conv_lhs => rw [mat_eq_sum_matBasis M]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply]
  rw [hM, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- `hessMat u` is locally `C^{m,α}` whenever `u` is locally `C^{m+2,α}`. -/
private lemma locallyContDiffHolderOn_hessMat {d m : ℕ} {α : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hu : LocallyContDiffHolderOn (m + 2) α u Ω) :
    LocallyContDiffHolderOn m α (hessMat u) Ω := by
  have h1 : LocallyContDiffHolderOn (m + 1) α (fderiv ℝ u) Ω :=
    ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hu).2
  have h2 : LocallyContDiffHolderOn m α (fderiv ℝ (fderiv ℝ u)) Ω :=
    ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 h1).2
  have hcomp : hessMat u = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))
          (fderiv ℝ (fderiv ℝ u) x)) • matBasis i j := by
    funext x
    exact mat_eq_sum_matBasis (hessMat u x)
  rw [hcomp]
  refine LocallyContDiffHolderOn.sum hΩ fun i _ ↦ LocallyContDiffHolderOn.sum hΩ fun j _ ↦ ?_
  let Lij : (EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (matBasis i j)).comp
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))))
  exact h2.clm_comp hΩ Lij

/-- One-step nonlinear Schauder regularity gain: a `C^{2,α}` solution of a smooth uniformly
elliptic equation `G(x, D²u(x)) = f(x)` is locally `C^{3,α}`. -/
private lemma nonlinear_one_step {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1) → ℝ))}
    (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1) → ℝ) → ℝ}
    {f u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : LocallyContDiffHolderOn 2 α u Ω)
    (hmaps : ∀ x ∈ Ω, (x, hessMat u x) ∈ U)
    (hpde : ∀ x ∈ Ω, G (x, hessMat u x) = f x)
    (hpos : ∀ x ∈ Ω, (Matrix.of fun i j ↦
      fderiv ℝ G (x, hessMat u x) (0, matBasis i j)).PosDef) :
    LocallyContDiffHolderOn 3 α u Ω := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let Mat := Fin (n + 1) → Fin (n + 1) → ℝ
  let A_G : E × Mat → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun p ↦ Matrix.of fun i j ↦ fderiv ℝ G p (0, matBasis i j)
  rw [locallyContDiffHolderOn_succ_iff_coord hΩ]
  refine ⟨hu.1.differentiableOn two_ne_zero, fun k ↦ ?_⟩
  let ek : E := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := norm_single_one k
  refine LocallyContDiffHolderOn.of_locally fun x₀ hx₀ ↦ ?_
  let p₀ : E × Mat := (x₀, hessMat u x₀)
  have hp₀U : p₀ ∈ U := hmaps x₀ hx₀
  -- Ellipticity constants at `p₀` and perturbation radius `ρ` on which `A_G` stays elliptic.
  obtain ⟨lam₀, Lam₀, hell₀⟩ :=
    exists_uniformlyEllipticOn_of_isCompact_of_posDef
      (a := A_G) (isCompact_singleton (x := p₀)) (continuousOn_singleton A_G p₀)
      (fun p hp ↦ by rw [mem_singleton_iff.1 hp]; exact hpos x₀ hx₀)
  have hlam₀_pos : 0 < lam₀ := hell₀.pos
  have hdG_inf : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdG_cont : ContinuousAt (fderiv ℝ G) p₀ :=
    hdG_inf.continuousOn.continuousAt (hU.mem_nhds hp₀U)
  let δ_mat : ℝ := lam₀ / (2 * ((n + 1 : ℝ) * (n + 1 : ℝ)))
  have hδ_mat_pos : 0 < δ_mat := by positivity
  have hA_cont : ContinuousAt A_G p₀ :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (0, matBasis i j)).continuous.continuousAt.comp hdG_cont
  have hnear : {p : E × Mat | ∀ i j, |A_G p i j - A_G p₀ i j| < δ_mat} ∈ 𝓝 p₀ := by
    have hfin : ∀ i j : Fin (n + 1),
        {p : E × Mat | |A_G p i j - A_G p₀ i j| < δ_mat} ∈ 𝓝 p₀ := fun i j ↦ by
      have hc : ContinuousAt (fun p ↦ A_G p i j) p₀ :=
        (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hA_cont)
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds (A_G p₀ i j) hδ_mat_pos)
    have hEq : {p : E × Mat | ∀ i j, |A_G p i j - A_G p₀ i j| < δ_mat} =
        ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
          {p : E × Mat | |A_G p i j - A_G p₀ i j| < δ_mat} := by
      ext p; simp
    rw [hEq]
    exact Filter.iInter_mem.2 fun i ↦ Filter.iInter_mem.2 fun j ↦ hfin i j
  obtain ⟨ρ, hρ, hclρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hU.mem_nhds hp₀U) hnear)
  have hclρ_U : closedBall p₀ ρ ⊆ U := fun p hp ↦ (hclρ hp).1
  have hA_ell_ρ :
      UniformlyEllipticOn (closedBall p₀ ρ) A_G (lam₀ / 2) (Lam₀ + lam₀ / 2) := by
    rw [TauCeti.PDE.uniformlyEllipticOn_iff]
    refine ⟨half_pos hlam₀_pos, by linarith [hell₀.le], fun p hp ↦ ?_⟩
    have hdiff_bilin : ∀ η ξ : E,
        |η ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ| ≤ (lam₀ / 2) * ‖η‖ * ‖ξ‖ := by
      intro η ξ
      have hexp : η ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), η i * (A_G p i j - A_G p₀ i j) * ξ j := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hexp]
      calc |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), η i * (A_G p i j - A_G p₀ i j) * ξ j|
          ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              |η i * (A_G p i j - A_G p₀ i j) * ξ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (δ_mat * ‖η‖ * ‖ξ‖) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hηi : |η i| ≤ ‖η‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
            have hξj : |ξ j| ≤ ‖ξ‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
            have hAij : |A_G p i j - A_G p₀ i j| ≤ δ_mat := ((hclρ hp).2 i j).le
            calc |η i| * |A_G p i j - A_G p₀ i j| * |ξ j|
                ≤ ‖η‖ * δ_mat * ‖ξ‖ := by gcongr
              _ = δ_mat * ‖η‖ * ‖ξ‖ := by ring
        _ = (lam₀ / 2) * ‖η‖ * ‖ξ‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ_mat]
            have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [hn_ne]
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · have h0 := hell₀.lower_bound (mem_singleton p₀) ξ
      have hsub : (A_G p).toQuadraticForm' ξ - (A_G p₀).toQuadraticForm' ξ =
          ξ ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ := by
        simp [Matrix.toQuadraticForm'_apply, Matrix.sub_mulVec, dotProduct_sub]
      have h1 := neg_le_of_abs_le (hdiff_bilin ξ ξ)
      have hsq : ‖ξ‖ * ‖ξ‖ = ‖ξ‖ ^ 2 := (sq ‖ξ‖).symm
      linarith
    · have h0 := hell₀.upper_bound (mem_singleton p₀) η ξ
      have hadd : η ⬝ᵥ A_G p *ᵥ ξ =
          η ⬝ᵥ A_G p₀ *ᵥ ξ + η ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hadd]
      calc |η ⬝ᵥ A_G p₀ *ᵥ ξ + η ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ|
          ≤ |η ⬝ᵥ A_G p₀ *ᵥ ξ| + |η ⬝ᵥ (A_G p - A_G p₀) *ᵥ ξ| :=
            abs_add_le _ _
        _ ≤ Lam₀ * ‖η‖ * ‖ξ‖ + (lam₀ / 2) * ‖η‖ * ‖ξ‖ :=
            add_le_add h0 (hdiff_bilin η ξ)
        _ = (Lam₀ + lam₀ / 2) * ‖η‖ * ‖ξ‖ := by ring
  -- Choose `r > 0` so `closedBall x₀ (3 * r) ⊆ Ω` and `(z, H_u z) ∈ closedBall p₀ ρ`.
  have hhess_0 : LocallyContDiffHolderOn 0 α (hessMat u) Ω :=
    locallyContDiffHolderOn_hessMat hΩ hu
  have hp_cont : ContinuousAt (fun z : E ↦ (z, hessMat u z)) x₀ :=
    continuousAt_id.prodMk (hhess_0.1.continuousOn.continuousAt (hΩ.mem_nhds hx₀))
  obtain ⟨R, hR, hclR⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hΩ.mem_nhds hx₀) (hp_cont.preimage_mem_nhds (ball_mem_nhds p₀ hρ)))
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcl3 : closedBall x₀ (3 * r) ⊆ Ω := fun z hz ↦
    (hclR (closedBall_subset_closedBall (by simp only [r]; linarith) hz)).1
  have hcl3_p : ∀ z ∈ closedBall x₀ (3 * r), (z, hessMat u z) ∈ closedBall p₀ ρ :=
    fun z hz ↦ ball_subset_closedBall
      ((hclR (closedBall_subset_closedBall (by simp only [r]; linarith) hz)).2)
  have hb3 : ball x₀ (3 * r) ⊆ Ω := ball_subset_closedBall.trans hcl3
  -- Lipschitz constant of `fderiv ℝ G` on the compact convex set `closedBall p₀ ρ`.
  have hd2G_cont : ContinuousOn (fderiv ℝ (fderiv ℝ G)) (closedBall p₀ ρ) :=
    ((hdG_inf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hU
      le_rfl).mono hclρ_U
  obtain ⟨MG, hMG⟩ :=
    ((isCompact_closedBall p₀ ρ).image_of_continuousOn hd2G_cont.norm).bddAbove
  let LG : ℝ≥0 := (max 0 MG).toNNReal
  have hdG_lip : LipschitzOnWith LG (fderiv ℝ G) (closedBall p₀ ρ) := by
    refine (convex_closedBall p₀ ρ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun p hp ↦ ((hdG_inf.contDiffAt (hU.mem_nhds (hclρ_U hp))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) fun p hp ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hMG ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  -- Hölder bound on `z ↦ (z, hessMat u z)` on `closedBall x₀ (3 * r)`.
  have hpair_0 : LocallyContDiffHolderOn 0 α (fun z : E ↦ (z, hessMat u z)) Ω :=
    (LocallyContDiffHolderOn.of_contDiffOn_infty 0 hα1.le hΩ contDiffOn_id).prodMk hΩ hhess_0
  obtain ⟨Kp, hKp⟩ := (locallyContDiffHolderOn_zero_iff.1 hpair_0).2
    (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _)
  -- Hölder bound on `∂_k f` on `closedBall x₀ (3 * r)`.
  have hf_1 : LocallyContDiffHolderOn 1 α f Ω :=
    LocallyContDiffHolderOn.of_contDiffOn_infty 1 hα1.le hΩ hf
  obtain ⟨Kdf, hKdf⟩ := (locallyContDiffHolderOn_zero_iff.1
    (((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hf_1).2 k)).2
    (closedBall x₀ (3 * r)) hcl3 (isCompact_closedBall _ _)
  -- Define the FTC path `γ h x t`, coefficients `a_h`, and RHS `g_h`.
  let γ : ℝ → E → ℝ → E × Mat := fun h x t ↦
    ((1 - t) • (x, hessMat u x) + t • (x + h • ek, hessMat u (x + h • ek)))
  have hshift : ∀ h, |h| < r → MapsTo (fun z : E ↦ z + h • ek)
      (ball x₀ (2 * r)) (closedBall x₀ (3 * r)) := fun h hhr z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z + h • ek - x₀‖ = ‖(z - x₀) + h • ek‖ := by abel_nf
      _ ≤ ‖z - x₀‖ + ‖h • ek‖ := norm_add_le _ _
      _ = ‖z - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
      _ ≤ 3 * r := by linarith
  have hγ_mem : ∀ h, |h| < r → ∀ x ∈ ball x₀ (2 * r), ∀ t ∈ Icc (0 : ℝ) 1,
      γ h x t ∈ closedBall p₀ ρ := fun h hhr x hx t ht ↦
    (convex_closedBall p₀ ρ)
      (hcl3_p x (ball_subset_closedBall (ball_subset_ball (by linarith) hx)))
      (hcl3_p (x + h • ek) (hshift h hhr hx))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_hol : ∀ h, |h| < r → ∀ t ∈ Icc (0 : ℝ) 1,
      HolderOnWith Kp α (fun x ↦ γ h x t) (ball x₀ (2 * r)) := fun h hhr t ht ↦ by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hx3 : x ∈ closedBall x₀ (3 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hy3 : y ∈ closedBall x₀ (3 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hy)
    have hxh3 : x + h • ek ∈ closedBall x₀ (3 * r) := hshift h hhr hx
    have hyh3 : y + h • ek ∈ closedBall x₀ (3 * r) := hshift h hhr hy
    have hd_shift : dist (x + h • ek) (y + h • ek) = dist x y := by simp [dist_eq_norm]
    have hsplit : γ h x t - γ h y t =
        (1 - t) • ((x, hessMat u x) - (y, hessMat u y)) +
          t • ((x + h • ek, hessMat u (x + h • ek)) -
            (y + h • ek, hessMat u (y + h • ek))) := by
      dsimp only [γ]; module
    rw [dist_eq_norm, hsplit]
    calc ‖(1 - t) • ((x, hessMat u x) - (y, hessMat u y)) +
            t • ((x + h • ek, hessMat u (x + h • ek)) -
              (y + h • ek, hessMat u (y + h • ek)))‖
        ≤ ‖(1 - t) • ((x, hessMat u x) - (y, hessMat u y))‖ +
            ‖t • ((x + h • ek, hessMat u (x + h • ek)) -
              (y + h • ek, hessMat u (y + h • ek)))‖ := norm_add_le _ _
      _ = (1 - t) * dist (x, hessMat u x) (y, hessMat u y) +
            t * dist (x + h • ek, hessMat u (x + h • ek))
              (y + h • ek, hessMat u (y + h • ek)) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
            Real.norm_of_nonneg ht.1, dist_eq_norm, dist_eq_norm]
      _ ≤ (1 - t) * ((Kp : ℝ) * dist x y ^ (α : ℝ)) +
            t * ((Kp : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr
          · exact sub_nonneg.2 ht.2
          · exact hKp.dist_le hx3 hy3
          · exact ht.1
          · simpa only [hd_shift] using hKp.dist_le hxh3 hyh3
      _ = (Kp : ℝ) * dist x y ^ (α : ℝ) := by ring
  let a_h : ℝ → E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun h x ↦
    Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, A_G (γ h x t) i j
  let g_h : ℝ → E → ℝ := fun h x ↦
    h⁻¹ * (f (x + h • ek) - f x) - ∫ t in (0 : ℝ)..1, fderiv ℝ G (γ h x t) (ek, 0)
  have hmat_norm : ∀ i j : Fin (n + 1), ‖((0 : E), matBasis i j)‖ ≤ 1 := fun i j ↦ by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro b
    by_cases hia : a = i
    · subst hia
      by_cases hjb : b = j
      · subst hjb; simp [matBasis]
      · simp [matBasis, Pi.single_eq_of_ne hjb]
    · simp [matBasis, Pi.single_eq_of_ne hia]
  have hek0_norm : ‖(ek, (0 : Mat))‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, hek_norm, max_eq_left zero_le_one]
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, (ball_subset_ball (by linarith)).trans hb3,
    differenceQuotient_step (n := n) (lam := lam₀ / 2) (Lam := Lam₀ + lam₀ / 2)
      hα hα1 hr hr k (hu.mono hb3) (a := a_h) (g := g_h)
      (Ka := LG * Kp) (Kg := Kdf + LG * Kp) ?_ ?_ ?_ ?_⟩
  · -- Uniform ellipticity of `a_h` by integrating `hA_ell_ρ` over `t ∈ [0, 1]`.
    intro h _ hhr
    rw [TauCeti.PDE.uniformlyEllipticOn_iff]
    refine ⟨half_pos hlam₀_pos, by linarith [hell₀.le], fun x hx ↦ ?_⟩
    have hγ_cont : Continuous (fun t : ℝ ↦ γ h x t) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hA_int : ∀ i j : Fin (n + 1),
        IntervalIntegrable (fun t ↦ A_G (γ h x t) i j) volume 0 1 := fun i j ↦ by
      have hc : ContinuousOn (fun t ↦ A_G (γ h x t) i j) (Icc (0 : ℝ) 1) :=
        ((ContinuousLinearMap.apply ℝ ℝ (0, matBasis i j)).continuous.comp_continuousOn
          (hdG_inf.continuousOn.comp hγ_cont.continuousOn
            (fun t ht ↦ hclρ_U (hγ_mem h hhr x hx t ht))))
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hbilin_eq : ∀ η ξ : E,
        η ⬝ᵥ a_h h x *ᵥ ξ =
          ∫ t in (0 : ℝ)..1, η ⬝ᵥ A_G (γ h x t) *ᵥ ξ := fun η ξ ↦ by
      have hinner : ∀ i : Fin (n + 1),
          ∑ j : Fin (n + 1), ∫ t in (0 : ℝ)..1, η i * (A_G (γ h x t) i j * ξ j) =
            ∫ t in (0 : ℝ)..1,
              ∑ j : Fin (n + 1), η i * (A_G (γ h x t) i j * ξ j) := fun i ↦
        (intervalIntegral.integral_finsetSum fun j _ ↦
          ((hA_int i j).mul_const (ξ j)).const_mul (η i)).symm
      have houter_int : ∀ i : Fin (n + 1), IntervalIntegrable
          (fun t ↦ ∑ j : Fin (n + 1), η i * (A_G (γ h x t) i j * ξ j)) volume 0 1 :=
        fun i ↦ by
          convert IntervalIntegrable.sum Finset.univ fun j _ ↦
            ((hA_int i j).mul_const (ξ j)).const_mul (η i) using 1
          funext t
          simp [Finset.sum_apply]
      calc η ⬝ᵥ a_h h x *ᵥ ξ
          = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ∫ t in (0 : ℝ)..1, η i * (A_G (γ h x t) i j * ξ j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, a_h, Matrix.of_apply]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
        _ = ∑ i : Fin (n + 1), ∫ t in (0 : ℝ)..1,
              ∑ j : Fin (n + 1), η i * (A_G (γ h x t) i j * ξ j) :=
            Finset.sum_congr rfl fun i _ ↦ hinner i
        _ = ∫ t in (0 : ℝ)..1,
              ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), η i * (A_G (γ h x t) i j * ξ j) :=
            (intervalIntegral.integral_finsetSum fun i _ ↦ houter_int i).symm
        _ = ∫ t in (0 : ℝ)..1, η ⬝ᵥ A_G (γ h x t) *ᵥ ξ := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hquad_int : ∀ η ξ : E,
        IntervalIntegrable (fun t ↦ η ⬝ᵥ A_G (γ h x t) *ᵥ ξ) volume 0 1 :=
      fun η ξ ↦ by
        have heq : (fun t ↦ η ⬝ᵥ A_G (γ h x t) *ᵥ ξ) =
            fun t ↦ ∑ i, ∑ j, η i * (A_G (γ h x t) i j * ξ j) := by
          funext t
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [heq]
        have houter : ∀ i : Fin (n + 1), IntervalIntegrable
            (fun t ↦ ∑ j : Fin (n + 1), η i * (A_G (γ h x t) i j * ξ j)) volume 0 1 :=
          fun i ↦ by
            convert IntervalIntegrable.sum Finset.univ fun j _ ↦
              ((hA_int i j).mul_const (ξ j)).const_mul (η i) using 1
            funext t
            simp [Finset.sum_apply]
        convert IntervalIntegrable.sum Finset.univ fun i _ ↦ houter i using 1
        funext t
        simp [Finset.sum_apply]
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · rw [Matrix.toQuadraticForm'_apply, hbilin_eq ξ ξ]
      have h1 := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
        intervalIntegrable_const (hquad_int ξ ξ) fun t ht ↦ by
          simpa only [Matrix.toQuadraticForm'_apply] using
            hA_ell_ρ.lower_bound (hγ_mem h hhr x hx t ht) ξ
      simpa using h1
    · rw [hbilin_eq η ξ]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ η.ofLp ⬝ᵥ A_G (γ h x t) *ᵥ ξ.ofLp)
        (C := (Lam₀ + lam₀ / 2) * ‖η‖ * ‖ξ‖) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        simpa only [Real.norm_eq_abs] using
          hA_ell_ρ.upper_bound (hγ_mem h hhr x hx t ⟨ht.1.le, ht.2⟩) η ξ
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h1
  · -- Uniform `(LG * Kp, α)`-Hölder bound on `a_h h · i j`.
    intro h _ hhr i j
    refine holderOnWith_intervalIntegral_zero_one (fun x hx ↦ ?_) (fun t ht ↦ ?_)
    · have hγ_cont : Continuous (fun t : ℝ ↦ γ h x t) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact (ContinuousLinearMap.apply ℝ ℝ (0, matBasis i j)).continuous.comp_continuousOn
        (hdG_inf.continuousOn.comp hγ_cont.continuousOn
          (fun t ht ↦ hclρ_U (hγ_mem h hhr x hx t ht)))
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      change dist (fderiv ℝ G (γ h x t) (0, matBasis i j))
        (fderiv ℝ G (γ h y t) (0, matBasis i j)) ≤ _
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)) (0, matBasis i j)‖
          ≤ ‖fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)‖ *
              ‖((0 : E), matBasis i j)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)‖ * 1 :=
            mul_le_mul_of_nonneg_left (hmat_norm i j) (norm_nonneg _)
        _ = dist (fderiv ℝ G (γ h x t)) (fderiv ℝ G (γ h y t)) := by
            rw [mul_one, dist_eq_norm]
        _ ≤ (LG : ℝ) * dist (γ h x t) (γ h y t) :=
            hdG_lip.dist_le_mul _ (hγ_mem h hhr x hx t ht) _ (hγ_mem h hhr y hy t ht)
        _ ≤ (LG : ℝ) * ((Kp : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left ((hγ_hol h hhr t ht).dist_le hx hy) LG.coe_nonneg
        _ = ((LG * Kp : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  · -- Uniform `(Kdf + LG * Kp, α)`-Hölder bound on `g_h h`.
    intro h hh0 hhr
    have hh_ne : h ≠ 0 := abs_pos.1 hh0
    have h1 : HolderOnWith Kdf α
        (fun x ↦ h⁻¹ * (f (x + h • ek) - f x)) (ball x₀ (2 * r)) :=
      holderOnWith_diffQuot_of_holderOnWith_fderiv hh_ne hhr k (hf_1.1.mono hb3)
        (hKdf.mono ball_subset_closedBall)
    have h2 : HolderOnWith (LG * Kp) α
        (fun x ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ G (γ h x t) (ek, 0)) (ball x₀ (2 * r)) := by
      refine holderOnWith_intervalIntegral_zero_one (fun x hx ↦ ?_) (fun t ht ↦ ?_)
      · have hγ_cont : Continuous (fun t : ℝ ↦ γ h x t) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        exact (ContinuousLinearMap.apply ℝ ℝ (ek, (0 : Mat))).continuous.comp_continuousOn
          (hdG_inf.continuousOn.comp hγ_cont.continuousOn
            (fun t ht ↦ hclρ_U (hγ_mem h hhr x hx t ht)))
      · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [dist_eq_norm, ← sub_apply]
        calc ‖(fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)) (ek, 0)‖
            ≤ ‖fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)‖ * ‖(ek, (0 : Mat))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ G (γ h x t) - fderiv ℝ G (γ h y t)‖ * 1 :=
              mul_le_mul_of_nonneg_left hek0_norm (norm_nonneg _)
          _ = dist (fderiv ℝ G (γ h x t)) (fderiv ℝ G (γ h y t)) := by
              rw [mul_one, dist_eq_norm]
          _ ≤ (LG : ℝ) * dist (γ h x t) (γ h y t) :=
              hdG_lip.dist_le_mul _ (hγ_mem h hhr x hx t ht) _ (hγ_mem h hhr y hy t ht)
          _ ≤ (LG : ℝ) * ((Kp : ℝ) * dist x y ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left ((hγ_hol h hhr t ht).dist_le hx hy) LG.coe_nonneg
          _ = ((LG * Kp : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
    exact h1.sub h2
  · -- FTC identity for `G(x + h • e_k, H_u(x + h • e_k)) - G(x, H_u(x))`.
    intro h hh0 hhr x hx
    have hh_ne : h ≠ 0 := abs_pos.1 hh0
    have hx_cl : x ∈ closedBall x₀ (3 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hx_h_cl : x + h • ek ∈ closedBall x₀ (3 * r) := hshift h hhr hx
    let ΔH : Mat := hessMat u (x + h • ek) - hessMat u x
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ γ h x s) (h • ek, ΔH) t := fun t _ ↦ by
      have hrew : (fun s : ℝ ↦ γ h x s) =
          fun s ↦ (x, hessMat u x) + s • (h • ek, ΔH) := by
        funext s
        dsimp only [γ, ΔH]
        refine Prod.ext ?_ ?_
        · change (1 - s) • x + s • (x + h • ek) = x + s • (h • ek)
          rw [sub_smul, one_smul, smul_add]
          abel
        · change (1 - s) • hessMat u x + s • hessMat u (x + h • ek) =
              hessMat u x + s • (hessMat u (x + h • ek) - hessMat u x)
          rw [sub_smul, one_smul, smul_sub]
          abel
      rw [hrew]
      simpa using ((hasDerivAt_id t).smul_const (h • ek, ΔH)).const_add (x, hessMat u x)
    have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ G (γ h x s))
          (h * fderiv ℝ G (γ h x t) (ek, 0) +
            ∑ i, ∑ j, A_G (γ h x t) i j * ΔH i j) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hfd := ((hG.contDiffAt
        (hU.mem_nhds (hclρ_U (hγ_mem h hhr x hx t ht)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
      have heq_val : fderiv ℝ G (γ h x t) (h • ek, ΔH) =
          h * fderiv ℝ G (γ h x t) (ek, 0) + ∑ i, ∑ j, A_G (γ h x t) i j * ΔH i j := by
        rw [clm_prod_mat_apply]
        have hsmul : (h • ek, (0 : Mat)) = h • (ek, (0 : Mat)) := by ext <;> simp
        rw [hsmul, map_smul, smul_eq_mul]
        rfl
      rwa [heq_val] at hfd
    have hγ_cont : Continuous (fun t : ℝ ↦ γ h x t) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hInt_x : IntervalIntegrable (fun t ↦ fderiv ℝ G (γ h x t) (ek, 0)) volume 0 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ (ek, (0 : Mat))).continuous.comp_continuousOn
        (hdG_inf.continuousOn.comp hγ_cont.continuousOn
          (fun t ht ↦ hclρ_U (hγ_mem h hhr x hx t ht)))).intervalIntegrable_of_Icc zero_le_one
    have hInt_A : ∀ i j : Fin (n + 1),
        IntervalIntegrable (fun t ↦ A_G (γ h x t) i j) volume 0 1 := fun i j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (0, matBasis i j)).continuous.comp_continuousOn
        (hdG_inf.continuousOn.comp hγ_cont.continuousOn
          (fun t ht ↦ hclρ_U (hγ_mem h hhr x hx t ht)))).intervalIntegrable_of_Icc zero_le_one
    have hInt_inner : ∀ i : Fin (n + 1), IntervalIntegrable
        (fun t ↦ ∑ j : Fin (n + 1), A_G (γ h x t) i j * ΔH i j) volume 0 1 := fun i ↦ by
      convert IntervalIntegrable.sum Finset.univ fun j _ ↦
        (hInt_A i j).mul_const (ΔH i j) using 1
      funext t
      simp [Finset.sum_apply]
    have hInt_sum : IntervalIntegrable
        (fun t ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A_G (γ h x t) i j * ΔH i j)
        volume 0 1 := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hInt_inner i using 1
      funext t
      simp [Finset.sum_apply]
    have hInt_tot : IntervalIntegrable
        (fun t ↦ h * fderiv ℝ G (γ h x t) (ek, 0) + ∑ i, ∑ j, A_G (γ h x t) i j * ΔH i j)
        volume 0 1 :=
      (hInt_x.const_mul h).add hInt_sum
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hInt_tot
    have hγ1 : γ h x 1 = (x + h • ek, hessMat u (x + h • ek)) := by simp [γ]
    have hγ0 : γ h x 0 = (x, hessMat u x) := by simp [γ]
    rw [hγ1, hγ0, hpde (x + h • ek) (hcl3 hx_h_cl), hpde x (hcl3 hx_cl),
      intervalIntegral.integral_add (hInt_x.const_mul h) hInt_sum,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ ↦ hInt_inner i] at hftc
    have hsum_eq : ∑ i : Fin (n + 1),
          (∫ t in (0 : ℝ)..1, ∑ j : Fin (n + 1), A_G (γ h x t) i j * ΔH i j) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (∫ t in (0 : ℝ)..1, A_G (γ h x t) i j) * ΔH i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hInt_A i j).mul_const (ΔH i j)]
      refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const _ _
    rw [hsum_eq] at hftc
    have hD2_w : ∀ i j : Fin (n + 1),
        fderiv ℝ (fderiv ℝ
            (fun z ↦ h⁻¹ * (u (z + h • EuclideanSpace.single k (1 : ℝ)) - u z))) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
          h⁻¹ * ΔH i j := fun i j ↦
      fderiv_fderiv_diffQuot_single h
        (hu.1.contDiffAt (hΩ.mem_nhds (hcl3 hx_h_cl)))
        (hu.1.contDiffAt (hΩ.mem_nhds (hcl3 hx_cl))) i j
    simp_rw [hD2_w]
    dsimp only [a_h, g_h, Matrix.of_apply]
    have hmul_ftc := congrArg (h⁻¹ * ·) hftc
    rw [mul_add, inv_mul_cancel_left₀ hh_ne, Finset.mul_sum] at hmul_ftc
    have hlhs : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (∫ t in (0 : ℝ)..1, A_G (γ h x t) i j) * (h⁻¹ * ΔH i j) =
        ∑ i : Fin (n + 1), h⁻¹ * ∑ j : Fin (n + 1),
          (∫ t in (0 : ℝ)..1, A_G (γ h x t) i j) * ΔH i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    linarith

/-- **Nonlinear smooth elliptic bootstrap (`C^{2,α} → C^∞`)**: if `u ∈ C^{2,α}_loc(Ω)`
solves `G(x, D²u(x)) = f(x)` on an open subset `Ω ⊆ ℝ^d` (`1 ≤ d`) for smooth `G, f` whose
Hessian linearization `∂_{M_{ij}} G(x, D²u(x))` is symmetric positive definite everywhere in
`Ω`, then `u` is smooth (`C^∞`) on `Ω`. -/
theorem contDiffOn_infty_of_nonlinear_elliptic {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {U : Set (EuclideanSpace ℝ (Fin d) × (Fin d → Fin d → ℝ))} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin d) × (Fin d → Fin d → ℝ) → ℝ}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : LocallyContDiffHolderOn 2 α u Ω)
    (hmaps : ∀ x ∈ Ω, (x, hessMat u x) ∈ U)
    (hpde : ∀ x ∈ Ω, G (x, hessMat u x) = f x)
    (hpos : ∀ x ∈ Ω, (Matrix.of fun i j ↦
      fderiv ℝ G (x, hessMat u x) (0, Pi.single i (Pi.single j (1 : ℝ)))).PosDef) :
    ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hu3 : LocallyContDiffHolderOn 3 α u Ω :=
    nonlinear_one_step hα hα1 hΩ hU hG hf hu hmaps hpde hpos
  let a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ fderiv ℝ G (x, hessMat u x) (0, matBasis i j)
  let gk : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k x ↦
    fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) -
      fderiv ℝ G (x, hessMat u x) (EuclideanSpace.single k (1 : ℝ), 0)
  have hdiff_pde : ∀ k : Fin (n + 1), ∀ x ∈ Ω,
      ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k (1 : ℝ)))) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = gk k x := by
    intro k x hx
    let ek := EuclideanSpace.single k (1 : ℝ)
    have hH_c1 : ContDiffOn ℝ 1 (hessMat u) Ω := (locallyContDiffHolderOn_hessMat hΩ hu3).1
    have hpair_d : HasFDerivAt (fun y ↦ (y, hessMat u y))
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ (hessMat u) x)) x :=
      (hasFDerivAt_id x).prodMk
        (((hH_c1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)
    have hG_d : HasFDerivAt G (fderiv ℝ G (x, hessMat u x)) (x, hessMat u x) :=
      ((hG.contDiffAt (hU.mem_nhds (hmaps x hx))).differentiableAt (by simp)).hasFDerivAt
    have hcomp_d := hG_d.comp x hpair_d
    have hfd_eq : fderiv ℝ (G ∘ fun y ↦ (y, hessMat u y)) x ek = fderiv ℝ f x ek :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L ek)
        (Filter.EventuallyEq.fderiv_eq
          (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ.mem_nhds hx, hpde⟩))
    rw [hcomp_d.fderiv] at hfd_eq
    change fderiv ℝ G (x, hessMat u x) (ek, fderiv ℝ (hessMat u) x ek) =
      fderiv ℝ f x ek at hfd_eq
    rw [clm_prod_mat_apply] at hfd_eq
    have hH_coord : ∀ i j : Fin (n + 1),
        fderiv ℝ (hessMat u) x ek i j =
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y ek)) x
            (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)) := fun i j ↦ by
      let ev_ij : (Fin (n + 1) → Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (n + 1) ↦ Fin (n + 1) → ℝ) i)
      have hc := (ev_ij.hasFDerivAt.comp x
        (((hH_c1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
      have h1 : fderiv ℝ (hessMat u) x ek i j =
          fderiv ℝ (fun y ↦ hessMat u y i j) x ek := congrArg (fun L ↦ L ek) hc.symm
      rw [h1]
      exact (fderiv_fderiv_coord_comm hΩ hu3.1 hx i j k).symm
    simp_rw [hH_coord] at hfd_eq
    dsimp only [a, gk, Matrix.of_apply]
    linarith
  have hdG_inf : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hboot : ∀ m : ℕ, LocallyContDiffHolderOn (m + 3) α u Ω := fun m ↦ by
    induction m with
    | zero => exact hu3
    | succ m ih =>
      have hH_m1 : LocallyContDiffHolderOn (m + 1) α (hessMat u) Ω :=
        locallyContDiffHolderOn_hessMat hΩ ih
      have hpair_m1 : LocallyContDiffHolderOn (m + 1) α (fun x ↦ (x, hessMat u x)) Ω :=
        (LocallyContDiffHolderOn.of_contDiffOn_infty (m + 1) hα1.le hΩ contDiffOn_id).prodMk hΩ
          hH_m1
      have ha_m1 : ∀ i j, LocallyContDiffHolderOn (m + 1) α (fun x ↦ a x i j) Ω :=
        fun i j ↦ by
          have hΦ : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ G p (0, matBasis i j)) U := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.apply ℝ ℝ (0, matBasis i j)).contDiff.comp_contDiffOn hdG_inf
          exact hpair_m1.comp_contDiffOn_infty hα1.le hΩ hU hΦ hmaps
      have hgk_m1 : ∀ k : Fin (n + 1), LocallyContDiffHolderOn (m + 1) α (gk k) Ω :=
        fun k ↦ by
          have h1 : LocallyContDiffHolderOn (m + 1) α
              (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) Ω :=
            ((locallyContDiffHolderOn_succ_iff_coord hΩ).1
              (LocallyContDiffHolderOn.of_contDiffOn_infty (m + 2) hα1.le hΩ hf)).2 k
          have h2 : LocallyContDiffHolderOn (m + 1) α
              (fun x ↦ fderiv ℝ G (x, hessMat u x)
                (EuclideanSpace.single k (1 : ℝ), 0)) Ω := by
            have hΦ : ContDiffOn ℝ ∞
                (fun p ↦ fderiv ℝ G p (EuclideanSpace.single k (1 : ℝ), 0)) U := by
              simpa [Function.comp_def] using
                (ContinuousLinearMap.apply ℝ ℝ
                  (EuclideanSpace.single k (1 : ℝ), 0)).contDiff.comp_contDiffOn hdG_inf
            exact hpair_m1.comp_contDiffOn_infty hα1.le hΩ hU hΦ hmaps
          exact h1.sub hΩ h2
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, locallyContDiffHolderOn_succ_iff_coord hΩ]
      refine ⟨hu.1.differentiableOn two_ne_zero, fun k ↦ ?_⟩
      have hdk_2 : LocallyContDiffHolderOn 2 α
          (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))) Ω :=
        ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hu3).2 k
      exact locallyContDiffHolderOn_add_two_of_linear_elliptic hα hα1 hΩ ha_m1 (hgk_m1 k)
        hpos hdk_2 (hdiff_pde k)
  rw [contDiffOn_infty]
  intro m
  exact (hboot m).1.of_le (by exact_mod_cast Nat.le_add_right m 3)

end NonlinearBootstrap

end TauCeti.PDE
