module

public import PaperLib.Dynamics.Melnikov.TailKernel
public import TauCeti.Analysis.ODE.LyapunovPerron.Linear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Anchor-Centered Nonautonomous Lyapunov–Perron Stable Tails

This module constructs and differentiates the anchor-centered forward stable manifold tail on
`[0, ∞)` for planar Hamiltonian systems under `C²` aperiodic perturbations. Writing a forward
trajectory starting at shifted time `θ` as `a (θ + s) + e (z s)` around a `C²` anchor solution `a`
(`a = γ_ε ε` for `ε > 0`, or `a = fun _ ↦ p₀` at `ε = 0`), the difference `z` satisfies a
nonautonomous saddle equation whose nonlinearity vanishes identically at `z = 0`. Using the
bounded linear Lyapunov–Perron integral operator together with closed-subset contraction invariance
and quadratic Taylor remainders from `TailKernel`, we establish:
1. Exponential decay at rate `3 * α₀ / 4`, prescribed initial stable coordinate `(z 0).1 = ξ₁`,
   and the perturbed ODE on `[0, ∞)`.
2. Identification of bounded unperturbed forward tails with the `ε = 0` fixed point.
3. Exponentially weighted `O(|ξ₁ - ξ₁_0| + ε)` comparison with the unperturbed tail at rate
   `α₀ / 2`.
4. Joint Fréchet differentiability with respect to `(θ, ξ₁)`, exponentially weighted
   `O(|δξ₁| + ε * |δθ|)` variational decay, and uniform `O(|ξ₁ - ξ₁_0| + ε)` closeness of the
   `ξ₁`-derivative to the unperturbed stable-manifold tangent.

## Main declarations

* `Dynamics.exists_anchorCentered_stable_tail`: unified construction, exponential decay,
  unperturbed comparison, and `C¹` variational estimates for anchor-centered stable tails.

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. 629, Springer, 1978.
* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal BoundedContinuousFunction

namespace Dynamics

private lemma tailDw_and_cut_properties
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V)
    (hX_c2 : ContDiffOn ℝ 2 (TauCeti.stdSymplecticForm.hamiltonianVectorField H) V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_lip : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) x -
        fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) y‖ ≤ M_H * ‖x - y‖)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    {C_γ α₀ : ℝ} (hCγ : 0 < C_γ) (hα₀_pos : 0 < α₀)
    {r_loc ε_tail : ℝ} (hr_loc_pos : 0 < r_loc)
    (hr_loc_le : r_loc ≤ α₀ / (64 * (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * M_H *
      ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ^ 2 + 1)))
    (hε_tail_δ : ε_tail ≤ δ₀ / (4 * C_γ))
    (hε_tail_α : ε_tail ≤ α₀ / (64 * (‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ *
      (M_H * C_γ + M_g + 1) * ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)))
    (hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_loc, ‖e w‖ ≤ δ₀ / 4) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let R_cut : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ := fun ε_val a θ s w ↦
      tailRraw X_H p₀ e g ε_val a θ s (TauCeti.radialRetraction r_loc w)
    (∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ, (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
      ∀ θ s : ℝ, ∀ w ∈ closedBall (0 : ℝ × ℝ) r_loc,
        ‖tailDw X_H p₀ e g ε_val a θ s w‖ ≤ α₀ / 32) ∧
    (∀ ε_val a θ s, R_cut ε_val a θ s 0 = 0) ∧
    (∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t) →
      (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
      ∀ θ s : ℝ, LipschitzWith (Real.toNNReal (α₀ / 16)) (R_cut ε_val a θ s)) ∧
    (∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t) →
      (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
      ∀ θ : ℝ, ∀ z : ℝ≥0 →ᵇ (ℝ × ℝ),
        Continuous (fun σ : ℝ≥0 ↦ R_cut ε_val a θ (σ : ℝ) (z σ)) ∧
        ∀ σ : ℝ≥0, ‖R_cut ε_val a θ (σ : ℝ) (z σ)‖ ≤ (α₀ / 16) * ‖z‖) := by
  intro X_H R_cut
  let Ne_n : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let Nes_n : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  have hNe_nn : 0 ≤ Ne_n := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  let L₁ : ℝ := Nes_n * M_H * Ne_n ^ 2 + 1
  let L₂ : ℝ := Nes_n * (M_H * C_γ + M_g + 1) * Ne_n + 1
  have hL₁_pos : 0 < L₁ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hNes_nn hMH_pos.le) (sq_nonneg _)) zero_lt_one
  have hL₂_pos : 0 < L₂ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hNes_nn
        (add_nonneg (add_nonneg (mul_nonneg hMH_pos.le hCγ.le) hMg) zero_le_one)) hNe_nn)
      zero_lt_one
  have hDw_small : ∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ,
      (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
      ∀ θ s : ℝ, ∀ w ∈ closedBall (0 : ℝ × ℝ) r_loc,
        ‖tailDw X_H p₀ e g ε_val a θ s w‖ ≤ α₀ / 32 := by
    intro ε_val hε a ha_bd θ s w hw
    have ha_δ : ‖a (θ + s) - p₀‖ ≤ δ₀ / 4 := by
      have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
        mul_le_mul_of_nonneg_left (hε.2.trans hε_tail_δ) hCγ.le
      exact (ha_bd (θ + s)).trans (h1.trans_eq (by field_simp [hCγ.ne']))
    have haw_δ : a (θ + s) + e w ∈ closedBall p₀ δ₀ := by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖a (θ + s) + e w - p₀‖ = ‖(a (θ + s) - p₀) + e w‖ := by
            congr 1
            abel
        _ ≤ ‖a (θ + s) - p₀‖ + ‖e w‖ := norm_add_le _ _
        _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add ha_δ (hw_ball w hw)
        _ ≤ δ₀ := by linarith
    have haw_norm : ‖(a (θ + s) + e w) - p₀‖ ≤ C_γ * ε_val + Ne_n * r_loc := by
      have h1 : ‖e w‖ ≤ Ne_n * r_loc :=
        ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm w).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hNe_nn)
      calc ‖(a (θ + s) + e w) - p₀‖ = ‖(a (θ + s) - p₀) + e w‖ := by
            congr 1
            abel
        _ ≤ ‖a (θ + s) - p₀‖ + ‖e w‖ := norm_add_le _ _
        _ ≤ C_γ * ε_val + Ne_n * r_loc := add_le_add (ha_bd (θ + s)) h1
    have hdX_bd : ‖fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H p₀‖ ≤
        M_H * (C_γ * ε_val + Ne_n * r_loc) :=
      (hMH_lip p₀ δ₀ hp₀_mem _ haw_δ p₀ (mem_closedBall_self hδ₀.le)).trans
        (mul_le_mul_of_nonneg_left haw_norm hMH_pos.le)
    have hdg_bd : ‖ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ ≤ ε_val * M_g := by
      rw [norm_smul, Real.norm_of_nonneg hε.1]
      have hc := (ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
          (norm_nonneg _))
      rw [mul_one] at hc
      exact mul_le_mul_of_nonneg_left (hc.trans (hg_d1 _ _ (hp₀_mem haw_δ))) hε.1
    have hmid := (norm_add_le _ _).trans (add_le_add hdX_bd hdg_bd)
    have h1 : L₁ * r_loc ≤ α₀ / 64 := by
      calc L₁ * r_loc ≤ L₁ * (α₀ / (64 * L₁)) :=
            mul_le_mul_of_nonneg_left hr_loc_le hL₁_pos.le
        _ = α₀ / 64 := by field_simp [hL₁_pos.ne']
    have h2 : L₂ * ε_val ≤ α₀ / 64 := by
      calc L₂ * ε_val ≤ L₂ * (α₀ / (64 * L₂)) :=
            mul_le_mul_of_nonneg_left (hε.2.trans hε_tail_α) hL₂_pos.le
        _ = α₀ / 64 := by field_simp [hL₂_pos.ne']
    have hcoef : Nes_n * ((M_H * (C_γ * ε_val + Ne_n * r_loc) + ε_val * M_g) * Ne_n) ≤
        L₁ * r_loc + L₂ * ε_val := by
      have hid : (L₁ * r_loc + L₂ * ε_val) -
          Nes_n * ((M_H * (C_γ * ε_val + Ne_n * r_loc) + ε_val * M_g) * Ne_n) =
          r_loc + ε_val * (1 + Nes_n * Ne_n) := by
        dsimp only [L₁, L₂]
        ring
      have hpos_rem : 0 ≤ r_loc + ε_val * (1 + Nes_n * Ne_n) :=
        add_nonneg hr_loc_pos.le
          (mul_nonneg hε.1 (add_nonneg zero_le_one (mul_nonneg hNes_nn hNe_nn)))
      linarith
    calc ‖tailDw X_H p₀ e g ε_val a θ s w‖
        ≤ Nes_n * (‖(fderiv ℝ X_H (a (θ + s) + e w) - fderiv ℝ X_H p₀) +
            ε_val • ((fderiv ℝ (Function.uncurry g) (θ + s, a (θ + s) + e w)).comp
              (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))‖ * Ne_n) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hNes_nn)
      _ ≤ Nes_n * ((M_H * (C_γ * ε_val + Ne_n * r_loc) + ε_val * M_g) * Ne_n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hNe_nn) hNes_nn
      _ ≤ α₀ / 32 := by linarith
  have hR_zero : ∀ ε_val a θ s, R_cut ε_val a θ s 0 = 0 := by
    intro ε_val a θ s
    have hr0 : TauCeti.radialRetraction r_loc (0 : ℝ × ℝ) = 0 :=
      TauCeti.radialRetraction_of_norm_eq_zero norm_zero
    dsimp only [R_cut]
    rw [hr0, tailRraw_zero]
  have hR_lip_cut : ∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t) →
      (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
      ∀ θ s : ℝ, LipschitzWith (Real.toNNReal (α₀ / 16)) (R_cut ε_val a θ s) := by
    intro ε_val hε a ha_sol ha_bd θ s
    have ha_ball : ∀ t : ℝ, a t ∈ closedBall p₀ (δ₀ / 4) := by
      intro t
      rw [mem_closedBall, dist_eq_norm]
      have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
        mul_le_mul_of_nonneg_left (hε.2.trans hε_tail_δ) hCγ.le
      exact (ha_bd t).trans (h1.trans_eq (by field_simp [hCγ.ne']))
    have hlip_on : LipschitzOnWith (Real.toNNReal (α₀ / 32))
        (tailRraw X_H p₀ e g ε_val a θ s) (closedBall 0 r_loc) := by
      refine (convex_closedBall (0 : ℝ × ℝ) r_loc).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := tailDw X_H p₀ e g ε_val a θ s)
        (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · have hd := (hasFDerivAt_tailRraw hV_open hUV hX_c2 hp₀_mem hg_smooth ha_sol ha_ball
          hw_ball s hw).comp w (hasFDerivAt_prodMk_right θ w)
        exact hd.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [X_H])
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        exact hDw_small ε_val hε a ha_bd θ s w hw
    have hcomp := hlip_on.comp_radialRetraction hr_loc_pos.le
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    have h := hcomp.dist_le_mul w₁ w₂
    refine h.trans_eq ?_
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  refine ⟨hDw_small, hR_zero, hR_lip_cut, fun ε_val hε a ha_sol ha_bd θ z ↦ ?_⟩
  have ha_cont : Continuous a :=
    continuous_iff_continuousAt.2 fun t ↦ (ha_sol t).continuousAt
  have hret_cont : Continuous (fun σ : ℝ≥0 ↦ TauCeti.radialRetraction r_loc (z σ)) :=
    (TauCeti.lipschitzWith_radialRetraction hr_loc_pos.le).continuous.comp z.continuous
  have ha_shift : Continuous (fun σ : ℝ≥0 ↦ a (θ + (σ : ℝ))) :=
    ha_cont.comp (continuous_const.add NNReal.continuous_coe)
  have haw_cont : Continuous (fun σ : ℝ≥0 ↦
      a (θ + (σ : ℝ)) + e (TauCeti.radialRetraction r_loc (z σ))) :=
    ha_shift.add ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp hret_cont)
  have ha_V : ∀ σ : ℝ≥0, a (θ + (σ : ℝ)) ∈ V := by
    intro σ
    have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
      mul_le_mul_of_nonneg_left (hε.2.trans hε_tail_δ) hCγ.le
    have ha_n : ‖a (θ + (σ : ℝ)) - p₀‖ ≤ δ₀ / 4 :=
      (ha_bd _).trans (h1.trans_eq (by field_simp [hCγ.ne']))
    have h2 : ‖a (θ + (σ : ℝ)) - p₀‖ ≤ δ₀ := ha_n.trans (by linarith)
    exact hUV (subset_closure (hp₀_mem (by rwa [mem_closedBall, dist_eq_norm])))
  have haw_V : ∀ σ : ℝ≥0, a (θ + (σ : ℝ)) + e (TauCeti.radialRetraction r_loc (z σ)) ∈ V := by
    intro σ
    have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
      mul_le_mul_of_nonneg_left (hε.2.trans hε_tail_δ) hCγ.le
    have ha_n : ‖a (θ + (σ : ℝ)) - p₀‖ ≤ δ₀ / 4 :=
      (ha_bd _).trans (h1.trans_eq (by field_simp [hCγ.ne']))
    have hw_n : ‖e (TauCeti.radialRetraction r_loc (z σ))‖ ≤ δ₀ / 4 :=
      hw_ball _ (TauCeti.radialRetraction_mem_closedBall hr_loc_pos.le (z σ))
    have hsum : ‖a (θ + (σ : ℝ)) + e (TauCeti.radialRetraction r_loc (z σ)) - p₀‖ ≤ δ₀ := by
      calc ‖a (θ + (σ : ℝ)) + e (TauCeti.radialRetraction r_loc (z σ)) - p₀‖
          = ‖(a (θ + (σ : ℝ)) - p₀) + e (TauCeti.radialRetraction r_loc (z σ))‖ := by
            congr 1
            abel
        _ ≤ ‖a (θ + (σ : ℝ)) - p₀‖ + ‖e (TauCeti.radialRetraction r_loc (z σ))‖ :=
            norm_add_le _ _
        _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add ha_n hw_n
        _ ≤ δ₀ := by linarith
    exact hUV (subset_closure (hp₀_mem (by rwa [mem_closedBall, dist_eq_norm])))
  have hcont_all : Continuous (fun σ : ℝ≥0 ↦ R_cut ε_val a θ (σ : ℝ) (z σ)) := by
    have hX1 := hX_c2.continuousOn.comp_continuous haw_cont haw_V
    have hX0 := hX_c2.continuousOn.comp_continuous ha_shift ha_V
    have hXl := (fderiv ℝ X_H p₀).continuous.comp
      ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp hret_cont)
    have ht_cont : Continuous (fun σ : ℝ≥0 ↦ θ + (σ : ℝ)) :=
      continuous_const.add NNReal.continuous_coe
    have hg1 := hg_smooth.continuousOn.comp_continuous (ht_cont.prodMk haw_cont)
      (fun σ ↦ ⟨trivial, haw_V σ⟩)
    have hg0 := hg_smooth.continuousOn.comp_continuous (ht_cont.prodMk ha_shift)
      (fun σ ↦ ⟨trivial, ha_V σ⟩)
    exact (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp
      (((hX1.sub hX0).sub hXl).add ((hg1.sub hg0).const_smul ε_val))
  refine ⟨hcont_all, fun σ ↦ ?_⟩
  have hl := (hR_lip_cut ε_val hε a ha_sol ha_bd θ (σ : ℝ)).dist_le_mul (z σ) 0
  rw [hR_zero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ (by positivity)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm σ) (by positivity))

/-- Unified anchor-centered nonautonomous stable-tail theorem on `[0, ∞)`, providing exponential
decay, unperturbed identification, weighted `O(|ξ₁ - ξ₁_0| + ε)` comparison, joint Fréchet
differentiability in `(θ, ξ₁)`, weighted variational decay, and uniform closeness of the
`ξ₁`-derivative to the unperturbed stable-manifold tangent. -/
theorem exists_anchorCentered_stable_tail
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} {lam₁ lam₂ : ℝ}
    (hX_p₀ : TauCeti.stdSymplecticForm.hamiltonianVectorField H p₀ = 0)
    (hlam₁ : lam₁ < 0) (hlam₂ : 0 < lam₂)
    (hconj : ∀ v : ℝ × ℝ,
      fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ (e v) =
        e (lam₁ * v.1, lam₂ * v.2))
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {C_γ : ℝ} (hCγ : 0 < C_γ) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let α₀ := min (-lam₁) lam₂
    ∃ ε_tail > 0, ∃ r_loc > 0, ∃ r_ξ > 0, ∃ C_tail > 0,
      ∃ z_tail : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ → (ℝ≥0 →ᵇ (ℝ × ℝ)),
        (∀ w : ℝ × ℝ, ‖w‖ ≤ r_loc → ‖e w‖ ≤ δ₀ / 4) ∧
        r_ξ ≤ r_loc / 4 ∧
        (∀ y : ℝ → ℝ × ℝ,
          (∀ s ≥ 0, HasDerivWithinAt y (X_H (y s)) (Ici 0) s) →
          (∀ s ≥ 0, ‖e.symm (y s - p₀)‖ ≤ r_loc) →
          ∀ θ : ℝ, ∀ s ≥ 0,
            z_tail 0 (fun _ ↦ p₀) θ (e.symm (y 0 - p₀)).1 s.toNNReal = e.symm (y s - p₀)) ∧
        ∀ ε_val ∈ Icc 0 ε_tail, ∀ a : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t) →
          (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val) →
          (∀ t : ℝ, ‖X_H (a t) + ε_val • g t (a t)‖ ≤ C_γ * ε_val) →
          (∃ a₂ : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt (fun τ ↦ X_H (a τ) + ε_val • g τ (a τ)) (a₂ t) t) ∧
            (∀ t : ℝ, ‖a₂ t‖ ≤ C_γ * ε_val)) →
          (∀ θ : ℝ, ∀ ξ₁ ∈ Icc (-r_ξ) r_ξ,
            (∀ σ : ℝ≥0, ‖z_tail ε_val a θ ξ₁ σ‖ ≤
              2 * |ξ₁| * Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ∧
              ‖z_tail ε_val a θ ξ₁ σ‖ ≤ r_loc / 2) ∧
            (z_tail ε_val a θ ξ₁ 0).1 = ξ₁ ∧
            (∀ s ≥ 0, HasDerivWithinAt
              (fun τ : ℝ ↦ a (θ + τ) + e (z_tail ε_val a θ ξ₁ τ.toNNReal))
              (X_H (a (θ + s) + e (z_tail ε_val a θ ξ₁ s.toNNReal)) +
                ε_val • g (θ + s) (a (θ + s) + e (z_tail ε_val a θ ξ₁ s.toNNReal)))
              (Ici 0) s) ∧
            (∀ ξ₁_0 ∈ Icc (-r_ξ) r_ξ, ∀ σ : ℝ≥0,
              ‖z_tail ε_val a θ ξ₁ σ - z_tail 0 (fun _ ↦ p₀) 0 ξ₁_0 σ‖ ≤
                C_tail * (|ξ₁ - ξ₁_0| + ε_val) * Real.exp (-(α₀ / 2) * (σ : ℝ))) ∧
            ∃ Dz : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)),
              HasFDerivAt (fun p : ℝ × ℝ ↦ z_tail ε_val a p.1 p.2) Dz (θ, ξ₁) ∧
              (∀ δθ δξ : ℝ, ∀ σ : ℝ≥0,
                ‖Dz (δθ, δξ) σ‖ ≤
                  C_tail * (|δξ| + ε_val * |δθ|) * Real.exp (-(α₀ / 2) * (σ : ℝ))) ∧
              (∀ ξ₁_0 ∈ Icc (-r_ξ) r_ξ, ∀ Dz₀ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)),
                HasFDerivAt (fun p : ℝ × ℝ ↦ z_tail 0 (fun _ ↦ p₀) p.1 p.2) Dz₀ (0, ξ₁_0) →
                ‖Dz (0, 1) - Dz₀ (0, 1)‖ ≤ C_tail * (|ξ₁ - ξ₁_0| + ε_val))) := by
  intro X_H α₀
  obtain ⟨M_H, hMH_pos, hMH_bd, hMH_lip⟩ :=
    exists_compactClosure_hamiltonian_bounds hU_bdd hV_open hUV hH
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  let α_nn : ℝ≥0 := Real.toNNReal α₀
  have hα_nn_pos : 0 < α_nn := Real.toNNReal_pos.2 hα₀_pos
  have hα_coe : (α_nn : ℝ) = α₀ := Real.coe_toNNReal _ hα₀_pos.le
  let A := diagSaddleCLM lam₁ lam₂
  let P := diagStableProj
  let hs_A := fun (t : ℝ) (ht : 0 ≤ t) (v : ℝ × ℝ) ↦
    norm_exp_diagSaddleCLM_stable_le hlam₁ hlam₂ ht v
  let hu_A := fun (t : ℝ) (ht : t ≤ 0) (v : ℝ × ℝ) ↦
    norm_exp_diagSaddleCLM_unstable_le hlam₁ hlam₂ ht v
  let LP := ContinuousLinearMap.lyapunovPerronIntegralCLM A P hs_A hu_A hα_nn_pos
  have hLP_norm : ‖LP‖ ≤ 2 / α₀ := by
    have h := ContinuousLinearMap.norm_lyapunovPerronIntegralCLM_le hs_A hu_A hα_nn_pos
    rw [NNReal.coe_one, mul_one, hα_coe] at h
    exact h
  have hLP_exp : ∀ (w : ℝ≥0 →ᵇ (ℝ × ℝ)) (M : ℝ),
      (∀ s : ℝ, 0 ≤ s → ‖w s.toNNReal‖ ≤ M * Real.exp (-(α₀ / 2) * s)) →
      ∀ τ : ℝ≥0, ‖LP w τ‖ ≤ (4 / α₀) * M * Real.exp (-(α₀ / 2) * (τ : ℝ)) := by
    intro w M hw τ
    have hlt : α₀ / 2 < (α_nn : ℝ) := by
      rw [hα_coe]
      linarith
    have hraw := ContinuousLinearMap.norm_lyapunovPerronIntegral_le_mul_exp hs_A hu_A
      (β := α₀ / 2) (by positivity) hlt hw (NNReal.coe_nonneg τ)
    rw [NNReal.coe_one, hα_coe] at hraw
    rw [ContinuousLinearMap.lyapunovPerronIntegralCLM_apply]
    have hcoef : 2 * 1 * M / (α₀ - α₀ / 2) = (4 / α₀) * M := by
      have hgap : α₀ - α₀ / 2 = α₀ / 2 := by ring
      rw [hgap]
      field_simp [hα₀_pos.ne']
      ring
    exact hraw.trans_eq (congrArg (· * Real.exp (-(α₀ / 2) * (τ : ℝ))) hcoef)
  let Ne_n : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let Nes_n : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  have hNe_nn : 0 ≤ Ne_n := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  let L₁ : ℝ := Nes_n * M_H * Ne_n ^ 2 + 1
  let L₂ : ℝ := Nes_n * (M_H * C_γ + M_g + 1) * Ne_n + 1
  have hL₁_pos : 0 < L₁ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hNes_nn hMH_pos.le) (sq_nonneg _)) zero_lt_one
  have hL₂_pos : 0 < L₂ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hNes_nn
        (add_nonneg (add_nonneg (mul_nonneg hMH_pos.le hCγ.le) hMg) zero_le_one)) hNe_nn)
      zero_lt_one
  let r_loc : ℝ := min (δ₀ / (4 * (Ne_n + 1))) (α₀ / (64 * L₁))
  have hr_loc_pos : 0 < r_loc :=
    lt_min (div_pos hδ₀ (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hNe_nn zero_lt_one)))
      (div_pos hα₀_pos (mul_pos (by norm_num) hL₁_pos))
  let r_ξ : ℝ := r_loc / 4
  have hr_ξ_pos : 0 < r_ξ := div_pos hr_loc_pos (by norm_num)
  let ε_tail : ℝ := min (δ₀ / (4 * C_γ)) (α₀ / (64 * L₂))
  have hε_tail_pos : 0 < ε_tail :=
    lt_min (div_pos hδ₀ (mul_pos (by norm_num) hCγ))
      (div_pos hα₀_pos (mul_pos (by norm_num) hL₂_pos))
  have hw_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_loc, ‖e w‖ ≤ δ₀ / 4 := by
    intro w hw
    have hw' : ‖w‖ ≤ δ₀ / (4 * (Ne_n + 1)) :=
      (mem_closedBall_zero_iff.1 hw).trans (min_le_left _ _)
    calc ‖e w‖ ≤ Ne_n * ‖w‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm w
      _ ≤ (Ne_n + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
      _ ≤ (Ne_n + 1) * (δ₀ / (4 * (Ne_n + 1))) :=
          mul_le_mul_of_nonneg_left hw' (add_nonneg hNe_nn zero_le_one)
      _ = δ₀ / 4 := by
          have hden : Ne_n + 1 ≠ 0 := by linarith
          field_simp [hden]
  have hw_ball_74 : ∀ w ∈ closedBall (0 : ℝ × ℝ) (7 * r_loc / 8), ‖e w‖ ≤ δ₀ / 4 := by
    intro w hw
    exact hw_ball w (closedBall_subset_closedBall (by linarith) hw)
  let R_cut : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ := fun ε_val a θ s w ↦
    tailRraw X_H p₀ e g ε_val a θ s (TauCeti.radialRetraction r_loc w)
  obtain ⟨hDw_small, hR_zero, hR_lip_cut, hNem_cont_bd⟩ := tailDw_and_cut_properties
    hV_open hUV hX_c2 hδ₀ hp₀_mem hMH_pos
    (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.2)
    hg_smooth hMg hg_d1 hCγ hα₀_pos hr_loc_pos (min_le_right _ _)
    (min_le_left _ _) (min_le_right _ _) hw_ball
  classical
  let ValidAnchor : ℝ → (ℝ → ℝ × ℝ) → Prop := fun ε_val a ↦
    ε_val ∈ Icc 0 ε_tail ∧
      (∀ t : ℝ, HasDerivAt a (X_H (a t) + ε_val • g t (a t)) t) ∧
      (∀ t : ℝ, ‖a t - p₀‖ ≤ C_γ * ε_val)
  let Nem : ∀ ε_val a, ValidAnchor ε_val a → ℝ → (ℝ≥0 →ᵇ (ℝ × ℝ)) → (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
    fun ε_val a hval θ z ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ R_cut ε_val a θ (σ : ℝ) (z σ))
        (hNem_cont_bd ε_val hval.1 a hval.2.1 hval.2.2 θ z).1
        ((α₀ / 16) * ‖z‖)
        (hNem_cont_bd ε_val hval.1 a hval.2.1 hval.2.2 θ z).2
  let Top : ∀ ε_val a, ValidAnchor ε_val a →
      (ℝ × ℝ) × (ℝ≥0 →ᵇ (ℝ × ℝ)) → (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
    fun ε_val a hval pz ↦
      homStableCLM lam₁ hlam₁ pz.1.2 + LP (Nem ε_val a hval pz.1.1 pz.2)
  have hTop_con : ∀ ε_val a (hval : ValidAnchor ε_val a) (p : ℝ × ℝ),
      ContractingWith (1 / 2 : ℝ≥0) (fun z ↦ Top ε_val a hval (p, z)) := by
    intro ε_val a hval p
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    dsimp only [Top]
    rw [add_sub_add_left_eq_sub, ← map_sub LP]
    have hNem_diff : ‖Nem ε_val a hval p.1 z₁ - Nem ε_val a hval p.1 z₂‖ ≤
        (α₀ / 16) * ‖z₁ - z₂‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun σ ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply]
      dsimp only [Nem]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hl := (hR_lip_cut ε_val hval.1 a hval.2.1 hval.2.2 p.1 (σ : ℝ)).dist_le_mul
        (z₁ σ) (z₂ σ)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left ((z₁ - z₂).norm_coe_le_norm σ) (by positivity))
    calc ‖LP (Nem ε_val a hval p.1 z₁ - Nem ε_val a hval p.1 z₂)‖
        ≤ ‖LP‖ * ‖Nem ε_val a hval p.1 z₁ - Nem ε_val a hval p.1 z₂‖ := LP.le_opNorm _
      _ ≤ (2 / α₀) * ((α₀ / 16) * ‖z₁ - z₂‖) :=
          mul_le_mul hLP_norm hNem_diff (norm_nonneg _) (by positivity)
      _ = (1 / 8) * ‖z₁ - z₂‖ := by
          field_simp [hα₀_pos.ne']
          ring
      _ ≤ (1 / 2) * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  let z_tail : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ → (ℝ≥0 →ᵇ (ℝ × ℝ)) := fun ε_val a θ ξ₁ ↦
    if hval : ValidAnchor ε_val a then
      ContractingWith.fixedPoint _ (hTop_con ε_val a hval (θ, ξ₁))
    else 0
  have hval_zero : ValidAnchor 0 (fun _ ↦ p₀) := by
    refine ⟨⟨le_rfl, hε_tail_pos.le⟩, fun t ↦ ?_, fun _ ↦ by simp⟩
    have hc : HasDerivAt (fun _ : ℝ ↦ p₀) 0 t := hasDerivAt_const t p₀
    exact hc.congr_deriv (by simp [X_H, hX_p₀])
  let K_Δ : ℝ := Nes_n * (M_H * C_γ + M_g) * Ne_n
  let K_θ : ℝ := Nes_n * (M_H * Ne_n * C_γ + M_g * Ne_n * (1 + C_γ * ε_tail))
  let C_diff : ℝ := 2 + (8 / α₀) * (2 * K_Δ * r_ξ)
  let C_var : ℝ := 2 + (8 / α₀) * (2 * K_θ * r_ξ)
  let K_x : ℝ := Nes_n * (M_H * Ne_n * C_diff + M_H * C_γ + M_g) * Ne_n
  let C_dx : ℝ := (4 / α₀) * K_x * C_var + 1
  let C_tail : ℝ := max C_diff (max C_var C_dx)
  have hKΔ_base_nn : 0 ≤ K_Δ :=
    mul_nonneg (mul_nonneg hNes_nn (add_nonneg (mul_nonneg hMH_pos.le hCγ.le) hMg)) hNe_nn
  have hKθ_base_nn : 0 ≤ K_θ :=
    mul_nonneg hNes_nn (add_nonneg (mul_nonneg (mul_nonneg hMH_pos.le hNe_nn) hCγ.le)
      (mul_nonneg (mul_nonneg hMg hNe_nn)
        (add_nonneg zero_le_one (mul_nonneg hCγ.le hε_tail_pos.le))))
  have hCdiff_base_pos : 0 < C_diff :=
    add_pos_of_pos_of_nonneg zero_lt_two
      (mul_nonneg (div_nonneg (by norm_num) hα₀_pos.le)
        (mul_nonneg (mul_nonneg zero_le_two hKΔ_base_nn) hr_ξ_pos.le))
  have hCdiff_base_nn : 0 ≤ C_diff := hCdiff_base_pos.le
  have hCvar_base_nn : 0 ≤ C_var :=
    add_nonneg zero_le_two
      (mul_nonneg (div_nonneg (by norm_num) hα₀_pos.le)
        (mul_nonneg (mul_nonneg zero_le_two hKθ_base_nn) hr_ξ_pos.le))
  have hKx_base_nn : 0 ≤ K_x :=
    mul_nonneg (mul_nonneg hNes_nn
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hMH_pos.le hNe_nn) hCdiff_base_nn)
        (mul_nonneg hMH_pos.le hCγ.le)) hMg)) hNe_nn
  have hCtail_pos : 0 < C_tail := lt_of_lt_of_le hCdiff_base_pos (le_max_left _ _)
  have hz_dec34 : ∀ ε_val a (hval : ValidAnchor ε_val a) (θ ξ₁ : ℝ) (σ : ℝ≥0),
      ‖(ContractingWith.fixedPoint _ (hTop_con ε_val a hval (θ, ξ₁))) σ‖ ≤
        2 * |ξ₁| * Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) := by
    intro ε_val a hval θ ξ₁ σ
    let S := expDecaySub 0 (2 * |ξ₁|) (3 * α₀ / 4)
    have h0_mem : (0 : ℝ≥0 →ᵇ (ℝ × ℝ)) ∈ S := fun τ ↦ by
      simp only [sub_zero, FunLike.coe_zero, Pi.zero_apply, norm_zero]
      positivity
    have hmaps : MapsTo (fun z ↦ Top ε_val a hval ((θ, ξ₁), z)) S S := by
      intro z hz τ
      simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero]
      dsimp only [Top]
      rw [FunLike.coe_add, Pi.add_apply]
      have h1 : ‖homStableCLM lam₁ hlam₁ ξ₁ τ‖ ≤ |ξ₁| * Real.exp (-(3 * α₀ / 4) * (τ : ℝ)) :=
        norm_homStableCLM_apply_le_exp hlam₁
          (by linarith [min_le_left (-lam₁) lam₂] : 3 * α₀ / 4 ≤ -lam₁) ξ₁ τ
      have hgM : ∀ s : ℝ, 0 ≤ s →
          ‖(Nem ε_val a hval θ z) s.toNNReal‖ ≤
            ((α₀ / 16) * (2 * |ξ₁|)) * Real.exp (-(3 * α₀ / 4) * s) := by
        intro s hs
        dsimp only [Nem]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        have hl := (hR_lip_cut ε_val hval.1 a hval.2.1 hval.2.2 θ (s.toNNReal : ℝ)).dist_le_mul
          (z s.toNNReal) 0
        rw [hR_zero, dist_zero_right, dist_zero_right,
          Real.coe_toNNReal (α₀ / 16) (by positivity)] at hl
        have hz_s := hz s.toNNReal
        simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero, Real.coe_toNNReal s hs] at hz_s
        exact (hl.trans (mul_le_mul_of_nonneg_left hz_s (by positivity))).trans_eq (by ring)
      have h34_lt : 3 * α₀ / 4 < (α_nn : ℝ) := by
        rw [hα_coe]
        linarith
      have h2_raw := ContinuousLinearMap.norm_lyapunovPerronIntegral_le_mul_exp hs_A hu_A
        (β := 3 * α₀ / 4) (by positivity) h34_lt hgM (NNReal.coe_nonneg τ)
      rw [NNReal.coe_one, hα_coe] at h2_raw
      have h2 : ‖LP (Nem ε_val a hval θ z) τ‖ ≤ |ξ₁| * Real.exp (-(3 * α₀ / 4) * (τ : ℝ)) := by
        rw [ContinuousLinearMap.lyapunovPerronIntegralCLM_apply]
        have hcoef_eq : 2 * 1 * (α₀ / 16 * (2 * |ξ₁|)) / (α₀ - 3 * α₀ / 4) = |ξ₁| := by
          have hgap : α₀ - 3 * α₀ / 4 = α₀ / 4 := by ring
          rw [hgap]
          field_simp [hα₀_pos.ne']
          ring
        exact h2_raw.trans_eq (by rw [hcoef_eq])
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hfp := fixedPoint_mem_of_isClosed (hTop_con ε_val a hval (θ, ξ₁))
      (isClosed_expDecaySub 0 (2 * |ξ₁|) (3 * α₀ / 4)) h0_mem hmaps σ
    simpa only [FunLike.coe_zero, Pi.zero_apply, sub_zero] using hfp
  refine ⟨ε_tail, hε_tail_pos, r_loc, hr_loc_pos, r_ξ, hr_ξ_pos, C_tail, hCtail_pos, z_tail,
    fun w hw ↦ hw_ball w (mem_closedBall_zero_iff.2 hw), le_rfl, ?_, ?_⟩
  · -- Unperturbed identification for `y`
    intro y hy_sol hy_bd θ s hs
    simp only [z_tail, hval_zero, ↓reduceDIte]
    let N₀_cut : (ℝ × ℝ) → ℝ × ℝ := R_cut 0 (fun _ ↦ p₀) 0 0
    have hN₀_indep : ∀ τ : ℝ, ∀ w : ℝ × ℝ, R_cut 0 (fun _ ↦ p₀) θ τ w = N₀_cut w := by
      intro τ w
      simp [N₀_cut, R_cut, tailRraw_def]
    have hN₀_lip : LipschitzWith (Real.toNNReal (α₀ / 16)) N₀_cut :=
      hR_lip_cut 0 hval_zero.1 (fun _ ↦ p₀) hval_zero.2.1 hval_zero.2.2 0 0
    have hsmall_N₀ : 2 * (1 : ℝ≥0) * Real.toNNReal (α₀ / 16) < α_nn := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one,
        hα_coe, Real.coe_toNNReal (α₀ / 16) (by positivity)]
      linarith
    let wy : ℝ → ℝ × ℝ := fun τ ↦ e.symm (y τ - p₀)
    have hwy_curve : IsIntegralCurveOn wy (fun _ w ↦ A w + N₀_cut w) (Ici 0) := by
      intro τ hτ
      have hd := ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ
        ((hy_sol τ hτ).sub_const p₀))
      refine hd.congr_deriv ?_
      have hcut_eq : N₀_cut (wy τ) = tailRraw X_H p₀ e g 0 (fun _ ↦ p₀) 0 0 (wy τ) := by
        dsimp only [N₀_cut, R_cut]
        rw [TauCeti.radialRetraction_of_norm_le (hy_bd τ hτ)]
      dsimp only
      rw [hcut_eq]
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [tailRraw_def]
      dsimp only [wy, X_H] at hX_p₀ hconj ⊢
      have he_wy : p₀ + e (e.symm (y τ - p₀)) = y τ := by simp
      have he_A : e.symm (fderiv ℝ X_H p₀ (e (e.symm (y τ - p₀)))) = A (e.symm (y τ - p₀)) := by
        rw [hconj _, ContinuousLinearEquiv.symm_apply_apply]
        rfl
      rw [he_wy, zero_smul, add_zero, hX_p₀, sub_zero,
        map_sub e.symm (X_H (y τ)) (fderiv ℝ X_H p₀ (e (e.symm (y τ - p₀)))), he_A]
      abel
    have heq_lp := ContinuousLinearMap.eqOn_lyapunovPerronSolution_of_isIntegralCurveOn
      hs_A hu_A hα_nn_pos hN₀_lip hsmall_N₀ isIdempotentElem_diagStableProj
      (commute_diagSaddleCLM_diagStableProj lam₁ lam₂) hwy_curve
      (B := r_loc) (fun τ hτ ↦ hy_bd τ hτ) hs
    let γ_lp := ContinuousLinearMap.lyapunovPerronSolution A P N₀_cut hs_A hu_A hα_nn_pos
      hN₀_lip hsmall_N₀ (wy 0)
    have hγ_fix : Top 0 (fun _ ↦ p₀) hval_zero ((θ, (wy 0).1), γ_lp) = γ_lp := by
      refine BoundedContinuousFunction.ext fun σ ↦ ?_
      dsimp only [Top]
      rw [FunLike.coe_add, Pi.add_apply,
        homStableCLM_eq_exp lam₁ lam₂ hlam₁ (wy 0).1 σ,
        ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
        ContinuousLinearMap.lyapunovPerronSolution_apply]
      have hP_wy : P ((wy 0).1, 0) = P (wy 0) := by
        ext
        · rfl
        · rfl
      have hNem_eq : (fun τ : ℝ ↦ Nem 0 (fun _ ↦ p₀) hval_zero θ γ_lp τ.toNNReal) =
          (fun τ : ℝ ↦ N₀_cut (γ_lp τ.toNNReal)) := by
        funext τ
        dsimp only [Nem]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact hN₀_indep _ _
      rw [hP_wy, hNem_eq]
    have hfp_eq : γ_lp = ContractingWith.fixedPoint _
        (hTop_con 0 (fun _ ↦ p₀) hval_zero (θ, (wy 0).1)) :=
      (hTop_con 0 (fun _ ↦ p₀) hval_zero (θ, (wy 0).1)).fixedPoint_unique hγ_fix
    rw [← hfp_eq]
    exact heq_lp.symm
  · -- Main properties for `(ε_val, a)`
    intro ε_val hε a ha_sol ha_bd ha_d1 ⟨a₂, ha_d2_deriv, ha_d2_bd⟩ θ ξ₁ hξ₁
    have hval : ValidAnchor ε_val a := ⟨hε, ha_sol, ha_bd⟩
    have hz_eq : ∀ θ' ξ', z_tail ε_val a θ' ξ' =
        ContractingWith.fixedPoint _ (hTop_con ε_val a hval (θ', ξ')) := by
      intro θ' ξ'
      simp only [z_tail, hval, ↓reduceDIte]
    have hz0_eq : ∀ θ' ξ', z_tail 0 (fun _ ↦ p₀) θ' ξ' =
        ContractingWith.fixedPoint _ (hTop_con 0 (fun _ ↦ p₀) hval_zero (θ', ξ')) := by
      intro θ' ξ'
      simp only [z_tail, hval_zero, ↓reduceDIte]
    let z_cur := ContractingWith.fixedPoint _ (hTop_con ε_val a hval (θ, ξ₁))
    have hξ₁_abs : |ξ₁| ≤ r_ξ := abs_le.2 hξ₁
    have hcur_fix : Top ε_val a hval ((θ, ξ₁), z_cur) = z_cur :=
      (hTop_con ε_val a hval (θ, ξ₁)).fixedPoint_isFixedPt
    have hpart_dec : ∀ σ : ℝ≥0,
        ‖z_tail ε_val a θ ξ₁ σ‖ ≤ 2 * |ξ₁| * Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ∧
        ‖z_tail ε_val a θ ξ₁ σ‖ ≤ r_loc / 2 := by
      intro σ
      rw [hz_eq]
      have hd := hz_dec34 ε_val a hval θ ξ₁ σ
      refine ⟨hd, ?_⟩
      have hexp1 : Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
      calc ‖z_cur σ‖ ≤ 2 * |ξ₁| * 1 :=
            hd.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ ≤ 2 * (r_loc / 4) * 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ₁_abs (by norm_num))
              zero_le_one
        _ = r_loc / 2 := by ring
    have hpart_init : (z_tail ε_val a θ ξ₁ 0).1 = ξ₁ := by
      rw [hz_eq]
      have h0 := congrArg (fun u : ℝ≥0 →ᵇ (ℝ × ℝ) ↦ P (u 0)) hcur_fix.symm
      dsimp only [Top] at h0
      rw [FunLike.coe_add, Pi.add_apply, map_add,
        ContinuousLinearMap.lyapunovPerronIntegralCLM_apply, NNReal.coe_zero,
        ContinuousLinearMap.apply_lyapunovPerronIntegral_zero isIdempotentElem_diagStableProj
          (commute_diagSaddleCLM_diagStableProj lam₁ lam₂), add_zero] at h0
      have h1 := congrArg Prod.fst h0
      simp only [P, diagStableProj_apply, homStableCLM_apply, NNReal.coe_zero, mul_zero,
        Real.exp_zero, one_mul] at h1
      exact h1
    have hpart_ode : ∀ s ≥ 0, HasDerivWithinAt
        (fun τ : ℝ ↦ a (θ + τ) + e (z_tail ε_val a θ ξ₁ τ.toNNReal))
        (X_H (a (θ + s) + e (z_tail ε_val a θ ξ₁ s.toNNReal)) +
          ε_val • g (θ + s) (a (θ + s) + e (z_tail ε_val a θ ξ₁ s.toNNReal)))
        (Ici 0) s := by
      intro s hs
      let g_nem : ℝ → ℝ × ℝ := fun τ ↦ Nem ε_val a hval θ z_cur τ.toNNReal
      have hg_cont : Continuous g_nem :=
        (Nem ε_val a hval θ z_cur).continuous.comp continuous_real_toNNReal
      have hg_bd_all : ∀ τ : ℝ, ‖g_nem τ‖ ≤ ‖Nem ε_val a hval θ z_cur‖ :=
        fun τ ↦ (Nem ε_val a hval θ z_cur).norm_coe_le_norm τ.toNNReal
      let w_ext : ℝ → ℝ × ℝ := fun τ ↦
        NormedSpace.exp (τ • A) (P (ξ₁, 0)) +
          ContinuousLinearMap.lyapunovPerronIntegral A P g_nem τ
      have hw_ext_deriv : HasDerivAt w_ext (A (w_ext s) + g_nem s) s := by
        have h1 := (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s (P (ξ₁, 0)))
        have h2 := ContinuousLinearMap.hasDerivAt_lyapunovPerronIntegral hu_A hα_nn_pos
          hg_cont hg_bd_all s
        refine (h1.add h2).congr_deriv ?_
        simp only [w_ext, map_add, map_zero, add_zero, mul_apply_eq_comp]
        abel
      have heq_on : EqOn (fun τ : ℝ ↦ z_tail ε_val a θ ξ₁ τ.toNNReal) w_ext (Ici 0) := by
        intro τ hτ
        rw [hz_eq]
        have h := congrArg (fun u : ℝ≥0 →ᵇ (ℝ × ℝ) ↦ u τ.toNNReal) hcur_fix.symm
        dsimp only [Top] at h
        rw [FunLike.coe_add, Pi.add_apply,
          homStableCLM_eq_exp lam₁ lam₂ hlam₁ ξ₁ τ.toNNReal,
          ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
          Real.coe_toNNReal τ hτ] at h
        exact h
      have hz_within : HasDerivWithinAt (fun τ : ℝ ↦ z_tail ε_val a θ ξ₁ τ.toNNReal)
          (A (z_tail ε_val a θ ξ₁ s.toNNReal) +
            tailRraw X_H p₀ e g ε_val a θ s (z_tail ε_val a θ ξ₁ s.toNNReal)) (Ici 0) s := by
        have hd := hw_ext_deriv.hasDerivWithinAt.congr heq_on (heq_on hs)
        refine hd.congr_deriv ?_
        rw [← heq_on hs]
        have hgn : g_nem s = tailRraw X_H p₀ e g ε_val a θ s (z_tail ε_val a θ ξ₁ s.toNNReal) := by
          change R_cut ε_val a θ (s.toNNReal : ℝ) (z_cur s.toNNReal) = _
          dsimp only [z_cur, R_cut]
          rw [Real.coe_toNNReal s hs, ← hz_eq,
            TauCeti.radialRetraction_of_norm_le
              ((hpart_dec s.toNNReal).2.trans (by linarith [hr_loc_pos]))]
        rw [hgn]
      have ha_within : HasDerivWithinAt (fun τ : ℝ ↦ a (θ + τ))
          (X_H (a (θ + s)) + ε_val • g (θ + s) (a (θ + s))) (Ici 0) s :=
        ((ha_sol (θ + s)).comp_const_add θ s).hasDerivWithinAt
      have hez_within :=
        (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hz_within
      refine (ha_within.add hez_within).congr_deriv ?_
      rw [map_add]
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [tailRraw_def]
      dsimp only [X_H] at hconj ⊢
      rw [ContinuousLinearEquiv.apply_symm_apply,
        show e (A (z_tail ε_val a θ ξ₁ s.toNNReal)) =
          fderiv ℝ X_H p₀ (e (z_tail ε_val a θ ξ₁ s.toNNReal)) from (hconj _).symm, smul_sub]
      abel
    -- Weighted comparison with `C_diff`
    have hpart_diff_raw : ∀ ξ₁_0 ∈ Icc (-r_ξ) r_ξ, ∀ σ : ℝ≥0,
        ‖z_cur σ - (ContractingWith.fixedPoint _ (hTop_con 0 (fun _ ↦ p₀) hval_zero (0, ξ₁_0))) σ‖ ≤
          C_diff * (|ξ₁ - ξ₁_0| + ε_val) * Real.exp (-(α₀ / 2) * (σ : ℝ)) := by
      intro ξ₁_0 hξ₁_0 σ
      let z₀ := ContractingWith.fixedPoint _ (hTop_con 0 (fun _ ↦ p₀) hval_zero (0, ξ₁_0))
      have hz₀_fix : Top 0 (fun _ ↦ p₀) hval_zero ((0, ξ₁_0), z₀) = z₀ :=
        (hTop_con 0 (fun _ ↦ p₀) hval_zero (0, ξ₁_0)).fixedPoint_isFixedPt
      have hξ₀_abs : |ξ₁_0| ≤ r_ξ := abs_le.2 hξ₁_0
      have hz₀_dec : ∀ τ : ℝ≥0, ‖z₀ τ‖ ≤ 2 * r_ξ * Real.exp (-(α₀ / 2) * (τ : ℝ)) ∧
          ‖z₀ τ‖ ≤ r_loc / 2 := by
        intro τ
        have hd := hz_dec34 0 (fun _ ↦ p₀) hval_zero 0 ξ₁_0 τ
        have hexp_le : Real.exp (-(3 * α₀ / 4) * (τ : ℝ)) ≤ Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) τ.val_nonneg)
        have hexp1 : Real.exp (-(3 * α₀ / 4) * (τ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) τ.val_nonneg)
        refine ⟨hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hξ₀_abs (by norm_num))
          hexp_le (Real.exp_pos _).le (by positivity)), ?_⟩
        calc ‖z₀ τ‖ ≤ 2 * |ξ₁_0| * 1 :=
              hd.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
          _ ≤ 2 * (r_loc / 4) * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ₀_abs (by norm_num))
                zero_le_one
          _ = r_loc / 2 := by ring
      have hCdiff_nn : 0 ≤ C_diff := hCdiff_base_nn
      let B_Δ : ℝ := C_diff * (|ξ₁ - ξ₁_0| + ε_val)
      let S_Δ := expDecaySub z₀ B_Δ (α₀ / 2)
      have hz₀_mem : z₀ ∈ S_Δ := fun τ ↦ by
        rw [sub_self, norm_zero]
        have hB_nn : 0 ≤ B_Δ := mul_nonneg hCdiff_nn (add_nonneg (abs_nonneg _) hε.1)
        exact mul_nonneg hB_nn (Real.exp_pos _).le
      have hmaps_Δ : MapsTo (fun z ↦ Top ε_val a hval ((θ, ξ₁), z)) S_Δ S_Δ := by
        intro z hz τ
        change ‖Top ε_val a hval ((θ, ξ₁), z) τ - z₀ τ‖ ≤ B_Δ * Real.exp (-(α₀ / 2) * (τ : ℝ))
        conv_lhs => rw [← hz₀_fix]
        dsimp only [Top]
        have hsplit : (homStableCLM lam₁ hlam₁ ξ₁ + LP (Nem ε_val a hval θ z)) τ -
            (homStableCLM lam₁ hlam₁ ξ₁_0 + LP (Nem 0 (fun _ ↦ p₀) hval_zero 0 z₀)) τ =
            homStableCLM lam₁ hlam₁ (ξ₁ - ξ₁_0) τ +
              LP (Nem ε_val a hval θ z - Nem 0 (fun _ ↦ p₀) hval_zero 0 z₀) τ := by
          rw [map_sub (homStableCLM lam₁ hlam₁), map_sub LP]
          simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
          abel
        rw [hsplit]
        have hhom_bd : ‖homStableCLM lam₁ hlam₁ (ξ₁ - ξ₁_0) τ‖ ≤
            |ξ₁ - ξ₁_0| * Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
          norm_homStableCLM_apply_le_exp hlam₁
            (by linarith [min_le_left (-lam₁) lam₂] : α₀ / 2 ≤ -lam₁) (ξ₁ - ξ₁_0) τ
        have hforce_bd : ∀ s : ℝ, 0 ≤ s →
            ‖(Nem ε_val a hval θ z - Nem 0 (fun _ ↦ p₀) hval_zero 0 z₀) s.toNNReal‖ ≤
              ((α₀ / 16) * B_Δ + 2 * K_Δ * r_ξ * ε_val) * Real.exp (-(α₀ / 2) * s) := by
          intro s hs
          simp only [FunLike.coe_sub, Pi.sub_apply]
          dsimp only [Nem]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
            BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          have hstep1 : ‖R_cut ε_val a θ (s.toNNReal : ℝ) (z s.toNNReal) -
              R_cut ε_val a θ (s.toNNReal : ℝ) (z₀ s.toNNReal)‖ ≤
              (α₀ / 16) * B_Δ * Real.exp (-(α₀ / 2) * s) := by
            have hl := (hR_lip_cut ε_val hval.1 a hval.2.1 hval.2.2 θ (s.toNNReal : ℝ)).dist_le_mul
              (z s.toNNReal) (z₀ s.toNNReal)
            rw [dist_eq_norm, dist_eq_norm,
              Real.coe_toNNReal (α₀ / 16) (by positivity)] at hl
            have hz_s := hz s.toNNReal
            rw [Real.coe_toNNReal s hs] at hz_s
            exact (hl.trans (mul_le_mul_of_nonneg_left hz_s (by positivity))).trans_eq (by ring)
          have hstep2 : ‖R_cut ε_val a θ (s.toNNReal : ℝ) (z₀ s.toNNReal) -
              R_cut 0 (fun _ ↦ p₀) 0 (s.toNNReal : ℝ) (z₀ s.toNNReal)‖ ≤
              (2 * K_Δ * r_ξ * ε_val) * Real.exp (-(α₀ / 2) * s) := by
            have hz0_le_rloc : ‖z₀ s.toNNReal‖ ≤ r_loc :=
              (hz₀_dec s.toNNReal).2.trans (by linarith)
            dsimp only [R_cut]
            rw [TauCeti.radialRetraction_of_norm_le hz0_le_rloc]
            let ψ_Δ : (ℝ × ℝ) → ℝ × ℝ := fun w ↦
              tailRraw X_H p₀ e g ε_val a θ (s.toNNReal : ℝ) w -
                tailRraw X_H p₀ e g 0 (fun _ ↦ p₀) 0 (s.toNNReal : ℝ) w
            have ha_δ : ∀ t : ℝ, ‖a t - p₀‖ ≤ δ₀ / 4 := by
              intro t
              have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
                mul_le_mul_of_nonneg_left (hε.2.trans (min_le_left _ _)) hCγ.le
              exact (ha_bd t).trans (h1.trans_eq (by field_simp [hCγ.ne']))
            have ha_ball : ∀ t : ℝ, a t ∈ closedBall p₀ (δ₀ / 4) := fun t ↦ by
              simpa [mem_closedBall, dist_eq_norm] using ha_δ t
            have hp0_ball : ∀ _ : ℝ, p₀ ∈ closedBall p₀ (δ₀ / 4) :=
              fun _ ↦ mem_closedBall_self (by positivity)
            have hε_nn : 0 ≤ ε_val := hε.1
            have hK_nn : 0 ≤ K_Δ * ε_val := mul_nonneg hKΔ_base_nn hε_nn
            have hmv :=
              (convex_closedBall (0 : ℝ × ℝ) r_loc).norm_image_sub_le_of_norm_hasFDerivWithin_le
                (f := ψ_Δ) (C := K_Δ * ε_val)
                (f' := fun w ↦ tailDw X_H p₀ e g ε_val a θ (s.toNNReal : ℝ) w -
                  tailDw X_H p₀ e g 0 (fun _ ↦ p₀) 0 (s.toNNReal : ℝ) w)
                (fun w hw ↦ by
                  have hd1 := (hasFDerivAt_tailRraw hV_open hUV hX_c2 hp₀_mem hg_smooth
                    ha_sol ha_ball hw_ball (s.toNNReal : ℝ) hw).comp w
                    (hasFDerivAt_prodMk_right θ w)
                  have hd0 := (hasFDerivAt_tailRraw hV_open hUV hX_c2 hp₀_mem hg_smooth
                    hval_zero.2.1 hp0_ball hw_ball (s.toNNReal : ℝ) hw).comp w
                    (hasFDerivAt_prodMk_right 0 w)
                  exact (hd1.sub hd0).hasFDerivWithinAt.congr_fderiv
                    (ContinuousLinearMap.ext fun v ↦ by simp))
                (fun w hw ↦ by
                  have hbd_w := norm_tailDw_sub_unperturbed_le hMH_pos
                    (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.2)
                    hp₀_mem hg_d1 hε.1 ha_bd ha_δ hw_ball θ (s.toNNReal : ℝ) hw hw
                  rw [sub_self, norm_zero] at hbd_w
                  exact hbd_w.trans_eq (by
                    dsimp only [K_Δ, Ne_n, Nes_n]
                    ring))
                (mem_closedBall_self hr_loc_pos.le) (mem_closedBall_zero_iff.2 hz0_le_rloc)
            have hψ0 : ψ_Δ 0 = 0 := by simp [ψ_Δ]
            rw [hψ0, sub_zero, sub_zero] at hmv
            have hz0_s := (hz₀_dec s.toNNReal).1
            rw [Real.coe_toNNReal s hs] at hz0_s
            exact (hmv.trans (mul_le_mul_of_nonneg_left hz0_s hK_nn)).trans_eq (by ring)
          calc ‖R_cut ε_val a θ (s.toNNReal : ℝ) (z s.toNNReal) -
                  R_cut 0 (fun _ ↦ p₀) 0 (s.toNNReal : ℝ) (z₀ s.toNNReal)‖
              ≤ ‖R_cut ε_val a θ (s.toNNReal : ℝ) (z s.toNNReal) -
                  R_cut ε_val a θ (s.toNNReal : ℝ) (z₀ s.toNNReal)‖ +
                ‖R_cut ε_val a θ (s.toNNReal : ℝ) (z₀ s.toNNReal) -
                  R_cut 0 (fun _ ↦ p₀) 0 (s.toNNReal : ℝ) (z₀ s.toNNReal)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (α₀ / 16) * B_Δ * Real.exp (-(α₀ / 2) * s) +
                (2 * K_Δ * r_ξ * ε_val) * Real.exp (-(α₀ / 2) * s) :=
                add_le_add hstep1 hstep2
            _ = ((α₀ / 16) * B_Δ + 2 * K_Δ * r_ξ * ε_val) * Real.exp (-(α₀ / 2) * s) := by ring
        have hhalf_lt : α₀ / 2 < (α_nn : ℝ) := by
          rw [hα_coe]
          linarith
        have hlp_raw := ContinuousLinearMap.norm_lyapunovPerronIntegral_le_mul_exp hs_A hu_A
          (β := α₀ / 2) (by positivity) hhalf_lt hforce_bd (NNReal.coe_nonneg τ)
        rw [NNReal.coe_one, hα_coe] at hlp_raw
        have hlp_bd : ‖LP (Nem ε_val a hval θ z - Nem 0 (fun _ ↦ p₀) hval_zero 0 z₀) τ‖ ≤
            ((1 / 4) * B_Δ + (4 / α₀) * (2 * K_Δ * r_ξ) * ε_val) *
              Real.exp (-(α₀ / 2) * (τ : ℝ)) := by
          rw [ContinuousLinearMap.lyapunovPerronIntegralCLM_apply]
          have hcoef_eq : 2 * 1 * ((α₀ / 16) * B_Δ + 2 * K_Δ * r_ξ * ε_val) / (α₀ - α₀ / 2) =
              (1 / 4) * B_Δ + (4 / α₀) * (2 * K_Δ * r_ξ) * ε_val := by
            have hgap : α₀ - α₀ / 2 = α₀ / 2 := by ring
            rw [hgap]
            field_simp [hα₀_pos.ne']
            ring
          exact hlp_raw.trans_eq (by rw [hcoef_eq])
        have hcoef_le : |ξ₁ - ξ₁_0| + ((1 / 4) * B_Δ + (4 / α₀) * (2 * K_Δ * r_ξ) * ε_val) ≤
            B_Δ := by
          have hid :
              B_Δ - (|ξ₁ - ξ₁_0| + ((1 / 4) * B_Δ + (4 / α₀) * (2 * K_Δ * r_ξ) * ε_val)) =
              (1 / 2 + (6 / α₀) * (2 * K_Δ * r_ξ)) * |ξ₁ - ξ₁_0| +
                (3 / 2 + (2 / α₀) * (2 * K_Δ * r_ξ)) * ε_val := by
            dsimp only [B_Δ, C_diff]
            ring
          have hε_nn : 0 ≤ ε_val := hε.1
          have h2kr_nn : 0 ≤ 2 * K_Δ * r_ξ :=
            mul_nonneg (mul_nonneg zero_le_two hKΔ_base_nn) hr_ξ_pos.le
          have hpos_rem : 0 ≤ (1 / 2 + (6 / α₀) * (2 * K_Δ * r_ξ)) * |ξ₁ - ξ₁_0| +
              (3 / 2 + (2 / α₀) * (2 * K_Δ * r_ξ)) * ε_val :=
            add_nonneg
              (mul_nonneg (add_nonneg (by norm_num)
                (mul_nonneg (div_nonneg (by norm_num) hα₀_pos.le) h2kr_nn)) (abs_nonneg _))
              (mul_nonneg (add_nonneg (by norm_num)
                (mul_nonneg (div_nonneg (by norm_num) hα₀_pos.le) h2kr_nn)) hε_nn)
          linarith
        calc ‖homStableCLM lam₁ hlam₁ (ξ₁ - ξ₁_0) τ +
                LP (Nem ε_val a hval θ z - Nem 0 (fun _ ↦ p₀) hval_zero 0 z₀) τ‖
            ≤ (|ξ₁ - ξ₁_0| + ((1 / 4) * B_Δ + (4 / α₀) * (2 * K_Δ * r_ξ) * ε_val)) *
                Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
              ((norm_add_le _ _).trans (add_le_add hhom_bd hlp_bd)).trans_eq (by ring)
          _ ≤ B_Δ * Real.exp (-(α₀ / 2) * (τ : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le
      exact fixedPoint_mem_of_isClosed (hTop_con ε_val a hval (θ, ξ₁))
        (isClosed_expDecaySub z₀ B_Δ (α₀ / 2)) hz₀_mem hmaps_Δ σ
    have hpart_diff : ∀ ξ₁_0 ∈ Icc (-r_ξ) r_ξ, ∀ σ : ℝ≥0,
        ‖z_tail ε_val a θ ξ₁ σ - z_tail 0 (fun _ ↦ p₀) 0 ξ₁_0 σ‖ ≤
          C_tail * (|ξ₁ - ξ₁_0| + ε_val) * Real.exp (-(α₀ / 2) * (σ : ℝ)) := by
      intro ξ₁_0 hξ₁_0 σ
      rw [hz_eq, hz0_eq]
      exact (hpart_diff_raw ξ₁_0 hξ₁_0 σ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (abs_nonneg _) hε.1))
        (Real.exp_pos _).le)
    -- Joint Fréchet derivative `Dz` and variational decay
    have hexists_fderiv : ∀ ε' (a' : ℝ → ℝ × ℝ) (hval' : ValidAnchor ε' a'),
        (∀ t : ℝ, ‖X_H (a' t) + ε' • g t (a' t)‖ ≤ C_γ * ε') →
        (∃ a₂' : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt (fun τ ↦ X_H (a' τ) + ε' • g τ (a' τ)) (a₂' t) t) ∧
          (∀ t : ℝ, ‖a₂' t‖ ≤ C_γ * ε')) →
        ∀ θ' : ℝ, ∀ ξ' ∈ Icc (-r_ξ) r_ξ,
          ∃ (v_θ' : ℝ≥0 →ᵇ (ℝ × ℝ)) (φ_x' : ℝ≥0 →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
            (Dz' : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ))),
            (∀ σ : ℝ≥0, φ_x' σ = tailDw X_H p₀ e g ε' a' θ' (σ : ℝ)
              ((ContractingWith.fixedPoint _ (hTop_con ε' a' hval' (θ', ξ'))) σ)) ∧
            HasFDerivAt (fun p : ℝ × ℝ ↦
              ContractingWith.fixedPoint _ (hTop_con ε' a' hval' p)) Dz' (θ', ξ') ∧
            (∀ δθ δξ : ℝ, Dz' (δθ, δξ) =
              homStableCLM lam₁ hlam₁ δξ +
                LP (δθ • v_θ' + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x' (Dz' (δθ, δξ)))) ∧
            (∀ δθ δξ : ℝ, ∀ σ : ℝ≥0,
              ‖Dz' (δθ, δξ) σ‖ ≤
                C_var * (|δξ| + ε' * |δθ|) * Real.exp (-(α₀ / 2) * (σ : ℝ))) := by
      intro ε' a' hval' ha'_d1 ⟨a₂', ha'_d2_deriv, ha'_d2_bd⟩ θ' ξ' hξ'
      let z' := ContractingWith.fixedPoint _ (hTop_con ε' a' hval' (θ', ξ'))
      have hε'_nn : 0 ≤ ε' := hval'.1.1
      have hξ'_abs : |ξ'| ≤ r_ξ := abs_le.2 hξ'
      have hz'_dec : ∀ σ : ℝ≥0, ‖z' σ‖ ≤ 2 * r_ξ * Real.exp (-(α₀ / 2) * (σ : ℝ)) ∧
          ‖z' σ‖ ≤ r_loc / 2 := by
        intro σ
        have hd := hz_dec34 ε' a' hval' θ' ξ' σ
        have hexp_le : Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ≤ Real.exp (-(α₀ / 2) * (σ : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) σ.val_nonneg)
        have hexp1 : Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
        refine ⟨hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hξ'_abs (by norm_num))
          hexp_le (Real.exp_pos _).le (by positivity)), ?_⟩
        calc ‖z' σ‖ ≤ 2 * |ξ'| * 1 :=
              hd.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
          _ ≤ 2 * (r_loc / 4) * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ'_abs (by norm_num))
                zero_le_one
          _ = r_loc / 2 := by ring
      have ha'_ball : ∀ t : ℝ, a' t ∈ closedBall p₀ (δ₀ / 4) := by
        intro t
        rw [mem_closedBall, dist_eq_norm]
        have h1 : C_γ * ε' ≤ C_γ * (δ₀ / (4 * C_γ)) :=
          mul_le_mul_of_nonneg_left (hval'.1.2.trans (min_le_left _ _)) hCγ.le
        exact (hval'.2.2 t).trans (h1.trans_eq (by field_simp [hCγ.ne']))
      have hg_lip2 : ∀ t₁ t₂ : ℝ, ∀ u₁ ∈ closedBall p₀ δ₀, ∀ u₂ ∈ closedBall p₀ δ₀,
          ‖fderiv ℝ (Function.uncurry g) (t₁, u₁) - fderiv ℝ (Function.uncurry g) (t₂, u₂)‖ ≤
            M_g * (|t₁ - t₂| + ‖u₁ - u₂‖) :=
        fun t₁ t₂ u₁ hu₁ u₂ hu₂ ↦
          (uncurry_perturbation_lipschitz_bounds hV_open hUV hg_smooth hMg hg_d1 hg_d2
            hp₀_mem hu₁ hu₂).2
      have hvθ_pt : ∀ σ : ℝ≥0, ‖tailDθ X_H e g ε' a' θ' (σ : ℝ) (z' σ)‖ ≤
          2 * K_θ * r_ξ * ε' * Real.exp (-(α₀ / 2) * (σ : ℝ)) := by
        intro σ
        have h1 := norm_tailDθ_le hMH_pos
          (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.2)
          hp₀_mem hMg hg_lip2 hval'.1.1 hval'.1.2 hCγ ha'_ball ha'_d1 hw_ball θ' (σ : ℝ)
          (mem_closedBall_zero_iff.2 ((hz'_dec σ).2.trans (by linarith)))
        have hKθ_nn : 0 ≤ K_θ * ε' := mul_nonneg hKθ_base_nn hε'_nn
        calc ‖tailDθ X_H e g ε' a' θ' (σ : ℝ) (z' σ)‖
            ≤ (K_θ * ε') * ‖z' σ‖ := h1
          _ ≤ (K_θ * ε') * (2 * r_ξ * Real.exp (-(α₀ / 2) * (σ : ℝ))) :=
              mul_le_mul_of_nonneg_left (hz'_dec σ).1 hKθ_nn
          _ = 2 * K_θ * r_ξ * ε' * Real.exp (-(α₀ / 2) * (σ : ℝ)) := by ring
      have ha'_cont : Continuous a' :=
        continuous_iff_continuousAt.2 fun t ↦ (hval'.2.1 t).continuousAt
      have hva'_cont : Continuous (fun t : ℝ ↦ X_H (a' t) + ε' • g t (a' t)) :=
        continuous_iff_continuousAt.2 fun t ↦ (ha'_d2_deriv t).continuousAt
      have hdX_c1 : ContDiffOn ℝ 1 (fderiv ℝ X_H) V := hX_c2.fderiv_of_isOpen hV_open (by norm_num)
      have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
      have hdg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
        hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
      have ha'_shift : Continuous (fun σ : ℝ≥0 ↦ a' (θ' + (σ : ℝ))) :=
        ha'_cont.comp (continuous_const.add NNReal.continuous_coe)
      have haw'_cont : Continuous (fun σ : ℝ≥0 ↦ a' (θ' + (σ : ℝ)) + e (z' σ)) :=
        ha'_shift.add ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp z'.continuous)
      have ha'_V : ∀ σ : ℝ≥0, a' (θ' + (σ : ℝ)) ∈ V := fun σ ↦
        hUV (subset_closure (hp₀_mem (closedBall_subset_closedBall (by linarith) (ha'_ball _))))
      have haw'_V : ∀ σ : ℝ≥0, a' (θ' + (σ : ℝ)) + e (z' σ) ∈ V := by
        intro σ
        have h1 : ‖a' (θ' + (σ : ℝ)) - p₀‖ ≤ δ₀ / 4 := by
          simpa [mem_closedBall, dist_eq_norm] using ha'_ball (θ' + (σ : ℝ))
        have h2 : ‖e (z' σ)‖ ≤ δ₀ / 4 :=
          hw_ball _ (mem_closedBall_zero_iff.2 ((hz'_dec σ).2.trans (by linarith)))
        have hsum : ‖a' (θ' + (σ : ℝ)) + e (z' σ) - p₀‖ ≤ δ₀ := by
          calc ‖a' (θ' + (σ : ℝ)) + e (z' σ) - p₀‖
              = ‖(a' (θ' + (σ : ℝ)) - p₀) + e (z' σ)‖ := by
                congr 1
                abel
            _ ≤ ‖a' (θ' + (σ : ℝ)) - p₀‖ + ‖e (z' σ)‖ := norm_add_le _ _
            _ ≤ δ₀ / 4 + δ₀ / 4 := add_le_add h1 h2
            _ ≤ δ₀ := by linarith
        exact hUV (subset_closure (hp₀_mem (by rwa [mem_closedBall, dist_eq_norm])))
      have ht'_cont : Continuous (fun σ : ℝ≥0 ↦ θ' + (σ : ℝ)) :=
        continuous_const.add NNReal.continuous_coe
      have hdX1_cont := hdX_c1.continuousOn.comp_continuous haw'_cont haw'_V
      have hdX0_cont := hdX_c1.continuousOn.comp_continuous ha'_shift ha'_V
      have hdg1_cont := hdg_c1.continuousOn.comp_continuous (ht'_cont.prodMk haw'_cont)
        (fun σ ↦ ⟨trivial, haw'_V σ⟩)
      have hdg0_cont := hdg_c1.continuousOn.comp_continuous (ht'_cont.prodMk ha'_shift)
        (fun σ ↦ ⟨trivial, ha'_V σ⟩)
      have hva'_shift : Continuous (fun σ : ℝ≥0 ↦
          X_H (a' (θ' + (σ : ℝ))) + ε' • g (θ' + (σ : ℝ)) (a' (θ' + (σ : ℝ)))) :=
        hva'_cont.comp ht'_cont
      have hvθ_cont : Continuous (fun σ : ℝ≥0 ↦ tailDθ X_H e g ε' a' θ' (σ : ℝ) (z' σ)) :=
        (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp
          (((hdX1_cont.sub hdX0_cont).clm_apply hva'_shift).add
            (((hdg1_cont.sub hdg0_cont).clm_apply
              (continuous_const.prodMk hva'_shift)).const_smul ε'))
      let v_θ' : ℝ≥0 →ᵇ (ℝ × ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun σ : ℝ≥0 ↦ tailDθ X_H e g ε' a' θ' (σ : ℝ) (z' σ)) hvθ_cont
        (2 * K_θ * r_ξ * ε')
        (fun σ ↦ by
          have hexp1 : Real.exp (-(α₀ / 2) * (σ : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
          have hK_nn : 0 ≤ 2 * K_θ * r_ξ * ε' :=
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hKθ_base_nn) hr_ξ_pos.le) hε'_nn
          exact ((hvθ_pt σ).trans (mul_le_mul_of_nonneg_left hexp1 hK_nn)).trans_eq (mul_one _))
      have hφx_cont : Continuous (fun σ : ℝ≥0 ↦ tailDw X_H p₀ e g ε' a' θ' (σ : ℝ) (z' σ)) := by
        let postL := ContinuousLinearMap.compSL (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) (RingHom.id ℝ)
          (RingHom.id ℝ) (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        let preR := (ContinuousLinearMap.compSL (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) (RingHom.id ℝ)
          (RingHom.id ℝ)).flip (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        let preInr := (ContinuousLinearMap.compSL (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
          (RingHom.id ℝ) (RingHom.id ℝ)).flip (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
        exact postL.continuous.comp (preR.continuous.comp
          ((hdX1_cont.sub continuous_const).add
            ((preInr.continuous.comp hdg1_cont).const_smul ε')))
      have hφx_bd : ∀ σ : ℝ≥0, ‖tailDw X_H p₀ e g ε' a' θ' (σ : ℝ) (z' σ)‖ ≤ α₀ / 32 :=
        fun σ ↦ hDw_small ε' hval'.1 a' hval'.2.2 θ' (σ : ℝ) (z' σ)
          (mem_closedBall_zero_iff.2 ((hz'_dec σ).2.trans (by linarith)))
      let φ_x' : ℝ≥0 →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun σ : ℝ≥0 ↦ tailDw X_H p₀ e g ε' a' θ' (σ : ℝ) (z' σ)) hφx_cont (α₀ / 32) hφx_bd
      have hφx'_bd : ∀ σ : ℝ≥0, ‖φ_x' σ‖ ≤ α₀ / 32 := fun σ ↦ by
        dsimp only [φ_x']
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact hφx_bd σ
      let A_Nem_θ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v_θ'
      let A_Nem_z : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
        BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x'
      let A_P' : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)) :=
        (homStableCLM lam₁ hlam₁).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) + LP.comp A_Nem_θ
      let A_X' : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)) := LP.comp A_Nem_z
      have hAX'_norm : ‖A_X'‖ ≤ (1 / 2 : ℝ≥0) := by
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        have hφ_norm : ‖φ_x'‖ ≤ α₀ / 32 :=
          (BoundedContinuousFunction.norm_le (by positivity)).2 hφx'_bd
        have hAz_norm : ‖A_Nem_z‖ ≤ α₀ / 32 :=
          (BoundedContinuousFunction.norm_applyCLM_apply_le φ_x').trans hφ_norm
        calc ‖LP.comp A_Nem_z‖ ≤ ‖LP‖ * ‖A_Nem_z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (2 / α₀) * (α₀ / 32) := mul_le_mul hLP_norm hAz_norm (norm_nonneg _) (by positivity)
          _ = 1 / 16 := by
              field_simp [hα₀_pos.ne']
              ring
          _ ≤ 1 / 2 := by norm_num
      let L_q : ℝ := Nes_n * (2 * M_H * C_γ * ε_tail +
        2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
        2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail)) +
        Nes_n * ((M_H * (C_γ * ε_tail + Ne_n) +
          ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n) + 1
      have hLq_pos : 0 < L_q := by
        have hεt_nn : 0 ≤ ε_tail := hε_tail_pos.le
        have hcγ_nn : 0 ≤ C_γ * ε_tail := mul_nonneg hCγ.le hεt_nn
        have hmh_nn : 0 ≤ 2 * M_H * C_γ * ε_tail :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hCγ.le) hεt_nn
        have hmg_nn : 0 ≤ 2 * ε_tail * M_g :=
          mul_nonneg (mul_nonneg zero_le_two hεt_nn) hMg
        have h1 : 0 ≤ 2 * M_H * C_γ * ε_tail +
            2 * M_H * C_γ * ε_tail * (C_γ * ε_tail + Ne_n) +
            2 * ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n) * (2 + C_γ * ε_tail) :=
          add_nonneg (add_nonneg hmh_nn (mul_nonneg hmh_nn (add_nonneg hcγ_nn hNe_nn)))
            (mul_nonneg (mul_nonneg hmg_nn (add_nonneg (add_nonneg zero_le_one hcγ_nn) hNe_nn))
              (add_nonneg zero_le_two hcγ_nn))
        have h2 : 0 ≤ (M_H * (C_γ * ε_tail + Ne_n) +
            ε_tail * M_g * (1 + C_γ * ε_tail + Ne_n)) * Ne_n :=
          mul_nonneg (add_nonneg (mul_nonneg hMH_pos.le (add_nonneg hcγ_nn hNe_nn))
            (mul_nonneg (mul_nonneg hεt_nn hMg)
              (add_nonneg (add_nonneg zero_le_one hcγ_nn) hNe_nn))) hNe_nn
        exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg hNes_nn h1) (mul_nonneg hNes_nn h2)) zero_lt_one
      have hNem_fderiv : HasFDerivAt
          (fun pz : (ℝ × ℝ) × (ℝ≥0 →ᵇ (ℝ × ℝ)) ↦ Nem ε' a' hval' pz.1.1 pz.2)
          (A_Nem_θ.coprod A_Nem_z) ((θ', ξ'), z') :=
        hasFDerivAt_tailNem_of_sq hr_loc_pos hLq_pos
          (fun θ z σ ↦ by
            dsimp only [Nem, R_cut]
            rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup])
          (fun σ ↦ (hz'_dec σ).2)
          (fun σ ↦ by
            dsimp only [v_θ']
            rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup])
          (fun σ ↦ by
            dsimp only [φ_x']
            rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup])
          (fun σ δθ δz_σ hδθ hδz_n ↦ by
            have hz_n : ‖z' σ‖ ≤ r_loc / 2 := (hz'_dec σ).2
            have hball_sub : ∀ q ∈ closedBall (θ', z' σ) (r_loc / 4),
                q.2 ∈ closedBall (0 : ℝ × ℝ) (7 * r_loc / 8) := by
              intro q hq
              rw [mem_closedBall_zero_iff]
              have hq2 : ‖q.2 - z' σ‖ ≤ r_loc / 4 := by
                have hdq : ‖q - (θ', z' σ)‖ ≤ r_loc / 4 := by
                  simpa [mem_closedBall, dist_eq_norm] using hq
                exact (le_max_right _ _).trans hdq
              calc ‖q.2‖ = ‖z' σ + (q.2 - z' σ)‖ := by
                    congr 1
                    abel
                _ ≤ ‖z' σ‖ + ‖q.2 - z' σ‖ := norm_add_le _ _
                _ ≤ r_loc / 2 + r_loc / 4 := add_le_add hz_n hq2
                _ ≤ 7 * r_loc / 8 := by linarith
            have hpt_in : (θ' + δθ, z' σ + δz_σ) ∈ closedBall (θ', z' σ) (r_loc / 4) := by
              rw [mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left,
                add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs]
              exact max_le (hδθ.trans (by linarith)) (hδz_n.trans (by linarith))
            have hsq := norm_image_sub_fderiv_le_sq
              (f := fun q : ℝ × (ℝ × ℝ) ↦ tailRraw X_H p₀ e g ε' a' q.1 (σ : ℝ) q.2)
              (f' := fun q ↦ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
                (tailDθ X_H e g ε' a' q.1 (σ : ℝ) q.2)).coprod
                  (tailDw X_H p₀ e g ε' a' q.1 (σ : ℝ) q.2))
              (x₀ := (θ', z' σ)) (R := r_loc / 4) (L := L_q) hLq_pos.le
              (fun q hq ↦ hasFDerivAt_tailRraw hV_open hUV hX_c2 hp₀_mem hg_smooth
                hval'.2.1 ha'_ball hw_ball_74 (σ : ℝ) (hball_sub q hq))
              (fun q hq ↦ lip_tailFDeriv hMH_pos
                (fun x hx ↦ (hMH_bd x hx).2.2.2.2.2.1)
                (fun q₀ r₀ hb x hx y hy ↦ (hMH_lip q₀ r₀ hb x hx y hy).2.2.2.2)
                hδ₀ hp₀_mem hMg hg_d1 hg_lip2 hval'.1.1 hval'.1.2 hCγ hval'.2.1 ha'_ball
                ha'_d1 ha'_d2_deriv ha'_d2_bd hw_ball_74 (σ : ℝ) (hball_sub q hq)
                (hball_sub (θ', z' σ)
                  (mem_closedBall_self (div_nonneg hr_loc_pos.le (by norm_num)))))
              hpt_in
            have hsub_pt : (θ' + δθ, z' σ + δz_σ) - (θ', z' σ) = (δθ, δz_σ) :=
              Prod.ext (by simp) (by simp)
            rw [hsub_pt] at hsq
            simpa only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.id_apply] using hsq)
      have hTop_fderiv : HasFDerivAt (Top ε' a' hval') (A_P'.coprod A_X') ((θ', ξ'), z') := by
        have h1 :=
          ((homStableCLM lam₁ hlam₁).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp
            ((θ', ξ'), z') (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ≥0 →ᵇ (ℝ × ℝ))).hasFDerivAt
        have h2 := LP.hasFDerivAt.comp ((θ', ξ'), z') hNem_fderiv
        exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun dp ↦ by
          rcases dp with ⟨⟨δθ, δξ⟩, δz⟩
          simp only [A_P', A_X', add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', map_add]
          abel)
      have hTop_p_deriv : HasFDerivAt (fun p : ℝ × ℝ ↦ Top ε' a' hval' (p, z')) A_P' (θ', ξ') := by
        have hd := hTop_fderiv.comp (θ', ξ') (hasFDerivAt_prodMk_left (𝕜 := ℝ) (θ', ξ') z')
        exact hd.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
            ContinuousLinearMap.coprod_apply, map_zero, add_zero])
      have hlip_p : ∀ᶠ p in 𝓝 (θ', ξ'),
          ‖Top ε' a' hval' (p, z') - Top ε' a' hval' ((θ', ξ'), z')‖ ≤
            (‖A_P'‖ + 1) * ‖p - (θ', ξ')‖ := by
        have ho := Asymptotics.isLittleO_iff.1
          (hasFDerivAt_iff_isLittleO_nhds_zero.1 hTop_p_deriv) zero_lt_one
        have hshift : Tendsto (fun dp : ℝ × ℝ ↦ dp - (θ', ξ')) (𝓝 (θ', ξ')) (𝓝 0) := by
          have h0 := (tendsto_id (x := 𝓝 (θ', ξ'))).sub (tendsto_const_nhds (x := (θ', ξ')))
          rwa [sub_self] at h0
        filter_upwards [hshift.eventually ho] with p hp
        have hpt : (θ', ξ') + (p - (θ', ξ')) = p := add_sub_cancel _ _
        change ‖Top ε' a' hval' ((θ', ξ') + (p - (θ', ξ')), z') -
          Top ε' a' hval' ((θ', ξ'), z') - A_P' (p - (θ', ξ'))‖ ≤
          1 * ‖p - (θ', ξ')‖ at hp
        rw [hpt, one_mul] at hp
        calc ‖Top ε' a' hval' (p, z') - Top ε' a' hval' ((θ', ξ'), z')‖
            ≤ ‖A_P' (p - (θ', ξ'))‖ +
                ‖Top ε' a' hval' (p, z') - Top ε' a' hval' ((θ', ξ'), z') -
                  A_P' (p - (θ', ξ'))‖ := norm_le_insert' _ _
          _ ≤ ‖A_P'‖ * ‖p - (θ', ξ')‖ + ‖p - (θ', ξ')‖ := add_le_add (A_P'.le_opNorm _) hp
          _ = (‖A_P'‖ + 1) * ‖p - (θ', ξ')‖ := by ring
      obtain ⟨Dz', hDz'_deriv, hDz'_fix, _⟩ := hasFDerivAt_fixedPoint_of_contracting
        (hT := hTop_con ε' a' hval') (add_nonneg (norm_nonneg _) zero_le_one)
        hlip_p hAX'_norm hTop_fderiv
      have hDz_id' : ∀ δθ δξ : ℝ, Dz' (δθ, δξ) =
          homStableCLM lam₁ hlam₁ δξ +
            LP (δθ • v_θ' + BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x' (Dz' (δθ, δξ))) := by
        intro δθ δξ
        have hf := hDz'_fix (δθ, δξ)
        dsimp only [A_P', A_X', A_Nem_θ, A_Nem_z] at hf
        simpa only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ← map_add LP, add_assoc] using hf
      have hvθ'_pt : ∀ σ : ℝ≥0,
          ‖v_θ' σ‖ ≤ 2 * K_θ * r_ξ * ε' * Real.exp (-(α₀ / 2) * (σ : ℝ)) := fun σ ↦ by
        dsimp only [v_θ']
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact hvθ_pt σ
      have hφx'_eq : ∀ σ : ℝ≥0, φ_x' σ = tailDw X_H p₀ e g ε' a' θ' (σ : ℝ)
          ((ContractingWith.fixedPoint _ (hTop_con ε' a' hval' (θ', ξ'))) σ) := fun σ ↦ by
        dsimp only [φ_x']
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      refine ⟨v_θ', φ_x', Dz', hφx'_eq, hDz'_deriv, hDz_id',
        fun δθ δξ σ ↦ norm_tail_variational_fp_le hlam₁ hlam₂ hLP_norm hLP_exp
          hKθ_base_nn hr_ξ_pos.le hε'_nn hvθ'_pt hφx'_bd (hDz_id' δθ δξ) σ⟩
    obtain ⟨_, φ_x, Dz, hφx_eq, hDz_fp, hDz_id, hDz_dec⟩ :=
      hexists_fderiv ε_val a hval ha_d1 ⟨a₂, ha_d2_deriv, ha_d2_bd⟩ θ ξ₁ hξ₁
    have hDz_ztail : HasFDerivAt (fun p : ℝ × ℝ ↦ z_tail ε_val a p.1 p.2) Dz (θ, ξ₁) :=
      hDz_fp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ hz_eq p.1 p.2)
    refine ⟨hpart_dec, hpart_init, hpart_ode, hpart_diff, Dz, hDz_ztail,
      fun δθ δξ σ ↦ (hDz_dec δθ δξ σ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (add_nonneg (abs_nonneg _) (mul_nonneg hε.1 (abs_nonneg _)))) (Real.exp_pos _).le),
      fun ξ₁_0 hξ₁_0 Dz₀ hDz₀ ↦ ?_⟩
    have ha0_d1 : ∀ t : ℝ, ‖X_H p₀ + (0 : ℝ) • g t p₀‖ ≤ C_γ * 0 := fun t ↦ by
      dsimp only [X_H]
      simp [hX_p₀]
    have ha0_d2 : ∃ a₂_0 : ℝ → ℝ × ℝ,
        (∀ t : ℝ, HasDerivAt (fun τ ↦ X_H p₀ + (0 : ℝ) • g τ p₀) (a₂_0 t) t) ∧
        (∀ t : ℝ, ‖a₂_0 t‖ ≤ C_γ * 0) := by
      refine ⟨fun _ ↦ 0, fun t ↦ ?_, fun _ ↦ by simp⟩
      have hc : (fun τ : ℝ ↦ X_H p₀ + (0 : ℝ) • g τ p₀) = fun _ ↦ 0 := by
        funext τ
        dsimp only [X_H]
        simp [hX_p₀]
      rw [hc]
      exact hasDerivAt_const t 0
    obtain ⟨_, φ_x0, Dz₀', hφx0_eq, hDz₀'_fp, hDz₀'_id, hDz₀'_dec⟩ :=
      hexists_fderiv 0 (fun _ ↦ p₀) hval_zero ha0_d1 ha0_d2 0 ξ₁_0 hξ₁_0
    have hDz₀'_ztail : HasFDerivAt (fun p : ℝ × ℝ ↦ z_tail 0 (fun _ ↦ p₀) p.1 p.2)
        Dz₀' (0, ξ₁_0) :=
      hDz₀'_fp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ hz0_eq p.1 p.2)
    rw [hDz₀.unique hDz₀'_ztail]
    let u₁ := Dz (0, 1)
    let u₀ := Dz₀' (0, 1)
    have hu₁_eq : u₁ = homStableCLM lam₁ hlam₁ 1 +
        LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x u₁) := by
      simpa only [u₁, zero_smul, zero_add] using hDz_id 0 1
    have hu₀_eq : u₀ = homStableCLM lam₁ hlam₁ 1 +
        LP (BoundedContinuousFunction.applyCLM (𝕜 := ℝ) φ_x0 u₀) := by
      simpa only [u₀, zero_smul, zero_add] using hDz₀'_id 0 1
    have hφ_diff : ‖φ_x - φ_x0‖ ≤ K_x * (|ξ₁ - ξ₁_0| + ε_val) := by
      have hKx_nn : 0 ≤ K_x * (|ξ₁ - ξ₁_0| + ε_val) :=
        mul_nonneg hKx_base_nn (add_nonneg (abs_nonneg _) hε.1)
      refine (BoundedContinuousFunction.norm_le hKx_nn).2 fun σ ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply, hφx_eq σ, hφx0_eq σ]
      let z₁_σ := z_cur σ
      let z₀_σ := (ContractingWith.fixedPoint _ (hTop_con 0 (fun _ ↦ p₀) hval_zero (0, ξ₁_0))) σ
      have hz_diff_σ : ‖z₁_σ - z₀_σ‖ ≤ C_diff * (|ξ₁ - ξ₁_0| + ε_val) := by
        have hd := hpart_diff_raw ξ₁_0 hξ₁_0 σ
        have hexp1 : Real.exp (-(α₀ / 2) * (σ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
        have hC_nn : 0 ≤ C_diff * (|ξ₁ - ξ₁_0| + ε_val) :=
          mul_nonneg hCdiff_base_nn (add_nonneg (abs_nonneg _) hε.1)
        exact (hd.trans (mul_le_mul_of_nonneg_left hexp1 hC_nn)).trans_eq (mul_one _)
      have ha_δ : ∀ t : ℝ, ‖a t - p₀‖ ≤ δ₀ / 4 := by
        intro t
        have h1 : C_γ * ε_val ≤ C_γ * (δ₀ / (4 * C_γ)) :=
          mul_le_mul_of_nonneg_left (hε.2.trans (min_le_left _ _)) hCγ.le
        exact (ha_bd t).trans (h1.trans_eq (by field_simp [hCγ.ne']))
      have hz₁_n : ‖z₁_σ‖ ≤ r_loc := by
        have h := (hpart_dec σ).2
        rw [hz_eq] at h
        exact h.trans (by linarith)
      have hz₀_n : ‖z₀_σ‖ ≤ r_loc := by
        have hd := hz_dec34 0 (fun _ ↦ p₀) hval_zero 0 ξ₁_0 σ
        have hexp1 : Real.exp (-(3 * α₀ / 4) * (σ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
        have hξ₀_abs : |ξ₁_0| ≤ r_ξ := abs_le.2 hξ₁_0
        calc ‖z₀_σ‖ ≤ 2 * |ξ₁_0| * 1 :=
              hd.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
          _ ≤ 2 * (r_loc / 4) * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ₀_abs (by norm_num))
                zero_le_one
          _ ≤ r_loc := by linarith
      have hbd_dw := norm_tailDw_sub_unperturbed_le hMH_pos
        (fun q r hb x hx y hy ↦ (hMH_lip q r hb x hx y hy).2.2.2.2)
        hp₀_mem hg_d1 hε.1 ha_bd ha_δ hw_ball θ (σ : ℝ)
        (mem_closedBall_zero_iff.2 hz₁_n) (mem_closedBall_zero_iff.2 hz₀_n)
      have hmono :
          Nes_n * ((M_H * (C_γ * ε_val + Ne_n * ‖z₁_σ - z₀_σ‖) + M_g * ε_val) * Ne_n) ≤
          Nes_n * ((M_H * (C_γ * ε_val + Ne_n * (C_diff * (|ξ₁ - ξ₁_0| + ε_val))) +
            M_g * ε_val) * Ne_n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (add_le_add
              (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_diff_σ hNe_nn)) hMH_pos.le)
              le_rfl)
            hNe_nn)
          hNes_nn
      have hcoef_kx :
          Nes_n * ((M_H * (C_γ * ε_val + Ne_n * (C_diff * (|ξ₁ - ξ₁_0| + ε_val))) +
            M_g * ε_val) * Ne_n) ≤ K_x * (|ξ₁ - ξ₁_0| + ε_val) := by
        have hid : K_x * (|ξ₁ - ξ₁_0| + ε_val) -
            Nes_n * ((M_H * (C_γ * ε_val + Ne_n * (C_diff * (|ξ₁ - ξ₁_0| + ε_val))) +
              M_g * ε_val) * Ne_n) =
            Nes_n * (M_H * C_γ + M_g) * Ne_n * |ξ₁ - ξ₁_0| := by
          dsimp only [K_x]
          ring
        have hpos_rem : 0 ≤ Nes_n * (M_H * C_γ + M_g) * Ne_n * |ξ₁ - ξ₁_0| :=
          mul_nonneg (mul_nonneg (mul_nonneg hNes_nn
            (add_nonneg (mul_nonneg hMH_pos.le hCγ.le) hMg)) hNe_nn) (abs_nonneg _)
        linarith
      exact (hbd_dw.trans hmono).trans hcoef_kx
    have hu₀_norm : ‖u₀‖ ≤ C_var := by
      refine (BoundedContinuousFunction.norm_le hCvar_base_nn).2 fun σ ↦ ?_
      have hd := hDz₀'_dec 0 1 σ
      rw [abs_one, zero_mul, add_zero, mul_one] at hd
      have hexp1 : Real.exp (-(α₀ / 2) * (σ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.val_nonneg)
      exact (hd.trans (mul_le_mul_of_nonneg_left hexp1 hCvar_base_nn)).trans_eq (mul_one _)
    have hφx_pt : ∀ σ : ℝ≥0, ‖φ_x σ‖ ≤ α₀ / 32 := fun σ ↦ by
      rw [hφx_eq σ]
      have hz_n : ‖z_cur σ‖ ≤ r_loc := by
        have h := (hpart_dec σ).2
        rw [hz_eq] at h
        exact h.trans (by linarith)
      exact hDw_small ε_val hε a ha_bd θ (σ : ℝ) (z_cur σ) (mem_closedBall_zero_iff.2 hz_n)
    have h1 := norm_tail_variational_sub_le hα₀_pos hLP_norm
      (mul_nonneg hKx_base_nn (add_nonneg (abs_nonneg _) hε.1))
      hu₁_eq hu₀_eq hφx_pt hφ_diff hu₀_norm
    have hu_dx : ‖u₁ - u₀‖ ≤ C_dx * (|ξ₁ - ξ₁_0| + ε_val) := by
      have h1' : ‖u₁ - u₀‖ ≤ (4 / α₀) * K_x * C_var * (|ξ₁ - ξ₁_0| + ε_val) :=
        h1.trans_eq (by ring)
      have hle_cdx : (4 / α₀) * K_x * C_var ≤ C_dx := by
        dsimp only [C_dx]
        linarith
      exact h1'.trans (mul_le_mul_of_nonneg_right hle_cdx (add_nonneg (abs_nonneg _) hε.1))
    exact hu_dx.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (add_nonneg (abs_nonneg _) hε.1))

end Dynamics
