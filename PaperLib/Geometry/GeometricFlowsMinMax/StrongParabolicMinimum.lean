module

public import PaperLib.Geometry.GeometricFlowsMinMax.ChartEucOperators

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Strong Parabolic Minimum Principle and Strict Scalar Curvature Positivity

Building on `PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum` and
`PaperLib.Geometry.GeometricFlowsMinMax.ChartEucOperators`, this module proves the strong
parabolic minimum principle on compact connected boundaryless smooth Riemannian manifolds under
standard Lean axioms and applies it to scalar curvature along Ricci flow and Yamabe flow.

## Main declarations

* `Manifold.parabolic_pos_of_nonneg_of_ge_mul_laplaceBeltrami`: if `u ≥ 0` on `[a, b] × M`
  (`a < b`, `M` connected boundaryless) satisfies
  `∂_t u ≥ α(t, x) Δ_{g(t)} u + ⟪X_t, ∇_{g(t)} u⟫_{g(t)} + c(t, x) u` on `(a, b] × M` with
  continuous `α > 0`, bounded `X`, `c ≥ -γ`, and `u(a, x₀) > 0` at some point `x₀`, then
  `u(t, x) > 0` for all `t ∈ (a, b]` and all `x : M`.
* `Manifold.ricciFlow_scalarCurvature_gt_of_ge_and_ne`: if `R(a, ·) ≥ m ≥ 0` and `R(a, x₀) > m`,
  then `R(t, x) > m` for all `t ∈ (a, b]` and all `x : M`.
* `Manifold.ricciFlow_scalarCurvature_pos_of_nonneg_and_ne`: if `R(a, ·) ≥ 0` and `R(a, x₀) > 0`,
  then `R(t, x) > 0` for all `t ∈ (a, b]` and all `x : M`.
* `Manifold.IsSmoothYamabeFlowOn.scalarCurvature_pos_of_nonneg_and_ne`: if `n ≥ 2`, `R(a, ·) ≥ 0`,
  and `R(a, x₀) > 0`, then `R(t, x) > 0` for all `t ∈ (a, b]` and all `x : M`.

## References

* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

namespace Manifold

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Matrix
  Metric Module Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

section StrongParabolicMinimum

/-- **Expanding-ball positivity propagation in a Euclidean chart**:
if `u ≥ 0` on `[t₁, t₂] × closedBall y₀ R` (`t₁ < t₂`, `R > 0`), `u(t₁, z) > 0` on
`closedBall y₀ (R / 3)` (attaining minimum `u_min > 0`), and on `(t₁, t₂] × closedBall y₀ R` the
spatial operator has uniform ellipticity `lam > 0`, trace bound `Λ`, drift bound `β`, and
zeroth-order bound `-γ` (`γ ≥ 0`) with `∂_t u ≥ ∑ a_{ij} ∂_i ∂_j u + b · ∇u - γ u`, then
`u(t₂, z) > 0` for every `z ∈ ball y₀ R`. -/
private theorem expanding_ball_positivity_euc
    {m : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin m)} {R t₁ t₂ lam Λ β γ : ℝ}
    (hR : 0 < R) (ht : t₁ < t₂) (hlam : 0 < lam) (hγ : 0 ≤ γ)
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u u_t : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hu_cont : ContinuousOn (uncurry u) (Icc t₁ t₂ ×ˢ closedBall y₀ R))
    (hu_nn : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ closedBall y₀ R, 0 ≤ u t z)
    (hu_pos_init : ∀ z ∈ closedBall y₀ (R / 3), 0 < u t₁ z)
    (hu_c2 : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ContDiffAt ℝ 2 (u t) z)
    (hu_time : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R,
      HasDerivWithinAt (fun s ↦ u s z) (u_t t z) (Icc t₁ t₂) t)
    (hell : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ∀ ξ : EuclideanSpace ℝ (Fin m),
      lam * ‖ξ‖ ^ 2 ≤ (a t z).toQuadraticForm' ξ)
    (htr : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, (a t z).trace ≤ Λ)
    (hdrift : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ‖b t z‖ ≤ β)
    (hpde : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R,
      ∑ i, ∑ j, a t z i j * fderiv ℝ (fderiv ℝ (u t)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u t) z (b t z) - γ * u t z ≤ u_t t z) :
    ∀ z ∈ ball y₀ R, 0 < u t₂ z := by
  have hcb3_sub : closedBall y₀ (R / 3) ⊆ closedBall y₀ R :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_closedBall y₀ (R / 3)).exists_isMinOn
    ⟨y₀, mem_closedBall_self (by positivity)⟩
    ((hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨left_mem_Icc.mpr ht.le, hcb3_sub hz⟩))
  let u_min : ℝ := u t₁ z_min
  have hu_min_pos : 0 < u_min := hu_pos_init z_min hz_min_mem
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  let ρ_slope : ℝ := (2 * R / 3) / (t₂ - t₁)
  let ρ (t : ℝ) : ℝ := R / 3 + ρ_slope * (t - t₁)
  have hρ_ge (t : ℝ) (ht' : t ∈ Icc t₁ t₂) : R / 3 ≤ ρ t := by
    dsimp [ρ, ρ_slope]
    have : 0 ≤ (2 * R / 3) / (t₂ - t₁) * (t - t₁) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ht'.1)
    linarith
  have hρ_le (t : ℝ) (ht' : t ∈ Icc t₁ t₂) : ρ t ≤ R := by
    dsimp [ρ, ρ_slope]
    have hle : t - t₁ ≤ t₂ - t₁ := by linarith [ht'.2]
    calc R / 3 + (2 * R / 3) / (t₂ - t₁) * (t - t₁)
        ≤ R / 3 + (2 * R / 3) / (t₂ - t₁) * (t₂ - t₁) := by gcongr
      _ = R := by field_simp [hdt_pos.ne']; ring
  let C₁ : ℝ := 4 * R * ρ_slope + 4 * max Λ 0 + 4 * R * max β 0 + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, ρ_slope]; positivity
  let s_cut : ℝ := min (R ^ 2 / 12) ((1 / 9 : ℝ) * lam * R ^ 2 / C₁)
  have hs_cut_pos : 0 < s_cut := lt_min (by positivity) (by positivity)
  let M_t : ℝ := γ + C₁ / s_cut + 1
  have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
  let c_m : ℝ := u_min / (2 * (R / 3) ^ 4)
  have hcm_pos : 0 < c_m := div_pos hu_min_pos (by positivity)
  let Q (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ := (max 0 (ρ t ^ 2 - ‖z - y₀‖ ^ 2)) ^ 2
  let v (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ := c_m * Real.exp (-M_t * (t - t₁)) * Q t z
  have hv_le_u : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ closedBall y₀ R, v t z ≤ u t z := by
    have hstep : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc t₁ t₂, ∀ z ∈ closedBall y₀ R,
        0 < u t z - v t z + ε * Real.exp ((γ + 1) * (t - t₁)) := by
      intro ε hε
      let w (p : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
        u p.1 p.2 - v p.1 p.2 + ε * Real.exp ((γ + 1) * (p.1 - t₁))
      have hnsq_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ ‖p.2 - y₀‖ ^ 2) := by
        have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ ‖p.2 - y₀‖ ^ 2) =
            fun p ↦ ∑ i : Fin m, ‖(EuclideanSpace.proj i p.2 - EuclideanSpace.proj i y₀)‖ ^ 2 := by
          ext p; rw [PiLp.norm_sq_eq_of_L2]; rfl
        rw [heq]
        exact continuous_finsetSum _ fun i _ ↦
          ((((EuclideanSpace.proj i).continuous.comp continuous_snd).sub
            continuous_const).norm.pow 2)
      have hQ_cont : Continuous (uncurry Q) :=
        (continuous_const.max (((continuous_const.add
          (continuous_const.mul (continuous_fst.sub continuous_const))).pow 2).sub
            hnsq_cont)).pow 2
      have hv_cont : Continuous (uncurry v) :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const)))).mul hQ_cont)
      have hexp_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          ε * Real.exp ((γ + 1) * (p.1 - t₁))) (Icc t₁ t₂ ×ˢ closedBall y₀ R) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.sub continuous_const)))).continuousOn
      have hw_cont : ContinuousOn w (Icc t₁ t₂ ×ˢ closedBall y₀ R) :=
        (hu_cont.sub hv_cont.continuousOn).add hexp_cont
      by_contra hnot; push Not at hnot; obtain ⟨t_b, ht_b, z_b, hz_b, hw_b⟩ := hnot
      let S_dom : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Icc t₁ t₂ ×ˢ closedBall y₀ R
      let Z_set : Set (ℝ × EuclideanSpace ℝ (Fin m)) := S_dom ∩ {p | w p ≤ 0}
      have hZ_comp : IsCompact Z_set :=
        (isCompact_Icc.prod (isCompact_closedBall y₀ R)).of_isClosed_subset
          (hw_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_closedBall)
            isClosed_Iic) inter_subset_left
      obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := (hZ_comp.image continuous_fst).exists_isMinOn
        ⟨t_b, ⟨(t_b, z_b), ⟨⟨ht_b, hz_b⟩, hw_b⟩, rfl⟩⟩ continuousOn_id
      obtain ⟨⟨τ₀', ζ₀⟩, ⟨⟨hτ₀_Icc, hζ₀_cb⟩, hw₀_le⟩, hτ₀_eq⟩ := hτ₀_mem
      dsimp only at hτ₀_eq hτ₀_Icc hζ₀_cb; subst hτ₀_eq
      have hv_pos_at : 0 < v τ₀' ζ₀ := by
        have hu0 := hu_nn τ₀' hτ₀_Icc ζ₀ hζ₀_cb
        have hexp0 : 0 < ε * Real.exp ((γ + 1) * (τ₀' - t₁)) := mul_pos hε (Real.exp_pos _)
        have hw0 : w (τ₀', ζ₀) ≤ 0 := hw₀_le
        dsimp [w] at hw0; linarith
      have hs_pos : 0 < ρ τ₀' ^ 2 - ‖ζ₀ - y₀‖ ^ 2 := by
        by_contra hle; push Not at hle
        have hQ0 : Q τ₀' ζ₀ = 0 := by
          dsimp [Q]; rw [max_eq_left hle, zero_pow two_ne_zero]
        have : v τ₀' ζ₀ = 0 := by dsimp [v]; rw [hQ0, mul_zero]
        linarith
      have hnorm_lt_ρ : ‖ζ₀ - y₀‖ < ρ τ₀' := by
        have hρ_pos : 0 < ρ τ₀' := lt_of_lt_of_le (by positivity) (hρ_ge τ₀' hτ₀_Icc)
        nlinarith [norm_nonneg (ζ₀ - y₀)]
      have hτ₀_gt : t₁ < τ₀' := by
        rcases eq_or_lt_of_le hτ₀_Icc.1 with h_eq | hlt
        · have hρ_t₁ : ρ τ₀' = R / 3 := by rw [← h_eq]; simp [ρ]
          have hζ_in3 : ζ₀ ∈ closedBall y₀ (R / 3) := by
            rw [mem_closedBall, dist_eq_norm]; linarith [hnorm_lt_ρ]
          have hu_ge : u_min ≤ u t₁ ζ₀ := hz_min hζ_in3
          have hQ_le : Q t₁ ζ₀ ≤ (R / 3) ^ 4 := by
            have hs1 : 0 ≤ (R / 3) ^ 2 - ‖ζ₀ - y₀‖ ^ 2 := by
              rw [← hρ_t₁]; exact hs_pos.le
            have hle1 : (R / 3) ^ 2 - ‖ζ₀ - y₀‖ ^ 2 ≤ (R / 3) ^ 2 := sub_le_self _ (sq_nonneg _)
            dsimp [Q]; rw [show ρ t₁ = R / 3 by simp [ρ], max_eq_right hs1]
            calc ((R / 3) ^ 2 - ‖ζ₀ - y₀‖ ^ 2) ^ 2 ≤ ((R / 3) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ hs1 hle1 2
              _ = (R / 3) ^ 4 := by ring
          have hv_le : v τ₀' ζ₀ ≤ u_min / 2 := by
            dsimp [v]; rw [← h_eq]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
            calc c_m * Q t₁ ζ₀ ≤ c_m * (R / 3) ^ 4 :=
                  mul_le_mul_of_nonneg_left hQ_le hcm_pos.le
              _ = u_min / 2 := by dsimp [c_m]; field_simp [(show (R / 3) ^ 4 ≠ 0 by positivity)]
          have hw0 : w (τ₀', ζ₀) ≤ 0 := hw₀_le
          have hexp0 : 0 < ε * Real.exp ((γ + 1) * (τ₀' - t₁)) := mul_pos hε (Real.exp_pos _)
          dsimp [w] at hw0
          have hw0' : u t₁ ζ₀ - v τ₀' ζ₀ + ε * Real.exp ((γ + 1) * (τ₀' - t₁)) ≤ 0 := by
            simpa [← h_eq] using hw0
          exfalso; linarith
        · exact hlt
      have hτ₀_Ioc : τ₀' ∈ Ioc t₁ t₂ := ⟨hτ₀_gt, hτ₀_Icc.2⟩
      have hζ₀_in_ball : ζ₀ ∈ ball y₀ (ρ τ₀') := by rwa [mem_ball, dist_eq_norm]
      have hball_sub_cb : ball y₀ (ρ τ₀') ⊆ closedBall y₀ R :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (hρ_le τ₀' hτ₀_Icc))
      have hw_pos_before : ∀ t ∈ Ico t₁ τ₀', ∀ z ∈ closedBall y₀ R, 0 < w (t, z) :=
        fun t ht' z hz ↦ by
          by_contra hle; push Not at hle
          have hmin_t : τ₀' ≤ t :=
            hτ₀_min ⟨(t, z), ⟨⟨⟨ht'.1, le_trans ht'.2.le hτ₀_Icc.2⟩, hz⟩, hle⟩, rfl⟩
          linarith [ht'.2]
      have hw_nn_at : ∀ z ∈ closedBall y₀ R, 0 ≤ w (τ₀', z) := fun z hz ↦ by
        have hcont_t := (hw_cont (τ₀', z) ⟨hτ₀_Icc, hz⟩).comp (f := fun t : ℝ ↦ (t, z))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          fun (t : ℝ) (ht' : t ∈ Ico t₁ τ₀') ↦ ⟨⟨ht'.1, le_trans ht'.2.le hτ₀_Icc.2⟩, hz⟩
        have _ : (𝓝[Ico t₁ τ₀'] τ₀').NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hτ₀_gt]; infer_instance
        exact ge_of_tendsto hcont_t
          (eventually_nhdsWithin_of_forall fun t ht' ↦ (hw_pos_before t ht' z hz).le)
      have hw₀_eq : w (τ₀', ζ₀) = 0 := le_antisymm hw₀_le (hw_nn_at ζ₀ hζ₀_cb)
      let E₀ : ℝ := c_m * Real.exp (-M_t * (τ₀' - t₁))
      have hE₀_pos : 0 < E₀ := mul_pos hcm_pos (Real.exp_pos _)
      let s₀ : ℝ := ρ τ₀' ^ 2 - ‖ζ₀ - y₀‖ ^ 2
      let P_sp (z : EuclideanSpace ℝ (Fin m)) : ℝ := E₀ * (ρ τ₀' ^ 2 - ‖z - y₀‖ ^ 2) ^ 2
      have hv_eq_P_ev : v τ₀' =ᶠ[𝓝 ζ₀] P_sp := by
        filter_upwards [isOpen_ball.mem_nhds hζ₀_in_ball] with z hz
        rw [mem_ball, dist_eq_norm] at hz
        have hpos_z : 0 ≤ ρ τ₀' ^ 2 - ‖z - y₀‖ ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
        dsimp [v, Q, P_sp, E₀]; rw [max_eq_right hpos_z]
      have hP_cd : ContDiff ℝ ∞ P_sp :=
        contDiff_const.mul ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).pow 2)
      let innerCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := innerSL ℝ
      have hin_apply (u₁ u₂ : EuclideanSpace ℝ (Fin m)) : innerCLM u₁ u₂ = ⟪u₁, u₂⟫ := rfl
      let q_sp (z : EuclideanSpace ℝ (Fin m)) : ℝ := ρ τ₀' ^ 2 - ‖z - y₀‖ ^ 2
      have hq_fd : ∀ z, HasFDerivAt q_sp ((-2 : ℝ) • innerCLM (z - y₀)) z := fun z ↦ by
        have hsub_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w - y₀)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
          (hasFDerivAt_id z).sub_const y₀
        have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w - y₀‖ ^ 2)
            ((2 : ℝ) • innerCLM (z - y₀)) z := by
          have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ ⟪w - y₀, w - y₀⟫)
              ((2 : ℝ) • innerCLM (z - y₀)) z :=
            (hsub_fd.inner ℝ hsub_fd).congr_fderiv (by
              ext ξ
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, hin_apply,
                smul_eq_mul, real_inner_comm ξ (z - y₀)]
              ring)
          simpa only [real_inner_self_eq_norm_sq] using hin
        refine ((hasFDerivAt_const (ρ τ₀' ^ 2) z).sub hnsq).congr_fderiv ?_
        ext ξ; simp only [zero_sub, neg_apply, smul_apply, smul_eq_mul]; ring
      have hP_fd : ∀ z, HasFDerivAt P_sp ((-4 * E₀ * q_sp z) • innerCLM (z - y₀)) z := fun z ↦ by
        have hsq := ((hq_fd z).pow 2).const_mul E₀
        refine hsq.congr_fderiv ?_; ext ξ
        simp only [smul_apply, smul_eq_mul]; ring
      have hP_fd2 : HasFDerivAt (fderiv ℝ P_sp)
          (((8 * E₀) • ((innerCLM (ζ₀ - y₀)).smulRight (innerCLM (ζ₀ - y₀)))) -
            ((4 * E₀ * s₀) • innerCLM)) ζ₀ := by
        have hf_eq : fderiv ℝ P_sp = fun z ↦ (-4 * E₀ * q_sp z) • innerCLM (z - y₀) :=
          funext fun z ↦ (hP_fd z).fderiv
        rw [hf_eq]
        have h1 : HasFDerivAt (fun z ↦ -4 * E₀ * q_sp z)
            ((8 * E₀) • innerCLM (ζ₀ - y₀)) ζ₀ := by
          refine ((hq_fd ζ₀).const_mul (-4 * E₀)).congr_fderiv ?_; ext ξ
          simp only [smul_apply, smul_eq_mul]; ring
        have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ innerCLM (z - y₀))
            innerCLM ζ₀ :=
          (innerCLM.hasFDerivAt.comp ζ₀ ((hasFDerivAt_id ζ₀).sub_const y₀)).congr_fderiv
            (by ext; simp)
        refine (h1.smul h2).congr_fderiv ?_; ext ξ η
        simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          smul_eq_mul, s₀, q_sp]
        ring
      have hloc_min : IsLocalMin (fun z ↦ u τ₀' z - P_sp z) ζ₀ := by
        filter_upwards [isOpen_ball.mem_nhds hζ₀_in_ball, hv_eq_P_ev] with z hz hvz
        have h1 := hw_nn_at z (hball_sub_cb hz)
        dsimp [w] at h1 hw₀_eq; rw [← hvz, ← hv_eq_P_ev.eq_of_nhds]; linarith
      have hu_c2_ζ := hu_c2 τ₀' hτ₀_Ioc ζ₀ hζ₀_cb
      have hP_c2_ζ : ContDiffAt ℝ 2 P_sp ζ₀ := (hP_cd.of_le (by simp)).contDiffAt
      have hprin_le := PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
        (fun ξ ↦ le_trans (by positivity) (hell τ₀' hτ₀_Ioc ζ₀ hζ₀_cb ξ))
        (hu_c2_ζ.sub hP_c2_ζ).neg hloc_min.neg
      have hgrad_eq : fderiv ℝ (u τ₀') ζ₀ (b τ₀' ζ₀) = fderiv ℝ P_sp ζ₀ (b τ₀' ζ₀) := by
        have hd_u : DifferentiableAt ℝ (u τ₀') ζ₀ := hu_c2_ζ.differentiableAt (by simp)
        have hsub_fd : fderiv ℝ (fun z ↦ u τ₀' z - P_sp z) ζ₀ =
            fderiv ℝ (u τ₀') ζ₀ - fderiv ℝ P_sp ζ₀ :=
          fderiv_sub hd_u (hP_fd ζ₀).differentiableAt
        have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦ L (b τ₀' ζ₀))
          (hsub_fd.symm.trans hloc_min.fderiv_eq_zero)
        rw [sub_apply, zero_apply, sub_eq_zero] at h0
        exact h0
      have hprin_ge : ∑ i, ∑ j, a τ₀' ζ₀ i j * fderiv ℝ (fderiv ℝ P_sp) ζ₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
          ∑ i, ∑ j, a τ₀' ζ₀ i j * fderiv ℝ (fderiv ℝ (u τ₀')) ζ₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        have hlin := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg (a τ₀' ζ₀)
          (fun z ↦ u τ₀' z - P_sp z) ζ₀ 0
        have hsub2 := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a τ₀' ζ₀)
          hu_c2_ζ hP_c2_ζ (-1 : ℝ) 0
        simp only [map_zero, add_zero, neg_one_smul] at hlin hsub2
        rw [show (u τ₀' + -P_sp) = fun z ↦ u τ₀' z - P_sp z from funext fun _ ↦
          sub_eq_add_neg _ _] at hsub2
        change ∑ i, ∑ j, a τ₀' ζ₀ i j * fderiv ℝ (fderiv ℝ (-(fun z ↦ u τ₀' z - P_sp z))) ζ₀
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 at hprin_le
        linarith
      have hLP_eval : ∑ i, ∑ j, a τ₀' ζ₀ i j * fderiv ℝ (fderiv ℝ P_sp) ζ₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ P_sp ζ₀ (b τ₀' ζ₀) =
          E₀ * (8 * (a τ₀' ζ₀).toQuadraticForm' (ζ₀ - y₀) -
            4 * s₀ * (a τ₀' ζ₀).trace - 4 * s₀ * ⟪ζ₀ - y₀, b τ₀' ζ₀⟫) := by
        rw [hP_fd2.fderiv, (hP_fd ζ₀).fderiv]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          hin_apply, smul_eq_mul, q_sp, mul_sub, Finset.sum_sub_distrib]
        have hquad : ∑ i, ∑ j, a τ₀' ζ₀ i j *
              (8 * E₀ * (⟪ζ₀ - y₀, EuclideanSpace.single i (1 : ℝ)⟫ *
                ⟪ζ₀ - y₀, EuclideanSpace.single j (1 : ℝ)⟫)) =
            E₀ * (8 * (a τ₀' ζ₀).toQuadraticForm' (ζ₀ - y₀)) := by
          simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial,
            PiLp.sub_apply, Pi.sub_apply, Matrix.toQuadraticForm'_apply, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have htrace : ∑ i, ∑ j, a τ₀' ζ₀ i j *
              (4 * E₀ * s₀ * inner ℝ (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ))) =
            E₀ * (4 * s₀ * (a τ₀' ζ₀).trace) := by
          rw [Matrix.trace, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hd (j : Fin m) : a τ₀' ζ₀ i j *
              (4 * E₀ * s₀ * inner ℝ (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ))) =
              if i = j then E₀ * (4 * s₀ * a τ₀' ζ₀ i i) else 0 := by
            rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.single_apply]
            by_cases hij : i = j
            · subst hij; simp; ring
            · simp [hij, Ne.symm hij]
          simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.diag_apply]
        rw [hquad, htrace]; dsimp [s₀]; ring
      have hv_time : HasDerivWithinAt (fun s ↦ v s ζ₀)
          (E₀ * (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀)) (Icc t₁ t₂) τ₀' := by
        have hρ_cont : Continuous ρ :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        have hev_t : (fun s ↦ v s ζ₀) =ᶠ[𝓝 τ₀']
            fun s ↦ c_m * Real.exp (-M_t * (s - t₁)) * (ρ s ^ 2 - ‖ζ₀ - y₀‖ ^ 2) ^ 2 := by
          have hopen_t : IsOpen {s : ℝ | 0 < ρ s ^ 2 - ‖ζ₀ - y₀‖ ^ 2} :=
            isOpen_lt continuous_const ((hρ_cont.pow 2).sub continuous_const)
          filter_upwards [hopen_t.mem_nhds hs_pos] with s hs_p
          dsimp [v, Q]; rw [max_eq_right (le_of_lt hs_p)]
        have hd_E : HasDerivAt (fun s : ℝ ↦ c_m * Real.exp (-M_t * (s - t₁))) (-M_t * E₀) τ₀' := by
          refine (((((hasDerivAt_id' τ₀').sub_const t₁).const_mul (-M_t)).exp).const_mul c_m
            ).congr_deriv ?_
          dsimp [E₀]; ring
        have hd_ρ : HasDerivAt ρ ρ_slope τ₀' := by
          refine ((hasDerivAt_const τ₀' (R / 3)).add
            (((hasDerivAt_id' τ₀').sub_const t₁).const_mul ρ_slope)).congr_deriv ?_
          ring
        have hd_Q : HasDerivAt (fun s : ℝ ↦ (ρ s ^ 2 - ‖ζ₀ - y₀‖ ^ 2) ^ 2)
            (4 * ρ τ₀' * ρ_slope * s₀) τ₀' := by
          refine ((((hd_ρ.pow 2).sub (hasDerivAt_const τ₀' (‖ζ₀ - y₀‖ ^ 2)))).pow 2).congr_deriv ?_
          dsimp [s₀]; ring
        exact (((hd_E.mul hd_Q).congr_deriv (by dsimp [E₀, s₀]; ring)).congr_of_eventuallyEq
          hev_t).hasDerivWithinAt
      have hexp_time : HasDerivWithinAt (fun s ↦ ε * Real.exp ((γ + 1) * (s - t₁)))
          (ε * (γ + 1) * Real.exp ((γ + 1) * (τ₀' - t₁))) (Icc t₁ t₂) τ₀' :=
        (((((hasDerivAt_id' τ₀').sub_const t₁).const_mul (γ + 1)).exp).const_mul ε
          |>.congr_deriv (by ring)).hasDerivWithinAt
      have hdt_le : u_t τ₀' ζ₀ - E₀ * (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀) +
          ε * (γ + 1) * Real.exp ((γ + 1) * (τ₀' - t₁)) ≤ 0 := by
        have hIco_sub : Ico t₁ τ₀' ⊆ Icc t₁ t₂ := fun t ht' ↦ ⟨ht'.1, le_trans ht'.2.le hτ₀_Icc.2⟩
        have hdiff : Ico t₁ τ₀' \ {τ₀'} = Ico t₁ τ₀' :=
          Set.sdiff_singleton_eq_self (fun h ↦ lt_irrefl τ₀' h.2)
        have hd_w := ((hu_time τ₀' hτ₀_Ioc ζ₀ hζ₀_cb).sub hv_time).add hexp_time
        have hslope : Tendsto
            (slope (fun t ↦ u t ζ₀ - v t ζ₀ + ε * Real.exp ((γ + 1) * (t - t₁))) τ₀')
            (𝓝[<] τ₀')
            (𝓝 (u_t τ₀' ζ₀ - E₀ * (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀) +
              ε * (γ + 1) * Real.exp ((γ + 1) * (τ₀' - t₁)))) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp (hd_w.mono hIco_sub)).mono_left
            (nhdsWithin_le_iff.mpr (by rw [hdiff]; exact Ico_mem_nhdsLT hτ₀_gt))
        refine le_of_tendsto hslope ?_
        filter_upwards [Ico_mem_nhdsLT hτ₀_gt] with t ht'
        rw [slope_def_field]
        have hw_t : 0 < u t ζ₀ - v t ζ₀ + ε * Real.exp ((γ + 1) * (t - t₁)) :=
          hw_pos_before t ht' ζ₀ hζ₀_cb
        have hw_0 : u τ₀' ζ₀ - v τ₀' ζ₀ + ε * Real.exp ((γ + 1) * (τ₀' - t₁)) = 0 := hw₀_eq
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ht'.2.le)
      have hpde₀ := hpde τ₀' hτ₀_Ioc ζ₀ hζ₀_cb
      have hv_val : v τ₀' ζ₀ = E₀ * s₀ ^ 2 := by
        dsimp [v, Q, E₀, s₀]; rw [max_eq_right hs_pos.le]
      have hu_val : u τ₀' ζ₀ = E₀ * s₀ ^ 2 - ε * Real.exp ((γ + 1) * (τ₀' - t₁)) := by
        dsimp [w] at hw₀_eq; linarith
      have hC₁_bound : 4 * ρ τ₀' * ρ_slope * s₀ + 4 * s₀ * (a τ₀' ζ₀).trace +
          4 * s₀ * ⟪ζ₀ - y₀, b τ₀' ζ₀⟫ ≤ C₁ * s₀ := by
        have hρ_b : ρ τ₀' ≤ R := hρ_le τ₀' hτ₀_Icc
        have htr_b : (a τ₀' ζ₀).trace ≤ max Λ 0 :=
          le_trans (htr τ₀' hτ₀_Ioc ζ₀ hζ₀_cb) (le_max_left _ _)
        have hzb : ⟪ζ₀ - y₀, b τ₀' ζ₀⟫ ≤ R * max β 0 := by
          have h1 := (abs_le.mp (abs_real_inner_le_norm (ζ₀ - y₀) (b τ₀' ζ₀))).2
          have h2 : ‖ζ₀ - y₀‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.mp hζ₀_cb
          have h3 : ‖b τ₀' ζ₀‖ ≤ max β 0 :=
            le_trans (hdrift τ₀' hτ₀_Ioc ζ₀ hζ₀_cb) (le_max_left _ _)
          exact le_trans h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
        have hs4 : 0 ≤ 4 * s₀ := by linarith [hs_pos]
        have hb1 : 4 * ρ τ₀' * ρ_slope * s₀ ≤ 4 * R * ρ_slope * s₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by dsimp [ρ_slope]; positivity)) hs_pos.le
        have hb2 : 4 * s₀ * (a τ₀' ζ₀).trace ≤ 4 * max Λ 0 * s₀ := by
          have := mul_le_mul_of_nonneg_left htr_b hs4; linarith
        have hb3 : 4 * s₀ * ⟪ζ₀ - y₀, b τ₀' ζ₀⟫ ≤ 4 * R * max β 0 * s₀ := by
          have := mul_le_mul_of_nonneg_left hzb hs4; linarith
        dsimp only [C₁]; linarith [hs_pos]
      have hQ_ell : 8 * lam * ‖ζ₀ - y₀‖ ^ 2 ≤
          8 * (a τ₀' ζ₀).toQuadraticForm' (ζ₀.ofLp - y₀.ofLp) := by
        have h := hell τ₀' hτ₀_Ioc ζ₀ hζ₀_cb (ζ₀ - y₀)
        rw [WithLp.ofLp_sub] at h; linarith
      have hstrict_bar : C₁ * s₀ - 8 * lam * ‖ζ₀ - y₀‖ ^ 2 < (M_t - γ) * s₀ ^ 2 := by
        by_cases h_s : s_cut ≤ s₀
        · have hdiv_le : C₁ / s₀ ≤ C₁ / s_cut :=
            div_le_div_of_nonneg_left hC₁_pos.le hs_cut_pos h_s
          have h1 : C₁ * s₀ ≤ (C₁ / s_cut) * s₀ ^ 2 := by
            have : C₁ * s₀ = (C₁ / s₀) * s₀ ^ 2 := by field_simp [hs_pos.ne']
            rw [this]; exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
          have : 0 ≤ 8 * lam * ‖ζ₀ - y₀‖ ^ 2 := by positivity
          have : 0 < s₀ ^ 2 := sq_pos_of_pos hs_pos
          dsimp [M_t]; linarith
        · push Not at h_s
          have hs_lt1 : s₀ < R ^ 2 / 12 := lt_of_lt_of_le h_s (min_le_left _ _)
          have hs_lt2 : s₀ < (1 / 9 : ℝ) * lam * R ^ 2 / C₁ := lt_of_lt_of_le h_s (min_le_right _ _)
          have hρ_sq : R ^ 2 / 9 ≤ ρ τ₀' ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) (hρ_ge τ₀' hτ₀_Icc) 2
            linarith [show (R / 3) ^ 2 = R ^ 2 / 9 by ring]
          have hnorm_sq : R ^ 2 / 36 ≤ ‖ζ₀ - y₀‖ ^ 2 := by dsimp only [s₀] at hs_lt1; linarith
          have hC₁s_lt : C₁ * s₀ < (1 / 9 : ℝ) * lam * R ^ 2 := by
            have := (lt_div_iff₀ hC₁_pos).mp hs_lt2; linarith
          have hneg : C₁ * s₀ - 8 * lam * ‖ζ₀ - y₀‖ ^ 2 < 0 := by
            have h1 := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ 8 * lam by positivity)
            have h2 : 0 < lam * R ^ 2 := mul_pos hlam (sq_pos_of_pos hR)
            linarith
          have hMt_sub_pos : 0 < M_t - γ := by
            dsimp [M_t]; linarith [div_pos hC₁_pos hs_cut_pos]
          have hpos_rhs : 0 < (M_t - γ) * s₀ ^ 2 := mul_pos hMt_sub_pos (sq_pos_of_pos hs_pos)
          linarith
      have hLP_comb : E₀ * (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀) <
          (∑ i, ∑ j, a τ₀' ζ₀ i j * fderiv ℝ (fderiv ℝ (u τ₀')) ζ₀
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (u τ₀') ζ₀ (b τ₀' ζ₀)) - γ * (E₀ * s₀ ^ 2) := by
        have h1 : E₀ * (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀) <
            E₀ * (8 * (a τ₀' ζ₀).toQuadraticForm' (ζ₀ - y₀) -
              4 * s₀ * (a τ₀' ζ₀).trace - 4 * s₀ * ⟪ζ₀ - y₀, b τ₀' ζ₀⟫) -
              γ * (E₀ * s₀ ^ 2) := by
          have hlt_in : (-M_t * s₀ ^ 2 + 4 * ρ τ₀' * ρ_slope * s₀) <
              (8 * (a τ₀' ζ₀).toQuadraticForm' (ζ₀ - y₀) -
                4 * s₀ * (a τ₀' ζ₀).trace - 4 * s₀ * ⟪ζ₀ - y₀, b τ₀' ζ₀⟫) - γ * s₀ ^ 2 := by
            linarith
          have hm := mul_lt_mul_of_pos_left hlt_in hE₀_pos
          linarith
        linarith [hprin_ge, hgrad_eq, hLP_eval]
      have hexp_pos : 0 < ε * Real.exp ((γ + 1) * (τ₀' - t₁)) := mul_pos hε (Real.exp_pos _)
      have hγ_exp_nn : 0 ≤ γ * (ε * Real.exp ((γ + 1) * (τ₀' - t₁))) :=
        mul_nonneg hγ hexp_pos.le
      have hexp_dt_pos : 0 < ε * (γ + 1) * Real.exp ((γ + 1) * (τ₀' - t₁)) :=
        mul_pos (mul_pos hε (by linarith)) (Real.exp_pos _)
      rw [hu_val, mul_sub] at hpde₀
      linarith
    intro t ht' z hz
    by_contra hlt; push Not at hlt
    have hexp_pos : 0 < Real.exp ((γ + 1) * (t - t₁)) := Real.exp_pos _
    let ε : ℝ := (v t z - u t z) / (2 * Real.exp ((γ + 1) * (t - t₁)))
    have hlt' := hstep ε (div_pos (sub_pos.mpr hlt) (by positivity)) t ht' z hz
    have hmul : ε * Real.exp ((γ + 1) * (t - t₁)) = (v t z - u t z) / 2 := by
      dsimp [ε]; field_simp [hexp_pos.ne']
    linarith
  intro z hz
  have hρ_t₂ : ρ t₂ = R := by
    dsimp [ρ, ρ_slope]; field_simp [hdt_pos.ne']; ring
  rw [mem_ball, dist_eq_norm] at hz
  have hs_pos : 0 < ρ t₂ ^ 2 - ‖z - y₀‖ ^ 2 := by
    rw [hρ_t₂]; exact sub_pos.mpr (pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero)
  have hv_pos : 0 < v t₂ z := by
    dsimp [v, Q]; rw [max_eq_right hs_pos.le]
    exact mul_pos (mul_pos hcm_pos (Real.exp_pos _)) (sq_pos_of_pos hs_pos)
  exact lt_of_lt_of_le hv_pos (hv_le_u t₂ (right_mem_Icc.mpr ht.le) z (ball_subset_closedBall hz))

/-- Abstract cylinder-compactness wrapper feeding pre-computed coordinate matrices and drift fields
into `expanding_ball_positivity_euc` without any manifold or chart expressions in context. -/
private theorem parabolic_chart_positivity_of_coeffs
    {m : ℕ} {N : Type*}
    {a b : ℝ} {u u_t α : ℝ → N → ℝ} {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hα_pos : ∀ t ∈ Icc a b, ∀ x : N, 0 < α t x)
    (hu_nn : ∀ t ∈ Icc a b, ∀ x : N, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : N, HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {ψ : EuclideanSpace ℝ (Fin m) → N}
    {y₀ : EuclideanSpace ℝ (Fin m)} {R : ℝ} (hR : 0 < R) (hcb_tgt : closedBall y₀ R ⊆ Ω)
    {t₁ t₂ : ℝ} (hat₁ : a ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ ≤ b)
    (hinit_cb : ∀ z ∈ closedBall y₀ (R / 3), 0 < u t₁ (ψ z))
    (huc_cont : ContinuousOn (uncurry (fun t z ↦ u t (ψ z))) (Icc t₁ t₂ ×ˢ closedBall y₀ R))
    (huc_c2 : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ContDiffAt ℝ 2 (u t ∘ ψ) z)
    (A_mat : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (B_vec X_coord : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hα_c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ α q.1 (ψ q.2))
      (Icc t₁ t₂ ×ˢ closedBall y₀ R))
    (hA_cont : ∀ k l : Fin m, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ A_mat q.1 q.2 k l) (Icc a b ×ˢ Ω))
    (hB_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ B_vec q.1 q.2) (Icc a b ×ˢ Ω))
    {lam M_X : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ q ∈ Icc t₁ t₂ ×ˢ closedBall y₀ R, ∀ ξ : EuclideanSpace ℝ (Fin m),
      lam * ‖ξ‖ ^ 2 ≤ (α q.1 (ψ q.2) • A_mat q.1 q.2).toQuadraticForm' ξ)
    (hMX : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ‖X_coord t z‖ ≤ M_X)
    (hpde_euc : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R,
      ∑ i, ∑ j, (α t (ψ z) • A_mat t z) i j *
          fderiv ℝ (fderiv ℝ (u t ∘ ψ)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u t ∘ ψ) z (α t (ψ z) • B_vec t z + X_coord t z) -
        γ * u t (ψ z) ≤ u_t t (ψ z)) :
    ∀ z ∈ ball y₀ R, 0 < u t₂ (ψ z) := by
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc hat₁ ht₂b
  have hIoc_sub : Ioc t₁ t₂ ⊆ Ioc a b :=
    fun t ht' ↦ ⟨lt_of_le_of_lt hat₁ ht'.1, le_trans ht'.2 ht₂b⟩
  let a_euc (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
    α t (ψ z) • A_mat t z
  let b_euc (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
    α t (ψ z) • B_vec t z + X_coord t z
  let K_cyl : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Icc t₁ t₂ ×ˢ closedBall y₀ R
  have hK_comp : IsCompact K_cyl := isCompact_Icc.prod (isCompact_closedBall y₀ R)
  have hK_ne : K_cyl.Nonempty := ⟨(t₁, y₀), left_mem_Icc.mpr ht₁₂.le, mem_closedBall_self hR.le⟩
  have hK_sub : K_cyl ⊆ Icc a b ×ˢ Ω := prod_mono hIcc_sub hcb_tgt
  have ha_cont_K (k l : Fin m) : ContinuousOn (fun q : ℝ × _ ↦ a_euc q.1 q.2 k l) K_cyl :=
    hα_c.mul ((hA_cont k l).mono hK_sub)
  obtain ⟨q_tr, _, hq_tr⟩ := hK_comp.exists_isMaxOn hK_ne
    (show ContinuousOn (fun q : ℝ × _ ↦ (a_euc q.1 q.2).trace) K_cyl by
      rw [show (fun q : ℝ × _ ↦ (a_euc q.1 q.2).trace) = fun q ↦ ∑ i, a_euc q.1 q.2 i i from
        funext fun _ ↦ rfl]
      exact continuousOn_finsetSum _ fun i _ ↦ ha_cont_K i i)
  obtain ⟨q_αB, _, hq_αB⟩ := hK_comp.exists_isMaxOn hK_ne
    (show ContinuousOn (fun q : ℝ × _ ↦ α q.1 (ψ q.2) * ‖B_vec q.1 q.2‖) K_cyl from
      hα_c.mul (hB_cont.mono hK_sub).norm)
  let M_αB : ℝ := α q_αB.1 (ψ q_αB.2) * ‖B_vec q_αB.1 q_αB.2‖
  have hdr : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ‖b_euc t z‖ ≤ M_αB + M_X :=
    fun t ht' z hz ↦ by
      have h1 : α t (ψ z) * ‖B_vec t z‖ ≤ M_αB :=
        isMaxOn_iff.mp hq_αB (t, z) ⟨⟨ht'.1.le, ht'.2⟩, hz⟩
      have h2 : ‖α t (ψ z) • B_vec t z‖ = α t (ψ z) * ‖B_vec t z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hα_pos t (hIcc_sub ⟨ht'.1.le, ht'.2⟩) (ψ z)).le]
      refine le_trans (norm_add_le (α t (ψ z) • B_vec t z) (X_coord t z)) ?_
      rw [h2]
      exact add_le_add h1 (hMX t ht' z hz)
  exact expanding_ball_positivity_euc hR ht₁₂ hlam_pos hγ_nn (a := a_euc) (b := b_euc)
    (u := fun t ↦ u t ∘ ψ) (u_t := fun t z ↦ u_t t (ψ z)) (β := M_αB + M_X)
    (Λ := (a_euc q_tr.1 q_tr.2).trace) huc_cont
    (fun t ht' z _ ↦ hu_nn t (hIcc_sub ht') (ψ z)) hinit_cb huc_c2
    (fun t ht' z _ ↦ (hu_time t (hIoc_sub ht') (ψ z)).mono hIcc_sub)
    (fun t ht' z hz ξ ↦ hlam (t, z) ⟨⟨ht'.1.le, ht'.2⟩, hz⟩ ξ)
    (fun t ht' z hz ↦ isMaxOn_iff.mp hq_tr (t, z) ⟨⟨ht'.1.le, ht'.2⟩, hz⟩)
    hdr hpde_euc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise coordinate transfer of the scaled parabolic differential inequality at a single time
slice `g₀` and chart point `z`. -/
private theorem chart_parabolic_pde_at
    {p : M} {z : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u₀ : M → ℝ} {u_t₀ α₀ c₀ : ℝ} {X₀ : (x : M) → TangentSpace I x} {γ : ℝ}
    (hc_ge : -γ ≤ c₀) (hu_nn : 0 ≤ u₀ ((extChartAt I p).symm ((chartEucEquiv E).symm z)))
    (hu_space : ContMDiff I 𝓘(ℝ) 2 u₀)
    (hpde :
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      α₀ * laplaceBeltrami I u₀ ((extChartAt I p).symm ((chartEucEquiv E).symm z)) +
        inner ℝ (X₀ ((extChartAt I p).symm ((chartEucEquiv E).symm z)))
          (mgradient I u₀ ((extChartAt I p).symm ((chartEucEquiv E).symm z))) +
        c₀ * u₀ ((extChartAt I p).symm ((chartEucEquiv E).symm z)) ≤ u_t₀)
    (hz : (chartEucEquiv E).symm z ∈ (extChartAt I p).target) :
    let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
      (extChartAt I p).symm ∘ (chartEucEquiv E).symm
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    let a_z := α₀ • chartInvGramMatrix (I := I) p (ψ z)
    let b_z := α₀ • (∑ l, ((chartVolumeDensity (I := I) p (ψ z))⁻¹ * ∑ k,
        fderiv ℝ (fun ζ ↦ chartVolumeDensity (I := I) p (ψ ζ) *
          chartInvGramMatrix (I := I) p (ψ ζ) k l) z (EuclideanSpace.single k 1)) •
        EuclideanSpace.single l 1) +
      ∑ k, ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
        (ψ z) (X₀ (ψ z))) • EuclideanSpace.single k 1
    ∑ i, ∑ j, a_z i j * fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (u₀ ∘ ψ) z b_z - γ * u₀ (ψ z) ≤ u_t₀ := by
  dsimp only
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
    (extChartAt I p).symm ∘ (chartEucEquiv E).symm
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  have hlap_z := laplaceBeltrami_chartEuc p hu_space hz
  have hsrc_z : ψ z ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hz
  have hbase_z : ψ z ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc_z
  let X_z : EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ∑ k, ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
      (ψ z) (X₀ (ψ z))) • EuclideanSpace.single k 1
  have hgrad_z : inner ℝ (X₀ (ψ z)) (mgradient I u₀ (ψ z)) =
      fderiv ℝ (u₀ ∘ ψ) z X_z := by
    rw [real_inner_comm, inner_mgradient]
    have hexp_X : X₀ (ψ z) = ∑ k,
        ((trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
          (ψ z) (X₀ (ψ z))) • chartLocalFrame (I := I) p k (ψ z) := by
      have hsum := ((trivializationAt E (TangentSpace I) p).basisAt (Module.finBasis ℝ E)
        hbase_z).sum_repr (X₀ (ψ z))
      refine hsum.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Bundle.Trivialization.localFrameCoeff_apply_of_mem_baseSet _ _ hbase_z,
        ← Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hbase_z, chartLocalFrame_def]
    conv_lhs => rw [hexp_X]
    dsimp only [X_z]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    have hcomp : u₀ ∘ ψ = (u₀ ∘ (extChartAt I p).symm) ∘ (chartEucEquiv E).symm := rfl
    rw [hcomp, (chartEucEquiv E).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, chartEucEquiv_symm_single, chartLocalFrame_def,
      (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin p hsrc_z u₀ k,
      I.range_eq_univ, fderivWithin_univ,
      show extChartAt I p (ψ z) = (chartEucEquiv E).symm z from (extChartAt I p).right_inv hz]
  let B_z : EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ∑ l, ((chartVolumeDensity (I := I) p (ψ z))⁻¹ * ∑ k,
      fderiv ℝ (fun ζ ↦ chartVolumeDensity (I := I) p (ψ ζ) *
        chartInvGramMatrix (I := I) p (ψ ζ) k l) z (EuclideanSpace.single k 1)) •
      EuclideanSpace.single l 1
  have hlap_eq : laplaceBeltrami I u₀ (ψ z) =
      ∑ k, ∑ l, chartInvGramMatrix (I := I) p (ψ z) k l *
          fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) +
        fderiv ℝ (u₀ ∘ ψ) z B_z := hlap_z
  have hsum_α : ∑ i, ∑ j, (α₀ • chartInvGramMatrix (I := I) p (ψ z)) i j *
        fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      α₀ * ∑ i, ∑ j, chartInvGramMatrix (I := I) p (ψ z) i j *
        fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hprin_scale :
      ∑ i, ∑ j, (α₀ • chartInvGramMatrix (I := I) p (ψ z)) i j *
          fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u₀ ∘ ψ) z (α₀ • B_z + X_z) =
      α₀ * laplaceBeltrami I u₀ (ψ z) + inner ℝ (X₀ (ψ z)) (mgradient I u₀ (ψ z)) := by
    rw [hlap_eq, hgrad_z, map_add, map_smul, smul_eq_mul, hsum_α]
    ring
  have hpde' : α₀ * laplaceBeltrami I u₀ (ψ z) +
      inner ℝ (X₀ (ψ z)) (mgradient I u₀ (ψ z)) + c₀ * u₀ (ψ z) ≤ u_t₀ := hpde
  have hc_le : -γ * u₀ (ψ z) ≤ c₀ * u₀ (ψ z) := mul_le_mul_of_nonneg_right hc_ge hu_nn
  change ∑ i, ∑ j, (α₀ • chartInvGramMatrix (I := I) p (ψ z)) i j *
      fderiv ℝ (fderiv ℝ (u₀ ∘ ψ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ (u₀ ∘ ψ) z (α₀ • B_z + X_z) - γ * u₀ (ψ z) ≤ u_t₀
  linarith

/-- Helper expanding positivity from `closedBall y₀ (R/3)` at `t₁` to `ball y₀ R` at `t₂` in a
single manifold chart. -/
private theorem parabolic_chart_positivity_step
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    {u u_t α c : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    (hα_cont : ContinuousOn (uncurry α) (Icc a b ×ˢ univ))
    (hα_pos : ∀ t ∈ Icc a b, ∀ x : M, 0 < α t x)
    {C_X γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hCX : ∀ t ∈ Ioc a b, ∀ x : M, (g t).inner x (X t x) (X t x) ≤ C_X ^ 2)
    (hc_ge : ∀ t ∈ Ioc a b, ∀ x : M, -γ ≤ c t x)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_nn : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ u t x)
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M, HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      α t x * laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) +
        c t x * u t x ≤ u_t t x)
    (p : M) (y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (R : ℝ) (hR : 0 < R)
    (hcb_tgt : ∀ z ∈ closedBall y₀ R, (chartEucEquiv E).symm z ∈ (extChartAt I p).target)
    {t₁ t₂ : ℝ} (hat₁ : a ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ ≤ b)
    (hinit_cb : ∀ z ∈ closedBall y₀ (R / 3),
      0 < u t₁ ((extChartAt I p).symm ((chartEucEquiv E).symm z))) :
    ∀ z ∈ ball y₀ R, 0 < u t₂ ((extChartAt I p).symm ((chartEucEquiv E).symm z)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
    (extChartAt I p).symm ∘ (chartEucEquiv E).symm
  let K_cyl : Set (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) := Icc t₁ t₂ ×ˢ closedBall y₀ R
  have hΩ_open : IsOpen Ω := isOpen_chartEuc_preimage p
  have hψ_sm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ ψ Ω :=
    contMDiffOn_chartEuc_symm p
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc hat₁ ht₂b
  have hIoc_sub : Ioc t₁ t₂ ⊆ Ioc a b :=
    fun t ht' ↦ ⟨lt_of_le_of_lt hat₁ ht'.1, le_trans ht'.2 ht₂b⟩
  have hpair_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ (q.1, ψ q.2)) K_cyl :=
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hψ_sm.comp contDiff_snd.contMDiff.contMDiffOn
        fun (q : ℝ × _) (hq : q ∈ K_cyl) ↦ hcb_tgt _ hq.2)).continuousOn
  have hα_c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ α q.1 (ψ q.2))
      K_cyl :=
    hα_cont.comp hpair_cont fun q hq ↦ ⟨hIcc_sub hq.1, mem_univ _⟩
  have huc_cont : ContinuousOn
      (uncurry (fun t (z : EuclideanSpace ℝ (Fin (finrank ℝ E))) ↦ u t (ψ z))) K_cyl :=
    hu_cont.comp hpair_cont fun q hq ↦ ⟨hIcc_sub hq.1, mem_univ _⟩
  have huc_c2 : ∀ t ∈ Ioc t₁ t₂, ∀ z ∈ closedBall y₀ R, ContDiffAt ℝ 2 (u t ∘ ψ) z :=
    fun t ht' z hz ↦
      (contMDiffOn_iff_contDiffOn.mp ((hu_space t (hIoc_sub ht')).comp_contMDiffOn
        (hψ_sm.of_le (by simp)))).contDiffAt (hΩ_open.mem_nhds (hcb_tgt z hz))
  obtain ⟨hA_cont, hB_cont, hA_posDef⟩ := continuousOn_chartEuc_laplace_coeffs hab hg p
  obtain ⟨lam, hlam_pos, hlam⟩ :=
    exists_ellipticity_on_chart_cyl hα_pos p y₀ R hR hcb_tgt hat₁ ht₁₂ ht₂b hα_c hA_cont hA_posDef
  obtain ⟨M_X, hMX⟩ :=
    exists_X_coord_bound_on_chart_cyl hg hCX p y₀ R hR hcb_tgt hat₁ ht₁₂ ht₂b hA_cont
  exact parabolic_chart_positivity_of_coeffs hγ_nn hα_pos hu_nn hu_time (Ω := Ω) (ψ := ψ)
    hR hcb_tgt hat₁ ht₁₂ ht₂b hinit_cb huc_cont huc_c2
    (fun t w ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      chartInvGramMatrix (I := I) p (ψ w))
    (fun t w ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      ∑ l, ((chartVolumeDensity (I := I) p (ψ w))⁻¹ * ∑ k,
        fderiv ℝ (fun ζ ↦ chartVolumeDensity (I := I) p (ψ ζ) *
          chartInvGramMatrix (I := I) p (ψ ζ) k l) w (EuclideanSpace.single k 1)) •
        EuclideanSpace.single l 1)
    (fun t z ↦ ∑ k, ((trivializationAt E (TangentSpace I) p).localFrameCoeff I
      (Module.finBasis ℝ E) k (ψ z) (X t (ψ z))) • EuclideanSpace.single k 1)
    hα_c hA_cont hB_cont hlam_pos hlam hMX
    (fun t ht' z hz ↦ chart_parabolic_pde_at (p := p) (z := z) (g t)
      (hc_ge t (hIoc_sub ht') (ψ z))
      (hu_nn t (hIcc_sub ⟨ht'.1.le, ht'.2⟩) (ψ z))
      (hu_space t (hIoc_sub ht'))
      (hpde t (hIoc_sub ht') (ψ z))
      (hcb_tgt z hz))

/-- **Strong Parabolic Minimum Principle on a connected boundaryless manifold**:
let `M` be a connected boundaryless smooth manifold carrying a jointly smooth metric family
`g(t)` on `[a, b]` (`a < b`). Suppose `u : ℝ → M → ℝ` is continuous and nonnegative on
`[a, b] × M`, `C²` in space and differentiable in time on `(a, b] × M`, and satisfies
`∂_t u ≥ α(t, x) Δ_{g(t)} u + ⟪X_t, ∇_{g(t)} u⟫_{g(t)} + c(t, x) u` on `(a, b] × M`, where `α > 0`
is jointly continuous, `X` is `g(t)`-bounded, `c` is bounded below, and `u(a, x₀) > 0` for some
`x₀ : M`. Then `u(t, x) > 0` for all `t ∈ (a, b]` and all `x : M`. -/
theorem parabolic_pos_of_nonneg_of_ge_mul_laplaceBeltrami [ConnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    {u u_t α c : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    (hα_cont : ContinuousOn (uncurry α) (Icc a b ×ˢ univ))
    (hα_pos : ∀ t ∈ Icc a b, ∀ x : M, 0 < α t x)
    (hX_bdd : ∃ C_X : ℝ, ∀ t ∈ Ioc a b, ∀ x : M,
      (g t).inner x (X t x) (X t x) ≤ C_X ^ 2)
    (hc_bdd : ∃ γ : ℝ, ∀ t ∈ Ioc a b, ∀ x : M, -γ ≤ c t x)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_nn : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ u t x)
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M, HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      α t x * laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) +
        c t x * u t x ≤ u_t t x)
    (hinit_pos : ∃ x₀ : M, 0 < u a x₀) :
    ∀ t ∈ Ioc a b, ∀ x : M, 0 < u t x := by
  obtain ⟨C_X, hCX⟩ := hX_bdd
  obtain ⟨γ₀, hγ₀⟩ := hc_bdd
  let γ : ℝ := max γ₀ 0
  have hγ_nn : 0 ≤ γ := le_max_right _ _
  have hc_ge : ∀ t ∈ Ioc a b, ∀ x : M, -γ ≤ c t x := fun t ht x ↦
    le_trans (neg_le_neg (le_max_left γ₀ 0)) (hγ₀ t ht x)
  have hchart_step : ∀ (p : M) (y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (R : ℝ),
      0 < R →
      (∀ z ∈ closedBall y₀ R, (chartEucEquiv E).symm z ∈ (extChartAt I p).target) →
      ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ < t₂ → t₂ ≤ b →
      (∀ z ∈ closedBall y₀ (R / 3),
        0 < u t₁ ((extChartAt I p).symm ((chartEucEquiv E).symm z))) →
      ∀ z ∈ ball y₀ R, 0 < u t₂ ((extChartAt I p).symm ((chartEucEquiv E).symm z)) :=
    fun p y₀ R hR hcb_tgt t₁ t₂ hat₁ ht₁₂ ht₂b hinit_cb ↦
      parabolic_chart_positivity_step hab hg hα_cont hα_pos hγ_nn hCX hc_ge hu_cont hu_nn
        hu_space hu_time hpde p y₀ R hR hcb_tgt hat₁ ht₁₂ ht₂b hinit_cb
  have hchart_full : ∀ (p : M) (y₁ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (R_target : ℝ),
      0 < R_target →
      (∀ z ∈ closedBall y₁ R_target, (chartEucEquiv E).symm z ∈ (extChartAt I p).target) →
      ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ < t₂ → t₂ ≤ b →
      0 < u t₁ ((extChartAt I p).symm ((chartEucEquiv E).symm y₁)) →
      ∀ z ∈ ball y₁ R_target, 0 < u t₂ ((extChartAt I p).symm ((chartEucEquiv E).symm z)) := by
    intro p y₁ R_target hRt hcb_tgt t₁ t₂ hat₁ ht₁₂ ht₂b hy₁_pos
    let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
      (extChartAt I p).symm ∘ (chartEucEquiv E).symm
    have hψ_cont : ContinuousOn ψ ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target) :=
      (continuousOn_extChartAt_symm p).comp (chartEucEquiv E).symm.continuous.continuousOn
        fun _ hw ↦ hw
    have hu_t₁_cont : ContinuousAt (fun z ↦ u t₁ (ψ z)) y₁ := by
      have h1 : Continuous (u t₁) :=
        hu_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨⟨hat₁, le_trans ht₁₂.le ht₂b⟩, mem_univ x⟩
      have hΩ_nhds : ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target) ∈ 𝓝 y₁ :=
        ((isOpen_extChartAt_target p).preimage (chartEucEquiv E).symm.continuous).mem_nhds
          (hcb_tgt y₁ (mem_closedBall_self hRt.le))
      exact h1.continuousAt.comp (hψ_cont.continuousAt hΩ_nhds)
    obtain ⟨r_init, hr_init_pos, hr_init_pos_on⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hu_t₁_cont.eventually (lt_mem_nhds hy₁_pos))
    let r₀ : ℝ := min (r_init / 2) (R_target / 3)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr_init_pos) (by positivity)
    have hr₀_init : ∀ z ∈ closedBall y₁ r₀, 0 < u t₁ (ψ z) := fun z hz ↦
      hr_init_pos_on z (lt_of_le_of_lt (mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_init_pos)))
    obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (R_target / r₀) one_lt_two
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let dt : ℝ := (t₂ - t₁) / (N : ℝ)
    have hdt : 0 < dt := div_pos (sub_pos.mpr ht₁₂) hN_pos
    let rad (k : ℕ) : ℝ := min (2 ^ k * r₀) (R_target / 3)
    have hrad_step : ∀ k ≤ N₀,
        ∀ z ∈ closedBall y₁ (rad k), 0 < u (t₁ + (k : ℝ) * dt) (ψ z) := by
      intro k hk
      induction k with
      | zero =>
        simp only [rad, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
        rw [min_eq_left (min_le_right _ _)]
        exact hr₀_init
      | succ k ih =>
        have hk_le : k ≤ N₀ := Nat.le_of_succ_le hk
        have hrad_pos : 0 < rad k := lt_min (by positivity) (by positivity)
        have h3rad_le : 3 * rad k ≤ R_target := by
          have : rad k ≤ R_target / 3 := min_le_right _ _
          linarith
        have ht_k_ge : a ≤ t₁ + (k : ℝ) * dt := by
          have : 0 ≤ (k : ℝ) * dt := by positivity
          linarith
        have ht_succ_le : t₁ + ((k + 1 : ℕ) : ℝ) * dt ≤ b := by
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.succ_le_succ hk_le : k + 1 ≤ N₀ + 1)
          have : ((k + 1 : ℕ) : ℝ) * dt ≤ t₂ - t₁ := by
            calc ((k + 1 : ℕ) : ℝ) * dt ≤ (N : ℝ) * dt :=
                  mul_le_mul_of_nonneg_right hkN hdt.le
              _ = t₂ - t₁ := mul_div_cancel₀ _ hN_pos.ne'
          linarith
        have ht_lt : t₁ + (k : ℝ) * dt < t₁ + ((k + 1 : ℕ) : ℝ) * dt := by push_cast; linarith
        have hih' : ∀ z ∈ closedBall y₁ ((3 * rad k) / 3),
            0 < u (t₁ + (k : ℝ) * dt) ((extChartAt I p).symm ((chartEucEquiv E).symm z)) := by
          intro z hz
          rw [mul_div_cancel_left₀ _ (three_ne_zero : (3 : ℝ) ≠ 0)] at hz
          exact ih hk_le z hz
        have hball := hchart_step p y₁ (3 * rad k) (by positivity)
          (fun z hz ↦ hcb_tgt z (closedBall_subset_closedBall h3rad_le hz))
          ht_k_ge ht_lt ht_succ_le hih'
        intro z hz
        have hz_lt : z ∈ ball y₁ (3 * rad k) := by
          rw [mem_ball]
          have hz_le : dist z y₁ ≤ rad (k + 1) := mem_closedBall.mp hz
          have hrad_lt : rad (k + 1) < 3 * rad k := by
            dsimp [rad]
            rcases le_total (2 ^ k * r₀) (R_target / 3) with h1 | h1
            · rw [min_eq_left h1]
              have hle2 : min (2 ^ (k + 1) * r₀) (R_target / 3) ≤ 2 ^ (k + 1) * r₀ :=
                min_le_left _ _
              have hpow : 2 ^ (k + 1) * r₀ = 2 * (2 ^ k * r₀) := by ring
              have hposk : 0 < 2 ^ k * r₀ := by positivity
              linarith
            · rw [min_eq_right h1]
              have : min (2 ^ (k + 1) * r₀) (R_target / 3) ≤ R_target / 3 := min_le_right _ _
              linarith
          exact lt_of_le_of_lt hz_le hrad_lt
        exact hball z hz_lt
    have hrad_N₀ : rad N₀ = R_target / 3 := by
      dsimp [rad]; refine min_eq_right ?_
      have hgt : R_target < 2 ^ N₀ * r₀ := (div_lt_iff₀ hr₀_pos).mp hN₀
      linarith
    have ht_N₀_ge : a ≤ t₁ + (N₀ : ℝ) * dt := by
      have : 0 ≤ (N₀ : ℝ) * dt := by positivity
      linarith
    have ht_N₀_lt : t₁ + (N₀ : ℝ) * dt < t₂ := by
      have : (N₀ : ℝ) * dt < (N : ℝ) * dt :=
        mul_lt_mul_of_pos_right (by dsimp [N]; exact_mod_cast Nat.lt_succ_self N₀) hdt
      have hNdt : (N : ℝ) * dt = t₂ - t₁ := mul_div_cancel₀ _ hN_pos.ne'
      linarith
    exact hchart_step p y₁ R_target hRt hcb_tgt ht_N₀_ge ht_N₀_lt ht₂b
      (hrad_N₀ ▸ hrad_step N₀ le_rfl)
  let Reach : Set M := {x : M | ∀ t ∈ Ioc a b, 0 < u t x}
  have hex_nbhd : ∀ p : M, ∃ (R_p : ℝ) (W_p : Set M), 0 < R_p ∧ IsOpen W_p ∧ p ∈ W_p ∧
      (∀ w ∈ closedBall (chartEucEquiv E (extChartAt I p p)) (2 * R_p),
        (chartEucEquiv E).symm w ∈ (extChartAt I p).target) ∧
      (∀ q ∈ W_p, q ∈ (extChartAt I p).source ∧
        dist (chartEucEquiv E (extChartAt I p q)) (chartEucEquiv E (extChartAt I p p)) < R_p / 2) :=
    fun p ↦ by
      let z_p := chartEucEquiv E (extChartAt I p p)
      have hopen_tgt : IsOpen ((chartEucEquiv E).symm ⁻¹' (extChartAt I p).target) :=
        isOpen_chartEuc_preimage p
      have hzp_mem : z_p ∈ (chartEucEquiv E).symm ⁻¹' (extChartAt I p).target := by
        change (chartEucEquiv E).symm (chartEucEquiv E (extChartAt I p p)) ∈ (extChartAt I p).target
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact mem_extChartAt_target p
      obtain ⟨r_o, hr_o, hball_o⟩ := Metric.isOpen_iff.mp hopen_tgt z_p hzp_mem
      let R_p : ℝ := r_o / 3
      have hRp : 0 < R_p := by dsimp [R_p]; positivity
      have hcb_2 : ∀ w ∈ closedBall z_p (2 * R_p),
          (chartEucEquiv E).symm w ∈ (extChartAt I p).target := fun w hw ↦
        hball_o (lt_of_le_of_lt (mem_closedBall.mp hw) (by dsimp [R_p]; linarith))
      let W_p : Set M := (extChartAt I p).source ∩
        (fun q ↦ chartEucEquiv E (extChartAt I p q)) ⁻¹' ball z_p (R_p / 2)
      have hWp_open : IsOpen W_p := by
        have hcont : ContinuousOn (fun q ↦ chartEucEquiv E (extChartAt I p q))
            (extChartAt I p).source :=
          (chartEucEquiv E).continuous.comp_continuousOn (continuousOn_extChartAt p)
        exact hcont.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
      exact ⟨R_p, W_p, hRp, hWp_open, ⟨mem_extChartAt_source p, by simp [z_p, half_pos hRp]⟩,
        hcb_2, fun q hq ↦ ⟨hq.1, hq.2⟩⟩
  have hReach_ne : Reach.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hinit_pos
    obtain ⟨R₀, _, hR₀, _, _, hcb₀, _⟩ := hex_nbhd x₀
    refine ⟨x₀, fun t ht ↦ ?_⟩
    let z₀ := chartEucEquiv E (extChartAt I x₀ x₀)
    have hx₀_eq : (extChartAt I x₀).symm ((chartEucEquiv E).symm z₀) = x₀ := by
      dsimp [z₀]; rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    have hpos_z := hchart_full x₀ z₀ R₀ hR₀
      (fun w hw ↦ hcb₀ w (closedBall_subset_closedBall (by linarith) hw))
      le_rfl ht.1 ht.2 (by rwa [hx₀_eq]) z₀ (mem_ball_self hR₀)
    rwa [hx₀_eq] at hpos_z
  have hReach_open : IsOpen Reach := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨R_p, W_p, hRp, hWp_open, hp_mem, hcb_2, hWp_prop⟩ := hex_nbhd p
    refine ⟨W_p, fun q hq t ht ↦ ?_, hWp_open, hp_mem⟩
    obtain ⟨hq_src, hq_dist⟩ := hWp_prop q hq
    let t_mid : ℝ := (a + t) / 2
    have ht_mid : t_mid ∈ Ioc a b := ⟨by dsimp [t_mid]; linarith [ht.1],
      by dsimp [t_mid]; linarith [ht.1, ht.2]⟩
    let z_p := chartEucEquiv E (extChartAt I p p)
    let z_q := chartEucEquiv E (extChartAt I p q)
    have hp_eq : (extChartAt I p).symm ((chartEucEquiv E).symm z_p) = p := by
      dsimp [z_p]; rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I p).left_inv (mem_extChartAt_source p)
    have hq_eq : (extChartAt I p).symm ((chartEucEquiv E).symm z_q) = q := by
      dsimp [z_q]; rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I p).left_inv hq_src
    have hpos_q := hchart_full p z_p R_p hRp
      (fun w hw ↦ hcb_2 w (closedBall_subset_closedBall (by linarith) hw))
      ht_mid.1.le (by dsimp [t_mid]; linarith [ht.1]) ht.2
      (by rw [hp_eq]; exact hp t_mid ht_mid) z_q
      (mem_ball.mpr (lt_trans hq_dist (half_lt_self hRp)))
    rwa [hq_eq] at hpos_q
  have hReach_closed : IsClosed Reach := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp_not
    obtain ⟨R_p, W_p, hRp, hWp_open, hp_mem, hcb_2, hWp_prop⟩ := hex_nbhd p
    refine ⟨W_p, fun q hq hq_in ↦ hp_not fun t ht ↦ ?_, hWp_open, hp_mem⟩
    obtain ⟨hq_src, hq_dist⟩ := hWp_prop q hq
    let t_mid : ℝ := (a + t) / 2
    have ht_mid : t_mid ∈ Ioc a b := ⟨by dsimp [t_mid]; linarith [ht.1],
      by dsimp [t_mid]; linarith [ht.1, ht.2]⟩
    let z_p := chartEucEquiv E (extChartAt I p p)
    let z_q := chartEucEquiv E (extChartAt I p q)
    have hp_eq : (extChartAt I p).symm ((chartEucEquiv E).symm z_p) = p := by
      dsimp [z_p]; rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I p).left_inv (mem_extChartAt_source p)
    have hq_eq : (extChartAt I p).symm ((chartEucEquiv E).symm z_q) = q := by
      dsimp [z_q]; rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I p).left_inv hq_src
    have hcb_q : ∀ w ∈ closedBall z_q R_p,
        (chartEucEquiv E).symm w ∈ (extChartAt I p).target := fun w hw ↦
      hcb_2 w (mem_closedBall.mpr (by
        have := dist_triangle w z_q z_p
        have := mem_closedBall.mp hw
        linarith))
    have hpos_p := hchart_full p z_q R_p hRp hcb_q
      ht_mid.1.le (by dsimp [t_mid]; linarith [ht.1]) ht.2
      (by rw [hq_eq]; exact hq_in t_mid ht_mid) z_p
      (mem_ball.mpr (by rw [dist_comm]; exact lt_trans hq_dist (half_lt_self hRp)))
    rwa [hp_eq] at hpos_p
  have hReach_univ : Reach = univ := IsClopen.eq_univ ⟨hReach_closed, hReach_open⟩ hReach_ne
  intro t ht x
  exact (Set.eq_univ_iff_forall.mp hReach_univ x) t ht

variable [T2Space M]

/-- **Strict lower bound dichotomy for scalar curvature along Ricci flow**:
on a compact connected boundaryless manifold (`n ≥ 1`), if `R(a, ·) ≥ m ≥ 0` and `R(a, x₀) > m`
at some point `x₀`, then `R(t, x) > m` for all `t ∈ (a, b]` and all `x : M`. -/
theorem ricciFlow_scalarCurvature_gt_of_ge_and_ne
    [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a < b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hm : 0 ≤ m)
    (hge : ∀ x : M, m ≤ metricScalarCurvature (g a) x)
    (hne : ∃ x₀ : M, m < metricScalarCurvature (g a) x₀) :
    ∀ t ∈ Ioc a b, ∀ x : M, m < metricScalarCurvature (g t) x := by
  have _ := hm; have _ := hn
  have hge_all := hg.scalarCurvature_ge_of_lower_bound_on_Ico hab.le hbc hge
  let u (t : ℝ) (x : M) : ℝ := metricScalarCurvature (g t) x - m
  have hu_nn : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ u t x := fun t ht x ↦
    sub_nonneg.mpr (hge_all t ht x)
  have hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ) :=
    (continuousOn_metricScalarCurvature_Icc hab.le hbc hg.smooth).sub continuousOn_const
  have hpos := parabolic_pos_of_nonneg_of_ge_mul_laplaceBeltrami hab
    (hg.smooth.mono (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    (α := fun _ _ ↦ 1)
    (u := u)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (c := fun _ _ ↦ 0) (X := fun _ _ ↦ 0)
    continuousOn_const (fun _ _ _ ↦ zero_lt_one)
    ⟨0, fun t _ x ↦ by simp⟩ ⟨(0 : ℝ), fun _ _ _ ↦ by simp⟩
    hu_cont hu_nn
    (fun t _ ↦ (contMDiff_metricScalarCurvature_slice (g t)).sub contMDiff_const)
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hraw := (hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x
      exact (hraw.sub_const m).hasDerivWithinAt)
    (fun t _ x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (g t)
      dsimp only [u]
      have hfun : (fun y ↦ metricScalarCurvature (g t) y - m) =
          (leviCivitaConnection I M).scalarCurvature - fun _ ↦ m :=
        funext fun y ↦ congrArg (· - m)
          (metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y)
      rw [hfun, laplaceBeltrami_sub I
          ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := 2))
          contMDiff_const x, laplaceBeltrami_const, sub_zero, one_mul, inner_zero_left,
        add_zero, zero_mul, add_zero]
      linarith [bilinTensorNormSq_nonneg I M (ricciTensorCLM I M x)])
    (let ⟨x₀, hx₀⟩ := hne; ⟨x₀, sub_pos.mpr hx₀⟩)
  intro t ht x; exact sub_pos.mp (hpos t ht x)

/-- **Strict scalar curvature positivity under Ricci flow from `R(a) ≥ 0` and `R(a) ≢ 0`**:
on a compact connected boundaryless manifold (`n ≥ 1`), if `R(a, ·) ≥ 0` and `R(a, x₀) > 0` at
some point `x₀`, then `R(t, x) > 0` for all `t ∈ (a, b]` and all `x : M`. -/
theorem ricciFlow_scalarCurvature_pos_of_nonneg_and_ne
    [CompactSpace M] [ConnectedSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hnn : ∀ x : M, 0 ≤ metricScalarCurvature (g a) x)
    (hne : ∃ x₀ : M, 0 < metricScalarCurvature (g a) x₀) :
    ∀ t ∈ Ioc a b, ∀ x : M, 0 < metricScalarCurvature (g t) x :=
  ricciFlow_scalarCurvature_gt_of_ge_and_ne hn hab hbc hg le_rfl hnn hne

/-- **Strict scalar curvature positivity under Yamabe flow from `R(a) ≥ 0` and `R(a) ≢ 0`**
(`finrank ℝ E ≥ 2`): on a compact connected boundaryless manifold of dimension `n ≥ 2`, if
`R(a, ·) ≥ 0` and `R(a, x₀) > 0` at some point `x₀`, then `R(t, x) > 0` for all `t ∈ (a, b]`
and all `x : M`. -/
theorem IsSmoothYamabeFlowOn.scalarCurvature_pos_of_nonneg_and_ne
    [CompactSpace M] [ConnectedSpace M] (hn : 2 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (hg : IsSmoothYamabeFlowOn g (Ico a c))
    (hnn : ∀ x : M, 0 ≤ metricScalarCurvature (g a) x)
    (hne : ∃ x₀ : M, 0 < metricScalarCurvature (g a) x₀) :
    ∀ t ∈ Ioc a b, ∀ x : M, 0 < metricScalarCurvature (g t) x := by
  have hn1 : 0 < (finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hnn_all := hg.scalarCurvature_ge_of_lower_bound_on_Ico (by omega) hab.le hbc hnn
  exact parabolic_pos_of_nonneg_of_ge_mul_laplaceBeltrami hab
    (hg.smooth.mono (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    (α := fun _ _ ↦ (finrank ℝ E : ℝ) - 1)
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      ((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x ^ 2)
    (c := fun _ _ ↦ 0) (X := fun _ _ ↦ 0)
    continuousOn_const (fun _ _ _ ↦ hn1)
    ⟨0, fun _ _ _ ↦ by simp⟩ ⟨(0 : ℝ), fun _ _ _ ↦ by simp⟩
    (continuousOn_metricScalarCurvature_Icc hab.le hbc hg.smooth)
    hnn_all
    (fun t _ ↦ contMDiff_metricScalarCurvature_slice (g t))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt)
    (fun t _ x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      dsimp only
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
        inner_zero_left, add_zero, zero_mul, add_zero]
      linarith [sq_nonneg ((leviCivitaConnection I M).scalarCurvature x)])
    hne

end StrongParabolicMinimum

end Manifold
