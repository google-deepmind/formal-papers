module

public import PaperLib.Dynamics.SingularPerturbation.Basic

import PaperLib.Dynamics.SingularPerturbation.HalfLineContraction
import PaperLib.Dynamics.SingularPerturbation.HalfLineGreen
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Local Invariant Center-Stable and Center-Unstable Foliations for Persisting Slow Manifolds

Construction of local $C^{r+1}$ center-stable and center-unstable invariant foliation graphs
$\sigma_s, \sigma_u$ (`Dynamics.HasLocalInvariantFoliations`) around a $C^{r+2}$ persisting slow
manifold $x = h(y, \epsilon)$ of a finite-dimensional normally hyperbolic slow-fast system
$\epsilon \dot x = f(x, y, \epsilon)$, $\dot y = g(x, y, \epsilon)$ ($r \ge 1$).

## Main declarations

* `Dynamics.exists_hasLocalInvariantFoliations_of_contDiff_succ`: given $r \ge 1$, $C^{r+2}$ data
  $(f, g, h_0)$ with fast normal hyperbolicity over $U_s$, a compact subset $K_s \subseteq U_s$,
  and a persisting slow manifold $h$ of class $C^{r+2}$ on $V_s \times B(0, \epsilon_0)$, there
  exist uniform constants $\mu > 0$ and $C_{\mathrm{attr}} \ge 1$ witnessing
  `Dynamics.HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr`.
* `Dynamics.exists_nontrivial_hasLocalInvariantFoliations`,
  `Dynamics.not_hasLocalInvariantFoliations_gt_one`: positive and negative `[Nontrivial]`
  witnesses establishing existence and sharp spectral decay rate $\mu \le 1$ on $\dot x = -x$.
-/

@[expose] public section

namespace Dynamics

open Filter Metric NormedSpace Set Topology
open scoped ContDiff NNReal

/-! ### Section 1: Local $C^{r+1}$ center-stable foliation around a basepoint $y_0 \in K_s$ -/

section CenterStableLocal

private theorem exists_localized_rectified_field
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hUf : IsOpen Uf)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hnh : IsNormallyHyperbolicFast f Uf Us h0)
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h)
    (hh_succ : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    {y₀ : Es} (hy₀ : y₀ ∈ Ks)
    {L_max δ_extra : ℝ} (hL_max_pos : 0 < L_max) (hδ_extra_pos : 0 < δ_extra) :
    ∃ κ > 0, ∃ ρ_s > 0, ∃ ε_s ∈ Set.Ioo 0 ε₀,
      ∃ N_tilde : Ef × Es × ℝ → Ef × Es × ℝ,
        Metric.ball y₀ ρ_s ⊆ Vs ∧
        ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) N_tilde ∧
        HasCompactSupport N_tilde ∧
        (∀ z, ‖fderiv ℝ N_tilde z‖ ≤ L_max) ∧
        (∀ z, z.1 = 0 → (N_tilde z).1 = 0) ∧
        (∀ z, (N_tilde z).2.2 = 0) ∧
        (∀ w : Ef, ‖w‖ ≤ (3 / 2 : ℝ) * ρ_s →
          ∀ y ∈ Metric.ball y₀ ρ_s, ∀ ε ∈ Metric.ball (0 : ℝ) ε_s,
            let R := f (h y ε + w) y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε + w) y ε)
            let L₀ := fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)
            h y ε + w ∈ Uf ∧
              N_tilde (w, y - y₀, κ⁻¹ * ε) = (R - L₀ w, ε • g (h y ε + w) y ε, 0) ∧
              ‖R - L₀ w‖ ≤ δ_extra * ‖w‖) := by
  obtain ⟨hVs_open, hKs_Vs, hVs_Us, hε₀_pos, hball_I, _, _, hh_zero, _, hh_res, _⟩ :=
    isPersistingSlowManifold_iff.mp hpers
  have hnh_iff := isNormallyHyperbolicFast_iff.mp hnh
  have hcrit_iff := isSlowFastCriticalManifold_iff.mp hnh_iff.1
  have hy₀_Vs : y₀ ∈ Vs := hKs_Vs hy₀
  have hy₀_Us : y₀ ∈ Us := hVs_Us hy₀_Vs
  have hy₀_h0 : h y₀ 0 = h0 y₀ := hh_zero y₀ hy₀_Vs
  have hh0_Uf : h0 y₀ ∈ Uf := hcrit_iff.2.2.1 y₀ hy₀_Us
  let L₀ : Ef →L[ℝ] Ef := fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)
  let h_u : Es × ℝ → Ef := fun p ↦ h p.1 p.2
  let f_u : Ef × Es × ℝ → Ef := fun q ↦ f q.1 q.2.1 q.2.2
  let g_u : Ef × Es × ℝ → Es := fun q ↦ g q.1 q.2.1 q.2.2
  let R_rect (w : Ef) (y : Es) (ε : ℝ) : Ef :=
    f (h y ε + w) y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε + w) y ε)
  have hΩ_h : IsOpen (Vs ×ˢ ball (0 : ℝ) ε₀) := hVs_open.prod isOpen_ball
  have hh_fderiv_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ h_u)
      (Vs ×ˢ ball (0 : ℝ) ε₀) := by
    have hh_eq : ContDiffOn ℝ (((r + 1 : ℕ) : WithTop ℕ∞) + 1) h_u (Vs ×ˢ ball (0 : ℝ) ε₀) :=
      by exact_mod_cast hh_succ
    exact ((contDiffOn_succ_iff_fderivWithin hΩ_h.uniqueDiffOn).mp hh_eq).2.2.congr
      fun p hp ↦ (fderivWithin_of_isOpen hΩ_h hp).symm
  let Dy_h : Es × ℝ → (Es →L[ℝ] Ef) := fun p ↦ fderiv ℝ (fun y' ↦ h y' p.2) p.1
  have hDy_h_eq (p : Es × ℝ) (hp : p ∈ Vs ×ˢ ball (0 : ℝ) ε₀) :
      Dy_h p = (fderiv ℝ h_u p).comp (ContinuousLinearMap.inl ℝ Es ℝ) := by
    have hd : DifferentiableAt ℝ h_u p :=
      (hh_succ.contDiffAt (hΩ_h.mem_nhds hp)).differentiableAt
        (by exact_mod_cast (by omega : r + 2 ≠ 0))
    have hinl_p : HasFDerivAt (fun y' : Es ↦ (y', p.2))
        (ContinuousLinearMap.inl ℝ Es ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (hd.hasFDerivAt.comp p.1 hinl_p).fderiv
  have hDy_h_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) Dy_h (Vs ×ˢ ball (0 : ℝ) ε₀) :=
    (((ContinuousLinearMap.compL ℝ Es (Es × ℝ) Ef).flip
      (ContinuousLinearMap.inl ℝ Es ℝ)).contDiff.comp_contDiffOn hh_fderiv_cr1).congr hDy_h_eq
  obtain ⟨r_Uf, hr_Uf_pos, hball_Uf⟩ := Metric.isOpen_iff.mp hUf (h0 y₀) hh0_Uf
  obtain ⟨r_Vs, hr_Vs_pos, hball_Vs⟩ := Metric.isOpen_iff.mp hVs_open y₀ hy₀_Vs
  have hh_contAt : ContinuousAt h_u (y₀, 0) :=
    (hh_succ.contDiffAt (hΩ_h.mem_nhds ⟨hy₀_Vs, mem_ball_self hε₀_pos⟩)).continuousAt
  obtain ⟨r_h0, hr_h0_pos, hball_h0⟩ :=
    Metric.continuousAt_iff.mp hh_contAt (r_Uf / 2) (half_pos hr_Uf_pos)
  let r_h : ℝ := min r_h0 (min r_Vs (ε₀ / 2))
  have hr_h_pos : 0 < r_h := lt_min hr_h0_pos (lt_min hr_Vs_pos (half_pos hε₀_pos))
  let Ω₀ : Set (Ef × Es × ℝ) := ball (0 : Ef) (r_Uf / 2) ×ˢ ball (0 : Es) r_h ×ˢ ball (0 : ℝ) r_h
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have h0_Ω₀ : (0 : Ef × Es × ℝ) ∈ Ω₀ :=
    ⟨mem_ball_self (half_pos hr_Uf_pos), mem_ball_self hr_h_pos, mem_ball_self hr_h_pos⟩
  have hΩ₀_sub (z : Ef × Es × ℝ) (hz : z ∈ Ω₀) :
      (y₀ + z.2.1, z.2.2) ∈ Vs ×ˢ ball (0 : ℝ) ε₀ ∧
        (h (y₀ + z.2.1) z.2.2 + z.1, y₀ + z.2.1, z.2.2) ∈ Uf ×ˢ Us ×ˢ I := by
    obtain ⟨hw_b, hdy_b, he_b⟩ := hz
    rw [mem_ball_zero_iff] at hw_b hdy_b he_b
    have hy_Vs : y₀ + z.2.1 ∈ Vs := by
      refine hball_Vs ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hdy_b.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have he_ε₀ : z.2.2 ∈ ball (0 : ℝ) ε₀ := by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le he_b
        (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith))
    have hdist_p : dist (y₀ + z.2.1, z.2.2) (y₀, (0 : ℝ)) < r_h0 := by
      rw [Prod.dist_eq, dist_eq_norm, add_sub_cancel_left, dist_zero_right]
      exact max_lt (hdy_b.trans_le (min_le_left _ _)) (he_b.trans_le (min_le_left _ _))
    have hh_dist : ‖h (y₀ + z.2.1) z.2.2 - h0 y₀‖ < r_Uf / 2 := by
      simpa only [h_u, hy₀_h0, dist_eq_norm] using hball_h0 hdist_p
    have hx_Uf : h (y₀ + z.2.1) z.2.2 + z.1 ∈ Uf := by
      refine hball_Uf ?_
      rw [mem_ball, dist_eq_norm, show h (y₀ + z.2.1) z.2.2 + z.1 - h0 y₀ =
        (h (y₀ + z.2.1) z.2.2 - h0 y₀) + z.1 by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact ⟨⟨hy_Vs, he_ε₀⟩, hx_Uf, hVs_Us hy_Vs, hball_I he_ε₀⟩
  let Φ_ye : Ef × Es × ℝ → Es × ℝ := fun z ↦ (y₀ + z.2.1, z.2.2)
  have hΦ_ye_cr2 : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) Φ_ye :=
    (contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  let Φ_xyz : Ef × Es × ℝ → Ef × Es × ℝ :=
    fun z ↦ (h_u (Φ_ye z) + z.1, y₀ + z.2.1, z.2.2)
  have hΦ_xyz_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) Φ_xyz Ω₀ := by
    have hh_comp : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (h_u ∘ Φ_ye) Ω₀ :=
      hh_succ.comp hΦ_ye_cr2.contDiffOn fun z hz ↦ (hΩ₀_sub z hz).1
    exact ((hh_comp.of_le (by exact_mod_cast Nat.le_succ (r + 1))).add
      contDiff_fst.contDiffOn).prodMk
      ((hΦ_ye_cr2.of_le (by exact_mod_cast Nat.le_succ (r + 1))).contDiffOn)
  let G_shift : Ef × Es × ℝ → Es := fun z ↦ g_u (Φ_xyz z)
  have hG_shift_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) G_shift Ω₀ :=
    (hg.of_le (by exact_mod_cast Nat.le_succ (r + 1))).comp hΦ_xyz_cr1 fun z hz ↦ (hΩ₀_sub z hz).2
  let R_shift : Ef × Es × ℝ → Ef := fun z ↦ R_rect z.1 (y₀ + z.2.1) z.2.2 - L₀ z.1
  have hR_shift_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) R_shift Ω₀ := by
    have hf_part : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun z ↦ f_u (Φ_xyz z)) Ω₀ :=
      (hf.of_le (by exact_mod_cast Nat.le_succ (r + 1))).comp hΦ_xyz_cr1
        fun z hz ↦ (hΩ₀_sub z hz).2
    have hDy_part : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun z ↦ Dy_h (Φ_ye z)) Ω₀ :=
      hDy_h_cr1.comp (hΦ_ye_cr2.of_le (by exact_mod_cast Nat.le_succ (r + 1))).contDiffOn
        fun z hz ↦ (hΩ₀_sub z hz).1
    have hsmul_part : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun z : Ef × Es × ℝ ↦ z.2.2 • Dy_h (Φ_ye z) (G_shift z)) Ω₀ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.smul (hDy_part.clm_apply hG_shift_cr1)
    exact (hf_part.sub hsmul_part).sub (L₀.contDiff.comp contDiff_fst).contDiffOn
  have hR_shift_zero_w (dy : Es) (ε : ℝ) (hz : ((0 : Ef), dy, ε) ∈ Ω₀) :
      R_shift (0, dy, ε) = 0 := by
    obtain ⟨⟨hy_Vs, he_ε₀⟩, _⟩ := hΩ₀_sub (0, dy, ε) hz
    have hres := invarianceResidualPDE_eq_zero_iff.mp (hh_res (y₀ + dy) hy_Vs ε he_ε₀)
    dsimp only [R_shift, R_rect]
    rw [add_zero, map_zero, sub_zero, hres, sub_self]
  have hfderiv_R_shift_zero : fderiv ℝ R_shift 0 = 0 := by
    have hR_diff : DifferentiableAt ℝ R_shift 0 :=
      (hR_shift_cr1.contDiffAt (hΩ₀_open.mem_nhds h0_Ω₀)).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero r)
    refine ContinuousLinearMap.ext fun ⟨v_w, v_y, v_e⟩ ↦ ?_
    have hv_split : (v_w, v_y, v_e) = (v_w, (0 : Es), (0 : ℝ)) + ((0 : Ef), v_y, v_e) :=
      Prod.ext (add_zero v_w).symm (Prod.ext (zero_add v_y).symm (zero_add v_e).symm)
    rw [hv_split, map_add, zero_apply]
    have hw_zero : fderiv ℝ R_shift 0 (v_w, 0, 0) = 0 := by
      have hinl : HasFDerivAt (fun w : Ef ↦ (w, (0 : Es), (0 : ℝ)))
          (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)) 0 :=
        (hasFDerivAt_id (0 : Ef)).prodMk (hasFDerivAt_const ((0 : Es), (0 : ℝ)) (0 : Ef))
      have hcomp1 := hR_diff.hasFDerivAt.comp (0 : Ef) hinl
      have hf_diff0 : HasFDerivAt (fun x : Ef ↦ f x y₀ 0) L₀ (h0 y₀ + 0) := by
        rw [add_zero]
        exact (hnh_iff.2 y₀ hy₀_Us).1.hasFDerivAt
      have hshift_w : HasFDerivAt (fun w : Ef ↦ h0 y₀ + w) (ContinuousLinearMap.id ℝ Ef) 0 :=
        (ContinuousLinearMap.id ℝ Ef).hasFDerivAt.const_add (h0 y₀)
      have hcomp2 : HasFDerivAt (fun w : Ef ↦ R_shift (w, 0, 0)) (0 : Ef →L[ℝ] Ef) 0 := by
        have h1 := (HasFDerivAt.comp (0 : Ef) hf_diff0 hshift_w).sub L₀.hasFDerivAt
        rw [ContinuousLinearMap.comp_id, sub_self] at h1
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
        dsimp only [R_shift, R_rect]
        rw [add_zero, hy₀_h0, zero_smul, sub_zero]
        rfl
      exact DFunLike.congr_fun (hcomp1.unique hcomp2) v_w
    have hp_zero : fderiv ℝ R_shift 0 (0, v_y, v_e) = 0 := by
      have hinr : HasFDerivAt (fun p : Es × ℝ ↦ ((0 : Ef), p))
          (ContinuousLinearMap.inr ℝ Ef (Es × ℝ)) 0 :=
        (hasFDerivAt_const (0 : Ef) (0 : Es × ℝ)).prodMk (hasFDerivAt_id (0 : Es × ℝ))
      have hcomp1 := hR_diff.hasFDerivAt.comp (0 : Es × ℝ) hinr
      have hcomp2 : HasFDerivAt (fun p : Es × ℝ ↦ R_shift (0, p))
          (0 : (Es × ℝ) →L[ℝ] Ef) 0 := by
        refine (hasFDerivAt_const (0 : Ef) (0 : Es × ℝ)).congr_of_eventuallyEq ?_
        have hopen_p : IsOpen (ball (0 : Es) r_h ×ˢ ball (0 : ℝ) r_h) :=
          isOpen_ball.prod isOpen_ball
        filter_upwards [hopen_p.mem_nhds ⟨mem_ball_self hr_h_pos, mem_ball_self hr_h_pos⟩]
          with p hp
        exact hR_shift_zero_w p.1 p.2 ⟨mem_ball_self (half_pos hr_Uf_pos), hp⟩
      exact DFunLike.congr_fun (hcomp1.unique hcomp2) (v_y, v_e)
    rw [hw_zero, hp_zero, add_zero]
  obtain ⟨C_cut, hC_cut_nn, hcut_all⟩ := TauCeti.exists_cutoff_fderiv_bound (E := Ef × Es × ℝ)
  let C_mult : ℝ := 1 + 2 * C_cut
  have hC_mult_pos : 0 < C_mult := by linarith
  let δ_target : ℝ := min (L_max / (2 * C_mult)) δ_extra
  have hδ_target_pos : 0 < δ_target := lt_min (by positivity) hδ_extra_pos
  let κ : ℝ := min 1 (δ_target / (2 * (‖g (h0 y₀) y₀ 0‖ + 1)))
  have hκ_pos : 0 < κ := lt_min one_pos (by positivity)
  let S_κ : (Ef × Es × ℝ) →L[ℝ] (Ef × Es × ℝ) :=
    (ContinuousLinearMap.fst ℝ Ef (Es × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ Es ℝ).comp (ContinuousLinearMap.snd ℝ Ef (Es × ℝ))).prod
        (κ • ((ContinuousLinearMap.snd ℝ Es ℝ).comp (ContinuousLinearMap.snd ℝ Ef (Es × ℝ)))))
  let Ω_κ : Set (Ef × Es × ℝ) := S_κ ⁻¹' Ω₀
  have hΩ_κ_open : IsOpen Ω_κ := hΩ₀_open.preimage S_κ.continuous
  have h0_Ω_κ : (0 : Ef × Es × ℝ) ∈ Ω_κ := by simpa only [Ω_κ, mem_preimage, map_zero] using h0_Ω₀
  let snd_e : (Ef × Es × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Es ℝ).comp (ContinuousLinearMap.snd ℝ Ef (Es × ℝ))
  let F_raw : Ef × Es × ℝ → Ef × Es × ℝ :=
    fun z ↦ (R_shift (S_κ z), (κ * snd_e z) • G_shift (S_κ z), (0 : ℝ))
  have hF_raw_zero : F_raw 0 = 0 := by
    dsimp only [F_raw]
    rw [map_zero, map_zero, mul_zero, zero_smul]
    change (R_shift (0, 0, 0), (0 : Es), (0 : ℝ)) = 0
    rw [hR_shift_zero_w 0 0 h0_Ω₀]
    rfl
  have hF_raw_cr1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F_raw Ω_κ := by
    have h1 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (R_shift ∘ S_κ) Ω_κ :=
      hR_shift_cr1.comp S_κ.contDiff.contDiffOn (mapsTo_preimage _ _)
    have h2 : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (G_shift ∘ S_κ) Ω_κ :=
      hG_shift_cr1.comp S_κ.contDiff.contDiffOn (mapsTo_preimage _ _)
    exact h1.prodMk (((contDiff_const.mul snd_e.contDiff).contDiffOn.smul h2).prodMk
      contDiffOn_const)
  have hDF_raw_zero : ‖fderiv ℝ F_raw 0‖ < δ_target := by
    have hR0 : HasFDerivAt (fun z ↦ R_shift (S_κ z)) (0 : (Ef × Es × ℝ) →L[ℝ] Ef) 0 := by
      have hdR : HasFDerivAt R_shift (0 : (Ef × Es × ℝ) →L[ℝ] Ef) (S_κ 0) := by
        rw [map_zero, ← hfderiv_R_shift_zero]
        exact ((hR_shift_cr1.contDiffAt (hΩ₀_open.mem_nhds h0_Ω₀)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero r)).hasFDerivAt
      have hcomp := HasFDerivAt.comp (0 : Ef × Es × ℝ) hdR S_κ.hasFDerivAt
      rwa [ContinuousLinearMap.zero_comp] at hcomp
    have hdG0 : DifferentiableAt ℝ (fun z ↦ G_shift (S_κ z)) 0 := by
      have hdG_at : DifferentiableAt ℝ G_shift (S_κ 0) := by
        rw [map_zero]
        exact (hG_shift_cr1.contDiffAt (hΩ₀_open.mem_nhds h0_Ω₀)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero r)
      exact DifferentiableAt.comp (0 : Ef × Es × ℝ) hdG_at S_κ.differentiableAt
    have hsc0 : HasFDerivAt (fun z : Ef × Es × ℝ ↦ κ * snd_e z) (κ • snd_e) 0 :=
      snd_e.hasFDerivAt.const_mul κ
    have hG0_val : G_shift (S_κ 0) = g (h0 y₀) y₀ 0 := by
      change g (h (y₀ + 0) (κ * 0) + 0) (y₀ + 0) (κ * 0) = _
      rw [add_zero, mul_zero, add_zero, hy₀_h0]
    have hsmul0 : HasFDerivAt (fun z ↦ (κ * snd_e z) • G_shift (S_κ z))
        ((κ • snd_e).smulRight (g (h0 y₀) y₀ 0)) 0 := by
      have hraw := hsc0.smul hdG0.hasFDerivAt
      rw [map_zero, mul_zero, zero_smul, zero_add, hG0_val] at hraw
      exact hraw
    let L_0 : (Ef × Es × ℝ) →L[ℝ] (Ef × Es × ℝ) :=
      (0 : (Ef × Es × ℝ) →L[ℝ] Ef).prod
        (((κ • snd_e).smulRight (g (h0 y₀) y₀ 0)).prod (0 : (Ef × Es × ℝ) →L[ℝ] ℝ))
    have hF0 : HasFDerivAt F_raw L_0 0 :=
      hR0.prodMk (hsmul0.prodMk (hasFDerivAt_const (0 : ℝ) (0 : Ef × Es × ℝ)))
    rw [hF0.fderiv]
    have hL0_le : ‖L_0‖ ≤ κ * ‖g (h0 y₀) y₀ 0‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      change max ‖(0 : Ef)‖ (max ‖(κ * z.2.2) • g (h0 y₀) y₀ 0‖ ‖(0 : ℝ)‖) ≤ _
      rw [norm_zero, norm_zero, max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _),
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
      have hz_e : |z.2.2| ≤ ‖z‖ := (le_max_right _ _).trans (norm_snd_le z)
      calc κ * |z.2.2| * ‖g (h0 y₀) y₀ 0‖
          = κ * ‖g (h0 y₀) y₀ 0‖ * |z.2.2| := by ring
        _ ≤ κ * ‖g (h0 y₀) y₀ 0‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_left hz_e (by positivity)
    have hκ_bd : κ * ‖g (h0 y₀) y₀ 0‖ ≤ δ_target / 2 := by
      have hle : κ ≤ δ_target / (2 * (‖g (h0 y₀) y₀ 0‖ + 1)) := min_le_right _ _
      calc κ * ‖g (h0 y₀) y₀ 0‖
          ≤ (δ_target / (2 * (‖g (h0 y₀) y₀ 0‖ + 1))) * (‖g (h0 y₀) y₀ 0‖ + 1) :=
            mul_le_mul hle (by linarith) (norm_nonneg _) (by positivity)
        _ = δ_target / 2 := by
            have hpos : 0 < ‖g (h0 y₀) y₀ 0‖ + 1 := by positivity
            field_simp [hpos.ne']
    linarith
  have hDF_contAt : ContinuousAt (fderiv ℝ F_raw) 0 :=
    (hF_raw_cr1.contDiffAt (hΩ_κ_open.mem_nhds h0_Ω_κ)).continuousAt_fderiv
      (by exact_mod_cast Nat.succ_ne_zero r)
  obtain ⟨r_Ω, hr_Ω_pos, hball_Ω_κ⟩ := Metric.isOpen_iff.mp hΩ_κ_open 0 h0_Ω_κ
  obtain ⟨r_DF, hr_DF_pos, hball_DF⟩ :=
    Metric.continuousAt_iff.mp hDF_contAt (δ_target - ‖fderiv ℝ F_raw 0‖)
      (sub_pos.mpr hDF_raw_zero)
  let r_cut : ℝ := min (r_Ω / 4) (r_DF / 3)
  have hr_cut_pos : 0 < r_cut := lt_min (by positivity) (by positivity)
  have h3r_sub : ball (0 : Ef × Es × ℝ) (3 * r_cut) ⊆ Ω_κ := fun z hz ↦ by
    refine hball_Ω_κ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    have hle : r_cut ≤ r_Ω / 4 := min_le_left _ _
    linarith
  have hDF_closedBall (z : Ef × Es × ℝ) (hz : z ∈ closedBall 0 (2 * r_cut)) :
      ‖fderiv ℝ F_raw z‖ ≤ δ_target := by
    have hz_lt : dist z 0 < r_DF := by
      rw [mem_closedBall_zero_iff] at hz
      rw [dist_zero_right]
      have hle : r_cut ≤ r_DF / 3 := min_le_right _ _
      linarith
    have hd := hball_DF hz_lt
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (fderiv ℝ F_raw z) (fderiv ℝ F_raw 0)]
  have hF_diff_2r (z : Ef × Es × ℝ) (hz : z ∈ closedBall 0 (2 * r_cut)) :
      DifferentiableAt ℝ F_raw z := by
    have hz_3r : z ∈ ball 0 (3 * r_cut) := by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      linarith
    exact (hF_raw_cr1.contDiffAt (hΩ_κ_open.mem_nhds (h3r_sub hz_3r))).differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero r)
  have hF_mvt_zero (z : Ef × Es × ℝ) (hz : z ∈ closedBall 0 (2 * r_cut)) :
      ‖F_raw z‖ ≤ δ_target * ‖z‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall 0 (2 * r_cut))
      (x := 0) (y := z) (fun w hw ↦ hF_diff_2r w hw) (fun w hw ↦ hDF_closedBall w hw)
      (convex_closedBall _ _) (mem_closedBall_self (by positivity)) hz
    simpa only [hF_raw_zero, sub_zero] using hmvt
  have hR_mvt_w (z : Ef × Es × ℝ) (hz : z ∈ closedBall 0 (2 * r_cut)) :
      ‖R_rect z.1 (y₀ + z.2.1) (κ * z.2.2) - L₀ z.1‖ ≤ δ_extra * ‖z.1‖ := by
    have hz0 : ((0 : Ef), z.2) ∈ closedBall (0 : Ef × Es × ℝ) (2 * r_cut) := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (max_le (by rw [norm_zero]; exact norm_nonneg _) (norm_snd_le z)).trans hz
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall 0 (2 * r_cut))
      (x := ((0 : Ef), z.2)) (y := z) (fun w hw ↦ hF_diff_2r w hw)
      (fun w hw ↦ hDF_closedBall w hw) (convex_closedBall _ _) hz0 hz
    have hz0_Ω : S_κ ((0 : Ef), z.2) ∈ Ω₀ :=
      h3r_sub (by
        rw [mem_closedBall_zero_iff] at hz0
        rw [mem_ball_zero_iff]
        linarith)
    have hR0 : R_shift (S_κ ((0 : Ef), z.2)) = 0 := hR_shift_zero_w z.2.1 (κ * z.2.2) hz0_Ω
    have hfst : ‖R_shift (S_κ z) - R_shift (S_κ ((0 : Ef), z.2))‖ ≤
        ‖F_raw z - F_raw ((0 : Ef), z.2)‖ := norm_fst_le (F_raw z - F_raw ((0 : Ef), z.2))
    have hznorm : ‖z - ((0 : Ef), z.2)‖ = ‖z.1‖ := by
      change max ‖z.1 - 0‖ ‖z.2 - z.2‖ = ‖z.1‖
      rw [sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    rw [hR0, sub_zero] at hfst
    rw [hznorm] at hmvt
    exact (hfst.trans hmvt).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  obtain ⟨ρ_cut, ρ_cut', hρ_smooth, hρ_Icc, hρ_one, hρ_zero, hρ_fderiv, hρ_norm, _, _⟩ :=
    hcut_all 0 r_cut hr_cut_pos
  have hρ_tsupp : tsupport ρ_cut ⊆ closedBall (0 : Ef × Es × ℝ) (2 * r_cut) :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot
      rw [mem_closedBall, not_le] at hnot
      exact hz (hρ_zero z hnot)) isClosed_closedBall
  have hρ_cpt : HasCompactSupport ρ_cut :=
    (isCompact_closedBall 0 (2 * r_cut)).of_isClosed_subset (isClosed_tsupport ρ_cut) hρ_tsupp
  let N_tilde : Ef × Es × ℝ → Ef × Es × ℝ := fun z ↦ ρ_cut z • F_raw z
  have hN_cpt : HasCompactSupport N_tilde := hρ_cpt.smul_right
  have hN_cm : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) N_tilde :=
    (hF_raw_cr1.mono h3r_sub).contDiff_smul_of_tsupport_subset isOpen_ball
      (hρ_smooth (r + 1 : ℕ)).contDiffOn
      (hρ_tsupp.trans (closedBall_subset_ball (by linarith)))
  have hDN_le (z : Ef × Es × ℝ) : ‖fderiv ℝ N_tilde z‖ ≤ L_max := by
    by_cases hgt : 2 * r_cut < ‖z‖
    · have hopen_out : IsOpen {w : Ef × Es × ℝ | 2 * r_cut < dist w 0} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hz_out : z ∈ {w : Ef × Es × ℝ | 2 * r_cut < dist w 0} := by
        change 2 * r_cut < dist z 0
        rwa [dist_zero_right]
      have hev : N_tilde =ᶠ[𝓝 z] fun _ ↦ (0 : Ef × Es × ℝ) := by
        filter_upwards [hopen_out.mem_nhds hz_out] with w hw
        change ρ_cut w • F_raw w = 0
        rw [hρ_zero w hw, zero_smul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hL_max_pos.le
    · push Not at hgt
      have hz_cb : z ∈ closedBall 0 (2 * r_cut) := mem_closedBall_zero_iff.mpr hgt
      have hdN := (hρ_fderiv z).smul (hF_diff_2r z hz_cb).hasFDerivAt
      change ‖fderiv ℝ (ρ_cut • F_raw) z‖ ≤ L_max
      rw [hdN.fderiv]
      have hterm1 : ‖ρ_cut z • fderiv ℝ F_raw z‖ ≤ δ_target := by
        rw [norm_smul, Real.norm_of_nonneg (hρ_Icc z).1]
        exact (mul_le_mul (hρ_Icc z).2 (hDF_closedBall z hz_cb)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hterm2 : ‖(ρ_cut' z).smulRight (F_raw z)‖ ≤ 2 * C_cut * δ_target := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        have h1 : |ρ_cut' z v| ≤ (C_cut * r_cut⁻¹) * ‖v‖ :=
          ((ρ_cut' z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hρ_norm z) (norm_nonneg v))
        have h2 : ‖F_raw z‖ ≤ δ_target * (2 * r_cut) :=
          (hF_mvt_zero z hz_cb).trans (mul_le_mul_of_nonneg_left hgt hδ_target_pos.le)
        calc |ρ_cut' z v| * ‖F_raw z‖
            ≤ ((C_cut * r_cut⁻¹) * ‖v‖) * (δ_target * (2 * r_cut)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 2 * C_cut * δ_target * ‖v‖ := by
              field_simp [hr_cut_pos.ne']
      have hsum : δ_target + 2 * C_cut * δ_target ≤ L_max := by
        have hle : δ_target ≤ L_max / (2 * C_mult) := min_le_left _ _
        have heq : δ_target + 2 * C_cut * δ_target = C_mult * δ_target := by
          dsimp only [C_mult]
          ring
        rw [heq]
        calc C_mult * δ_target ≤ C_mult * (L_max / (2 * C_mult)) :=
              mul_le_mul_of_nonneg_left hle hC_mult_pos.le
          _ = L_max / 2 := by
              field_simp [hC_mult_pos.ne']
          _ ≤ L_max := by linarith
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans hsum)
  have hN_eq_raw (z : Ef × Es × ℝ) (hz : z ∈ closedBall 0 r_cut) : N_tilde z = F_raw z := by
    change ρ_cut z • F_raw z = F_raw z
    rw [hρ_one z hz, one_smul]
  have hN_fst_zero (z : Ef × Es × ℝ) (hz1 : z.1 = 0) : (N_tilde z).1 = 0 := by
    by_cases hgt : 2 * r_cut < ‖z‖
    · have hz_out : 2 * r_cut < dist z 0 := by rwa [dist_zero_right]
      change (ρ_cut z • F_raw z).1 = 0
      rw [hρ_zero z hz_out, zero_smul]
      rfl
    · push Not at hgt
      have hz_Ω : S_κ z ∈ Ω₀ := h3r_sub (by rw [mem_ball_zero_iff]; linarith)
      have hSz : S_κ z = (0, z.2.1, κ * z.2.2) := by
        ext
        · exact hz1
        · rfl
        · rfl
      rw [hSz] at hz_Ω
      dsimp only [N_tilde, F_raw]
      rw [hSz, hR_shift_zero_w z.2.1 (κ * z.2.2) hz_Ω]
      exact smul_zero (ρ_cut z)
  have hN_e_zero (z : Ef × Es × ℝ) : (N_tilde z).2.2 = 0 := smul_zero (ρ_cut z)
  let ρ_s : ℝ := min (r_cut / 2) (min (r_Uf / 4) (r_h / 2))
  have hρ_s_pos : 0 < ρ_s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ε_s : ℝ := min (ε₀ / 2) (min (r_h / 2) (κ * (r_cut / 2)))
  have hε_s_pos : 0 < ε_s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_s_lt : ε_s < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hball_ρ_Vs : ball y₀ ρ_s ⊆ Vs := fun y hy ↦ by
    refine hball_Vs ?_
    rw [mem_ball] at hy ⊢
    have h1 : ρ_s ≤ r_h / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r_h ≤ r_Vs := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨κ, hκ_pos, ρ_s, hρ_s_pos, ε_s, ⟨hε_s_pos, hε_s_lt⟩, N_tilde, hball_ρ_Vs,
    hN_cm, hN_cpt, hDN_le, hN_fst_zero, hN_e_zero, ?_⟩
  intro w hw_le y hy ε hε
  dsimp only
  rw [mem_ball_zero_iff] at hε
  rw [mem_ball, dist_eq_norm] at hy
  have hw_uf : ‖w‖ < r_Uf / 2 := by
    have h1 : ρ_s ≤ r_Uf / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hw_cut : ‖w‖ ≤ r_cut := by
    have h1 : ρ_s ≤ r_cut / 2 := min_le_left _ _
    linarith
  have hy_rh : ‖y - y₀‖ < r_h := by
    have h1 : ρ_s ≤ r_h / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hy_cut : ‖y - y₀‖ ≤ r_cut := by
    have h1 : ρ_s ≤ r_cut / 2 := min_le_left _ _
    linarith
  have hε_rh : ‖ε‖ < r_h := by
    have h1 : ε_s ≤ r_h / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_cut : ‖κ⁻¹ * ε‖ ≤ r_cut := by
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le)]
    have h1 : ε_s ≤ κ * (r_cut / 2) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ‖ε‖ < κ * (r_cut / 2) := lt_of_lt_of_le hε h1
    calc κ⁻¹ * ‖ε‖ ≤ κ⁻¹ * (κ * (r_cut / 2)) :=
          mul_le_mul_of_nonneg_left h2.le (inv_nonneg.mpr hκ_pos.le)
      _ = r_cut / 2 := inv_mul_cancel_left₀ hκ_pos.ne' _
      _ ≤ r_cut := by linarith
  have hz_Ω₀ : (w, y - y₀, ε) ∈ Ω₀ :=
    ⟨mem_ball_zero_iff.mpr hw_uf, mem_ball_zero_iff.mpr hy_rh, mem_ball_zero_iff.mpr hε_rh⟩
  have hx_Uf : h y ε + w ∈ Uf := by
    have h2 := (hΩ₀_sub (w, y - y₀, ε) hz_Ω₀).2.1
    simpa only [add_sub_cancel] using h2
  have hz_cut : (w, y - y₀, κ⁻¹ * ε) ∈ closedBall (0 : Ef × Es × ℝ) r_cut := by
    rw [mem_closedBall_zero_iff]
    exact max_le hw_cut (max_le hy_cut hε_cut)
  have hz_2r : (w, y - y₀, κ⁻¹ * ε) ∈ closedBall (0 : Ef × Es × ℝ) (2 * r_cut) :=
    closedBall_subset_closedBall (by linarith) hz_cut
  have hy_eq : y₀ + (y - y₀) = y := add_sub_cancel y₀ y
  have hε_eq : κ * (κ⁻¹ * ε) = ε := mul_inv_cancel_left₀ hκ_pos.ne' ε
  have hN_val : N_tilde (w, y - y₀, κ⁻¹ * ε) =
      (R_rect w y ε - L₀ w, ε • g (h y ε + w) y ε, 0) := by
    rw [hN_eq_raw _ hz_cut]
    dsimp only [F_raw, R_shift, R_rect, G_shift, Φ_xyz, Φ_ye, S_κ, snd_e, h_u, g_u]
    ext
    · change R_rect w (y₀ + (y - y₀)) (κ * (κ⁻¹ * ε)) - L₀ w = R_rect w y ε - L₀ w
      rw [hy_eq, hε_eq]
    · change (κ * (κ⁻¹ * ε)) •
        g (h (y₀ + (y - y₀)) (κ * (κ⁻¹ * ε)) + w) (y₀ + (y - y₀)) (κ * (κ⁻¹ * ε)) =
          ε • g (h y ε + w) y ε
      rw [hy_eq, hε_eq]
    · rfl
  have hR_le : ‖R_rect w y ε - L₀ w‖ ≤ δ_extra * ‖w‖ := by
    have h1 := hR_mvt_w (w, y - y₀, κ⁻¹ * ε) hz_2r
    rwa [hy_eq, hε_eq] at h1
  exact ⟨hx_Uf, hN_val, hR_le⟩

private theorem exists_local_centerStable_foliation
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hnh : IsNormallyHyperbolicFast f Uf Us h0)
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h)
    (hh_succ : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    {K_unif α_unif : ℝ} (hK_unif : 1 ≤ K_unif) (hα_unif : 0 < α_unif)
    {y₀ : Es} (hy₀ : y₀ ∈ Ks)
    {Es_s Es_u : Submodule ℝ Ef} (hc : IsCompl Es_s Es_u)
    (hs_inv : IsInvariantSpectralSubspace
      (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | z.re < 0})
    (hu_inv : IsInvariantSpectralSubspace
      (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | 0 < z.re})
    (hs_exp : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Es_s,
      ‖NormedSpace.exp (t • fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)) w‖ ≤
        K_unif * Real.exp (-α_unif * t) * ‖w‖)
    (hu_exp : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Es_u,
      ‖NormedSpace.exp (t • (-fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀))) w‖ ≤
        K_unif * Real.exp (-α_unif * t) * ‖w‖) :
    ∃ ρ_s > 0, ∃ ε_s ∈ Set.Ioo 0 ε₀, ∃ Ctan_s ≥ 0, ∃ σs : Ef → Es → ℝ → Ef,
      Metric.ball y₀ ρ_s ⊆ Vs ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2)
        (Metric.ball 0 ρ_s ×ˢ Metric.ball y₀ ρ_s ×ˢ Metric.ball 0 ε_s) ∧
      (∀ s y ε, σs s y ε ∈ Es_u) ∧
      (∀ y ∈ Metric.ball y₀ ρ_s, ∀ ε ∈ Metric.ball (0 : ℝ) ε_s, σs 0 y ε = 0) ∧
      (∀ s ∈ Metric.ball (0 : Ef) ρ_s, ∀ y ∈ Metric.ball y₀ ρ_s,
        ∀ ε ∈ Metric.ball (0 : ℝ) ε_s, s ∈ Es_s → h y ε + s + σs s y ε ∈ Uf) ∧
      (∀ s ∈ Metric.ball (0 : Ef) ρ_s, ∀ y ∈ Metric.ball y₀ ρ_s,
        ∀ ε ∈ Metric.ball (0 : ℝ) ε_s, s ∈ Es_s →
          let x := h y ε + s + σs s y ε
          let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
          projOfIsCompl hc.symm R =
            fderiv ℝ (fun s' ↦ σs s' y ε) s (projOfIsCompl hc R) +
              ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε_s, ∀ v ∈ Es_s,
        ‖fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0 v‖ ≤ Ctan_s * |ε| * ‖v‖) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε_s, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
        (∀ τ ∈ Set.Icc 0 T,
          HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
            x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ_s ∧
            projOfIsCompl hc (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ_s ∧
            projOfIsCompl hc.symm (x τ - h (y τ) ε) =
              σs (projOfIsCompl hc (x τ - h (y τ) ε)) (y τ) ε) →
        ∀ τ ∈ Set.Icc 0 T,
          ‖x τ - h (y τ) ε‖ ≤ (3 * K_unif) * Real.exp (-(α_unif / 2) * τ) * ‖x 0 - h (y 0) ε‖) := by
  obtain ⟨hVs_open, hKs_Vs, hVs_Us, _, _, _, _, hh_zero, _, _, _⟩ :=
    isPersistingSlowManifold_iff.mp hpers
  have hnh_iff := isNormallyHyperbolicFast_iff.mp hnh
  have hcrit_iff := isSlowFastCriticalManifold_iff.mp hnh_iff.1
  have hy₀_Vs : y₀ ∈ Vs := hKs_Vs hy₀
  have hy₀_Us : y₀ ∈ Us := hVs_Us hy₀_Vs
  have hy₀_h0 : h y₀ 0 = h0 y₀ := hh_zero y₀ hy₀_Vs
  let L₀ : Ef →L[ℝ] Ef := fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)
  let P_s : Ef →L[ℝ] Ef := projOfIsCompl hc
  let P_u : Ef →L[ℝ] Ef := projOfIsCompl hc.symm
  have hPs_idem : IsIdempotentElem P_s := isIdempotentElem_projOfIsCompl hc
  have hL_Ps : Commute L₀ P_s := commute_projOfIsCompl_of_invariant L₀ hc hs_inv.1 hu_inv.1
  have hL_Pu : Commute L₀ P_u := commute_projOfIsCompl_of_invariant L₀ hc.symm hu_inv.1 hs_inv.1
  let A₀ : (Ef × Es × ℝ) →L[ℝ] (Ef × Es × ℝ) :=
    (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)).comp (L₀.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ)))
  let P_Z : (Ef × Es × ℝ) →L[ℝ] (Ef × Es × ℝ) :=
    (P_s.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))).prod
      (ContinuousLinearMap.snd ℝ Ef (Es × ℝ))
  have hPZ_idem : IsIdempotentElem P_Z := by
    refine ContinuousLinearMap.ext fun ⟨w, _, _⟩ ↦ ?_
    ext
    · exact congrArg (fun T : Ef →L[ℝ] Ef ↦ T w) hPs_idem.eq
    · rfl
    · rfl
  have hAZ_comm : Commute A₀ P_Z := by
    refine ContinuousLinearMap.ext fun ⟨w, _, _⟩ ↦ ?_
    ext
    · exact congrArg (fun T : Ef →L[ℝ] Ef ↦ T w) hL_Ps.eq
    · rfl
    · rfl
  let K₀ : ℝ := max 1 (max (K_unif * (‖P_s‖ + 1)) (K_unif * (‖P_u‖ + 1)))
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀_ge1
  have hsZ (t : ℝ) (ht : 0 ≤ t) (z : Ef × Es × ℝ) :
      ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖ := by
    rw [exp_inl_comp_fst]
    change max ‖NormedSpace.exp (t • L₀) (P_s z.1)‖ ‖z.2‖ ≤ K₀ * ‖z‖
    refine max_le ?_ ?_
    · have hexp1 : Real.exp (-α_unif * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hPz : ‖P_s z.1‖ ≤ (‖P_s‖ + 1) * ‖z‖ :=
        (P_s.le_opNorm z.1).trans ((mul_le_mul_of_nonneg_right (by linarith)
          (norm_nonneg z.1)).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity)))
      have hK_le : K_unif * (‖P_s‖ + 1) ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
      calc ‖NormedSpace.exp (t • L₀) (P_s z.1)‖
          ≤ K_unif * Real.exp (-α_unif * t) * ‖P_s z.1‖ :=
            hs_exp t ht (P_s z.1) (projOfIsCompl_mem hc z.1)
        _ ≤ K_unif * 1 * ((‖P_s‖ + 1) * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (zero_le_one.trans hK_unif)) hPz
              (norm_nonneg _) (by positivity)
        _ = (K_unif * (‖P_s‖ + 1)) * ‖z‖ := by ring
        _ ≤ K₀ * ‖z‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg z)
    · calc ‖z.2‖ ≤ 1 * ‖z‖ := by simpa only [one_mul] using norm_snd_le z
        _ ≤ K₀ * ‖z‖ := mul_le_mul_of_nonneg_right hK₀_ge1 (norm_nonneg z)
  have huZ (t : ℝ) (ht : t ≤ 0) (z : Ef × Es × ℝ) :
      ‖NormedSpace.exp (t • A₀) (z - P_Z z)‖ ≤ K₀ * Real.exp (α_unif * t) * ‖z‖ := by
    have hsub : z - P_Z z = (P_u z.1, (0 : Es × ℝ)) := by
      ext
      · change z.1 - P_s z.1 = P_u z.1
        calc z.1 - P_s z.1 = (P_s z.1 + P_u z.1) - P_s z.1 := by
              rw [projOfIsCompl_add_symm hc z.1]
          _ = P_u z.1 := add_sub_cancel_left _ _
      · exact sub_self z.2.1
      · exact sub_self z.2.2
    rw [hsub, exp_inl_comp_fst, show t • L₀ = (-t) • (-L₀) by rw [neg_smul_neg]]
    change max ‖NormedSpace.exp ((-t) • (-L₀)) (P_u z.1)‖ ‖(0 : Es × ℝ)‖ ≤ _
    rw [norm_zero, max_eq_left (norm_nonneg _)]
    have hPz : ‖P_u z.1‖ ≤ (‖P_u‖ + 1) * ‖z‖ :=
      (P_u.le_opNorm z.1).trans ((mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg z.1)).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity)))
    have hK_le : K_unif * (‖P_u‖ + 1) ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
    calc ‖NormedSpace.exp ((-t) • (-L₀)) (P_u z.1)‖
        ≤ K_unif * Real.exp (-α_unif * (-t)) * ‖P_u z.1‖ :=
          hu_exp (-t) (by linarith) (P_u z.1) (projOfIsCompl_mem hc.symm z.1)
      _ ≤ K_unif * Real.exp (α_unif * t) * ((‖P_u‖ + 1) * ‖z‖) := by
          rw [neg_mul_neg]
          exact mul_le_mul_of_nonneg_left hPz (by positivity)
      _ = (K_unif * (‖P_u‖ + 1)) * Real.exp (α_unif * t) * ‖z‖ := by ring
      _ ≤ K₀ * Real.exp (α_unif * t) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _)) (norm_nonneg z)
  let θ : ℝ := min (1 / 4) (1 / (4 * K₀ * (‖P_u‖ + 1) * (‖P_s‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨L_max, hL_max_pos, hfam⟩ := exists_halfLine_invariant_trajectory_family
    A₀ P_Z hPZ_idem hAZ_comm hK₀_ge1 hα_unif hsZ huZ (r + 1) (by omega) hθ_pos hθ_le
  let δ_extra : ℝ := α_unif / (12 * K_unif * (‖P_s‖ + 1))
  have hδ_extra_pos : 0 < δ_extra := by positivity
  obtain ⟨κ, hκ_pos, ρ_s, hρ_s_pos, ε_s, ⟨hε_s_pos, hε_s_lt⟩, N_tilde, hball_ρ_Vs,
    hN_cm, hN_cpt, hDN_le, hN_fst_zero, hN_e_zero, hloc⟩ :=
      exists_localized_rectified_field hUf hf hg hnh hpers hh_succ hy₀
        hL_max_pos hδ_extra_pos
  obtain ⟨γ, hγ_cm, hγ_proj, hγ_proj_inv, hγ_lip, hγ_comm, hγ_ode, hγ_semi⟩ :=
    hfam hN_cm hN_cpt hDN_le
  let ι_s : Ef × Es × ℝ → Ef × Es × ℝ := fun q ↦ (P_s q.1, q.2.1 - y₀, κ⁻¹ * q.2.2)
  have hι_s_smooth : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) ι_s :=
    (P_s.contDiff.comp contDiff_fst).prodMk
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  obtain ⟨σs, hσs_def⟩ : ∃ fn : Ef → Es → ℝ → Ef,
      ∀ s y ε, fn s y ε = P_u ((γ (P_s s, y - y₀, κ⁻¹ * ε) 0).1) :=
    ⟨fun s y ε ↦ P_u ((γ (P_s s, y - y₀, κ⁻¹ * ε) 0).1), fun _ _ _ ↦ rfl⟩
  have hσs_eq_comp : (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2) =
      ((P_u.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))) ∘ fun ξ ↦ γ ξ 0) ∘ ι_s := by
    ext q
    exact hσs_def q.1 q.2.1 q.2.2
  have hσs_global_cm : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2) := by
    rw [hσs_eq_comp]
    exact ((P_u.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))).contDiff.comp hγ_cm).comp hι_s_smooth
  have hσs_mem (s : Ef) (y : Es) (ε : ℝ) : σs s y ε ∈ Es_u := by
    rw [hσs_def]
    exact projOfIsCompl_mem hc.symm _
  have hσs_zero (y : Es) (ε : ℝ) : σs 0 y ε = 0 := by
    let Q : (Ef × Es × ℝ) →L[ℝ] (Ef × Es × ℝ) :=
      (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)).comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))
    have hQA : Commute A₀ Q := by
      refine ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ ?_
      ext
      · rfl
      · rfl
      · rfl
    have hQP : Commute P_Z Q := by
      refine ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ ?_
      ext
      · rfl
      · rfl
      · rfl
    have hQN (z : Ef × Es × ℝ) (hz : Q z = 0) : Q (N_tilde z) = 0 := by
      have hz1 : z.1 = 0 := congrArg Prod.fst hz
      ext
      · exact hN_fst_zero z hz1
      · rfl
      · rfl
    have h0_eq := hγ_comm Q hQA hQP hQN (0, y - y₀, κ⁻¹ * ε) rfl
    have h1 : (γ (0, y - y₀, κ⁻¹ * ε) 0).1 = 0 := congrArg Prod.fst h0_eq
    rw [hσs_def, map_zero, h1, map_zero]
  have hγ0_coords (s : Ef) (y : Es) (ε : ℝ) :
      γ (P_s s, y - y₀, κ⁻¹ * ε) 0 = (P_s s + σs s y ε, y - y₀, κ⁻¹ * ε) := by
    let ξ := (P_s s, y - y₀, κ⁻¹ * ε)
    have hp := hγ_proj ξ
    have hp1 : P_s ((γ ξ 0).1) = P_s s := by
      have h1 : P_s ((γ ξ 0).1) = P_s (P_s s) := congrArg Prod.fst hp
      rw [h1, ← mul_apply_eq_comp, hPs_idem.eq]
    have hp2 : (γ ξ 0).2 = (y - y₀, κ⁻¹ * ε) := congrArg Prod.snd hp
    ext
    · calc (γ ξ 0).1 = P_s ((γ ξ 0).1) + P_u ((γ ξ 0).1) :=
            (projOfIsCompl_add_symm hc ((γ ξ 0).1)).symm
        _ = P_s s + σs s y ε := by rw [hp1, hσs_def]
    · exact congrArg Prod.fst hp2
    · exact congrArg Prod.snd hp2
  have hσs_lip (s₁ s₂ : Ef) (y : Es) (ε : ℝ) :
      ‖σs s₁ y ε - σs s₂ y ε‖ ≤ (1 / 2 : ℝ) * ‖s₁ - s₂‖ := by
    let ξ₁ := (P_s s₁, y - y₀, κ⁻¹ * ε)
    let ξ₂ := (P_s s₂, y - y₀, κ⁻¹ * ε)
    have hsub1 : (γ ξ₁ 0 - P_Z ξ₁).1 = (γ ξ₁ 0).1 - P_s (P_s s₁) := rfl
    have hsub2 : (γ ξ₂ 0 - P_Z ξ₂).1 = (γ ξ₂ 0).1 - P_s (P_s s₂) := rfl
    have hPu1 : P_u ((γ ξ₁ 0 - P_Z ξ₁).1) = σs s₁ y ε := by
      rw [hsub1, map_sub, projOfIsCompl_apply_of_mem_right hc.symm (projOfIsCompl_mem hc _),
        sub_zero, hσs_def]
    have hPu2 : P_u ((γ ξ₂ 0 - P_Z ξ₂).1) = σs s₂ y ε := by
      rw [hsub2, map_sub, projOfIsCompl_apply_of_mem_right hc.symm (projOfIsCompl_mem hc _),
        sub_zero, hσs_def]
    have hξ_norm : ‖ξ₁ - ξ₂‖ ≤ (‖P_s‖ + 1) * ‖s₁ - s₂‖ := by
      have h1 : ‖ξ₁ - ξ₂‖ = ‖P_s (s₁ - s₂)‖ := by
        change max ‖P_s s₁ - P_s s₂‖ (max ‖(y - y₀) - (y - y₀)‖ ‖κ⁻¹ * ε - κ⁻¹ * ε‖) = _
        rw [← map_sub P_s, sub_self, sub_self, norm_zero, norm_zero, max_self,
          max_eq_left (norm_nonneg _)]
      rw [h1]
      exact (P_s.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hθ_prod : (‖P_u‖ + 1) * (θ * (2 * K₀)) * (‖P_s‖ + 1) ≤ 1 / 2 := by
      have hle : θ ≤ 1 / (4 * K₀ * (‖P_u‖ + 1) * (‖P_s‖ + 1)) := min_le_right _ _
      calc (‖P_u‖ + 1) * (θ * (2 * K₀)) * (‖P_s‖ + 1)
          = θ * (2 * K₀ * (‖P_u‖ + 1) * (‖P_s‖ + 1)) := by ring
        _ ≤ (1 / (4 * K₀ * (‖P_u‖ + 1) * (‖P_s‖ + 1))) *
              (2 * K₀ * (‖P_u‖ + 1) * (‖P_s‖ + 1)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 / 2 := by
            have hd1 : 0 < ‖P_u‖ + 1 := by positivity
            have hd2 : 0 < ‖P_s‖ + 1 := by positivity
            field_simp [hK₀_pos.ne', hd1.ne', hd2.ne']
            ring
    rw [← hPu1, ← hPu2, ← map_sub P_u]
    calc ‖P_u ((γ ξ₁ 0 - P_Z ξ₁).1 - (γ ξ₂ 0 - P_Z ξ₂).1)‖
        ≤ (‖P_u‖ + 1) * ‖(γ ξ₁ 0 - P_Z ξ₁) - (γ ξ₂ 0 - P_Z ξ₂)‖ :=
          (P_u.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (by linarith)
            (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
            (norm_fst_le ((γ ξ₁ 0 - P_Z ξ₁) - (γ ξ₂ 0 - P_Z ξ₂))) (by positivity)))
      _ ≤ (‖P_u‖ + 1) * (θ * (2 * K₀) * ((‖P_s‖ + 1) * ‖s₁ - s₂‖)) :=
          mul_le_mul_of_nonneg_left ((hγ_lip ξ₁ ξ₂).trans
            (mul_le_mul_of_nonneg_left hξ_norm (by positivity))) (by positivity)
      _ = ((‖P_u‖ + 1) * (θ * (2 * K₀)) * (‖P_s‖ + 1)) * ‖s₁ - s₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖s₁ - s₂‖ := mul_le_mul_of_nonneg_right hθ_prod (norm_nonneg _)
  have hσs_norm (s : Ef) (y : Es) (ε : ℝ) : ‖σs s y ε‖ ≤ (1 / 2 : ℝ) * ‖s‖ := by
    simpa only [hσs_zero y ε, sub_zero] using hσs_lip s 0 y ε
  have hmem_Uf (s : Ef) (hs : s ∈ ball 0 ρ_s) (y : Es) (hy : y ∈ ball y₀ ρ_s)
      (ε : ℝ) (hε : ε ∈ ball 0 ε_s) : h y ε + s + σs s y ε ∈ Uf := by
    rw [mem_ball_zero_iff] at hs
    have hw_le : ‖s + σs s y ε‖ ≤ (3 / 2 : ℝ) * ρ_s :=
      (norm_add_le _ _).trans (by linarith [hσs_norm s y ε])
    rw [add_assoc]
    exact (hloc (s + σs s y ε) hw_le y hy ε hε).1
  have hσs_pde (s : Ef) (hs : s ∈ ball 0 ρ_s) (y : Es) (hy : y ∈ ball y₀ ρ_s)
      (ε : ℝ) (hε : ε ∈ ball 0 ε_s) (hs_mem : s ∈ Es_s) :
      let x := h y ε + s + σs s y ε
      let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
      P_u R = fderiv ℝ (fun s' ↦ σs s' y ε) s (P_s R) +
        ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε) := by
    intro x R
    have hPs_s : P_s s = s := projOfIsCompl_apply_of_mem_left hc hs_mem
    let ξ₀ : Ef × Es × ℝ := (s, y - y₀, κ⁻¹ * ε)
    have hγ0_ξ : γ ξ₀ 0 = (s + σs s y ε, y - y₀, κ⁻¹ * ε) := by
      have h1 := hγ0_coords s y ε
      rwa [hPs_s] at h1
    let snd_e : (Ef × Es × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ Es ℝ).comp (ContinuousLinearMap.snd ℝ Ef (Es × ℝ))
    have hγ_e_const (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) : (γ ξ₀ τ).2.2 = κ⁻¹ * ε := by
      have hd_e (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
          HasDerivWithinAt (fun t ↦ (γ ξ₀ t).2.2) 0 (Ici 0) u := by
        have hd0 := snd_e.hasFDerivAt.comp_hasDerivWithinAt u (hγ_ode ξ₀ u hu)
        refine hd0.congr_deriv ?_
        change (A₀ (γ ξ₀ u)).2.2 + (N_tilde (γ ξ₀ u)).2.2 = 0
        rw [hN_e_zero]
        exact add_zero 0
      have hc_e := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hd_e u hu).differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hd_e u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu)]
          simp)
        hτ (le_rfl : (0 : ℝ) ∈ Ici 0)
      rw [hc_e]
      exact congrArg (fun p : Ef × Es × ℝ ↦ p.2.2) hγ0_ξ
    have hleaf_id (τ : ℝ) (hτ : τ ∈ Ici (0 : ℝ)) :
        P_u ((γ ξ₀ τ).1) = σs (P_s ((γ ξ₀ τ).1)) (y₀ + (γ ξ₀ τ).2.1) ε := by
      have hs1 := hγ_semi ξ₀ τ hτ
      have hs2 := congrArg (fun fn : ℝ → Ef × Es × ℝ ↦ fn 0) (hγ_proj_inv (γ ξ₀ τ))
      have he := hγ_e_const τ hτ
      have hP_eq : P_Z (γ ξ₀ τ) =
          (P_s (P_s ((γ ξ₀ τ).1)), (y₀ + (γ ξ₀ τ).2.1) - y₀, κ⁻¹ * ε) := by
        ext
        · change P_s ((γ ξ₀ τ).1) = P_s (P_s ((γ ξ₀ τ).1))
          rw [← mul_apply_eq_comp, hPs_idem.eq]
        · exact (add_sub_cancel_left y₀ _).symm
        · exact he
      rw [hσs_def, ← hP_eq, hs2, ← hs1]
    have hw_le : ‖s + σs s y ε‖ ≤ (3 / 2 : ℝ) * ρ_s := by
      have hs_lt : ‖s‖ < ρ_s := mem_ball_zero_iff.mp hs
      exact (norm_add_le _ _).trans (by linarith [hσs_norm s y ε])
    have hN0_eq := (hloc (s + σs s y ε) hw_le y hy ε hε).2.1
    have hx_assoc : h y ε + (s + σs s y ε) = x := (add_assoc (h y ε) s (σs s y ε)).symm
    rw [hx_assoc] at hN0_eq
    have hAN0 : A₀ (γ ξ₀ 0) + N_tilde (γ ξ₀ 0) = (R, ε • g x y ε, 0) := by
      rw [hγ0_ξ, hN0_eq]
      ext
      · exact add_sub_cancel (L₀ (s + σs s y ε)) R
      · exact zero_add (ε • g x y ε)
      · exact add_zero 0
    have hd_γ0 : HasDerivWithinAt (γ ξ₀) (R, ε • g x y ε, 0) (Ici 0) 0 := by
      have h1 := hγ_ode ξ₀ 0 le_rfl
      rwa [hAN0] at h1
    have hd_lhs : HasDerivWithinAt (fun τ ↦ P_u ((γ ξ₀ τ).1)) (P_u R) (Ici 0) 0 :=
      (P_u.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))).hasFDerivAt.comp_hasDerivWithinAt 0 hd_γ0
    let σ_xy : Ef × Es → Ef := fun p ↦ σs p.1 p.2 ε
    have hσ_xy_diff : Differentiable ℝ σ_xy :=
      (hσs_global_cm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).differentiable
        (by exact_mod_cast Nat.succ_ne_zero r)
    have hd_s_curve : HasDerivWithinAt (fun τ ↦ P_s ((γ ξ₀ τ).1)) (P_s R) (Ici 0) 0 :=
      (P_s.comp (ContinuousLinearMap.fst ℝ Ef (Es × ℝ))).hasFDerivAt.comp_hasDerivWithinAt 0 hd_γ0
    have hd_y_curve : HasDerivWithinAt (fun τ ↦ y₀ + (γ ξ₀ τ).2.1) (ε • g x y ε) (Ici 0) 0 := by
      have hd_dy : HasDerivWithinAt (fun τ ↦ (γ ξ₀ τ).2.1) (ε • g x y ε) (Ici 0) 0 :=
        ((ContinuousLinearMap.fst ℝ Es ℝ).comp
          (ContinuousLinearMap.snd ℝ Ef (Es × ℝ))).hasFDerivAt.comp_hasDerivWithinAt 0 hd_γ0
      have hc_y0 : HasDerivWithinAt (fun _ : ℝ ↦ y₀) 0 (Ici 0) 0 :=
        hasDerivWithinAt_const (0 : ℝ) (Ici 0) y₀
      have hsum := hc_y0.add hd_dy
      rwa [zero_add] at hsum
    have hp0_eq : (P_s ((γ ξ₀ 0).1), y₀ + (γ ξ₀ 0).2.1) = (s, y) := by
      rw [hγ0_ξ]
      ext
      · change P_s (s + σs s y ε) = s
        rw [map_add, hPs_s, projOfIsCompl_apply_of_mem_right hc (hσs_mem s y ε), add_zero]
      · exact add_sub_cancel y₀ y
    have hd_rhs_raw : HasDerivWithinAt (fun τ ↦ σ_xy (P_s ((γ ξ₀ τ).1), y₀ + (γ ξ₀ τ).2.1))
        (fderiv ℝ σ_xy (s, y) (P_s R, ε • g x y ε)) (Ici 0) 0 := by
      have hd_base : HasFDerivAt σ_xy (fderiv ℝ σ_xy (s, y))
          (P_s ((γ ξ₀ 0).1), y₀ + (γ ξ₀ 0).2.1) := by
        rw [hp0_eq]
        exact (hσ_xy_diff (s, y)).hasFDerivAt
      exact hd_base.comp_hasDerivWithinAt 0 (hd_s_curve.prodMk hd_y_curve)
    have hfderiv_split : fderiv ℝ σ_xy (s, y) (P_s R, ε • g x y ε) =
        fderiv ℝ (fun s' ↦ σs s' y ε) s (P_s R) +
          ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε) := by
      have hvec : (P_s R, ε • g x y ε) =
          ContinuousLinearMap.inl ℝ Ef Es (P_s R) +
            ε • ContinuousLinearMap.inr ℝ Ef Es (g x y ε) :=
        Prod.ext (by simp) (by simp)
      have hd_xy_at := (hσ_xy_diff (s, y)).hasFDerivAt
      have hinl_map : HasFDerivAt (fun s' : Ef ↦ (s', y))
          (ContinuousLinearMap.inl ℝ Ef Es) s :=
        (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
      have hinr_map : HasFDerivAt (fun y' : Es ↦ (s, y'))
          (ContinuousLinearMap.inr ℝ Ef Es) y :=
        (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
      have hc_s := HasFDerivAt.comp s hd_xy_at hinl_map
      change HasFDerivAt (fun s' ↦ σs s' y ε) _ s at hc_s
      have hc_y := HasFDerivAt.comp y hd_xy_at hinr_map
      change HasFDerivAt (fun y' ↦ σs s y' ε) _ y at hc_y
      rw [hvec, map_add, map_smul, hc_s.fderiv, hc_y.fderiv]
      rfl
    have hd_rhs : HasDerivWithinAt (fun τ ↦ P_u ((γ ξ₀ τ).1))
        (fderiv ℝ (fun s' ↦ σs s' y ε) s (P_s R) +
          ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε)) (Ici 0) 0 :=
      (hd_rhs_raw.congr (fun τ hτ ↦ hleaf_id τ hτ) (hleaf_id 0 le_rfl)).congr_deriv hfderiv_split
    have hu0 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
    exact (hd_lhs.derivWithin hu0).symm.trans (hd_rhs.derivWithin hu0)
  let D_s (ε : ℝ) : Ef →L[ℝ] Ef := fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0
  have hσs_c2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2) :=
    hσs_global_cm.of_le (by exact_mod_cast (by omega : 2 ≤ r + 1))
  have htwo_ne : (2 : WithTop ℕ∞) ≠ 0 := by simp
  let σ₀ : Ef → Ef := fun s' ↦ σs s' y₀ 0
  have hι₀_c2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun s' : Ef ↦ (s', y₀, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hσ₀_c2 : ContDiff ℝ (2 : WithTop ℕ∞) σ₀ := hσs_c2.comp hι₀_c2
  have hDs_eq (ε : ℝ) : D_s ε =
      (fderiv ℝ (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2) (0, y₀, ε)).comp
        (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)) := by
    have hd := (hσs_c2.differentiable htwo_ne (0, y₀, ε)).hasFDerivAt
    have hinl0 : HasFDerivAt (fun s' : Ef ↦ (s', y₀, ε))
        (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)) 0 :=
      (hasFDerivAt_id (0 : Ef)).prodMk (hasFDerivAt_const (y₀, ε) (0 : Ef))
    exact (hd.comp (0 : Ef) hinl0).fderiv
  have hDs0_range (w : Ef) : D_s 0 w ∈ Es_u := by
    have hd_s0 : HasFDerivAt (fun s' ↦ σs s' y₀ 0) (D_s 0) 0 :=
      (hσ₀_c2.differentiable htwo_ne 0).hasFDerivAt
    have hd_Pu : HasFDerivAt (fun s' ↦ P_u (σs s' y₀ 0)) (P_u.comp (D_s 0)) 0 :=
      P_u.hasFDerivAt.comp 0 hd_s0
    have heq_fn : (fun s' ↦ P_u (σs s' y₀ 0)) = fun s' ↦ σs s' y₀ 0 :=
      funext fun s' ↦ projOfIsCompl_apply_of_mem_left hc.symm (hσs_mem s' y₀ 0)
    rw [heq_fn] at hd_Pu
    have hcomp_eq := DFunLike.congr_fun (hd_s0.unique hd_Pu) w
    rw [hcomp_eq]
    exact projOfIsCompl_mem hc.symm (D_s 0 w)
  have hDs0_inter (v : Ef) (hv : v ∈ Es_s) : L₀ (D_s 0 v) = D_s 0 (L₀ v) := by
    have hDσ₀_c1 : ContDiff ℝ 1 (fderiv ℝ σ₀) := (contDiff_succ_iff_fderiv.mp hσ₀_c2).2.2
    let R_v (t : ℝ) : Ef := f (h0 y₀ + t • v + σ₀ (t • v)) y₀ 0
    have hRv0 : R_v 0 = 0 := by
      dsimp only [R_v, σ₀]
      rw [zero_smul, add_zero, hσs_zero y₀ 0, add_zero]
      exact hcrit_iff.2.2.2 y₀ hy₀_Us
    have hd_tv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      have hid0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
      have hsm := hid0.smul_const v
      rwa [one_smul] at hsm
    have hd_σtv : HasDerivAt (fun t : ℝ ↦ σ₀ (t • v)) (D_s 0 v) 0 := by
      have hd0 : HasFDerivAt σ₀ (D_s 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact (hσ₀_c2.differentiable htwo_ne 0).hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hd_tv
    have hd_Rv : HasDerivAt R_v (L₀ (v + D_s 0 v)) 0 := by
      have hd_arg : HasDerivAt (fun t : ℝ ↦ h0 y₀ + t • v + σ₀ (t • v)) (v + D_s 0 v) 0 := by
        have hc0 : HasDerivAt (fun _ : ℝ ↦ h0 y₀) 0 0 := hasDerivAt_const (0 : ℝ) (h0 y₀)
        have hsum := (hc0.add hd_tv).add hd_σtv
        rwa [zero_add] at hsum
      have hf0 : HasFDerivAt (fun x : Ef ↦ f x y₀ 0) L₀
          (h0 y₀ + (0 : ℝ) • v + σ₀ ((0 : ℝ) • v)) := by
        dsimp only [σ₀]
        rw [zero_smul, add_zero, hσs_zero y₀ 0, add_zero]
        exact (hnh_iff.2 y₀ hy₀_Us).1.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hd_arg
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ P_u (R_v t)) (L₀ (D_s 0 v)) 0 := by
      refine (P_u.hasFDerivAt.comp_hasDerivAt 0 hd_Rv).congr_deriv ?_
      rw [map_add L₀, map_add P_u, ← mul_apply_eq_comp P_u L₀, hL_Pu.symm.eq, mul_apply_eq_comp,
        projOfIsCompl_apply_of_mem_right hc.symm hv, map_zero, zero_add,
        ← mul_apply_eq_comp P_u L₀, hL_Pu.symm.eq, mul_apply_eq_comp,
        projOfIsCompl_apply_of_mem_left hc.symm (hDs0_range v)]
    have hd_A : DifferentiableAt ℝ (fun t : ℝ ↦ fderiv ℝ σ₀ (t • v)) 0 :=
      (hDσ₀_c1.differentiable one_ne_zero ((0 : ℝ) • v)).comp 0 hd_tv.differentiableAt
    have hd_b : HasDerivAt (fun t : ℝ ↦ P_s (R_v t)) (P_s (L₀ (v + D_s 0 v))) 0 :=
      P_s.hasFDerivAt.comp_hasDerivAt 0 hd_Rv
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ σ₀ (t • v) (P_s (R_v t)))
        (D_s 0 (L₀ v)) 0 := by
      refine (hd_A.hasDerivAt.clm_apply hd_b).congr_deriv ?_
      rw [hRv0, map_zero, map_zero, zero_add, zero_smul, map_add L₀, map_add P_s,
        ← mul_apply_eq_comp P_s L₀, hL_Ps.symm.eq, mul_apply_eq_comp,
        projOfIsCompl_apply_of_mem_left hc hv,
        ← mul_apply_eq_comp P_s L₀, hL_Ps.symm.eq, mul_apply_eq_comp,
        projOfIsCompl_apply_of_mem_right hc (hDs0_range v), map_zero, add_zero]
    have hev_eq : (fun t : ℝ ↦ P_u (R_v t)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ fderiv ℝ σ₀ (t • v) (P_s (R_v t)) := by
      let δ_t : ℝ := ρ_s / (‖v‖ + 1)
      have hδ_t_pos : 0 < δ_t := by positivity
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_t_pos)] with t ht
      rw [mem_ball_zero_iff] at ht
      have htv_ball : t • v ∈ ball (0 : Ef) ρ_s := by
        rw [mem_ball_zero_iff, norm_smul]
        calc ‖t‖ * ‖v‖ ≤ ‖t‖ * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
          _ < (ρ_s / (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_lt_mul_of_pos_right ht (by positivity)
          _ = ρ_s := div_mul_cancel₀ ρ_s (by positivity)
      have hpde := hσs_pde (t • v) htv_ball y₀ (mem_ball_self hρ_s_pos) 0
        (mem_ball_self hε_s_pos) (Submodule.smul_mem Es_s t hv)
      simpa only [hy₀_h0, zero_smul, sub_zero, add_zero, R_v, σ₀] using hpde
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_eq)
  have hDs0_zero (v : Ef) (hv : v ∈ Es_s) : D_s 0 v = 0 :=
    eq_zero_of_intertwining_spectral hs_inv hu_inv hDs0_range hDs0_inter hv
  have hDs_c1 : ContDiff ℝ 1 D_s := by
    have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2)) :=
      (contDiff_succ_iff_fderiv.mp hσs_c2).2.2
    have hfn_eq : D_s = fun ε : ℝ ↦
        ((ContinuousLinearMap.compL ℝ Ef (Ef × Es × ℝ) Ef).flip
          (ContinuousLinearMap.inl ℝ Ef (Es × ℝ)))
          (fderiv ℝ (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2) (0, y₀, ε)) :=
      funext hDs_eq
    rw [hfn_eq]
    exact ((ContinuousLinearMap.compL ℝ Ef (Ef × Es × ℝ) Ef).flip
      (ContinuousLinearMap.inl ℝ Ef (Es × ℝ))).contDiff.comp
      (hfderiv_c1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  obtain ⟨C_tan0, hC_tan0⟩ := (isCompact_closedBall (0 : ℝ) ε_s).exists_bound_of_continuousOn
    (hDs_c1.continuous_fderiv one_ne_zero).continuousOn
  let Ctan_s : ℝ := max 0 C_tan0
  have hCtan_s_nn : 0 ≤ Ctan_s := le_max_left 0 C_tan0
  have htan_bd (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) ε_s) (v : Ef) (hv : v ∈ Es_s) :
      ‖D_s ε v‖ ≤ Ctan_s * |ε| * ‖v‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall (0 : ℝ) ε_s)
      (x := 0) (y := ε) (fun r _ ↦ hDs_c1.differentiable one_ne_zero r)
      (fun r hr ↦ (hC_tan0 r hr).trans (le_max_right 0 C_tan0))
      (convex_closedBall _ _) (mem_closedBall_self hε_s_pos.le) (ball_subset_closedBall hε)
    rw [sub_zero, Real.norm_eq_abs] at hmvt
    have hv_eq : D_s ε v = (D_s ε - D_s 0) v := by rw [sub_apply, hDs0_zero v hv, sub_zero]
    rw [hv_eq]
    exact ((D_s ε - D_s 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hmvt (norm_nonneg v))
  refine ⟨ρ_s, hρ_s_pos, ε_s, ⟨hε_s_pos, hε_s_lt⟩, Ctan_s, hCtan_s_nn, σs, hball_ρ_Vs,
    hσs_global_cm.contDiffOn, hσs_mem, fun y _ ε _ ↦ hσs_zero y ε,
    fun s hs y hy ε hε _ ↦ hmem_Uf s hs y hy ε hε, hσs_pde, htan_bd, ?_⟩
  intro ε hε x y T htraj τ hτ
  have h0_Icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  let h_u : Es × ℝ → Ef := fun p ↦ h p.1 p.2
  have hΩ_h : IsOpen (Vs ×ˢ ball (0 : ℝ) ε₀) := hVs_open.prod isOpen_ball
  let R_rect (w : Ef) (y' : Es) (ε' : ℝ) : Ef :=
    f (h y' ε' + w) y' ε' - ε' • fderiv ℝ (fun u ↦ h u ε') y' (g (h y' ε' + w) y' ε')
  let w (r : ℝ) : Ef := x r - h (y r) ε
  let s_c (r : ℝ) : Ef := P_s (w r)
  let g_s (r : ℝ) : Ef := P_s (R_rect (w r) (y r) ε - L₀ (w r))
  have hw_decomp (r : ℝ) (hr : r ∈ Icc 0 T) : w r = s_c r + σs (s_c r) (y r) ε := by
    have hleaf := (htraj r hr).2.2.2.2
    change P_u (w r) = σs (s_c r) (y r) ε at hleaf
    rw [← hleaf]
    exact (projOfIsCompl_add_symm hc (w r)).symm
  have hw_upper (r : ℝ) (hr : r ∈ Icc 0 T) : ‖w r‖ ≤ (3 / 2 : ℝ) * ‖s_c r‖ := by
    rw [hw_decomp r hr]
    exact (norm_add_le _ _).trans (by linarith [hσs_norm (s_c r) (y r) ε])
  have hs0_le : ‖s_c 0‖ ≤ 2 * ‖w 0‖ := by
    have h1 : s_c 0 = w 0 - σs (s_c 0) (y 0) ε := eq_sub_of_add_eq (hw_decomp 0 h0_Icc).symm
    have h2 : ‖s_c 0‖ ≤ ‖w 0‖ + (1 / 2 : ℝ) * ‖s_c 0‖ :=
      (congrArg norm h1).trans_le ((norm_sub_le _ _).trans
        (add_le_add le_rfl (hσs_norm (s_c 0) (y 0) ε)))
    linarith
  have hs_ode (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt s_c (L₀ (s_c u) + g_s u) (Icc 0 T) u := by
    obtain ⟨hd_xy, _, hy_u, _, _⟩ := htraj u hu
    rw [slowFastRescale_apply] at hd_xy
    have hd_x : HasDerivAt x (f (x u) (y u) ε) u :=
      (ContinuousLinearMap.fst ℝ Ef Es).hasFDerivAt.comp_hasDerivAt u hd_xy
    have hd_y : HasDerivAt y (ε • g (x u) (y u) ε) u :=
      (ContinuousLinearMap.snd ℝ Ef Es).hasFDerivAt.comp_hasDerivAt u hd_xy
    have hy_Vs : y u ∈ Vs := hball_ρ_Vs hy_u
    have hε_ε₀ : ε ∈ ball (0 : ℝ) ε₀ := Metric.ball_subset_ball hε_s_lt.le hε
    have hd_h : HasFDerivAt (fun y' ↦ h y' ε) (fderiv ℝ (fun y' ↦ h y' ε) (y u)) (y u) := by
      have hd_hu : DifferentiableAt ℝ h_u (y u, ε) :=
        (hh_succ.contDiffAt (hΩ_h.mem_nhds ⟨hy_Vs, hε_ε₀⟩)).differentiableAt
          (by exact_mod_cast (by omega : r + 2 ≠ 0))
      have hinl_yu : DifferentiableAt ℝ (fun y' : Es ↦ (y', ε)) (y u) :=
        differentiableAt_id.prodMk (differentiableAt_const ε)
      exact (hd_hu.comp (y u) hinl_yu).hasFDerivAt
    have hd_hy : HasDerivAt (fun t ↦ h (y t) ε)
        (ε • fderiv ℝ (fun y' ↦ h y' ε) (y u) (g (x u) (y u) ε)) u := by
      refine (hd_h.comp_hasDerivAt u hd_y).congr_deriv ?_
      rw [map_smul]
    have hx_eq : h (y u) ε + w u = x u := add_sub_cancel _ _
    have hd_w : HasDerivAt w (R_rect (w u) (y u) ε) u := by
      refine (hd_x.sub hd_hy).congr_deriv ?_
      dsimp only [R_rect]
      rw [hx_eq]
    refine (P_s.hasFDerivAt.comp_hasDerivAt u hd_w).hasDerivWithinAt.congr_deriv ?_
    dsimp only [g_s, s_c]
    rw [map_sub P_s (R_rect (w u) (y u) ε) (L₀ (w u)),
      ← mul_apply_eq_comp P_s L₀, hL_Ps.symm.eq, mul_apply_eq_comp]
    abel
  let M_g : ℝ := (‖P_s‖ + 1) * ((3 / 2 : ℝ) * δ_extra)
  have hM_g_nn : 0 ≤ M_g := by positivity
  have hg_s_bd (u : ℝ) (hu : u ∈ Icc 0 T) : ‖g_s u‖ ≤ M_g * ‖s_c u‖ := by
    obtain ⟨_, _, hy_u, hs_u, _⟩ := htraj u hu
    have hs_lt : ‖s_c u‖ < ρ_s := mem_ball_zero_iff.mp hs_u
    have hw_le_ρ : ‖w u‖ ≤ (3 / 2 : ℝ) * ρ_s :=
      (hw_upper u hu).trans (by linarith)
    have hR_le := (hloc (w u) hw_le_ρ (y u) hy_u ε hε).2.2
    calc ‖g_s u‖
        ≤ (‖P_s‖ + 1) * ‖R_rect (w u) (y u) ε - L₀ (w u)‖ :=
          (P_s.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ ≤ (‖P_s‖ + 1) * (δ_extra * ((3 / 2 : ℝ) * ‖s_c u‖)) :=
          mul_le_mul_of_nonneg_left
            (hR_le.trans (mul_le_mul_of_nonneg_left (hw_upper u hu) hδ_extra_pos.le))
            (by positivity)
      _ = M_g * ‖s_c u‖ := by
          dsimp only [M_g]
          ring
  have hs_gron := norm_le_mul_exp_on_subspace (zero_le_one.trans hK_unif) hM_g_nn hs_exp hs_ode
    hg_s_bd (projOfIsCompl_mem hc _) (fun u _ ↦ projOfIsCompl_mem hc _) hτ
  have hrate_le : -(α_unif - K_unif * M_g) * τ ≤ -(α_unif / 2) * τ := by
    have hKM : K_unif * M_g ≤ α_unif / 2 := by
      calc K_unif * M_g
          = (K_unif * (‖P_s‖ + 1) * (3 / 2 : ℝ)) * (α_unif / (12 * K_unif * (‖P_s‖ + 1))) := by
            dsimp only [M_g, δ_extra]
            ring
        _ = α_unif / 8 := by
            have hd1 : 0 < K_unif := zero_lt_one.trans_le hK_unif
            have hd2 : 0 < ‖P_s‖ + 1 := by positivity
            field_simp [hd1.ne', hd2.ne']
            ring
        _ ≤ α_unif / 2 := by linarith
    nlinarith [hτ.1]
  calc ‖w τ‖ ≤ (3 / 2 : ℝ) * ‖s_c τ‖ := hw_upper τ hτ
    _ ≤ (3 / 2 : ℝ) * (K_unif * Real.exp (-(α_unif - K_unif * M_g) * τ) * ‖s_c 0‖) :=
        mul_le_mul_of_nonneg_left hs_gron (by positivity)
    _ ≤ (3 / 2 : ℝ) * (K_unif * Real.exp (-(α_unif / 2) * τ) * (2 * ‖w 0‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_le) (zero_le_one.trans hK_unif))
            hs0_le (norm_nonneg _) (by positivity))
          (by positivity)
    _ = (3 * K_unif) * Real.exp (-(α_unif / 2) * τ) * ‖w 0‖ := by ring

end CenterStableLocal

/-! ### Section 2: Time-reversal assembly and main foliation existence theorem -/

section MainTheoremAndWitnesses

/-- **Existence of local $C^{r+1}$ invariant center-stable and center-unstable foliations**:
for $r \ge 1$, $C^{r+2}$ slow-fast vector fields $(f, g)$ and critical manifold $h_0$ satisfying
`Dynamics.IsNormallyHyperbolicFast`, a compact base subset $K_s \subseteq U_s$, and a persisting
slow manifold $h$ (`Dynamics.IsPersistingSlowManifold`) of class $C^{r+2}$ on
$V_s \times B(0, \epsilon_0)$, there exist uniform decay constants $\mu > 0$ and
$C_{\mathrm{attr}} \ge 1$ witnessing `Dynamics.HasLocalInvariantFoliations`. -/
theorem exists_hasLocalInvariantFoliations_of_contDiff_succ
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0)
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h)
    (hh_succ : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀)) :
    ∃ μ Cattr : ℝ, HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr := by
  have hf_c1 : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I) :=
    hf.of_le (by exact_mod_cast (by omega : 1 ≤ r + 2))
  obtain ⟨K_unif, α_unif, hK_unif, hα_unif, hdec_pair⟩ := exists_uniform_fast_decay_pair hUf hUs
    hI h0I hKs_comp hKs_sub hf_c1 hh0.continuousOn hnh
  refine ⟨α_unif / 2, 3 * K_unif, ?_⟩
  rw [hasLocalInvariantFoliations_def]
  refine ⟨half_pos hα_unif, by linarith, fun y₀ hy₀ {Es_s Es_u} hc hs_inv hu_inv ↦ ?_⟩
  obtain ⟨hs_exp, hu_exp⟩ := hdec_pair y₀ hy₀ hs_inv hu_inv
  have hy₀_Us : y₀ ∈ Us := hKs_sub hy₀
  have hL_neg_eq : fderiv ℝ (fun x ↦ (-f) x y₀ 0) (h0 y₀) =
      -fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀) :=
    (((isNormallyHyperbolicFast_iff.mp hnh).2 y₀ hy₀_Us).1.hasFDerivAt.neg).fderiv
  obtain ⟨ρ_s, hρ_s, ε_s, hε_s, Ctan_s, hCtan_s, σs, hVs_s, hcm_s, hmem_s, hzero_s, hUf_s,
    hpde_s, htan_s, hdec_s⟩ :=
    exists_local_centerStable_foliation hr hUf hf hg hnh hpers hh_succ hK_unif hα_unif
      hy₀ hc hs_inv hu_inv hs_exp hu_exp
  have hs_inv_neg : IsInvariantSpectralSubspace
      (fderiv ℝ (fun x ↦ (-f) x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | 0 < z.re} := by
    rw [hL_neg_eq]
    exact neg_isInvariantSpectralSubspace_gt_zero _ hs_inv
  have hu_inv_neg : IsInvariantSpectralSubspace
      (fderiv ℝ (fun x ↦ (-f) x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | z.re < 0} := by
    rw [hL_neg_eq]
    exact neg_isInvariantSpectralSubspace_lt_zero _ hu_inv
  obtain ⟨ρ_u, hρ_u, ε_u, hε_u, Ctan_u, hCtan_u, σu, _, hcm_u, hmem_u, hzero_u, hUf_u,
    hpde_u, htan_u, hdec_u⟩ :=
    exists_local_centerStable_foliation hr hUf hf.neg hg.neg
      (neg_isNormallyHyperbolicFast hnh) (neg_isPersistingSlowManifold hpers) hh_succ
      hK_unif hα_unif hy₀ hc.symm hu_inv_neg hs_inv_neg
      (fun t ht w hw ↦ by rw [hL_neg_eq]; exact hu_exp t ht w hw)
      (fun t ht w hw ↦ by rw [hL_neg_eq, neg_neg]; exact hs_exp t ht w hw)
  let ρ : ℝ := min ρ_s ρ_u
  let ε₁ : ℝ := min ε_s ε_u
  let Ctan : ℝ := max Ctan_s Ctan_u
  have hρ_pos : 0 < ρ := lt_min hρ_s hρ_u
  have hε₁_mem : ε₁ ∈ Ioo 0 ε₀ := ⟨lt_min hε_s.1 hε_u.1, lt_of_le_of_lt (min_le_left _ _) hε_s.2⟩
  have hsub_s : ball (0 : Ef) ρ ×ˢ ball y₀ ρ ×ˢ ball (0 : ℝ) ε₁ ⊆
      ball 0 ρ_s ×ˢ ball y₀ ρ_s ×ˢ ball 0 ε_s :=
    prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _)))
  have hsub_u : ball (0 : Ef) ρ ×ˢ ball y₀ ρ ×ˢ ball (0 : ℝ) ε₁ ⊆
      ball 0 ρ_u ×ˢ ball y₀ ρ_u ×ˢ ball 0 ε_u :=
    prod_mono (Metric.ball_subset_ball (min_le_right _ _))
      (prod_mono (Metric.ball_subset_ball (min_le_right _ _))
        (Metric.ball_subset_ball (min_le_right _ _)))
  refine ⟨ρ, hρ_pos, ε₁, hε₁_mem, Ctan, hCtan_s.trans (le_max_left _ _), σs, σu,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hVs_s, hcm_s.mono hsub_s,
    hcm_u.mono hsub_u, hmem_s, hmem_u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy ε hε
    exact ⟨hzero_s y (Metric.ball_subset_ball (min_le_left _ _) hy) ε
        (Metric.ball_subset_ball (min_le_left _ _) hε),
      hzero_u y (Metric.ball_subset_ball (min_le_right _ _) hy) ε
        (Metric.ball_subset_ball (min_le_right _ _) hε)⟩
  · intro s hs y hy ε hε hs_mem
    exact hUf_s s (Metric.ball_subset_ball (min_le_left _ _) hs)
      y (Metric.ball_subset_ball (min_le_left _ _) hy)
      ε (Metric.ball_subset_ball (min_le_left _ _) hε) hs_mem
  · intro u hu y hy ε hε hu_mem
    exact hUf_u u (Metric.ball_subset_ball (min_le_right _ _) hu)
      y (Metric.ball_subset_ball (min_le_right _ _) hy)
      ε (Metric.ball_subset_ball (min_le_right _ _) hε) hu_mem
  · intro s hs y hy ε hε hs_mem
    exact hpde_s s (Metric.ball_subset_ball (min_le_left _ _) hs)
      y (Metric.ball_subset_ball (min_le_left _ _) hy)
      ε (Metric.ball_subset_ball (min_le_left _ _) hε) hs_mem
  · intro u hu y hy ε hε hu_mem x R
    have hneg_pde := hpde_u u (Metric.ball_subset_ball (min_le_right _ _) hu)
      y (Metric.ball_subset_ball (min_le_right _ _) hy)
      ε (Metric.ball_subset_ball (min_le_right _ _) hε) hu_mem
    have hR_neg : (-f) x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y ((-g) x y ε) = -R := by
      change -f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (-g x y ε) =
        -(f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε))
      rw [map_neg, smul_neg]
      abel
    have hsymm_eq : hc.symm.symm = hc := rfl
    dsimp only at hneg_pde
    rw [hR_neg, hsymm_eq, map_neg, map_neg, map_neg,
      show (-g) x y ε = -g x y ε from rfl, map_neg, smul_neg, ← neg_add] at hneg_pde
    exact neg_inj.mp hneg_pde
  · intro ε hε
    refine ⟨fun v hv ↦ (htan_s ε (Metric.ball_subset_ball (min_le_left _ _) hε) v hv).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg ε)) (norm_nonneg v)),
      fun w hw ↦ (htan_u ε (Metric.ball_subset_ball (min_le_right _ _) hε) w hw).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg ε)) (norm_nonneg w))⟩
  · intro ε hε x y T htraj τ hτ
    exact hdec_s ε (Metric.ball_subset_ball (min_le_left _ _) hε)
      (fun r hr ↦ ⟨(htraj r hr).1, (htraj r hr).2.1,
        Metric.ball_subset_ball (min_le_left _ _) (htraj r hr).2.2.1,
        Metric.ball_subset_ball (min_le_left _ _) (htraj r hr).2.2.2.1,
        (htraj r hr).2.2.2.2⟩) τ hτ
  · intro ε hε x y T htraj τ hτ
    let x_rev (s : ℝ) : Ef := x (T - s)
    let y_rev (s : ℝ) : Es := y (T - s)
    have htraj_rev (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivAt (fun s ↦ (x_rev s, y_rev s))
          (slowFastRescale (-f) (-g) ε (x_rev r, y_rev r)) r ∧
          x_rev r ∈ Uf ∧ y_rev r ∈ ball y₀ ρ_u ∧
          projOfIsCompl hc.symm (x_rev r - h (y_rev r) ε) ∈ ball 0 ρ_u ∧
          projOfIsCompl hc.symm.symm (x_rev r - h (y_rev r) ε) =
            σu (projOfIsCompl hc.symm (x_rev r - h (y_rev r) ε)) (y_rev r) ε := by
      have hTr : T - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      obtain ⟨hd_Tr, hx_Tr, hy_Tr, hu_Tr, hleaf_Tr⟩ := htraj (T - r) hTr
      have hd_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) r :=
        (hasDerivAt_id r).const_sub T
      have hd_rev : HasDerivAt (fun s ↦ (x_rev s, y_rev s))
          (slowFastRescale (-f) (-g) ε (x_rev r, y_rev r)) r := by
        refine (hd_Tr.scomp r hd_sub).congr_deriv ?_
        rw [slowFastRescale_apply, slowFastRescale_apply, neg_one_smul]
        ext
        · rfl
        · change -(ε • g (x (T - r)) (y (T - r)) ε) = ε • -g (x (T - r)) (y (T - r)) ε
          rw [smul_neg]
      exact ⟨hd_rev, hx_Tr, Metric.ball_subset_ball (min_le_right _ _) hy_Tr,
        Metric.ball_subset_ball (min_le_right _ _) hu_Tr, hleaf_Tr⟩
    have hTτ : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hbd := hdec_u ε (Metric.ball_subset_ball (min_le_right _ _) hε) htraj_rev (T - τ) hTτ
    simpa only [x_rev, y_rev, sub_sub_cancel, sub_zero] using hbd

private lemma norm_exp_neg_le_of_foliations_linear
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] {μ Cattr : ℝ}
    (hfol : HasLocalInvariantFoliations (fun (x : Ef) (_ : Es) (_ : ℝ) ↦ -x)
      (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es))
      univ univ {(0 : Es)} (fun _ ↦ (0 : Ef)) (fun _ _ ↦ (0 : Ef)) 1 1 μ Cattr) :
    ∃ v : Ef, v ≠ 0 ∧ ∀ T : ℝ, 0 ≤ T →
      ‖Real.exp (-T) • v‖ ≤ Cattr * Real.exp (-μ * T) * ‖v‖ := by
  rw [hasLocalInvariantFoliations_def] at hfol
  obtain ⟨_, _, hlocal⟩ := hfol
  have hfd_neg : (fderiv ℝ (fun x : Ef ↦ -x) 0).toLinearMap =
      (-1 : ℝ) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := by
    have h1 : fderiv ℝ (fun x : Ef ↦ -x) 0 = -ContinuousLinearMap.id ℝ Ef :=
      (hasFDerivAt_id (0 : Ef)).neg.fderiv
    rw [h1]
    ext w
    simp
  have hs_top : IsInvariantSpectralSubspace (fderiv ℝ (fun x : Ef ↦ -x) 0).toLinearMap ⊤
      {z : ℂ | z.re < 0} := by
    refine ⟨fun _ _ ↦ Submodule.mem_top, fun z hz ↦ ?_⟩
    have hres_eq : (fderiv ℝ (fun x : Ef ↦ -x) 0).toLinearMap.restrict
        (fun _ _ ↦ Submodule.mem_top) =
        (-1 : ℝ) • (LinearMap.id : (⊤ : Submodule ℝ Ef) →ₗ[ℝ] (⊤ : Submodule ℝ Ef)) := by
      ext ⟨w, _⟩
      exact congrArg (fun T : Ef →ₗ[ℝ] Ef ↦ T w) hfd_neg
    rw [hres_eq] at hz
    have hz_eq := eq_coe_of_mem_complexifiedSpectrum_smul_id hz
    rw [hz_eq]
    norm_num
  have hu_bot : IsInvariantSpectralSubspace (fderiv ℝ (fun x : Ef ↦ -x) 0).toLinearMap ⊥
      {z : ℂ | 0 < z.re} :=
    ⟨fun w hw ↦ by
      rw [(Submodule.mem_bot ℝ).mp hw, map_zero]
      exact Submodule.zero_mem ⊥,
      fun z hz ↦ False.elim (not_mem_complexifiedSpectrum_bot _ z hz)⟩
  obtain ⟨ρ, hρ_pos, ε₁, hε₁_mem, _, _, σs, _, _, _, _, hσs_bot, _, _, _, _, _, _, _, hdec_s, _⟩ :=
    hlocal 0 (mem_singleton 0) isCompl_top_bot hs_top hu_bot
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Ef)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let c_v : ℝ := ρ / (2 * ‖v₀‖)
  have hc_v_pos : 0 < c_v := by positivity
  let v : Ef := c_v • v₀
  have hv_ne : v ≠ 0 := smul_ne_zero hc_v_pos.ne' hv₀
  have hv_lt : ‖v‖ < ρ := by
    dsimp only [v, c_v]
    rw [norm_smul, Real.norm_of_nonneg hc_v_pos.le]
    have hv_eq : ρ / (2 * ‖v₀‖) * ‖v₀‖ = ρ / 2 := by field_simp [hv₀_pos.ne']
    linarith
  refine ⟨v, hv_ne, fun T hT ↦ ?_⟩
  let x (s : ℝ) : Ef := Real.exp (-s) • v
  let y (_ : ℝ) : Es := 0
  have htraj (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      HasDerivAt (fun s ↦ (x s, y s))
        (slowFastRescale (fun (x' : Ef) (_ : Es) (_ : ℝ) ↦ -x')
          (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es)) 0 (x τ, y τ)) τ ∧
        x τ ∈ (univ : Set Ef) ∧ y τ ∈ ball (0 : Es) ρ ∧
        projOfIsCompl isCompl_top_bot (x τ - 0) ∈ ball (0 : Ef) ρ ∧
        projOfIsCompl isCompl_top_bot.symm (x τ - 0) =
          σs (projOfIsCompl isCompl_top_bot (x τ - 0)) (y τ) 0 := by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ :=
      ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)
    have hd_x : HasDerivAt x (-x τ) τ := by
      refine (hexp_d.smul_const v).congr_deriv ?_
      dsimp only [x]
      rw [neg_smul]
    have hd_xy : HasDerivAt (fun s ↦ (x s, y s))
        (slowFastRescale (fun (x' : Ef) (_ : Es) (_ : ℝ) ↦ -x')
          (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es)) 0 (x τ, y τ)) τ := by
      rw [slowFastRescale_apply, zero_smul]
      exact hd_x.prodMk (hasDerivAt_const τ (0 : Es))
    have hx_ball : projOfIsCompl isCompl_top_bot (x τ - 0) ∈ ball (0 : Ef) ρ := by
      rw [sub_zero, projOfIsCompl_apply_of_mem_left isCompl_top_bot Submodule.mem_top,
        mem_ball_zero_iff]
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      exact (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg v)).trans_lt (by simpa using hv_lt)
    have hleaf : projOfIsCompl isCompl_top_bot.symm (x τ - 0) =
        σs (projOfIsCompl isCompl_top_bot (x τ - 0)) (y τ) 0 := by
      rw [projOfIsCompl_apply_of_mem_right isCompl_top_bot.symm Submodule.mem_top,
        (Submodule.mem_bot ℝ).mp (hσs_bot _ _ _)]
    exact ⟨hd_xy, mem_univ _, mem_ball_self hρ_pos, hx_ball, hleaf⟩
  have hbd := hdec_s 0 (mem_ball_self hε₁_mem.1) htraj T ⟨hT, le_rfl⟩
  simpa only [x, sub_zero, neg_zero, Real.exp_zero, one_smul] using hbd

/-- **Positive `[Nontrivial]` witness**: on any nontrivial finite-dimensional fast space $E_f$ and
finite-dimensional slow space $E_s$, the linear slow-fast system $\epsilon \dot x = -x$,
$\dot y = 0$ over $K_s = \{0\}$ satisfies `Dynamics.HasLocalInvariantFoliations` and exhibits
exponential contraction along a nonzero fast trajectory. -/
theorem exists_nontrivial_hasLocalInvariantFoliations
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es] :
    ∃ μ Cattr : ℝ,
      HasLocalInvariantFoliations (fun (x : Ef) (_ : Es) (_ : ℝ) ↦ -x)
        (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es))
        univ univ {(0 : Es)} (fun _ ↦ (0 : Ef)) (fun _ _ ↦ (0 : Ef)) 1 1 μ Cattr ∧
      ∃ v : Ef, v ≠ 0 ∧ ∀ T : ℝ, 0 ≤ T →
        ‖Real.exp (-T) • v‖ ≤ Cattr * Real.exp (-μ * T) * ‖v‖ := by
  have hnh : IsNormallyHyperbolicFast (fun (x : Ef) (_ : Es) (_ : ℝ) ↦ -x)
      univ univ (fun _ : Es ↦ (0 : Ef)) := by
    rw [isNormallyHyperbolicFast_iff, isSlowFastCriticalManifold_iff]
    refine ⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun _ _ ↦ neg_zero⟩,
      fun y _ ↦ ⟨differentiableAt_id.neg, fun z hz ↦ ?_⟩⟩
    have hfd_neg : (fderiv ℝ (fun x : Ef ↦ -x) 0).toLinearMap =
        (-1 : ℝ) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := by
      have h1 : fderiv ℝ (fun x : Ef ↦ -x) 0 = -ContinuousLinearMap.id ℝ Ef :=
        (hasFDerivAt_id (0 : Ef)).neg.fderiv
      rw [h1]
      ext w
      simp
    rw [hfd_neg] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz]
    norm_num
  have hpers : IsPersistingSlowManifold (fun (x : Ef) (_ : Es) (_ : ℝ) ↦ -x)
      (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es))
      univ univ {(0 : Es)} univ (fun _ ↦ (0 : Ef)) 1 univ 1 0 (fun _ _ ↦ (0 : Ef)) := by
    rw [isPersistingSlowManifold_iff]
    refine ⟨isOpen_univ, subset_univ _, subset_univ _, one_pos, subset_univ _, le_rfl,
      contDiffOn_const, fun _ _ ↦ rfl, fun _ _ _ _ ↦ mem_univ _, fun y _ ε _ ↦ ?_,
      fun _ _ ε _ ↦ ?_⟩
    · rw [invarianceResidualPDE_apply, map_zero, smul_zero, neg_zero, sub_zero]
    · simp
  obtain ⟨μ, Cattr, hfol⟩ := exists_hasLocalInvariantFoliations_of_contDiff_succ le_rfl
    isOpen_univ isOpen_univ isOpen_univ (mem_univ _) isCompact_singleton (subset_univ _)
    contDiff_fst.neg.contDiffOn contDiffOn_const contDiffOn_const hnh hpers contDiffOn_const
  exact ⟨μ, Cattr, hfol, norm_exp_neg_le_of_foliations_linear hfol⟩

/-- **Negative `[Nontrivial]` witness (spectral rate optimality)**: on any nontrivial
finite-dimensional fast space $E_f$, the slow-fast system $\epsilon \dot x = -x$, $\dot y = 0$ over
$K_s = \{0\}$ admits no foliation decay rate $\mu > 1$ in `Dynamics.HasLocalInvariantFoliations`. -/
theorem not_hasLocalInvariantFoliations_gt_one
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {μ Cattr : ℝ} (hμ : 1 < μ) :
    ¬HasLocalInvariantFoliations (fun (x : Ef) (_ : Es) (_ : ℝ) ↦ -x)
      (fun (_ : Ef) (_ : Es) (_ : ℝ) ↦ (0 : Es))
      univ univ {(0 : Es)} (fun _ ↦ (0 : Ef)) (fun _ _ ↦ (0 : Ef)) 1 1 μ Cattr := by
  intro hfol
  obtain ⟨v, hv_ne, hbd⟩ := norm_exp_neg_le_of_foliations_linear hfol
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let T : ℝ := max 0 (Cattr / (μ - 1))
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hle := hbd T hT_nn
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
  have hle' : Real.exp (-T) ≤ Cattr * Real.exp (-μ * T) :=
    le_of_mul_le_mul_right hle hv_pos
  have hexp_pos : 0 < Real.exp (μ * T) := Real.exp_pos _
  have hprod1 : Real.exp (-T) * Real.exp (μ * T) = Real.exp ((μ - 1) * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod2 : Real.exp (-μ * T) * Real.exp (μ * T) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hle'' : Real.exp ((μ - 1) * T) ≤ Cattr := by
    calc Real.exp ((μ - 1) * T) = Real.exp (-T) * Real.exp (μ * T) := hprod1.symm
      _ ≤ (Cattr * Real.exp (-μ * T)) * Real.exp (μ * T) :=
          mul_le_mul_of_nonneg_right hle' hexp_pos.le
      _ = Cattr := by linear_combination Cattr * hprod2
  have hgt : Cattr < Real.exp ((μ - 1) * T) := by
    have h1 : Cattr / (μ - 1) ≤ T := le_max_right _ _
    have h2 : Cattr ≤ T * (μ - 1) := (div_le_iff₀ (sub_pos.mpr hμ)).mp h1
    linarith [Real.add_one_le_exp ((μ - 1) * T)]
  linarith

end MainTheoremAndWitnesses

end Dynamics
