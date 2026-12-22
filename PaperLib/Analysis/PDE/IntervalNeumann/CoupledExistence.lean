/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.DuhamelHeat
public import PaperLib.Analysis.PDE.IntervalNeumann.Positivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Classical Existence, Uniqueness, and Positivity for 1D Neumann Coupled Systems

Establishes global classical `C^{2,1}` well-posedness, box invariance, strict positivity, and
uniform `t ≥ 1` regularity for coupled two-component one-dimensional reaction-diffusion systems
on `[0, L]` (`0 < L`) with homogeneous Neumann boundary conditions:

* `u_t - d₁ u_{xx} = F₁(u, v)`, `v_t - d₂ v_{xx} = F₂(u, v)` on `(0, L) × (0, ∞)`,
* `u_x(0, t) = u_x(L, t) = v_x(0, t) = v_x(L, t) = 0` for `t > 0`,
* `u(x, 0) = u₀(x)`, `v(x, 0) = v₀(x)` in an invariant rectangle `[0, M₁] × [0, M₂]`.

Also includes a sharpness counterexample (`coupled_neumann_escape_without_barrier_counterexample`)
showing that without the upper barrier `F₁(M₁, v) ≤ 0`, spatially homogeneous Neumann solutions
can escape any prescribed box `[0, M₁] × [0, M₂]` at every `t > 0`.

## Main declarations

* `PDE.exists_clamped_lipschitz_extension`: uniform bound and Lipschitz extension of a `C¹`
  reaction term from `[0, M₁] × [0, M₂]` via componentwise clamping.
* `PDE.coupled_neumann_reaction_diffusion_unique`: uniqueness of classical 1D Neumann solutions
  staying in `[0, M₁] × [0, M₂]`.
* `PDE.coupled_neumann_reaction_diffusion_positivity`: componentwise strict positivity on
  `[0, L] × (0, T]` from a single positive point in the initial datum.
* `PDE.coupled_neumann_reaction_diffusion_existence`: global classical `C^{2,1}` existence,
  box invariance, continuous time derivatives, uniform `t ≥ 1` `C^{2,1}` bounds and uniform
  time-continuity, and strict positivity.
* `PDE.coupled_neumann_escape_without_barrier_counterexample`: sharpness witness showing escape
  from `[0, 1] × [0, 1]` when the upper boundary sign fails.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Metric Real Set Topology
open scoped Interval NNReal

section CoupledExistence

/-- Global uniform bound and Lipschitz extension of a `C¹` reaction term `F` from the invariant
rectangle `[0, M₁] × [0, M₂]` via componentwise clamping `max 0 (min M_i ·)`. -/
theorem exists_clamped_lipschitz_extension {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {F : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Icc 0 M₁ ×ˢ Icc 0 M₂ ⊆ U)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) U) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      (∀ u v, |F (max 0 (min M₁ u)) (max 0 (min M₂ v))| ≤ B) ∧
      (∀ u v u' v', |F (max 0 (min M₁ u)) (max 0 (min M₂ v)) -
          F (max 0 (min M₁ u')) (max 0 (min M₂ v'))| ≤ K * max |u - u'| |v - v'|) := by
  have hbox_cpt : IsCompact (Icc 0 M₁ ×ˢ Icc 0 M₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hbox_cpt.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  obtain ⟨K₀, hK₀⟩ := hbox_cpt.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  let Knn : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  have hF_lip : LipschitzOnWith Knn (Function.uncurry F) (Icc 0 M₁ ×ˢ Icc 0 M₂) :=
    ((convex_Icc 0 M₁).prod (convex_Icc 0 M₂)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun p ↦ fderiv ℝ (Function.uncurry F) p)
      (fun p hp ↦ ((hF.differentiableOn one_ne_zero p (hsub hp)).differentiableAt
        (hU.mem_nhds (hsub hp))).hasFDerivAt.hasFDerivWithinAt)
      (fun p hp ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hK₀ p hp).trans (le_max_left _ _))
  let cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min M₁ p.1), max 0 (min M₂ p.2))
  have hcl_mem : ∀ u v, cl (u, v) ∈ Icc 0 M₁ ×ˢ Icc 0 M₂ := fun u v ↦
    ⟨⟨le_max_left _ _, max_le hM₁ (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le hM₂ (min_le_left _ _)⟩⟩
  have hc_le : ∀ (b x y : ℝ), max 0 (min b x) - max 0 (min b y) ≤ |x - y| := fun b x y ↦ by
    have hmin : min b x ≤ min b y + |x - y| := by
      rcases le_total b y with hby | hyb
      · exact (min_le_left b x).trans (by rw [min_eq_left hby]; linarith [abs_nonneg (x - y)])
      · rw [min_eq_right hyb]; exact (min_le_right b x).trans (by linarith [le_abs_self (x - y)])
    have h0 : (0 : ℝ) ≤ |x - y| + max 0 (min b y) := by
      linarith [le_max_left (0 : ℝ) (min b y), abs_nonneg (x - y)]
    have h1 : min b x ≤ |x - y| + max 0 (min b y) := by linarith [le_max_right (0 : ℝ) (min b y)]
    exact sub_le_iff_le_add.mpr (max_le h0 h1)
  have hc : ∀ (b x y : ℝ), |max 0 (min b x) - max 0 (min b y)| ≤ |x - y| := fun b x y ↦
    abs_le.mpr ⟨by linarith [hc_le b y x, abs_sub_comm x y], hc_le b x y⟩
  refine ⟨max B₀ 0, max K₀ 0, le_max_right _ _, le_max_right _ _, fun u v ↦
    le_trans (by simpa [Real.norm_eq_abs, cl] using hB₀ (cl (u, v)) (hcl_mem u v))
      (le_max_left B₀ 0), fun u v u' v' ↦ ?_⟩
  have hdist := hF_lip.dist_le_mul (cl (u, v)) (hcl_mem u v) (cl (u', v')) (hcl_mem u' v')
  rw [Real.dist_eq] at hdist
  refine hdist.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le_max (hc M₁ u u') (hc M₂ v v')

private lemma mild_uv_lip_on {d₁ d₂ a M_b B_F K_F : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha : 0 < a) (hM_b : 0 ≤ M_b) (hB_F : 0 ≤ B_F) (hK_F : 0 ≤ K_F) {u v F₁ F₂ : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hF_cont : Continuous (Function.uncurry F₁) ∧ Continuous (Function.uncurry F₂))
    (hF_bd : ∀ u v, |F₁ u v| ≤ B_F ∧ |F₂ u v| ≤ B_F)
    (hF_lip : ∀ a₁ b₁ a₂ b₂, |F₁ a₁ b₁ - F₁ a₂ b₂| ≤ K_F * max |a₁ - a₂| |b₁ - b₂| ∧
      |F₂ a₁ b₁ - F₂ a₂ b₂| ≤ K_F * max |a₁ - a₂| |b₁ - b₂|)
    (hmild : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ x,
      u x t = mildStep d₁ (fun y ↦ u y t₀)
        (fun s y ↦ F₁ (u y (t₀ + s)) (v y (t₀ + s))) (t - t₀) x ∧
      v x t = mildStep d₂ (fun y ↦ v y t₀)
        (fun s y ↦ F₂ (u y (t₀ + s)) (v y (t₀ + s))) (t - t₀) x) :
    ∃ L_u L_v H_f : ℝ≥0, ∀ {T_end : ℝ},
      (∀ t ∈ Icc 0 T_end, ∀ x, |u x t| ≤ M_b ∧ |v x t| ≤ M_b) →
      ∀ s ∈ Icc (a / 2) T_end,
        LipschitzWith L_u (fun y ↦ u y s) ∧ LipschitzWith L_v (fun y ↦ v y s) ∧
        LipschitzWith H_f (fun y ↦ F₁ (u y s) (v y s)) ∧
        LipschitzWith H_f (fun y ↦ F₂ (u y s) (v y s)) := by
  obtain ⟨L_u, hL_u⟩ := mild_spatial_lipschitz hd₁ ha hM_b hB_F
  obtain ⟨L_v, hL_v⟩ := mild_spatial_lipschitz hd₂ ha hM_b hB_F
  let L_uv := max L_u L_v; let H_f := K_F.toNNReal * L_uv
  refine ⟨L_u, L_v, H_f, fun {T_end} hbd s hs ↦ ?_⟩
  let t₀ := s - a / 2; have ht₀ : 0 ≤ t₀ := sub_nonneg.mpr hs.1
  have hc_u : Continuous (fun y ↦ u y t₀) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, ht₀⟩
  have hc_v : Continuous (fun y ↦ v y t₀) :=
    hv_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, ht₀⟩
  let cl0 : ℝ → ℝ := fun r ↦ max 0 (min (a / 2) r)
  have hW_cl : Continuous fun p : ℝ × ℝ ↦ (u p.2 (t₀ + cl0 p.1), v p.2 (t₀ + cl0 p.1)) := by
    have hmem : MapsTo (fun p : ℝ × ℝ ↦ (p.2, t₀ + cl0 p.1)) Set.univ (Set.univ ×ˢ Ici (0 : ℝ)) :=
      fun _ _ ↦ ⟨trivial, add_nonneg ht₀ (le_max_left _ _)⟩
    have hcm : Continuous fun p : ℝ × ℝ ↦ (p.2, t₀ + cl0 p.1) := continuous_snd.prodMk
      (continuous_const.add (continuous_const.max (continuous_const.min continuous_fst)))
    exact continuousOn_univ.mp ((hu_cont.comp hcm.continuousOn hmem).prodMk
      (hv_cont.comp hcm.continuousOn hmem))
  have hFc1 : Continuous (Function.uncurry fun s y ↦ F₁ (u y (t₀ + cl0 s)) (v y (t₀ + cl0 s))) :=
    hF_cont.1.comp hW_cl
  have hFc2 : Continuous (Function.uncurry fun s y ↦ F₂ (u y (t₀ + cl0 s)) (v y (t₀ + cl0 s))) :=
    hF_cont.2.comp hW_cl
  have hslice : ∀ (d : ℝ) (w : ℝ → ℝ → ℝ) (F_w : ℝ → ℝ → ℝ),
      (∀ y, w y s = mildStep d (fun z ↦ w z t₀) (fun r z ↦ F_w (u z (t₀ + r)) (v z (t₀ + r)))
        (s - t₀) y) →
      (fun y ↦ w y s) = mildStep d (fun z ↦ w z t₀)
        (fun r z ↦ F_w (u z (t₀ + cl0 r)) (v z (t₀ + cl0 r))) (s - t₀) := fun d w F_w hw ↦
    funext fun y ↦ by
      rw [hw y, mildStep_def, mildStep_def]
      refine congrArg (TauCeti.heatCauchyPotential _ _ y + ·)
        (intervalIntegral.integral_congr fun r hr ↦ ?_)
      rw [uIcc_of_le (show 0 ≤ s - t₀ by dsimp [t₀]; linarith)] at hr
      have hcl : cl0 r = r := by
        dsimp only [cl0]
        rw [min_eq_right (hr.2.trans_eq (by dsimp [t₀]; ring)), max_eq_right hr.1]
      exact congrArg (fun g ↦ TauCeti.heatCauchyPotential g _ y) (funext fun _ ↦ by simp [hcl])
  have hlu := (hL_u (t := s - t₀) hc_u
    (fun y ↦ (hbd t₀ ⟨ht₀, by dsimp [t₀]; linarith [hs.2]⟩ y).1)
    hFc1 (fun _ _ _ ↦ (hF_bd _ _).1) (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)).2
  have hlv := (hL_v (t := s - t₀) hc_v
    (fun y ↦ (hbd t₀ ⟨ht₀, by dsimp [t₀]; linarith [hs.2]⟩ y).2)
    hFc2 (fun _ _ _ ↦ (hF_bd _ _).2) (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)).2
  rw [← hslice d₁ u F₁ (fun y ↦ (hmild t₀ s ht₀ (by dsimp [t₀]; linarith) y).1)] at hlu
  rw [← hslice d₂ v F₂ (fun y ↦ (hmild t₀ s ht₀ (by dsimp [t₀]; linarith) y).2)] at hlv
  have hFl : ∀ (F_i : ℝ → ℝ → ℝ),
      (∀ a₁ b₁ a₂ b₂, |F_i a₁ b₁ - F_i a₂ b₂| ≤ K_F * max |a₁ - a₂| |b₁ - b₂|) →
      LipschitzWith H_f (fun y ↦ F_i (u y s) (v y s)) := fun F_i hF ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq]; refine (hF _ _ _ _).trans ?_
      have h1 := hlu.dist_le_mul y₁ y₂; have h2 := hlv.dist_le_mul y₁ y₂
      rw [Real.dist_eq, Real.dist_eq] at h1 h2
      have hmax : max |u y₁ s - u y₂ s| |v y₁ s - v y₂ s| ≤ (L_uv : ℝ) * |y₁ - y₂| :=
        max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      calc K_F * max |u y₁ s - u y₂ s| |v y₁ s - v y₂ s|
          ≤ K_F * ((L_uv : ℝ) * |y₁ - y₂|) := by gcongr
        _ = (H_f : ℝ) * |y₁ - y₂| := by simp [H_f, Real.coe_toNNReal K_F hK_F, mul_assoc]
  exact ⟨hlu, hlv, hFl F₁ (fun a₁ b₁ a₂ b₂ ↦ (hF_lip a₁ b₁ a₂ b₂).1),
    hFl F₂ (fun a₁ b₁ a₂ b₂ ↦ (hF_lip a₁ b₁ a₂ b₂).2)⟩

private lemma coupled_diff_nonpos {L d K lam m T : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hm : 0 < m) (hlam : lam = 2 * K + 1) {a₁ b₁ a₂ b₂ : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} (ha₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ a₁ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hb₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ b₁ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (ha_init : ∀ x ∈ Icc 0 L, a₁ x 0 = b₁ x 0)
    (ha_diff_x : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ a₁ y t) x ∧ DifferentiableAt ℝ (fun y ↦ b₁ y t) x)
    (ha_diff_xx : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (deriv (fun y ↦ a₁ y t)) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ b₁ y t)) x)
    (ha_diff_t : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (a₁ x) t ∧ DifferentiableAt ℝ (b₁ x) t)
    (ha_pde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      deriv (a₁ x) t - d * deriv (deriv (fun y ↦ a₁ y t)) x = F (a₁ x t) (a₂ x t) ∧
      deriv (b₁ x) t - d * deriv (deriv (fun y ↦ b₁ y t)) x = F (b₁ x t) (b₂ x t))
    (ha_bc : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun y ↦ a₁ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ b₁ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ a₁ y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ b₁ y t) 0 (Iic L) L)
    (hF_lip : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      |F (a₁ x t) (a₂ x t) - F (b₁ x t) (b₂ x t)| ≤ K * max |a₁ x t - b₁ x t| |a₂ x t - b₂ x t|)
    (hother_bd : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, |a₂ x t - b₂ x t| ≤ m * Real.exp (lam * t)) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, a₁ x t - b₁ x t ≤ (3 / 4) * m * Real.exp (lam * t) := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ a₁ x t - b₁ x t - (3 / 4) * m * Real.exp (lam * t)
  have hdeq : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      deriv (fun y ↦ w y t) =ᶠ[𝓝 x] fun y ↦ deriv (fun z ↦ a₁ z t) y - deriv (fun z ↦ b₁ z t) y :=
    fun t ht x hx ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      dsimp only [w]; rw [deriv_sub_const]
      exact ((ha_diff_x t ht y hy).1.hasDerivAt.sub (ha_diff_x t ht y hy).2.hasDerivAt).deriv
  have hw_np := interval_parabolic_neumann_max_principle_nonpos (w := w)
    (α := fun _ _ ↦ d) (a := 0) (b := L) (t₀ := 0) (T := T) (D₀ := d) (L := K) hL hT hd
    ((ha₁_c.sub hb₁_c).sub (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd)).continuousOn))
    (fun x hx ↦ by
      change a₁ x 0 - b₁ x 0 - (3 / 4) * m * Real.exp (lam * 0) ≤ 0
      rw [ha_init x hx, sub_self, zero_sub, mul_zero, Real.exp_zero, mul_one]; linarith)
    (fun t ht x hx ↦ ((ha_diff_x t ht x hx).1.sub (ha_diff_x t ht x hx).2).sub_const _)
    (fun x hx t ht _ ↦ ((ha_diff_t t ht x hx).1.sub (ha_diff_t t ht x hx).2).sub
      ((((hasDerivAt_id t).const_mul lam).exp.const_mul ((3 / 4) * m)).differentiableAt))
    (fun x hx t ht _ ↦ ((ha_diff_xx t ht x hx).1.sub (ha_diff_xx t ht x hx).2).congr_of_eventuallyEq
      (hdeq t ht x hx))
    (fun _ _ _ _ _ ↦ hd) (fun _ _ _ _ _ ↦ le_rfl) (fun x hx t ht hpos ↦ ?_)
    (fun t ht _ ↦ ⟨0, by
      have h0 : HasDerivWithinAt (fun y ↦ a₁ y t - b₁ y t - (3 / 4) * m * Real.exp (lam * t))
          (0 - 0) (Ici 0) 0 := ((ha_bc t ht).1.sub (ha_bc t ht).2.1).sub_const _
      simpa [w] using h0, le_rfl⟩)
    (fun t ht _ ↦ ⟨0, by
      have h0 : HasDerivWithinAt (fun y ↦ a₁ y t - b₁ y t - (3 / 4) * m * Real.exp (lam * t))
          (0 - 0) (Iic L) L := ((ha_bc t ht).2.2.1.sub (ha_bc t ht).2.2.2).sub_const _
      simpa [w] using h0, le_rfl⟩)
  · intro x hx t ht
    have h0 : a₁ x t - b₁ x t - (3 / 4) * m * Real.exp (lam * t) ≤ 0 := hw_np x hx t ht
    linarith
  · have hdt : deriv (w x) t = deriv (a₁ x) t - deriv (b₁ x) t -
        (3 / 4) * m * lam * Real.exp (lam * t) := by
      have h1 : HasDerivAt (w x)
          (deriv (a₁ x) t - deriv (b₁ x) t - (3 / 4) * m * (Real.exp (lam * t) * (lam * 1))) t :=
        ((ha_diff_t t ht x hx).1.hasDerivAt.sub (ha_diff_t t ht x hx).2.hasDerivAt).sub
          (((hasDerivAt_id t).const_mul lam).exp.const_mul ((3 / 4) * m))
      rw [h1.deriv]; ring
    have hdxx : deriv (deriv (fun y ↦ w y t)) x =
        deriv (deriv (fun y ↦ a₁ y t)) x - deriv (deriv (fun y ↦ b₁ y t)) x := by
      rw [(hdeq t ht x hx).deriv_eq]
      exact deriv_sub (ha_diff_xx t ht x hx).1 (ha_diff_xx t ht x hx).2
    have hdiff_pos : 0 < a₁ x t - b₁ x t := by
      have : 0 < (3 / 4) * m * Real.exp (lam * t) := by positivity
      dsimp only [w] at hpos; linarith
    have hmax_le : max |a₁ x t - b₁ x t| |a₂ x t - b₂ x t| ≤ w x t + m * Real.exp (lam * t) := by
      rw [abs_of_pos hdiff_pos]
      exact max_le (by dsimp only [w]; linarith [mul_pos hm (exp_pos (lam * t))])
        ((hother_bd t ht x hx).trans (by linarith))
    have hF := (le_abs_self _).trans
      ((hF_lip t ht x hx).trans (mul_le_mul_of_nonneg_left hmax_le hK))
    have hpde := ha_pde t ht x hx; rw [hdt, hdxx, hlam]
    have hexp_nn : 0 ≤ ((1 / 2) * K + 3 / 4) * m * Real.exp ((2 * K + 1) * t) := by positivity
    rw [hlam] at hF; linarith [hpde.1, hpde.2]

/-- Uniqueness of classical 1D Neumann solutions `(u, v)` staying in `[0, M₁] × [0, M₂]` for
`C¹` reaction terms `F₁, F₂` on an open neighborhood of `[0, M₁] × [0, M₂]`. -/
theorem coupled_neumann_reaction_diffusion_unique
    {L d₁ d₂ M₁ M₂ T : ℝ} (hL : 0 < L) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hT : 0 ≤ T)
    {F₁ F₂ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Icc 0 M₁ ×ˢ Icc 0 M₂ ⊆ U)
    (hF₁ : ContDiffOn ℝ 1 (Function.uncurry F₁) U) (hF₂ : ContDiffOn ℝ 1 (Function.uncurry F₂) U)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (hu₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hv₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ v₁ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hu₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ u₂ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hv₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ v₂ p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hbox₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u₁ x t ∈ Icc 0 M₁ ∧ v₁ x t ∈ Icc 0 M₂)
    (hbox₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u₂ x t ∈ Icc 0 M₁ ∧ v₂ x t ∈ Icc 0 M₂)
    (hinit : ∀ x ∈ Icc 0 L, u₁ x 0 = u₂ x 0 ∧ v₁ x 0 = v₂ x 0)
    (hpde₁ : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ u₁ y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u₁ y t)) x ∧
      DifferentiableAt ℝ (u₁ x) t ∧
      deriv (u₁ x) t - d₁ * deriv (deriv (fun y ↦ u₁ y t)) x = F₁ (u₁ x t) (v₁ x t) ∧
      DifferentiableAt ℝ (fun y ↦ v₁ y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ v₁ y t)) x ∧
      DifferentiableAt ℝ (v₁ x) t ∧
      deriv (v₁ x) t - d₂ * deriv (deriv (fun y ↦ v₁ y t)) x = F₂ (u₁ x t) (v₁ x t))
    (hpde₂ : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ u₂ y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u₂ y t)) x ∧
      DifferentiableAt ℝ (u₂ x) t ∧
      deriv (u₂ x) t - d₁ * deriv (deriv (fun y ↦ u₂ y t)) x = F₁ (u₂ x t) (v₂ x t) ∧
      DifferentiableAt ℝ (fun y ↦ v₂ y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ v₂ y t)) x ∧
      DifferentiableAt ℝ (v₂ x) t ∧
      deriv (v₂ x) t - d₂ * deriv (deriv (fun y ↦ v₂ y t)) x = F₂ (u₂ x t) (v₂ x t))
    (hbc₁ : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u₁ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u₁ y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ v₁ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ v₁ y t) 0 (Iic L) L)
    (hbc₂ : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u₂ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u₂ y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ v₂ y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ v₂ y t) 0 (Iic L) L) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t := by
  obtain ⟨_, K₁, _, hK₁, _, hF₁_lip⟩ := exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₁
  obtain ⟨_, K₂, _, hK₂, _, hF₂_lip⟩ := exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₂
  let K : ℝ := max K₁ K₂; have hK : 0 ≤ K := le_max_of_le_left hK₁; let lam : ℝ := 2 * K + 1
  have hcl : ∀ (F : ℝ → ℝ → ℝ) (K_i : ℝ),
      (∀ u v u' v', |F (max 0 (min M₁ u)) (max 0 (min M₂ v)) -
        F (max 0 (min M₁ u')) (max 0 (min M₂ v'))| ≤ K_i * max |u - u'| |v - v'|) →
      K_i ≤ K → ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      |F (u₁ x t) (v₁ x t) - F (u₂ x t) (v₂ x t)| ≤
        K * max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| := fun F K_i hFl hKi t ht x hx ↦ by
    have h1 := hbox₁ t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2.le⟩
    have h2 := hbox₂ t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2.le⟩
    have hl := hFl (u₁ x t) (v₁ x t) (u₂ x t) (v₂ x t)
    rw [min_eq_right h1.1.2, max_eq_right h1.1.1, min_eq_right h1.2.2, max_eq_right h1.2.1,
      min_eq_right h2.1.2, max_eq_right h2.1.1, min_eq_right h2.2.2, max_eq_right h2.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hKi (le_max_of_le_left (abs_nonneg _)))
  let D : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-lam * p.2) * max |u₁ p.1 p.2 - u₂ p.1 p.2| |v₁ p.1 p.2 - v₂ p.1 p.2|
  have hD_cont : ContinuousOn D (Icc 0 L ×ˢ Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (continuous_max.comp_continuousOn ((hu₁_c.sub hu₂_c).abs.prodMk (hv₁_c.sub hv₂_c).abs))
  obtain ⟨⟨x₁, t₁⟩, hx₁t₁, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hL.le⟩, ⟨le_rfl, hT⟩⟩ hD_cont
  let m : ℝ := D (x₁, t₁)
  have hm_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| ≤ m * Real.exp (lam * t) := fun t ht x hx ↦ by
    have hle : Real.exp (-lam * t) * max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| ≤ m :=
      hmax (a := (x, t)) ⟨hx, ht⟩
    have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (lam * t)).le
    have hcancel : Real.exp (-lam * t) * max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| *
        Real.exp (lam * t) = max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| := by
      rw [mul_right_comm, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
        one_mul]
    linarith
  by_cases hm_pos : 0 < m
  · exfalso
    have hbd_u : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, |u₁ x t - u₂ x t| ≤ m * Real.exp (lam * t) :=
      fun t ht x hx ↦ (le_max_left _ _).trans (hm_bd t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2.le⟩)
    have hbd_v : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, |v₁ x t - v₂ x t| ≤ m * Real.exp (lam * t) :=
      fun t ht x hx ↦ (le_max_right _ _).trans (hm_bd t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2.le⟩)
    have hm_eq : max |u₁ x₁ t₁ - u₂ x₁ t₁| |v₁ x₁ t₁ - v₂ x₁ t₁| = m * Real.exp (lam * t₁) := by
      dsimp [m, D]; rw [mul_comm (Real.exp (-lam * t₁)), mul_assoc, ← Real.exp_add]; simp [neg_mul]
    have hu12 := coupled_diff_nonpos hL hd₁ hK hT hm_pos rfl hu₁_c hu₂_c
      (fun x hx ↦ (hinit x hx).1) (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).1, (hpde₂ t ht x hx).1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.1, (hpde₂ t ht x hx).2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.1, (hpde₂ t ht x hx).2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.2.1, (hpde₂ t ht x hx).2.2.2.1⟩)
      (fun t ht ↦ ⟨(hbc₁ t ht).1, (hbc₂ t ht).1, (hbc₁ t ht).2.1, (hbc₂ t ht).2.1⟩)
      (hcl F₁ K₁ hF₁_lip (le_max_left _ _)) hbd_v x₁ hx₁t₁.1 t₁ hx₁t₁.2
    have hu21 := coupled_diff_nonpos hL hd₁ hK hT hm_pos rfl hu₂_c hu₁_c
      (fun x hx ↦ (hinit x hx).1.symm) (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).1, (hpde₁ t ht x hx).1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.1, (hpde₁ t ht x hx).2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.1, (hpde₁ t ht x hx).2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.2.1, (hpde₁ t ht x hx).2.2.2.1⟩)
      (fun t ht ↦ ⟨(hbc₂ t ht).1, (hbc₁ t ht).1, (hbc₂ t ht).2.1, (hbc₁ t ht).2.1⟩)
      (fun t ht x hx ↦ by rw [abs_sub_comm, abs_sub_comm (u₂ x t), abs_sub_comm (v₂ x t)]
                          exact hcl F₁ K₁ hF₁_lip (le_max_left _ _) t ht x hx)
      (fun t ht x hx ↦ by rw [abs_sub_comm]; exact hbd_v t ht x hx) x₁ hx₁t₁.1 t₁ hx₁t₁.2
    have hv12 := coupled_diff_nonpos (F := fun v u ↦ F₂ u v) hL hd₂ hK hT hm_pos rfl hv₁_c hv₂_c
      (fun x hx ↦ (hinit x hx).2)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.2.2.1, (hpde₂ t ht x hx).2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.2.2.2.1, (hpde₂ t ht x hx).2.2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.2.2.2.2.1, (hpde₂ t ht x hx).2.2.2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₁ t ht x hx).2.2.2.2.2.2.2, (hpde₂ t ht x hx).2.2.2.2.2.2.2⟩)
      (fun t ht ↦ ⟨(hbc₁ t ht).2.2.1, (hbc₂ t ht).2.2.1, (hbc₁ t ht).2.2.2, (hbc₂ t ht).2.2.2⟩)
      (fun t ht x hx ↦ by rw [max_comm]; exact hcl F₂ K₂ hF₂_lip (le_max_right _ _) t ht x hx)
      hbd_u x₁ hx₁t₁.1 t₁ hx₁t₁.2
    have hv21 := coupled_diff_nonpos (F := fun v u ↦ F₂ u v) hL hd₂ hK hT hm_pos rfl hv₂_c hv₁_c
      (fun x hx ↦ (hinit x hx).2.symm)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.2.2.1, (hpde₁ t ht x hx).2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.2.2.2.1, (hpde₁ t ht x hx).2.2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.2.2.2.2.1, (hpde₁ t ht x hx).2.2.2.2.2.2.1⟩)
      (fun t ht x hx ↦ ⟨(hpde₂ t ht x hx).2.2.2.2.2.2.2, (hpde₁ t ht x hx).2.2.2.2.2.2.2⟩)
      (fun t ht ↦ ⟨(hbc₂ t ht).2.2.1, (hbc₁ t ht).2.2.1, (hbc₂ t ht).2.2.2, (hbc₁ t ht).2.2.2⟩)
      (fun t ht x hx ↦ by rw [max_comm, abs_sub_comm, abs_sub_comm (u₂ x t), abs_sub_comm (v₂ x t)]
                          exact hcl F₂ K₂ hF₂_lip (le_max_right _ _) t ht x hx)
      (fun t ht x hx ↦ by rw [abs_sub_comm]; exact hbd_u t ht x hx) x₁ hx₁t₁.1 t₁ hx₁t₁.2
    have hstrict : max |u₁ x₁ t₁ - u₂ x₁ t₁| |v₁ x₁ t₁ - v₂ x₁ t₁| ≤
        (3 / 4) * m * Real.exp (lam * t₁) :=
      max_le (abs_le.mpr ⟨by linarith, hu12⟩) (abs_le.mpr ⟨by linarith, hv12⟩)
    have : 0 < m * Real.exp (lam * t₁) := mul_pos hm_pos (exp_pos _); linarith
  · have hm_np : m ≤ 0 := not_lt.mp hm_pos; intro t ht x hx
    have hle0 : max |u₁ x t - u₂ x t| |v₁ x t - v₂ x t| ≤ 0 :=
      (hm_bd t ht x hx).trans (mul_nonpos_of_nonpos_of_nonneg hm_np (exp_pos _).le)
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hle0)),
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle0))⟩

private lemma scalar_pos_of_box {L d M₁ M₂ K T : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hM₁ : 0 ≤ M₁) (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
    (hF0 : ∀ v ∈ Icc 0 M₂, 0 ≤ F 0 v)
    (hF_lip : ∀ u v u' v', |F (max 0 (min M₁ u)) (max 0 (min M₂ v)) -
      F (max 0 (min M₁ u')) (max 0 (min M₂ v'))| ≤ K * max |u - u'| |v - v'|)
    {u v : ℝ → ℝ → ℝ} (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂)
    (hdiff_x : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hdiff_xx : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hdiff_t : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (u x) t)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      deriv (u x) t - d * deriv (deriv (fun y ↦ u y t)) x = F (u x t) (v x t))
    (hbc : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hpos0 : ∃ y₀ ∈ Icc 0 L, 0 < u y₀ 0) :
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, 0 < u x t := by
  obtain ⟨y₀, hy₀, hu₀⟩ := hpos0; intro t ht x hx
  exact interval_parabolic_neumann_pos_of_nonneg_of_ne_zero (w := u) (α := fun _ _ ↦ d)
    (a := 0) (b := L) (t₀ := 0) (T := T) (d₀ := d) (D₀ := d) (L := -K) hL hT hd le_rfl
    hu_c (fun y hy s hs ↦ (hbox s hs y hy).1.1) (fun s hs y hy ↦ hdiff_x s hs y hy)
    (fun y hy s hs ↦ hdiff_t s hs y hy) (fun y hy s hs ↦ hdiff_xx s hs y hy)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
    (fun y hy s hs ↦ by
      have hb := hbox s ⟨hs.1.le, hs.2⟩ y ⟨hy.1.le, hy.2.le⟩
      have hl := hF_lip (u y s) (v y s) 0 (v y s)
      rw [min_eq_right hb.1.2, max_eq_right hb.1.1, min_eq_right hb.2.2, max_eq_right hb.2.1,
        min_eq_right hM₁, max_eq_left le_rfl, sub_zero, sub_self, abs_zero, max_eq_left
        (abs_nonneg _), abs_of_nonneg hb.1.1] at hl
      rw [hpde s hs y hy]; linarith [(abs_le.mp hl).1, hF0 _ hb.2])
    (fun s hs ↦ ⟨0, (hbc s hs).1, le_rfl⟩) (fun s hs ↦ ⟨0, (hbc s hs).2, le_rfl⟩)
    ⟨y₀, hy₀, hu₀⟩ t ht x hx

/-- Componentwise strict positivity on `[0, L] × (0, T]` for classical 1D Neumann solutions in
`[0, M₁] × [0, M₂]`. -/
theorem coupled_neumann_reaction_diffusion_positivity
    {L d₁ d₂ M₁ M₂ T : ℝ} (hL : 0 < L) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hT : 0 ≤ T)
    {F₁ F₂ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Icc 0 M₁ ×ˢ Icc 0 M₂ ⊆ U)
    (hF₁ : ContDiffOn ℝ 1 (Function.uncurry F₁) U) (hF₂ : ContDiffOn ℝ 1 (Function.uncurry F₂) U)
    (hF₁_0 : ∀ v ∈ Icc 0 M₂, 0 ≤ F₁ 0 v) (hF₂_0 : ∀ u ∈ Icc 0 M₁, 0 ≤ F₂ u 0)
    {u v : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hv_c : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc 0 L ×ˢ Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = F₁ (u x t) (v x t) ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x ∧
      DifferentiableAt ℝ (v x) t ∧
      deriv (v x) t - d₂ * deriv (deriv (fun y ↦ v y t)) x = F₂ (u x t) (v x t))
    (hbc : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Iic L) L) :
    ((∃ y₀ ∈ Icc 0 L, 0 < u y₀ 0) → ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, 0 < u x t) ∧
    ((∃ y₀ ∈ Icc 0 L, 0 < v y₀ 0) → ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, 0 < v x t) := by
  obtain ⟨_, _, _, _, _, hF₁_lip⟩ := exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₁
  obtain ⟨_, _, _, _, _, hF₂_lip⟩ := exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₂
  refine ⟨fun hu0 ↦ scalar_pos_of_box hL hd₁ hM₁ hT hF₁_0 hF₁_lip hu_c hbox
      (fun t ht x hx ↦ (hpde t ht x hx).1) (fun t ht x hx ↦ (hpde t ht x hx).2.1)
      (fun t ht x hx ↦ (hpde t ht x hx).2.2.1) (fun t ht x hx ↦ (hpde t ht x hx).2.2.2.1)
      (fun t ht ↦ ⟨(hbc t ht).1, (hbc t ht).2.1⟩) hu0,
    fun hv0 ↦ scalar_pos_of_box (F := fun v u ↦ F₂ u v) hL hd₂ hM₂ hT hF₂_0
      (fun v u v' u' ↦ by
        rw [max_comm |v - v'| |u - u'|]
        exact hF₂_lip u v u' v') hv_c
      (fun t ht x hx ↦ ⟨(hbox t ht x hx).2, (hbox t ht x hx).1⟩)
      (fun t ht x hx ↦ (hpde t ht x hx).2.2.2.2.1)
      (fun t ht x hx ↦ (hpde t ht x hx).2.2.2.2.2.1)
      (fun t ht x hx ↦ (hpde t ht x hx).2.2.2.2.2.2.1)
      (fun t ht x hx ↦ (hpde t ht x hx).2.2.2.2.2.2.2)
      (fun t ht ↦ ⟨(hbc t ht).2.2.1, (hbc t ht).2.2.2⟩) hv0⟩

private lemma scalar_box_invariance {L d M K_F t : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hK : 0 ≤ K_F) (ht : 0 ≤ t) {w : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hw_0 : ∀ y ∈ Icc 0 L, 0 ≤ w y 0 ∧ w y 0 ≤ M)
    (hw_cd : ∀ s > 0, ContDiff ℝ 2 (fun y ↦ w y s))
    (hw_pde : ∀ s > 0, ∀ y,
      HasDerivAt (w y) (d * deriv (deriv (fun z ↦ w z s)) y + g y s (w y s)) s)
    (hw_bc : ∀ s > 0,
      HasDerivWithinAt (fun y ↦ w y s) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ w y s) 0 (Iic L) L)
    (hg_0 : ∀ y s z, z < 0 → 0 ≤ g y s z) (hg_M : ∀ y s z, M < z → g y s z ≤ 0) :
    ∀ x ∈ Icc 0 L, w x t ∈ Icc 0 M := fun x hx ↦ by
  have h1 : ∀ (y : ℝ) (s : ℝ), 0 < s → DifferentiableAt ℝ (deriv (fun z ↦ w z s)) y :=
    fun y s hs ↦ by
      have hfd := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp y
        (((hw_cd s hs).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y))
      simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using hfd
  have hlb := interval_parabolic_neumann_constant_lower_bound (u := w) (α := fun _ _ ↦ d) (g := g)
    (a := 0) (b := L) (t₀ := 0) (T := t) (D₀ := d) (L := K_F) (m := 0) hL ht hd.le
    (hw_c.mono (Set.prod_mono (subset_univ _) Icc_subset_Ici_self)) (fun y hy ↦ (hw_0 y hy).1)
    (fun s hs y _ ↦ (hw_cd s hs.1).differentiable two_ne_zero y)
    (fun y _ s hs _ ↦ (hw_pde s hs.1 y).differentiableAt) (fun y _ s hs _ ↦ h1 y s hs.1)
    (fun _ _ _ _ _ ↦ hd.le) (fun _ _ _ _ _ ↦ le_rfl)
    (fun y _ s hs _ ↦ by rw [(hw_pde s hs.1 y).deriv]; linarith)
    (fun y _ s _ z hz ↦ (by nlinarith [hz] : -(K_F * (0 - z)) ≤ 0).trans (hg_0 y s z hz))
    (fun s hs _ ↦ ⟨0, (hw_bc s hs.1).1, le_rfl⟩) (fun s hs _ ↦ ⟨0, (hw_bc s hs.1).2, le_rfl⟩)
  have hub := interval_parabolic_neumann_constant_upper_bound (u := w) (α := fun _ _ ↦ d) (g := g)
    (a := 0) (b := L) (t₀ := 0) (T := t) (D₀ := d) (L := K_F) (M := M) hL ht hd.le
    (hw_c.mono (Set.prod_mono (subset_univ _) Icc_subset_Ici_self)) (fun y hy ↦ (hw_0 y hy).2)
    (fun s hs y _ ↦ (hw_cd s hs.1).differentiable two_ne_zero y)
    (fun y _ s hs _ ↦ (hw_pde s hs.1 y).differentiableAt) (fun y _ s hs _ ↦ h1 y s hs.1)
    (fun _ _ _ _ _ ↦ hd.le) (fun _ _ _ _ _ ↦ le_rfl)
    (fun y _ s hs _ ↦ by rw [(hw_pde s hs.1 y).deriv]; linarith)
    (fun y _ s _ z hz ↦ (hg_M y s z hz).trans (mul_nonneg hK (sub_nonneg.mpr hz.le)))
    (fun s hs _ ↦ ⟨0, (hw_bc s hs.1).1, le_rfl⟩) (fun s hs _ ↦ ⟨0, (hw_bc s hs.1).2, le_rfl⟩)
  exact ⟨hlb x hx t ⟨ht, le_rfl⟩, hub x hx t ⟨ht, le_rfl⟩⟩

private lemma continuousOn_deriv_t_of_holder_xx {L d : ℝ} (hd : 0 ≤ d) {u v w F_w : ℝ → ℝ → ℝ}
    (hFc : ContinuousOn (fun p : ℝ × ℝ ↦ F_w (u p.1 p.2) (v p.1 p.2)) (Set.univ ×ˢ Ici 0))
    (hcd : ∀ t > 0, ContDiff ℝ 2 (fun y ↦ w y t))
    (hw_dt : ∀ t > 0, ∀ x, HasDerivAt (w x)
      (d * deriv (deriv (fun y ↦ w y t)) x + F_w (u x t) (v x t)) t)
    (huc : ∀ a > 0, ∃ C_a ≥ 0, ∀ s t, a ≤ s → s ≤ t → t - s ≤ a / 2 → ∀ x,
      |deriv (deriv (fun y ↦ w y t)) x - deriv (deriv (fun y ↦ w y s)) x| ≤
        C_a * ((t - s) + √(t - s))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Icc 0 L ×ˢ Ioi 0) := by
  intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let a := p₀.2 / 2; have ha : 0 < a := half_pos hp₀.2
  obtain ⟨C_a, hC_a, huc_a⟩ := huc a ha
  have hxx_c := continuous_deriv_deriv_of_contDiff (hcd p₀.2 hp₀.2)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp (hxx_c.continuousAt (x := p₀.1))
    (ε / (3 * (d + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousWithinAt_iff.mp
    (hFc p₀ ⟨trivial, hp₀.2.le⟩) (ε / 3) (by positivity)
  let η := ε / (6 * (d + 1) * (C_a + 1) + 1)
  let δ₃ := min (a / 2) (min 1 (η ^ 2))
  have hδ₃ : 0 < δ₃ := by positivity
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun p hp hdist ↦ ?_⟩
  have hp2_pos : 0 < p.2 := hp.2
  have hdt_p := (hw_dt p.2 hp2_pos p.1).deriv
  have hdt_p0 := (hw_dt p₀.2 hp₀.2 p₀.1).deriv
  rw [Real.dist_eq, hdt_p, hdt_p0]
  have hdp : |p.1 - p₀.1| < min δ₁ (min δ₂ δ₃) ∧ |p.2 - p₀.2| < min δ₁ (min δ₂ δ₃) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hdist, lt_of_le_of_lt (le_max_right _ _) hdist⟩
  have hxx_x : |deriv (deriv (fun y ↦ w y p₀.2)) p.1 -
      deriv (deriv (fun y ↦ w y p₀.2)) p₀.1| < ε / (3 * (d + 1)) := by
    simpa [Real.dist_eq] using hδ₁_spec (lt_of_lt_of_le hdp.1 (min_le_left _ _))
  have hxx_t : |deriv (deriv (fun y ↦ w y p.2)) p.1 -
      deriv (deriv (fun y ↦ w y p₀.2)) p.1| < ε / (3 * (d + 1)) := by
    have ht_le : |p.2 - p₀.2| < δ₃ :=
      lt_of_lt_of_le hdp.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hst_diff : |p.2 - p₀.2| ≤ a / 2 := (lt_of_lt_of_le ht_le (min_le_left _ _)).le
    have hp₀_pos : 0 < p₀.2 := hp₀.2
    have hpa : a ≤ p.2 := by
      have hab := (abs_le.mp hst_diff).1
      dsimp [a] at hab ⊢; linarith
    have hp₀a : a ≤ p₀.2 := by dsimp [a]; linarith
    have hbd_st : |deriv (deriv (fun y ↦ w y p.2)) p.1 -
        deriv (deriv (fun y ↦ w y p₀.2)) p.1| ≤ C_a * (|p.2 - p₀.2| + √|p.2 - p₀.2|) := by
      rcases le_total p₀.2 p.2 with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hst_diff ⊢
        exact huc_a p₀.2 p.2 hp₀a hle hst_diff p.1
      · rw [abs_sub_comm p.2 p₀.2, abs_of_nonneg (sub_nonneg.mpr hle)] at hst_diff ⊢
        rw [abs_sub_comm]
        exact huc_a p.2 p₀.2 hpa hle hst_diff p.1
    have h1 : |p.2 - p₀.2| ≤ 1 :=
      (lt_of_lt_of_le ht_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hrt : |p.2 - p₀.2| < η ^ 2 :=
      lt_of_lt_of_le ht_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : √|p.2 - p₀.2| < η := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ η)]; exact Real.sqrt_lt_sqrt (abs_nonneg _) hrt
    have hle1 : |p.2 - p₀.2| ≤ √|p.2 - p₀.2| :=
      Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (p.2 - p₀.2)])
    have hlt_η : C_a * (|p.2 - p₀.2| + √|p.2 - p₀.2|) ≤ 2 * C_a * √|p.2 - p₀.2| := by nlinarith
    have hlt2 : 2 * C_a * √|p.2 - p₀.2| ≤ 2 * C_a * η := by nlinarith
    have hlt3 : 2 * C_a * η < ε / (3 * (d + 1)) := by
      dsimp [η]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hF_diff : |F_w (u p.1 p.2) (v p.1 p.2) - F_w (u p₀.1 p₀.2) (v p₀.1 p₀.2)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₂_spec ⟨trivial, hp2_pos.le⟩
      (lt_of_lt_of_le hdist (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hsplit : |(d * deriv (deriv (fun y ↦ w y p.2)) p.1 + F_w (u p.1 p.2) (v p.1 p.2)) -
      (d * deriv (deriv (fun y ↦ w y p₀.2)) p₀.1 + F_w (u p₀.1 p₀.2) (v p₀.1 p₀.2))| ≤
      d * (|deriv (deriv (fun y ↦ w y p.2)) p.1 - deriv (deriv (fun y ↦ w y p₀.2)) p.1| +
        |deriv (deriv (fun y ↦ w y p₀.2)) p.1 - deriv (deriv (fun y ↦ w y p₀.2)) p₀.1|) +
      |F_w (u p.1 p.2) (v p.1 p.2) - F_w (u p₀.1 p₀.2) (v p₀.1 p₀.2)| := by
    rw [show (d * deriv (deriv (fun y ↦ w y p.2)) p.1 + F_w (u p.1 p.2) (v p.1 p.2)) -
        (d * deriv (deriv (fun y ↦ w y p₀.2)) p₀.1 + F_w (u p₀.1 p₀.2) (v p₀.1 p₀.2)) =
        d * ((deriv (deriv (fun y ↦ w y p.2)) p.1 - deriv (deriv (fun y ↦ w y p₀.2)) p.1) +
          (deriv (deriv (fun y ↦ w y p₀.2)) p.1 - deriv (deriv (fun y ↦ w y p₀.2)) p₀.1)) +
        (F_w (u p.1 p.2) (v p.1 p.2) - F_w (u p₀.1 p₀.2) (v p₀.1 p₀.2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hd)
      le_rfl)
  have hd_bd : d * (ε / (3 * (d + 1)) + ε / (3 * (d + 1))) < 2 * ε / 3 := by
    have heq : d * (ε / (3 * (d + 1)) + ε / (3 * (d + 1))) = 2 * ε / 3 * (d / (d + 1)) := by
      field_simp [show d + 1 ≠ 0 by positivity]; ring
    rw [heq]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  nlinarith

private lemma uniform_time_cont_of_holder {L d₁ d₂ K_F C₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hK_F : 0 ≤ K_F) (hC₁ : 0 ≤ C₁)
    {u v F₁ F₂ : ℝ → ℝ → ℝ}
    (hpde : ∀ t > 0, ∀ x ∈ Icc 0 L,
      HasDerivAt (u x) (d₁ * deriv (deriv (fun y ↦ u y t)) x + F₁ (u x t) (v x t)) t ∧
      HasDerivAt (v x) (d₂ * deriv (deriv (fun y ↦ v y t)) x + F₂ (u x t) (v x t)) t)
    (hF_lip : ∀ s ≥ 1, ∀ t ≥ 1, ∀ x ∈ Icc 0 L,
      |F₁ (u x s) (v x s) - F₁ (u x t) (v x t)| ≤ K_F * max |u x s - u x t| |v x s - v x t| ∧
      |F₂ (u x s) (v x s) - F₂ (u x t) (v x t)| ≤ K_F * max |u x s - u x t| |v x s - v x t|)
    (huc : ∀ s t, 1 ≤ s → s ≤ t → t - s ≤ 1 / 2 → ∀ x,
      |u x t - u x s| ≤ C₁ * (t - s) ∧
      |deriv (deriv (fun y ↦ u y t)) x - deriv (deriv (fun y ↦ u y s)) x| ≤
        C₁ * ((t - s) + √(t - s)) ∧
      |v x t - v x s| ≤ C₁ * (t - s) ∧
      |deriv (deriv (fun y ↦ v y t)) x - deriv (deriv (fun y ↦ v y s)) x| ≤
        C₁ * ((t - s) + √(t - s))) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 1, ∀ t ≥ 1, |s - t| < δ → ∀ x ∈ Icc 0 L,
      |u x s - u x t| < ε ∧
      |deriv (deriv (fun y ↦ u y s)) x - deriv (deriv (fun y ↦ u y t)) x| < ε ∧
      |deriv (u x) s - deriv (u x) t| < ε ∧
      |v x s - v x t| < ε ∧
      |deriv (deriv (fun y ↦ v y s)) x - deriv (deriv (fun y ↦ v y t)) x| < ε ∧
      |deriv (v x) s - deriv (v x) t| < ε := by
  intro ε hε
  let M : ℝ := 2 * (max d₁ d₂ + 1) * (C₁ + 1) + K_F * (C₁ + 1) + 2
  have hM : 0 < M := by positivity
  let η : ℝ := ε / M; have hη : 0 < η := div_pos hε hM
  let δ : ℝ := min (1 / 2 : ℝ) (η ^ 2)
  have hlin_lt : ∀ c : ℝ, 0 ≤ c → c < M → c * η < ε := fun c _ hc ↦ by
    dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ hM, mul_comm ε M]
    exact mul_lt_mul_of_pos_right hc hε
  have hM_max : 0 < max d₁ d₂ := lt_of_lt_of_le hd₁ (le_max_left _ _)
  have hC1_lt : C₁ < M := by dsimp [M]; nlinarith
  have h2C1_lt : 2 * C₁ < M := by dsimp [M]; nlinarith
  refine ⟨δ, by positivity, fun s hs t ht hst x hx ↦ ?_⟩
  have hrun : ∀ {s' t' : ℝ}, 1 ≤ s' → s' ≤ t' → |s' - t'| < δ →
      |u x s' - u x t'| < ε ∧
      |deriv (deriv (fun y ↦ u y s')) x - deriv (deriv (fun y ↦ u y t')) x| < ε ∧
      |deriv (u x) s' - deriv (u x) t'| < ε ∧
      |v x s' - v x t'| < ε ∧
      |deriv (deriv (fun y ↦ v y s')) x - deriv (deriv (fun y ↦ v y t')) x| < ε ∧
      |deriv (v x) s' - deriv (v x) t'| < ε := by
    intro s' t' hs' hs't' hdiff'
    have hts_nn : 0 ≤ t' - s' := sub_nonneg.mpr hs't'
    rw [abs_sub_comm, abs_of_nonneg hts_nn] at hdiff'
    have hdiff_le : t' - s' ≤ 1 / 2 := (lt_of_lt_of_le hdiff' (min_le_left _ _)).le
    have hrt : t' - s' < η ^ 2 := lt_of_lt_of_le hdiff' (min_le_right _ _)
    have hsq : √(t' - s') < η := by rw [← Real.sqrt_sq hη.le]; exact Real.sqrt_lt_sqrt hts_nn hrt
    have hle1 : t' - s' ≤ √(t' - s') := Real.le_sqrt_of_sq_le (by nlinarith)
    have hts_lt : t' - s' < η := lt_of_le_of_lt hle1 hsq
    have hsum_le : (t' - s') + √(t' - s') ≤ 2 * η := by linarith
    have hu := huc s' t' hs' hs't' hdiff_le x
    have hC_lin : C₁ * (t' - s') < ε :=
      (mul_le_mul_of_nonneg_left hts_lt.le hC₁).trans_lt (hlin_lt C₁ hC₁ hC1_lt)
    have hC_xx : C₁ * ((t' - s') + √(t' - s')) < ε :=
      ((mul_le_mul_of_nonneg_left hsum_le hC₁).trans_eq (by ring)).trans_lt
        (hlin_lt (2 * C₁) (by positivity) h2C1_lt)
    have hdt_d : ∀ {d : ℝ} {w F_w : ℝ → ℝ → ℝ}, 0 < d → d ≤ max d₁ d₂ →
        HasDerivAt (w x) (d * deriv (deriv (fun y ↦ w y s')) x + F_w (u x s') (v x s')) s' →
        HasDerivAt (w x) (d * deriv (deriv (fun y ↦ w y t')) x + F_w (u x t') (v x t')) t' →
        |deriv (deriv (fun y ↦ w y t')) x - deriv (deriv (fun y ↦ w y s')) x| ≤
          C₁ * ((t' - s') + √(t' - s')) →
        |F_w (u x s') (v x s') - F_w (u x t') (v x t')| ≤ K_F * (C₁ * (t' - s')) →
        |deriv (w x) s' - deriv (w x) t'| < ε := by
      intro d w F_w hd hdmax hs_d ht_d hxx_d hF_d
      rw [hs_d.deriv, ht_d.deriv]
      have htri : |(d * deriv (deriv (fun y ↦ w y s')) x + F_w (u x s') (v x s')) -
          (d * deriv (deriv (fun y ↦ w y t')) x + F_w (u x t') (v x t'))| ≤
          d * |deriv (deriv (fun y ↦ w y t')) x - deriv (deriv (fun y ↦ w y s')) x| +
          |F_w (u x s') (v x s') - F_w (u x t') (v x t')| := by
        rw [show (d * deriv (deriv (fun y ↦ w y s')) x + F_w (u x s') (v x s')) -
            (d * deriv (deriv (fun y ↦ w y t')) x + F_w (u x t') (v x t')) =
            -(d * (deriv (deriv (fun y ↦ w y t')) x - deriv (deriv (fun y ↦ w y s')) x)) +
            (F_w (u x s') (v x s') - F_w (u x t') (v x t')) by ring]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg, abs_mul, abs_of_pos hd]) le_rfl)
      have h1 : d * |deriv (deriv (fun y ↦ w y t')) x - deriv (deriv (fun y ↦ w y s')) x| ≤
          (2 * d * C₁) * η := by
        have := mul_le_mul_of_nonneg_left
          (hxx_d.trans (mul_le_mul_of_nonneg_left hsum_le hC₁)) hd.le
        linarith
      have h2 : |F_w (u x s') (v x s') - F_w (u x t') (v x t')| ≤ (K_F * C₁) * η := by
        have := hF_d.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hts_lt.le hC₁) hK_F)
        linarith
      have hcM : 2 * d * C₁ + K_F * C₁ < M := by dsimp [M]; nlinarith
      have h3 : (2 * d * C₁ + K_F * C₁) * η < ε := hlin_lt _ (by positivity) hcM
      linarith
    have hFl := hF_lip s' hs' t' (hs'.trans hs't') x hx
    have hmax_uv : max |u x s' - u x t'| |v x s' - v x t'| ≤ C₁ * (t' - s') :=
      max_le (by rw [abs_sub_comm]; exact hu.1) (by rw [abs_sub_comm]; exact hu.2.2.1)
    exact ⟨by rw [abs_sub_comm]; exact hu.1.trans_lt hC_lin,
      by rw [abs_sub_comm]; exact hu.2.1.trans_lt hC_xx,
      hdt_d hd₁ (le_max_left _ _) (hpde s' (by linarith) x hx).1 (hpde t' (by linarith) x hx).1
        hu.2.1 (hFl.1.trans (mul_le_mul_of_nonneg_left hmax_uv hK_F)),
      by rw [abs_sub_comm]; exact hu.2.2.1.trans_lt hC_lin,
      by rw [abs_sub_comm]; exact hu.2.2.2.trans_lt hC_xx,
      hdt_d hd₂ (le_max_right _ _) (hpde s' (by linarith) x hx).2 (hpde t' (by linarith) x hx).2
        hu.2.2.2 (hFl.2.trans (mul_le_mul_of_nonneg_left hmax_uv hK_F))⟩
  rcases le_total s t with hle | hle
  · exact hrun hs hle hst
  · have hr := hrun ht hle (by rwa [abs_sub_comm])
    exact ⟨by rw [abs_sub_comm]; exact hr.1, by rw [abs_sub_comm]; exact hr.2.1,
      by rw [abs_sub_comm]; exact hr.2.2.1, by rw [abs_sub_comm]; exact hr.2.2.2.1,
      by rw [abs_sub_comm]; exact hr.2.2.2.2.1, by rw [abs_sub_comm]; exact hr.2.2.2.2.2⟩

/-- Global classical `C^{2,1}` existence, uniqueness, box invariance `[0, M₁] × [0, M₂]`,
componentwise strict positivity, and uniform `t ≥ 1` bounds and time-continuity for 1D Neumann
coupled reaction-diffusion systems. -/
theorem coupled_neumann_reaction_diffusion_existence
    {L d₁ d₂ M₁ M₂ : ℝ} (hL : 0 < L) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {F₁ F₂ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : Icc 0 M₁ ×ˢ Icc 0 M₂ ⊆ U)
    (hF₁ : ContDiffOn ℝ 1 (Function.uncurry F₁) U) (hF₂ : ContDiffOn ℝ 1 (Function.uncurry F₂) U)
    (hF₁_0 : ∀ v ∈ Icc 0 M₂, 0 ≤ F₁ 0 v) (hF₁_M : ∀ v ∈ Icc 0 M₂, F₁ M₁ v ≤ 0)
    (hF₂_0 : ∀ u ∈ Icc 0 M₁, 0 ≤ F₂ u 0) (hF₂_M : ∀ u ∈ Icc 0 M₁, F₂ u M₂ ≤ 0)
    {u₀ v₀ : ℝ → ℝ} (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hv₀_c : ContinuousOn v₀ (Icc 0 L))
    (hu₀_box : ∀ x ∈ Icc 0 L, u₀ x ∈ Icc 0 M₁ ∧ v₀ x ∈ Icc 0 M₂) :
    ∃ u v : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc 0 L ×ˢ Ici 0) ∧
      (∀ x ∈ Icc 0 L, u x 0 = u₀ x ∧ v x 0 = v₀ x) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂) ∧
      (∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t) ∧ ContDiff ℝ 2 (fun y ↦ v y t)) ∧
      (∀ t > 0, ∀ x ∈ Icc 0 L,
        HasDerivAt (u x) (d₁ * deriv (deriv (fun y ↦ u y t)) x + F₁ (u x t) (v x t)) t ∧
        HasDerivAt (v x) (d₂ * deriv (deriv (fun y ↦ v y t)) x + F₂ (u x t) (v x t)) t) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L ∧
        HasDerivWithinAt (fun y ↦ v y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ v y t) 0 (Iic L) L) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 L ×ˢ Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (Icc 0 L ×ˢ Ioi 0) ∧
      (∃ B > 0,
        (∀ t ≥ 1, ∀ x ∈ Icc 0 L,
          |u x t| ≤ B ∧ |deriv (fun y ↦ u y t) x| ≤ B ∧
          |deriv (deriv (fun y ↦ u y t)) x| ≤ B ∧ |deriv (u x) t| ≤ B ∧
          |v x t| ≤ B ∧ |deriv (fun y ↦ v y t) x| ≤ B ∧
          |deriv (deriv (fun y ↦ v y t)) x| ≤ B ∧ |deriv (v x) t| ≤ B) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ s ≥ 1, ∀ t ≥ 1, |s - t| < δ → ∀ x ∈ Icc 0 L,
          |u x s - u x t| < ε ∧
          |deriv (deriv (fun y ↦ u y s)) x - deriv (deriv (fun y ↦ u y t)) x| < ε ∧
          |deriv (u x) s - deriv (u x) t| < ε ∧
          |v x s - v x t| < ε ∧
          |deriv (deriv (fun y ↦ v y s)) x - deriv (deriv (fun y ↦ v y t)) x| < ε ∧
          |deriv (v x) s - deriv (v x) t| < ε)) ∧
      ((∃ y₀ ∈ Icc 0 L, 0 < u₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < u x t) ∧
      ((∃ y₀ ∈ Icc 0 L, 0 < v₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < v x t) := by
  obtain ⟨B₁, K₁, hB₁, hK₁, hF₁t_bd, hF₁t_lip⟩ :=
    exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₁
  obtain ⟨B₂, K₂, hB₂, hK₂, hF₂t_bd, hF₂t_lip⟩ :=
    exists_clamped_lipschitz_extension hM₁ hM₂ hU hsub hF₂
  let F₁t : ℝ → ℝ → ℝ := fun u v ↦ F₁ (max 0 (min M₁ u)) (max 0 (min M₂ v))
  let F₂t : ℝ → ℝ → ℝ := fun u v ↦ F₂ (max 0 (min M₁ u)) (max 0 (min M₂ v))
  let B_F := max B₁ B₂; let K_F := max K₁ K₂; let M₀ := max M₁ M₂
  have hB_F : 0 ≤ B_F := le_max_of_le_left hB₁; have hK_F : 0 ≤ K_F := le_max_of_le_left hK₁
  have hM₀ : 0 ≤ M₀ := le_max_of_le_left hM₁
  have hF_bd : ∀ u v, |F₁t u v| ≤ B_F ∧ |F₂t u v| ≤ B_F := fun u v ↦
    ⟨(hF₁t_bd u v).trans (le_max_left _ _), (hF₂t_bd u v).trans (le_max_right _ _)⟩
  have hF_lip : ∀ u v u' v', |F₁t u v - F₁t u' v'| ≤ K_F * max |u - u'| |v - v'| ∧
      |F₂t u v - F₂t u' v'| ≤ K_F * max |u - u'| |v - v'| := fun u v u' v' ↦
    ⟨(hF₁t_lip u v u' v').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
     (hF₂t_lip u v u' v').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hcl_cont : Continuous (fun p : ℝ × ℝ ↦ (max 0 (min M₁ p.1), max 0 (min M₂ p.2))) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hcl_mem : ∀ p : ℝ × ℝ,
      (max 0 (min M₁ p.1), max 0 (min M₂ p.2)) ∈ Icc 0 M₁ ×ˢ Icc 0 M₂ := fun p ↦
    ⟨⟨le_max_left _ _, max_le hM₁ (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le hM₂ (min_le_left _ _)⟩⟩
  have hF_cont : Continuous (Function.uncurry F₁t) ∧ Continuous (Function.uncurry F₂t) :=
    ⟨hF₁.continuousOn.comp_continuous hcl_cont fun p ↦ hsub (hcl_mem p),
     hF₂.continuousOn.comp_continuous hcl_cont fun p ↦ hsub (hcl_mem p)⟩
  let u₀e : ℝ → ℝ := fun x ↦ u₀ (foldEvenPeriodic L x)
  let v₀e : ℝ → ℝ := fun x ↦ v₀ (foldEvenPeriodic L x)
  have hu₀e_c : Continuous u₀e := hu₀_c.comp_continuous (continuous_foldEvenPeriodic L)
    fun x ↦ ⟨foldEvenPeriodic_nonneg L x, foldEvenPeriodic_le hL x⟩
  have hv₀e_c : Continuous v₀e := hv₀_c.comp_continuous (continuous_foldEvenPeriodic L)
    fun x ↦ ⟨foldEvenPeriodic_nonneg L x, foldEvenPeriodic_le hL x⟩
  have hu₀e_bd : ∀ y, |u₀e y| ≤ M₀ := fun y ↦ by
    have h := (hu₀_box (foldEvenPeriodic L y)
      ⟨foldEvenPeriodic_nonneg L y, foldEvenPeriodic_le hL y⟩).1
    rw [abs_of_nonneg h.1]; exact h.2.trans (le_max_left _ _)
  have hv₀e_bd : ∀ y, |v₀e y| ≤ M₀ := fun y ↦ by
    have h := (hu₀_box (foldEvenPeriodic L y)
      ⟨foldEvenPeriodic_nonneg L y, foldEvenPeriodic_le hL y⟩).2
    rw [abs_of_nonneg h.1]; exact h.2.trans (le_max_right _ _)
  obtain ⟨u, v, hu_cont, hv_cont, huv0, hbd_all, hu_sym, hv_sym, hmild⟩ :=
    mild_global_of_clamped hL hd₁ hd₂ hM₀ hB_F hK_F hF_cont hF_bd hF_lip hu₀e_c hv₀e_c
      hu₀e_bd hv₀e_bd
      ⟨fun x ↦ by simp [u₀e], fun x ↦ by simp [u₀e, foldEvenPeriodic_add_two_mul]⟩
      ⟨fun x ↦ by simp [v₀e], fun x ↦ by simp [v₀e, foldEvenPeriodic_add_two_mul]⟩
  have hF₁c : ContinuousOn (fun p : ℝ × ℝ ↦ F₁t (u p.1 p.2) (v p.1 p.2)) (Set.univ ×ˢ Ici 0) :=
    hF_cont.1.comp_continuousOn (hu_cont.prodMk hv_cont)
  have hF₂c : ContinuousOn (fun p : ℝ × ℝ ↦ F₂t (u p.1 p.2) (v p.1 p.2)) (Set.univ ×ˢ Ici 0) :=
    hF_cont.2.comp_continuousOn (hu_cont.prodMk hv_cont)
  have hc21_cl : ∀ t > 0, ContDiff ℝ 2 (fun y ↦ u y t) ∧ ContDiff ℝ 2 (fun y ↦ v y t) ∧
      (∀ x, HasDerivAt (u x) (d₁ * deriv (deriv (fun y ↦ u y t)) x + F₁t (u x t) (v x t)) t) ∧
      (∀ x, HasDerivAt (v x) (d₂ * deriv (deriv (fun y ↦ v y t)) x + F₂t (u x t) (v x t)) t) := by
    intro t ht; let a := t / 2; have ha : 0 < a := half_pos ht; let T_end := 2 * t
    obtain ⟨M_T, hM_T, hbd_T⟩ := hbd_all T_end (by positivity)
    obtain ⟨_, _, _, hlip⟩ := mild_uv_lip_on hd₁ hd₂ ha hM_T hB_F hK_F hu_cont hv_cont
      hF_cont hF_bd hF_lip hmild
    have hwu := (mild_c21_window hd₁ ha hM_T (T₀ := a) (T_end := T_end) (by linarith)
      (by dsimp [T_end, a]; linarith) hu_cont hF₁c (fun s hs x ↦ (hbd_T s hs x).1)
      (fun s _ x ↦ (hF_bd _ _).1) (fun t₀ s ht₀ hs y ↦ (hmild t₀ s ht₀ hs y).1)
      (fun s hs ↦ (hlip hbd_T s ⟨by linarith [hs.1], hs.2⟩).2.2.1)).2.2 t
      (by dsimp [a]; constructor <;> linarith)
    have hwv := (mild_c21_window hd₂ ha hM_T (T₀ := a) (T_end := T_end) (by linarith)
      (by dsimp [T_end, a]; linarith) hv_cont hF₂c (fun s hs x ↦ (hbd_T s hs x).2)
      (fun s _ x ↦ (hF_bd _ _).2) (fun t₀ s ht₀ hs y ↦ (hmild t₀ s ht₀ hs y).2)
      (fun s hs ↦ (hlip hbd_T s ⟨by linarith [hs.1], hs.2⟩).2.2.2)).2.2 t
      (by dsimp [a]; constructor <;> linarith)
    exact ⟨hwu.1, hwv.1, hwu.2.1, hwv.2.1⟩
  have hbc : ∀ t > 0,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Ici 0) 0 ∧ HasDerivWithinAt (fun y ↦ v y t) 0 (Iic L) L :=
    fun t ht ↦ by
      obtain ⟨hcdu, hcdv, _, _⟩ := hc21_cl t ht
      have hus := hu_sym t ht.le; have hvs := hv_sym t ht.le
      have du0 := deriv_eq_zero_of_even (hcdu.differentiable two_ne_zero 0) hus.1
      have duL := deriv_eq_zero_of_reflect_at (hcdu.differentiable two_ne_zero L)
        fun x ↦ by rw [show 2 * L - x = -x + 2 * L by ring, hus.2, hus.1]
      have dv0 := deriv_eq_zero_of_even (hcdv.differentiable two_ne_zero 0) hvs.1
      have dvL := deriv_eq_zero_of_reflect_at (hcdv.differentiable two_ne_zero L)
        fun x ↦ by rw [show 2 * L - x = -x + 2 * L by ring, hvs.2, hvs.1]
      exact ⟨by
          have h := (hcdu.differentiable two_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
          rwa [du0] at h,
        by
          have h := (hcdu.differentiable two_ne_zero L).hasDerivAt.hasDerivWithinAt (s := Iic L)
          rwa [duL] at h,
        by
          have h := (hcdv.differentiable two_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
          rwa [dv0] at h,
        by
          have h := (hcdv.differentiable two_ne_zero L).hasDerivAt.hasDerivWithinAt (s := Iic L)
          rwa [dvL] at h⟩
  have hbox : ∀ t ≥ 0, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂ := fun t ht x hx ↦
    ⟨scalar_box_invariance (g := fun y s z ↦ F₁t z (v y s)) hL hd₁ hK_F ht hu_cont
        (fun y hy ↦ by
          rw [(huv0 y).1]; simp only [u₀e, foldEvenPeriodic_of_mem_Icc hL hy]
          exact (hu₀_box y hy).1)
        (fun s hs ↦ (hc21_cl s hs).1) (fun s hs y ↦ (hc21_cl s hs).2.2.1 y)
        (fun s hs ↦ ⟨(hbc s hs).1, (hbc s hs).2.1⟩)
        (fun y s z hz ↦ by
          dsimp only [F₁t]; rw [max_eq_left (min_le_of_right_le hz.le)]
          exact hF₁_0 _ ⟨le_max_left _ _, max_le hM₂ (min_le_left _ _)⟩)
        (fun y s z hz ↦ by
          dsimp only [F₁t]; rw [min_eq_left hz.le, max_eq_right hM₁]
          exact hF₁_M _ ⟨le_max_left _ _, max_le hM₂ (min_le_left _ _)⟩) x hx,
     scalar_box_invariance (g := fun y s z ↦ F₂t (u y s) z) hL hd₂ hK_F ht hv_cont
        (fun y hy ↦ by
          rw [(huv0 y).2]; simp only [v₀e, foldEvenPeriodic_of_mem_Icc hL hy]
          exact (hu₀_box y hy).2)
        (fun s hs ↦ (hc21_cl s hs).2.1) (fun s hs y ↦ (hc21_cl s hs).2.2.2 y)
        (fun s hs ↦ ⟨(hbc s hs).2.2.1, (hbc s hs).2.2.2⟩)
        (fun y s z hz ↦ by
          dsimp only [F₂t]; rw [max_eq_left (min_le_of_right_le hz.le)]
          exact hF₂_0 _ ⟨le_max_left _ _, max_le hM₁ (min_le_left _ _)⟩)
        (fun y s z hz ↦ by
          dsimp only [F₂t]; rw [min_eq_left hz.le, max_eq_right hM₂]
          exact hF₂_M _ ⟨le_max_left _ _, max_le hM₁ (min_le_left _ _)⟩) x hx⟩
  have hbox_global : ∀ t ≥ 0, ∀ x, |u x t| ≤ M₀ ∧ |v x t| ≤ M₀ := fun t ht x ↦ by
    have hb := hbox t ht (foldEvenPeriodic L x)
      ⟨foldEvenPeriodic_nonneg L x, foldEvenPeriodic_le hL x⟩
    have hfu := eq_comp_foldEvenPeriodic_of_even_periodic hL (h := fun y ↦ u y t)
      (hu_sym t ht).1 (hu_sym t ht).2 x
    have hfv := eq_comp_foldEvenPeriodic_of_even_periodic hL (h := fun y ↦ v y t)
      (hv_sym t ht).1 (hv_sym t ht).2 x
    rw [hfu, hfv]
    exact ⟨by rw [abs_of_nonneg hb.1.1]; exact hb.1.2.trans (le_max_left _ _),
      by rw [abs_of_nonneg hb.2.1]; exact hb.2.2.trans (le_max_right _ _)⟩
  have hFt_eq : ∀ t ≥ 0, ∀ x ∈ Icc 0 L,
      F₁t (u x t) (v x t) = F₁ (u x t) (v x t) ∧ F₂t (u x t) (v x t) = F₂ (u x t) (v x t) :=
    fun t ht x hx ↦ by
      have hb := hbox t ht x hx
      simp [F₁t, F₂t, min_eq_right hb.1.2, max_eq_right hb.1.1, min_eq_right hb.2.2,
        max_eq_right hb.2.1]
  have hunif_a : ∀ a > 0, ∃ B_a C_a : ℝ, 0 < B_a ∧ 0 ≤ C_a ∧
      (∀ t ≥ a, ∀ x, |u x t| ≤ B_a ∧ |deriv (fun y ↦ u y t) x| ≤ B_a ∧
        |deriv (deriv (fun y ↦ u y t)) x| ≤ B_a ∧ |deriv (u x) t| ≤ B_a ∧
        |v x t| ≤ B_a ∧ |deriv (fun y ↦ v y t) x| ≤ B_a ∧
        |deriv (deriv (fun y ↦ v y t)) x| ≤ B_a ∧ |deriv (v x) t| ≤ B_a) ∧
      (∀ s t, a ≤ s → s ≤ t → t - s ≤ a / 2 → ∀ x,
        |u x t - u x s| ≤ C_a * (t - s) ∧
        |deriv (deriv (fun y ↦ u y t)) x - deriv (deriv (fun y ↦ u y s)) x| ≤
          C_a * ((t - s) + √(t - s)) ∧
        |v x t - v x s| ≤ C_a * (t - s) ∧
        |deriv (deriv (fun y ↦ v y t)) x - deriv (deriv (fun y ↦ v y s)) x| ≤
          C_a * ((t - s) + √(t - s))) := by
    intro a ha
    obtain ⟨L_u, L_v, H_f, hlip_all⟩ := mild_uv_lip_on hd₁ hd₂ ha hM₀ hB_F hK_F hu_cont
      hv_cont hF_cont hF_bd hF_lip hmild
    have hlip : ∀ s ≥ a / 2,
        LipschitzWith L_u (fun y ↦ u y s) ∧ LipschitzWith L_v (fun y ↦ v y s) ∧
        LipschitzWith H_f (fun y ↦ F₁t (u y s) (v y s)) ∧
        LipschitzWith H_f (fun y ↦ F₂t (u y s) (v y s)) := fun s hs ↦
      hlip_all (fun t ht ↦ hbox_global t ht.1) s ⟨hs, le_rfl⟩
    obtain ⟨_, Bu, Cu, hBu0, hCu0, hbu_all, hcu_all⟩ := mild_component_c21_uniform hd₁ ha hM₀
      hu_cont hF₁c (fun t ht y ↦ (hbox_global t ht y).1) (fun _ _ _ ↦ (hF_bd _ _).1)
      (fun t₀ t ht₀ ht₀t y ↦ (hmild t₀ t ht₀ ht₀t y).1) (fun s hs ↦ (hlip s hs).1)
      (fun s hs ↦ (hlip s hs).2.2.1)
    obtain ⟨_, Bv, Cv, hBv0, hCv0, hbv_all, hcv_all⟩ := mild_component_c21_uniform hd₂ ha hM₀
      hv_cont hF₂c (fun t ht y ↦ (hbox_global t ht y).2) (fun _ _ _ ↦ (hF_bd _ _).2)
      (fun t₀ t ht₀ ht₀t y ↦ (hmild t₀ t ht₀ ht₀t y).2) (fun s hs ↦ (hlip s hs).2.1)
      (fun s hs ↦ (hlip s hs).2.2.2)
    refine ⟨max Bu Bv, max Cu Cv, lt_of_lt_of_le hBu0 (le_max_left _ _),
      le_trans hCu0 (le_max_left _ _), fun t ht x ↦ ?_, fun s t has hst hts x ↦ ?_⟩
    · have hu := hbu_all t ht x; have hv := hbv_all t ht x
      exact ⟨hu.1.trans (le_max_left _ _), hu.2.1.trans (le_max_left _ _),
        hu.2.2.1.trans (le_max_left _ _), hu.2.2.2.trans (le_max_left _ _),
        hv.1.trans (le_max_right _ _), hv.2.1.trans (le_max_right _ _),
        hv.2.2.1.trans (le_max_right _ _), hv.2.2.2.trans (le_max_right _ _)⟩
    · have hu := hcu_all s t has hst hts x; have hv := hcv_all s t has hst hts x
      exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)),
        hu.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hv.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hst)),
        hv.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hcont_dt_u := continuousOn_deriv_t_of_holder_xx (L := L) hd₁.le hF₁c
    (fun t ht ↦ (hc21_cl t ht).1) (fun t ht x ↦ (hc21_cl t ht).2.2.1 x) (fun a ha ↦ by
      obtain ⟨_, C_a, _, hC_a, _, huc⟩ := hunif_a a ha
      exact ⟨C_a, hC_a, fun s t has hst hts x ↦ (huc s t has hst hts x).2.1⟩)
  have hcont_dt_v := continuousOn_deriv_t_of_holder_xx (L := L) hd₂.le hF₂c
    (fun t ht ↦ (hc21_cl t ht).2.1) (fun t ht x ↦ (hc21_cl t ht).2.2.2 x) (fun a ha ↦ by
      obtain ⟨_, C_a, _, hC_a, _, huc⟩ := hunif_a a ha
      exact ⟨C_a, hC_a, fun s t has hst hts x ↦ (huc s t has hst hts x).2.2.2⟩)
  obtain ⟨B₁, C₁, hB₁_pos, hC₁_nn, hB₁_bd, hC₁_uc⟩ := hunif_a 1 one_pos
  have hpde_Icc : ∀ t > 0, ∀ x ∈ Icc 0 L,
      HasDerivAt (u x) (d₁ * deriv (deriv (fun y ↦ u y t)) x + F₁ (u x t) (v x t)) t ∧
      HasDerivAt (v x) (d₂ * deriv (deriv (fun y ↦ v y t)) x + F₂ (u x t) (v x t)) t := by
    intro t ht x hx
    have hu_d := (hc21_cl t ht).2.2.1 x; have hv_d := (hc21_cl t ht).2.2.2 x
    have hft := hFt_eq t ht.le x hx
    rw [hft.1] at hu_d; rw [hft.2] at hv_d; exact ⟨hu_d, hv_d⟩
  have hpos_all : ((∃ y₀ ∈ Icc 0 L, 0 < u₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < u x t) ∧
      ((∃ y₀ ∈ Icc 0 L, 0 < v₀ y₀) → ∀ t > 0, ∀ x ∈ Icc 0 L, 0 < v x t) := by
    have hda : ∀ {w : ℝ → ℝ}, ContDiff ℝ 2 w → ∀ x, DifferentiableAt ℝ (deriv w) x := fun hw x ↦ by
      have hfd := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
        ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x))
      simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using hfd
    have hp := fun T (hT : 0 ≤ T) ↦ coupled_neumann_reaction_diffusion_positivity hL hd₁ hd₂
      hM₁ hM₂ hT hU hsub hF₁ hF₂ hF₁_0 hF₂_0
      (hu_cont.mono (Set.prod_mono (subset_univ _) Icc_subset_Ici_self))
      (hv_cont.mono (Set.prod_mono (subset_univ _) Icc_subset_Ici_self))
      (fun t ht x hx ↦ hbox t ht.1 x hx)
      (fun t ht x hx ↦ ⟨(hc21_cl t ht.1).1.differentiable two_ne_zero x,
        hda (hc21_cl t ht.1).1 x, ((hpde_Icc t ht.1 x ⟨hx.1.le, hx.2.le⟩).1).differentiableAt,
        by rw [((hpde_Icc t ht.1 x ⟨hx.1.le, hx.2.le⟩).1).deriv]; ring,
        (hc21_cl t ht.1).2.1.differentiable two_ne_zero x, hda (hc21_cl t ht.1).2.1 x,
        ((hpde_Icc t ht.1 x ⟨hx.1.le, hx.2.le⟩).2).differentiableAt,
        by rw [((hpde_Icc t ht.1 x ⟨hx.1.le, hx.2.le⟩).2).deriv]; ring⟩)
      (fun t ht ↦ hbc t ht.1)
    exact ⟨fun ⟨y₀, hy₀, hy₀_pos⟩ t ht x hx ↦ (hp t ht.le).1 ⟨y₀, hy₀, by
        rw [(huv0 y₀).1]; simpa [u₀e, foldEvenPeriodic_of_mem_Icc hL hy₀]⟩ t ⟨ht, le_rfl⟩ x hx,
      fun ⟨y₀, hy₀, hy₀_pos⟩ t ht x hx ↦ (hp t ht.le).2 ⟨y₀, hy₀, by
        rw [(huv0 y₀).2]; simpa [v₀e, foldEvenPeriodic_of_mem_Icc hL hy₀]⟩ t ⟨ht, le_rfl⟩ x hx⟩
  refine ⟨u, v, hu_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl),
    hv_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl),
    fun x hx ↦ ⟨by rw [(huv0 x).1]; simp [u₀e, foldEvenPeriodic_of_mem_Icc hL hx],
      by rw [(huv0 x).2]; simp [v₀e, foldEvenPeriodic_of_mem_Icc hL hx]⟩,
    hbox, fun t ht ↦ ⟨(hc21_cl t ht).1, (hc21_cl t ht).2.1⟩, hpde_Icc, hbc,
    hcont_dt_u, hcont_dt_v, ⟨B₁, hB₁_pos, fun t ht x _ ↦ hB₁_bd t ht x,
      uniform_time_cont_of_holder hd₁ hd₂ hK_F hC₁_nn hpde_Icc (fun s hs t ht x hx ↦ by
        rw [← (hFt_eq s (by linarith) x hx).1, ← (hFt_eq t (by linarith) x hx).1,
          ← (hFt_eq s (by linarith) x hx).2, ← (hFt_eq t (by linarith) x hx).2]
        exact hF_lip _ _ _ _) hC₁_uc⟩,
    hpos_all.1, hpos_all.2⟩

/-- Sharpness counterexample: dropping the upper barrier `F₁(M₁, v) ≤ 0` allows a classical 1D
Neumann solution `(u(x, t), v(x, t)) = (e^t, 0)` of `u_t - u_{xx} = u`, `v_t - v_{xx} = 0` with
initial data in `[0, 1] × [0, 1]` to escape `[0, 1] × [0, 1]` at every `t > 0`. -/
theorem coupled_neumann_escape_without_barrier_counterexample :
    ∃ u v : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 1 ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc 0 1 ×ˢ Ici 0) ∧
      (∀ x ∈ Icc 0 1, u x 0 ∈ Icc 0 1 ∧ v x 0 ∈ Icc 0 1) ∧
      (∀ t > 0, ∀ x ∈ Icc 0 1,
        HasDerivAt (u x) (deriv (deriv (fun y ↦ u y t)) x + u x t) t ∧
        HasDerivAt (v x) (deriv (deriv (fun y ↦ v y t)) x + 0) t) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ u y t) 0 (Iic 1) 1 ∧
        HasDerivWithinAt (fun y ↦ v y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ v y t) 0 (Iic 1) 1) ∧
      ∀ t > 0, ∀ x ∈ Icc 0 1, ¬ (u x t ≤ 1) := by
  refine ⟨fun _ t ↦ Real.exp t, fun _ _ ↦ 0,
    (Real.continuous_exp.comp continuous_snd).continuousOn, continuousOn_const,
    fun _ _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    fun t _ x _ ↦ ⟨by simpa using Real.hasDerivAt_exp t, by simpa using hasDerivAt_const t (0 : ℝ)⟩,
    fun t _ ↦ ⟨hasDerivWithinAt_const 0 (Ici 0) (Real.exp t),
      hasDerivWithinAt_const 1 (Iic 1) (Real.exp t),
      hasDerivWithinAt_const 0 (Ici 0) 0, hasDerivWithinAt_const 1 (Iic 1) 0⟩,
    fun t ht _ _ ↦ not_le.mpr (Real.one_lt_exp_iff.mpr ht)⟩

end CoupledExistence

end PDE

end
