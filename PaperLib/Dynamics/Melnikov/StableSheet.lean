module

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Dynamics.Melnikov.FiniteShooting
import PaperLib.Dynamics.Melnikov.SaddleDecay
import PaperLib.Dynamics.Melnikov.StableTail
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Primary Perturbed Stable Sheet and Transverse Poincaré Matching

This module matches the Bielecki-weighted finite-time shooting family on `[0, T]` from
`PaperLib.Dynamics.Melnikov.FiniteShooting` with the anchor-centered Lyapunov–Perron stable
tail family on `[T, +∞)` from `PaperLib.Dynamics.Melnikov.StableTail` at a fixed horizon
`T > 0`:
1. Hamiltonian conservation along unperturbed shooting trajectories on `[0, T]` and unperturbed
   stable tails on `[0, +∞)` establishes nonvanishing unperturbed transverse derivative `a_0 ≠ 0`
   without Wronskians,
2. One-dimensional Banach contraction on `ℝ` via interval clamping and scalar implicit
   differentiation produce the primary stable crossing offset `d_s ε t₀` with `O(ε)` value and
   `t₀`-derivative bounds,
3. Gluing at `t₀ + T` yields `Dynamics.IsPrimaryStableCrossing` together with quantitative `O(ε)`
   trajectory and variational `t₀`-derivative bounds on `[0, T]` and `[T, +∞)` for the sharp
   `O(ε²)` half-Melnikov energy expansion.

## Main declarations

* `Dynamics.exists_primary_stable_sheet`: existence, `IsPrimaryStableCrossing`, `O(ε)` offset and
  `t₀`-derivative bounds, and quantitative finite-time and tail trajectory/variational bounds for
  a perturbed saddle anchor family `γ_ε`.

## References

* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal BoundedContinuousFunction

namespace Dynamics

private lemma abs_clamp_sub_le {δ : ℝ} (_hδ : 0 ≤ δ) (x y : ℝ) :
    |max (-δ) (min δ x) - max (-δ) (min δ y)| ≤ |x - y| := by
  have hmin : LipschitzWith 1 (fun u : ℝ ↦ min δ u) :=
    LipschitzWith.const_min LipschitzWith.id δ
  have hmax : LipschitzWith 1 (fun u : ℝ ↦ max (-δ) (min δ u)) :=
    LipschitzWith.const_max hmin (-δ)
  have hd := hmax.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
  exact hd

private lemma exists_scalar_newton_root
    {a_0 K_dΦ K_t0 K_0 δ_d ε_s : ℝ} (ha₀_ne : a_0 ≠ 0)
    (hKdΦ_pos : 0 < K_dΦ) (hKt0_pos : 0 < K_t0) (hK0_pos : 0 < K_0)
    (hδ_d_pos : 0 < δ_d) (hδ_kd : δ_d ≤ |a_0| / (4 * K_dΦ))
    (hε_kd_lim : ε_s ≤ |a_0| / (4 * K_dΦ)) (hε_k0_lim : ε_s ≤ δ_d * |a_0| / (2 * K_0))
    {Φ_m : ℝ → ℝ → ℝ → ℝ}
    (hΦ_diff : ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ, ∀ d ∈ Icc (-δ_d) δ_d,
      ∃ a_t a_d : ℝ,
        HasFDerivAt (fun p : ℝ × ℝ ↦ Φ_m ε p.1 p.2)
          (a_t • ContinuousLinearMap.fst ℝ ℝ ℝ + a_d • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, d) ∧
        |a_d - a_0| ≤ K_dΦ * (|d| + ε) ∧
        |a_t| ≤ K_t0 * ε)
    (hΦ0_bd : ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ, |Φ_m ε t₀ 0| ≤ K_0 * ε) :
    ∃ d_s : ℝ → ℝ → ℝ, ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ,
      d_s ε t₀ ∈ Icc (-δ_d) δ_d ∧
      Φ_m ε t₀ (d_s ε t₀) = 0 ∧
      |d_s ε t₀| ≤ (2 * K_0 / |a_0|) * ε ∧
      DifferentiableAt ℝ (d_s ε) t₀ ∧
      |deriv (d_s ε) t₀| ≤ (2 * K_t0 / |a_0|) * ε := by
  classical
  have ha₀_pos : 0 < |a_0| := abs_pos.2 ha₀_ne
  let clamp_d : ℝ → ℝ := fun d ↦ max (-δ_d) (min δ_d d)
  have hclamp_mem : ∀ d : ℝ, clamp_d d ∈ Icc (-δ_d) δ_d := fun d ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_id : ∀ d ∈ Icc (-δ_d) δ_d, clamp_d d = d := fun d hd ↦ by
    dsimp only [clamp_d]
    rw [min_eq_right hd.2, max_eq_right hd.1]
  let g_raw : ℝ → ℝ → ℝ → ℝ := fun ε t₀ d ↦ d - Φ_m ε t₀ d / a_0
  let g_glob : ℝ → ℝ → ℝ → ℝ := fun ε t₀ d ↦ g_raw ε t₀ (clamp_d d)
  have hg_con : ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ,
      ContractingWith (1 / 2 : ℝ≥0) (g_glob ε t₀) := by
    intro ε hε t₀
    have hg_lip_on : ∀ d₁ ∈ Icc (-δ_d) δ_d, ∀ d₂ ∈ Icc (-δ_d) δ_d,
        |g_raw ε t₀ d₁ - g_raw ε t₀ d₂| ≤ (1 / 2) * |d₁ - d₂| := by
      intro d₁ hd₁ d₂ hd₂
      have hmv := (convex_Icc (-δ_d) δ_d).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g_raw ε t₀) (C := 1 / 2)
        (f' := fun d ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (deriv (g_raw ε t₀) d))
        (fun d hd ↦ by
          obtain ⟨_, a_d, hΦ_d, _, _⟩ := hΦ_diff ε hε t₀ d hd
          have hp : HasDerivAt (fun x : ℝ ↦ (t₀, x)) (0, 1) d :=
            (hasDerivAt_const d t₀).prodMk (hasDerivAt_id d)
          have hd_phi : HasDerivAt (Φ_m ε t₀) a_d d := by
            simpa only [Function.comp_def, id_eq, add_apply, smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
              mul_one, zero_add] using hΦ_d.comp_hasDerivAt d hp
          have hd_g : HasDerivAt (g_raw ε t₀) (1 - a_d / a_0) d :=
            (hasDerivAt_id d).sub (hd_phi.div_const a_0)
          rw [hd_g.deriv]
          exact hd_g.hasFDerivAt.hasFDerivWithinAt)
        (fun d hd ↦ by
          obtain ⟨_, a_d, hΦ_d, had_bd, _⟩ := hΦ_diff ε hε t₀ d hd
          have hp : HasDerivAt (fun x : ℝ ↦ (t₀, x)) (0, 1) d :=
            (hasDerivAt_const d t₀).prodMk (hasDerivAt_id d)
          have hd_phi : HasDerivAt (Φ_m ε t₀) a_d d := by
            simpa only [Function.comp_def, id_eq, add_apply, smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
              mul_one, zero_add] using hΦ_d.comp_hasDerivAt d hp
          have hd_g : HasDerivAt (g_raw ε t₀) (1 - a_d / a_0) d :=
            (hasDerivAt_id d).sub (hd_phi.div_const a_0)
          rw [hd_g.deriv]
          have had_half : |a_d - a_0| ≤ |a_0| / 2 :=
            (had_bd.trans (mul_le_mul_of_nonneg_left
              (add_le_add ((abs_le.2 hd).trans hδ_kd) (hε.2.le.trans hε_kd_lim))
              hKdΦ_pos.le)).trans_eq (by
                field_simp [hKdΦ_pos.ne']
                ring)
          have h1a : |1 - a_d / a_0| ≤ 1 / 2 := by
            rw [show 1 - a_d / a_0 = -(a_d - a_0) / a_0 by
              field_simp [ha₀_ne]
              ring, abs_div, abs_neg]
            exact (div_le_div_of_nonneg_right had_half ha₀_pos.le).trans_eq
              (by field_simp [ha₀_pos.ne'])
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
            smul_eq_mul, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left h1a (abs_nonneg u)).trans_eq (mul_comm _ _))
        hd₂ hd₁
      simpa only [Real.norm_eq_abs] using hmv
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact (hg_lip_on _ (hclamp_mem d₁) _ (hclamp_mem d₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clamp_sub_le hδ_d_pos.le d₁ d₂) (by norm_num))
  let d_s : ℝ → ℝ → ℝ := fun ε t₀ ↦
    if hε : ε ∈ Ioo 0 ε_s then ContractingWith.fixedPoint _ (hg_con ε hε t₀) else 0
  refine ⟨d_s, fun ε hε ↦ ?_⟩
  have hds_eq : ∀ t₀ : ℝ, d_s ε t₀ = ContractingWith.fixedPoint _ (hg_con ε hε t₀) := fun t₀ ↦ by
    simp only [d_s, hε, ↓reduceDIte]
  have hg0_bd : ∀ t₀ : ℝ, |g_glob ε t₀ 0| ≤ (K_0 / |a_0|) * ε := by
    intro t₀
    dsimp only [g_glob, g_raw]
    rw [hclamp_id 0 ⟨by linarith, hδ_d_pos.le⟩, zero_sub, abs_neg, abs_div]
    exact (div_le_div_of_nonneg_right (hΦ0_bd ε hε t₀) ha₀_pos.le).trans_eq (by ring)
  have hds_in_zero : ∀ t₀ : ℝ, d_s ε t₀ ∈ Icc (-δ_d) δ_d ∧ Φ_m ε t₀ (d_s ε t₀) = 0 ∧
      |d_s ε t₀| ≤ (2 * K_0 / |a_0|) * ε := by
    intro t₀
    have hfix : g_glob ε t₀ (d_s ε t₀) = d_s ε t₀ := by
      rw [hds_eq t₀]
      exact (hg_con ε hε t₀).fixedPoint_isFixedPt
    have hstep : |g_glob ε t₀ (d_s ε t₀) - g_glob ε t₀ 0| ≤ (1 / 2) * |d_s ε t₀| := by
      simpa only [Real.dist_eq, sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (hg_con ε hε t₀).2.dist_le_mul (d_s ε t₀) 0
    have htri : |d_s ε t₀| ≤ |g_glob ε t₀ 0| + (1 / 2) * |d_s ε t₀| := by
      calc |d_s ε t₀| = |g_glob ε t₀ (d_s ε t₀)| := congrArg abs hfix.symm
        _ ≤ |g_glob ε t₀ 0| + |g_glob ε t₀ (d_s ε t₀) - g_glob ε t₀ 0| := by
            simpa only [Real.norm_eq_abs] using
              norm_le_insert' (g_glob ε t₀ (d_s ε t₀)) (g_glob ε t₀ 0)
        _ ≤ |g_glob ε t₀ 0| + (1 / 2) * |d_s ε t₀| := add_le_add le_rfl hstep
    have hbd_ε : |d_s ε t₀| ≤ (2 * K_0 / |a_0|) * ε :=
      (by linarith [hg0_bd t₀] : |d_s ε t₀| ≤ 2 * ((K_0 / |a_0|) * ε)).trans_eq (by ring)
    have hbd_δ : |d_s ε t₀| ≤ δ_d :=
      (hbd_ε.trans (mul_le_mul_of_nonneg_left (hε.2.le.trans hε_k0_lim)
        (div_nonneg (mul_nonneg zero_le_two hK0_pos.le) ha₀_pos.le))).trans_eq
        (by field_simp [ha₀_pos.ne', hK0_pos.ne'])
    have hmem : d_s ε t₀ ∈ Icc (-δ_d) δ_d := abs_le.1 hbd_δ
    dsimp only [g_glob, g_raw] at hfix
    rw [hclamp_id _ hmem] at hfix
    exact ⟨hmem, (div_eq_zero_iff.1 (by linarith : Φ_m ε t₀ (d_s ε t₀) / a_0 = 0)).resolve_right
      ha₀_ne, hbd_ε⟩
  intro t₀
  have hlip_t : ∀ τ : ℝ, |d_s ε τ - d_s ε t₀| ≤ (2 * K_t0 * ε / |a_0|) * |τ - t₀| := by
    intro τ
    have hd₀ := (hds_in_zero t₀).1
    have hmv_t := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun s : ℝ ↦ Φ_m ε s (d_s ε t₀)) (C := K_t0 * ε)
      (f' := fun s ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (deriv (fun r ↦ Φ_m ε r (d_s ε t₀)) s))
      (fun s _ ↦ by
        obtain ⟨a_t, _, hΦ_d, _, _⟩ := hΦ_diff ε hε s (d_s ε t₀) hd₀
        have hp : HasDerivAt (fun r : ℝ ↦ (r, d_s ε t₀)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s (d_s ε t₀))
        have hd_s : HasDerivAt (fun r : ℝ ↦ Φ_m ε r (d_s ε t₀)) a_t s := by
          simpa only [Function.comp_def, id_eq, add_apply, smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
            mul_zero, add_zero] using hΦ_d.comp_hasDerivAt s hp
        rw [hd_s.deriv]
        exact hd_s.hasFDerivAt.hasFDerivWithinAt)
      (fun s _ ↦ by
        obtain ⟨a_t, _, hΦ_d, _, hat_bd⟩ := hΦ_diff ε hε s (d_s ε t₀) hd₀
        have hp : HasDerivAt (fun r : ℝ ↦ (r, d_s ε t₀)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s (d_s ε t₀))
        have hd_s : HasDerivAt (fun r : ℝ ↦ Φ_m ε r (d_s ε t₀)) a_t s := by
          simpa only [Function.comp_def, id_eq, add_apply, smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
            mul_zero, add_zero] using hΦ_d.comp_hasDerivAt s hp
        rw [hd_s.deriv]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKt0_pos.le hε.1.le) fun u ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left hat_bd (abs_nonneg u)).trans_eq (mul_comm _ _))
      (mem_univ t₀) (mem_univ τ)
    simp only [Real.norm_eq_abs] at hmv_t
    have hfix_τ : g_glob ε τ (d_s ε τ) = d_s ε τ := by
      rw [hds_eq τ]
      exact (hg_con ε hε τ).fixedPoint_isFixedPt
    have hfix_0 : g_glob ε t₀ (d_s ε t₀) = d_s ε t₀ := by
      rw [hds_eq t₀]
      exact (hg_con ε hε t₀).fixedPoint_isFixedPt
    have hg_d : |g_glob ε τ (d_s ε τ) - g_glob ε τ (d_s ε t₀)| ≤
        (1 / 2) * |d_s ε τ - d_s ε t₀| := by
      simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (hg_con ε hε τ).2.dist_le_mul (d_s ε τ) (d_s ε t₀)
    have hg_t : |g_glob ε τ (d_s ε t₀) - g_glob ε t₀ (d_s ε t₀)| ≤
        (K_t0 * ε / |a_0|) * |τ - t₀| := by
      dsimp only [g_glob, g_raw]
      rw [hclamp_id _ hd₀, show d_s ε t₀ - Φ_m ε τ (d_s ε t₀) / a_0 -
        (d_s ε t₀ - Φ_m ε t₀ (d_s ε t₀) / a_0) =
        -(Φ_m ε τ (d_s ε t₀) - Φ_m ε t₀ (d_s ε t₀)) / a_0 by ring, abs_div, abs_neg]
      exact (div_le_div_of_nonneg_right hmv_t ha₀_pos.le).trans_eq (by ring)
    have htri : |d_s ε τ - d_s ε t₀| ≤
        (1 / 2) * |d_s ε τ - d_s ε t₀| + (K_t0 * ε / |a_0|) * |τ - t₀| := by
      calc |d_s ε τ - d_s ε t₀|
          = |g_glob ε τ (d_s ε τ) - g_glob ε t₀ (d_s ε t₀)| := by rw [hfix_τ, hfix_0]
        _ ≤ _ := (abs_sub_le _ _ _).trans (add_le_add hg_d hg_t)
    have h2_eq : 2 * ((K_t0 * ε / |a_0|) * |τ - t₀|) = (2 * K_t0 * ε / |a_0|) * |τ - t₀| := by
      ring
    linarith
  obtain ⟨a_t, a_d, hΦ_d, had_bd, hat_bd⟩ := hΦ_diff ε hε t₀ (d_s ε t₀) (hds_in_zero t₀).1
  have had_half : |a_d - a_0| ≤ |a_0| / 2 :=
    (had_bd.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((abs_le.2 (hds_in_zero t₀).1).trans hδ_kd) (hε.2.le.trans hε_kd_lim))
      hKdΦ_pos.le)).trans_eq (by
        field_simp [hKdΦ_pos.ne']
        ring)
  have had_ge : |a_0| / 2 ≤ |a_d| := by
    have h1 : |a_0| ≤ |a_d| + |a_d - a_0| :=
      (congrArg abs (by ring : a_0 = a_d + (a_0 - a_d))).trans_le
        ((abs_add_le _ _).trans_eq (by rw [abs_sub_comm]))
    linarith
  have had_ne : a_d ≠ 0 := abs_pos.1 (by linarith)
  have hL_nn : 0 ≤ 2 * K_t0 * ε / |a_0| :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hKt0_pos.le) hε.1.le) ha₀_pos.le
  have himp := hasDerivAt_implicit_scalar hL_nn had_ne
    (Eventually.of_forall fun τ ↦ ⟨(hds_in_zero τ).2.1, hlip_t τ⟩) hΦ_d
  refine ⟨(hds_in_zero t₀).1, (hds_in_zero t₀).2.1, (hds_in_zero t₀).2.2,
    himp.differentiableAt, ?_⟩
  rw [himp.deriv, abs_div, abs_neg]
  exact (div_le_div₀ (mul_nonneg hKt0_pos.le hε.1.le) hat_bd (half_pos ha₀_pos) had_ge).trans_eq
    (by field_simp [ha₀_pos.ne'])

private lemma isPrimaryStableCrossing_of_glued
    {X_H : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {n₀ : ℝ × ℝ}
    {γ φ w : ℝ → ℝ × ℝ} {r₀ C_hom B_tl α T ε t₀ d : ℝ}
    (_hr₀ : 0 < r₀) (_hChom : 0 < C_hom) (hBtl : 0 ≤ B_tl) (hα : 0 < α) (hT : 0 < T)
    (hhom_bd : ∀ s : ℝ, ‖u_h s - p₀‖ ≤ C_hom)
    (hu_T_r0 : ∀ σ ≥ 0, ‖u_h (T + σ) - p₀‖ ≤ r₀ / 4)
    (hγ_r0 : ∀ t : ℝ, ‖γ t - p₀‖ ≤ r₀ / 4)
    (hφ0 : φ 0 = u_h 0 + d • n₀)
    (hmatch : φ T = γ (T + t₀) + w 0)
    (hφ_r0 : ∀ s ∈ Icc 0 T, ‖φ s - u_h s‖ ≤ r₀)
    (hφ_ode : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt φ (X_H (φ s) + ε • g (s + t₀) (φ s)) (Icc 0 T) s)
    (hw_r0 : ∀ σ ≥ 0, ‖w σ‖ ≤ r₀ / 2)
    (hw_exp : ∀ σ ≥ 0, ‖w σ‖ ≤ B_tl * Real.exp (-α * σ))
    (hw_ode : ∀ σ ≥ 0,
      HasDerivWithinAt (fun σ' ↦ γ (T + t₀ + σ') + w σ')
        (X_H (γ (T + t₀ + σ) + w σ) + ε • g (T + t₀ + σ) (γ (T + t₀ + σ) + w σ))
        (Ici 0) σ) :
    IsPrimaryStableCrossing X_H g u_h n₀ γ r₀
      ((C_hom + 2 * r₀ + B_tl) * Real.exp (α * T) + 1) α ε t₀ d := by
  rw [isPrimaryStableCrossing_iff]
  let ψ : ℝ → ℝ × ℝ := fun t ↦
    if t ≤ t₀ + T then φ (t - t₀) else γ t + w (t - (t₀ + T))
  have hψ_left : ∀ t ≤ t₀ + T, ψ t = φ (t - t₀) := fun t ht ↦ by simp only [ψ, ht, ↓reduceIte]
  have hψ_right : ∀ t ≥ t₀ + T, ψ t = γ t + w (t - (t₀ + T)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp only [ψ, le_rfl, ↓reduceIte, add_sub_cancel_left, sub_self, hmatch, add_comm T t₀]
    · simp only [ψ, not_le.2 hgt, ↓reduceIte]
  refine ⟨ψ, fun t ht ↦ ?_, by rw [hψ_left t₀ (by linarith), sub_self, hφ0],
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hleft_icc : ∀ s ∈ Icc t₀ (t₀ + T),
        HasDerivWithinAt ψ (X_H (ψ s) + ε • g s (ψ s)) (Icc t₀ (t₀ + T)) s := by
      intro s hs
      have h_eq_sh : EqOn ψ (fun r ↦ φ (r - t₀)) (Icc t₀ (t₀ + T)) := fun r hr ↦ hψ_left r hr.2
      have hsub_maps : MapsTo (fun r : ℝ ↦ r - t₀) (Icc t₀ (t₀ + T)) (Icc 0 T) :=
        fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hd_sub := ((hφ_ode (s - t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩).scomp s
        ((hasDerivAt_id s).sub_const t₀).hasDerivWithinAt hsub_maps).congr h_eq_sh (h_eq_sh hs)
      exact hd_sub.congr_deriv (by simp only [one_smul, sub_add_cancel, ← h_eq_sh hs])
    have hright_ici : ∀ s ∈ Ici (t₀ + T),
        HasDerivWithinAt ψ (X_H (ψ s) + ε • g s (ψ s)) (Ici (t₀ + T)) s := by
      intro s hs
      have h_eq_tl : EqOn ψ
          ((fun σ' ↦ γ (T + t₀ + σ') + w σ') ∘ fun r ↦ r - (t₀ + T)) (Ici (t₀ + T)) :=
        fun r hr ↦ by
          dsimp only [Function.comp_def]
          rw [hψ_right r hr, show T + t₀ + (r - (t₀ + T)) = r by ring]
      have htl_maps : MapsTo (fun r : ℝ ↦ r - (t₀ + T)) (Ici (t₀ + T)) (Ici 0) :=
        fun _ hr ↦ sub_nonneg.2 hr
      have hd_tl := ((hw_ode (s - (t₀ + T)) (sub_nonneg.2 hs)).scomp s
        ((hasDerivAt_id' s).sub_const (t₀ + T)).hasDerivWithinAt htl_maps).congr
        h_eq_tl (h_eq_tl hs)
      exact hd_tl.congr_deriv
        (by rw [one_smul, hψ_right s hs, show T + t₀ + (s - (t₀ + T)) = s by ring])
    rcases lt_trichotomy t (t₀ + T) with hlt | rfl | hgt
    · exact (hleft_icc t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Iio (t₀ + T), isOpen_Iio, hlt, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)
    · have hd_iic := (hleft_icc (t₀ + T) ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin
        (s := Iic (t₀ + T)) (mem_nhdsWithin.2 ⟨Ioi t₀, isOpen_Ioi, mem_Ioi.2 (by linarith [hT]),
          fun _ hs ↦ ⟨(mem_Ioi.1 hs.1).le, hs.2⟩⟩)
      have hd_u := hd_iic.union (hright_ici (t₀ + T) le_rfl)
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hd_u
      exact hd_u.hasDerivWithinAt
    · exact ((hright_ici t hgt.le).hasDerivAt (Ici_mem_nhds hgt)).hasDerivWithinAt
  · have ht0 : t₀ ≤ t := ht
    rcases le_or_gt t (t₀ + T) with hle | hgt
    · rw [hψ_left t hle]
      exact hφ_r0 (t - t₀) ⟨by linarith, by linarith⟩
    · rw [hψ_right t hgt.le, show γ t + w (t - (t₀ + T)) - u_h (t - t₀) =
        (γ t - p₀) + w (t - (t₀ + T)) - (u_h (t - t₀) - p₀) by abel]
      have hσ_nn : 0 ≤ t - (t₀ + T) := by linarith
      have hu_r0 : ‖u_h (t - t₀) - p₀‖ ≤ r₀ / 4 := by
        rw [show t - t₀ = T + (t - (t₀ + T)) by ring]
        exact hu_T_r0 (t - (t₀ + T)) hσ_nn
      calc ‖(γ t - p₀) + w (t - (t₀ + T)) - (u_h (t - t₀) - p₀)‖
          ≤ ‖γ t - p₀‖ + ‖w (t - (t₀ + T))‖ + ‖u_h (t - t₀) - p₀‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ r₀ / 4 + r₀ / 2 + r₀ / 4 :=
            add_le_add (add_le_add (hγ_r0 t) (hw_r0 _ hσ_nn)) hu_r0
        _ = r₀ := by ring
  · have ht0 : t₀ ≤ t := ht
    rcases le_or_gt t (t₀ + T) with hle | hgt
    · rw [hψ_left t hle]
      have hsum : ‖φ (t - t₀) - γ t‖ ≤ C_hom + 2 * r₀ := by
        rw [show φ (t - t₀) - γ t =
          (φ (t - t₀) - u_h (t - t₀)) + (u_h (t - t₀) - p₀) - (γ t - p₀) by abel]
        calc ‖(φ (t - t₀) - u_h (t - t₀)) + (u_h (t - t₀) - p₀) - (γ t - p₀)‖
            ≤ ‖φ (t - t₀) - u_h (t - t₀)‖ + ‖u_h (t - t₀) - p₀‖ + ‖γ t - p₀‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ r₀ + C_hom + r₀ :=
              add_le_add (add_le_add (hφ_r0 _ ⟨by linarith, by linarith⟩) (hhom_bd _))
                ((hγ_r0 t).trans (by linarith [_hr₀]))
          _ = C_hom + 2 * r₀ := by ring
      have hexp_ge : 1 ≤ Real.exp (α * T) * Real.exp (-α * (t - t₀)) := by
        rw [← Real.exp_add, show α * T + -α * (t - t₀) = α * (T - (t - t₀)) by ring]
        exact Real.one_le_exp (mul_nonneg hα.le (by linarith))
      calc ‖φ (t - t₀) - γ t‖
          ≤ (C_hom + 2 * r₀) * (Real.exp (α * T) * Real.exp (-α * (t - t₀))) :=
            hsum.trans (le_mul_of_one_le_right (by positivity) hexp_ge)
        _ ≤ ((C_hom + 2 * r₀ + B_tl) * Real.exp (α * T) + 1) * Real.exp (-α * (t - t₀)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hextr : 0 ≤ B_tl * Real.exp (α * T) := mul_nonneg hBtl (Real.exp_pos _).le
            linarith
    · rw [hψ_right t hgt.le, add_sub_cancel_left]
      calc ‖w (t - (t₀ + T))‖
          ≤ B_tl * Real.exp (-α * (t - (t₀ + T))) := hw_exp _ (by linarith)
        _ = (B_tl * Real.exp (α * T)) * Real.exp (-α * (t - t₀)) := by
            rw [show -α * (t - (t₀ + T)) = α * T + -α * (t - t₀) by ring, Real.exp_add]
            ring
        _ ≤ ((C_hom + 2 * r₀ + B_tl) * Real.exp (α * T) + 1) * Real.exp (-α * (t - t₀)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hextr : 0 ≤ (C_hom + 2 * r₀) * Real.exp (α * T) :=
              mul_nonneg (by positivity) (Real.exp_pos _).le
            linarith

/-- Existence of the primary perturbed stable crossing function `d_s ε t₀` together with
`IsPrimaryStableCrossing`, `O(ε)` value and `t₀`-derivative bounds on `d_s ε`, and quantitative
`O(ε)` trajectory and `t₀`-variational bounds on `[0, T]` and `[T, +∞)`. -/
theorem exists_primary_stable_sheet
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h)
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε_anchor r₀ C_γ : ℝ} (hε_anchor : 0 < ε_anchor) (hr₀ : 0 < r₀)
    (hCγ : 0 < C_γ) {γ_ε : ℝ → ℝ → ℝ × ℝ}
    (hγ_sol : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      HasDerivAt (γ_ε ε)
        (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε t) + ε • g t (γ_ε ε t)) t)
    (hγ_bd : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ C_γ * ε)
    (hγ_d1 : ∀ ε ∈ Ioo 0 ε_anchor, ∀ t : ℝ,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε t) + ε • g t (γ_ε ε t)‖ ≤
        C_γ * ε)
    (hγ_d2 : ∀ ε ∈ Ioo 0 ε_anchor, ∃ γ₂ : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ_ε ε s) +
          ε • g s (γ_ε ε s))
        (γ₂ t) t) ∧
      (∀ t : ℝ, ‖γ₂ t‖ ≤ C_γ * ε)) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let n₀ := normalCrossSectionDir X_H u_h
    ∃ ε_s > 0, ∃ C_s > 0, ∃ C_dec > 0, ∃ α > 0, ∃ T > 0,
      ∃ (d_s : ℝ → ℝ → ℝ) (φ_s w_s : ℝ → ℝ → ℝ → ℝ × ℝ),
        ε_s ≤ ε_anchor ∧
        ∀ ε ∈ Ioo 0 ε_s,
          (∀ t₀ : ℝ, IsPrimaryStableCrossing X_H g u_h n₀ (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
          (∀ t₀ : ℝ, |d_s ε t₀| ≤ C_s * ε ∧ ‖(d_s ε t₀) • n₀‖ ≤ δ₀ / 2 ∧
            DifferentiableAt ℝ (d_s ε) t₀ ∧ |deriv (d_s ε) t₀| ≤ C_s * ε) ∧
          (∀ τ : ℝ, φ_s ε τ 0 = u_h 0 + (d_s ε τ) • n₀ ∧
            φ_s ε τ T = γ_ε ε (T + τ) + w_s ε τ 0 ∧
            (∀ s ∈ Icc 0 T, ‖φ_s ε τ s - u_h s‖ ≤ C_s * ε ∧ ‖φ_s ε τ s - u_h s‖ ≤ δ₀ / 2) ∧
            (∀ s ∈ Icc 0 T, HasDerivWithinAt (φ_s ε τ)
              (X_H (φ_s ε τ s) + ε • g (s + τ) (φ_s ε τ s)) (Icc 0 T) s)) ∧
          (∃ v_sh : ℝ → ℝ → ℝ × ℝ,
            (∀ τ : ℝ, Continuous (v_sh τ)) ∧
            (∀ τ : ℝ, ∀ s ∈ Icc 0 T, HasDerivAt (fun τ' ↦ φ_s ε τ' s) (v_sh τ s) τ) ∧
            (∀ τ : ℝ, ∀ s ∈ Icc 0 T, ‖v_sh τ s‖ ≤ C_s * ε)) ∧
          (∀ τ : ℝ, ∀ σ ≥ 0,
            ‖w_s ε τ σ‖ ≤ C_s * Real.exp (-α * σ) ∧
            ‖w_s ε τ σ‖ ≤ δ₀ / 4 ∧
            ‖w_s ε τ σ - (u_h (T + σ) - p₀)‖ ≤ C_s * ε * Real.exp (-α * σ) ∧
            ‖u_h (T + σ) - p₀‖ ≤ C_s * Real.exp (-α * σ) ∧
            ‖u_h (T + σ) - p₀‖ ≤ δ₀ / 4 ∧
            HasDerivWithinAt (fun σ' ↦ γ_ε ε (T + τ + σ') + w_s ε τ σ')
              (X_H (γ_ε ε (T + τ + σ) + w_s ε τ σ) +
                ε • g (T + τ + σ) (γ_ε ε (T + τ + σ) + w_s ε τ σ))
              (Ici 0) σ) ∧
          (∃ v_tail : ℝ → ℝ → ℝ × ℝ,
            (∀ τ : ℝ, Continuous (v_tail τ)) ∧
            (∀ τ : ℝ, ∀ σ ≥ 0, HasDerivAt (fun τ' ↦ w_s ε τ' σ) (v_tail τ σ) τ) ∧
            (∀ τ : ℝ, ∀ σ ≥ 0, ‖v_tail τ σ‖ ≤ C_s * ε * Real.exp (-α * σ))) := by
  intro X_H n₀
  obtain ⟨hX_p₀, _, e, lam₁, lam₂, hlam₁, hlam₂, hconj⟩ :=
    (isPlanarHyperbolicSaddle_iff _ _).1 hsaddle
  let α₀ : ℝ := min (-lam₁) lam₂
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  let α : ℝ := α₀ / 2
  have hα_pos : 0 < α := half_pos hα₀_pos
  have hp₀_V : p₀ ∈ V := hUV (subset_closure (hp₀_mem (mem_closedBall_self hδ₀.le)))
  have hu_V : ∀ t : ℝ, u_h t ∈ V :=
    fun t ↦ hUV (subset_closure (hu_mem t (mem_closedBall_self hδ₀.le)))
  have hH_diff : ∀ x ∈ V, DifferentiableAt ℝ H x := fun x hx ↦
    (hH.differentiableOn (by norm_num) x hx).differentiableAt (hV_open.mem_nhds hx)
  obtain ⟨_, _, C_hom, hChom_pos, hhom_dec⟩ :=
    exists_homoclinic_decay_and_energy hU_bdd hV_open hUV hH hδ₀ hp₀_mem hu_mem
      hX_p₀ hlam₁ hlam₂ hconj hhom
  obtain ⟨ε_tail, hε_tail, r_loc, hr_loc, r_ξ, hr_ξ, C_tail, hC_tail, z_tail,
      hw_rloc, hr_ξ_le, hz_unpert, hz_main⟩ :=
    exists_anchorCentered_stable_tail hU_bdd hV_open hUV hH hδ₀ hp₀_mem
      hX_p₀ hlam₁ hlam₂ hconj hg_smooth hMg hg_d1 hg_d2 hCγ
  let Ne_n : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let Nes_n : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  have hNe_nn : 0 ≤ Ne_n := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_n := norm_nonneg _
  have hNe1_pos : 0 < Ne_n + 1 := add_pos_of_nonneg_of_pos hNe_nn zero_lt_one
  have hNes1_pos : 0 < Nes_n + 1 := add_pos_of_nonneg_of_pos hNes_nn zero_lt_one
  let r_ξ1 : ℝ := min r_ξ (min (r₀ / (4 * (Ne_n + 1))) (δ₀ / (8 * (Ne_n + 1))))
  have hr_ξ1_pos : 0 < r_ξ1 :=
    lt_min hr_ξ (lt_min (div_pos hr₀ (mul_pos (by norm_num) hNe1_pos))
      (div_pos hδ₀ (mul_pos (by norm_num) hNe1_pos)))
  have hr_ξ1_le : r_ξ1 ≤ r_ξ := min_le_left _ _
  let r_T : ℝ := min (r₀ / 4) (min (δ₀ / 4) (r_ξ1 / (2 * (Nes_n + 1))))
  have hr_T_pos : 0 < r_T :=
    lt_min (div_pos hr₀ (by norm_num))
      (lt_min (div_pos hδ₀ (by norm_num))
        (div_pos hr_ξ1_pos (mul_pos (by norm_num) hNes1_pos)))
  have htend_exp : Tendsto (fun t : ℝ ↦ C_hom * Real.exp (-α * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα_pos)
    simpa only [neg_mul, mul_zero] using h1.const_mul C_hom
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (htend_exp.eventually (gt_mem_nhds hr_T_pos))
  let T : ℝ := max 1 T₁
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_T_bd : ∀ s ≥ 0, ‖u_h (T + s) - p₀‖ ≤ r_T := by
    intro s hs
    have hTs_pos : 0 ≤ T + s := by linarith
    have hTs_ge : T₁ ≤ T + s := (le_max_right 1 T₁).trans (by linarith)
    have hdec := (hhom_dec (T + s)).1
    rw [abs_of_nonneg hTs_pos] at hdec
    exact hdec.trans (hT₁ (T + s) hTs_ge).le
  let p₀_fn : ℝ → ℝ × ℝ := fun _ ↦ p₀
  let ξ₁_0 : ℝ := (e.symm (u_h T - p₀)).1
  have hNes_rT : (Nes_n + 1) * r_T ≤ r_ξ1 / 2 := by
    have hr_le : r_T ≤ r_ξ1 / (2 * (Nes_n + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (Nes_n + 1) * r_T ≤ (Nes_n + 1) * (r_ξ1 / (2 * (Nes_n + 1))) :=
          mul_le_mul_of_nonneg_left hr_le hNes1_pos.le
      _ = r_ξ1 / 2 := by
          field_simp [hNes1_pos.ne']
  have hξ₀_half : |ξ₁_0| ≤ r_ξ1 / 2 := by
    have huT0 : ‖u_h T - p₀‖ ≤ r_T := by
      simpa only [add_zero] using hu_T_bd 0 le_rfl
    have h1 : ‖e.symm (u_h T - p₀)‖ ≤ Nes_n * r_T :=
      ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (u_h T - p₀)).trans
        (mul_le_mul_of_nonneg_left huT0 hNes_nn)
    exact (le_max_left _ _).trans (h1.trans ((mul_le_mul_of_nonneg_right
      (by linarith : Nes_n ≤ Nes_n + 1) hr_T_pos.le).trans hNes_rT))
  have hξ₀_mem : ξ₁_0 ∈ Icc (-r_ξ) r_ξ :=
    abs_le.1 (hξ₀_half.trans (by linarith [hr_ξ1_pos, hr_ξ1_le]))
  have hz_hom_eq : ∀ θ : ℝ, ∀ s ≥ 0,
      z_tail 0 p₀_fn θ ξ₁_0 s.toNNReal = e.symm (u_h (T + s) - p₀) := by
    have hy_sol : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ u_h (T + τ)) (X_H (u_h (T + s))) (Ici 0) s :=
      fun s _ ↦ ((hhom.hasDerivAt (T + s)).comp_const_add T s).hasDerivWithinAt
    have hy_bd : ∀ s ≥ 0, ‖e.symm (u_h (T + s) - p₀)‖ ≤ r_loc := by
      intro s hs
      have h1 : ‖e.symm (u_h (T + s) - p₀)‖ ≤ (Nes_n + 1) * r_T := by
        calc ‖e.symm (u_h (T + s) - p₀)‖
            ≤ Nes_n * ‖u_h (T + s) - p₀‖ := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
          _ ≤ (Nes_n + 1) * r_T :=
              mul_le_mul (by linarith) (hu_T_bd s hs) (norm_nonneg _) hNes1_pos.le
      linarith [hNes_rT, hr_ξ1_pos, hr_ξ1_le, hr_ξ_le]
    intro θ s hs
    simpa only [ξ₁_0, add_zero] using hz_unpert (fun τ ↦ u_h (T + τ)) hy_sol hy_bd θ s hs
  have hp₀_main := hz_main 0 ⟨le_rfl, hε_tail.le⟩ p₀_fn
    (fun t ↦ by simpa [p₀_fn, hX_p₀] using hasDerivAt_const t p₀)
    (fun _ ↦ by simp [p₀_fn])
    (fun _ ↦ by simp [p₀_fn, hX_p₀])
    ⟨fun _ ↦ 0, fun t ↦ by
      have hc : (fun τ : ℝ ↦ X_H (p₀_fn τ) + (0 : ℝ) • g τ (p₀_fn τ)) = fun _ ↦ 0 := by
        funext τ
        dsimp only [X_H, p₀_fn]
        simp [hX_p₀]
      rw [hc]
      exact hasDerivAt_const t 0, fun _ ↦ by simp⟩
  obtain ⟨M_H, hMH_pos, hMH_bd, _⟩ :=
    exists_compactClosure_hamiltonian_bounds hU_bdd hV_open hUV hH
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hr_shoot_pos : 0 < min r₀ (δ₀ / 2) := lt_min hr₀ (half_pos hδ₀)
  obtain ⟨ε_shoot, hε_shoot, δ_shoot, hδ_shoot, C_shoot, hC_shoot,
      φ_sh, hφ_sh_zero, hφ_sh_main⟩ :=
    PaperLib.Dynamics.exists_bielecki_finite_shooting hV_open hUV hX_c2 hMH_pos.le
      (fun u hu ↦ (hMH_bd u (subset_closure hu)).2.2.2.2.2.1)
      (fun u hu ↦ (hMH_bd u (subset_closure hu)).2.2.2.2.2.2)
      hδ₀ hu_mem hhom.hasDerivAt n₀
      hg_smooth hMg hg_bd hg_d1 hg_d2 hT_pos hr_shoot_pos
  -- Step 1: Unperturbed transversality `a_0 ≠ 0` via Hamiltonian conservation
  obtain ⟨_, _, _, Dφ₀, hDφ₀, _, _⟩ :=
    hφ_sh_main 0 ⟨le_rfl, hε_shoot.le⟩ 0 0 ⟨by linarith, hδ_shoot.le⟩
  obtain ⟨_, _, _, _, Dz₀, hDz₀, _, _⟩ := hp₀_main 0 ξ₁_0 hξ₀_mem
  let v_T0 : ℝ × ℝ := Dφ₀ (0, 1) T.toNNReal
  let w'_0 : ℝ × ℝ := e.symm v_T0
  let z'_0 : ℝ × ℝ := Dz₀ (0, 1) 0
  let a_0 : ℝ := w'_0.2 - z'_0.2 * w'_0.1
  have ha₀_ne : a_0 ≠ 0 := by
    have hφ0_T : φ_sh 0 0 0 T = u_h T := hφ_sh_zero 0 T
    have hd_φT : HasDerivAt (fun d : ℝ ↦ φ_sh 0 0 d T) v_T0 0 := by
      have hp : HasDerivAt (fun d : ℝ ↦ ((0 : ℝ), d)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.evalCLM_apply] using
        (hDφ₀ T hT_pos.le).comp_hasDerivAt 0 hp
    have hH_φT_eq : ∀ d ∈ Icc (-δ_shoot) δ_shoot, H (φ_sh 0 0 d T) = H (u_h 0 + d • n₀) := by
      intro d hd
      obtain ⟨h_init, h_bd, h_ode, _⟩ := hφ_sh_main 0 ⟨le_rfl, hε_shoot.le⟩ 0 d hd
      have h_sol_on : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (φ_sh 0 0 d) (X_H (φ_sh 0 0 d τ))
          (Icc 0 T) τ := by
        intro τ hτ
        simpa only [zero_smul, add_zero] using h_ode τ hτ
      have h_in_V : ∀ τ ∈ Icc 0 T, φ_sh 0 0 d τ ∈ V := by
        intro τ hτ
        refine hUV (subset_closure (hu_mem τ ?_))
        rw [mem_closedBall, dist_eq_norm]
        exact (h_bd τ hτ).2.trans ((min_le_right _ _).trans (by linarith))
      have hH_c := TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
        TauCeti.stdSymplecticForm isPreconnected_Icc h_sol_on
        (fun τ hτ ↦ hH_diff _ (h_in_V τ hτ))
        ⟨hT_pos.le, le_rfl⟩ ⟨le_rfl, hT_pos.le⟩
      rw [h_init] at hH_c
      exact hH_c.symm
    have hd_lhs : HasDerivAt (fun d : ℝ ↦ H (φ_sh 0 0 d T)) (fderiv ℝ H (u_h T) v_T0) 0 := by
      have hH_T : HasFDerivAt H (fderiv ℝ H (u_h T)) (φ_sh 0 0 0 T) :=
        hφ0_T.symm ▸ (hH_diff (u_h T) (hu_V T)).hasFDerivAt
      exact hH_T.comp_hasDerivAt 0 hd_φT
    have hd_rhs : HasDerivAt (fun d : ℝ ↦ H (u_h 0 + d • n₀)) (euclidNorm2D (X_H (u_h 0))) 0 := by
      have hlin : HasDerivAt (fun d : ℝ ↦ u_h 0 + d • n₀) n₀ 0 := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const n₀).const_add (u_h 0)
      have hH_0 : HasFDerivAt H (fderiv ℝ H (u_h 0)) (u_h 0 + (0 : ℝ) • n₀) := by
        simpa only [zero_smul, add_zero] using (hH_diff (u_h 0) (hu_V 0)).hasFDerivAt
      have hc := hH_0.comp_hasDerivAt 0 hlin
      rwa [fderiv_hamiltonian_normalCrossSectionDir (hH_diff _ (hu_V 0)) hne] at hc
    have hH_ev : (fun d : ℝ ↦ H (u_h 0 + d • n₀)) =ᶠ[𝓝 0] (fun d : ℝ ↦ H (φ_sh 0 0 d T)) :=
      Filter.Eventually.mono (Icc_mem_nhds (neg_lt_zero.2 hδ_shoot) hδ_shoot)
        fun d hd ↦ (hH_φT_eq d hd).symm
    have hdH_vT0 : fderiv ℝ H (u_h T) v_T0 = euclidNorm2D (X_H (u_h 0)) :=
      (hd_lhs.congr_of_eventuallyEq hH_ev).unique hd_rhs
    have hd_z0 : HasDerivAt (fun ξ₁ : ℝ ↦ z_tail 0 p₀_fn 0 ξ₁ 0) z'_0 ξ₁_0 := by
      let ev0_z : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := BoundedContinuousFunction.evalCLM ℝ 0
      have hp : HasDerivAt (fun ξ₁ : ℝ ↦ ((0 : ℝ), ξ₁)) (0, 1) ξ₁_0 :=
        (hasDerivAt_const ξ₁_0 (0 : ℝ)).prodMk (hasDerivAt_id ξ₁_0)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ev0_z,
        BoundedContinuousFunction.evalCLM_apply] using
        (ev0_z.hasFDerivAt.comp (0, ξ₁_0) hDz₀).comp_hasDerivAt ξ₁_0 hp
    have hξ₀_nhds : Icc (-r_ξ) r_ξ ∈ 𝓝 ξ₁_0 :=
      Icc_mem_nhds (by linarith [abs_le.1 hξ₀_half, hr_ξ1_pos, hr_ξ1_le])
        (by linarith [abs_le.1 hξ₀_half, hr_ξ1_pos, hr_ξ1_le])
    have hz'_fst : z'_0.1 = 1 := by
      have hd1 : HasDerivAt (fun ξ₁ : ℝ ↦ (z_tail 0 p₀_fn 0 ξ₁ 0).1) z'_0.1 ξ₁_0 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ₁_0 hd_z0
      have hev1 : (fun ξ₁ : ℝ ↦ (z_tail 0 p₀_fn 0 ξ₁ 0).1) =ᶠ[𝓝 ξ₁_0] id :=
        Filter.Eventually.mono hξ₀_nhds fun ξ₁ hξ₁ ↦ (hp₀_main 0 ξ₁ hξ₁).2.1
      exact (hd1.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_id ξ₁_0)
    have hH_tail_const : ∀ ξ₁ ∈ Icc (-r_ξ) r_ξ,
        H (p₀ + e (z_tail 0 p₀_fn 0 ξ₁ 0)) = H p₀ := by
      intro ξ₁ hξ₁
      obtain ⟨hz_bd_ξ, _, hz_ode_ξ, _⟩ := hp₀_main 0 ξ₁ hξ₁
      let y_ξ : ℝ → ℝ × ℝ := fun s ↦ p₀ + e (z_tail 0 p₀_fn 0 ξ₁ s.toNNReal)
      have hy_ode : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y_ξ (X_H (y_ξ s)) (Ici 0) s := by
        intro s hs
        simpa only [y_ξ, p₀_fn, zero_smul, add_zero] using hz_ode_ξ s hs
      have hy_V : ∀ s : ℝ, y_ξ s ∈ V := by
        intro s
        refine hUV (subset_closure (hp₀_mem ?_))
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (hw_rloc _ ((hz_bd_ξ s.toNNReal).2.trans (by linarith [hr_loc]))).trans (by linarith)
      have hH_s : ∀ s ≥ 0, H (y_ξ s) = H (y_ξ 0) := fun s hs ↦
        TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
          TauCeti.stdSymplecticForm isPreconnected_Ici hy_ode
          (fun τ _ ↦ hH_diff _ (hy_V τ)) (mem_Ici.2 le_rfl) hs
      have hz_tend : Tendsto (fun s : ℝ ↦ z_tail 0 p₀_fn 0 ξ₁ s.toNNReal) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h34_pos : 0 < 3 * α₀ / 4 := by positivity
        have hexp_t : Tendsto (fun s : ℝ ↦ 2 * |ξ₁| * Real.exp (-(3 * α₀ / 4 * s)))
            atTop (𝓝 0) := by
          have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop h34_pos)
          simpa only [Function.comp_def, id_eq, mul_zero] using h1.const_mul (2 * |ξ₁|)
        refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_) hexp_t
        rw [norm_norm]
        have hb := (hz_bd_ξ s.toNNReal).1
        rw [Real.coe_toNNReal s hs, show -(3 * α₀ / 4) * s = -(3 * α₀ / 4 * s) by ring] at hb
        exact hb
      have hy_tend : Tendsto y_ξ atTop (𝓝 p₀) := by
        have he0 := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.tendsto 0
        rw [map_zero] at he0
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y_ξ, add_zero] using
          (he0.comp hz_tend).const_add p₀
      have hHy_tend : Tendsto (fun s : ℝ ↦ H (y_ξ s)) atTop (𝓝 (H p₀)) :=
        (hH_diff p₀ hp₀_V).continuousAt.tendsto.comp hy_tend
      have hHy_const : Tendsto (fun s : ℝ ↦ H (y_ξ s)) atTop (𝓝 (H (y_ξ 0))) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hH_s s hs).symm)
      have h0_eq : H (y_ξ 0) = H p₀ := tendsto_nhds_unique hHy_const hHy_tend
      simpa only [y_ξ, Real.toNNReal_zero] using h0_eq
    have hdH_ez0 : fderiv ℝ H (u_h T) (e z'_0) = 0 := by
      have hy0_T : p₀ + e (z_tail 0 p₀_fn 0 ξ₁_0 0) = u_h T := by
        have hz00 := hz_hom_eq 0 0 le_rfl
        rw [Real.toNNReal_zero, add_zero] at hz00
        rw [hz00, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      have hd_inner : HasDerivAt (fun ξ₁ : ℝ ↦ p₀ + e (z_tail 0 p₀_fn 0 ξ₁ 0)) (e z'_0) ξ₁_0 :=
        ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ξ₁_0 hd_z0).const_add p₀
      have hH_T := (hH_diff (u_h T) (hu_V T)).hasFDerivAt
      rw [← hy0_T] at hH_T
      have hd_comp := hH_T.comp_hasDerivAt ξ₁_0 hd_inner
      rw [hy0_T] at hd_comp
      have hev_H : (fun ξ₁ : ℝ ↦ H (p₀ + e (z_tail 0 p₀_fn 0 ξ₁ 0))) =ᶠ[𝓝 ξ₁_0] fun _ ↦ H p₀ :=
        Filter.Eventually.mono hξ₀_nhds hH_tail_const
      exact (hd_comp.congr_of_eventuallyEq hev_H.symm).unique (hasDerivAt_const ξ₁_0 (H p₀))
    have hw_decomp : w'_0 = w'_0.1 • z'_0 + a_0 • ((0 : ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [hz'_fst]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, a_0]
        ring
    have he_w0 : e w'_0 = v_T0 := ContinuousLinearEquiv.apply_symm_apply e v_T0
    have hprod_eq : a_0 * fderiv ℝ H (u_h T) (e (0, 1)) = euclidNorm2D (X_H (u_h 0)) := by
      rw [← hdH_vT0, ← he_w0, hw_decomp, map_add e, map_smul e, map_smul e,
        map_add (fderiv ℝ H (u_h T)), map_smul (fderiv ℝ H (u_h T)),
        map_smul (fderiv ℝ H (u_h T)), smul_eq_mul, smul_eq_mul, hdH_ez0, mul_zero, zero_add]
    intro ha0
    rw [ha0, zero_mul] at hprod_eq
    linarith [(euclidNorm2D_pos_iff (X_H (u_h 0))).2 hne, hprod_eq]
  have ha₀_pos : 0 < |a_0| := abs_pos.2 ha₀_ne
  -- Step 2: Matching functional `Φ_m`, 1D Banach contraction, and implicit differentiation
  let K_w : ℝ := (Nes_n + 1) * (C_shoot + C_γ + 1)
  have hKw_pos : 0 < K_w := mul_pos hNes1_pos (by linarith)
  let K_dΦ : ℝ := Nes_n * C_shoot * (1 + C_tail) + (‖w'_0‖ + 1) * C_tail * (K_w + 1) + 1
  have hKdΦ_pos : 0 < K_dΦ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (mul_nonneg hNes_nn hC_shoot.le) (by linarith))
        (mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg w'_0) zero_le_one) hC_tail.le)
          (by linarith)))
      zero_lt_one
  let K_t0 : ℝ := (Nes_n * (C_shoot + C_γ) + 1) * (1 + C_tail)
  have hKt0_pos : 0 < K_t0 :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hNes_nn (by linarith)) zero_lt_one)
      (by linarith)
  let K_0 : ℝ := K_w + C_tail * (K_w + 1) + 1
  have hK0_pos : 0 < K_0 :=
    add_pos_of_nonneg_of_pos (add_nonneg hKw_pos.le (mul_nonneg hC_tail.le (by linarith)))
      zero_lt_one
  have hn₀_1_pos : 0 < ‖n₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg n₀) zero_lt_one
  let δ_d : ℝ := min δ_shoot
    (min (δ₀ / (2 * (‖n₀‖ + 1))) (min (r_ξ1 / (4 * K_w)) (|a_0| / (4 * K_dΦ))))
  have hδ_d_pos : 0 < δ_d :=
    lt_min hδ_shoot (lt_min (div_pos hδ₀ (mul_pos (by norm_num) hn₀_1_pos))
      (lt_min (div_pos hr_ξ1_pos (mul_pos (by norm_num) hKw_pos))
        (div_pos ha₀_pos (mul_pos (by norm_num) hKdΦ_pos))))
  let ε_s : ℝ := min ε_anchor
    (min ε_tail (min ε_shoot (min (r₀ / (4 * C_γ)) (min (δ₀ / (4 * C_γ))
      (min (r_ξ1 / (4 * K_w)) (min (|a_0| / (4 * K_dΦ)) (δ_d * |a_0| / (2 * K_0))))))))
  have hε_s_pos : 0 < ε_s :=
    lt_min hε_anchor (lt_min hε_tail (lt_min hε_shoot
      (lt_min (div_pos hr₀ (mul_pos (by norm_num) hCγ))
        (lt_min (div_pos hδ₀ (mul_pos (by norm_num) hCγ))
          (lt_min (div_pos hr_ξ1_pos (mul_pos (by norm_num) hKw_pos))
            (lt_min (div_pos ha₀_pos (mul_pos (by norm_num) hKdΦ_pos))
              (div_pos (mul_pos hδ_d_pos ha₀_pos) (mul_pos (by norm_num) hK0_pos))))))))
  have hε_s_le : ε_s ≤ ε_anchor := min_le_left _ _
  let w_T : ℝ → ℝ → ℝ → ℝ × ℝ := fun ε_val t₀ d ↦
    e.symm (φ_sh ε_val t₀ d T - γ_ε ε_val (T + t₀))
  let Φ_m : ℝ → ℝ → ℝ → ℝ := fun ε_val t₀ d ↦
    (w_T ε_val t₀ d).2 - (z_tail ε_val (γ_ε ε_val) (T + t₀) (w_T ε_val t₀ d).1 0).2
  have hΦ_props : ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ, ∀ d ∈ Icc (-δ_d) δ_d,
      ‖w_T ε t₀ d - e.symm (u_h T - p₀)‖ ≤ K_w * (|d| + ε) ∧
      |(w_T ε t₀ d).1| ≤ r_ξ1 ∧
      ∃ (a_t a_d : ℝ),
        HasFDerivAt (fun p : ℝ × ℝ ↦ Φ_m ε p.1 p.2)
          (a_t • ContinuousLinearMap.fst ℝ ℝ ℝ + a_d • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, d) ∧
        |a_d - a_0| ≤ K_dΦ * (|d| + ε) ∧
        |a_t| ≤ K_t0 * ε := by
    intro ε hε t₀ d hd
    have hε_anc : ε ∈ Ioo 0 ε_anchor := ⟨hε.1, hε.2.trans_le hε_s_le⟩
    have hε_tl : ε ∈ Icc 0 ε_tail :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε_sh : ε ∈ Icc 0 ε_shoot :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))⟩
    have hd_sh : d ∈ Icc (-δ_shoot) δ_shoot :=
      abs_le.1 ((abs_le.2 hd).trans (min_le_left _ _))
    obtain ⟨_, hsh_bd, _, Dφ, hDφ, hDφ_bd, hDφ_dx⟩ := hφ_sh_main ε hε_sh t₀ d hd_sh
    have hwT_diff : ‖w_T ε t₀ d - e.symm (u_h T - p₀)‖ ≤ K_w * (|d| + ε) := by
      have hid_w : φ_sh ε t₀ d T - γ_ε ε (T + t₀) - (u_h T - p₀) =
          (φ_sh ε t₀ d T - u_h T) - (γ_ε ε (T + t₀) - p₀) := by
        abel
      have h1 : ‖φ_sh ε t₀ d T - γ_ε ε (T + t₀) - (u_h T - p₀)‖ ≤
          C_shoot * (|d| + ε) + C_γ * ε := by
        rw [hid_w]
        exact (norm_sub_le _ _).trans
          (add_le_add (hsh_bd T ⟨hT_pos.le, le_rfl⟩).1 (hγ_bd ε hε_anc (T + t₀)))
      have h2 : Nes_n * (C_shoot * (|d| + ε) + C_γ * ε) ≤ K_w * (|d| + ε) := by
        have hid2 : K_w * (|d| + ε) - Nes_n * (C_shoot * (|d| + ε) + C_γ * ε) =
            (C_shoot + C_γ + 1) * |d| + (Nes_n + C_shoot + C_γ + 1) * ε +
              Nes_n * (C_γ + 1) * |d| := by
          dsimp only [K_w]
          ring
        have hp : 0 ≤ (C_shoot + C_γ + 1) * |d| + (Nes_n + C_shoot + C_γ + 1) * ε +
            Nes_n * (C_γ + 1) * |d| :=
          add_nonneg (add_nonneg (mul_nonneg (by linarith) (abs_nonneg d))
            (mul_nonneg (by linarith) hε.1.le))
            (mul_nonneg (mul_nonneg hNes_nn (by linarith)) (abs_nonneg d))
        linarith
      calc ‖w_T ε t₀ d - e.symm (u_h T - p₀)‖
          = ‖e.symm (φ_sh ε t₀ d T - γ_ε ε (T + t₀) - (u_h T - p₀))‖ := by
            dsimp only [w_T]
            rw [← map_sub]
        _ ≤ Nes_n * ‖φ_sh ε t₀ d T - γ_ε ε (T + t₀) - (u_h T - p₀)‖ :=
            (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ ≤ Nes_n * (C_shoot * (|d| + ε) + C_γ * ε) :=
            mul_le_mul_of_nonneg_left h1 hNes_nn
        _ ≤ K_w * (|d| + ε) := h2
    have hwT1_diff : |(w_T ε t₀ d).1 - ξ₁_0| ≤ K_w * (|d| + ε) :=
      (le_max_left _ _).trans hwT_diff
    have hKw_small : K_w * (|d| + ε) ≤ r_ξ1 / 2 := by
      have hd_kw : |d| ≤ r_ξ1 / (4 * K_w) :=
        (abs_le.2 hd).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hε_kw : ε ≤ r_ξ1 / (4 * K_w) :=
        hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))))
      calc K_w * (|d| + ε)
          ≤ K_w * (r_ξ1 / (4 * K_w) + r_ξ1 / (4 * K_w)) :=
            mul_le_mul_of_nonneg_left (add_le_add hd_kw hε_kw) hKw_pos.le
        _ = r_ξ1 / 2 := by
            field_simp [hKw_pos.ne']
            ring
    have hwT1_bd : |(w_T ε t₀ d).1| ≤ r_ξ1 := by
      calc |(w_T ε t₀ d).1|
          = |ξ₁_0 + ((w_T ε t₀ d).1 - ξ₁_0)| := by
            congr 1
            ring
        _ ≤ |ξ₁_0| + |(w_T ε t₀ d).1 - ξ₁_0| := abs_add_le _ _
        _ ≤ r_ξ1 / 2 + r_ξ1 / 2 := add_le_add hξ₀_half (hwT1_diff.trans hKw_small)
        _ = r_ξ1 := add_halves r_ξ1
    have hwT1_mem : (w_T ε t₀ d).1 ∈ Icc (-r_ξ) r_ξ :=
      abs_le.1 (hwT1_bd.trans hr_ξ1_le)
    obtain ⟨_, _, _, _, Dz, hDz, hDz_bd, hDz_dx⟩ :=
      hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc) (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc)
        (hγ_d2 ε hε_anc) (T + t₀) (w_T ε t₀ d).1 hwT1_mem
    let v_γ := X_H (γ_ε ε (T + t₀)) + ε • g (T + t₀) (γ_ε ε (T + t₀))
    let evT : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := BoundedContinuousFunction.evalCLM ℝ T.toNNReal
    let ev0 : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := BoundedContinuousFunction.evalCLM ℝ 0
    let Dw_T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        (evT.comp Dφ - ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v_γ)
    have hDw_T : HasFDerivAt (fun p : ℝ × ℝ ↦ w_T ε p.1 p.2) Dw_T (t₀, d) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ φ_sh ε p.1 p.2 T) (evT.comp Dφ) (t₀, d) :=
        hDφ T hT_pos.le
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ γ_ε ε (T + p.1))
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v_γ) (t₀, d) := by
        have ht_p : HasFDerivAt (fun p : ℝ × ℝ ↦ T + p.1)
            (ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, d) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add T
        have hg_d := ((hγ_sol ε hε_anc (T + t₀)).hasFDerivAt).comp (t₀, d) ht_p
        refine hg_d.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
        simp [v_γ, X_H, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.toSpanSingleton_apply]
      exact ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (t₀, d)
        (h1.sub h2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    let D_arg : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Dw_T)
    have hD_arg : HasFDerivAt (fun p : ℝ × ℝ ↦ (T + p.1, (w_T ε p.1 p.2).1))
        D_arg (t₀, d) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add T).prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (t₀, d) hDw_T)
    let DΦ : (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Dw_T -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ev0.comp (Dz.comp D_arg))
    have hDΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ_m ε p.1 p.2) DΦ (t₀, d) := by
      have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (t₀, d) hDw_T
      have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ev0).hasFDerivAt.comp
        (T + t₀, (w_T ε t₀ d).1) hDz).comp (t₀, d) hD_arg
      exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    let a_t : ℝ := DΦ (1, 0)
    let a_d : ℝ := DΦ (0, 1)
    have hDΦ_eq : DΦ = a_t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        a_d • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun dp ↦ ?_
      have hdp : dp = dp.1 • ((1 : ℝ), (0 : ℝ)) + dp.2 • ((0 : ℝ), (1 : ℝ)) :=
        Prod.ext (by simp) (by simp)
      conv_lhs => rw [hdp]
      rw [map_add, map_smul, map_smul]
      simp only [a_t, a_d, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_comm]
    refine ⟨hwT_diff, hwT1_bd, a_t, a_d, hDΦ.congr_fderiv hDΦ_eq, ?_, ?_⟩
    · have hDw01_sub : ‖Dw_T (0, 1) - w'_0‖ ≤ Nes_n * C_shoot * (|d| + ε) := by
        have h1 : Dw_T (0, 1) - w'_0 = e.symm (Dφ (0, 1) T.toNNReal - Dφ₀ (0, 1) T.toNNReal) := by
          dsimp only [Dw_T, w'_0, v_T0, evT]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sub_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            zero_smul, sub_zero, BoundedContinuousFunction.evalCLM_apply]
          rw [← map_sub]
        rw [h1]
        have hdx := (hDφ_dx Dφ₀ hDφ₀).1 T.toNNReal
        exact ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hdx hNes_nn).trans_eq (by ring))
      have hDz01_sub : |(Dz (0, 1) 0).2 - z'_0.2| ≤ C_tail * (K_w + 1) * (|d| + ε) := by
        have h1 : |(Dz (0, 1) 0).2 - z'_0.2| ≤ ‖Dz (0, 1) - Dz₀ (0, 1)‖ :=
          (le_max_right _ _).trans ((Dz (0, 1) - Dz₀ (0, 1)).norm_coe_le_norm 0)
        have h2 := hDz_dx ξ₁_0 hξ₀_mem Dz₀ hDz₀
        have h3 : |(w_T ε t₀ d).1 - ξ₁_0| + ε ≤ (K_w + 1) * (|d| + ε) := by
          have hp : 0 ≤ |d| := abs_nonneg d
          linarith [hwT1_diff]
        exact h1.trans ((h2.trans (mul_le_mul_of_nonneg_left h3 hC_tail.le)).trans_eq (by ring))
      have hDz01_bd : |(Dz (0, 1) 0).2| ≤ C_tail := by
        have h1 := hDz_bd 0 1 0
        rw [abs_one, abs_zero, mul_zero, add_zero, NNReal.coe_zero, mul_zero,
          Real.exp_zero, mul_one, mul_one] at h1
        exact (le_max_right _ _).trans h1
      have had_expand : a_d = (Dw_T (0, 1)).2 - (Dw_T (0, 1)).1 * (Dz (0, 1) 0).2 := by
        have hlin_z : Dz (0, (Dw_T (0, 1)).1) = (Dw_T (0, 1)).1 • Dz (0, 1) := by
          rw [← map_smul]
          congr 1
          exact Prod.ext (by simp) (by simp)
        dsimp only [a_d, DΦ, D_arg, ev0]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          BoundedContinuousFunction.evalCLM_apply, hlin_z, FunLike.coe_smul, Pi.smul_apply,
          Prod.smul_snd, smul_eq_mul]
      have hdiff_id : a_d - a_0 = ((Dw_T (0, 1)).2 - w'_0.2) -
          (((Dw_T (0, 1)).1 - w'_0.1) * (Dz (0, 1) 0).2 +
            w'_0.1 * ((Dz (0, 1) 0).2 - z'_0.2)) := by
        rw [had_expand]
        dsimp only [a_0]
        ring
      rw [hdiff_id]
      have hd2 : |(Dw_T (0, 1)).2 - w'_0.2| ≤ Nes_n * C_shoot * (|d| + ε) :=
        (le_max_right _ _).trans hDw01_sub
      have hd1 : |(Dw_T (0, 1)).1 - w'_0.1| ≤ Nes_n * C_shoot * (|d| + ε) :=
        (le_max_left _ _).trans hDw01_sub
      have hw01_le : |w'_0.1| ≤ ‖w'_0‖ + 1 :=
        (Real.norm_eq_abs w'_0.1 ▸ norm_fst_le w'_0).trans (by linarith)
      have hp1 : |((Dw_T (0, 1)).1 - w'_0.1) * (Dz (0, 1) 0).2| ≤
          Nes_n * C_shoot * C_tail * (|d| + ε) := by
        rw [abs_mul]
        exact (mul_le_mul hd1 hDz01_bd (abs_nonneg _)
          (mul_nonneg (mul_nonneg hNes_nn hC_shoot.le)
            (add_nonneg (abs_nonneg d) hε.1.le))).trans_eq (by ring)
      have hp2 : |w'_0.1 * ((Dz (0, 1) 0).2 - z'_0.2)| ≤
          (‖w'_0‖ + 1) * C_tail * (K_w + 1) * (|d| + ε) := by
        rw [abs_mul]
        have hc_nn : 0 ≤ ‖w'_0‖ + 1 := add_nonneg (norm_nonneg w'_0) zero_le_one
        exact (mul_le_mul hw01_le hDz01_sub (abs_nonneg _) hc_nn).trans_eq (by ring)
      have htri : |((Dw_T (0, 1)).2 - w'_0.2) -
          (((Dw_T (0, 1)).1 - w'_0.1) * (Dz (0, 1) 0).2 +
            w'_0.1 * ((Dz (0, 1) 0).2 - z'_0.2))| ≤
          (Nes_n * C_shoot * (1 + C_tail) + (‖w'_0‖ + 1) * C_tail * (K_w + 1)) * (|d| + ε) := by
        have h_sub :=
          (abs_sub _ _).trans (add_le_add hd2 ((abs_add_le _ _).trans (add_le_add hp1 hp2)))
        exact h_sub.trans_eq (by ring)
      have hle_k : Nes_n * C_shoot * (1 + C_tail) + (‖w'_0‖ + 1) * C_tail * (K_w + 1) ≤ K_dΦ := by
        dsimp only [K_dΦ]
        linarith
      exact htri.trans (mul_le_mul_of_nonneg_right hle_k (add_nonneg (abs_nonneg d) hε.1.le))
    · have hDw10 : ‖Dw_T (1, 0)‖ ≤ Nes_n * (C_shoot + C_γ) * ε := by
        have h1 : Dw_T (1, 0) = e.symm (Dφ (1, 0) T.toNNReal - v_γ) := by
          dsimp only [Dw_T, evT]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sub_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            one_smul, BoundedContinuousFunction.evalCLM_apply]
        rw [h1]
        have hdu10 := hDφ_bd 1 0 T.toNNReal
        rw [abs_zero, abs_one, mul_one, zero_add] at hdu10
        have hsum : ‖Dφ (1, 0) T.toNNReal - v_γ‖ ≤ (C_shoot + C_γ) * ε :=
          ((norm_sub_le _ _).trans (add_le_add hdu10 (hγ_d1 ε hε_anc (T + t₀)))).trans_eq (by ring)
        exact ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left hsum hNes_nn).trans_eq (by ring))
      have hDz10 : |(Dz (1, (Dw_T (1, 0)).1) 0).2| ≤
          C_tail * (Nes_n * (C_shoot + C_γ) + 1) * ε := by
        have h1 := hDz_bd 1 (Dw_T (1, 0)).1 0
        rw [abs_one, mul_one, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] at h1
        have hw1 : |(Dw_T (1, 0)).1| ≤ Nes_n * (C_shoot + C_γ) * ε :=
          (le_max_left _ _).trans hDw10
        exact ((le_max_right _ _).trans h1).trans
          ((mul_le_mul_of_nonneg_left
            (by linarith : |(Dw_T (1, 0)).1| + ε ≤ (Nes_n * (C_shoot + C_γ) + 1) * ε)
            hC_tail.le).trans_eq (by ring))
      have hat_eq : a_t = (Dw_T (1, 0)).2 - (Dz (1, (Dw_T (1, 0)).1) 0).2 := by
        dsimp only [a_t, DΦ, D_arg, ev0]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          BoundedContinuousFunction.evalCLM_apply]
      rw [hat_eq]
      have hw2 : |(Dw_T (1, 0)).2| ≤ Nes_n * (C_shoot + C_γ) * ε :=
        (le_max_right _ _).trans hDw10
      have hsub := (abs_sub _ _).trans (add_le_add hw2 hDz10)
      have hcoef : Nes_n * (C_shoot + C_γ) * ε +
          C_tail * (Nes_n * (C_shoot + C_γ) + 1) * ε ≤ K_t0 * ε := by
        have hid : K_t0 * ε - (Nes_n * (C_shoot + C_γ) * ε +
            C_tail * (Nes_n * (C_shoot + C_γ) + 1) * ε) = ε := by
          dsimp only [K_t0]
          ring
        have hε_pos : 0 < ε := hε.1
        linarith only [hid, hε_pos]
      exact hsub.trans hcoef
  have hΦ0_bd_all : ∀ ε ∈ Ioo 0 ε_s, ∀ t₀ : ℝ, |Φ_m ε t₀ 0| ≤ K_0 * ε := by
    intro ε hε t₀
    have hε_anc : ε ∈ Ioo 0 ε_anchor := ⟨hε.1, hε.2.trans_le hε_s_le⟩
    have hε_tl : ε ∈ Icc 0 ε_tail :=
      ⟨hε.1.le, hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    obtain ⟨hwT0, hwT0_1, _⟩ := hΦ_props ε hε t₀ 0 ⟨by linarith, hδ_d_pos.le⟩
    rw [abs_zero, zero_add] at hwT0
    have hz_cmp := ((hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc) (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc)
      (hγ_d2 ε hε_anc) (T + t₀) (w_T ε t₀ 0).1 (abs_le.1 (hwT0_1.trans hr_ξ1_le))).2.2.2.1
      ξ₁_0 hξ₀_mem 0)
    rw [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] at hz_cmp
    have hz00 := hz_hom_eq 0 0 le_rfl
    rw [Real.toNNReal_zero, add_zero] at hz00
    have hwT0_1_sub : |(w_T ε t₀ 0).1 - ξ₁_0| ≤ K_w * ε := (le_max_left _ _).trans hwT0
    have hz_2 : |(z_tail ε (γ_ε ε) (T + t₀) (w_T ε t₀ 0).1 0).2 - (e.symm (u_h T - p₀)).2| ≤
        C_tail * (K_w + 1) * ε := by
      rw [← hz00]
      exact ((le_max_right _ _).trans hz_cmp).trans
        ((mul_le_mul_of_nonneg_left (by linarith : |(w_T ε t₀ 0).1 - ξ₁_0| + ε ≤ (K_w + 1) * ε)
          hC_tail.le).trans_eq (by ring))
    have hw_2 : |(w_T ε t₀ 0).2 - (e.symm (u_h T - p₀)).2| ≤ K_w * ε :=
      (le_max_right _ _).trans hwT0
    rw [show Φ_m ε t₀ 0 = ((w_T ε t₀ 0).2 - (e.symm (u_h T - p₀)).2) -
      ((z_tail ε (γ_ε ε) (T + t₀) (w_T ε t₀ 0).1 0).2 - (e.symm (u_h T - p₀)).2) by
      dsimp only [Φ_m]
      ring]
    have h2 : K_w * ε + C_tail * (K_w + 1) * ε ≤ K_0 * ε := by
      have h3 : K_0 * ε - (K_w * ε + C_tail * (K_w + 1) * ε) = ε := by
        dsimp only [K_0]
        ring
      have hε_pos : 0 < ε := hε.1
      linarith only [h3, hε_pos]
    exact ((abs_sub _ _).trans (add_le_add hw_2 hz_2)).trans h2
  obtain ⟨d_s, hds_newton⟩ := exists_scalar_newton_root ha₀_ne hKdΦ_pos hKt0_pos hK0_pos hδ_d_pos
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    (fun ε hε t₀ d hd ↦ (hΦ_props ε hε t₀ d hd).2.2) hΦ0_bd_all
  let φ_s : ℝ → ℝ → ℝ → ℝ × ℝ := fun ε τ s ↦ φ_sh ε τ (d_s ε τ) s
  let w_s : ℝ → ℝ → ℝ → ℝ × ℝ := fun ε τ σ ↦
    e (z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 σ.toNNReal)
  let C_d : ℝ := 2 * K_0 / |a_0| + 2 * K_t0 / |a_0| + 1
  have hCd_pos : 0 < C_d := add_pos_of_nonneg_of_pos
    (add_nonneg (div_nonneg (mul_nonneg zero_le_two hK0_pos.le) ha₀_pos.le)
      (div_nonneg (mul_nonneg zero_le_two hKt0_pos.le) ha₀_pos.le)) zero_lt_one
  let C_tl_big : ℝ := (Ne_n + 1) *
    (C_tail * (K_w * (C_d + 1) + Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2))
  let C_s : ℝ := max C_d (max (C_shoot * (C_d + 2))
    (max ((Ne_n + 1) * (2 * r_ξ1)) (max C_tl_big (C_hom * Real.exp (α * T)))))
  have hCs_pos : 0 < C_s := lt_of_lt_of_le hCd_pos (le_max_left _ _)
  let C_dec : ℝ := (C_hom + 2 * r₀ + 2 * (Ne_n + 1) * r_ξ1) * Real.exp (α * T) + 1
  have hCdec_pos : 0 < C_dec := add_pos_of_nonneg_of_pos
    (mul_nonneg (add_nonneg (add_nonneg hChom_pos.le (by linarith))
      (mul_nonneg (mul_nonneg zero_le_two hNe1_pos.le) hr_ξ1_pos.le)) (Real.exp_pos _).le)
    zero_lt_one
  refine ⟨ε_s, hε_s_pos, C_s, hCs_pos, C_dec, hCdec_pos, α, hα_pos, T, hT_pos,
    d_s, φ_s, w_s, hε_s_le, ?_⟩
  intro ε hε
  have hε_anc : ε ∈ Ioo 0 ε_anchor := ⟨hε.1, hε.2.trans_le hε_s_le⟩
  have hε_tl : ε ∈ Icc 0 ε_tail :=
    ⟨hε.1.le, hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_sh : ε ∈ Icc 0 ε_shoot :=
    ⟨hε.1.le, hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))⟩
  have hε_r0 : C_γ * ε ≤ r₀ / 4 := by
    have h1 : ε ≤ r₀ / (4 * C_γ) :=
      hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    exact (mul_le_mul_of_nonneg_left h1 hCγ.le).trans_eq (by field_simp [hCγ.ne'])
  have hds_in_zero : ∀ t₀ : ℝ, d_s ε t₀ ∈ Icc (-δ_d) δ_d ∧ Φ_m ε t₀ (d_s ε t₀) = 0 ∧
      |d_s ε t₀| ≤ (2 * K_0 / |a_0|) * ε := fun t₀ ↦
    ⟨(hds_newton ε hε t₀).1, (hds_newton ε hε t₀).2.1, (hds_newton ε hε t₀).2.2.1⟩
  have hds_deriv : ∀ t₀ : ℝ, DifferentiableAt ℝ (d_s ε) t₀ ∧
      |deriv (d_s ε) t₀| ≤ (2 * K_t0 / |a_0|) * ε := fun t₀ ↦
    (hds_newton ε hε t₀).2.2.2
  have hds_Cs : ∀ t₀ : ℝ, |d_s ε t₀| ≤ C_d * ε ∧ |deriv (d_s ε) t₀| ≤ C_d * ε := by
    intro t₀
    have hc1 : 2 * K_0 / |a_0| ≤ C_d := by
      have hp : 0 ≤ 2 * K_t0 / |a_0| :=
        div_nonneg (mul_nonneg zero_le_two hKt0_pos.le) ha₀_pos.le
      dsimp only [C_d]
      linarith only [hp]
    have hc2 : 2 * K_t0 / |a_0| ≤ C_d := by
      have hp : 0 ≤ 2 * K_0 / |a_0| :=
        div_nonneg (mul_nonneg zero_le_two hK0_pos.le) ha₀_pos.le
      dsimp only [C_d]
      linarith only [hp]
    exact ⟨(hds_in_zero t₀).2.2.trans (mul_le_mul_of_nonneg_right hc1 hε.1.le),
      (hds_deriv t₀).2.trans (mul_le_mul_of_nonneg_right hc2 hε.1.le)⟩
  have hmatch_T : ∀ τ : ℝ, φ_s ε τ T = γ_ε ε (T + τ) + w_s ε τ 0 := by
    intro τ
    obtain ⟨hd_mem, hphi0, _⟩ := hds_in_zero τ
    obtain ⟨_, hwT1_bd, _⟩ := hΦ_props ε hε τ (d_s ε τ) hd_mem
    have hz_init := (hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc) (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc)
      (hγ_d2 ε hε_anc) (T + τ) (w_T ε τ (d_s ε τ)).1 (abs_le.1 (hwT1_bd.trans hr_ξ1_le))).2.1
    have hvec_eq : z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 0 = w_T ε τ (d_s ε τ) := by
      refine Prod.ext hz_init ?_
      dsimp only [Φ_m] at hphi0
      linarith only [hphi0]
    dsimp only [w_s, w_T, φ_s]
    rw [Real.toNNReal_zero, hvec_eq, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hDφ_ex : ∀ τ : ℝ, ∃ Dφ : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)),
      (∀ s ≥ 0, HasFDerivAt (fun p : ℝ × ℝ ↦ φ_sh ε p.1 p.2 s)
        ((BoundedContinuousFunction.evalCLM ℝ s.toNNReal).comp Dφ) (τ, d_s ε τ)) ∧
      ∀ δt₀ δd : ℝ, ∀ σ : ℝ≥0, ‖Dφ (δt₀, δd) σ‖ ≤ C_shoot * (|δd| + ε * |δt₀|) := by
    intro τ
    have hd_sh : d_s ε τ ∈ Icc (-δ_shoot) δ_shoot :=
      abs_le.1 ((abs_le.2 (hds_in_zero τ).1).trans (min_le_left _ _))
    obtain ⟨_, _, _, Dφ, hDφ, hDφ_bd, _⟩ := hφ_sh_main ε hε_sh τ (d_s ε τ) hd_sh
    exact ⟨Dφ, hDφ, hDφ_bd⟩
  choose Dφ_fn hDφ_fn hDφ_fn_bd using hDφ_ex
  have hCs_1 : C_d ≤ C_s := le_max_left _ _
  have hCs_2 : C_shoot * (C_d + 2) ≤ C_s := (le_max_left _ _).trans (le_max_right _ _)
  have hCs_3 : (Ne_n + 1) * (2 * r_ξ1) ≤ C_s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCs_4 : C_tl_big ≤ C_s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCs_5 : C_hom * Real.exp (α * T) ≤ C_s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hα_rate : -(3 * α₀ / 4) ≤ -α := by
    dsimp only [α]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: `IsPrimaryStableCrossing`
    intro t₀
    have hd_sh : d_s ε t₀ ∈ Icc (-δ_shoot) δ_shoot :=
      abs_le.1 ((abs_le.2 (hds_in_zero t₀).1).trans (min_le_left _ _))
    obtain ⟨h_init, h_bd, h_ode, _⟩ := hφ_sh_main ε hε_sh t₀ (d_s ε t₀) hd_sh
    obtain ⟨_, hwT1_bd, _⟩ := hΦ_props ε hε t₀ (d_s ε t₀) (hds_in_zero t₀).1
    obtain ⟨hz_bd_t0, _, hz_ode_t0, _⟩ := hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc)
      (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc) (hγ_d2 ε hε_anc) (T + t₀) (w_T ε t₀ (d_s ε t₀)).1
      (abs_le.1 (hwT1_bd.trans hr_ξ1_le))
    have hhom_all : ∀ s : ℝ, ‖u_h s - p₀‖ ≤ C_hom := fun s ↦
      (((hhom_dec s).1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
        hChom_pos.le)).trans_eq (mul_one _))
    exact isPrimaryStableCrossing_of_glued hr₀ hChom_pos
      (mul_nonneg (mul_nonneg zero_le_two hNe1_pos.le) hr_ξ1_pos.le) hα_pos hT_pos
      hhom_all
      (fun σ hσ ↦ (hu_T_bd σ hσ).trans (min_le_left _ _))
      (fun t ↦ (hγ_bd ε hε_anc t).trans hε_r0)
      h_init (hmatch_T t₀)
      (fun s hs ↦ (h_bd s hs).2.trans (min_le_left _ _))
      (fun s hs ↦ h_ode s hs)
      (fun σ _ ↦ by
        dsimp only [w_s]
        have hexp1 : Real.exp (-(3 * α₀ / 4) * (σ.toNNReal : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) σ.toNNReal.val_nonneg)
        have hz_n : ‖z_tail ε (γ_ε ε) (T + t₀) (w_T ε t₀ (d_s ε t₀)).1 σ.toNNReal‖ ≤ 2 * r_ξ1 :=
          (((hz_bd_t0 σ.toNNReal).1).trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwT1_bd zero_le_two)
              zero_le_one).trans_eq (mul_one _))
        have hr1_le : r_ξ1 ≤ r₀ / (4 * (Ne_n + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        calc ‖e (z_tail ε (γ_ε ε) (T + t₀) (w_T ε t₀ (d_s ε t₀)).1 σ.toNNReal)‖
            ≤ Ne_n * (2 * r_ξ1) :=
              ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hz_n hNe_nn)
          _ ≤ (Ne_n + 1) * (2 * (r₀ / (4 * (Ne_n + 1)))) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hr1_le zero_le_two)
                (by positivity) hNe1_pos.le
          _ = r₀ / 2 := by
              field_simp [hNe1_pos.ne']
              ring)
      (fun σ hσ ↦ by
        dsimp only [w_s]
        have hb := (hz_bd_t0 σ.toNNReal).1
        rw [Real.coe_toNNReal σ hσ] at hb
        have hexp_le : Real.exp (-(3 * α₀ / 4) * σ) ≤ Real.exp (-α * σ) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hα_rate hσ)
        have h2 : 2 * |(w_T ε t₀ (d_s ε t₀)).1| * Real.exp (-(3 * α₀ / 4) * σ) ≤
            2 * r_ξ1 * Real.exp (-α * σ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwT1_bd zero_le_two) hexp_le
            (Real.exp_pos _).le (by positivity)
        calc ‖e (z_tail ε (γ_ε ε) (T + t₀) (w_T ε t₀ (d_s ε t₀)).1 σ.toNNReal)‖
            ≤ Ne_n * (2 * r_ξ1 * Real.exp (-α * σ)) :=
              ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hb.trans h2) hNe_nn)
          _ ≤ 2 * (Ne_n + 1) * r_ξ1 * Real.exp (-α * σ) :=
              (mul_le_mul_of_nonneg_right (by linarith : Ne_n ≤ Ne_n + 1)
                (by positivity)).trans_eq (by ring))
      (fun σ hσ ↦ hz_ode_t0 σ hσ)
  · -- Conjunct 2: Bounds and differentiability of `d_s ε`
    intro t₀
    have hd_cs := (hds_Cs t₀).1.trans (mul_le_mul_of_nonneg_right hCs_1 hε.1.le)
    have hd_der := (hds_Cs t₀).2.trans (mul_le_mul_of_nonneg_right hCs_1 hε.1.le)
    have hn_bd : ‖(d_s ε t₀) • n₀‖ ≤ δ₀ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hd_n : |d_s ε t₀| ≤ δ₀ / (2 * (‖n₀‖ + 1)) :=
        (abs_le.2 (hds_in_zero t₀).1).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc |d_s ε t₀| * ‖n₀‖
          ≤ (δ₀ / (2 * (‖n₀‖ + 1))) * (‖n₀‖ + 1) :=
            mul_le_mul hd_n (by linarith) (norm_nonneg n₀) (by positivity)
        _ = δ₀ / 2 := by
            field_simp [hn₀_1_pos.ne']
    exact ⟨hd_cs, hn_bd, (hds_deriv t₀).1, hd_der⟩
  · -- Conjunct 3: Finite-time trajectory `φ_s ε` on `[0, T]`
    intro τ
    have hd_sh : d_s ε τ ∈ Icc (-δ_shoot) δ_shoot :=
      abs_le.1 ((abs_le.2 (hds_in_zero τ).1).trans (min_le_left _ _))
    obtain ⟨h_init, h_bd, h_ode, _⟩ := hφ_sh_main ε hε_sh τ (d_s ε τ) hd_sh
    refine ⟨h_init, hmatch_T τ, fun s hs ↦ ?_, fun s hs ↦ h_ode s hs⟩
    have hd_1 : |d_s ε τ| ≤ C_d * ε := (hds_Cs τ).1
    have hε_pos : 0 < ε := hε.1
    have hstep : C_shoot * (|d_s ε τ| + ε) ≤ C_shoot * (C_d + 2) * ε :=
      (mul_le_mul_of_nonneg_left
        (by linarith only [hd_1, hε_pos] : |d_s ε τ| + ε ≤ (C_d + 2) * ε)
        hC_shoot.le).trans_eq (by ring)
    exact ⟨(h_bd s hs).1.trans (hstep.trans (mul_le_mul_of_nonneg_right hCs_2 hε.1.le)),
      (h_bd s hs).2.trans (min_le_right _ _)⟩
  · -- Conjunct 4: Variational `τ`-derivative `v_sh` on `[0, T]`
    let v_sh : ℝ → ℝ → ℝ × ℝ := fun τ s ↦ Dφ_fn τ (1, deriv (d_s ε) τ) s.toNNReal
    refine ⟨v_sh, fun τ ↦ ?_, fun τ s hs ↦ ?_, fun τ s _ ↦ ?_⟩
    · exact (Dφ_fn τ (1, deriv (d_s ε) τ)).continuous.comp continuous_real_toNNReal
    · have hp_d : HasDerivAt (fun τ' : ℝ ↦ (τ', d_s ε τ')) (1, deriv (d_s ε) τ) τ :=
        (hasDerivAt_id τ).prodMk (hds_deriv τ).1.hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.evalCLM_apply, v_sh] using
        (hDφ_fn τ s hs.1).comp_hasDerivAt τ hp_d
    · have hb := hDφ_fn_bd τ 1 (deriv (d_s ε) τ) s.toNNReal
      rw [abs_one, mul_one] at hb
      have hd_2 : |deriv (d_s ε) τ| ≤ C_d * ε := (hds_Cs τ).2
      have hε_pos : 0 < ε := hε.1
      have hstep : C_shoot * (|deriv (d_s ε) τ| + ε) ≤ C_shoot * (C_d + 2) * ε :=
        (mul_le_mul_of_nonneg_left
          (by linarith only [hd_2, hε_pos] : |deriv (d_s ε) τ| + ε ≤ (C_d + 2) * ε)
          hC_shoot.le).trans_eq (by ring)
      exact hb.trans (hstep.trans (mul_le_mul_of_nonneg_right hCs_2 hε.1.le))
  · -- Conjunct 5: Tail trajectory `w_s ε` and unperturbed comparison on `[0, +∞)`
    intro τ σ hσ
    obtain ⟨hwT_diff, hwT1_bd, _⟩ := hΦ_props ε hε τ (d_s ε τ) (hds_in_zero τ).1
    obtain ⟨hz_bd, _, hz_ode, hz_cmp, _⟩ := hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc)
      (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc) (hγ_d2 ε hε_anc) (T + τ) (w_T ε τ (d_s ε τ)).1
      (abs_le.1 (hwT1_bd.trans hr_ξ1_le))
    have ht1 : 0 ≤ C_shoot * (C_d + 2) := mul_nonneg hC_shoot.le (by linarith)
    have hws_exp : ‖w_s ε τ σ‖ ≤ C_s * Real.exp (-α * σ) := by
      dsimp only [w_s]
      have hb := (hz_bd σ.toNNReal).1
      rw [Real.coe_toNNReal σ hσ] at hb
      have hexp_le : Real.exp (-(3 * α₀ / 4) * σ) ≤ Real.exp (-α * σ) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hα_rate hσ)
      have hz1 : ‖z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 σ.toNNReal‖ ≤
          2 * r_ξ1 * Real.exp (-α * σ) :=
        hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hwT1_bd zero_le_two) hexp_le
          (Real.exp_pos _).le (by positivity))
      have h1 : ‖e (z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 σ.toNNReal)‖ ≤
          (Ne_n + 1) * (2 * r_ξ1) * Real.exp (-α * σ) := by
        calc ‖e _‖ ≤ Ne_n * (2 * r_ξ1 * Real.exp (-α * σ)) :=
              ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hz1 hNe_nn)
          _ ≤ (Ne_n + 1) * (2 * r_ξ1) * Real.exp (-α * σ) :=
              (mul_le_mul_of_nonneg_right (by linarith : Ne_n ≤ Ne_n + 1)
                (by positivity)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right hCs_3 (Real.exp_pos _).le)
    have hws_δ : ‖w_s ε τ σ‖ ≤ δ₀ / 4 :=
      hw_rloc _ ((hz_bd σ.toNNReal).2.trans (by linarith [hr_loc]))
    have hws_cmp : ‖w_s ε τ σ - (u_h (T + σ) - p₀)‖ ≤ C_s * ε * Real.exp (-α * σ) := by
      have hz0_eq := hz_hom_eq 0 σ hσ
      have he_uh : u_h (T + σ) - p₀ = e (z_tail 0 p₀_fn 0 ξ₁_0 σ.toNNReal) := by
        rw [hz0_eq, ContinuousLinearEquiv.apply_symm_apply]
      rw [he_uh]
      dsimp only [w_s]
      rw [← map_sub]
      have hcmp := hz_cmp ξ₁_0 hξ₀_mem σ.toNNReal
      rw [Real.coe_toNNReal σ hσ] at hcmp
      have hw1_sub : |(w_T ε τ (d_s ε τ)).1 - ξ₁_0| + ε ≤ (K_w * (C_d + 1) + 2) * ε := by
        have h1 : |(w_T ε τ (d_s ε τ)).1 - ξ₁_0| ≤ K_w * (|d_s ε τ| + ε) :=
          (le_max_left _ _).trans hwT_diff
        have hd_1 : |d_s ε τ| ≤ C_d * ε := (hds_Cs τ).1
        have hε_pos : 0 < ε := hε.1
        have h2 : K_w * (|d_s ε τ| + ε) ≤ K_w * (C_d + 1) * ε :=
          (mul_le_mul_of_nonneg_left (by linarith only [hd_1] : |d_s ε τ| + ε ≤ (C_d + 1) * ε)
            hKw_pos.le).trans_eq (by ring)
        have h3 := h1.trans h2
        linarith only [h3, hε_pos]
      have h2 : ‖z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 σ.toNNReal -
          z_tail 0 p₀_fn 0 ξ₁_0 σ.toNNReal‖ ≤
          C_tail * (K_w * (C_d + 1) + 2) * ε * Real.exp (-α * σ) :=
        (hcmp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1_sub hC_tail.le)
          (Real.exp_pos _).le)).trans_eq (by ring)
      have hnn : 0 ≤ C_tail * (K_w * (C_d + 1) + 2) * ε * Real.exp (-α * σ) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_tail.le
          (add_nonneg (mul_nonneg hKw_pos.le (by linarith)) zero_le_two)) hε.1.le)
          (Real.exp_pos _).le
      have h1 : ‖e (z_tail ε (γ_ε ε) (T + τ) (w_T ε τ (d_s ε τ)).1 σ.toNNReal -
          z_tail 0 p₀_fn 0 ξ₁_0 σ.toNNReal)‖ ≤
          (Ne_n + 1) * (C_tail * (K_w * (C_d + 1) + 2)) * ε * Real.exp (-α * σ) :=
        (((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left h2 hNe_nn)).trans
          ((mul_le_mul_of_nonneg_right (by linarith : Ne_n ≤ Ne_n + 1) hnn).trans_eq (by ring))
      have hle_big : (Ne_n + 1) * (C_tail * (K_w * (C_d + 1) + 2)) ≤ C_tl_big := by
        have hnes_nn : 0 ≤ Nes_n * (C_shoot * (C_d + 2) + C_γ) :=
          mul_nonneg hNes_nn (add_nonneg ht1 hCγ.le)
        dsimp only [C_tl_big]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith only [hnes_nn]) hC_tail.le) hNe1_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hle_big.trans hCs_4) hε.1.le) (Real.exp_pos _).le)
    have huh_exp : ‖u_h (T + σ) - p₀‖ ≤ C_s * Real.exp (-α * σ) := by
      have hd := (hhom_dec (T + σ)).1
      rw [abs_of_nonneg (by linarith)] at hd
      have hαT_pos : 0 < α * T := mul_pos hα_pos hT_pos
      have hexp_le : Real.exp (-α * (T + σ)) ≤ Real.exp (α * T + -α * σ) :=
        Real.exp_le_exp.2 (by linarith only [hαT_pos])
      have h1 : C_hom * Real.exp (-α * (T + σ)) ≤ C_hom * Real.exp (α * T) * Real.exp (-α * σ) :=
        (mul_le_mul_of_nonneg_left hexp_le hChom_pos.le).trans_eq (by
          rw [Real.exp_add]
          ring)
      exact (hd.trans h1).trans (mul_le_mul_of_nonneg_right hCs_5 (Real.exp_pos _).le)
    have huh_δ : ‖u_h (T + σ) - p₀‖ ≤ δ₀ / 4 :=
      (hu_T_bd σ hσ).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hws_exp, hws_δ, hws_cmp, huh_exp, huh_δ, hz_ode σ hσ⟩
  · -- Conjunct 6: Variational `τ`-derivative `v_tail` on `[0, +∞)`
    have hDz_ex : ∀ τ : ℝ, ∃ Dz : (ℝ × ℝ) →L[ℝ] (ℝ≥0 →ᵇ (ℝ × ℝ)),
        HasFDerivAt (fun p : ℝ × ℝ ↦ z_tail ε (γ_ε ε) p.1 p.2) Dz
          (T + τ, (w_T ε τ (d_s ε τ)).1) ∧
        ∀ δθ δξ : ℝ, ∀ σ : ℝ≥0,
          ‖Dz (δθ, δξ) σ‖ ≤ C_tail * (|δξ| + ε * |δθ|) * Real.exp (-α * (σ : ℝ)) := by
      intro τ
      obtain ⟨_, hwT1_bd, _⟩ := hΦ_props ε hε τ (d_s ε τ) (hds_in_zero τ).1
      obtain ⟨_, _, _, _, Dz, hDz, hDz_bd, _⟩ := hz_main ε hε_tl (γ_ε ε) (hγ_sol ε hε_anc)
        (hγ_bd ε hε_anc) (hγ_d1 ε hε_anc) (hγ_d2 ε hε_anc) (T + τ) (w_T ε τ (d_s ε τ)).1
        (abs_le.1 (hwT1_bd.trans hr_ξ1_le))
      exact ⟨Dz, hDz, hDz_bd⟩
    choose Dz_fn hDz_fn hDz_fn_bd using hDz_ex
    let ξ₁'_fn : ℝ → ℝ := fun τ ↦
      (e.symm (Dφ_fn τ (1, deriv (d_s ε) τ) T.toNNReal -
        (X_H (γ_ε ε (T + τ)) + ε • g (T + τ) (γ_ε ε (T + τ))))).1
    let v_tail : ℝ → ℝ → ℝ × ℝ := fun τ σ ↦
      e (Dz_fn τ (1, ξ₁'_fn τ) σ.toNNReal)
    refine ⟨v_tail, fun τ ↦ ?_, fun τ σ _ ↦ ?_, fun τ σ hσ ↦ ?_⟩
    · exact (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp
        ((Dz_fn τ (1, ξ₁'_fn τ)).continuous.comp continuous_real_toNNReal)
    · have hp_d : HasDerivAt (fun τ' : ℝ ↦ (τ', d_s ε τ')) (1, deriv (d_s ε) τ) τ :=
        (hasDerivAt_id τ).prodMk (hds_deriv τ).1.hasDerivAt
      have hφT_d : HasDerivAt (fun τ' : ℝ ↦ φ_sh ε τ' (d_s ε τ') T)
          (Dφ_fn τ (1, deriv (d_s ε) τ) T.toNNReal) τ := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          BoundedContinuousFunction.evalCLM_apply] using
          (hDφ_fn τ T hT_pos.le).comp_hasDerivAt τ hp_d
      have hγ_d : HasDerivAt (fun τ' : ℝ ↦ γ_ε ε (T + τ'))
          (X_H (γ_ε ε (T + τ)) + ε • g (T + τ) (γ_ε ε (T + τ))) τ :=
        (hγ_sol ε hε_anc (T + τ)).comp_const_add T τ
      have hξ_d : HasDerivAt (fun τ' : ℝ ↦ (w_T ε τ' (d_s ε τ')).1) (ξ₁'_fn τ) τ := by
        simpa only [Function.comp_def, Pi.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_fst', w_T, ξ₁'_fn] using
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ (hφT_d.sub hγ_d)
      have hpair_d : HasDerivAt (fun τ' : ℝ ↦ (T + τ', (w_T ε τ' (d_s ε τ')).1))
          (1, ξ₁'_fn τ) τ :=
        ((hasDerivAt_id τ).const_add T).prodMk hξ_d
      let evσ : (ℝ≥0 →ᵇ (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
        BoundedContinuousFunction.evalCLM ℝ σ.toNNReal
      have hzt_d : HasDerivAt
          (fun τ' : ℝ ↦ z_tail ε (γ_ε ε) (T + τ') (w_T ε τ' (d_s ε τ')).1 σ.toNNReal)
          (Dz_fn τ (1, ξ₁'_fn τ) σ.toNNReal) τ := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, evσ,
          BoundedContinuousFunction.evalCLM_apply] using
          (evσ.hasFDerivAt.comp (T + τ, (w_T ε τ (d_s ε τ)).1) (hDz_fn τ)).comp_hasDerivAt
            τ hpair_d
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, w_s, v_tail] using
        (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hzt_d
    · have ht1 : 0 ≤ C_shoot * (C_d + 2) :=
        mul_nonneg hC_shoot.le (by linarith only [hCd_pos])
      have hε_pos : 0 < ε := hε.1
      have hξ'_bd : |ξ₁'_fn τ| ≤ Nes_n * (C_shoot * (C_d + 2) + C_γ) * ε := by
        have hdu := hDφ_fn_bd τ 1 (deriv (d_s ε) τ) T.toNNReal
        rw [abs_one, mul_one] at hdu
        have hd_2 : |deriv (d_s ε) τ| ≤ C_d * ε := (hds_Cs τ).2
        have hdu' : ‖Dφ_fn τ (1, deriv (d_s ε) τ) T.toNNReal‖ ≤
            C_shoot * (C_d + 2) * ε :=
          hdu.trans ((mul_le_mul_of_nonneg_left
            (by linarith only [hd_2, hε_pos] : |deriv (d_s ε) τ| + ε ≤ (C_d + 2) * ε)
            hC_shoot.le).trans_eq (by ring))
        have hsub : ‖Dφ_fn τ (1, deriv (d_s ε) τ) T.toNNReal -
            (X_H (γ_ε ε (T + τ)) + ε • g (T + τ) (γ_ε ε (T + τ)))‖ ≤
            (C_shoot * (C_d + 2) + C_γ) * ε :=
          ((norm_sub_le _ _).trans (add_le_add hdu' (hγ_d1 ε hε_anc (T + τ)))).trans_eq (by ring)
        exact ((le_max_left _ _).trans
          (((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hsub hNes_nn))).trans_eq (by ring)
      have hdz := hDz_fn_bd τ 1 (ξ₁'_fn τ) σ.toNNReal
      rw [abs_one, mul_one, Real.coe_toNNReal σ hσ] at hdz
      have hdz' : ‖Dz_fn τ (1, ξ₁'_fn τ) σ.toNNReal‖ ≤
          C_tail * (Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2) * ε * Real.exp (-α * σ) := by
        have h1 : |ξ₁'_fn τ| + ε ≤ (Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2) * ε := by
          linarith only [hξ'_bd, hε_pos]
        exact (hdz.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hC_tail.le) (Real.exp_pos _).le)).trans_eq (by ring)
      have hnn : 0 ≤ C_tail * (Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2) * ε *
          Real.exp (-α * σ) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_tail.le
          (add_nonneg (mul_nonneg hNes_nn (add_nonneg ht1 hCγ.le)) zero_le_two)) hε.1.le)
          (Real.exp_pos _).le
      have he_bd : ‖v_tail τ σ‖ ≤
          (Ne_n + 1) * (C_tail * (Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2)) * ε *
            Real.exp (-α * σ) :=
        (((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hdz' hNe_nn)).trans
          ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn).trans_eq
            (by ring))
      have hle_big : (Ne_n + 1) * (C_tail * (Nes_n * (C_shoot * (C_d + 2) + C_γ) + 2)) ≤
          C_tl_big := by
        have hkw_nn : 0 ≤ K_w * (C_d + 1) :=
          mul_nonneg hKw_pos.le (add_nonneg hCd_pos.le zero_le_one)
        dsimp only [C_tl_big]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith only [hkw_nn]) hC_tail.le) hNe1_pos.le
      exact he_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hle_big.trans hCs_4) hε.1.le) (Real.exp_pos _).le)

end Dynamics
