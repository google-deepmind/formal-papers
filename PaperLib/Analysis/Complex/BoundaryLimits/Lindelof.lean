/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Measurable

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Lindelöf's Theorem for Bounded Holomorphic Maps on the Unit Disc

Proves Lindelöf's boundary theorem (`Complex.tendsto_stolz_of_bounded_of_tendsto_curve` and
`Complex.hasAngularLimitAt_of_bounded_of_tendsto_curve`): if `f : ℂ → ℂ` is bounded and holomorphic
on `ball 0 1` and converges along a continuous curve `γ : [0, 1) → ball 0 1` landing at
`ξ ∈ sphere 0 1`, then `f` has the same angular (and in particular radial) limit at `ξ`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate OnePoint Real

namespace Complex

private lemma cayleyRHP_mem_ball {w : ℂ} (hw : 0 < w.re) :
    (1 - w) / (1 + w) ∈ ball (0 : ℂ) 1 := by
  have hden : 1 + w ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hsq : ‖1 + w‖ ^ 2 = ‖1 - w‖ ^ 2 + 4 * w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
      one_re, one_im]; ring
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
  linarith

private lemma cayleyRHP_diffOn :
    DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w) / (1 + w)) {w : ℂ | 0 < w.re} := by
  refine ((differentiableOn_const 1).sub differentiableOn_id).div
    ((differentiableOn_const 1).add differentiableOn_id) fun w hw h ↦ ?_
  have := congrArg Complex.re h; simp at this; linarith [mem_ofPred_eq.mp hw]

private lemma tendsto_diskStolz_of_bounded_of_tendsto_radial {f : ℂ → ℂ} {C : ℝ} {ξ L : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C)
    (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hrad : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L)) :
    ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto f (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 L) := by
  classical
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ1 ▸ one_ne_zero)
  intro α hα ρ hρ
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hseq : ∃ z : ℕ → ℂ, (∀ n, z n ∈ diskStolzAngle α ρ ξ) ∧
      Tendsto z atTop (𝓝 ξ) ∧ ∀ n, ε ≤ dist (f (z n)) L := by
    have hmem : ∀ n : ℕ, ∃ z ∈ diskStolzAngle α ρ ξ,
        z ∈ ball ξ (1 / ((n : ℝ) + 1)) ∧ ε ≤ dist (f z) L := fun n ↦ by
      have hnb : ball ξ (1 / ((n : ℝ) + 1)) ∈ 𝓝[diskStolzAngle α ρ ξ] ξ :=
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by positivity))
      obtain ⟨z, hdist, hz_ball, hz_st⟩ :=
        (hfreq.and_eventually (inter_mem hnb self_mem_nhdsWithin)).exists
      exact ⟨z, hz_st, hz_ball, hdist⟩
    choose z hz_st hz_ball hdist using hmem
    refine ⟨z, hz_st, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_, hdist⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun n hn ↦ lt_trans (hz_ball n) (lt_of_le_of_lt (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
  obtain ⟨z, hz_st, hz_lim, hz_dist⟩ := hseq
  let u : ℕ → ℂ := fun n ↦ (1 - z n / ξ) / (1 + z n / ξ)
  have hu_re : ∀ n, 0 < (u n).re := fun n ↦ by
    have hnorm : ‖z n / ξ‖ < 1 := by
      rw [norm_div, hξ1, div_one]; exact mem_ball_zero_iff.mp (hz_st n).1
    have hden : 1 + z n / ξ ≠ 0 := fun h ↦ by
      have h1 : z n / ξ = -1 := eq_neg_of_add_eq_zero_right h
      rw [h1, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    have hre : (u n).re = (1 - ‖z n / ξ‖ ^ 2) / ‖1 + z n / ξ‖ ^ 2 := by
      dsimp [u]
      rw [div_re, Complex.normSq_eq_norm_sq, ← add_div, sub_re, one_re, add_re, one_re,
        sub_im, one_im, zero_sub, add_im, one_im, zero_add]
      congr 1; simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre]
    exact div_pos (sub_pos.mpr (by nlinarith [norm_nonneg (z n / ξ)]))
      (sq_pos_of_pos (norm_pos_iff.mpr hden))
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ z n / ξ) atTop (𝓝 1) := by
      simpa [div_self hξ0] using hz_lim.div_const ξ
    refine (tendsto_const_nhds.sub h1).div (tendsto_const_nhds.add h1) (by norm_num) |>.trans ?_
    simp
  let t : ℕ → ℝ := fun n ↦ (u n).re
  have ht_pos : ∀ n, 0 < t n := hu_re
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have ht := continuous_re.continuousAt.tendsto.comp hu0
    simpa [Function.comp_def] using ht
  let α' : ℝ := (α + π / 2) / 2
  have hα' : α' ∈ Ioo 0 (π / 2) := by
    dsimp only [α']
    exact ⟨by linarith [hα.1, hα.2], by linarith [hα.2]⟩
  have h1z_ne : ∀ n, 1 - z n / ξ ≠ 0 := fun n h ↦ by
    have h1z : z n / ξ = 1 := (sub_eq_zero.mp h).symm
    have hn1 : ‖z n / ξ‖ < 1 := by
      rw [norm_div, hξ1, div_one]; exact mem_ball_zero_iff.mp (hz_st n).1
    rw [h1z, norm_one] at hn1; exact lt_irrefl 1 hn1
  have hrat_lim : Tendsto (fun n ↦ u n / (1 - z n / ξ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun n ↦ z n / ξ) atTop (𝓝 1) := by
      simpa [div_self hξ0] using hz_lim.div_const ξ
    have hinv : Tendsto (fun n ↦ (1 + z n / ξ)⁻¹) atTop (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have ht := (tendsto_const_nhds.add h1).inv₀ (by norm_num : (1 : ℂ) + 1 ≠ 0)
      rw [show (1 + 1 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num] at ht
      exact ht
    refine hinv.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp [u]; rw [div_div_cancel_left₀ (h1z_ne n)]
  have hu_ang_ev : ∀ᶠ n in atTop, |arg (u n)| < α' := by
    filter_upwards [abs_arg_lt_of_tendsto_posReal (show (0 : ℝ) < 1 / 2 by positivity) hrat_lim
      (Eventually.of_forall h1z_ne) hα.1 hα'.2 (by dsimp only [α']; linarith [hα.2])] with n hn
    exact hn (hz_st n).2.1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_ang_ev
  let y : ℕ → ℝ := fun n ↦ (u (n + N₀)).im / t (n + N₀)
  have hy_bdd : ∀ n, |y n| ≤ Real.tan α' := fun n ↦ by
    have hang := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have habs : |arg (u (n + N₀))| < π / 2 := hang.trans hα'.2
    dsimp [y, t]
    rw [abs_im_div_re_eq_tan_abs_arg (hu_re (n + N₀))]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (arg (u (n + N₀))), Real.pi_pos], habs⟩
      ⟨by linarith [hα'.1, Real.pi_pos], hα'.2⟩ hang.le
  obtain ⟨y₀, _, φ, hφ, hy_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n ↦ mem_Icc.mpr (abs_le.mp (hy_bdd n)))
  let w₀ : ℂ := ⟨1, y₀⟩
  have hw₀_re : 0 < w₀.re := by simp [w₀]
  let F : ℕ → ℂ → ℂ := fun n w ↦ f (ξ * ((1 - (t (φ n + N₀) : ℂ) * w) /
    (1 + (t (φ n + N₀) : ℂ) * w)))
  have hF_maps : ∀ n, ∀ w ∈ {w : ℂ | 0 < w.re},
      ξ * ((1 - (t (φ n + N₀) : ℂ) * w) / (1 + (t (φ n + N₀) : ℂ) * w)) ∈ ball (0 : ℂ) 1 :=
    fun n w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, hξ1, one_mul]
      exact mem_ball_zero_iff.mp (cayleyRHP_mem_ball (by
        simpa using mul_pos (ht_pos (φ n + N₀)) (mem_ofPred_eq.mp hw)))
  have hF_diff : ∀ n, DifferentiableOn ℂ (F n) {w : ℂ | 0 < w.re} := fun n ↦ by
    have hmul : DifferentiableOn ℂ (fun w : ℂ ↦ (t (φ n + N₀) : ℂ) * w) {w : ℂ | 0 < w.re} :=
      (differentiableOn_const _).mul differentiableOn_id
    have hcay : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - (t (φ n + N₀) : ℂ) * w) /
        (1 + (t (φ n + N₀) : ℂ) * w)) {w : ℂ | 0 < w.re} :=
      cayleyRHP_diffOn.comp hmul fun w hw ↦ by
        simpa using mul_pos (ht_pos (φ n + N₀)) (mem_ofPred_eq.mp hw)
    exact hf.comp ((differentiableOn_const ξ).mul hcay) fun w hw ↦ hF_maps n w hw
  have hF_bdd : TauCeti.IsLocallyBoundedOn F {w : ℂ | 0 < w.re} :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n v hv ↦ hM _ (hF_maps n v hv)
  obtain ⟨ψ, g, hψ, hg_diff, hg_conv⟩ :=
    TauCeti.montel (isOpen_lt continuous_const continuous_re) hF_diff hF_bdd
  have hg_real : ∀ s : ℝ, 0 < s → g (s : ℂ) = L := fun s hs ↦ by
    have hF_lim : Tendsto (fun k ↦ F (ψ k) (s : ℂ)) atTop (𝓝 L) := by
      have harg_lim : Tendsto (fun k ↦ (1 - t (φ (ψ k) + N₀) * s) /
          (1 + t (φ (ψ k) + N₀) * s)) atTop (𝓝[<] (1 : ℝ)) := by
        have hts0 : Tendsto (fun k ↦ t (φ (ψ k) + N₀) * s) atTop (𝓝 0) := by
          have hsub : Tendsto (fun k ↦ φ (ψ k) + N₀) atTop atTop :=
            Filter.tendsto_atTop.mpr fun b ↦
              ((hφ.comp hψ).tendsto_atTop.eventually_ge_atTop b).mono fun k hk ↦
                hk.trans (Nat.le_add_right _ _)
          simpa using (ht0.comp hsub).mul_const s
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
        · have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hts0).div
            ((tendsto_const_nhds (x := (1 : ℝ))).add hts0) (by norm_num)
          convert ht using 1
          simp
        · have hpos : 0 < t (φ (ψ k) + N₀) * s := mul_pos (ht_pos _) hs
          change (1 - t (φ (ψ k) + N₀) * s) / (1 + t (φ (ψ k) + N₀) * s) < 1
          rw [div_lt_one (by linarith)]; linarith
      have heq : (fun k ↦ F (ψ k) (s : ℂ)) =
          fun k ↦ f ((((1 - t (φ (ψ k) + N₀) * s) /
            (1 + t (φ (ψ k) + N₀) * s) : ℝ) : ℂ) * ξ) := by
        ext k; dsimp [F]; push_cast; ring_nf
      rw [heq]
      exact hrad.comp harg_lim
    exact tendsto_nhds_unique (hg_conv.tendsto_at (by simpa using hs)) hF_lim
  have hg_const : EqOn g (fun _ ↦ L) {w : ℂ | 0 < w.re} := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    refine (hg_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const
      (convex_halfSpace_gt (𝕜 := ℝ) (f := Complex.re)
        ⟨Complex.add_re, Complex.smul_re⟩ 0).isPreconnected
      (by simp : (1 : ℂ) ∈ {w : ℂ | 0 < w.re}) ?_
    rw [frequently_nhdsWithin_iff]
    have hacc : (1 : ℂ) ∈ closure ((fun s : ℝ ↦ (s : ℂ)) '' Ioo 0 2 \ {1}) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
      have hmin : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (half_pos hδ) (by norm_num)
      let s : ℝ := 1 + min (δ / 2) (1 / 2)
      refine ⟨(s : ℂ), hδV ?_, ⟨s, ⟨by linarith [hmin],
        by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩, rfl⟩, fun h ↦ ?_⟩
      · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, show s - 1 = min (δ / 2) (1 / 2) by dsimp [s]; ring,
          abs_of_pos hmin]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · have hs1 : s = 1 := Complex.ofReal_injective h
        dsimp [s] at hs1; linarith
    refine (mem_closure_iff_frequently.mp hacc).mono fun v hv ↦ ?_
    obtain ⟨⟨s, hs, rfl⟩, hne⟩ := hv
    exact ⟨hg_real s hs.1, hne⟩
  have hw_seq : Tendsto (fun k ↦ u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ)) atTop (𝓝 w₀) := by
    have hsplit : ∀ k, u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ) =
        (1 : ℂ) + (y (φ (ψ k)) : ℂ) * I := fun k ↦ by
      have htne : t (φ (ψ k) + N₀) ≠ 0 := (ht_pos _).ne'
      apply Complex.ext
      · simp [t, div_ofReal_re, div_self htne]
      · simp [y, t, div_ofReal_im]
    simp_rw [hsplit]
    have hw₀_eq : w₀ = (1 : ℂ) + (y₀ : ℂ) * I := Complex.ext (by simp [w₀]) (by simp [w₀])
    rw [hw₀_eq]
    have hcomp : Tendsto (fun k ↦ y (φ (ψ k))) atTop (𝓝 y₀) :=
      hy_lim.comp hψ.tendsto_atTop
    exact tendsto_const_nhds.add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hcomp).mul_const I)
  have hFz_eq : ∀ k, f (z (φ (ψ k) + N₀)) =
      F (ψ k) (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ)) := fun k ↦ by
    dsimp [F]; congr 1
    have htne : (t (φ (ψ k) + N₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos _).ne'
    rw [mul_div_cancel₀ _ htne]
    dsimp [u]
    have hnorm : ‖z (φ (ψ k) + N₀) / ξ‖ < 1 := by
      rw [norm_div, hξ1, div_one]; exact mem_ball_zero_iff.mp (hz_st _).1
    have hadd : 1 + z (φ (ψ k) + N₀) / ξ ≠ 0 := fun h ↦ by
      have h1z : z (φ (ψ k) + N₀) / ξ = -1 := eq_neg_of_add_eq_zero_right h
      rw [h1z, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    have hfrac : (1 - (1 - z (φ (ψ k) + N₀) / ξ) / (1 + z (φ (ψ k) + N₀) / ξ)) /
        (1 + (1 - z (φ (ψ k) + N₀) / ξ) / (1 + z (φ (ψ k) + N₀) / ξ)) =
        z (φ (ψ k) + N₀) / ξ := by
      have hadd' : 1 + (1 - z (φ (ψ k) + N₀) / ξ) / (1 + z (φ (ψ k) + N₀) / ξ) =
          2 / (1 + z (φ (ψ k) + N₀) / ξ) := by
        rw [one_add_div hadd]; ring
      have hsub' : 1 - (1 - z (φ (ψ k) + N₀) / ξ) / (1 + z (φ (ψ k) + N₀) / ξ) =
          2 * (z (φ (ψ k) + N₀) / ξ) / (1 + z (φ (ψ k) + N₀) / ξ) := by
        rw [one_sub_div hadd]; ring
      rw [hsub', hadd', div_div_div_cancel_right₀ hadd, mul_div_cancel_left₀ _ (by norm_num)]
    rw [hfrac, mul_div_cancel₀ _ hξ0]
  have hF_close : Tendsto (fun k ↦ f (z (φ (ψ k) + N₀))) atTop (𝓝 L) := by
    have hK_sub : closedBall w₀ (1 / 2) ⊆ {w : ℂ | 0 < w.re} := fun v hv ↦ by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hv
      have hre : w₀.re - v.re ≤ ‖w₀ - v‖ := by
        simpa [sub_re] using re_le_norm (w₀ - v)
      have hw₀_re1 : w₀.re = 1 := rfl
      rw [hw₀_re1] at hre
      have hv_pos : 0 < v.re := by linarith
      exact hv_pos
    have huc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall w₀ (1 / 2))).mp (hg_conv.mono hK_sub)
    rw [Metric.tendstoUniformlyOn_iff] at huc
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (huc (δ / 2) (half_pos hδ))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (hw_seq.eventually (closedBall_mem_nhds w₀ (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp
      ((hg_diff.continuousOn w₀ hw₀_re).continuousAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds hw₀_re) |>.tendsto.comp hw_seq)
      (δ / 2) (half_pos hδ)
    refine ⟨max K₁ (max K₂ K₃), fun k hk ↦ ?_⟩
    rw [hFz_eq k]
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ))
      (hK₂ k (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hk))
    have h2 := hK₃ k (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hk)
    rw [hg_const hw₀_re] at h2
    calc dist (F (ψ k) (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ))) L
        ≤ dist (F (ψ k) (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ)))
            (g (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ))) +
          dist (g (u (φ (ψ k) + N₀) / (t (φ (ψ k) + N₀) : ℂ))) L := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) h2
      _ = δ := add_halves δ
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hF_close ε hε
  linarith [hk k le_rfl, hz_dist (φ (ψ k) + N₀)]

private lemma isPreconnected_subsingleton_of_subset_range_intCast {S : Set ℝ}
    (hS : IsPreconnected S) (hsub : S ⊆ Set.range ((↑) : ℤ → ℝ)) : S.Subsingleton := by
  intro a ha b hb
  obtain ⟨ka, rfl⟩ := hsub ha
  obtain ⟨kb, rfl⟩ := hsub hb
  by_contra hne
  have hlt : ka < kb ∨ kb < ka := Int.lt_or_lt_of_ne (fun h ↦ hne (congrArg Int.cast h))
  have hinter : ∀ x ∈ S, x < min (ka : ℝ) (kb : ℝ) + 1 / 2 ∨
      min (ka : ℝ) (kb : ℝ) + 1 / 2 < x := fun x hx ↦ by
    obtain ⟨kx, rfl⟩ := hsub hx
    rcases le_or_gt kx (min ka kb) with hle | hgt
    · left
      have h1 : (kx : ℝ) ≤ (min ka kb : ℤ) := Int.cast_le.mpr hle
      have h2 : ((min ka kb : ℤ) : ℝ) = min (ka : ℝ) (kb : ℝ) := Int.cast_min
      linarith
    · right
      have hle : min ka kb + 1 ≤ kx := hgt
      have h1 : ((min ka kb + 1 : ℤ) : ℝ) ≤ (kx : ℝ) := Int.cast_le.mpr hle
      have h2 : ((min ka kb : ℤ) : ℝ) = min (ka : ℝ) (kb : ℝ) := Int.cast_min
      push_cast at h1; linarith
  have hnot := hS.subset_or_subset isOpen_Iio isOpen_Ioi
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1 h2)
    (fun y hy ↦ by simpa [mem_Iio, mem_Ioi] using hinter y hy)
  rcases hlt with h | h
  · have hm : min (ka : ℝ) (kb : ℝ) = (ka : ℝ) := min_eq_left (Int.cast_le.mpr h.le)
    rcases hnot with hL | hR
    · have := hL hb; simp only [mem_Iio] at this
      have : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast (show ka + 1 ≤ kb from h)
      linarith
    · have := hR ha; simp only [mem_Ioi] at this; linarith
  · have hm : min (ka : ℝ) (kb : ℝ) = (kb : ℝ) := min_eq_right (Int.cast_le.mpr h.le)
    rcases hnot with hL | hR
    · have := hL ha; simp only [mem_Iio] at this
      have : (kb : ℝ) + 1 ≤ (ka : ℝ) := by exact_mod_cast (show kb + 1 ≤ ka from h)
      linarith
    · have := hR hb; simp only [mem_Ioi] at this; linarith

private lemma strip_borsuk_separation {x R β : ℝ} (hx0 : 0 < x) (hxR : x < R) (hβ : 0 < β)
    {σ : ℝ → ℂ} (hσ_cont : ContinuousOn σ (Icc 0 1))
    (hσ_re : ∀ s ∈ Icc (0 : ℝ) 1, (σ s).re ∈ Icc 0 R)
    (hσ_im : ∀ s ∈ Icc (0 : ℝ) 1, |(σ s).im| ≤ β)
    (hσ0 : (σ 0).re = 0) (hσ1 : (σ 1).re = R)
    (hx_not : (x : ℂ) ∉ σ '' Icc 0 1) :
    (x : ℂ) ∉ connectedComponentIn
      ((({0} ×ℂ Icc (-β) β) ∪ σ '' Icc 0 1 ∪ ({R} ×ℂ Icc (-β) β)) ∪
      star '' (({0} ×ℂ Icc (-β) β) ∪ σ '' Icc 0 1 ∪ ({R} ×ℂ Icc (-β) β)))ᶜ (-1 : ℂ) := by
  let K₁ : Set ℂ := ({0} ×ℂ Icc (-β) β) ∪ σ '' Icc 0 1 ∪ ({R} ×ℂ Icc (-β) β)
  let K : Set ℂ := K₁ ∪ star '' K₁
  intro hcomp
  have hK₁_cpct : IsCompact K₁ :=
    (((isCompact_singleton.reProdIm isCompact_Icc).union
      (isCompact_Icc.image_of_continuousOn hσ_cont)).union
      (isCompact_singleton.reProdIm isCompact_Icc))
  have hK_closed : IsClosed K :=
    hK₁_cpct.isClosed.union (hK₁_cpct.image continuous_star).isClosed
  have hlog := TauCeti.hasContinuousLogOn_sub_div_sub hK_closed hcomp
  obtain ⟨L, hLc, hLeq⟩ := TauCeti.hasContinuousLogOn_iff.mp hlog
  have h0K : (0 : ℂ) ∈ K₁ := Or.inl (Or.inl ⟨rfl, by simp; linarith⟩)
  have hRK : (R : ℂ) ∈ K₁ := Or.inr ⟨rfl, by simp; linarith⟩
  have hK₁_conn : IsPreconnected K₁ := by
    have hA_eq : ({0} ×ℂ Icc (-β) β) = (fun y : ℝ ↦ (y : ℂ) * I) '' Icc (-β) β := by
      ext z; simp only [mem_reProdIm, mem_singleton_iff, mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z.im, h2, Complex.ext (by simp [h1]) (by simp)⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨by rw [← hzy]; simp, by rw [← hzy]; simpa using hy⟩⟩
    have hC_eq : ({R} ×ℂ Icc (-β) β) = (fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * I) '' Icc (-β) β := by
      ext z; simp only [mem_reProdIm, mem_singleton_iff, mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z.im, h2, Complex.ext (by simp [h1]) (by simp)⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨by rw [← hzy]; simp, by rw [← hzy]; simpa using hy⟩⟩
    have hA : IsPreconnected ({0} ×ℂ Icc (-β) β) := by
      rw [hA_eq]
      exact isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hB : IsPreconnected (σ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image σ hσ_cont
    have hC : IsPreconnected ({R} ×ℂ Icc (-β) β) := by
      rw [hC_eq]; exact isPreconnected_Icc.image _
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hAB : IsPreconnected (({0} ×ℂ Icc (-β) β) ∪ σ '' Icc 0 1) :=
      hA.union' ⟨σ 0, ⟨hσ0, (abs_le.mp (hσ_im 0 ⟨le_rfl, zero_le_one⟩)).1,
        (abs_le.mp (hσ_im 0 ⟨le_rfl, zero_le_one⟩)).2⟩,
        mem_image_of_mem σ ⟨le_rfl, zero_le_one⟩⟩ hB
    exact hAB.union' ⟨σ 1, Or.inr (mem_image_of_mem σ ⟨zero_le_one, le_rfl⟩),
      ⟨hσ1, (abs_le.mp (hσ_im 1 ⟨zero_le_one, le_rfl⟩)).1,
        (abs_le.mp (hσ_im 1 ⟨zero_le_one, le_rfl⟩)).2⟩⟩ hC
  let φ : ℂ → ℝ := fun z ↦ (L z - starRingEnd ℂ (L (star z))).im / (2 * π)
  have hφ_int : ∀ z ∈ K₁, ∃ k : ℤ, φ z = k := fun z hz ↦ by
    have hzK : z ∈ K := Or.inl hz
    have hszK : star z ∈ K := Or.inr ⟨z, hz, rfl⟩
    have hexp : Complex.exp (L z - starRingEnd ℂ (L (star z))) = 1 := by
      have h1 : Complex.exp (L z) = (z - (-1 : ℂ)) / (z - (x : ℂ)) := hLeq z hzK
      have h2 : Complex.exp (L (star z)) = (star z - (-1 : ℂ)) / (star z - (x : ℂ)) := hLeq _ hszK
      have h3 : Complex.exp (starRingEnd ℂ (L (star z))) = (z - (-1 : ℂ)) / (z - (x : ℂ)) := by
        rw [Complex.exp_conj, h2, map_div₀, map_sub, map_sub, map_neg, map_one,
          Complex.conj_ofReal]
        simp
      have hz_ne1 : z - (-1 : ℂ) ≠ 0 := fun h ↦ by
        have hz1 : z = -1 := sub_eq_zero.mp h
        rcases hz with (⟨hre, _⟩ | ⟨s, hs, rfl⟩) | ⟨hre, _⟩
        · have : z.re = 0 := hre; rw [hz1] at this; norm_num at this
        · have := (hσ_re s hs).1; rw [hz1] at this; norm_num at this
        · have : z.re = R := hre; rw [hz1, Complex.neg_re, Complex.one_re] at this; linarith
      have hz_nex : z - (x : ℂ) ≠ 0 := fun h ↦ by
        have hzx : z = (x : ℂ) := sub_eq_zero.mp h
        rcases hz with (⟨hre, _⟩ | ⟨s, hs, hsq⟩) | ⟨hre, _⟩
        · have : z.re = 0 := hre; rw [hzx, Complex.ofReal_re] at this; linarith
        · exact hx_not ⟨s, hs, hsq.trans hzx⟩
        · have : z.re = R := hre; rw [hzx, Complex.ofReal_re] at this; linarith
      rw [Complex.exp_sub, h1, h3, div_self (div_ne_zero hz_ne1 hz_nex)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have him2 : ((k : ℂ) * (2 * π * I)).im = (k : ℝ) * (2 * π) := by
      have : ((k : ℂ) * (2 * π * I)) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
    have him_eq : (L z - starRingEnd ℂ (L (star z))).im = (k : ℝ) * (2 * π) := by
      have := congrArg Complex.im hk
      simpa [him2] using this
    change (L z - starRingEnd ℂ (L (star z))).im / (2 * π) = k
    rw [him_eq, mul_div_cancel_right₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  have hφ_cont : ContinuousOn φ K₁ := by
    have hL1 : ContinuousOn L K₁ := hLc.mono subset_union_left
    have hL2 : ContinuousOn (fun z ↦ L (star z)) K₁ :=
      (hLc.mono subset_union_right).comp continuous_star.continuousOn fun z hz ↦ ⟨z, hz, rfl⟩
    exact (continuous_im.comp_continuousOn
      (hL1.sub (continuous_conj.comp_continuousOn hL2))).div_const _
  have hφ_eq : φ 0 = φ R := by
    have hrange : (φ '' K₁).Subsingleton := by
      refine isPreconnected_subsingleton_of_subset_range_intCast (hK₁_conn.image φ hφ_cont) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := hφ_int z hz
      exact ⟨k, hk.symm⟩
    exact hrange (mem_image_of_mem φ h0K) (mem_image_of_mem φ hRK)
  have h0_exp : Complex.exp (L 0) = (-x⁻¹ : ℝ) := by
    have h := hLeq 0 (Or.inl h0K)
    simpa [div_eq_mul_inv] using h
  have hR_exp : Complex.exp (L R) = (((R + 1) / (R - x) : ℝ) : ℂ) := by
    have h := hLeq R (Or.inl hRK)
    simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_div] using h
  have h0_im : ∃ k₀ : ℤ, (L 0).im = (2 * (k₀ : ℝ) + 1) * π := by
    have hexp1 : Complex.exp ((L 0).im * I - π * I) = 1 := by
      have hre : Real.exp (L 0).re = x⁻¹ := by
        have h := congrArg norm h0_exp
        rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_of_pos (inv_pos.mpr hx0)] at h
        exact h
      have hl : L 0 = (L 0).re + (L 0).im * I := (Complex.re_add_im (L 0)).symm
      have hprod : Complex.exp ((L 0).re : ℂ) * Complex.exp ((L 0).im * I) = -((x⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.exp_add, ← hl]; simpa using h0_exp
      have hre_ne : ((x⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hx0.ne')
      rw [← Complex.ofReal_exp, hre] at hprod
      have him_eq : Complex.exp ((L 0).im * I) = -1 := by
        apply mul_left_cancel₀ hre_ne
        simpa [mul_neg, mul_one] using hprod
      rw [Complex.exp_sub, him_eq, Complex.exp_pi_mul_I, div_self (by norm_num)]
    obtain ⟨k₀, hk₀⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨k₀, ?_⟩
    have him := congrArg Complex.im hk₀
    have him2 : ((k₀ : ℂ) * (2 * π * I)).im = (k₀ : ℝ) * (2 * π) := by
      have : ((k₀ : ℂ) * (2 * π * I)) = (((k₀ : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
    rw [him2] at him
    simp at him
    linarith
  have hR_im : ∃ kR : ℤ, (L R).im = 2 * (kR : ℝ) * π := by
    have hRpos : 0 < (R + 1) / (R - x) := div_pos (by linarith) (sub_pos.mpr hxR)
    have hre : Real.exp (L R).re = (R + 1) / (R - x) := by
      have h := congrArg norm hR_exp
      rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos] at h
      exact h
    have hl : L R = (L R).re + (L R).im * I := (Complex.re_add_im (L R)).symm
    have hprod : Complex.exp ((L R).re : ℂ) * Complex.exp ((L R).im * I) =
        (((R + 1) / (R - x) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← hl]; exact hR_exp
    rw [← Complex.ofReal_exp, hre] at hprod
    have hne : (((R + 1) / (R - x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hexp1 : Complex.exp ((L R).im * I) = 1 := by
      apply mul_left_cancel₀ hne
      simpa [mul_one] using hprod
    obtain ⟨kR, hkR⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨kR, ?_⟩
    have him := congrArg Complex.im hkR
    have him2 : ((kR : ℂ) * (2 * π * I)).im = (kR : ℝ) * (2 * π) := by
      have : ((kR : ℂ) * (2 * π * I)) = (((kR : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
    rw [him2] at him
    simp at him
    linarith
  obtain ⟨k₀, hk₀⟩ := h0_im
  obtain ⟨kR, hkR⟩ := hR_im
  have hφ0 : φ 0 = 2 * (k₀ : ℝ) + 1 := by
    change (L 0 - starRingEnd ℂ (L (star 0))).im / (2 * π) = 2 * (k₀ : ℝ) + 1
    rw [star_zero, sub_im, Complex.conj_im, sub_neg_eq_add, hk₀]
    field_simp [(by positivity : (2 * π : ℝ) ≠ 0)]; ring
  have hφR : φ R = 2 * (kR : ℝ) := by
    change (L R - starRingEnd ℂ (L (star (R : ℂ)))).im / (2 * π) = 2 * (kR : ℝ)
    have hstarR : star (R : ℂ) = (R : ℂ) := by simp
    rw [hstarR, sub_im, Complex.conj_im, sub_neg_eq_add, hkR]
    field_simp [(by positivity : (2 * π : ℝ) ≠ 0)]; ring
  have hint : (2 * k₀ + 1 : ℤ) = 2 * kR := by
    exact_mod_cast (by linarith [hφ_eq, hφ0, hφR] : (2 * (k₀ : ℝ) + 1 = 2 * (kR : ℝ)))
  omega

private lemma strip_max_principle_sq_le {F : ℂ → ℂ} {Γ : ℝ → ℂ} {M₀ ε₀ t₀ x : ℝ}
    (hM₀_pos : 0 < M₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ M₀)
    (hF_diff_strip : DifferentiableOn ℂ F {u : ℂ | |u.im| < π / 2})
    (hF_bdd : ∀ u : ℂ, |u.im| < π / 2 → ‖F u‖ ≤ M₀)
    (hΓ_cont : ContinuousOn Γ (Ico 0 1))
    (hΓ_im : ∀ t ∈ Ico (0 : ℝ) 1, |(Γ t).im| < π / 2)
    (hΓ_re_tendsto : Tendsto (fun t ↦ (Γ t).re) (𝓝[<] 1) atTop)
    (ht₀_mem : t₀ ∈ Ico (0 : ℝ) 1) (ht₀_F : ∀ t ∈ Ico t₀ 1, ‖F (Γ t)‖ ≤ ε₀)
    (hAx : M₀ * (π / 2) / ε₀ < x - (Γ t₀).re) :
    ‖F (x : ℂ)‖ ^ 2 ≤ 2 * M₀ * ε₀ := by
  let A : ℝ := M₀ * (π / 2) / ε₀
  have hA_pos : 0 < A := by positivity
  let u₀ : ℝ := (Γ t₀).re
  let x' : ℝ := x - u₀
  have hAx' : A < x' := hAx
  have hx' : 0 < x' := lt_trans hA_pos hAx'
  by_contra hnot
  push Not at hnot
  have hlim_δ : Tendsto (fun δ : ℝ ↦ (2 * M₀ * ε₀) * Real.exp (δ * x')) (𝓝 0)
      (𝓝 (2 * M₀ * ε₀)) := by
    simpa using (tendsto_const_nhds (x := 2 * M₀ * ε₀)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const x'))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ > 0, (2 * M₀ * ε₀) * Real.exp (δ * x') < ‖F (x : ℂ)‖ ^ 2 := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hlim_δ.eventually (Iio_mem_nhds hnot))
    exact ⟨r / 2, half_pos hr, hr_sub (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)⟩
  have hexp_neg : Tendsto (fun R : ℝ ↦ M₀ ^ 2 * Real.exp (-δ * R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -δ * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hδ_pos) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hexp_neg.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < M₀ * ε₀)))
  have hΓ_shift : Tendsto (fun t ↦ (Γ t).re - u₀) (𝓝[<] 1) atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      (hΓ_re_tendsto.eventually_ge_atTop (b + u₀)).mono fun t ht ↦ by linarith
  obtain ⟨a₁, ha₁, ha₁_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((hΓ_shift.eventually (Ioi_mem_atTop (max x' R₀))).and (Ico_mem_nhdsLT zero_lt_one))
  let t₁ : ℝ := max t₀ ((a₁ + 1) / 2)
  have ht₁_mem : t₁ ∈ Ico t₀ 1 := by
    dsimp [t₁]
    exact ⟨le_max_left _ _, max_lt ht₀_mem.2 (by linarith [show a₁ < 1 from ha₁])⟩
  have ht₁_a : t₁ ∈ Ioo a₁ 1 := by
    dsimp [t₁]
    exact ⟨lt_of_lt_of_le (by linarith [show a₁ < 1 from ha₁]) (le_max_right _ _), ht₁_mem.2⟩
  let R : ℝ := (Γ t₁).re - u₀
  have hR_gt : max x' R₀ < R := (ha₁_sub ht₁_a).1
  have hxR : x' < R := lt_of_le_of_lt (le_max_left _ _) hR_gt
  have hRR₀ : R₀ ≤ R := (le_max_right _ _).trans hR_gt.le
  have hR_bound : M₀ ^ 2 * Real.exp (-δ * R) ≤ M₀ * ε₀ := hR₀ R hRR₀
  have hcompact_Icc : IsCompact (Icc t₀ t₁) := isCompact_Icc
  have hsub_Ico : Icc t₀ t₁ ⊆ Ico 0 1 := fun t ht ↦
    ⟨ht₀_mem.1.trans ht.1, ht.2.trans_lt ht₁_mem.2⟩
  have hcont_re : ContinuousOn (fun t ↦ (Γ t).re) (Icc t₀ t₁) :=
    continuous_re.continuousOn.comp (hΓ_cont.mono hsub_Ico) (mapsTo_univ _ _)
  let S₀ : Set ℝ := {t ∈ Icc t₀ t₁ | (Γ t).re ≤ u₀}
  have hS₀_cpct : IsCompact S₀ := hcompact_Icc.of_isClosed_subset
    (hcont_re.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ ht ↦ ht.1)
  have hS₀_ne : S₀.Nonempty := ⟨t₀, ⟨le_rfl, ht₁_mem.1⟩, le_rfl⟩
  obtain ⟨t_a, ht_a_mem, ht_a_max⟩ := hS₀_cpct.exists_isMaxOn hS₀_ne continuousOn_id
  have hta_lt_t1 : t_a < t₁ := by
    rcases eq_or_lt_of_le ht_a_mem.1.2 with heq | hlt
    · exfalso; have hle := ht_a_mem.2; rw [heq] at hle; dsimp [R, u₀] at hxR; linarith
    · exact hlt
  have hta_re : (Γ t_a).re = u₀ := by
    refine le_antisymm ht_a_mem.2 (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousWithinAt_iff.mp (hcont_re t_a ht_a_mem.1)
      (u₀ - (Γ t_a).re) (sub_pos.mpr hlt)
    let t' : ℝ := min t₁ (t_a + δ₁ / 2)
    have ht'_mem : t' ∈ Icc t₀ t₁ := ⟨ht_a_mem.1.1.trans (le_min hta_lt_t1.le (by linarith)),
      min_le_left _ _⟩
    have ht'_dist : dist t' t_a < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min hta_lt_t1.le (by linarith)))]
      linarith [min_le_right t₁ (t_a + δ₁ / 2)]
    have ht'_re : (Γ t').re < u₀ := by
      have := hδ₁_sub ht'_mem ht'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
    have ht'_le : t' ≤ t_a := ht_a_max ⟨ht'_mem, ht'_re.le⟩
    have hlt' : t_a < t' := lt_min hta_lt_t1 (by linarith)
    linarith
  have h_gt_u0 : ∀ t ∈ Ioc t_a t₁, u₀ < (Γ t).re := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (ht_a_max ⟨⟨ht_a_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) ht.1
  let S₁ : Set ℝ := {t ∈ Icc t_a t₁ | u₀ + R ≤ (Γ t).re}
  have hS₁_cpct : IsCompact S₁ := isCompact_Icc.of_isClosed_subset
    ((hcont_re.mono (Icc_subset_Icc_left ht_a_mem.1.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) (fun _ ht ↦ ht.1)
  have hS₁_ne : S₁.Nonempty := ⟨t₁, ⟨hta_lt_t1.le, le_rfl⟩, by dsimp [R, u₀]; linarith⟩
  obtain ⟨t_b, ht_b_mem, ht_b_min⟩ := hS₁_cpct.exists_isMinOn hS₁_ne continuousOn_id
  have hta_lt_tb : t_a < t_b := by
    rcases eq_or_lt_of_le ht_b_mem.1.1 with heq | hlt
    · exfalso; have hge := ht_b_mem.2; rw [← heq, hta_re] at hge; linarith [hx'.trans hxR]
    · exact hlt
  have htb_re : (Γ t_b).re = u₀ + R := by
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) ht_b_mem.2
    have htb_in : t_b ∈ Icc t₀ t₁ := ⟨ht_a_mem.1.1.trans ht_b_mem.1.1, ht_b_mem.1.2⟩
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousWithinAt_iff.mp (hcont_re t_b htb_in)
      ((Γ t_b).re - (u₀ + R)) (sub_pos.mpr hgt)
    let t' : ℝ := max t_a (t_b - δ₁ / 2)
    have ht'_mem : t' ∈ Icc t₀ t₁ := ⟨ht_a_mem.1.1.trans (le_max_left _ _),
      max_le hta_lt_t1.le (by linarith [ht_b_mem.1.2, hδ₁])⟩
    have ht'_dist : dist t' t_b < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (max_le hta_lt_tb.le (by linarith)))]
      linarith [le_max_right t_a (t_b - δ₁ / 2)]
    have ht'_re : u₀ + R < (Γ t').re := by
      have := hδ₁_sub ht'_mem ht'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
    have ht'_ge : t_b ≤ t' := ht_b_min ⟨⟨le_max_left _ _, ht'_mem.2⟩, ht'_re.le⟩
    have hlt' : t' < t_b := max_lt hta_lt_tb (by linarith)
    linarith
  have h_range_re : ∀ t ∈ Icc t_a t_b, (Γ t).re - u₀ ∈ Icc 0 R := fun t ht ↦ by
    constructor
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [hta_re, sub_self]
      · exact (sub_pos.mpr (h_gt_u0 t ⟨hlt, ht.2.trans ht_b_mem.1.2⟩)).le
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [htb_re]; ring_nf; exact le_rfl
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge (ht_b_min ⟨⟨ht.1, ht.2.trans ht_b_mem.1.2⟩, by linarith⟩) hlt
  let σ : ℝ → ℂ := fun s ↦ Γ (t_a + s * (t_b - t_a)) - (u₀ : ℂ)
  have hσ_map : MapsTo (fun s : ℝ ↦ t_a + s * (t_b - t_a)) (Icc 0 1) (Icc t_a t_b) :=
    fun s hs ↦ ⟨by nlinarith [hs.1, hta_lt_tb], by nlinarith [hs.2, hta_lt_tb]⟩
  have hσ_cont : ContinuousOn σ (Icc 0 1) := by
    have hsub_ab : Icc t_a t_b ⊆ Ico 0 1 := fun t ht ↦
      ⟨ht₀_mem.1.trans (ht_a_mem.1.1.trans ht.1), (ht.2.trans ht_b_mem.1.2).trans_lt ht₁_mem.2⟩
    exact ((hΓ_cont.mono hsub_ab).comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      hσ_map).sub continuousOn_const
  have hσ_re : ∀ s ∈ Icc (0 : ℝ) 1, (σ s).re ∈ Icc 0 R := fun s hs ↦ by
    simpa [σ] using h_range_re _ (hσ_map hs)
  have hσ_im : ∀ s ∈ Icc (0 : ℝ) 1, |(σ s).im| < π / 2 := fun s hs ↦ by
    have ht_ico : t_a + s * (t_b - t_a) ∈ Ico (0 : ℝ) 1 :=
      ⟨ht₀_mem.1.trans (ht_a_mem.1.1.trans (hσ_map hs).1),
       ((hσ_map hs).2.trans ht_b_mem.1.2).trans_lt ht₁_mem.2⟩
    simpa [σ] using hΓ_im _ ht_ico
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_im.abs.continuousOn.comp hσ_cont (mapsTo_univ _ _))
  let β : ℝ := max |(σ s₀).im| (π / 4)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hβ_lt : β < π / 2 := max_lt (hσ_im s₀ hs₀_mem) (by linarith [Real.pi_pos])
  have hσ_im_le : ∀ s ∈ Icc (0 : ℝ) 1, |(σ s).im| ≤ β := fun s hs ↦
    (hs₀_max hs).trans (le_max_left _ _)
  have hσ0 : (σ 0).re = 0 := by simp [σ, hta_re]
  have hσ1 : (σ 1).re = R := by simp [σ, htb_re]
  have hx_not : (x' : ℂ) ∉ σ '' Icc 0 1 := by
    rintro ⟨s, hs, hsq⟩
    have hts : t_a + s * (t_b - t_a) ∈ Ico t₀ 1 :=
      ⟨ht_a_mem.1.1.trans (hσ_map hs).1, ((hσ_map hs).2.trans ht_b_mem.1.2).trans_lt ht₁_mem.2⟩
    have h1 : F (x : ℂ) = F (Γ (t_a + s * (t_b - t_a))) := by
      have : (x : ℂ) = Γ (t_a + s * (t_b - t_a)) := by
        have := congrArg (· + (u₀ : ℂ)) hsq
        simpa [σ, x'] using this.symm
      rw [this]
    have hnorm_le := ht₀_F _ hts
    rw [← h1] at hnorm_le
    have hsq_le : ‖F (x : ℂ)‖ ^ 2 ≤ 2 * M₀ * ε₀ := by
      nlinarith [norm_nonneg (F (x : ℂ)), hε₀_le, hε₀.le]
    linarith
  have hnot_comp := strip_borsuk_separation hx' hxR hβ_pos hσ_cont hσ_re hσ_im_le hσ0 hσ1 hx_not
  let G : ℂ → ℂ := fun w ↦ F (w + (u₀ : ℂ))
  let G_refl : ℂ → ℂ := fun w ↦ star (G (star w))
  let H : ℂ → ℂ := fun w ↦ G w * G_refl w * (w / (w + (A : ℂ))) * Complex.exp (-(δ : ℂ) * w)
  let K₁ : Set ℂ := ({0} ×ℂ Icc (-β) β) ∪ σ '' Icc 0 1 ∪ ({R} ×ℂ Icc (-β) β)
  let K : Set ℂ := K₁ ∪ star '' K₁
  let V : Set ℂ := connectedComponentIn Kᶜ (x' : ℂ)
  have hK₁_cpct : IsCompact K₁ :=
    (((isCompact_singleton.reProdIm isCompact_Icc).union
      (isCompact_Icc.image_of_continuousOn hσ_cont)).union
      (isCompact_singleton.reProdIm isCompact_Icc))
  have hK_cpct : IsCompact K := hK₁_cpct.union (hK₁_cpct.image continuous_star)
  have hK_closed : IsClosed K := hK_cpct.isClosed
  have hx'_not_K : (x' : ℂ) ∉ K := by
    rintro (((⟨hre, _⟩ | hmem) | ⟨hre, _⟩) | ⟨z, hz, hsz⟩)
    · have : (x' : ℂ).re = 0 := hre; simp at this; linarith
    · exact hx_not hmem
    · have : (x' : ℂ).re = R := hre; simp at this; linarith
    · have hzx : z = (x' : ℂ) := by simpa using congrArg star hsz
      rcases hz with (⟨hre, _⟩ | hmem) | ⟨hre, _⟩
      · have : z.re = 0 := hre; rw [hzx] at this; simp at this; linarith
      · exact hx_not (hzx ▸ hmem)
      · have : z.re = R := hre; rw [hzx] at this; simp at this; linarith
  let Ext : Set ℂ := {w : ℂ | w.re < 0} ∪ {w : ℂ | R < w.re} ∪
    {w : ℂ | β < w.im} ∪ {w : ℂ | w.im < -β}
  have hExt_conn : IsPreconnected Ext := by
    have h1 : IsPreconnected {w : ℂ | w.re < 0} :=
      (convex_halfSpace_lt (𝕜 := ℝ) (f := Complex.re)
        ⟨Complex.add_re, Complex.smul_re⟩ 0).isPreconnected
    have h2 : IsPreconnected {w : ℂ | R < w.re} :=
      (convex_halfSpace_gt (𝕜 := ℝ) (f := Complex.re)
        ⟨Complex.add_re, Complex.smul_re⟩ R).isPreconnected
    have h3 : IsPreconnected {w : ℂ | β < w.im} :=
      (convex_halfSpace_gt (𝕜 := ℝ) (f := Complex.im)
        ⟨Complex.add_im, Complex.smul_im⟩ β).isPreconnected
    have h4 : IsPreconnected {w : ℂ | w.im < -β} :=
      (convex_halfSpace_lt (𝕜 := ℝ) (f := Complex.im)
        ⟨Complex.add_im, Complex.smul_im⟩ (-β)).isPreconnected
    have h13 : IsPreconnected ({w : ℂ | w.re < 0} ∪ {w : ℂ | β < w.im}) :=
      h1.union' ⟨⟨-1, β + 1⟩, by simp, by simp⟩ h3
    have h132 : IsPreconnected (({w : ℂ | w.re < 0} ∪ {w : ℂ | β < w.im}) ∪
        {w : ℂ | R < w.re}) :=
      h13.union' ⟨⟨R + 1, β + 1⟩, Or.inr (by simp), by simp⟩ h2
    have heq : Ext = (({w : ℂ | w.re < 0} ∪ {w : ℂ | β < w.im}) ∪
        {w : ℂ | R < w.re}) ∪ {w : ℂ | w.im < -β} := by ext w; simp [Ext]; tauto
    rw [heq]
    exact h132.union' ⟨⟨-1, -(β + 1)⟩, Or.inl (Or.inl (by simp)), by simp⟩ h4
  have hK_in_box : K ⊆ Icc (0 : ℝ) R ×ℂ Icc (-β) β := by
    have hK₁_sub : K₁ ⊆ Icc (0 : ℝ) R ×ℂ Icc (-β) β := by
      rintro w ((⟨hre, him⟩ | ⟨s, hs, rfl⟩) | ⟨hre, him⟩)
      · exact ⟨⟨by rw [hre], by rw [hre]; linarith⟩, him⟩
      · exact ⟨hσ_re s hs, abs_le.mp (hσ_im_le s hs)⟩
      · exact ⟨⟨by rw [hre]; linarith, by rw [hre]⟩, him⟩
    rintro w (hw | ⟨z, hz, rfl⟩)
    · exact hK₁_sub hw
    · have hzb := hK₁_sub hz
      exact ⟨by simpa using hzb.1, ⟨by simp; linarith [hzb.2.2], by simp; linarith [hzb.2.1]⟩⟩
  have hExt_disj : Ext ⊆ Kᶜ := fun w hw hwK ↦ by
    have hbox := hK_in_box hwK
    simp only [mem_reProdIm, mem_Icc] at hbox
    rcases hw with ((h | h) | h) | h
    · dsimp at h; linarith [hbox.1.1]
    · dsimp at h; linarith [hbox.1.2]
    · dsimp at h; linarith [hbox.2.2]
    · dsimp at h; linarith [hbox.2.1]
  have hExt_sub : Ext ⊆ connectedComponentIn Kᶜ (-1 : ℂ) :=
    hExt_conn.subset_connectedComponentIn (Or.inl (Or.inl (Or.inl (by simp)))) hExt_disj
  have hV_disj : Disjoint V Ext := by
    rw [Set.disjoint_left]
    intro w hwV hwExt
    have hw1 : w ∈ connectedComponentIn Kᶜ (-1 : ℂ) := hExt_sub hwExt
    have hcomp_eq : connectedComponentIn Kᶜ (x' : ℂ) = connectedComponentIn Kᶜ (-1 : ℂ) :=
      connectedComponentIn_eq hwV |>.trans (connectedComponentIn_eq hw1).symm
    exact hnot_comp (hcomp_eq ▸ mem_connectedComponentIn (by simpa using hx'_not_K))
  have hV_sub_strip : V ⊆ Icc (0 : ℝ) R ×ℂ Icc (-β) β := fun w hw ↦ by
    have h1 : ¬ w.re < 0 := fun h ↦ Set.disjoint_left.mp hV_disj hw (Or.inl (Or.inl (Or.inl h)))
    have h2 : ¬ R < w.re := fun h ↦ Set.disjoint_left.mp hV_disj hw (Or.inl (Or.inl (Or.inr h)))
    have h3 : ¬ β < w.im := fun h ↦ Set.disjoint_left.mp hV_disj hw (Or.inl (Or.inr h))
    have h4 : ¬ w.im < -β := fun h ↦ Set.disjoint_left.mp hV_disj hw (Or.inr h)
    exact ⟨⟨not_lt.mp h1, not_lt.mp h2⟩, ⟨not_lt.mp h4, not_lt.mp h3⟩⟩
  have hV_cl_sub_box : closure V ⊆ Icc (0 : ℝ) R ×ℂ Icc (-β) β :=
    closure_minimal hV_sub_strip (isClosed_Icc.reProdIm isClosed_Icc)
  have hbox_sub_open : Icc (0 : ℝ) R ×ℂ Icc (-β) β ⊆ {w : ℂ | |w.im| < π / 2} := fun w hw ↦ by
    rcases mem_Icc.mp (mem_reProdIm.mp hw).2 with ⟨h2l, h2r⟩
    refine mem_ofPred_eq.mpr (abs_lt.mpr ⟨?_, ?_⟩)
    · linarith [h2l, hβ_lt]
    · linarith [h2r, hβ_lt]
  have hV_open : IsOpen V := hK_closed.isOpen_compl.connectedComponentIn
  have hV_bdd : Bornology.IsBounded V :=
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset hV_sub_strip
  have hV_fr : frontier V ⊆ K := by
    intro w hw
    by_contra hwK
    have hnot_in : w ∉ V := fun hwV ↦ (hV_open.frontier_eq.subset hw).2 hwV
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl w hwK
    have hball_sub : ball w r ⊆ connectedComponentIn Kᶜ w :=
      (convex_ball w r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hr_sub
    obtain ⟨y, hyV, hy_ball⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hw) r hr
    have hy_comp : y ∈ connectedComponentIn Kᶜ w :=
      hball_sub (by simpa [mem_ball, dist_comm] using hy_ball)
    have hyV' : y ∈ connectedComponentIn Kᶜ (x' : ℂ) := hyV
    have hcomp_eq : connectedComponentIn Kᶜ w = connectedComponentIn Kᶜ (x' : ℂ) :=
      (connectedComponentIn_eq hy_comp).trans (connectedComponentIn_eq hyV').symm
    have hwV : w ∈ connectedComponentIn Kᶜ (x' : ℂ) := by
      rw [← hcomp_eq]
      exact mem_connectedComponentIn hwK
    exact hnot_in hwV
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | |w.im| < π / 2} := by
    refine hF_diff_strip.comp (differentiableOn_id.add (differentiableOn_const _)) fun w hw ↦ ?_
    simpa using mem_ofPred_eq.mp hw
  have hG_refl_diff : DifferentiableOn ℂ G_refl {w : ℂ | |w.im| < π / 2} := by
    intro w hw
    have hsw : star w ∈ {w : ℂ | |w.im| < π / 2} := by simpa [abs_neg] using mem_ofPred_eq.mp hw
    have hda : DifferentiableAt ℂ G (star w) :=
      hG_diff.differentiableAt ((isOpen_lt continuous_im.abs continuous_const).mem_nhds hsw)
    have hrefl : HasDerivAt G_refl (star (deriv G (star w))) w := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hst : Tendsto star (𝓝[≠] w) (𝓝[≠] (star w)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨continuous_star.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun z hz h ↦ hz (star_injective h)⟩
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt).comp hst
      refine (continuous_star.continuousAt.tendsto.comp hslope).congr fun z ↦ ?_
      simp [G_refl, slope_def_module, smul_eq_mul]
    exact hrefl.differentiableAt.differentiableWithinAt
  have hH_diff_open : DifferentiableOn ℂ H ({w : ℂ | |w.im| < π / 2} ∩ {w : ℂ | 0 ≤ w.re}) := by
    refine (((hG_diff.mono inter_subset_left).mul (hG_refl_diff.mono inter_subset_left)).mul
      (differentiableOn_id.div (differentiableOn_id.add (differentiableOn_const _))
        fun w hw h ↦ ?_)).mul
      (differentiableOn_const _ |>.mul differentiableOn_id).cexp
    have := congrArg Complex.re h; simp at this; linarith [mem_ofPred_eq.mp hw.2]
  have hV_sub_dom : V ⊆ {w : ℂ | |w.im| < π / 2} ∩ {w : ℂ | 0 ≤ w.re} := fun w hw ↦
    ⟨hbox_sub_open (hV_sub_strip hw), (hV_sub_strip hw).1.1⟩
  have hV_cl_dom : closure V ⊆ {w : ℂ | |w.im| < π / 2} ∩ {w : ℂ | 0 ≤ w.re} := fun w hw ↦
    ⟨hbox_sub_open (hV_cl_sub_box hw), (hV_cl_sub_box hw).1.1⟩
  have hH_diff : DiffContOnCl ℂ H V :=
    ⟨hH_diff_open.mono hV_sub_dom, hH_diff_open.continuousOn.mono hV_cl_dom⟩
  have hH_fr_le : ∀ w ∈ frontier V, ‖H w‖ ≤ M₀ * ε₀ := fun w hw ↦ by
    have hwK := hV_fr hw
    have hG_norm : ∀ z : ℂ, |z.im| < π / 2 → ‖G z‖ ≤ M₀ := fun z hz ↦
      hF_bdd (z + (u₀ : ℂ)) (by simpa using hz)
    have hGr_norm : ∀ z : ℂ, |z.im| < π / 2 → ‖G_refl z‖ ≤ M₀ := fun z hz ↦ by
      dsimp [G_refl]; rw [Complex.norm_conj]; exact hG_norm (star z) (by simpa [abs_neg] using hz)
    have hfrac_le1 : ∀ z : ℂ, 0 ≤ z.re → ‖z / (z + (A : ℂ))‖ ≤ 1 := fun z hz ↦ by
      have hden : z + (A : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hsq : ‖z + (A : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * A * z.re + A ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
          add_zero]; ring
      rw [norm_div, div_le_one (norm_pos_iff.mpr hden),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
      nlinarith [sq_nonneg A, mul_nonneg (mul_nonneg zero_le_two hA_pos.le) hz]
    have hexp_le1 : ∀ z : ℂ, 0 ≤ z.re → ‖Complex.exp (-(δ : ℂ) * z)‖ ≤ 1 := fun z hz ↦ by
      rw [Complex.norm_exp]; simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hbound_pt : ∀ z ∈ K₁, ‖H z‖ ≤ M₀ * ε₀ ∧ ‖H (star z)‖ ≤ M₀ * ε₀ := fun z hz ↦ by
      have hz_box := hK_in_box (Or.inl hz)
      have hz_strip : |z.im| < π / 2 := hbox_sub_open hz_box
      have hsz_strip : |(star z).im| < π / 2 := by simpa [abs_neg] using hz_strip
      have hre_nn : 0 ≤ z.re := hz_box.1.1
      have hsz_re_nn : 0 ≤ (star z).re := by simpa using hre_nn
      rcases hz with (⟨hre0, him_le⟩ | ⟨s, hs, rfl⟩) | ⟨hreR, _⟩
      · have hz_norm : ‖z‖ ≤ π / 2 := by
          have hz0 : z = ((z.im : ℝ) : ℂ) * I := Complex.ext (by simpa using hre0) (by simp)
          rw [hz0, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
          exact (abs_le.mpr ⟨by linarith [him_le.1], by linarith [him_le.2]⟩).trans hβ_lt.le
        have hden_ge : A ≤ ‖z + (A : ℂ)‖ := by
          calc A = (z + (A : ℂ)).re := by simp [show z.re = 0 from hre0]
            _ ≤ ‖z + (A : ℂ)‖ := re_le_norm _
        have hfrac : ‖z / (z + (A : ℂ))‖ ≤ (π / 2) / A := by
          rw [norm_div]; exact div_le_div₀ (by positivity) hz_norm hA_pos hden_ge
        have hsz_norm : ‖star z‖ ≤ π / 2 := by simpa using hz_norm
        have hsden_ge : A ≤ ‖star z + (A : ℂ)‖ := by
          calc A = (star z + (A : ℂ)).re := by simp [show z.re = 0 from hre0]
            _ ≤ ‖star z + (A : ℂ)‖ := re_le_norm _
        have hsfrac : ‖star z / (star z + (A : ℂ))‖ ≤ (π / 2) / A := by
          rw [norm_div]; exact div_le_div₀ (by positivity) hsz_norm hA_pos hsden_ge
        have hprod_A : M₀ * (π / 2) / A = ε₀ := by dsimp [A]; field_simp [hM₀_pos.ne', hε₀.ne']
        have hnn_frac : 0 ≤ (π / 2) / A := by positivity
        have hG1 : ‖G z‖ ≤ M₀ := hG_norm z hz_strip
        have hGr1 : ‖G_refl z‖ ≤ M₀ := hGr_norm z hz_strip
        have hE1 : ‖Complex.exp (-(δ : ℂ) * z)‖ ≤ 1 := hexp_le1 z hre_nn
        have hGs1 : ‖G (star z)‖ ≤ M₀ := hG_norm _ hsz_strip
        have hGrs1 : ‖G_refl (star z)‖ ≤ M₀ := hGr_norm _ hsz_strip
        have hEs1 : ‖Complex.exp (-(δ : ℂ) * star z)‖ ≤ 1 := hexp_le1 _ hsz_re_nn
        constructor
        · calc ‖H z‖
              = ‖G z‖ * ‖G_refl z‖ * ‖z / (z + (A : ℂ))‖ * ‖Complex.exp (-(δ : ℂ) * z)‖ := by
                simp only [H, norm_mul]
            _ ≤ M₀ * M₀ * ((π / 2) / A) * 1 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hG1 hGr1 (norm_nonneg _) hM₀_pos.le)
                  hfrac (norm_nonneg _) (by positivity)) hE1 (norm_nonneg _) (by positivity)
            _ = M₀ * ε₀ := by rw [← hprod_A]; ring
        · calc ‖H (star z)‖
              = ‖G (star z)‖ * ‖G_refl (star z)‖ * ‖star z / (star z + (A : ℂ))‖ *
                  ‖Complex.exp (-(δ : ℂ) * star z)‖ := by simp only [H, norm_mul]
            _ ≤ M₀ * M₀ * ((π / 2) / A) * 1 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hGs1 hGrs1 (norm_nonneg _) hM₀_pos.le)
                  hsfrac (norm_nonneg _) (by positivity)) hEs1 (norm_nonneg _) (by positivity)
            _ = M₀ * ε₀ := by rw [← hprod_A]; ring
      · have hts : t_a + s * (t_b - t_a) ∈ Ico t₀ 1 :=
          ⟨ht_a_mem.1.1.trans (hσ_map hs).1,
           ((hσ_map hs).2.trans ht_b_mem.1.2).trans_lt ht₁_mem.2⟩
        have hGσ : ‖G (σ s)‖ ≤ ε₀ := by
          have heq : G (σ s) = F (Γ (t_a + s * (t_b - t_a))) := by
            dsimp [G, σ]; congr 1; ring
          rw [heq]; exact ht₀_F _ hts
        have hGr_sσ : ‖G_refl (star (σ s))‖ ≤ ε₀ := by
          dsimp [G_refl]; rw [Complex.conj_conj, Complex.norm_conj]; exact hGσ
        have hGrσ : ‖G_refl (σ s)‖ ≤ M₀ := hGr_norm _ hz_strip
        have hGsσ : ‖G (star (σ s))‖ ≤ M₀ := hG_norm _ hsz_strip
        have hf1 : ‖σ s / (σ s + (A : ℂ))‖ ≤ 1 := hfrac_le1 _ hre_nn
        have hsf1 : ‖star (σ s) / (star (σ s) + (A : ℂ))‖ ≤ 1 := hfrac_le1 _ hsz_re_nn
        have he1 : ‖Complex.exp (-(δ : ℂ) * σ s)‖ ≤ 1 := hexp_le1 _ hre_nn
        have hse1 : ‖Complex.exp (-(δ : ℂ) * star (σ s))‖ ≤ 1 := hexp_le1 _ hsz_re_nn
        constructor
        · calc ‖H (σ s)‖ = ‖G (σ s)‖ * ‖G_refl (σ s)‖ * ‖σ s / (σ s + (A : ℂ))‖ *
                ‖Complex.exp (-(δ : ℂ) * σ s)‖ := by simp only [H, norm_mul]
            _ ≤ ε₀ * M₀ * 1 * 1 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hGσ hGrσ (norm_nonneg _) hε₀.le)
                  hf1 (norm_nonneg _) (by positivity)) he1 (norm_nonneg _) (by positivity)
            _ = M₀ * ε₀ := by ring
        · calc ‖H (star (σ s))‖ = ‖G (star (σ s))‖ * ‖G_refl (star (σ s))‖ *
                ‖star (σ s) / (star (σ s) + (A : ℂ))‖ *
                ‖Complex.exp (-(δ : ℂ) * star (σ s))‖ := by simp only [H, norm_mul]
            _ ≤ M₀ * ε₀ * 1 * 1 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hGsσ hGr_sσ (norm_nonneg _) hM₀_pos.le)
                  hsf1 (norm_nonneg _) (by positivity)) hse1 (norm_nonneg _) (by positivity)
            _ = M₀ * ε₀ := by ring
      · have hexp_R : ‖Complex.exp (-(δ : ℂ) * z)‖ = Real.exp (-δ * R) := by
          rw [Complex.norm_exp]; simp [show z.re = R from hreR]
        have hexp_sR : ‖Complex.exp (-(δ : ℂ) * star z)‖ = Real.exp (-δ * R) := by
          rw [Complex.norm_exp]; simp [show z.re = R from hreR]
        have hGz : ‖G z‖ ≤ M₀ := hG_norm z hz_strip
        have hGrz : ‖G_refl z‖ ≤ M₀ := hGr_norm z hz_strip
        have hGsz : ‖G (star z)‖ ≤ M₀ := hG_norm _ hsz_strip
        have hGrsz : ‖G_refl (star z)‖ ≤ M₀ := hGr_norm _ hsz_strip
        have hfz : ‖z / (z + (A : ℂ))‖ ≤ 1 := hfrac_le1 z hre_nn
        have hfsz : ‖star z / (star z + (A : ℂ))‖ ≤ 1 := hfrac_le1 _ hsz_re_nn
        constructor
        · calc ‖H z‖
              = ‖G z‖ * ‖G_refl z‖ * ‖z / (z + (A : ℂ))‖ * ‖Complex.exp (-(δ : ℂ) * z)‖ := by
                simp only [H, norm_mul]
            _ ≤ M₀ * M₀ * 1 * Real.exp (-δ * R) := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hGz hGrz (norm_nonneg _) hM₀_pos.le)
                  hfz (norm_nonneg _) (by positivity)) hexp_R.le (norm_nonneg _) (by positivity)
            _ = M₀ ^ 2 * Real.exp (-δ * R) := by ring
            _ ≤ M₀ * ε₀ := hR_bound
        · calc ‖H (star z)‖ = ‖G (star z)‖ * ‖G_refl (star z)‖ * ‖star z / (star z + (A : ℂ))‖ *
                ‖Complex.exp (-(δ : ℂ) * star z)‖ := by simp only [H, norm_mul]
            _ ≤ M₀ * M₀ * 1 * Real.exp (-δ * R) := by
                refine mul_le_mul (mul_le_mul (mul_le_mul hGsz hGrsz (norm_nonneg _) hM₀_pos.le)
                  hfsz (norm_nonneg _) (by positivity)) hexp_sR.le (norm_nonneg _) (by positivity)
            _ = M₀ ^ 2 * Real.exp (-δ * R) := by ring
            _ ≤ M₀ * ε₀ := hR_bound
    rcases hwK with hwK₁ | ⟨z, hz, rfl⟩
    · exact (hbound_pt w hwK₁).1
    · exact (hbound_pt z hz).2
  have hHx'_le : ‖H (x' : ℂ)‖ ≤ M₀ * ε₀ :=
    norm_le_of_forall_mem_frontier_norm_le hV_bdd hH_diff hH_fr_le
      (subset_closure (mem_connectedComponentIn hx'_not_K))
  have hHx'_eq : ‖H (x' : ℂ)‖ = ‖F (x : ℂ)‖ ^ 2 * (x' / (x' + A)) * Real.exp (-δ * x') := by
    have hGx' : G (x' : ℂ) = F (x : ℂ) := by
      change F ((x' : ℂ) + (u₀ : ℂ)) = F (x : ℂ)
      congr 1; dsimp [x']; push_cast; ring
    have hGrx' : G_refl (x' : ℂ) = star (F (x : ℂ)) := by
      dsimp [G_refl]; rw [Complex.conj_ofReal, hGx']
    have hfrac : ‖(x' : ℂ) / ((x' : ℂ) + (A : ℂ))‖ = x' / (x' + A) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_of_nonneg (by positivity)]
    have hexp : ‖Complex.exp (-(δ : ℂ) * (x' : ℂ))‖ = Real.exp (-δ * x') := by
      rw [Complex.norm_exp]; simp
    simp only [H, norm_mul, hGx', hGrx', norm_star, hfrac, hexp, sq]
  have hhalf : 1 / 2 ≤ x' / (x' + A) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hAx']
  have hprod_pos : 0 < (1 / 2 : ℝ) * Real.exp (-δ * x') := by positivity
  have hlt_exp : M₀ * ε₀ < ‖F (x : ℂ)‖ ^ 2 * ((1 / 2 : ℝ) * Real.exp (-δ * x')) := by
    have hmul : Real.exp (δ * x') * Real.exp (-δ * x') = 1 := by
      rw [← Real.exp_add, show δ * x' + -δ * x' = 0 by ring, Real.exp_zero]
    calc M₀ * ε₀ = (M₀ * ε₀) * (Real.exp (δ * x') * Real.exp (-δ * x')) := by rw [hmul, mul_one]
      _ = ((2 * M₀ * ε₀) * Real.exp (δ * x')) * ((1 / 2 : ℝ) * Real.exp (-δ * x')) := by ring
      _ < ‖F (x : ℂ)‖ ^ 2 * ((1 / 2 : ℝ) * Real.exp (-δ * x')) :=
          mul_lt_mul_of_pos_right hδ_lt hprod_pos
  have hle_H : ‖F (x : ℂ)‖ ^ 2 * ((1 / 2 : ℝ) * Real.exp (-δ * x')) ≤ ‖H (x' : ℂ)‖ := by
    rw [hHx'_eq]
    have hnonneg : 0 ≤ ‖F (x : ℂ)‖ ^ 2 * Real.exp (-δ * x') := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hhalf hnonneg]
  linarith

private lemma tendsto_radial_of_bounded_of_tendsto_curve {f : ℂ → ℂ} {C : ℝ} {ξ L : ℂ}
    {γ : ℝ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hfγ : Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ1 ▸ one_ne_zero)
  let f₁ : ℂ → ℂ := fun w ↦ f (ξ * w) - L
  let γ₁ : ℝ → ℂ := fun t ↦ γ t / ξ
  have hf₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
    (hf.comp ((differentiableOn_const ξ).mul differentiableOn_id) fun w hw ↦ by
      simp only [Pi.mul_apply, id_eq]
      rw [mem_ball_zero_iff, norm_mul, hξ1, one_mul]; exact mem_ball_zero_iff.mp hw).sub_const L
  have hM₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖f₁ w‖ ≤ C + ‖L‖ := fun w hw ↦ by
    have hmem : ξ * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hξ1, one_mul]; exact mem_ball_zero_iff.mp hw
    have := norm_sub_le (f (ξ * w)) L
    linarith [hM _ hmem]
  have hγ₁_cont : ContinuousOn γ₁ (Ico 0 1) := hγ_cont.div_const ξ
  have hγ₁_maps : MapsTo γ₁ (Ico 0 1) (ball (0 : ℂ) 1) := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_div, hξ1, div_one]; exact mem_ball_zero_iff.mp (hγ_maps ht)
  have hγ₁_lim : Tendsto γ₁ (𝓝[<] 1) (𝓝 1) := by
    simpa [γ₁, div_self hξ0] using hγ_lim.div_const ξ
  have hf₁γ : Tendsto (f₁ ∘ γ₁) (𝓝[<] 1) (𝓝 0) := by
    have heq : f₁ ∘ γ₁ = fun t ↦ f (γ t) - L := by
      ext t; dsimp [f₁, γ₁]; rw [mul_div_cancel₀ _ hξ0]
    rw [heq]; simpa using hfγ.sub_const L
  suffices h0 : Tendsto (fun r : ℝ ↦ f₁ (r : ℂ)) (𝓝[<] 1) (𝓝 0) by
    have heq : (fun r : ℝ ↦ f ((r : ℂ) * ξ)) = fun r : ℝ ↦ f₁ (r : ℂ) + L := by
      ext r; dsimp [f₁]; rw [mul_comm, sub_add_cancel]
    rw [heq]; simpa using h0.add_const L
  clear hf hM hγ_cont hγ_maps hγ_lim hfγ
  let zmap : ℂ → ℂ := fun u ↦ (Complex.exp u - 1) / (Complex.exp u + 1)
  have hzmap_mem : ∀ u : ℂ, |u.im| < π / 2 → zmap u ∈ ball (0 : ℂ) 1 := fun u him ↦ by
    have hexp_re : 0 < (Complex.exp u).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him))
    have hden : Complex.exp u + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hsq : ‖Complex.exp u + 1‖ ^ 2 = ‖Complex.exp u - 1‖ ^ 2 + 4 * (Complex.exp u).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
        one_re, one_im]; ring
    dsimp [zmap]
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
    linarith
  let F : ℂ → ℂ := fun u ↦ f₁ (zmap u)
  have hF_diff_strip : DifferentiableOn ℂ F {u : ℂ | |u.im| < π / 2} := by
    refine hf₁.comp ?_ fun u hu ↦ hzmap_mem u (mem_ofPred_eq.mp hu)
    refine (Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const 1)).div
      (Complex.differentiable_exp.differentiableOn.add (differentiableOn_const 1)) fun u hu h ↦ ?_
    have hexp_re : 0 < (Complex.exp u).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (mem_ofPred_eq.mp hu)))
    have := congrArg Complex.re h; simp at this; linarith
  let M₀ : ℝ := max (C + ‖L‖) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_bdd : ∀ u : ℂ, |u.im| < π / 2 → ‖F u‖ ≤ M₀ := fun u hu ↦
    (hM₁ _ (hzmap_mem u hu)).trans (le_max_left _ _)
  let Γ : ℝ → ℂ := fun t ↦ Complex.log ((1 + γ₁ t) / (1 - γ₁ t))
  have hquot_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < ((1 + w) / (1 - w)).re := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 1 - w ≠ 0 := fun h ↦ by
      have : w = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hw1; exact lt_irrefl 1 hw1
    have hre : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
      rw [div_re, Complex.normSq_eq_norm_sq, ← add_div, add_re, one_re, sub_re, one_re,
        add_im, one_im, zero_add, sub_im, one_im, zero_sub]
      congr 1; simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre]; exact div_pos (sub_pos.mpr (by nlinarith [norm_nonneg w]))
      (sq_pos_of_pos (norm_pos_iff.mpr h1w))
  have hΓ_im : ∀ t ∈ Ico (0 : ℝ) 1, |(Γ t).im| < π / 2 := fun t ht ↦ by
    dsimp [Γ]; rw [Complex.log_im]
    exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hquot_re _ (hγ₁_maps ht)))
  have hΓ_zmap : ∀ t ∈ Ico (0 : ℝ) 1, zmap (Γ t) = γ₁ t := fun t ht ↦ by
    have hre := hquot_re _ (hγ₁_maps ht)
    have hne : (1 + γ₁ t) / (1 - γ₁ t) ≠ 0 := fun h ↦ by
      rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hexp : Complex.exp (Γ t) = (1 + γ₁ t) / (1 - γ₁ t) := Complex.exp_log hne
    have hw1 : ‖γ₁ t‖ < 1 := mem_ball_zero_iff.mp (hγ₁_maps ht)
    have h1w : 1 - γ₁ t ≠ 0 := fun h ↦ by
      have : γ₁ t = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hw1; exact lt_irrefl 1 hw1
    dsimp [zmap]; rw [hexp]; field_simp [h1w]; ring
  have hΓ_cont : ContinuousOn Γ (Ico (0 : ℝ) 1) := fun t ht ↦ by
    have hre := hquot_re _ (hγ₁_maps ht)
    have h1w : 1 - γ₁ t ≠ 0 := fun h ↦ by
      have h1 : (1 + γ₁ t) / (1 - γ₁ t) = 0 := by rw [h, div_zero]
      rw [h1, zero_re] at hre; exact lt_irrefl 0 hre
    have hq_cont : ContinuousWithinAt (fun s ↦ (1 + γ₁ s) / (1 - γ₁ s)) (Ico 0 1) t :=
      (continuousWithinAt_const.add (hγ₁_cont t ht)).div
        (continuousWithinAt_const.sub (hγ₁_cont t ht)) h1w
    exact ContinuousAt.comp_continuousWithinAt (f := fun s ↦ (1 + γ₁ s) / (1 - γ₁ s))
      (continuousAt_clog (Or.inl hre)) hq_cont
  have hΓ_re_tendsto : Tendsto (fun t ↦ (Γ t).re) (𝓝[<] 1) atTop := by
    have hnorm : Tendsto (fun t ↦ ‖(1 + γ₁ t) / (1 - γ₁ t)‖) (𝓝[<] 1) atTop := by
      have hnum : Tendsto (fun t ↦ ‖1 + γ₁ t‖) (𝓝[<] 1) (𝓝 2) := by
        have ht :=
          ((continuous_const (y := (1 : ℂ))).add continuous_id).norm.continuousAt.tendsto.comp
            hγ₁_lim
        simpa [Function.comp_def, one_add_one_eq_two] using ht
      have hden_lim : Tendsto (fun t ↦ ‖1 - γ₁ t‖) (𝓝[<] 1) (𝓝 0) := by
        simpa [Function.comp_def] using
          (((continuous_const (y := (1 : ℂ))).sub continuous_id).norm.continuousAt.tendsto.comp
            hγ₁_lim)
      have hden_nhds : Tendsto (fun t ↦ ‖1 - γ₁ t‖) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hden_lim, ?_⟩
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
        have hw1 : ‖γ₁ t‖ < 1 := mem_ball_zero_iff.mp (hγ₁_maps ht)
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          rw [← h, norm_one] at hw1; exact lt_irrefl 1 hw1)
      refine (hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_inv_nhdsGT_zero.comp hden_nhds)).congr (fun t ↦ ?_)
      simp [div_eq_mul_inv]
    have heq : (fun t ↦ (Γ t).re) = fun t ↦ Real.log ‖(1 + γ₁ t) / (1 - γ₁ t)‖ := by
      ext t; exact Complex.log_re _
    rw [heq]; exact Real.tendsto_log_atTop.comp hnorm
  have hF_lim : Tendsto (fun x : ℝ ↦ F (x : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    let ε₀ : ℝ := (min (ε / 2) 1) ^ 2 / (2 * M₀)
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨t₀, ht₀_mem, ht₀_F⟩ :
        ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₀ 1, ‖F (Γ t)‖ ≤ ε₀ := by
      have hε₀' : ‖(0 : ℂ)‖ < ε₀ := by rw [norm_zero]; exact hε₀
      have hev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖(f₁ ∘ γ₁) t‖ ≤ ε₀ :=
        (hf₁γ.norm).eventually (Iic_mem_nhds hε₀')
      have hev3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
      obtain ⟨a, ha1, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev2.and hev3)
      let t₀ : ℝ := max 0 ((a + 1) / 2)
      have ha_lt : a < 1 := ha1
      have hle : (a + 1) / 2 ≤ t₀ := le_max_right _ _
      refine ⟨t₀, ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩, fun t ht ↦ ?_⟩
      have hta : t ∈ Ioo a 1 := ⟨by linarith [ht.1, hle], ht.2⟩
      have hFt : F (Γ t) = (f₁ ∘ γ₁) t := by
        dsimp [F, Function.comp]; rw [hΓ_zmap t ⟨(le_max_left _ _).trans ht.1, ht.2⟩]
      rw [hFt]; exact (ha_sub hta).1
    let A : ℝ := M₀ * (π / 2) / ε₀
    have hA_pos : 0 < A := by positivity
    let x₀ : ℝ := max ((Γ t₀).re + A + 1) 1
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hε₀_le : ε₀ ≤ M₀ := by
      have hsq1 : (min (ε / 2) 1) ^ 2 ≤ 1 := by
        have := min_le_right (ε / 2) 1; nlinarith [hε']
      have h1M : 1 ≤ M₀ := le_max_right _ _
      dsimp [ε₀]; rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1M (by positivity : (0 : ℝ) ≤ 2)]
    have hsq : ‖F (x : ℂ)‖ ^ 2 ≤ 2 * M₀ * ε₀ :=
      strip_max_principle_sq_le hM₀_pos hε₀ hε₀_le hF_diff_strip hF_bdd hΓ_cont hΓ_im
        hΓ_re_tendsto ht₀_mem ht₀_F (by
          have h1 : (Γ t₀).re + A + 1 ≤ x := (le_max_left _ _).trans hx
          change M₀ * (π / 2) / ε₀ < x - (Γ t₀).re; linarith)
    have hle : 2 * M₀ * ε₀ = (min (ε / 2) 1) ^ 2 := by
      dsimp [ε₀]; field_simp [hM₀_pos.ne']
    rw [hle] at hsq
    have hnorm : ‖F (x : ℂ)‖ ≤ min (ε / 2) 1 := by
      nlinarith [norm_nonneg (F (x : ℂ)), min_le_right (ε / 2) 1]
    exact mem_ball_zero_iff.mpr (by
      simpa using hnorm.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)))
  have hr_lim : Tendsto (fun r : ℝ ↦ Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hid
    have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      have hden_lim : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
      refine tendsto_nhdsWithin_iff.mpr ⟨hden_lim, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
    exact Real.tendsto_log_atTop.comp
      ((hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_inv_nhdsGT_zero.comp hden)).congr (fun r ↦ (div_eq_mul_inv _ _).symm))
  refine (hF_lim.comp hr_lim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
  have hpos : 0 < (1 + r) / (1 - r) := div_pos (by linarith [hr.1]) (by linarith [hr.2])
  have hexp : Complex.exp ((Real.log ((1 + r) / (1 - r)) : ℝ) : ℂ) = ((1 + r) / (1 - r) : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hpos]
  dsimp [F, zmap]
  rw [hexp]
  have h1r : (1 - r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith [hr.2]
  congr 1
  push_cast
  rw [div_sub_one h1r, div_add_one h1r, div_div_div_cancel_right₀ h1r]
  ring

/-- **Lindelöf's theorem for bounded holomorphic maps (Stolz form)**: if `f : ℂ → ℂ` is bounded
and holomorphic on `ball 0 1`, and converges to `L` along a continuous curve `γ : [0, 1) → ball 0 1`
landing at `ξ ∈ sphere 0 1`, then `f z → L` along every Stolz angle `diskStolzAngle α ρ ξ`. -/
theorem tendsto_stolz_of_bounded_of_tendsto_curve {f : ℂ → ℂ} {C : ℝ} {ξ L : ℂ}
    {γ : ℝ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hfγ : Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto f (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 L) :=
  tendsto_diskStolz_of_bounded_of_tendsto_radial hf hM hξ
    (tendsto_radial_of_bounded_of_tendsto_curve hf hM hξ hγ_cont hγ_maps hγ_lim hfγ)

/-- **Lindelöf's theorem for bounded holomorphic maps (`OnePoint ℂ` angular-limit form)**:
under the hypotheses of `tendsto_stolz_of_bounded_of_tendsto_curve`, `(↑) ∘ f` has angular limit
`(L : OnePoint ℂ)` at `ξ`. -/
theorem hasAngularLimitAt_of_bounded_of_tendsto_curve {f : ℂ → ℂ} {C : ℝ} {ξ L : ℂ}
    {γ : ℝ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hγ_cont : ContinuousOn γ (Ico 0 1)) (hγ_maps : MapsTo γ (Ico 0 1) (ball (0 : ℂ) 1))
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 ξ))
    (hfγ : Tendsto (f ∘ γ) (𝓝[<] 1) (𝓝 L)) :
    HasAngularLimitAt (fun z ↦ (f z : OnePoint ℂ)) ξ (L : OnePoint ℂ) := fun α hα ρ hρ ↦
  (OnePoint.continuous_coe.continuousAt.tendsto.comp
    (tendsto_stolz_of_bounded_of_tendsto_curve hf hM hξ hγ_cont hγ_maps hγ_lim hfγ α hα ρ hρ))

end Complex
