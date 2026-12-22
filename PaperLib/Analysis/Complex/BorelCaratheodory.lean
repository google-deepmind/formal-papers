module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Unrestricted Borel--Carathéodory Inequalities and Real-Part Convergence

This module extends Mathlib's `Complex.borelCaratheodory_zero` and `Complex.borelCaratheodory`
(which assume `0 < M`) to arbitrary real upper bounds `M : ℝ` (including `M ≤ 0`), derives
closed-disk and supremum formulations matching the closed-disk and boundary-circle real-part
maxima, proves the symmetric `|Re f|` estimate, and establishes locally uniform convergence of
holomorphic functions (and their imaginary parts) on a disk from locally uniform convergence of
real parts and convergence of `(f n 0).im`.

## Main declarations

* `Complex.norm_sub_zero_le_borelCaratheodory`, `Complex.borelCaratheodory_unrestricted`:
  unrestricted Borel--Carathéodory inequalities on `Metric.ball 0 R` (`0 < R`) for any `M : ℝ`.
* `Complex.norm_le_borelCaratheodory_closedBall`: closed-disk uniform bound on
  `Metric.closedBall 0 r` (`0 ≤ r < R`) for any `M : ℝ`.
* `Complex.sSup_re_closedBall_eq_sphere`, `Complex.sSup_norm_closedBall_le_borelCaratheodory`,
  `Complex.sSup_norm_closedBall_le_borelCaratheodory_sphere`,
  `Complex.sSup_norm_closedBall_le_borelCaratheodory_of_analyticOnNhd`: closed-disk and
  boundary-circle supremum Borel--Carathéodory theorems.
* `Complex.norm_sub_zero_le_borelCaratheodory_abs_re`, `Complex.norm_le_borelCaratheodory_abs_re`,
  `Complex.norm_le_borelCaratheodory_abs_re_im`: symmetric `|(f w).re| ≤ M` bounds.
* `Complex.tendstoLocallyUniformlyOn_filter_of_re`,
  `Complex.tendstoLocallyUniformlyOn_of_tendstoLocallyUniformlyOn_re`,
  `Complex.tendstoLocallyUniformlyOn_im_of_tendstoLocallyUniformlyOn_re`: locally uniform
  convergence of holomorphic functions and their imaginary parts on `Metric.ball 0 R`.
* `Complex.borelCaratheodory_unrestricted_const_neg_two`,
  `Complex.norm_le_borelCaratheodory_closedBall_const_neg_two`,
  `Complex.borelCaratheodory_unrestricted_zero`,
  `Complex.norm_le_borelCaratheodory_abs_re_const_two_I`,
  `Complex.borelCaratheodory_unrestricted_sub_two_ball_one`: nonpositive-bound and sharpness
  witnesses.

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Unrestricted Real-Part Upper Bounds -/

section Unrestricted

/-- **Unrestricted centered Borel--Carathéodory inequality**: for any real `M : ℝ`, if `f` is
complex differentiable on `Metric.ball 0 R` (`0 < R`) and `(f w).re ≤ M` on `Metric.ball 0 R`,
then `‖f z - f 0‖ ≤ 2 * (M - (f 0).re) * ‖z‖ / (R - ‖z‖)` for all `z ∈ Metric.ball 0 R`. -/
theorem norm_sub_zero_le_borelCaratheodory {f : ℂ → ℂ} {M R : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : Set.MapsTo f (Metric.ball 0 R) {w | w.re ≤ M})
    (hR : 0 < R) (hz : z ∈ Metric.ball 0 R) :
    ‖f z - f 0‖ ≤ 2 * (M - (f 0).re) * ‖z‖ / (R - ‖z‖) := by
  have h0_re : (f 0).re ≤ M := hre (mem_ball_self hR)
  have hbound : ∀ δ : ℝ, 0 < δ →
      ‖f z - f 0‖ ≤ 2 * (M - (f 0).re + δ) * ‖z‖ / (R - ‖z‖) := by
    intro δ hδ
    refine Complex.borelCaratheodory_zero (by linarith)
      (hf.sub (differentiableOn_const (f 0))) (fun w hw ↦ ?_) hR hz (by simp)
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_re]
    linarith [show (f w).re ≤ M from hre hw]
  have htend : Tendsto (fun δ : ℝ ↦ 2 * (M - (f 0).re + δ) * ‖z‖ / (R - ‖z‖))
      (𝓝[>] 0) (𝓝 (2 * (M - (f 0).re) * ‖z‖ / (R - ‖z‖))) := by
    have hcont : Continuous fun δ : ℝ ↦ 2 * (M - (f 0).re + δ) * ‖z‖ / (R - ‖z‖) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)

/-- **Unrestricted Borel--Carathéodory theorem**: for any real `M : ℝ`, if `f` is complex
differentiable on `Metric.ball 0 R` (`0 < R`) and `(f w).re ≤ M` on `Metric.ball 0 R`, then
`‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) + ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖)` for all
`z ∈ Metric.ball 0 R`. -/
theorem borelCaratheodory_unrestricted {f : ℂ → ℂ} {M R : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : Set.MapsTo f (Metric.ball 0 R) {w | w.re ≤ M})
    (hR : 0 < R) (hz : z ∈ Metric.ball 0 R) :
    ‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) + ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) := by
  have hsub_pos : 0 < R - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hsub := norm_sub_zero_le_borelCaratheodory hf hre hR hz
  have hneg_re : -(f 0).re ≤ ‖f 0‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm (f 0))
  calc ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 * (M - (f 0).re) * ‖z‖ / (R - ‖z‖) + ‖f 0‖ := by gcongr
    _ ≤ 2 * (M + ‖f 0‖) * ‖z‖ / (R - ‖z‖) + ‖f 0‖ := by gcongr; linarith
    _ = 2 * M * ‖z‖ / (R - ‖z‖) + ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) := by
      have hne : R - ‖z‖ ≠ 0 := hsub_pos.ne'
      field_simp; ring

end Unrestricted

/-! ### Closed-Disk and Supremum Borel--Carathéodory Bounds -/

section ClosedBall

/-- **Closed-disk Borel--Carathéodory bound** for arbitrary `M : ℝ`: if `0 ≤ r < R`, `f` is
complex differentiable on `Metric.ball 0 R`, and `(f w).re ≤ M` on `Metric.ball 0 R`, then
`‖f z‖ ≤ 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f 0‖` for all `z ∈ Metric.closedBall 0 r`. -/
theorem norm_le_borelCaratheodory_closedBall {f : ℂ → ℂ} {M r R : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : ∀ w ∈ Metric.ball 0 R, (f w).re ≤ M) (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f 0‖ := by
  have hR : 0 < R := hr0.trans_lt hrR
  have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have h0_re : (f 0).re ≤ M := hre 0 (mem_ball_self hR)
  have hM_add : 0 ≤ M + ‖f 0‖ := by
    linarith [(neg_le_abs (f 0).re).trans (Complex.abs_re_le_norm (f 0))]
  have h_sub_r : 0 < R - r := sub_pos.mpr hrR
  have h_sub_z : 0 < R - ‖z‖ := by linarith
  have hbc := borelCaratheodory_unrestricted hf (fun w hw ↦ hre w hw) hR
    (mem_ball_zero_iff.mpr (hz_le.trans_lt hrR))
  calc ‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) + ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) := hbc
    _ = 2 * (M + ‖f 0‖) * ‖z‖ / (R - ‖z‖) + ‖f 0‖ := by
      have hne : R - ‖z‖ ≠ 0 := h_sub_z.ne'; field_simp; ring
    _ ≤ 2 * (M + ‖f 0‖) * r / (R - r) + ‖f 0‖ := by gcongr
    _ = 2 * r / (R - r) * M + (R + r) / (R - r) * ‖f 0‖ := by
      have hne : R - r ≠ 0 := h_sub_r.ne'; field_simp; ring

/-- Maximum principle for the real part on a disk: for `f` continuous on `Metric.closedBall 0 R`
(`0 < R`) and complex differentiable on `Metric.ball 0 R`, the supremum of `(f z).re` over
`Metric.closedBall 0 R` equals its supremum over `Metric.sphere 0 R`. -/
theorem sSup_re_closedBall_eq_sphere {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    sSup ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) =
      sSup ((fun z ↦ (f z).re) '' Metric.sphere 0 R) := by
  have h_closed_cont : ContinuousOn (fun z ↦ (f z).re) (Metric.closedBall 0 R) :=
    Complex.continuous_re.comp_continuousOn hf_cont
  have h_closed_bdd : BddAbove ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image_of_continuousOn h_closed_cont).bddAbove
  have h_sphere_bdd : BddAbove ((fun z ↦ (f z).re) '' Metric.sphere 0 R) :=
    ((isCompact_sphere 0 R).image_of_continuousOn
      (h_closed_cont.mono Metric.sphere_subset_closedBall)).bddAbove
  refine le_antisymm ?_ (csSup_le_csSup h_closed_bdd
    ((NormedSpace.sphere_nonempty.mpr hR.le).image _)
    (Set.image_mono Metric.sphere_subset_closedBall))
  refine csSup_le ((Metric.nonempty_closedBall.mpr hR.le).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hexp_cont : ContinuousOn (fun z ↦ Complex.exp (f z)) (closure (Metric.ball 0 R)) := by
    rw [closure_ball 0 hR.ne']
    exact Complex.continuous_exp.comp_continuousOn hf_cont
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R),
      ‖Complex.exp (f z)‖ ≤ Real.exp (sSup ((fun z ↦ (f z).re) '' Metric.sphere 0 R)) := by
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr
      (le_csSup h_sphere_bdd ⟨z, Metric.frontier_ball_subset_sphere hz, rfl⟩)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    ⟨hf_diff.cexp, hexp_cont⟩ hfront (by rwa [closure_ball 0 hR.ne'])
  rw [Complex.norm_exp] at hmax
  exact Real.exp_le_exp.mp hmax

/-- **Closed-disk supremum Borel--Carathéodory theorem**: for `0 ≤ r < R` and `f` continuous on
`Metric.closedBall 0 R` and complex differentiable on `Metric.ball 0 R`, `sSup` of `‖f z‖` on
`Metric.closedBall 0 r` is bounded by
`2 * r / (R - r) * sSup ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) + (R + r) / (R - r) * ‖f 0‖`.
-/
theorem sSup_norm_closedBall_le_borelCaratheodory {f : ℂ → ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall 0 r) ≤
      2 * r / (R - r) * sSup ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) +
        (R + r) / (R - r) * ‖f 0‖ := by
  have hre_bdd : BddAbove ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image_of_continuousOn
      (Complex.continuous_re.comp_continuousOn hf_cont)).bddAbove
  refine csSup_le ((Metric.nonempty_closedBall.mpr hr0).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_le_borelCaratheodory_closedBall hr0 hrR hf_diff
    (fun w hw ↦ le_csSup hre_bdd ⟨w, Metric.ball_subset_closedBall hw, rfl⟩) hz

/-- **Boundary-circle supremum Borel--Carathéodory theorem**: replacing the closed-disk real-part
supremum in `Complex.sSup_norm_closedBall_le_borelCaratheodory` by the boundary-circle supremum
over `Metric.sphere 0 R`. -/
theorem sSup_norm_closedBall_le_borelCaratheodory_sphere {f : ℂ → ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall 0 r) ≤
      2 * r / (R - r) * sSup ((fun z ↦ (f z).re) '' Metric.sphere 0 R) +
        (R + r) / (R - r) * ‖f 0‖ := by
  rw [← sSup_re_closedBall_eq_sphere (hr0.trans_lt hrR) hf_cont hf_diff]
  exact sSup_norm_closedBall_le_borelCaratheodory hr0 hrR hf_cont hf_diff

/-- Convenience corollary of `Complex.sSup_norm_closedBall_le_borelCaratheodory` for functions
complex analytic on a neighborhood of `Metric.closedBall 0 R`. -/
theorem sSup_norm_closedBall_le_borelCaratheodory_of_analyticOnNhd {f : ℂ → ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) :
    sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall 0 r) ≤
      2 * r / (R - r) * sSup ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) +
        (R + r) / (R - r) * ‖f 0‖ :=
  sSup_norm_closedBall_le_borelCaratheodory hr0 hrR hf.continuousOn
    (hf.mono Metric.ball_subset_closedBall).differentiableOn

end ClosedBall

/-! ### Symmetric Real-Part Bounds and Locally Uniform Convergence -/

section AbsReAndConvergence

/-- Centered symmetric Borel--Carathéodory bound: if `0 ≤ r < R`, `f` is complex differentiable on
`Metric.ball 0 R`, and `|(f w).re| ≤ M` on `Metric.ball 0 R`, then
`‖f z - f 0‖ ≤ 2 * r / (R - r) * M` for all `z ∈ Metric.closedBall 0 r`. -/
theorem norm_sub_zero_le_borelCaratheodory_abs_re {f : ℂ → ℂ} {M r R : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : ∀ w ∈ Metric.ball 0 R, |(f w).re| ≤ M) (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z - f 0‖ ≤ 2 * r / (R - r) * M := by
  have hR : 0 < R := hr0.trans_lt hrR
  have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball 0 R := mem_ball_zero_iff.mpr (hz_le.trans_lt hrR)
  have hM_nn : 0 ≤ M - |(f 0).re| := sub_nonneg.mpr (hre 0 (mem_ball_self hR))
  have h_sub_r : 0 < R - r := sub_pos.mpr hrR
  have h_sub_z : 0 < R - ‖z‖ := by linarith
  have hdiff_sub : ‖f z - f 0‖ ≤ 2 * (M - |(f 0).re|) * ‖z‖ / (R - ‖z‖) := by
    by_cases h0 : 0 ≤ (f 0).re
    · rw [abs_of_nonneg h0]
      exact norm_sub_zero_le_borelCaratheodory hf
        (fun w hw ↦ (le_abs_self _).trans (hre w hw)) hR hz_ball
    · push Not at h0
      rw [abs_of_neg h0]
      have hneg := norm_sub_zero_le_borelCaratheodory hf.neg
        (fun w hw ↦ by
          simpa only [Set.mem_ofPred_eq, Pi.neg_apply, neg_re] using
            (neg_le_abs _).trans (hre w hw))
        hR hz_ball
      simpa only [Pi.neg_apply, neg_sub_neg, neg_add_eq_sub, norm_sub_rev, neg_re,
        sub_neg_eq_add] using hneg
  calc ‖f z - f 0‖
      ≤ 2 * (M - |(f 0).re|) * ‖z‖ / (R - ‖z‖) := hdiff_sub
    _ ≤ 2 * (M - |(f 0).re|) * r / (R - r) := by gcongr
    _ ≤ 2 * M * r / (R - r) := by gcongr; linarith [abs_nonneg (f 0).re]
    _ = 2 * r / (R - r) * M := by ring

/-- **Symmetric `|Re f|` Borel--Carathéodory bound**: if `0 ≤ r < R`, `f` is complex
differentiable on `Metric.ball 0 R`, and `|(f w).re| ≤ M` on `Metric.ball 0 R`, then
`‖f z‖ ≤ 2 * r / (R - r) * M + ‖f 0‖` for all `z ∈ Metric.closedBall 0 r`. -/
theorem norm_le_borelCaratheodory_abs_re {f : ℂ → ℂ} {M r R : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : ∀ w ∈ Metric.ball 0 R, |(f w).re| ≤ M) (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ 2 * r / (R - r) * M + ‖f 0‖ :=
  (norm_le_norm_sub_add (f z) (f 0)).trans
    (add_le_add (norm_sub_zero_le_borelCaratheodory_abs_re hr0 hrR hf hre hz) le_rfl)

/-- Imaginary-origin variant of `Complex.norm_le_borelCaratheodory_abs_re`: under
`|(f w).re| ≤ M` on `Metric.ball 0 R`,
`‖f z‖ ≤ (R + r) / (R - r) * M + |(f 0).im|` for all `z ∈ Metric.closedBall 0 r`. -/
theorem norm_le_borelCaratheodory_abs_re_im {f : ℂ → ℂ} {M r R : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hre : ∀ w ∈ Metric.ball 0 R, |(f w).re| ≤ M) (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ (R + r) / (R - r) * M + |(f 0).im| := by
  have h0_re : |(f 0).re| ≤ M := hre 0 (mem_ball_self (hr0.trans_lt hrR))
  have h_sub_r : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
  calc ‖f z‖ ≤ 2 * r / (R - r) * M + ‖f 0‖ :=
        norm_le_borelCaratheodory_abs_re hr0 hrR hf hre hz
    _ ≤ 2 * r / (R - r) * M + (|(f 0).re| + |(f 0).im|) := by
        gcongr; exact Complex.norm_le_abs_re_add_abs_im (f 0)
    _ ≤ 2 * r / (R - r) * M + (M + |(f 0).im|) := by gcongr
    _ = (R + r) / (R - r) * M + |(f 0).im| := by field_simp; ring

/-- **Locally uniform convergence from real parts (filter form)**: if `f n` are eventually
holomorphic on `Metric.ball 0 R` (`0 < R`), `g` is holomorphic on `Metric.ball 0 R`,
`(fun n z ↦ (f n z).re)` converges locally uniformly on `Metric.ball 0 R` to `fun z ↦ (g z).re`
along `φ`, and `(fun n ↦ (f n 0).im)` tends to `(g 0).im` along `φ`, then `f` converges locally
uniformly on `Metric.ball 0 R` to `g` along `φ`. -/
theorem tendstoLocallyUniformlyOn_filter_of_re {ι : Type*} {φ : Filter ι}
    {f : ι → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hre : TendstoLocallyUniformlyOn (fun n z ↦ (f n z).re) (fun z ↦ (g z).re)
      φ (Metric.ball 0 R))
    (him : Tendsto (fun n ↦ (f n 0).im) φ (𝓝 (g 0).im)) :
    TendstoLocallyUniformlyOn f g φ (Metric.ball 0 R) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx
  let r : ℝ := (‖x‖ + R) / 2
  let R' : ℝ := (r + R) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg x]
  have hxr : ‖x‖ < r := by dsimp only [r]; linarith
  have hrR' : r < R' := by dsimp only [R', r]; linarith
  have hR'_ball : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by dsimp only [R', r]; linarith)
  have hre_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hre
    (Metric.closedBall 0 R') hR'_ball (isCompact_closedBall 0 R')
  refine ⟨Metric.ball 0 r,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxr)),
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  let A : ℝ := 2 * r / (R' - r)
  have hA_nonneg : 0 ≤ A := div_nonneg (by positivity) (sub_pos.mpr hrR').le
  let δ : ℝ := ε / (2 * (A + 2))
  have hA2_pos : 0 < A + 2 := by linarith
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hre_ev := (Metric.tendstoUniformlyOn_iff.mp hre_unif) δ hδ_pos
  have him_ev : ∀ᶠ n in φ, dist ((g 0).im) ((f n 0).im) < δ := by
    simpa only [dist_comm] using (Metric.tendsto_nhds.mp him) δ hδ_pos
  filter_upwards [hf, hre_ev, him_ev] with n hfn hre_n him_n z hz
  have hdiff_sub : DifferentiableOn ℂ (fun w ↦ f n w - g w) (Metric.ball 0 R') :=
    (hfn.sub hg).mono (Metric.ball_subset_closedBall.trans hR'_ball)
  have hre_bound : ∀ w ∈ Metric.ball (0 : ℂ) R', |((f n w - g w)).re| ≤ δ := fun w hw ↦ by
    have hdist := hre_n w (Metric.ball_subset_closedBall hw)
    rw [Real.dist_eq, abs_sub_comm] at hdist
    simpa only [sub_re] using hdist.le
  have hbc := norm_le_borelCaratheodory_abs_re hr0 hrR' hdiff_sub hre_bound
    (Metric.ball_subset_closedBall hz)
  have h0_re : |((f n 0 - g 0)).re| < δ := by
    have hdist := hre_n 0 (Metric.mem_closedBall_self (hr0.trans hrR'.le))
    rw [Real.dist_eq, abs_sub_comm] at hdist; simpa only [sub_re] using hdist
  have h0_im : |((f n 0 - g 0)).im| < δ := by
    rw [Real.dist_eq, abs_sub_comm] at him_n; simpa only [sub_im] using him_n
  have h0_norm : ‖f n 0 - g 0‖ < 2 * δ :=
    (Complex.norm_le_abs_re_add_abs_im (f n 0 - g 0)).trans_lt (by linarith)
  have hmul : A * δ + 2 * δ = ε / 2 := by
    dsimp only [δ]; have hne : A + 2 ≠ 0 := hA2_pos.ne'; field_simp
  have hnorm_lt : ‖f n z - g z‖ < ε := by
    calc ‖f n z - g z‖ ≤ A * δ + ‖f n 0 - g 0‖ := hbc
      _ < A * δ + 2 * δ := by linarith
      _ = ε / 2 := hmul
      _ < ε := half_lt_self hε
  simpa only [dist_eq_norm, norm_sub_rev] using hnorm_lt

/-- **Locally uniform convergence from real parts**: for holomorphic functions `f n : ℂ → ℂ` and
`g : ℂ → ℂ` on `Metric.ball 0 R` (`0 < R`), if `(fun n z ↦ (f n z).re)` converges locally uniformly
to `fun z ↦ (g z).re` on `Metric.ball 0 R` and `(fun n ↦ (f n 0).im)` tends to `(g 0).im`, then
`f` converges locally uniformly to `g` on `Metric.ball 0 R`. -/
theorem tendstoLocallyUniformlyOn_of_tendstoLocallyUniformlyOn_re
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hre : TendstoLocallyUniformlyOn (fun n z ↦ (f n z).re) (fun z ↦ (g z).re)
      atTop (Metric.ball 0 R))
    (him : Tendsto (fun n ↦ (f n 0).im) atTop (𝓝 (g 0).im)) :
    TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 R) :=
  tendstoLocallyUniformlyOn_filter_of_re hR (Eventually.of_forall hf) hg hre him

/-- **Locally uniform imaginary-part convergence from real parts**: under the hypotheses of
`Complex.tendstoLocallyUniformlyOn_of_tendstoLocallyUniformlyOn_re`, the imaginary parts
`fun n z ↦ (f n z).im` also converge locally uniformly to `fun z ↦ (g z).im` on
`Metric.ball 0 R`. -/
theorem tendstoLocallyUniformlyOn_im_of_tendstoLocallyUniformlyOn_re
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hre : TendstoLocallyUniformlyOn (fun n z ↦ (f n z).re) (fun z ↦ (g z).re)
      atTop (Metric.ball 0 R))
    (him : Tendsto (fun n ↦ (f n 0).im) atTop (𝓝 (g 0).im)) :
    TendstoLocallyUniformlyOn (fun n z ↦ (f n z).im) (fun z ↦ (g z).im)
      atTop (Metric.ball 0 R) :=
  Complex.uniformContinuous_im.comp_tendstoLocallyUniformlyOn
    (tendstoLocallyUniformlyOn_of_tendstoLocallyUniformlyOn_re hR hf hg hre him)

end AbsReAndConvergence

/-! ### Nonpositive-Bound and Sharpness Witnesses -/

section Witnesses

/-- Constant negative sharpness witness (`f(z) = -2`, `M = -2 < 0`):
`Complex.borelCaratheodory_unrestricted` holds with exact equality at every `z ∈ Metric.ball 0 R`.
-/
theorem borelCaratheodory_unrestricted_const_neg_two {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball 0 R) :
    ‖(-2 : ℂ)‖ ≤ 2 * (-2 : ℝ) * ‖z‖ / (R - ‖z‖) + ‖(-2 : ℂ)‖ * (R + ‖z‖) / (R - ‖z‖) ∧
      ‖(-2 : ℂ)‖ =
        2 * (-2 : ℝ) * ‖z‖ / (R - ‖z‖) + ‖(-2 : ℂ)‖ * (R + ‖z‖) / (R - ‖z‖) := by
  refine ⟨borelCaratheodory_unrestricted (f := fun _ ↦ (-2 : ℂ)) (M := -2)
    (differentiableOn_const (-2 : ℂ)) (fun _ _ ↦ by simp) hR hz, ?_⟩
  have hne : R - ‖z‖ ≠ 0 := (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne'
  rw [show ‖(-2 : ℂ)‖ = 2 by simp]; field_simp; ring

/-- Closed-disk constant negative sharpness witness (`f(z) = -2`, `M = -2 < 0`):
`Complex.norm_le_borelCaratheodory_closedBall` holds with exact equality `2 = 2`. -/
theorem norm_le_borelCaratheodory_closedBall_const_neg_two {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ Metric.closedBall 0 r) :
    ‖(-2 : ℂ)‖ ≤ 2 * r / (R - r) * (-2 : ℝ) + (R + r) / (R - r) * ‖(-2 : ℂ)‖ ∧
      2 * r / (R - r) * (-2 : ℝ) + (R + r) / (R - r) * ‖(-2 : ℂ)‖ = 2 := by
  refine ⟨norm_le_borelCaratheodory_closedBall (f := fun _ ↦ (-2 : ℂ)) (M := -2)
    hr0 hrR (differentiableOn_const (-2 : ℂ)) (fun _ _ ↦ by simp) hz, ?_⟩
  have hne : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
  rw [show ‖(-2 : ℂ)‖ = 2 by simp]; field_simp; ring

/-- Zero sharpness witness (`f(z) = 0`, `M = 0`): `Complex.borelCaratheodory_unrestricted`
applies seamlessly at the boundary `M = 0` with exact equality `0 = 0`. -/
theorem borelCaratheodory_unrestricted_zero {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball 0 R) :
    ‖(0 : ℂ)‖ ≤ 2 * (0 : ℝ) * ‖z‖ / (R - ‖z‖) + ‖(0 : ℂ)‖ * (R + ‖z‖) / (R - ‖z‖) :=
  borelCaratheodory_unrestricted (f := fun _ ↦ (0 : ℂ)) (M := 0)
    (differentiableOn_const (0 : ℂ)) (fun _ _ ↦ by simp) hR hz

/-- Purely imaginary sharpness witness (`f(z) = 2 * I`, `M = 0`):
`Complex.norm_le_borelCaratheodory_abs_re` holds with exact equality `2 = 2`. -/
theorem norm_le_borelCaratheodory_abs_re_const_two_I {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ Metric.closedBall 0 r) :
    ‖(2 * I : ℂ)‖ ≤ 2 * r / (R - r) * (0 : ℝ) + ‖(2 * I : ℂ)‖ ∧
      2 * r / (R - r) * (0 : ℝ) + ‖(2 * I : ℂ)‖ = 2 :=
  ⟨norm_le_borelCaratheodory_abs_re (f := fun _ ↦ (2 * I : ℂ)) (M := 0)
    hr0 hrR (differentiableOn_const (2 * I : ℂ)) (fun _ _ ↦ by simp) hz, by simp⟩

/-- Nonconstant strictly negative real-part witness (`f(z) = z - 2` on `Metric.ball 0 1`,
`M = -1 < 0`). -/
theorem borelCaratheodory_unrestricted_sub_two_ball_one {z : ℂ}
    (hz : z ∈ Metric.ball 0 1) :
    ‖z - 2‖ ≤ 2 * (-1 : ℝ) * ‖z‖ / (1 - ‖z‖) + 2 * (1 + ‖z‖) / (1 - ‖z‖) := by
  have hre : Set.MapsTo (fun w : ℂ ↦ w - 2) (Metric.ball 0 1) {w | w.re ≤ -1} := by
    intro w hw
    simp only [Set.mem_ofPred_eq, sub_re, re_ofNat]
    have hle : w.re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.mp hw).le)
    linarith
  simpa using borelCaratheodory_unrestricted (by fun_prop) hre zero_lt_one hz

end Witnesses

end Complex
