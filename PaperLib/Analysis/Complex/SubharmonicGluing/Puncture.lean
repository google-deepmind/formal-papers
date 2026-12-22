/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SubharmonicApproximation.Order
public import PaperLib.Analysis.Complex.SubharmonicGluing.Radial

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Concrete Non-Smooth Potentials and the Puncture Lemma

Non-smooth glued planar subharmonic potentials and the quantitative Puncture Lemma for inserting
logarithmic `-∞` singularities into pairwise disjoint discs while preserving global subharmonicity
and exterior values.

## Main declarations

* `Complex.isPlurisubharmonicOn_exp_sqrt_norm`, `Complex.isPlanarSubharmonic_exp_sqrt_norm`:
  subharmonicity of `z ↦ Real.exp (Real.sqrt ‖z‖)` on `ℂ`.
* `Complex.isPlurisubharmonicOn_gluing_const_radial`: general constant-interior radial gluing.
* `Complex.isPlurisubharmonicOn_exp_div_log_norm`, `Complex.isPlanarSubharmonic_exp_div_log_norm`:
  glued potential
  `if ‖z‖ ≤ exp (exp 1) then exp (exp 1) else exp (log ‖z‖ / log (log ‖z‖))`.
* `Complex.punctureDiscModel`, `Complex.isPlurisubharmonicOn_punctureDiscModel`,
  `Complex.isPlurisubharmonicOn_puncture_finite`: local radial-logarithmic puncture model and
  boundary-bounded finite disc gluing.
* `Complex.planarPoissonExtensionDisc`: canonical harmonic extension on an arbitrary disc
  `closedBall a r` (`0 < r`).
* `Complex.puncturePotential`, `Complex.puncturePotential_def`, `Complex.punctureLemma`,
  `Complex.punctureLemma_of_contDiffOn`, `Complex.punctureLemma_fin`,
  `Complex.punctureLemma_fin_of_contDiffOn`: quantitative Puncture Lemma (Ganny, Lemma 2.1) for
  locally finite and finite collections of pairwise disjoint discs with explicit numerical constant
  `c = 3 / 16`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian Topology

namespace Complex

/-! ### 1. Concrete Non-Smooth Subharmonic Potentials -/

section ConcretePotentials

/-- The radial function `z ↦ (Real.exp (Real.sqrt ‖z‖) : EReal)` is plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_exp_sqrt_norm :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.exp (Real.sqrt ‖z‖) : EReal)) univ := by
  let h : ℝ → ℝ := fun r ↦ Real.exp (Real.sqrt r)
  have hh_cont : ContinuousOn h (Ici 0) :=
    (Real.continuous_exp.comp Real.continuous_sqrt).continuousOn
  have hh_c2 : ContDiffOn ℝ 2 h (Ioi 0) := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    exact (Real.contDiff_exp.contDiffAt.comp r
      ((contDiffAt_id.sqrt hr_ne))).contDiffWithinAt
  refine isPlurisubharmonicOn_radial_of_laplacian_nonneg hh_cont hh_c2 fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
  have hev_deriv : deriv h =ᶠ[𝓝 r] fun t : ℝ ↦ Real.exp (Real.sqrt t) / (2 * Real.sqrt t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with t ht
    have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt x) (2 * Real.sqrt t)⁻¹ t := by
      simpa [one_div] using (hasDerivAt_id t).sqrt ht.ne'
    have hexp : HasDerivAt h (Real.exp (Real.sqrt t) * (2 * Real.sqrt t)⁻¹) t :=
      (Real.hasDerivAt_exp (Real.sqrt t)).comp t hsq
    rw [hexp.deriv, div_eq_mul_inv]
  have hd1 : deriv h r = Real.exp (Real.sqrt r) / (2 * Real.sqrt r) := hev_deriv.eq_of_nhds
  have hd2 : deriv (deriv h) r =
      Real.exp (Real.sqrt r) * (Real.sqrt r - 1) / (4 * r * Real.sqrt r) := by
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.sqrt t))
        (Real.exp (Real.sqrt r) / (2 * Real.sqrt r)) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt x) (2 * Real.sqrt r)⁻¹ r := by
        simpa [one_div] using (hasDerivAt_id r).sqrt hr_pos.ne'
      have h1 := (Real.hasDerivAt_exp (Real.sqrt r)).comp r hsq
      simpa [Function.comp_def, div_eq_mul_inv] using h1
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (2 * (2 * Real.sqrt r)⁻¹) r := by
      simpa [one_div] using ((hasDerivAt_id r).sqrt hr_pos.ne').const_mul 2
    have hdiv := hnum.div hden (by positivity)
    change deriv (deriv h) r = _
    rw [hev_deriv.deriv_eq]
    have h_fn_eq : (fun t : ℝ ↦ Real.exp (Real.sqrt t) / (2 * Real.sqrt t)) =
        (fun t : ℝ ↦ Real.exp (Real.sqrt t)) / (fun t : ℝ ↦ 2 * Real.sqrt t) := rfl
    rw [h_fn_eq, hdiv.deriv]
    have hsq2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    field_simp
    nlinarith [hsq2]
  rw [hd1, hd2]
  have hsq2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
  have hcomb : Real.exp (Real.sqrt r) * (Real.sqrt r - 1) / (4 * r * Real.sqrt r) +
      Real.exp (Real.sqrt r) / (2 * Real.sqrt r) / r =
      Real.exp (Real.sqrt r) * (Real.sqrt r + 1) / (4 * r * Real.sqrt r) := by
    field_simp
    ring
  rw [hcomb]
  positivity

/-- `z ↦ (Real.exp (Real.sqrt ‖z‖) : EReal)` is planar subharmonic on `ℂ`. -/
theorem isPlanarSubharmonic_exp_sqrt_norm :
    IsPlanarSubharmonic (fun z : ℂ ↦ (Real.exp (Real.sqrt ‖z‖) : EReal)) :=
  ⟨isPlurisubharmonicOn_exp_sqrt_norm, 0, EReal.bot_lt_coe _⟩

/-- **General constant-interior radial gluing**: if `0 < R`, `h : ℝ → ℝ` is continuous on `Ici R`
and `C²` on `Ioi R` with `0 ≤ deriv (deriv h) r + deriv h r / r` for all `R < r`, and
`h R ≤ c` with `∀ r, R < r → c ≤ h r`, then
`z ↦ if ‖z‖ ≤ R then (c : EReal) else (h ‖z‖ : EReal)` is plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_gluing_const_radial {h : ℝ → ℝ} {R c : ℝ} (hR : 0 < R)
    (hh_cont : ContinuousOn h (Ici R)) (hh_c2 : ContDiffOn ℝ 2 h (Ioi R))
    (hlap : ∀ r : ℝ, R < r → 0 ≤ deriv (deriv h) r + deriv h r / r)
    (hh_bd : h R ≤ c) (hh_ge : ∀ r : ℝ, R < r → c ≤ h r) :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦ if ‖z‖ ≤ R then (c : EReal) else (h ‖z‖ : EReal)) univ := by
  classical
  let S : Set ℂ := {z : ℂ | R < ‖z‖}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hv_cont : ContinuousOn (fun z : ℂ ↦ h ‖z‖) (univ ∩ closure S) := by
    refine hh_cont.comp continuous_norm.continuousOn fun z hz ↦ ?_
    have hz_cl : z ∈ closure S := hz.2
    have hnorm_ge : R ≤ ‖z‖ := by
      by_contra! hlt
      obtain ⟨w, hw1, hw2⟩ := Metric.mem_closure_iff.1 hz_cl (R - ‖z‖) (sub_pos.2 hlt)
      have hwn : ‖w‖ < R := by
        have hdw : dist z w < R - ‖z‖ := hw2
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ = ‖z‖ + dist z w := by rw [dist_eq_norm, norm_sub_rev]
          _ < ‖z‖ + (R - ‖z‖) := by linarith
          _ = R := by ring
      exact hwn.not_ge (le_of_lt hw1)
    exact hnorm_ge
  have hv_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (h ‖z‖ : EReal)) S := by
    refine isPlurisubharmonicOn_of_locally hS_open fun z hz ↦ ?_
    refine ⟨{w : ℂ | R < ‖w‖ ∧ ‖w‖ < ‖z‖ + 1},
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const),
      ⟨hz, by linarith⟩, fun _ hw ↦ hw.1, ?_⟩
    exact isPlurisubharmonicOn_radial_of_laplacian_nonneg_annulus hR.le
      (hh_c2.mono fun _ hr ↦ hr.1) fun r hr ↦ hlap r hr.1
  have h_glued := isPlurisubharmonicOn_gluing_subset_of_le isOpen_univ hS_open (subset_univ S)
    (isPlurisubharmonicOn_coe_const c univ) hv_cont hv_psh fun ζ ⟨_, hζ_cl, hζ_nint⟩ ↦ ?_
  · refine h_glued.congr fun z _ ↦ ?_
    by_cases hz : ‖z‖ ≤ R
    · have hnotS : z ∉ S := fun hmem ↦ hz.not_gt hmem
      simp [S, hz]
    · have hzS : z ∈ S := lt_of_not_ge hz
      have hle : c ≤ h ‖z‖ := hh_ge ‖z‖ hzS
      change (if z ∈ S then max (c : EReal) (h ‖z‖ : EReal) else (c : EReal)) =
        if ‖z‖ ≤ R then (c : EReal) else (h ‖z‖ : EReal)
      rw [ite_eq_left hzS, ite_eq_right hz]
      exact max_eq_right (EReal.coe_le_coe_iff.2 hle)
  · have hnorm_ge : R ≤ ‖ζ‖ := by
      by_contra! hlt
      obtain ⟨w, hwS, hdw⟩ := Metric.mem_closure_iff.1 hζ_cl (R - ‖ζ‖) (sub_pos.2 hlt)
      have hwn : ‖w‖ < R := by
        calc ‖w‖ = ‖ζ + (w - ζ)‖ := by ring_nf
          _ ≤ ‖ζ‖ + ‖w - ζ‖ := norm_add_le _ _
          _ = ‖ζ‖ + dist ζ w := by rw [dist_eq_norm, norm_sub_rev]
          _ < ‖ζ‖ + (R - ‖ζ‖) := by linarith
          _ = R := by ring
      exact hwn.not_ge (le_of_lt hwS)
    have hnorm_le : ‖ζ‖ ≤ R := by
      by_contra! hgt
      exact hζ_nint (by rw [hS_open.interior_eq]; exact hgt)
    have hnorm_eq : ‖ζ‖ = R := le_antisymm hnorm_le hnorm_ge
    simpa [hnorm_eq] using EReal.coe_le_coe_iff.2 hh_bd

/-- The piecewise-glued radial potential
`z ↦ if ‖z‖ ≤ exp (exp 1) then exp (exp 1) else exp (log ‖z‖ / log (log ‖z‖))`
is plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_exp_div_log_norm :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦
        if ‖z‖ ≤ Real.exp (Real.exp 1) then (Real.exp (Real.exp 1) : EReal)
        else (Real.exp (Real.log ‖z‖ / Real.log (Real.log ‖z‖)) : EReal)) univ := by
  let R₀ : ℝ := Real.exp (Real.exp 1)
  have hR₀_pos : 0 < R₀ := Real.exp_pos _
  let h : ℝ → ℝ := fun r ↦ Real.exp (Real.log r / Real.log (Real.log r))
  have hh_cont : ContinuousOn h (Ici R₀) := by
    intro r hr
    have hr_pos : 0 < r := hR₀_pos.trans_le hr
    have hlog_ge : Real.exp 1 ≤ Real.log r :=
      (Real.le_log_iff_exp_le hr_pos).2 hr
    have hll_pos : 1 ≤ Real.log (Real.log r) :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlog_ge)).2 hlog_ge
    refine ContinuousAt.continuousWithinAt ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact (Real.continuousAt_log hr_pos.ne').div
      ((Real.continuousAt_log (lt_of_lt_of_le (Real.exp_pos 1) hlog_ge).ne').comp
        (Real.continuousAt_log hr_pos.ne')) (by linarith)
  have hh_c2 : ContDiffOn ℝ 2 h (Ioi R₀) := by
    intro r hr
    have hr_pos : 0 < r := hR₀_pos.trans hr
    have hlog_gt : Real.exp 1 < Real.log r :=
      (Real.lt_log_iff_exp_lt hr_pos).2 hr
    have hll_gt : 1 < Real.log (Real.log r) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hlog_gt)).2 hlog_gt
    have hc_log : ContDiffAt ℝ 2 Real.log r := Real.contDiffAt_log.2 hr_pos.ne'
    have hc_ll : ContDiffAt ℝ 2 (fun t ↦ Real.log (Real.log t)) r :=
      (Real.contDiffAt_log.2 (lt_trans (Real.exp_pos 1) hlog_gt).ne').comp r hc_log
    exact (Real.contDiff_exp.contDiffAt.comp r
      (hc_log.div hc_ll (by linarith))).contDiffWithinAt
  have hh_bd : h R₀ ≤ R₀ := by
    dsimp [h, R₀]
    rw [Real.log_exp, Real.log_exp, div_one]
  have hh_ge : ∀ r : ℝ, R₀ < r → R₀ ≤ h r := fun r hr ↦ by
    have hr_pos : 0 < r := hR₀_pos.trans hr
    have hlog_gt : Real.exp 1 < Real.log r := (Real.lt_log_iff_exp_lt hr_pos).2 hr
    have hll_gt : 1 < Real.log (Real.log r) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hlog_gt)).2 hlog_gt
    dsimp [h, R₀]
    rw [Real.exp_le_exp]
    have hlog_x_le : Real.log (Real.log r) ≤ Real.log r / Real.exp 1 := by
      have hx_pos : 0 < Real.log r := lt_trans (Real.exp_pos 1) hlog_gt
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
      rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hmul : Real.exp 1 * Real.log (Real.log r) ≤ Real.log r := by
      calc Real.exp 1 * Real.log (Real.log r)
          ≤ Real.exp 1 * (Real.log r / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hlog_x_le (Real.exp_pos 1).le
        _ = Real.log r := mul_div_cancel₀ _ (Real.exp_pos 1).ne'
    exact (le_div_iff₀ (by linarith)).2 hmul
  refine isPlurisubharmonicOn_gluing_const_radial hR₀_pos hh_cont hh_c2 (fun r hr ↦ ?_) hh_bd hh_ge
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / Real.log s)
  have hr_pos : 0 < r := hR₀_pos.trans hr
  have hs_gt : Real.exp 1 < Real.log r := (Real.lt_log_iff_exp_lt hr_pos).2 hr
  have hs_pos : 0 < Real.log r := lt_trans (Real.exp_pos 1) hs_gt
  have hls_gt : 1 < Real.log (Real.log r) := (Real.lt_log_iff_exp_lt hs_pos).2 hs_gt
  have hg_c2 : ContDiffAt ℝ 2 g (Real.log r) := by
    have hs0 : Real.log r ≠ 0 := hs_pos.ne'
    have hls0 : Real.log (Real.log r) ≠ 0 := by linarith
    exact Real.contDiff_exp.contDiffAt.comp (Real.log r)
      (contDiffAt_id.div (Real.contDiffAt_log.2 hs0) hls0)
  have h_lap_eq : deriv (deriv h) r + deriv h r / r = deriv (deriv g) (Real.log r) / r ^ 2 := by
    let z : ℂ := (r : ℂ)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
    have hzn : ‖z‖ = r := Complex.norm_of_nonneg hr_pos.le
    have hh_at : ContDiffAt ℝ 2 h ‖z‖ := by
      rw [hzn]
      exact (hh_c2.contDiffAt (isOpen_Ioi.mem_nhds hr))
    have hg_at : ContDiffAt ℝ 2 g (Real.log ‖z‖) := by rwa [hzn]
    have h1 := laplacian_comp_norm_complex_eq hh_at hz
    have h2 := laplacian_comp_log_norm_complex_eq hg_at hz
    rw [hzn] at h1 h2
    exact h1.symm.trans h2
  rw [h_lap_eq]
  refine div_nonneg ?_ (sq_nonneg r)
  let s : ℝ := Real.log r
  let L : ℝ := Real.log s
  have hev_g : deriv g =ᶠ[𝓝 s] fun t : ℝ ↦
      g t * ((Real.log t - 1) / (Real.log t) ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_gt] with t ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
    have hlt_gt : 1 < Real.log t := (Real.lt_log_iff_exp_lt ht_pos).2 ht
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / Real.log x)
        ((Real.log t - 1) / (Real.log t) ^ 2) t := by
      have h1 := (hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') (by linarith)
      have h_eq : (id / Real.log : ℝ → ℝ) = fun x : ℝ ↦ x / Real.log x := rfl
      have h_val : (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 =
          (Real.log t - 1) / Real.log t ^ 2 := by
        simp only [id_eq, one_mul]
        field_simp [ht_pos.ne']
      rwa [h_eq, h_val] at h1
    have hexp := (Real.hasDerivAt_exp (t / Real.log t)).comp t hdiv
    exact hexp.deriv
  have hd_g : deriv g s = g s * ((L - 1) / L ^ 2) := hev_g.eq_of_nhds
  have hd_fac : HasDerivAt (fun t : ℝ ↦ (Real.log t - 1) / (Real.log t) ^ 2)
      ((2 - L) / (s * L ^ 3)) s := by
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.log t - 1) s⁻¹ s :=
      (Real.hasDerivAt_log hs_pos.ne').sub_const 1
    have hden : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * L * s⁻¹) s := by
      have hp := (Real.hasDerivAt_log hs_pos.ne').pow 2
      have hp' : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * L * s⁻¹) s := by
        convert hp using 1
        dsimp only [L]; ring
      exact hp'
    have hq := hnum.div hden (by positivity)
    convert hq using 1
    have hL_ne : L ≠ 0 := by linarith
    dsimp only [L]
    field_simp [hs_pos.ne', hL_ne]
    ring
  have hd2_g : deriv (deriv g) s =
      g s * (((L - 1) / L ^ 2) ^ 2 + (2 - L) / (s * L ^ 3)) := by
    have hg_at : HasDerivAt g (g s * ((L - 1) / L ^ 2)) s := by
      have h1 : ContDiffAt ℝ 1 g s := hg_c2.of_le (by norm_num)
      rw [← hd_g]
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have h_fn_eq : (fun t : ℝ ↦ g t * ((Real.log t - 1) / (Real.log t) ^ 2)) =
        g * (fun t : ℝ ↦ (Real.log t - 1) / (Real.log t) ^ 2) := rfl
    rw [hev_g.deriv_eq, h_fn_eq, (hg_at.mul hd_fac).deriv]
    ring
  rw [hd2_g]
  have hcomb : ((L - 1) / L ^ 2) ^ 2 + (2 - L) / (s * L ^ 3) =
      (s * (L - 1) ^ 2 + L * (2 - L)) / (s * L ^ 4) := by
    have hL_ne : L ≠ 0 := by linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    dsimp only [L] at hL_ne ⊢
    field_simp [hs_ne, hL_ne]
  rw [hcomb]
  refine mul_nonneg (Real.exp_pos _).le (div_nonneg ?_ (by positivity))
  rcases le_or_gt L 2 with hL2 | hL2
  · have h1 : 0 ≤ s * (L - 1) ^ 2 := by positivity
    have h2 : 0 ≤ L * (2 - L) := mul_nonneg (by linarith) (sub_nonneg.2 hL2)
    linarith
  · have hL_sub : L ≤ 2 * (L - 1) := by linarith
    have h_alg : L * (L - 2) ≤ 2 * (L - 1) ^ 2 := by nlinarith
    have h_s_gt : 2 ≤ s := by
      have hexp1 : 2 < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      exact hexp1.le.trans hs_gt.le
    have h_mul : 2 * (L - 1) ^ 2 ≤ s * (L - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right h_s_gt (sq_nonneg _)
    linarith

/-- `z ↦ if ‖z‖ ≤ exp (exp 1) then exp (exp 1) else exp (log ‖z‖ / log (log ‖z‖))` is planar
subharmonic on `ℂ`. -/
theorem isPlanarSubharmonic_exp_div_log_norm :
    IsPlanarSubharmonic
      (fun z : ℂ ↦
        if ‖z‖ ≤ Real.exp (Real.exp 1) then (Real.exp (Real.exp 1) : EReal)
        else (Real.exp (Real.log ‖z‖ / Real.log (Real.log ‖z‖)) : EReal)) :=
  ⟨isPlurisubharmonicOn_exp_div_log_norm, 0, by
    have h0 : ‖(0 : ℂ)‖ ≤ Real.exp (Real.exp 1) := by simpa using (Real.exp_pos _).le
    change ⊥ < if ‖(0 : ℂ)‖ ≤ Real.exp (Real.exp 1) then (Real.exp (Real.exp 1) : EReal) else _
    rw [ite_eq_left h0]
    exact EReal.bot_lt_coe _⟩

end ConcretePotentials

/-! ### 2. The Puncture Lemma -/

section PunctureLemma

/-- Local radial-logarithmic puncture model on a disc around `a`: equals `M` at `a` when
`ε = 0` and `⊥` at `a` when `ε ≠ 0`, and `M + m * ‖z - a‖ ^ 2 + ε * Real.log (‖z - a‖ / r)` for
`z ≠ a`. -/
noncomputable def punctureDiscModel (a : ℂ) (r M m ε : ℝ) (z : ℂ) : EReal :=
  let _ : Decidable (z = a) := Classical.propDecidable _
  let _ : Decidable (ε = 0) := Classical.propDecidable _
  if z = a then (if ε = 0 then (M : EReal) else ⊥)
  else ((M + m * ‖z - a‖ ^ 2 + ε * Real.log (‖z - a‖ / r) : ℝ) : EReal)

/-- On any punctured disc `ball a r \ {a}` (`0 < r`), `punctureDiscModel a r M m ε` agrees with
`M + m * ‖z - a‖ ^ 2 + ε * Real.log (‖z - a‖ / r)`. -/
@[simp]
theorem punctureDiscModel_apply_ne {a : ℂ} {r M m ε : ℝ} {z : ℂ} (hz : z ≠ a) :
    punctureDiscModel a r M m ε z =
      ((M + m * ‖z - a‖ ^ 2 + ε * Real.log (‖z - a‖ / r) : ℝ) : EReal) := by
  simp [punctureDiscModel, hz]

/-- At the center `a` with `ε ≠ 0`, `punctureDiscModel a r M m ε a = ⊥`. -/
@[simp]
theorem punctureDiscModel_apply_self (a : ℂ) (r M m : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    punctureDiscModel a r M m ε a = ⊥ := by
  simp [punctureDiscModel, hε]

/-- At the center `a` with `ε = 0`, `punctureDiscModel a r M m 0 a = (M : EReal)`. -/
@[simp]
theorem punctureDiscModel_apply_self_zero (a : ℂ) (r M m : ℝ) :
    punctureDiscModel a r M m 0 a = (M : EReal) := by
  simp [punctureDiscModel]

private lemma laplacian_mul_norm_sub_sq (c : ℝ) (a z : ℂ) :
    Δ (fun w : ℂ ↦ c * ‖w - a‖ ^ 2) z = 4 * c := by
  have hc2_shift : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w + (-a)‖ ^ 2) z :=
    ((contDiff_norm_sq ℂ).comp (contDiff_id.add contDiff_const)).contDiffAt
  have h_lap := hc2_shift.laplacian_CLM_comp_left
    (l := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c)
  have h_smul2 : (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c) ∘
      (fun w : ℂ ↦ ‖w + (-a)‖ ^ 2) = fun w : ℂ ↦ c * ‖w - a‖ ^ 2 := by
    ext w; simp [sub_eq_add_neg, mul_comm]
  rw [← h_smul2, h_lap, TauCeti.laplacian_comp_add_right (fun w : ℂ ↦ ‖w‖ ^ 2) (-a)]
  simp only [Function.comp_apply, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
  ring

/-- `punctureDiscModel a r M m ε` is plurisubharmonic on `ℂ` whenever `0 < r`, `0 ≤ m`, and
`0 ≤ ε`. -/
theorem isPlurisubharmonicOn_punctureDiscModel {a : ℂ} {r M m ε : ℝ} (hr : 0 < r)
    (hm : 0 ≤ m) (hε : 0 ≤ ε) :
    IsPlurisubharmonicOn (punctureDiscModel a r M m ε) univ := by
  have h1 : IsPlurisubharmonicOn
      (fun z : ℂ ↦ ((M + m * ‖z - a‖ ^ 2 : ℝ) : EReal)) univ := by
    refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
      isOpen_univ ?_).2 fun z _ ↦ ?_
    · exact (contDiff_const.add
        ((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const) |>.const_smul m)).contDiffOn
    · have hc2 : ContDiff ℝ 2 (fun w : ℂ ↦ m * ‖w - a‖ ^ 2) :=
        ((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).const_smul m
      have h_add : Δ (fun w : ℂ ↦ M + m * ‖w - a‖ ^ 2) z =
          Δ (fun _ : ℂ ↦ M) z + Δ (fun w : ℂ ↦ m * ‖w - a‖ ^ 2) z :=
        (contDiffAt_const.laplacian_add (hc2.contDiffAt))
      have h_c : Δ (fun _ : ℂ ↦ M) z = 0 := by simp [InnerProductSpace.laplacian_const]
      rw [h_add, h_c, zero_add, laplacian_mul_norm_sub_sq]
      positivity
  have h2 : IsPlurisubharmonicOn
      (fun z : ℂ ↦ (ε : EReal) * (ENNReal.log (ENNReal.ofReal ‖z - a‖) - (Real.log r : EReal)))
      univ := by
    have hlog := (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (differentiableOn_id.sub (differentiableOn_const a))).add
      (isPlurisubharmonicOn_coe_const (-Real.log r) univ)
    have hlog' := hlog.const_mul hε
    refine hlog'.congr fun z _ ↦ ?_
    simp [sub_eq_add_neg, EReal.coe_neg]
  refine (h1.add h2).congr fun z _ ↦ ?_
  by_cases hz : z = a
  · subst hz
    by_cases hε0 : ε = 0
    · subst hε0
      simp [punctureDiscModel]
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      have h_bot : ((ε : EReal) * (⊥ + ((-Real.log r : ℝ) : EReal))) = ⊥ := by
        rw [EReal.bot_add ((-Real.log r : ℝ) : EReal), EReal.coe_mul_bot_of_pos hε_pos]
      simpa [punctureDiscModel_apply_self _ _ _ _ hε0, ENNReal.log_zero, sub_eq_add_neg,
        EReal.coe_neg] using h_bot
  · have hpos : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    simp only [punctureDiscModel_apply_ne hz, Pi.add_apply]
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
      Real.log_div hpos.ne' hr.ne']

/-- **Boundary-bounded finite puncture gluing.** Let `U ⊆ ℂ` be open, `a : ι → ℂ` a finite
family of centers whose closed discs `closedBall (a k) (r k)` (`0 < r k`) are pairwise disjoint
and contained in `U`, and `u : ℂ → EReal` plurisubharmonic on `U`. Given boundary lower bounds
`(M k + m k * r k ^ 2 : EReal) ≤ u z` on `sphere (a k) (r k)` (`0 ≤ m k`, `0 < ε k`), gluing
`max (u z) (punctureDiscModel (a k) (r k) (M k) (m k) (ε k) z)` inside `ball (a k) (r k)` and
`u z` outside yields a plurisubharmonic function on `U`. -/
theorem isPlurisubharmonicOn_puncture_finite {ι : Type*} [Finite ι]
    {U : Set ℂ} (hU : IsOpen U) {u : ℂ → EReal} (hu : IsPlurisubharmonicOn u U)
    {a : ι → ℂ} {r M m ε : ι → ℝ} (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hε : ∀ k, 0 < ε k) (hsub : ∀ k, closedBall (a k) (r k) ⊆ U)
    (hdisj : Pairwise fun j k ↦ Disjoint (closedBall (a j) (r j)) (closedBall (a k) (r k)))
    (hbd : ∀ k, ∀ z ∈ sphere (a k) (r k), (M k + m k * r k ^ 2 : EReal) ≤ u z) :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦
        let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _
        if h : ∃ k, z ∈ ball (a k) (r k) then
          max (u z) (punctureDiscModel (a h.choose) (r h.choose) (M h.choose)
            (m h.choose) (ε h.choose) z)
        else u z)
      U := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let S : Set ℂ := ⋃ k, ball (a k) (r k)
  let v : ℂ → EReal := fun z ↦
    if h : ∃ k, z ∈ ball (a k) (r k) then
      punctureDiscModel (a h.choose) (r h.choose) (M h.choose) (m h.choose) (ε h.choose) z
    else ⊥
  have hS_open : IsOpen S := isOpen_iUnion fun k ↦ isOpen_ball
  have hS_sub : S ⊆ U := iUnion_subset fun k ↦ ball_subset_closedBall.trans (hsub k)
  have hv_psh : IsPlurisubharmonicOn v S := by
    refine isPlurisubharmonicOn_of_locally hS_open fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    refine ⟨ball (a k) (r k), isOpen_ball, hk, subset_iUnion (fun j ↦ ball (a j) (r j)) k, ?_⟩
    have h_eq : EqOn (punctureDiscModel (a k) (r k) (M k) (m k) (ε k)) v (ball (a k) (r k)) :=
      fun w hw ↦ by
        have hex : ∃ j, w ∈ ball (a j) (r j) := ⟨k, hw⟩
        dsimp only [v]
        rw [dite_eq_left hex]
        have h_uniq : hex.choose = k := by
          by_contra hne
          exact (hdisj hne).notMem_of_mem_left (ball_subset_closedBall hex.choose_spec)
            (ball_subset_closedBall hw)
        rw [h_uniq]
    exact ((isPlurisubharmonicOn_punctureDiscModel (hr k) (hm k) (hε k).le).mono
      (subset_univ _)).congr h_eq
  refine (isPlurisubharmonicOn_gluing_subset hU hS_open hS_sub hu hv_psh
      fun ζ ⟨_, hζ_cl, hζ_nint⟩ ↦ ?_).congr
    fun z _ ↦ ?_
  · have h_cl_eq : closure S = ⋃ k, closedBall (a k) (r k) := by
      rw [closure_iUnion_of_finite]
      exact iUnion_congr fun k ↦ closure_ball (a k) (hr k).ne'
    rw [h_cl_eq] at hζ_cl
    obtain ⟨k, hk_cb⟩ := mem_iUnion.1 hζ_cl
    have hk_sph : ζ ∈ sphere (a k) (r k) := by
      refine mem_sphere_iff_norm.2 (le_antisymm (mem_closedBall_iff_norm.1 hk_cb) ?_)
      by_contra! hlt
      exact hζ_nint (by rw [hS_open.interior_eq]; exact mem_iUnion.2 ⟨k, mem_ball_iff_norm.2 hlt⟩)
    have h_disj_other : ∀ j ≠ k, ζ ∉ closedBall (a j) (r j) := fun j hjk hmem ↦
      (hdisj hjk).notMem_of_mem_left hmem hk_cb
    have h_ball_other : ∃ ρ > 0, ∀ j ≠ k, Disjoint (ball ζ ρ) (ball (a j) (r j)) := by
      have h_closed : IsClosed (⋃ j ∈ ({k}ᶜ : Set ι), closedBall (a j) (r j)) :=
        Set.toFinite ({k}ᶜ : Set ι) |>.isClosed_biUnion fun j _ ↦ isClosed_closedBall
      have h_not_mem : ζ ∉ ⋃ j ∈ ({k}ᶜ : Set ι), closedBall (a j) (r j) := by
        simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop, not_exists, not_and]
        exact h_disj_other
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h_closed.isOpen_compl ζ h_not_mem
      refine ⟨ρ, hρ, fun j hjk ↦ disjoint_left.2 fun w hw1 hw2 ↦ hball hw1 ?_⟩
      exact mem_biUnion hjk (ball_subset_closedBall hw2)
    obtain ⟨ρ, hρ, hdisj_ρ⟩ := h_ball_other
    have hv_eq_ev : ∀ᶠ w in 𝓝[S] ζ,
        v w = ((M k + m k * ‖w - a k‖ ^ 2 + ε k * Real.log (‖w - a k‖ / r k) : ℝ) : EReal) := by
      rw [eventually_nhdsWithin_iff]
      have h_ne_a : ζ ≠ a k := fun heq ↦ by
        rw [heq, mem_sphere_iff_norm, sub_self, norm_zero] at hk_sph
        exact (hr k).ne' hk_sph.symm
      filter_upwards [ball_mem_nhds ζ hρ, eventually_ne_nhds h_ne_a] with w hw_ρ hw_a hw_S
      obtain ⟨j, hj⟩ := mem_iUnion.1 hw_S
      have hjk : j = k := by
        by_contra hne
        exact (hdisj_ρ j hne).notMem_of_mem_left hw_ρ hj
      subst hjk
      have hex : ∃ i, w ∈ ball (a i) (r i) := ⟨j, hj⟩
      have h_uniq : hex.choose = j := by
        by_contra hne
        exact (hdisj hne).notMem_of_mem_left (ball_subset_closedBall hex.choose_spec)
          (ball_subset_closedBall hj)
      dsimp only [v]
      rw [dite_eq_left hex, h_uniq, punctureDiscModel_apply_ne hw_a]
    have h_tend_model : Tendsto
        (fun w : ℂ ↦ ((M k + m k * ‖w - a k‖ ^ 2 +
          ε k * Real.log (‖w - a k‖ / r k) : ℝ) : EReal))
        (𝓝[S] ζ) (𝓝 ((M k + m k * r k ^ 2 : ℝ) : EReal)) := by
      have h_real : ContinuousAt
          (fun w : ℂ ↦ M k + m k * ‖w - a k‖ ^ 2 + ε k * Real.log (‖w - a k‖ / r k)) ζ := by
        have h_n : ‖ζ - a k‖ = r k := mem_sphere_iff_norm.1 hk_sph
        refine ((continuousAt_const.add (continuousAt_const.mul
          (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousAt))).add
          (continuousAt_const.mul ((Real.continuousAt_log
            (by rw [h_n, div_self (hr k).ne']; norm_num)).comp
            ((continuous_norm.comp
              (continuous_id.sub continuous_const)).continuousAt.div_const _))))
      have h_val : M k + m k * ‖ζ - a k‖ ^ 2 + ε k * Real.log (‖ζ - a k‖ / r k) =
          M k + m k * r k ^ 2 := by
        rw [mem_sphere_iff_norm.1 hk_sph, div_self (hr k).ne', Real.log_one, mul_zero, add_zero]
      rw [← h_val]
      exact ((EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
        h_real.tendsto).mono_left nhdsWithin_le_nhds
    have hv_tend : Tendsto v (𝓝[S] ζ) (𝓝 ((M k + m k * r k ^ 2 : ℝ) : EReal)) :=
      h_tend_model.congr' (EventuallyEq.symm hv_eq_ev)
    have : (𝓝[S] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h_cl_eq ▸ mem_iUnion.2 ⟨k, hk_cb⟩)
    rw [hv_tend.limsup_eq]
    exact hbd k ζ hk_sph
  · by_cases hzS : z ∈ S
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hzS
      have hex : ∃ j, z ∈ ball (a j) (r j) := ⟨k, hk⟩
      change (if z ∈ S then max (u z) (v z) else u z) = _
      rw [ite_eq_left hzS]
      dsimp only [v]
      rw [dite_eq_left hex]
      have hd : (let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _;
          if h : ∃ k, z ∈ ball (a k) (r k) then
            max (u z) (punctureDiscModel (a h.choose) (r h.choose) (M h.choose)
              (m h.choose) (ε h.choose) z)
          else u z) = max (u z) (punctureDiscModel (a hex.choose) (r hex.choose)
            (M hex.choose) (m hex.choose) (ε hex.choose) z) := dite_eq_left hex
      exact hd.symm
    · have hnot : ¬ ∃ k, z ∈ ball (a k) (r k) := fun h ↦ hzS (mem_iUnion.2 h)
      change (if z ∈ S then max (u z) (v z) else u z) = _
      rw [ite_eq_right hzS]
      have hd : (let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _;
          if h : ∃ k, z ∈ ball (a k) (r k) then
            max (u z) (punctureDiscModel (a h.choose) (r h.choose) (M h.choose)
              (m h.choose) (ε h.choose) z)
          else u z) = u z := dite_eq_right hnot
      exact hd.symm

/-- Canonical harmonic extension of `g : ℂ → ℝ` from `sphere a r` to `closedBall a r` (`0 < r`),
defined by rescaling `planarPoissonExtensionUnitDisc`. -/
noncomputable def planarPoissonExtensionDisc (g : ℂ → ℝ) (a : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  planarPoissonExtensionUnitDisc (fun w : ℂ ↦ g (a + (r : ℂ) * w)) (((r : ℂ)⁻¹) * (z - a))

/-- On `sphere a r` (`0 < r`), `planarPoissonExtensionDisc g a r` agrees with `g`. -/
theorem planarPoissonExtensionDisc_apply_sphere {g : ℂ → ℝ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    {ζ : ℂ} (hζ : ζ ∈ sphere a r) :
    planarPoissonExtensionDisc g a r ζ = g ζ := by
  have hζ0 : ((r : ℂ)⁻¹) * (ζ - a) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_of_nonneg hr.le,
      mem_sphere_iff_norm.1 hζ, inv_mul_cancel₀ hr.ne']
  dsimp only [planarPoissonExtensionDisc]
  rw [planarPoissonExtensionUnitDisc_apply_sphere hζ0]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul, add_sub_cancel]

/-- On `closedBall a r` (`0 < r`), `planarPoissonExtensionDisc g a r` is continuous whenever `g` is
continuous on `sphere a r`. -/
theorem continuousOn_planarPoissonExtensionDisc {g : ℂ → ℝ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (sphere a r)) :
    ContinuousOn (planarPoissonExtensionDisc g a r) (closedBall a r) := by
  have hg0 : ContinuousOn (fun w : ℂ ↦ g (a + (r : ℂ) * w)) (sphere (0 : ℂ) 1) := by
    refine hg.comp (by fun_prop : Continuous fun w : ℂ ↦ a + (r : ℂ) * w).continuousOn
      fun w hw ↦ ?_
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.1 hw, mul_one]
  refine (continuousOn_planarPoissonExtensionUnitDisc hg0).comp
    (by fun_prop : Continuous fun z : ℂ ↦ ((r : ℂ)⁻¹) * (z - a)).continuousOn fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg hr.le]
  exact inv_mul_le_one_of_le₀ (mem_closedBall_iff_norm.1 hz) hr.le

/-- Both `planarPoissonExtensionDisc g a r` and its negation are plurisubharmonic on `ball a r`
(`0 < r`) whenever `g` is continuous on `sphere a r`. -/
theorem isPlurisubharmonicOn_planarPoissonExtensionDisc_and_neg (g : ℂ → ℝ) (a : ℂ) {r : ℝ}
    (hr : 0 < r) (hg : ContinuousOn g (sphere a r)) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (planarPoissonExtensionDisc g a r z : EReal)) (ball a r) ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ (-planarPoissonExtensionDisc g a r z : EReal))
        (ball a r) := by
  have hg0 : ContinuousOn (fun w : ℂ ↦ g (a + (r : ℂ) * w)) (sphere (0 : ℂ) 1) := by
    refine hg.comp (by fun_prop : Continuous fun w : ℂ ↦ a + (r : ℂ) * w).continuousOn
      fun w hw ↦ ?_
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.1 hw, mul_one]
  have hc2 := (contDiffOn_and_leviForm_planarPoissonExtensionUnitDisc hg0).1
  have hlevi := (contDiffOn_and_leviForm_planarPoissonExtensionUnitDisc hg0).2
  have hpos₀ : IsPlurisubharmonicOn
      (fun w : ℂ ↦ (planarPoissonExtensionUnitDisc (fun ζ ↦ g (a + (r : ℂ) * ζ)) w : EReal))
      (ball (0 : ℂ) 1) := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hc2).2 fun w hw d ↦ ?_
    rw [hlevi w hw]; simp
  have hneg₀ : IsPlurisubharmonicOn
      (fun w : ℂ ↦ (-planarPoissonExtensionUnitDisc (fun ζ ↦ g (a + (r : ℂ) * ζ)) w : EReal))
      (ball (0 : ℂ) 1) := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hc2.neg).2 fun w hw d ↦ ?_
    change 0 ≤ (TauCeti.leviForm (-planarPoissonExtensionUnitDisc _) w d d).re
    rw [TauCeti.leviForm_neg, hlevi w hw]; simp
  let L : ℂ →L[ℂ] ℂ := ((r : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ
  let c : ℂ := -(((r : ℂ)⁻¹) * a)
  have hLc : ∀ z : ℂ, L z + c = ((r : ℂ)⁻¹) * (z - a) := fun z ↦ by
    simp [L, c, smul_eq_mul]; ring
  have hset : {z : ℂ | L z + c ∈ ball (0 : ℂ) 1} = ball a r := by
    ext z
    rw [mem_ofPred_eq, hLc, mem_ball_zero_iff, mem_ball_iff_norm, norm_mul, norm_inv,
      Complex.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
  refine ⟨?_, ?_⟩
  · have h1 := hpos₀.comp_continuousLinearMap_add_const L c
    rw [hset] at h1
    exact h1.congr fun z _ ↦ by dsimp only [planarPoissonExtensionDisc]; rw [hLc]
  · have h1 := hneg₀.comp_continuousLinearMap_add_const L c
    rw [hset] at h1
    exact h1.congr fun z _ ↦ by dsimp only [planarPoissonExtensionDisc]; rw [hLc]

/-- Maximum principle for `planarPoissonExtensionDisc`: if `∀ ζ ∈ sphere a r, g ζ ≤ M`, then
`planarPoissonExtensionDisc g a r z ≤ M` on `closedBall a r`. -/
theorem planarPoissonExtensionDisc_le_of_sphere_le {g : ℂ → ℝ} {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (sphere a r)) (hM : ∀ ζ ∈ sphere a r, g ζ ≤ M) :
    ∀ z ∈ closedBall a r, planarPoissonExtensionDisc g a r z ≤ M := by
  have hsub : IsPlurisubharmonicOn (fun z : ℂ ↦ (planarPoissonExtensionDisc g a r z : EReal))
      (interior (closedBall a r)) := by
    rw [interior_closedBall a hr.ne']
    exact (isPlurisubharmonicOn_planarPoissonExtensionDisc_and_neg g a hr hg).1
  obtain ⟨η₀, hη₀_fr, hη₀_max⟩ := hsub.exists_mem_frontier_forall_le (isCompact_closedBall a r)
    (nonempty_closedBall.2 hr.le)
    ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
      (continuousOn_planarPoissonExtensionDisc hr hg)).upperSemicontinuousOn
  have hη₀_sph : η₀ ∈ sphere a r := by rwa [frontier_closedBall a hr.ne'] at hη₀_fr
  intro z hz
  exact (EReal.coe_le_coe_iff.1 (hη₀_max z hz)).trans
    ((planarPoissonExtensionDisc_apply_sphere hr hη₀_sph).le.trans (hM η₀ hη₀_sph))

/-- Canonical Puncture Lemma potential for `u : ℂ → ℝ` and discs `ball (a k) (r k)` with
Laplacian lower bounds `m k`: equals
`planarPoissonExtensionDisc u (a k) (r k) z + punctureDiscModel (a k) (r k) 0 0 ε_k z`
(where `ε_k = (3 / 16) * m k * r k ^ 2`) on `ball (a k) (r k)` and `u z` outside
`⋃ k, ball (a k) (r k)`. -/
noncomputable def puncturePotential {ι : Type*} (u : ℂ → ℝ) (a : ι → ℂ) (r m : ι → ℝ)
    (z : ℂ) : EReal :=
  let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _
  if h : ∃ k, z ∈ ball (a k) (r k) then
    (planarPoissonExtensionDisc u (a h.choose) (r h.choose) z : EReal) +
      punctureDiscModel (a h.choose) (r h.choose) 0 0
        ((3 / 16 : ℝ) * m h.choose * r h.choose ^ 2) z
  else (u z : EReal)

/-- Definitional unfolding of `puncturePotential`. -/
theorem puncturePotential_def {ι : Type*} (u : ℂ → ℝ) (a : ι → ℂ) (r m : ι → ℝ) (z : ℂ) :
    puncturePotential u a r m z =
      let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _
      if h : ∃ k, z ∈ ball (a k) (r k) then
        (planarPoissonExtensionDisc u (a h.choose) (r h.choose) z : EReal) +
          punctureDiscModel (a h.choose) (r h.choose) 0 0
            ((3 / 16 : ℝ) * m h.choose * r h.choose ^ 2) z
      else (u z : EReal) :=
  rfl

/-- Outside `⋃ k, ball (a k) (r k)`, `puncturePotential u a r m z` agrees with `(u z : EReal)`. -/
@[simp]
theorem puncturePotential_apply_of_notMem {ι : Type*} (u : ℂ → ℝ) (a : ι → ℂ) (r m : ι → ℝ)
    {z : ℂ} (hz : ∀ k, z ∉ ball (a k) (r k)) :
    puncturePotential u a r m z = (u z : EReal) := by
  let _ : Decidable (∃ k, z ∈ ball (a k) (r k)) := Classical.propDecidable _
  have hnot : ¬ ∃ k, z ∈ ball (a k) (r k) := fun ⟨k, hk⟩ ↦ hz k hk
  exact dite_eq_right hnot

/-- Inside a disjoint disc `ball (a k) (r k)`, `puncturePotential u a r m z` agrees with the local
harmonic-plus-logarithmic model on disc `k`. -/
theorem puncturePotential_apply_of_mem {ι : Type*} (u : ℂ → ℝ) (a : ι → ℂ) (r m : ι → ℝ)
    (hdisj : Pairwise fun j k ↦ Disjoint (ball (a j) (r j)) (ball (a k) (r k)))
    {k : ι} {z : ℂ} (hz : z ∈ ball (a k) (r k)) :
    puncturePotential u a r m z =
      (planarPoissonExtensionDisc u (a k) (r k) z : EReal) +
        punctureDiscModel (a k) (r k) 0 0 ((3 / 16 : ℝ) * m k * r k ^ 2) z := by
  let _ : Decidable (∃ j, z ∈ ball (a j) (r j)) := Classical.propDecidable _
  have hex : ∃ j, z ∈ ball (a j) (r j) := ⟨k, hz⟩
  have h_uniq : hex.choose = k := by
    by_contra hne
    exact (hdisj hne).notMem_of_mem_left hex.choose_spec hz
  rw [puncturePotential_def, dite_eq_left hex, h_uniq]

private lemma annulus_log_ineq_puncture {r m t_norm : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (ht1 : r / 2 ≤ t_norm) (ht2 : t_norm < r) :
    -(m / 4) * (r ^ 2 - t_norm ^ 2) ≤ (3 / 16 : ℝ) * m * r ^ 2 * Real.log (t_norm / r) := by
  let t : ℝ := t_norm / r
  have ht_ge : 1 / 2 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ hr]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge
  have ht_lt : t < 1 := by dsimp [t]; exact (div_lt_one hr).2 ht2
  have hlog_le : Real.log (1 / t) ≤ 2 * (1 - t) := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.2 ht_pos)
    have h2 : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
    have h3 : (1 - t) / t ≤ (1 - t) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 ht_lt.le) (by norm_num) ht_ge
    linarith
  have h_sq : (3 / 2 : ℝ) * (1 - t) ≤ 1 - t ^ 2 := by nlinarith [sub_nonneg.2 ht_lt.le]
  have h_unit : -(1 / 4 : ℝ) * (1 - t ^ 2) ≤ (3 / 16 : ℝ) * Real.log t := by
    have hlog_inv : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    linarith
  have h_mul := mul_le_mul_of_nonneg_left h_unit (mul_nonneg hm (sq_nonneg r))
  have h_lhs : m * r ^ 2 * (-(1 / 4 : ℝ) * (1 - t ^ 2)) = -(m / 4) * (r ^ 2 - t_norm ^ 2) := by
    dsimp [t]; field_simp [hr.ne']
  have h_rhs : m * r ^ 2 * ((3 / 16 : ℝ) * Real.log t) =
      (3 / 16 : ℝ) * m * r ^ 2 * Real.log (t_norm / r) := by
    dsimp [t]; ring
  linarith

/-- Quantitative inner-disc upper bound for `puncturePotential` in terms of any sphere upper bound
`M`: if `0 < r k`, `0 ≤ m k`, `δ ∈ Ioo 0 1`, `∀ ζ ∈ sphere (a k) (r k), u ζ ≤ M`, and
`z ∈ ball (a k) (δ * r k)`, then
`puncturePotential u a r m z ≤ (M - (3 / 16) * r k ^ 2 * m k * Real.log (1 / δ) : EReal)`. -/
theorem puncturePotential_le_of_sphere_le {ι : Type*} {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (ball (a j) (r j)) (ball (a k) (r k)))
    (hu_cont : Continuous u) {k : ι} {M δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    (hM : ∀ ζ ∈ sphere (a k) (r k), u ζ ≤ M)
    {z : ℂ} (hz : z ∈ ball (a k) (δ * r k)) :
    puncturePotential u a r m z ≤
      ((M - (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal) := by
  have hz_ball : z ∈ ball (a k) (r k) := by
    rw [mem_ball_iff_norm] at hz ⊢
    exact hz.trans (mul_lt_of_lt_one_left (hr k) hδ.2)
  rw [puncturePotential_apply_of_mem u a r m hdisj hz_ball]
  by_cases hza : z = a k
  · subst hza
    by_cases hm0 : m k = 0
    · have hε0 : (3 / 16 : ℝ) * m k * r k ^ 2 = 0 := by simp [hm0]
      rw [hε0, punctureDiscModel_apply_self_zero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
      have hP := planarPoissonExtensionDisc_le_of_sphere_le (hr k) hu_cont.continuousOn hM (a k)
        (mem_closedBall_self (hr k).le)
      simpa [hm0] using hP
    · have hε_ne : (3 / 16 : ℝ) * m k * r k ^ 2 ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) hm0) (pow_ne_zero 2 (hr k).ne')
      rw [punctureDiscModel_apply_self (a k) (r k) 0 0 hε_ne, EReal.add_bot _]
      exact bot_le
  · rw [punctureDiscModel_apply_ne hza, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hP : planarPoissonExtensionDisc u (a k) (r k) z ≤ M :=
      planarPoissonExtensionDisc_le_of_sphere_le (hr k) hu_cont.continuousOn hM z
        (ball_subset_closedBall hz_ball)
    have hpos : 0 < ‖z - a k‖ / r k := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hza)) (hr k)
    have hle_δ : ‖z - a k‖ / r k ≤ δ :=
      (div_le_iff₀ (hr k)).2 (mem_ball_iff_norm.1 hz).le
    have hlog : Real.log (‖z - a k‖ / r k) ≤ -Real.log (1 / δ) := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log hpos hle_δ
    have hcoef : 0 ≤ (3 / 16 : ℝ) * m k * r k ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (hm k)) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hlog hcoef]

/-- Quantitative inner-disc upper bound for `puncturePotential` in terms of
`sSup (u '' closedBall (a k) (r k))`. -/
theorem puncturePotential_le_sSup {ι : Type*} {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (ball (a j) (r j)) (ball (a k) (r k)))
    (hu_cont : Continuous u) {k : ι} {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {z : ℂ} (hz : z ∈ ball (a k) (δ * r k)) :
    puncturePotential u a r m z ≤
      ((sSup (u '' closedBall (a k) (r k)) -
        (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal) :=
  puncturePotential_le_of_sphere_le hr hm hdisj hu_cont hδ
    (fun _ hζ ↦ le_csSup (isCompact_closedBall (a k) (r k) |>.image hu_cont).bddAbove
      (mem_image_of_mem u (sphere_subset_closedBall hζ)))
    hz

/-- **The Puncture Lemma (general locally-finite version).** Let `u : ℂ → ℝ` be continuous and
subharmonic on `ℂ`, and let `ball (a k) (r k)` (`0 < r k`) be a locally finite family of pairwise
disjoint discs such that `z ↦ u z - (m k / 4) * ‖z - a k‖ ^ 2` (`0 ≤ m k`) is subharmonic on each
`ball (a k) (r k)`. Then `puncturePotential u a r m` is plurisubharmonic on `ℂ`, agrees with `u`
outside `⋃ k, ball (a k) (r k)`, and satisfies
`puncturePotential u a r m z ≤ M_k - (3 / 16) * r k ^ 2 * m k * log (1 / δ)` (where
`M_k = sSup (u '' closedBall (a k) (r k))`) on `ball (a k) (δ * r k)` for all `δ ∈ (0, 1)`. -/
theorem punctureLemma {ι : Type*} {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (closedBall (a j) (r j)) (closedBall (a k) (r k)))
    (hlf : LocallyFinite fun k ↦ closedBall (a k) (r k))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (hu_strict : ∀ k, IsPlurisubharmonicOn
      (fun z ↦ ((u z - (m k / 4) * ‖z - a k‖ ^ 2 : ℝ) : EReal)) (ball (a k) (r k))) :
    IsPlurisubharmonicOn (puncturePotential u a r m) univ ∧
      (∀ z : ℂ, (∀ k, z ∉ ball (a k) (r k)) → puncturePotential u a r m z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (a k) (δ * r k),
        puncturePotential u a r m z ≤
          ((sSup (u '' closedBall (a k) (r k)) -
            (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) := by
  classical
  have hdisj_ball : Pairwise fun j k ↦ Disjoint (ball (a j) (r j)) (ball (a k) (r k)) :=
    fun _ _ hne ↦ (hdisj hne).mono ball_subset_closedBall ball_subset_closedBall
  let v : ℂ → EReal := puncturePotential u a r m
  let vk : ι → ℂ → EReal := fun k z ↦
    (planarPoissonExtensionDisc u (a k) (r k) z : EReal) +
      punctureDiscModel (a k) (r k) 0 0 ((3 / 16 : ℝ) * m k * r k ^ 2) z
  have hvk_psh : ∀ k, IsPlurisubharmonicOn (vk k) (ball (a k) (r k)) := fun k ↦ by
    have hP := (isPlurisubharmonicOn_planarPoissonExtensionDisc_and_neg u (a k) (hr k)
      hu_cont.continuousOn).1
    have hM := (isPlurisubharmonicOn_punctureDiscModel (a := a k) (r := r k) (M := 0) (m := 0)
      (ε := (3 / 16 : ℝ) * m k * r k ^ 2) (hr k) le_rfl
      (mul_nonneg (mul_nonneg (by norm_num) (hm k)) (sq_nonneg (r k)))).mono
      (subset_univ (ball (a k) (r k)))
    exact hP.add hM
  have huv_annulus : ∀ k, ∀ z ∈ ball (a k) (r k), r k / 2 ≤ ‖z - a k‖ →
      (u z : EReal) ≤ vk k z := fun k z hz hhalf ↦ by
    have hP_neg := (isPlurisubharmonicOn_planarPoissonExtensionDisc_and_neg u (a k) (hr k)
      hu_cont.continuousOn).2
    have hsub_psh : IsPlurisubharmonicOn
        (fun w : ℂ ↦ ((u w - (m k / 4) * ‖w - a k‖ ^ 2 -
          planarPoissonExtensionDisc u (a k) (r k) w : ℝ) : EReal))
        (interior (closedBall (a k) (r k))) := by
      rw [interior_closedBall (a k) (hr k).ne']
      refine ((hu_strict k).add hP_neg).congr fun w _ ↦ ?_
      simp [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg]
    have hsub_cont : ContinuousOn
        (fun w : ℂ ↦ u w - (m k / 4) * ‖w - a k‖ ^ 2 -
          planarPoissonExtensionDisc u (a k) (r k) w) (closedBall (a k) (r k)) :=
      ((hu_cont.continuousOn.sub (continuousOn_const.mul
        ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn)).sub
        (continuousOn_planarPoissonExtensionDisc (hr k) hu_cont.continuousOn))
    obtain ⟨η₀, hη₀_fr, hη₀_max⟩ := hsub_psh.exists_mem_frontier_forall_le
      (isCompact_closedBall (a k) (r k)) (nonempty_closedBall.2 (hr k).le)
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hsub_cont).upperSemicontinuousOn
    have hη₀_sph : η₀ ∈ sphere (a k) (r k) := by
      rwa [frontier_closedBall (a k) (hr k).ne'] at hη₀_fr
    have hmax_z : u z - (m k / 4) * ‖z - a k‖ ^ 2 -
        planarPoissonExtensionDisc u (a k) (r k) z ≤ -(m k / 4) * r k ^ 2 := by
      have h1 := EReal.coe_le_coe_iff.1 (hη₀_max z (ball_subset_closedBall hz))
      have h_eq : u η₀ - (m k / 4) * ‖η₀ - a k‖ ^ 2 -
          planarPoissonExtensionDisc u (a k) (r k) η₀ = -(m k / 4) * r k ^ 2 := by
        rw [planarPoissonExtensionDisc_apply_sphere (hr k) hη₀_sph, mem_sphere_iff_norm.1 hη₀_sph]
        ring
      exact h1.trans_eq h_eq
    have h_ne : z ≠ a k := fun h ↦ by
      rw [h, sub_self, norm_zero] at hhalf; linarith [hr k]
    have h_ineq := annulus_log_ineq_puncture (hr k) (hm k) hhalf (mem_ball_iff_norm.1 hz)
    have h_real : u z ≤ planarPoissonExtensionDisc u (a k) (r k) z +
        (3 / 16 : ℝ) * m k * r k ^ 2 * Real.log (‖z - a k‖ / r k) := by
      linarith
    dsimp only [vk]
    rw [punctureDiscModel_apply_ne h_ne, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [zero_add, zero_mul] using h_real
  have hpsh : IsPlurisubharmonicOn v univ := by
    refine isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_
    by_cases h_in : ∃ k, z ∈ ball (a k) (r k)
    · obtain ⟨k, hk⟩ := h_in
      refine ⟨ball (a k) (r k), isOpen_ball, hk, subset_univ _, (hvk_psh k).congr fun w hw ↦ ?_⟩
      exact (puncturePotential_apply_of_mem u a r m hdisj_ball hw).symm
    · let K_half : Set ℂ := ⋃ k, closedBall (a k) (r k / 2)
      have hK_lf : LocallyFinite fun k ↦ closedBall (a k) (r k / 2) :=
        hlf.subset fun k ↦ closedBall_subset_closedBall (half_le_self (hr k).le)
      have hK_closed : IsClosed K_half := hK_lf.isClosed_iUnion fun _ ↦ isClosed_closedBall
      let W : Set ℂ := K_halfᶜ
      have hW_open : IsOpen W := hK_closed.isOpen_compl
      have hzW : z ∈ W := by
        intro hmem
        obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
        exact h_in ⟨k, closedBall_subset_ball (half_lt_self (hr k)) hk⟩
      let S : Set ℂ := W ∩ ⋃ k, ball (a k) (r k)
      have hS_open : IsOpen S := hW_open.inter (isOpen_iUnion fun _ ↦ isOpen_ball)
      have hv_S : IsPlurisubharmonicOn v S := by
        refine isPlurisubharmonicOn_of_locally hS_open fun w hw ↦ ?_
        obtain ⟨k, hk⟩ := mem_iUnion.1 hw.2
        refine ⟨W ∩ ball (a k) (r k), hW_open.inter isOpen_ball, ⟨hw.1, hk⟩,
          fun y hy ↦ ⟨hy.1, mem_iUnion.2 ⟨k, hy.2⟩⟩,
          ((hvk_psh k).mono inter_subset_right).congr fun y hy ↦ ?_⟩
        exact (puncturePotential_apply_of_mem u a r m hdisj_ball hy.2).symm
      have hglued := isPlurisubharmonicOn_gluing_subset hW_open hS_open inter_subset_left
        (hu_psh.mono (subset_univ W)) hv_S fun ζ ⟨hζW, hζ_cl, hζ_nint⟩ ↦ ?_
      · refine ⟨W, hW_open, hzW, subset_univ W, hglued.congr fun w hwW ↦ ?_⟩
        by_cases hwS : w ∈ S
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hwS.2
          have h_half : r k / 2 ≤ ‖w - a k‖ := by
            by_contra! hlt
            exact hwW (mem_iUnion.2 ⟨k, mem_closedBall_iff_norm.2 hlt.le⟩)
          have h_le : (u w : EReal) ≤ v w := by
            dsimp only [v]
            rw [puncturePotential_apply_of_mem u a r m hdisj_ball hk]
            exact huv_annulus k w hk h_half
          dsimp only
          rw [ite_eq_left hwS, max_eq_right h_le]
        · have hnot : ∀ k, w ∉ ball (a k) (r k) :=
            fun k hk ↦ hwS ⟨hwW, mem_iUnion.2 ⟨k, hk⟩⟩
          dsimp only
          rw [ite_eq_right hwS]
          exact (puncturePotential_apply_of_notMem u a r m hnot).symm
      · have h_lf_ball : LocallyFinite fun k ↦ ball (a k) (r k) :=
          hlf.subset fun _ ↦ ball_subset_closedBall
        have hζ_cl_union : ζ ∈ ⋃ k, closedBall (a k) (r k) := by
          have h1 : ζ ∈ closure (⋃ k, ball (a k) (r k)) :=
            closure_mono inter_subset_right hζ_cl
          rw [h_lf_ball.closure_iUnion] at h1
          refine mem_iUnion.2 ?_
          obtain ⟨k, hk⟩ := mem_iUnion.1 h1
          rw [closure_ball (a k) (hr k).ne'] at hk
          exact ⟨k, hk⟩
        obtain ⟨k, hk_cb⟩ := mem_iUnion.1 hζ_cl_union
        have hk_sph : ζ ∈ sphere (a k) (r k) := by
          refine mem_sphere_iff_norm.2 (le_antisymm (mem_closedBall_iff_norm.1 hk_cb) ?_)
          by_contra! hlt
          exact hζ_nint (by
            rw [hS_open.interior_eq]
            exact ⟨hζW, mem_iUnion.2 ⟨k, mem_ball_iff_norm.2 hlt⟩⟩)
        let F : ι → Set ℂ := fun j ↦ if j = k then ∅ else closedBall (a j) (r j)
        have hF_lf : LocallyFinite F := hlf.subset fun j ↦ by
          dsimp only [F]; split_ifs <;> simp
        have hF_closed : IsClosed (⋃ j, F j) := hF_lf.isClosed_iUnion fun j ↦ by
          dsimp only [F]; split_ifs <;> simp [isClosed_closedBall]
        have hζ_not_F : ζ ∉ ⋃ j, F j := by
          intro hmem
          obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
          dsimp only [F] at hj
          by_cases hjk : j = k
          · simp [hjk] at hj
          · rw [ite_eq_right hjk] at hj
            exact (hdisj hjk).notMem_of_mem_left hj hk_cb
        have hv_eq_ev : ∀ᶠ w in 𝓝[S] ζ, v w = vk k w := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [(hF_closed.isOpen_compl).mem_nhds hζ_not_F] with w hwF hwS
          obtain ⟨j, hj⟩ := mem_iUnion.1 hwS.2
          have hjk : j = k := by
            by_contra hne
            apply hwF
            refine mem_iUnion.2 ⟨j, ?_⟩
            dsimp only [F]
            rw [ite_eq_right hne]
            exact ball_subset_closedBall hj
          subst hjk
          exact puncturePotential_apply_of_mem u a r m hdisj_ball hj
        have h_ne_a : ζ ≠ a k := fun heq ↦ by
          rw [heq, mem_sphere_iff_norm, sub_self, norm_zero] at hk_sph
          exact (hr k).ne' hk_sph.symm
        have hvk_tend : Tendsto (vk k) (𝓝[S] ζ) (𝓝 (u ζ : EReal)) := by
          have hP_tend : Tendsto (fun w : ℂ ↦ planarPoissonExtensionDisc u (a k) (r k) w)
              (𝓝[S] ζ) (𝓝 (u ζ)) := by
            have hc := (continuousOn_planarPoissonExtensionDisc (hr k) hu_cont.continuousOn)
              ζ (sphere_subset_closedBall hk_sph)
            rw [ContinuousWithinAt, planarPoissonExtensionDisc_apply_sphere (hr k) hk_sph] at hc
            have h_nhds_sub : 𝓝[S] ζ ≤ 𝓝[closedBall (a k) (r k)] ζ := by
              refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
              change ∀ᶠ w in 𝓝[S] ζ, w ∈ closedBall (a k) (r k)
              rw [eventually_nhdsWithin_iff]
              filter_upwards [(hF_closed.isOpen_compl).mem_nhds hζ_not_F] with w hwF hwS
              obtain ⟨j, hj⟩ := mem_iUnion.1 hwS.2
              by_cases hjk : j = k
              · subst hjk; exact ball_subset_closedBall hj
              · exfalso
                apply hwF
                refine mem_iUnion.2 ⟨j, ?_⟩
                dsimp only [F]
                rw [ite_eq_right hjk]
                exact ball_subset_closedBall hj
            exact hc.mono_left h_nhds_sub
          have h_real_tend : Tendsto
              (fun w : ℂ ↦ (3 / 16 : ℝ) * m k * r k ^ 2 * Real.log (‖w - a k‖ / r k))
              (𝓝[S] ζ) (𝓝 0) := by
            have h_n : ‖ζ - a k‖ = r k := mem_sphere_iff_norm.1 hk_sph
            have h_div : ContinuousAt (fun w : ℂ ↦ ‖w - a k‖ / r k) ζ :=
              (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.div_const _
            have h_c : ContinuousAt
                (fun w : ℂ ↦ (3 / 16 : ℝ) * m k * r k ^ 2 * Real.log (‖w - a k‖ / r k)) ζ :=
              continuousAt_const.mul
                ((Real.continuousAt_log (by rw [h_n, div_self (hr k).ne']; norm_num)).comp h_div)
            have h_val : (3 / 16 : ℝ) * m k * r k ^ 2 * Real.log (‖ζ - a k‖ / r k) = 0 := by
              rw [h_n, div_self (hr k).ne', Real.log_one, mul_zero]
            exact (h_val ▸ h_c.tendsto).mono_left nhdsWithin_le_nhds
          have h_sum_tend : Tendsto (fun w : ℂ ↦ ((planarPoissonExtensionDisc u (a k) (r k) w +
              (3 / 16 : ℝ) * m k * r k ^ 2 * Real.log (‖w - a k‖ / r k) : ℝ) : EReal))
              (𝓝[S] ζ) (𝓝 (u ζ : EReal)) := by
            have h_r := hP_tend.add h_real_tend
            rw [add_zero] at h_r
            exact (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp h_r
          refine h_sum_tend.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds h_ne_a)] with w hw
          dsimp only [vk]
          rw [punctureDiscModel_apply_ne hw, ← EReal.coe_add]
          simp [zero_add, zero_mul]
        have hv_tend : Tendsto v (𝓝[S] ζ) (𝓝 (u ζ : EReal)) :=
          hvk_tend.congr' (EventuallyEq.symm hv_eq_ev)
        have : (𝓝[S] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_cl
        rw [hv_tend.limsup_eq]
  exact ⟨hpsh, fun z hz ↦ puncturePotential_apply_of_notMem u a r m hz,
    fun k δ hδ z hz ↦ puncturePotential_le_sSup hr hm hdisj_ball hu_cont hδ hz⟩

/-- **The Puncture Lemma (`C²` Laplacian-lower-bound form).** Version of `punctureLemma` where
strict subharmonicity of `u - (m k / 4) * ‖· - a k‖²` on `ball (a k) (r k)` is derived from
`ContDiffOn ℝ 2 u (ball (a k) (r k))` and `m k ≤ Δ u z` on `ball (a k) (r k)`. -/
theorem punctureLemma_of_contDiffOn {ι : Type*} {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (closedBall (a j) (r j)) (closedBall (a k) (r k)))
    (hlf : LocallyFinite fun k ↦ closedBall (a k) (r k))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (a k) (r k)))
    (hu_lap : ∀ k, ∀ z ∈ ball (a k) (r k), m k ≤ Δ u z) :
    IsPlurisubharmonicOn (puncturePotential u a r m) univ ∧
      (∀ z : ℂ, (∀ k, z ∉ ball (a k) (r k)) → puncturePotential u a r m z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (a k) (δ * r k),
        puncturePotential u a r m z ≤
          ((sSup (u '' closedBall (a k) (r k)) -
            (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) := by
  refine punctureLemma hr hm hdisj hlf hu_cont hu_psh fun k ↦ ?_
  have hc2_sub : ContDiffOn ℝ 2 (fun z : ℂ ↦ u z - (m k / 4) * ‖z - a k‖ ^ 2)
      (ball (a k) (r k)) :=
    (hu_c2 k).sub (((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).const_smul
      (m k / 4)).contDiffOn
  refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
    isOpen_ball hc2_sub).2 fun z hz ↦ ?_
  have h1 : ContDiffAt ℝ 2 u z := (hu_c2 k).contDiffAt (isOpen_ball.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ (m k / 4) * ‖w - a k‖ ^ 2) z :=
    (((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).const_smul (m k / 4)).contDiffAt
  have h_sub : (fun w : ℂ ↦ u w - (m k / 4) * ‖w - a k‖ ^ 2) =
      u - fun w : ℂ ↦ (m k / 4) * ‖w - a k‖ ^ 2 := rfl
  rw [h_sub, h1.laplacian_sub h2, laplacian_mul_norm_sub_sq]
  linarith [hu_lap k z hz]

/-- **The Puncture Lemma (finite disc collection).** Specialization of `punctureLemma` to any
`[Finite ι]`, where local finiteness holds automatically. -/
theorem punctureLemma_fin {ι : Type*} [Finite ι] {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (closedBall (a j) (r j)) (closedBall (a k) (r k)))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (hu_strict : ∀ k, IsPlurisubharmonicOn
      (fun z ↦ ((u z - (m k / 4) * ‖z - a k‖ ^ 2 : ℝ) : EReal)) (ball (a k) (r k))) :
    IsPlurisubharmonicOn (puncturePotential u a r m) univ ∧
      (∀ z : ℂ, (∀ k, z ∉ ball (a k) (r k)) → puncturePotential u a r m z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (a k) (δ * r k),
        puncturePotential u a r m z ≤
          ((sSup (u '' closedBall (a k) (r k)) -
            (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) :=
  punctureLemma hr hm hdisj (locallyFinite_of_finite _) hu_cont hu_psh hu_strict

/-- **The Puncture Lemma (finite `C²` Laplacian-lower-bound form).** -/
theorem punctureLemma_fin_of_contDiffOn {ι : Type*} [Finite ι]
    {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦ Disjoint (closedBall (a j) (r j)) (closedBall (a k) (r k)))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (ball (a k) (r k)))
    (hu_lap : ∀ k, ∀ z ∈ ball (a k) (r k), m k ≤ Δ u z) :
    IsPlurisubharmonicOn (puncturePotential u a r m) univ ∧
      (∀ z : ℂ, (∀ k, z ∉ ball (a k) (r k)) → puncturePotential u a r m z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (a k) (δ * r k),
        puncturePotential u a r m z ≤
          ((sSup (u '' closedBall (a k) (r k)) -
            (3 / 16 : ℝ) * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) :=
  punctureLemma_of_contDiffOn hr hm hdisj (locallyFinite_of_finite _) hu_cont hu_psh hu_c2 hu_lap

end PunctureLemma

/-! ### 3. Non-Degenerate Domain Witnesses -/

section Witnesses

/-- Witness showing the glued radial potential `exp_sqrt_norm` strictly increases with `‖z‖` and
takes distinct finite values at `0` and `1`. -/
theorem isPlurisubharmonicOn_exp_sqrt_norm_witness :
    ((Real.exp (Real.sqrt ‖(0 : ℂ)‖) : EReal)) <
      ((Real.exp (Real.sqrt ‖(1 : ℂ)‖) : EReal)) := by
  simp only [norm_zero, Real.sqrt_zero, norm_one, Real.sqrt_one, EReal.coe_lt_coe_iff,
    Real.exp_lt_exp]
  norm_num

/-- Witness showing `isPlurisubharmonicOn_gluing_subset` applies cleanly to `S = ball 0 1 ⊆ ℂ`
with `u z = 0` and `v z = ‖z‖² - 1`. -/
theorem ransford_gluing_quad_witness :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦
        let _ : Decidable (z ∈ ball (0 : ℂ) 1) := Classical.propDecidable _
        if z ∈ ball (0 : ℂ) 1 then max (0 : EReal) ((‖z‖ ^ 2 - 1 : ℝ) : EReal)
        else (0 : EReal))
      univ := by
  classical
  refine isPlurisubharmonicOn_gluing_subset_of_le isOpen_univ isOpen_ball (subset_univ _)
    (isPlurisubharmonicOn_coe_const 0 univ) ?_ ?_ fun ζ ⟨_, hζ_cl, hζ_nint⟩ ↦ ?_
  · exact ((continuous_norm.pow 2).sub continuous_const).continuousOn
  · refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn isOpen_ball
      ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn).2 fun z _ ↦ ?_
    have hc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) z := contDiffAt_const
    have h_sub : (fun x : ℂ ↦ ‖x‖ ^ 2 - 1) = (fun x : ℂ ↦ ‖x‖ ^ 2) - fun _ : ℂ ↦ (1 : ℝ) := rfl
    rw [h_sub, ((contDiff_norm_sq ℂ).contDiffAt).laplacian_sub hc,
      InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, TauCeti.laplacian_norm_sq]
    positivity
  · have h_n : ‖ζ‖ = 1 := le_antisymm
      (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hζ_cl)
      (by by_contra! hlt; exact hζ_nint (by simpa [isOpen_ball.interior_eq] using hlt))
    simp [h_n]

/-- Non-degenerate witness instantiating `punctureLemma_fin_of_contDiffOn` on `u z = ‖z‖²` with
two disjoint unit discs centered at `-3` and `3` where `Δ u = 4`. -/
theorem punctureLemma_twoDiscs_witness :
    IsPlurisubharmonicOn (puncturePotential (fun z : ℂ ↦ ‖z‖ ^ 2) ![(-3 : ℂ), 3] ![1, 1] ![4, 4])
      univ := by
  refine (punctureLemma_fin_of_contDiffOn (u := fun z : ℂ ↦ ‖z‖ ^ 2)
    (a := ![(-3 : ℂ), 3]) (r := ![1, 1]) (m := ![4, 4])
    (fun k ↦ by fin_cases k <;> norm_num)
    (fun k ↦ by fin_cases k <;> norm_num)
    ?_ (continuous_norm.pow 2) ?_
    (fun k ↦ (contDiff_norm_sq ℂ).contDiffOn)
    (fun k z _ ↦ ?_)).1
  · intro j k hjk
    refine disjoint_left.2 fun w hw1 hw2 ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hw1 hw2
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · have h1 : ‖(3 : ℂ) - (-3 : ℂ)‖ ≤ ‖w - (-3 : ℂ)‖ + ‖w - (3 : ℂ)‖ := by
        calc ‖(3 : ℂ) - (-3 : ℂ)‖ = ‖(w - (-3 : ℂ)) - (w - (3 : ℂ))‖ := by ring_nf
          _ ≤ ‖w - (-3 : ℂ)‖ + ‖w - (3 : ℂ)‖ := norm_sub_le _ _
      norm_num at h1 hw1 hw2; linarith
    · have h1 : ‖(3 : ℂ) - (-3 : ℂ)‖ ≤ ‖w - (3 : ℂ)‖ + ‖w - (-3 : ℂ)‖ := by
        calc ‖(3 : ℂ) - (-3 : ℂ)‖ = ‖(w - (-3 : ℂ)) - (w - (3 : ℂ))‖ := by ring_nf
          _ ≤ ‖w - (-3 : ℂ)‖ + ‖w - (3 : ℂ)‖ := norm_sub_le _ _
        ring_nf; exact le_rfl
      norm_num at h1 hw1 hw2; linarith
    · exact absurd rfl hjk
  · refine (isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn isOpen_univ
      (contDiff_norm_sq ℂ).contDiffOn).2 fun z _ ↦ ?_
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  · rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
    fin_cases k <;> norm_num

end Witnesses

end Complex

