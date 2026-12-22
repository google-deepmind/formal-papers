/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.Gluing
public import PaperLib.Analysis.ODE.DegenerateWavefront.Threshold

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tail Asymptotics, Threshold Speed Gaps, and Quadrature Domain Finiteness

Asymptotic behavior of negative first-order flux solutions `z(φ) < 0` to
`z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` near boundary equilibria (`g p = 0` or `g q = 0`), strict
lower speed separation `h p < c_*`, and finiteness vs. infiniteness of the reconstructed quadrature
domain `ODE.quadratureDomain D z p q`:

1. **Strict left-endpoint speed separation**: whenever `h φ ≥ h p` on `[p, r₀]` (`r₀ ∈ (p, q]`),
   any negative flux solution reaching `z p = 0` must satisfy `h p < c`, forcing `h p < c_*` at the
   critical threshold.
2. **Non-degenerate left diffusivity (`D p > 0`)**: whenever `z p = 0`, `D p > 0`, and `g ≥ 0` on
   `(p, q)`, the quadrature integral diverges (`¬ BddAbove (quadratureDomain D z p q)`).
3. **Supercritical left-endpoint tails (`c > c₀`)**: comparison with a strictly smaller flux
   solution `z₀ < z` at speed `c₀ < c` yields `z r / D r → 0` as `r → p⁺`, and when additionally
   `D p = 0` and `Real.upperRightDini g p < ⊤`, a linear-in-`(r - p)` diffusivity barrier yields
   `¬ BddAbove (quadratureDomain D z p q)`.
4. **Critical threshold left-endpoint tails (`c = c_* > h p`)**: combines the critical slope limit
   `z r / (r - p) → h p - c_*` with `D ∈ C¹[p, q]` (`D p = 0`) to deduce finite right quadrature
   domain `BddAbove (quadratureDomain D z p q)` and exact limiting slopes `(h p - c_*) / D'(p⁺)`
   or `-∞`.
5. **Right-endpoint zero-reaction tails (`g q = 0, z q = 0`)**: vanishing quotient `z r / D r → 0`
   when `D q > 0`, or when `D q = 0` with `h q < c` or `c = h q ∧ D'(q⁻) < 0`; and finite left
   quadrature domain `BddBelow (quadratureDomain D z p q)` with exact limiting slopes
   `(h q - c) / D'(q⁻)` or `-∞` when `D q = 0` and `c < h q`.

## Main declarations

* `ODE.lt_threshold_of_ge_left`, `ODE.not_exists_isFirstOrderFluxSol_at_left_of_ge_left`,
  `ODE.lt_threshold_of_ge_left_of_threshold`, `ODE.lt_threshold_of_ge_left_of_singularFlux`
* `ODE.not_bddAbove_quadratureDomain_of_pos_left`
* `ODE.tendsto_flux_div_diffusivity_zero_of_gt_speed`,
  `ODE.not_bddAbove_quadratureDomain_of_gt_speed_upperRightDini_lt_top`
* `ODE.bddAbove_quadratureDomain_and_slope_of_threshold_gt`
* `ODE.tendsto_flux_div_diffusivity_right_zero_of_pos`,
  `ODE.tendsto_flux_div_diffusivity_right_zero_of_ge`,
  `ODE.tendsto_flux_div_sub_right_of_lt`,
  `ODE.bddBelow_quadratureDomain_and_slope_right_of_lt`

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace ODE

/-! ### 0. Shared Analytic Helpers -/

section Helpers

private lemma tendsto_nhdsGT_of_continuousOn_Icc {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) : Tendsto f (𝓝[>] p) (𝓝 (f p)) :=
  (hf.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))

private lemma tendsto_nhdsLT_of_continuousOn_Icc {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) : Tendsto f (𝓝[<] q) (𝓝 (f q)) :=
  (hf.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))

private lemma hasDerivAt_of_contDiffOn_Icc {D : ℝ → ℝ} {p q r : ℝ}
    (hD : ContDiffOn ℝ 1 D (Icc p q)) (hr : r ∈ Ioo p q) :
    HasDerivAt D (derivWithin D (Icc p q) r) r :=
  ((hD.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

private lemma tendsto_div_sub_left_of_contDiffOn {D : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hD : ContDiffOn ℝ 1 D (Icc p q)) (hDp : D p = 0) :
    Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 (derivWithin D (Icc p q) p)) := by
  have hd := ((hD.differentiableOn one_ne_zero p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
    ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hpq)
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono p (s := Ioi p) (t := Ici p \ {p}) fun _ hr ↦ ⟨le_of_lt hr, ne_of_gt hr⟩)
  refine hs.congr' (eventually_of_mem self_mem_nhdsWithin fun r (_ : p < r) ↦ ?_)
  simp [slope_def_field, hDp]

private lemma tendsto_div_sub_right_of_contDiffOn {D : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hD : ContDiffOn ℝ 1 D (Icc p q)) (hDq : D q = 0) :
    Tendsto (fun r ↦ D r / (q - r)) (𝓝[<] q) (𝓝 (-derivWithin D (Icc p q) q)) := by
  have hd := (hD.differentiableOn one_ne_zero q (right_mem_Icc.mpr hpq.le)).hasDerivWithinAt
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono q (s := Ioo p q) (t := Icc p q \ {q})
      fun _ hr ↦ ⟨Ioo_subset_Icc_self hr, ne_of_lt hr.2⟩)
  rw [nhdsWithin_Ioo_eq_nhdsLT hpq] at hs
  refine hs.neg.congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r _ ↦ ?_)
  simp only [slope_def_field, hDq, sub_zero, ← div_neg, neg_sub]

private lemma tendsto_div_atBot_of_neg_of_tendsto_zero {l : Filter ℝ} {f g : ℝ → ℝ} {L : ℝ}
    (hL : L < 0) (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 0))
    (hg_pos : ∀ᶠ x in l, 0 < g x) : Tendsto (fun x ↦ f x / g x) l atBot := by
  rw [Filter.tendsto_atBot]; intro M
  let K := max (-M) 1
  have hK : 0 < K := by positivity
  have h1 : ∀ᶠ x in l, f x ≤ L / 2 := hf.eventually (Iic_mem_nhds (by linarith))
  have h2 : ∀ᶠ x in l, g x < (-L) / (2 * K) :=
    hg.eventually (Iio_mem_nhds (div_pos (by linarith) (by positivity)))
  filter_upwards [h1, h2, hg_pos] with x hfx hgx hgx_pos
  rw [div_le_iff₀ hgx_pos]
  have hMK : -K ≤ M := by dsimp [K]; linarith [le_max_left (-M) 1]
  have hmul : K * g x ≤ -L / 2 := by
    calc K * g x ≤ K * ((-L) / (2 * K)) := mul_le_mul_of_nonneg_left hgx.le hK.le
      _ = -L / 2 := by field_simp [hK.ne']
  nlinarith

private lemma not_integrableOn_inv_sub_left {p r₁ : ℝ} (hpr₁ : p < r₁) :
    ¬ IntegrableOn (fun s ↦ (s - p)⁻¹) (Ioc p r₁) := by
  intro hint
  let I := ∫ s in Ioc p r₁, (s - p)⁻¹
  let t := |I| + 1
  have ht : 0 < t := by positivity
  let a := p + (r₁ - p) * Real.exp (-t)
  have hap : 0 < a - p := by
    dsimp [a]; rw [add_sub_cancel_left]; exact mul_pos (sub_pos.mpr hpr₁) (Real.exp_pos _)
  have hpa : p < a := by linarith
  have har₁ : a < r₁ := by
    have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [a]; nlinarith [sub_pos.mpr hpr₁]
  have hmono : (∫ s in Ioc a r₁, (s - p)⁻¹) ≤ I :=
    integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hpa.le) le_rfl)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        inv_nonneg.mpr (sub_pos.mpr hs.1).le) hint
  have hftc : ∫ s in Ioc a r₁, (s - p)⁻¹ = Real.log (r₁ - p) - Real.log (a - p) := by
    rw [← intervalIntegral.integral_of_le har₁.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (s - p))
      (fun s hs ↦ ?_) ?_
    · rw [uIcc_of_le har₁.le] at hs
      simpa using ((hasDerivAt_id' s).sub_const p).log (sub_pos.mpr (hpa.trans_le hs.1)).ne'
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le har₁.le).mpr
        (hint.mono_set (Ioc_subset_Ioc_left hpa.le))
  have hlog : Real.log (r₁ - p) - Real.log (a - p) = t := by
    rw [← Real.log_div (sub_pos.mpr hpr₁).ne' hap.ne',
      show (r₁ - p) / (a - p) = Real.exp t by
        dsimp [a]; rw [add_sub_cancel_left, div_mul_eq_div_div,
          div_self (sub_pos.mpr hpr₁).ne', one_div, Real.exp_neg, inv_inv],
      Real.log_exp]
  have hle_abs : I ≤ |I| := le_abs_self I
  dsimp [t] at hlog; linarith

private lemma not_bddAbove_quadratureDomain_of_inv_sub_bound {h D g z : ℝ → ℝ} {c p q r₁ C : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hr₁ : r₁ ∈ Ioo p q)
    (hbnd : ∀ r ∈ Ioo p r₁, -z r ≤ C * (r - p) * D r) :
    ¬ BddAbove (quadratureDomain D z p q) := by
  intro hba
  let m := (p + q) / 2
  have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  let r₂ := min r₁ m
  have hpr₂ : p < r₂ := lt_min hr₁.1 hpm
  have hr₂_le_r₁ : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_le_m : r₂ ≤ m := min_le_right _ _
  have hint_m := (bddAbove_quadratureDomain_iff_integrableOn hpq hD hD_pos hz).mp hba
  have hint_oo : IntegrableOn (fun s ↦ D s / z s) (Ioo p r₂) :=
    (hint_m.mono_set (Ioc_subset_Ioc_right hr₂_le_m)).congr_set_ae Ioo_ae_eq_Ioc
  have hcont_inv : ContinuousOn (fun s ↦ (s - p)⁻¹) (Ioo p r₂) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.mpr hs.1.ne'
  have hint_inv : IntegrableOn (fun s ↦ (s - p)⁻¹) (Ioo p r₂) := by
    refine (hint_oo.norm.const_mul C).mono' (hcont_inv.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_pq : s ∈ Ioo p q := ⟨hs.1, hs.2.trans_le (hr₂_le_m.trans hmq.le)⟩
    have hsp : 0 < s - p := sub_pos.mpr hs.1
    have hDs : 0 < D s := hD_pos s hs_pq
    have hzs : 0 < -z s := neg_pos.mpr (hz.neg hs_pq)
    have hle := hbnd s ⟨hs.1, hs.2.trans_le hr₂_le_r₁⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp), Real.norm_eq_abs,
      abs_of_neg (div_neg_of_pos_of_neg hDs (hz.neg hs_pq)), ← div_neg,
      show C * (D s / -z s) = (C * D s) / (-z s) by ring, inv_eq_one_div,
      div_le_div_iff₀ hsp hzs]
    nlinarith
  exact not_integrableOn_inv_sub_left hpr₂ (hint_inv.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma exists_neg_flux_lt_of_gt_speed {p q r₀ c₀ c : ℝ} {h D g z₀ z : ℝ → ℝ}
    (hr₀ : r₀ ∈ Ioo p q) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r)
    (hz₀ : IsFirstOrderFluxSol h D g c₀ p q z₀)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hz₀p : z₀ p = 0) (hzp : z p = 0)
    (hlt : z₀ r₀ < z r₀) : ∃ r₁ ∈ Ioo p r₀, -z r₁ * (c - c₀) < D r₁ * g r₁ := by
  let u : ℝ → ℝ := fun r ↦ z r - z₀ r
  have hu_cont : ContinuousOn u (Icc p r₀) :=
    (hz.continuousOn.sub hz₀.continuousOn).mono (Icc_subset_Icc_right hr₀.2.le)
  have hu_deriv : ∀ r ∈ Ioo p r₀, HasDerivAt u
      ((h r - c - D r * g r / z r) - (h r - c₀ - D r * g r / z₀ r)) r := fun r hr ↦
    (hz.hasDerivAt ⟨hr.1, hr.2.trans hr₀.2⟩).sub (hz₀.hasDerivAt ⟨hr.1, hr.2.trans hr₀.2⟩)
  obtain ⟨r₁, hr₁, hsl⟩ := exists_hasDerivAt_eq_slope u _ hr₀.1 hu_cont hu_deriv
  have hr₁_pq : r₁ ∈ Ioo p q := ⟨hr₁.1, hr₁.2.trans hr₀.2⟩
  have hsl_pos : 0 < (u r₀ - u p) / (r₀ - p) := by
    have hup : u p = 0 := by dsimp [u]; rw [hzp, hz₀p, sub_self]
    rw [hup, sub_zero]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hr₀.1)
  have hterm_np : D r₁ * g r₁ / z₀ r₁ ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg (hD_pos r₁ hr₁_pq).le (hg_nn r₁ hr₁_pq))
      (hz₀.neg hr₁_pq).le
  have hneg_eq : -(D r₁ * g r₁ / z r₁) = D r₁ * g r₁ / (-z r₁) := by rw [← div_neg]
  have hdiv_gt : c - c₀ < D r₁ * g r₁ / (-z r₁) := by linarith
  exact ⟨r₁, hr₁, by
    rw [lt_div_iff₀ (neg_pos.mpr (hz.neg hr₁_pq))] at hdiv_gt; linarith⟩

end Helpers

/-! ### 1. Strict Left-Endpoint Speed Separation -/

section ThresholdGap

/-- If `h φ ≥ h p` on `[p, r₀]` for some `r₀ ∈ (p, q]` and `D * g > 0` on `(p, q)`, then every
negative first-order flux solution on `[p, q]` with `z p = 0` must have speed `c > h p`. -/
theorem lt_threshold_of_ge_left {p q r₀ c : ℝ} {h D g z : ℝ → ℝ}
    (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ) (hr₀ : r₀ ∈ Ioc p q)
    (hh_ge : ∀ φ ∈ Icc p r₀, h p ≤ h φ) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hzp : z p = 0) : h p < c := by
  by_contra hle; push Not at hle
  have hmono : StrictMonoOn z (Icc p r₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p r₀)
      (hz.continuousOn.mono (Icc_subset_Icc_right hr₀.2))
      (f' := fun φ ↦ h φ - c - D φ * g φ / z φ) (fun φ hφ ↦ ?_) fun φ hφ ↦ ?_
    · rw [interior_Icc] at hφ
      exact (hz.hasDerivAt ⟨hφ.1, hφ.2.trans_le hr₀.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hφ
      have hφ_pq : φ ∈ Ioo p q := ⟨hφ.1, hφ.2.trans_le hr₀.2⟩
      have hhφ : h p ≤ h φ := hh_ge φ (Ioo_subset_Icc_self hφ)
      have hdiv_pos : 0 < -(D φ * g φ / z φ) := by
        rw [← div_neg]; exact div_pos (hdg φ hφ_pq) (neg_pos.mpr (hz.neg hφ_pq))
      linarith
  let m := (p + r₀) / 2
  have hpm : p < m := by dsimp [m]; linarith [hr₀.1]
  have hmr₀ : m < r₀ := by dsimp [m]; linarith [hr₀.1]
  have hlt := hmono (left_mem_Icc.mpr hr₀.1.le) ⟨hpm.le, hmr₀.le⟩ hpm
  linarith [hz.neg ⟨hpm, hmr₀.trans_le hr₀.2⟩]

/-- Under the local lower bound `h φ ≥ h p` on `[p, r₀]` (`r₀ ∈ (p, q]`) with `D * g > 0` on
`(p, q)`, there is no negative first-order flux solution at speed `c = h p` with `z p = 0`. -/
theorem not_exists_isFirstOrderFluxSol_at_left_of_ge_left {p q r₀ : ℝ} {h D g : ℝ → ℝ}
    (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ) (hr₀ : r₀ ∈ Ioc p q)
    (hh_ge : ∀ φ ∈ Icc p r₀, h p ≤ h φ) :
    ¬ ∃ z : ℝ → ℝ, IsFirstOrderFluxSol h D g (h p) p q z ∧ z p = 0 :=
  fun ⟨_, hz, hzp⟩ ↦ (lt_threshold_of_ge_left hdg hr₀ hh_ge hz hzp).false

/-- Corollary for a threshold speed `c_*` characterized by existence of negative first-order flux
solutions with `z p = 0` and `z q ≤ 0`: if `h φ ≥ h p` on `[p, r₀]` (`r₀ ∈ (p, q]`) and
`D * g > 0` on `(p, q)`, then `h p < c_*`. -/
theorem lt_threshold_of_ge_left_of_threshold {p q r₀ c_star : ℝ} {h D g : ℝ → ℝ}
    (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ) (hr₀ : r₀ ∈ Ioc p q)
    (hh_ge : ∀ φ ∈ Icc p r₀, h p ≤ h φ)
    (hc_thresh : ∀ c : ℝ,
      (∃ z : ℝ → ℝ, IsFirstOrderFluxSol h D g c p q z ∧ z p = 0 ∧ z q ≤ 0) ↔ c_star ≤ c) :
    h p < c_star :=
  let ⟨_, hz, hzp, _⟩ := (hc_thresh c_star).mpr le_rfl
  lt_threshold_of_ge_left hdg hr₀ hh_ge hz hzp

/-- Corollary for the canonical solution `ODE.singularFlux`: if `singularFlux p q h D g c_* 0 p = 0`
and `h φ ≥ h p` on `[p, r₀]` (`r₀ ∈ (p, q]`), then `h p < c_*`. -/
theorem lt_threshold_of_ge_left_of_singularFlux {p q r₀ c_star : ℝ} {h D g : ℝ → ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (hr₀ : r₀ ∈ Ioc p q) (hh_ge : ∀ φ ∈ Icc p r₀, h p ≤ h φ)
    (hzero : singularFlux p q h D g c_star 0 p = 0) : h p < c_star :=
  let hs := singularFlux_spec hpq hh hD hg hdg c_star le_rfl
  lt_threshold_of_ge_left hdg hr₀ hh_ge ⟨hs.1, hs.2.1⟩ hzero

end ThresholdGap

/-! ### 2. Non-Degenerate Left Diffusivity (`D p > 0`) -/

section NondegenerateLeft

/-- If `D p > 0`, `g ≥ 0` on `(p, q)`, and a negative first-order flux solution satisfies
`z p = 0`, then the quadrature domain is unbounded above (`sup T = +∞`). -/
theorem not_bddAbove_quadratureDomain_of_pos_left {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : 0 < D p) (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzp : z p = 0) :
    ¬ BddAbove (quadratureDomain D z p q) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.sub continuousOn_const)
  let M := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hmono : MonotoneOn (fun r ↦ z r + M * r) (Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
      (hz.continuousOn.add (continuousOn_const.mul continuousOn_id))
      (f' := fun r ↦ h r - c - D r * g r / z r + M) (fun r hr ↦ ?_) fun r hr ↦ ?_
    · rw [interior_Icc] at hr
      exact (((hz.hasDerivAt hr).add ((hasDerivAt_id r).const_mul M)).congr_deriv
        (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have hdiv_nn : 0 ≤ -(D r * g r / z r) := by
        rw [← div_neg]
        exact div_nonneg (mul_nonneg (hD_pos r hr).le (hg_nn r hr)) (neg_pos.mpr (hz.neg hr)).le
      have hle : -M ≤ h r - c := by
        have h1 := Real.norm_eq_abs _ ▸ hM₀ r (Ioo_subset_Icc_self hr)
        have h2 := (abs_le.mp (h1.trans (le_max_left M₀ 1))).1
        exact h2
      linarith
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_nhdsGT_of_continuousOn_Icc hpq hD).eventually (Ici_mem_nhds (half_lt_self hDp)))
  let r₁ := (p + min q u) / 2
  have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpq hpu]
  have hr₁q : r₁ < q := by dsimp [r₁]; linarith [min_le_left q u, lt_min hpq hpu]
  have hr₁u : r₁ < u := by dsimp [r₁]; linarith [min_le_right q u, lt_min hpq hpu]
  refine not_bddAbove_quadratureDomain_of_inv_sub_bound hpq hD hD_pos hz ⟨hpr₁, hr₁q⟩
    (C := 2 * M / D p) fun r hr ↦ ?_
  have hle_z := hmono (left_mem_Icc.mpr hpq.le) ⟨hr.1.le, (hr.2.trans hr₁q).le⟩ hr.1.le
  simp only [hzp, zero_add] at hle_z
  have hDr : D p / 2 ≤ D r := hu ⟨hr.1, hr.2.trans hr₁u⟩
  have h1 : -z r ≤ M * (r - p) := by linarith
  have h2 : M * (r - p) ≤ (2 * M / D p) * (r - p) * D r := by
    have hsp : 0 ≤ r - p := (sub_pos.mpr hr.1).le
    have hcoef : M ≤ (2 * M / D p) * D r := by
      have hmul := mul_le_mul_of_nonneg_left (a := 2 * M / D p) hDr (by positivity)
      calc M = (2 * M / D p) * (D p / 2) := by field_simp [hDp.ne']
        _ ≤ (2 * M / D p) * D r := hmul
    calc M * (r - p) ≤ ((2 * M / D p) * D r) * (r - p) := mul_le_mul_of_nonneg_right hcoef hsp
      _ = (2 * M / D p) * (r - p) * D r := by ring
  exact h1.trans h2

end NondegenerateLeft

/-! ### 3. Supercritical Left-Endpoint Tails (`c₀ < c`) -/

section SupercriticalLeft

/-- **Supercritical left-endpoint slope vanishing**: if `z₀ < z` on `(p, q)` are negative flux
solutions at speeds `c₀ < c` with `z₀ p = z p = 0`, `h p < c`, `g p = 0`, `g ≥ 0`, and `D ∈ C¹`,
then `z r / D r → 0` as `r → p⁺`. -/
theorem tendsto_flux_div_diffusivity_zero_of_gt_speed {h D g z₀ z : ℝ → ℝ} {c₀ c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r) (hgp : g p = 0) (hc_lt : c₀ < c) (h_lt_c : h p < c)
    (hz₀ : IsFirstOrderFluxSol h D g c₀ p q z₀) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₀p : z₀ p = 0) (hzp : z p = 0) (hlt : ∀ r ∈ Ioo p q, z₀ r < z r) :
    Tendsto (fun r ↦ z r / D r) (𝓝[>] p) (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl)
  let M_D := max M₀ 1
  have hMD_pos : 0 < M_D := by positivity
  have hMD : ∀ r ∈ Icc p q, |derivWithin D (Icc p q) r| ≤ M_D := fun r hr ↦
    (Real.norm_eq_abs _ ▸ hM₀ r hr).trans (le_max_left M₀ 1)
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀
  let ε := min (ε₀ / 2) ((c - h p) / (3 * M_D))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos (sub_pos.mpr h_lt_c) (by positivity))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_MD : ε * M_D ≤ (c - h p) / 3 := by
    calc ε * M_D ≤ ((c - h p) / (3 * M_D)) * M_D :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hMD_pos.le
      _ = (c - h p) / 3 := by field_simp [hMD_pos.ne']
  let η := min (ε * ((c - h p) / 3)) (ε * (c - c₀))
  have hη_pos : 0 < η := lt_min (mul_pos hε_pos (by linarith)) (mul_pos hε_pos (sub_pos.mpr hc_lt))
  have hh_ev : ∀ᶠ r in 𝓝[>] p, h r < h p + (c - h p) / 3 :=
    (tendsto_nhdsGT_of_continuousOn_Icc hpq hh).eventually (Iio_mem_nhds (by linarith))
  have hg_ev : ∀ᶠ r in 𝓝[>] p, g r < η :=
    (tendsto_nhdsGT_of_continuousOn_Icc hpq hg).eventually (Iio_mem_nhds (by rwa [hgp]))
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh_ev.and hg_ev)
  let r₀ := (p + min q u) / 2
  have hpr₀ : p < r₀ := by dsimp [r₀]; linarith [lt_min hpq hpu]
  have hr₀q : r₀ < q := by dsimp [r₀]; linarith [min_le_left q u, lt_min hpq hpu]
  have hr₀u : r₀ < u := by dsimp [r₀]; linarith [min_le_right q u, lt_min hpq hpu]
  obtain ⟨r₁, hr₁, hprod⟩ := exists_neg_flux_lt_of_gt_speed ⟨hpr₀, hr₀q⟩ hD_pos hg_nn hz₀ hz
    hz₀p hzp (hlt r₀ ⟨hpr₀, hr₀q⟩)
  have hr₁_pq : r₁ ∈ Ioo p q := ⟨hr₁.1, hr₁.2.trans hr₀q⟩
  have hgr₁_lt : g r₁ < ε * (c - c₀) :=
    (hu ⟨hr₁.1, hr₁.2.trans hr₀u⟩).2.trans_le (min_le_right _ _)
  have hwr₁_lt : -ε * D r₁ < z r₁ := by
    have h1 : D r₁ * g r₁ < D r₁ * (ε * (c - c₀)) :=
      mul_lt_mul_of_pos_left hgr₁_lt (hD_pos r₁ hr₁_pq)
    have h2 : -z r₁ * (c - c₀) < (ε * D r₁) * (c - c₀) := by linarith
    have h3 : -z r₁ < ε * D r₁ := lt_of_mul_lt_mul_right h2 (sub_pos.mpr hc_lt).le
    linarith
  have hle_bar := le_of_singularFlux_barrier_right hr₁.1.le
    (fun r hr ↦ mul_nonneg (hD_pos r ⟨hr.1, hr.2.trans hr₁_pq.2⟩).le
      (hg_nn r ⟨hr.1, hr.2.trans hr₁_pq.2⟩))
    (w := fun r ↦ -ε * D r) (w' := fun r ↦ -ε * derivWithin D (Icc p q) r)
    (continuousOn_const.mul (hD.continuousOn.mono (Icc_subset_Icc_right hr₁_pq.2.le)))
    (fun r hr ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos)
      (hD_pos r ⟨hr.1, hr.2.trans hr₁_pq.2⟩))
    (fun r hr ↦ (hasDerivAt_of_contDiffOn_Icc hD ⟨hr.1, hr.2.trans hr₁_pq.2⟩).const_mul (-ε))
    (fun r hr ↦ by
      have hr_pq : r ∈ Ioo p q := ⟨hr.1, hr.2.trans hr₁_pq.2⟩
      obtain ⟨hhr, hgr⟩ := hu ⟨hr.1, (hr.2.trans hr₁.2).trans hr₀u⟩
      have hdiv_eq : -(D r * g r / (-ε * D r)) = g r / ε := by
        field_simp [(hD_pos r hr_pq).ne', hε_pos.ne']
      have hgr_div : g r / ε < (c - h p) / 3 :=
        (div_lt_iff₀ hε_pos).mpr (by linarith [hgr.trans_le (min_le_left _ _)])
      have hder_ge : -(c - h p) / 3 ≤ -ε * derivWithin D (Icc p q) r := by
        have h1 := (abs_le.mp (hMD r (Ioo_subset_Icc_self hr_pq))).2
        have h2 : ε * derivWithin D (Icc p q) r ≤ ε * M_D :=
          mul_le_mul_of_nonneg_left h1 hε_pos.le
        linarith
      linarith)
    (hz.continuousOn.mono (Icc_subset_Icc_right hr₁_pq.2.le))
    (fun r hr ↦ hz.2 r ⟨hr.1, hr.2.trans hr₁_pq.2⟩) hwr₁_lt.le
  refine eventually_of_mem (Ioo_mem_nhdsGT hr₁.1) fun r hr ↦ ?_
  have hr_pq : r ∈ Ioo p q := ⟨hr.1, hr.2.trans hr₁_pq.2⟩
  have hDr : 0 < D r := hD_pos r hr_pq
  have hle : -ε * D r ≤ z r := hle_bar r (Ioo_subset_Icc_self hr)
  rw [Real.dist_eq, sub_zero, abs_of_neg (div_neg_of_neg_of_pos (hz.neg hr_pq) hDr), neg_div']
  have hdiv_le : -z r / D r ≤ ε := (div_le_iff₀ hDr).mpr (by linarith)
  exact hdiv_le.trans_lt hε_lt

/-- **Supercritical infinite right tail under finite right Dini derivative**: under the hypotheses
of `ODE.tendsto_flux_div_diffusivity_zero_of_gt_speed` together with `D p = 0` and
`Real.upperRightDini g p < ⊤`, the quadrature domain is unbounded above (`sup T = +∞`). -/
theorem not_bddAbove_quadratureDomain_of_gt_speed_upperRightDini_lt_top
    {h D g z₀ z : ℝ → ℝ} {c₀ c p q : ℝ} (hpq : p < q) (hh : ContinuousOn h (Icc p q))
    (hD : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r) (hDp : D p = 0)
    (hgp : g p = 0) (hg_top : Real.upperRightDini g p < ⊤) (hc_lt : c₀ < c) (h_lt_c : h p < c)
    (hz₀ : IsFirstOrderFluxSol h D g c₀ p q z₀) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₀p : z₀ p = 0) (hzp : z p = 0) (hlt : ∀ r ∈ Ioo p q, z₀ r < z r) :
    ¬ BddAbove (quadratureDomain D z p q) := by
  obtain ⟨K₀, hK₀⟩ := exists_bddAbove_diffQuot_of_upperRightDini_lt_top hpq hg hg_top
  let K := max K₀ 1
  have hK_pos : 0 < K := by positivity
  have hg_le : ∀ r ∈ Ioo p q, g r ≤ K * (r - p) := fun r hr ↦ by
    have h1 := (hK₀ r (Ioo_subset_Ioc_self hr)).trans (le_max_left K₀ 1)
    rwa [diffQuot_def, hgp, sub_zero, div_le_iff₀ (sub_pos.mpr hr.1)] at h1
  let a := max (K / (c - c₀)) (K / (c - h p)) + 1
  have ha_pos : 0 < a := by
    have h1 : 0 < K / (c - c₀) := div_pos hK_pos (sub_pos.mpr hc_lt)
    dsimp [a]; linarith [le_max_left (K / (c - c₀)) (K / (c - h p))]
  have ha_gt_c₀ : K / (c - c₀) < a := by
    dsimp [a]; linarith [le_max_left (K / (c - c₀)) (K / (c - h p))]
  have ha_gt_hp : K / (c - h p) < a := by
    dsimp [a]; linarith [le_max_right (K / (c - c₀)) (K / (c - h p))]
  have hKa_lt : K / a < c - h p := by
    rw [div_lt_iff₀ ha_pos]; rw [div_lt_iff₀ (sub_pos.mpr h_lt_c)] at ha_gt_hp; linarith
  let δ := (c - h p) - K / a
  have hδ_pos : 0 < δ := sub_pos.mpr hKa_lt
  let F : ℝ → ℝ := fun r ↦ (h r - h p) + a * D r + a * (r - p) * derivWithin D (Icc p q) r
  have hF_cont : ContinuousOn F (Icc p q) :=
    ((hh.sub continuousOn_const).add (continuousOn_const.mul hD.continuousOn)).add
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        (hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl))
  have hFp : F p = 0 := by dsimp [F]; rw [hDp]; ring
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_nhdsGT_of_continuousOn_Icc hpq hF_cont).eventually
      (Iio_mem_nhds (by rwa [hFp])))
  let r₀ := (p + min q u) / 2
  have hpr₀ : p < r₀ := by dsimp [r₀]; linarith [lt_min hpq hpu]
  have hr₀q : r₀ < q := by dsimp [r₀]; linarith [min_le_left q u, lt_min hpq hpu]
  have hr₀u : r₀ < u := by dsimp [r₀]; linarith [min_le_right q u, lt_min hpq hpu]
  obtain ⟨r₁, hr₁, hprod⟩ := exists_neg_flux_lt_of_gt_speed ⟨hpr₀, hr₀q⟩ hD_pos hg_nn hz₀ hz
    hz₀p hzp (hlt r₀ ⟨hpr₀, hr₀q⟩)
  have hr₁_pq : r₁ ∈ Ioo p q := ⟨hr₁.1, hr₁.2.trans hr₀q⟩
  have hwr₁_lt : -a * (r₁ - p) * D r₁ < z r₁ := by
    have h1 : D r₁ * g r₁ ≤ D r₁ * (K * (r₁ - p)) :=
      mul_le_mul_of_nonneg_left (hg_le r₁ hr₁_pq) (hD_pos r₁ hr₁_pq).le
    have h2 : -z r₁ < (K / (c - c₀)) * (r₁ - p) * D r₁ := by
      have h3 := (lt_div_iff₀ (sub_pos.mpr hc_lt)).mpr (hprod.trans_le h1)
      have heq : D r₁ * (K * (r₁ - p)) / (c - c₀) = (K / (c - c₀)) * (r₁ - p) * D r₁ := by ring
      linarith
    have h3 : (K / (c - c₀)) * (r₁ - p) * D r₁ < a * (r₁ - p) * D r₁ := by
      have hpos : 0 < (r₁ - p) * D r₁ := mul_pos (sub_pos.mpr hr₁.1) (hD_pos r₁ hr₁_pq)
      nlinarith
    linarith
  let w : ℝ → ℝ := fun r ↦ -a * (r - p) * D r
  let w' : ℝ → ℝ := fun r ↦ -a * D r - a * (r - p) * derivWithin D (Icc p q) r
  have hle_bar := le_of_singularFlux_barrier_right hr₁.1.le
    (fun r hr ↦ mul_nonneg (hD_pos r ⟨hr.1, hr.2.trans hr₁_pq.2⟩).le
      (hg_nn r ⟨hr.1, hr.2.trans hr₁_pq.2⟩))
    (w := w) (w' := w')
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
      (hD.continuousOn.mono (Icc_subset_Icc_right hr₁_pq.2.le)))
    (fun r hr ↦ mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha_pos) (sub_pos.mpr hr.1))
      (hD_pos r ⟨hr.1, hr.2.trans hr₁_pq.2⟩))
    (fun r hr ↦ by
      have hd1 : HasDerivAt (fun t ↦ -a * (t - p)) (-a) r := by
        simpa using ((hasDerivAt_id' r).sub_const p).const_mul (-a)
      exact (hd1.mul (hasDerivAt_of_contDiffOn_Icc hD ⟨hr.1, hr.2.trans hr₁_pq.2⟩)).congr_deriv
        (by dsimp [w']; ring))
    (fun r hr ↦ by
      have hr_pq : r ∈ Ioo p q := ⟨hr.1, hr.2.trans hr₁_pq.2⟩
      have hFr : F r < δ := hu ⟨hr.1, (hr.2.trans hr₁.2).trans hr₀u⟩
      have hdiv_eq : -(D r * g r / w r) = g r / (a * (r - p)) := by
        dsimp [w]; field_simp [(hD_pos r hr_pq).ne', ha_pos.ne', (sub_pos.mpr hr.1).ne']
      have hdiv_le : g r / (a * (r - p)) ≤ K / a := by
        calc g r / (a * (r - p)) ≤ (K * (r - p)) / (a * (r - p)) :=
              div_le_div_of_nonneg_right (hg_le r hr_pq) (mul_pos ha_pos (sub_pos.mpr hr.1)).le
          _ = K / a := by field_simp [(sub_pos.mpr hr.1).ne']
      dsimp [F, δ, w'] at hFr ⊢; linarith)
    (hz.continuousOn.mono (Icc_subset_Icc_right hr₁_pq.2.le))
    (fun r hr ↦ hz.2 r ⟨hr.1, hr.2.trans hr₁_pq.2⟩) hwr₁_lt.le
  exact not_bddAbove_quadratureDomain_of_inv_sub_bound hpq hD.continuousOn hD_pos hz hr₁_pq (C := a)
    fun r hr ↦ by have h1 := hle_bar r (Ioo_subset_Icc_self hr); dsimp [w] at h1; linarith

end SupercriticalLeft

/-! ### 4. Critical Threshold Left-Endpoint Tails (`c = c_* > h p`) -/

section CriticalLeft

/-- **Critical threshold finiteness and boundary slope**: at a threshold speed `c_* > h p` with
`D ∈ C¹[p, q]`, `D p = 0`, `g p = 0`, and `D, g > 0` on `(p, q)`, any solution `z` with `z p = 0`
has a finite right quadrature endpoint (`BddAbove (quadratureDomain D z p q)`), with limiting
quotient `z r / D r → (h p - c_*) / D'(p⁺)` if `D'(p⁺) > 0` and `z r / D r → -∞` if
`D'(p⁺) = 0`. -/
theorem bddAbove_quadratureDomain_and_slope_of_threshold_gt {h D g z : ℝ → ℝ} {c_star p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) (hgp : g p = 0)
    (hc_thresh : ∀ c < c_star, ¬ ∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
      (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧
      z p = 0 ∧ z q ≤ 0)
    (hc_gt : h p < c_star) (hz : IsFirstOrderFluxSol h D g c_star p q z) (hzp : z p = 0) :
    let d := derivWithin D (Icc p q) p
    BddAbove (quadratureDomain D z p q) ∧
      (0 < d → Tendsto (fun r ↦ z r / D r) (𝓝[>] p) (𝓝 ((h p - c_star) / d))) ∧
      (d = 0 → Tendsto (fun r ↦ z r / D r) (𝓝[>] p) atBot) := by
  intro d
  have hDd : HasDerivWithinAt D d (Ici p) p :=
    ((hD.differentiableOn one_ne_zero p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
      ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hpq)
  have hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ := fun φ hφ ↦ mul_pos (hD_pos φ hφ) (hg_pos φ hφ)
  have hz_lim : Tendsto (fun r ↦ z r / (r - p)) (𝓝[>] p) (𝓝 (h p - c_star)) :=
    tendsto_singularFlux_div_left_of_threshold hpq hh hD.continuousOn hg hdg hDp hDd hgp hc_thresh
      hc_gt hz.continuousOn hz.2 hzp (hz.nonpos hpq (right_mem_Icc.mpr hpq.le))
  have hD_lim : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d) :=
    tendsto_div_sub_left_of_contDiffOn hpq hD hDp
  have hd_nn : 0 ≤ d := ge_of_tendsto hD_lim (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦
    div_nonneg (hD_pos r hr).le (sub_pos.mpr hr.1).le)
  have hba : BddAbove (quadratureDomain D z p q) := by
    let m := (p + q) / 2
    have hpm : p < m := by dsimp [m]; linarith
    have hmq : m < q := by dsimp [m]; linarith
    let L := c_star - h p
    have hL : 0 < L := sub_pos.mpr hc_gt
    have hev_z : ∀ᶠ r in 𝓝[>] p, z r / (r - p) < -L / 2 :=
      hz_lim.eventually (Iio_mem_nhds (by dsimp [L]; linarith))
    have hev_D : ∀ᶠ r in 𝓝[>] p, D r / (r - p) < d + 1 :=
      hD_lim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev_z.and hev_D)
    let r₁ := (p + min m u) / 2
    have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpm hpu]
    have hr₁m : r₁ < m := by dsimp [r₁]; linarith [min_le_left m u, lt_min hpm hpu]
    have hr₁u : r₁ < u := by dsimp [r₁]; linarith [min_le_right m u, lt_min hpm hpu]
    have hsub1 : Ioo p r₁ ⊆ Ioo p q := fun s hs ↦ ⟨hs.1, hs.2.trans (hr₁m.trans hmq)⟩
    have hint1 : IntegrableOn (fun s ↦ D s / z s) (Ioo p r₁) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (((hD.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self)).div
          (hz.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self))
          fun s hs ↦ hz.ne_zero (hsub1 hs)).aestronglyMeasurable measurableSet_Ioo)
        (2 * (d + 1) / L) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_pq := hsub1 hs
      obtain ⟨hzs_lt, hDs_lt⟩ := hu ⟨hs.1, hs.2.trans hr₁u⟩
      have hsp : 0 < s - p := sub_pos.mpr hs.1
      have hDs_pos := hD_pos s hs_pq
      have hzs_neg := hz.neg hs_pq
      have h1 : (L / 2) * (s - p) < -z s := by rw [div_lt_iff₀ hsp] at hzs_lt; linarith
      have h2 : D s < (d + 1) * (s - p) := (div_lt_iff₀ hsp).mp hDs_lt
      rw [Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg hDs_pos hzs_neg), ← div_neg,
        div_le_div_iff₀ (neg_pos.mpr hzs_neg) hL]
      nlinarith
    have hsub2 : Icc r₁ m ⊆ Ioo p q := fun s hs ↦ ⟨hpr₁.trans_le hs.1, hs.2.trans_lt hmq⟩
    have hint2 : IntegrableOn (fun s ↦ D s / z s) (Ioc r₁ m) :=
      ((hD.continuousOn.mono (hsub2.trans Ioo_subset_Icc_self)).div
        (hz.continuousOn.mono (hsub2.trans Ioo_subset_Icc_self))
        fun s hs ↦ hz.ne_zero (hsub2 hs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (bddAbove_quadratureDomain_iff_integrableOn hpq hD.continuousOn hD_pos hz).mpr ?_
    rw [← Ioc_union_Ioc_eq_Ioc hpr₁.le hr₁m.le]
    exact (hint1.congr_set_ae Ioo_ae_eq_Ioc.symm).union hint2
  refine ⟨hba, fun hd_pos ↦ ?_, fun hd_zero ↦ ?_⟩
  · refine (hz_lim.div hD_lim hd_pos.ne').congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : p < r) ↦ ?_)
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (sub_pos.mpr hr).ne' _ _
  · have hbot := tendsto_div_atBot_of_neg_of_tendsto_zero (sub_neg.mpr hc_gt) hz_lim
      (hd_zero ▸ hD_lim) (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦
        div_pos (hD_pos r hr) (sub_pos.mpr hr.1))
    refine hbot.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : p < r) ↦ ?_)
    exact div_div_div_cancel_right₀ (sub_pos.mpr hr).ne' _ _

end CriticalLeft

/-! ### 5. Right-Endpoint Zero-Reaction Asymptotics (`g q = 0, z q = 0`) -/

section RightEndpointZeroReaction

/-- If `D` and `z` are continuous on `[p, q]` (`p < q`) with `D q > 0` and `z q = 0`, then
`z r / D r → 0` as `r → q⁻`. -/
theorem tendsto_flux_div_diffusivity_right_zero_of_pos {D z : ℝ → ℝ} {p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hz : ContinuousOn z (Icc p q))
    (hDq : 0 < D q) (hzq : z q = 0) : Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 0) := by
  change Tendsto (z / D) (𝓝[<] q) (𝓝 0)
  simpa only [hzq, zero_div] using
    (tendsto_nhdsLT_of_continuousOn_Icc hpq hz).div
      (tendsto_nhdsLT_of_continuousOn_Icc hpq hD) hDq.ne'

/-- **Right-endpoint slope vanishing at a degenerate equilibrium (`D q = 0, g q = 0, z q = 0`)**:
when either `h q < c` or (`c = h q` and `D'(q⁻) < 0`), `z r / D r → 0` as `r → q⁻`. -/
theorem tendsto_flux_div_diffusivity_right_zero_of_ge {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r) (hDq : D q = 0) (hgq : g q = 0)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0)
    (hcond : h q < c ∨ (c = h q ∧ derivWithin D (Icc p q) q < 0)) :
    Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 0) := by
  let d := derivWithin D (Icc p q) q
  have hD_lim := tendsto_div_sub_right_of_contDiffOn hpq hD hDq
  have hd_np : d ≤ 0 := by
    have hnn : 0 ≤ -d := ge_of_tendsto hD_lim (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦
      div_nonneg (hD_pos r hr).le (sub_pos.mpr hr.2).le)
    linarith
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀
  let ε := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀
  let F : ℝ → ℝ := fun r ↦ -ε * derivWithin D (Icc p q) r + (c - h r) - g r / ε
  have hF_cont : ContinuousOn F (Icc p q) :=
    ((continuousOn_const.mul (hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl)).add
      (continuousOn_const.sub hh)).sub (hg.div_const ε)
  have hFq_pos : 0 < F q := by
    dsimp [F]; rw [hgq, zero_div, sub_zero]
    rcases hcond with hlt | ⟨rfl, hd_neg⟩
    · nlinarith
    · rw [sub_self, add_zero]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε_pos) hd_neg
  obtain ⟨u, huq, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((tendsto_nhdsLT_of_continuousOn_Icc hpq hF_cont).eventually (Ioi_mem_nhds hFq_pos))
  let r₀ := (max p u + q) / 2
  have hpr₀ : p < r₀ := by dsimp [r₀]; linarith [le_max_left p u, max_lt hpq huq]
  have hur₀ : u < r₀ := by dsimp [r₀]; linarith [le_max_right p u, max_lt hpq huq]
  have hr₀q : r₀ < q := by dsimp [r₀]; linarith [max_lt hpq huq]
  have hle_bar := le_of_singularFlux_barrier_right hr₀q.le
    (fun r hr ↦ mul_nonneg (hD_pos r ⟨hpr₀.trans hr.1, hr.2⟩).le
      (hg_nn r ⟨hpr₀.trans hr.1, hr.2⟩))
    (w := fun r ↦ -ε * D r) (w' := fun r ↦ -ε * derivWithin D (Icc p q) r)
    (continuousOn_const.mul (hD.continuousOn.mono (Icc_subset_Icc_left hpr₀.le)))
    (fun r hr ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos)
      (hD_pos r ⟨hpr₀.trans hr.1, hr.2⟩))
    (fun r hr ↦ (hasDerivAt_of_contDiffOn_Icc hD ⟨hpr₀.trans hr.1, hr.2⟩).const_mul (-ε))
    (fun r hr ↦ by
      have hr_pq : r ∈ Ioo p q := ⟨hpr₀.trans hr.1, hr.2⟩
      have hFr : 0 < F r := hu ⟨hur₀.trans hr.1, hr.2⟩
      have hdiv_eq : -(D r * g r / (-ε * D r)) = g r / ε := by
        field_simp [(hD_pos r hr_pq).ne', hε_pos.ne']
      dsimp [F] at hFr; linarith)
    (hz.continuousOn.mono (Icc_subset_Icc_left hpr₀.le))
    (fun r hr ↦ hz.2 r ⟨hpr₀.trans hr.1, hr.2⟩) (by rw [hDq, hzq, mul_zero])
  refine eventually_of_mem (Ioo_mem_nhdsLT hr₀q) fun r hr ↦ ?_
  have hr_pq : r ∈ Ioo p q := ⟨hpr₀.trans hr.1, hr.2⟩
  have hDr : 0 < D r := hD_pos r hr_pq
  have hle : -ε * D r ≤ z r := hle_bar r (Ioo_subset_Icc_self hr)
  rw [Real.dist_eq, sub_zero, abs_of_neg (div_neg_of_neg_of_pos (hz.neg hr_pq) hDr), neg_div']
  exact ((div_le_iff₀ hDr).mpr (by dsimp [ε] at hle; linarith)).trans_lt (half_lt_self hε₀)

/-- **Right-endpoint linear quotient limit (`c < h q`)**: when `D ∈ C¹[p, q]`, `D q = 0`,
`g q = 0`, `z q = 0`, and `c < h q`, we have `z r / (q - r) → c - h q < 0` as `r → q⁻`. -/
theorem tendsto_flux_div_sub_right_of_lt {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r) (hDq : D q = 0) (hgq : g q = 0)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0) (hc_lt : c < h q) :
    Tendsto (fun r ↦ z r / (q - r)) (𝓝[<] q) (𝓝 (c - h q)) := by
  have hD_lim := tendsto_div_sub_right_of_contDiffOn hpq hD hDq
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀
  let ε := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀
  have hhq_pos : 0 < h q - c + ε := by linarith
  have hupper : ∀ᶠ r in 𝓝[<] q, z r / (q - r) ≤ c - h q + ε := by
    obtain ⟨u, huq, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      ((tendsto_nhdsLT_of_continuousOn_Icc hpq hh).eventually
        (Ioi_mem_nhds (by linarith : h q - ε < h q)))
    let r₁ := (max p u + q) / 2
    have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [le_max_left p u, max_lt hpq huq]
    have hur₁ : u < r₁ := by dsimp [r₁]; linarith [le_max_right p u, max_lt hpq huq]
    have hr₁q : r₁ < q := by dsimp [r₁]; linarith [max_lt hpq huq]
    refine eventually_of_mem (Ioo_mem_nhdsLT hr₁q) fun r hr ↦ ?_
    have hpr : p < r := hpr₁.trans hr.1
    have hmono : MonotoneOn (fun s ↦ z s - (h q - c - ε) * s) (Icc r q) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r q)
        ((hz.continuousOn.mono (Icc_subset_Icc_left hpr.le)).sub
          (continuousOn_const.mul continuousOn_id))
        (f' := fun s ↦ h s - c - D s * g s / z s - (h q - c - ε)) (fun s hs ↦ ?_) fun s hs ↦ ?_
      · rw [interior_Icc] at hs
        exact (((hz.hasDerivAt ⟨hpr.trans hs.1, hs.2⟩).sub
          ((hasDerivAt_id s).const_mul (h q - c - ε))).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hs_pq : s ∈ Ioo p q := ⟨hpr.trans hs.1, hs.2⟩
        have hhs : h q - ε < h s := hu ⟨(hur₁.trans hr.1).trans hs.1, hs.2⟩
        have hdiv_nn : 0 ≤ -(D s * g s / z s) := by
          rw [← div_neg]
          exact div_nonneg (mul_nonneg (hD_pos s hs_pq).le (hg_nn s hs_pq))
            (neg_pos.mpr (hz.neg hs_pq)).le
        linarith
    have hle := hmono (left_mem_Icc.mpr hr.2.le) (right_mem_Icc.mpr hr.2.le) hr.2.le
    dsimp only at hle; rw [hzq] at hle
    exact (div_le_iff₀ (sub_pos.mpr hr.2)).mpr (by linarith)
  have hlower : ∀ᶠ r in 𝓝[<] q, c - h q - ε ≤ z r / (q - r) := by
    have hlim_rhs : Tendsto (fun r ↦ h r - c + (D r / (q - r)) * g r / (h q - c + ε))
        (𝓝[<] q) (𝓝 (h q - c)) := by
      have h1 := (tendsto_nhdsLT_of_continuousOn_Icc hpq hh).sub (tendsto_const_nhds (x := c))
      have h2 := (hD_lim.mul (tendsto_nhdsLT_of_continuousOn_Icc hpq hg)).div_const (h q - c + ε)
      simpa only [hgq, mul_zero, zero_div, add_zero] using h1.add h2
    obtain ⟨u, huq, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hlim_rhs.eventually (Iio_mem_nhds (by linarith : h q - c < h q - c + ε)))
    let r₂ := (max p u + q) / 2
    have hpr₂ : p < r₂ := by dsimp [r₂]; linarith [le_max_left p u, max_lt hpq huq]
    have hur₂ : u < r₂ := by dsimp [r₂]; linarith [le_max_right p u, max_lt hpq huq]
    have hr₂q : r₂ < q := by dsimp [r₂]; linarith [max_lt hpq huq]
    let w : ℝ → ℝ := fun r ↦ (c - h q - ε) * (q - r)
    have hle_bar := le_of_singularFlux_barrier_right hr₂q.le
      (fun r hr ↦ mul_nonneg (hD_pos r ⟨hpr₂.trans hr.1, hr.2⟩).le
        (hg_nn r ⟨hpr₂.trans hr.1, hr.2⟩))
      (w := w) (w' := fun _ ↦ h q - c + ε)
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r hr ↦ mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hr.2))
      (fun r _ ↦ (((hasDerivAt_id' r).const_sub q).const_mul (c - h q - ε)).congr_deriv (by ring))
      (fun r hr ↦ by
        have hlt : h r - c + D r / (q - r) * g r / (h q - c + ε) < h q - c + ε :=
          hu ⟨hur₂.trans hr.1, hr.2⟩
        have hdiv_eq : -(D r * g r / w r) = (D r / (q - r)) * g r / (h q - c + ε) := by
          dsimp [w]
          have hne1 : c - h q - ε ≠ 0 := by linarith
          have hne2 : h q - c + ε ≠ 0 := hhq_pos.ne'
          have hne3 : q - r ≠ 0 := (sub_pos.mpr hr.2).ne'
          field_simp; ring
        linarith)
      (hz.continuousOn.mono (Icc_subset_Icc_left hpr₂.le))
      (fun r hr ↦ hz.2 r ⟨hpr₂.trans hr.1, hr.2⟩) (by dsimp [w]; rw [sub_self, mul_zero, hzq])
    refine eventually_of_mem (Ioo_mem_nhdsLT hr₂q) fun r hr ↦ ?_
    have hle := hle_bar r (Ioo_subset_Icc_self hr)
    dsimp [w] at hle
    exact (le_div_iff₀ (sub_pos.mpr hr.2)).mpr hle
  filter_upwards [hupper, hlower] with r hup hlo
  rw [Real.dist_eq, abs_lt]
  dsimp [ε] at hup hlo
  constructor <;> linarith

/-- **Right-endpoint finiteness and boundary slope (`D q = 0, g q = 0, z q = 0, c < h q`)**: the
left quadrature endpoint is finite (`BddBelow (quadratureDomain D z p q)`), with limiting quotient
`z r / D r → (h q - c) / D'(q⁻)` if `D'(q⁻) < 0` and `z r / D r → -∞` if `D'(q⁻) = 0`. -/
theorem bddBelow_quadratureDomain_and_slope_right_of_lt {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r) (hDq : D q = 0) (hgq : g q = 0)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0) (hc_lt : c < h q) :
    let d := derivWithin D (Icc p q) q
    BddBelow (quadratureDomain D z p q) ∧
      (d < 0 → Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 ((h q - c) / d))) ∧
      (d = 0 → Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot) := by
  intro d
  have hz_lim := tendsto_flux_div_sub_right_of_lt hpq hh hD hg hD_pos hg_nn hDq hgq hz hzq hc_lt
  have hD_lim := tendsto_div_sub_right_of_contDiffOn hpq hD hDq
  have hbb : BddBelow (quadratureDomain D z p q) := by
    let m := (p + q) / 2
    have hpm : p < m := by dsimp [m]; linarith
    have hmq : m < q := by dsimp [m]; linarith
    let L := h q - c
    have hL : 0 < L := sub_pos.mpr hc_lt
    have hev_z : ∀ᶠ r in 𝓝[<] q, z r / (q - r) < -L / 2 :=
      hz_lim.eventually (Iio_mem_nhds (by dsimp [L]; linarith))
    have hev_D : ∀ᶠ r in 𝓝[<] q, D r / (q - r) < -d + 1 :=
      hD_lim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨u, huq, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev_z.and hev_D)
    let r₁ := (max m u + q) / 2
    have hmr₁ : m < r₁ := by dsimp [r₁]; linarith [le_max_left m u, max_lt hmq huq]
    have hur₁ : u < r₁ := by dsimp [r₁]; linarith [le_max_right m u, max_lt hmq huq]
    have hr₁q : r₁ < q := by dsimp [r₁]; linarith [max_lt hmq huq]
    have hsub1 : Icc m r₁ ⊆ Ioo p q := fun s hs ↦ ⟨hpm.trans_le hs.1, hs.2.trans_lt hr₁q⟩
    have hint1 : IntegrableOn (fun s ↦ D s / z s) (Ioc m r₁) :=
      ((hD.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self)).div
        (hz.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self))
        fun s hs ↦ hz.ne_zero (hsub1 hs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsub2 : Ioo r₁ q ⊆ Ioo p q := fun s hs ↦ ⟨(hpm.trans hmr₁).trans hs.1, hs.2⟩
    have hint2 : IntegrableOn (fun s ↦ D s / z s) (Ioo r₁ q) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (((hD.continuousOn.mono (hsub2.trans Ioo_subset_Icc_self)).div
          (hz.continuousOn.mono (hsub2.trans Ioo_subset_Icc_self))
          fun s hs ↦ hz.ne_zero (hsub2 hs)).aestronglyMeasurable measurableSet_Ioo)
        (2 * (-d + 1) / L) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_pq := hsub2 hs
      obtain ⟨hzs_lt, hDs_lt⟩ := hu ⟨hur₁.trans hs.1, hs.2⟩
      have hqs : 0 < q - s := sub_pos.mpr hs.2
      have hDs_pos := hD_pos s hs_pq
      have hzs_neg := hz.neg hs_pq
      have h1 : (L / 2) * (q - s) < -z s := by rw [div_lt_iff₀ hqs] at hzs_lt; linarith
      have h2 : D s < (-d + 1) * (q - s) := (div_lt_iff₀ hqs).mp hDs_lt
      rw [Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg hDs_pos hzs_neg), ← div_neg,
        div_le_div_iff₀ (neg_pos.mpr hzs_neg) hL]
      nlinarith
    refine (bddBelow_quadratureDomain_iff_integrableOn hpq hD.continuousOn hD_pos hz).mpr ?_
    rw [← Ioc_union_Ioc_eq_Ioc hmr₁.le hr₁q.le]
    exact hint1.union (hint2.congr_set_ae Ioo_ae_eq_Ioc.symm)
  refine ⟨hbb, fun hd_neg ↦ ?_, fun hd_zero ↦ ?_⟩
  · have hlim := hz_lim.div hD_lim (neg_ne_zero.mpr hd_neg.ne)
    rw [show (c - h q) / -d = (h q - c) / d by rw [div_neg, ← neg_div, neg_sub]] at hlim
    refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : r < q) ↦ ?_)
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (sub_pos.mpr hr).ne' _ _
  · have hD0 : Tendsto (fun r ↦ D r / (q - r)) (𝓝[<] q) (𝓝 0) := by
      dsimp only [d] at hd_zero; simpa only [hd_zero, neg_zero] using hD_lim
    have hbot := tendsto_div_atBot_of_neg_of_tendsto_zero (sub_neg.mpr hc_lt) hz_lim hD0
      (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦
        div_pos (hD_pos r hr) (sub_pos.mpr hr.2))
    refine hbot.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : r < q) ↦ ?_)
    exact div_div_div_cancel_right₀ (sub_pos.mpr hr).ne' _ _

end RightEndpointZeroReaction

end ODE

end
