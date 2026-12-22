/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE

import PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv
import PaperLib.Analysis.ODE.DegenerateWavefront.Threshold
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Left-Endpoint Slope Asymptotics at Positive-Reaction Degeneracy

Complete left-endpoint slope classification for the singular first-order flux solution
`z = ODE.singularFlux p q h D g c 0` at a degenerate diffusivity zero `D p = 0` with positive
reaction `0 < g p` and `D > 0, g > 0` on `(p, q)` across all wave speeds `c`:

1. **Left-continuity in speed**: `c' ↦ singularFlux p q h D g c' 0 r` is left-continuous at every
   `c` on `[p, q]`.
2. **Subcritical speeds (`z p < 0`)**: `z r / D r → -∞` as `r → p⁺`.
3. **Supercritical speeds (`c_* < c`)**: for both `d = D'(p⁺) > 0` and `d = 0`,
   `z r / D r → g p / s_-(d, g p, h p, c)` as `r → p⁺`.
4. **Critical speed (`c = c_*`) with `d = D'(p⁺) > 0`**:
   `z r / D r → g p / s_+(d, g p, h p, c_*)` as `r → p⁺`.
5. **Critical speed (`c = c_*`) with `d = D'(p⁺) = 0`**:
   `z r / D r → -∞` as `r → p⁺`.

## Main declarations

* `ODE.tendsto_singularFlux_of_tendsto_nhdsLT`
* `ODE.tendsto_flux_div_diffusivity_left_pos_reaction_of_lt`
* `ODE.tendsto_flux_div_diffusivity_left_pos_reaction_of_gt_threshold`
* `ODE.tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_pos`
* `ODE.tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_zero`

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

section ThresholdSlope

/-! ### 1. Left-Continuity in Speed and Subcritical Vertical Slope -/

private lemma singularFlux_nonpos_left {p q : ℝ} (hpq : p < q) {z : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc p q)) (hz_neg : ∀ φ ∈ Ioo p q, z φ < 0) : z p ≤ 0 := by
  have hne : (𝓝[Ioo p q] p).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hpq]; infer_instance
  exact le_of_tendsto ((hzc p (left_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_mono p Ioo_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun s hs ↦ (hz_neg s hs).le)

/-- **Left-continuity of `ODE.singularFlux` in speed `c`**: for every `r ∈ [p, q]`,
`singularFlux p q h D g c' 0 r → singularFlux p q h D g c 0 r` as `c' → c⁻`. -/
theorem tendsto_singularFlux_of_tendsto_nhdsLT {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (c : ℝ) {r : ℝ} (hr : r ∈ Icc p q) :
    Tendsto (fun c' ↦ singularFlux p q h D g c' 0 r) (𝓝[<] c)
      (𝓝 (singularFlux p q h D g c 0 r)) := by
  have hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ := fun φ hφ ↦ (hdg φ hφ).le
  have hmono_c : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → ∀ φ ∈ Icc p q,
      singularFlux p q h D g c₁ 0 φ ≤ singularFlux p q h D g c₂ 0 φ := fun {c₁ c₂} hc₁₂ ↦ by
    have hs₁ := singularFlux_spec hpq hh hD hg hdg c₁ le_rfl
    have hs₂ := singularFlux_spec hpq hh hD hg hdg c₂ le_rfl
    exact singularFlux_mono_speed hpq.le hc₁₂ hdg_nn hs₁.1 hs₁.2.1 hs₂.1 hs₂.2.1
      (by rw [hs₁.2.2, hs₂.2.2])
  let c_seq : ℕ → ℝ := fun n ↦ c - 1 / ((n : ℝ) + 1)
  have hc_lt : ∀ n : ℕ, c_seq n < c := fun n ↦ by
    dsimp [c_seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hc_mono : Monotone c_seq := fun m n hmn ↦ by
    dsimp [c_seq]
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1)]
  have hc_tend : Tendsto c_seq atTop (𝓝 c) := by
    simpa only [c_seq, sub_zero] using (tendsto_const_nhds (x := c)).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  let zN : ℕ → ℝ → ℝ := fun n ↦ singularFlux p q h D g (c_seq n) 0
  let zc : ℝ → ℝ := singularFlux p q h D g c 0
  have hzN_spec := fun n ↦ singularFlux_spec hpq hh hD hg hdg (c_seq n) le_rfl
  have hzc_spec := singularFlux_spec hpq hh hD hg hdg c le_rfl
  let z_lim : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, zN n φ
  have hz_tend : ∀ φ ∈ Icc p q, Tendsto (fun n ↦ zN n φ) atTop (𝓝 (z_lim φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (fun m n hmn ↦ hmono_c (hc_mono hmn) φ hφ)
      ⟨zc φ, by rintro _ ⟨n, rfl⟩; exact hmono_c (hc_lt n).le φ hφ⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hzN_spec 0).1
  have hz_bdd : ∃ B' : ℝ, ∀ n, ∀ φ ∈ Icc p q, -B' ≤ zN n φ :=
    ⟨max B 0, fun n φ hφ ↦ by
      have h1 : |zN 0 φ| ≤ B := Real.norm_eq_abs _ ▸ hB φ hφ
      have h2 : zN 0 φ ≤ zN n φ := hmono_c (hc_mono (Nat.zero_le n)) φ hφ
      linarith [(abs_le.mp h1).1, le_max_left B 0]⟩
  have hz_neg_ab : ∀ a b, p < a → a ≤ b → b < q → ∃ δ > 0, ∀ n, ∀ φ ∈ Icc a b, zN n φ ≤ -δ := by
    intro a b hpa hab hbq
    have hsub : Icc a b ⊆ Ioo p q := fun φ hφ ↦ ⟨hpa.trans_le hφ.1, hφ.2.trans_lt hbq⟩
    obtain ⟨φ_m, hφ_m, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
      (hzc_spec.1.mono (hsub.trans Ioo_subset_Icc_self))
    exact ⟨-zc φ_m, neg_pos.mpr (hzc_spec.2.1 φ_m (hsub hφ_m)).1, fun n φ hφ ↦ by
      have h1 := hmono_c (hc_lt n).le φ (Ioo_subset_Icc_self (hsub hφ))
      have h2 : zc φ ≤ zc φ_m := hmax hφ
      linarith⟩
  obtain ⟨hlim_c, hlim_sol⟩ := singularFlux_of_tendsto hpq hh hD hg hc_tend
    (fun n ↦ ⟨(hzN_spec n).1, (hzN_spec n).2.1⟩) hz_tend hz_bdd hz_neg_ab
  have hlim_q : z_lim q = 0 := tendsto_nhds_unique (hz_tend q (right_mem_Icc.mpr hpq.le))
    (by simpa only [show ∀ n, zN n q = 0 from fun n ↦ (hzN_spec n).2.2] using tendsto_const_nhds)
  have heq : EqOn z_lim zc (Icc p q) :=
    eqOn_singularFlux hpq hh hD hg hdg c le_rfl hlim_c hlim_sol hlim_q
  have hr_seq : Tendsto (fun n ↦ zN n r) atTop (𝓝 (zc r)) := by
    rw [← heq hr]; exact hz_tend r hr
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := (hr_seq.eventually (Ioi_mem_nhds (sub_lt_self (zc r) hε))).exists
  refine eventually_of_mem (Ioo_mem_nhdsLT (hc_lt n)) fun c' hc' ↦ ?_
  have hlo : zN n r ≤ singularFlux p q h D g c' 0 r := hmono_c hc'.1.le r hr
  have hhi : singularFlux p q h D g c' 0 r ≤ zc r := hmono_c hc'.2.le r hr
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Subcritical vertical left-endpoint slope**: if `z p < 0`, `D p = 0`, `D` and `z` are
continuous on `[p, q]`, and `D > 0` on `(p, q)`, then `z r / D r → -∞` as `r → p⁺`. -/
theorem tendsto_flux_div_diffusivity_left_pos_reaction_of_lt {D z : ℝ → ℝ} {p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hzc : ContinuousOn z (Icc p q)) (hDp : D p = 0) (hzp_lt : z p < 0) :
    Tendsto (fun r ↦ z r / D r) (𝓝[>] p) atBot := by
  have hD_0 : Tendsto D (𝓝[>] p) (𝓝 0) := by
    simpa only [hDp] using (hD.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))
  have hD_lim : Tendsto D (𝓝[>] p) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hD_0, eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ hD_pos r hr⟩
  have hz_lim : Tendsto z (𝓝[>] p) (𝓝 (z p)) :=
    (hzc.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))
  simpa only [div_eq_mul_inv, Function.comp_def] using
    hz_lim.neg_mul_atTop hzp_lt (tendsto_inv_nhdsGT_zero.comp hD_lim)

/-! ### 2. Left-Going Barriers, Blow-Up Principles, and Threshold Lower Bound -/

private lemma barrier_lt_left {p r₀ L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc p r₀))
    (hd : ∀ x ∈ Ioo p r₀, ∃ d, HasDerivAt f d x ∧ (f x = L → 0 < d)) (hr₀ : f r₀ < L) :
    ∀ x ∈ Ioc p r₀, f x < L := fun x hx ↦ by
  have hmaps : MapsTo Neg.neg (Ico (-r₀) (-p)) (Ioc p r₀) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := barrier_lt (f := fun t ↦ f (-t)) (a := -r₀) (b := -p)
    (hf.comp continuous_neg.continuousOn hmaps) (fun t ht ↦ by
      obtain ⟨d, hfd, hdp⟩ := hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨-d, (hfd.comp t (hasDerivAt_neg t)).congr_deriv (by ring),
        fun hEq ↦ neg_lt_zero.mpr (hdp hEq)⟩)
    (by simpa using hr₀) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using h

private lemma barrier_gt_left {p r₀ L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc p r₀))
    (hd : ∀ x ∈ Ioo p r₀, ∃ d, HasDerivAt f d x ∧ (f x = L → d < 0)) (hr₀ : L < f r₀) :
    ∀ x ∈ Ioc p r₀, L < f x := fun x hx ↦ by
  have h := barrier_lt_left hf.neg (L := -L) (fun t ht ↦ by
    obtain ⟨d, hfd, hdn⟩ := hd t ht
    exact ⟨-d, hfd.neg, fun hEq ↦ neg_pos.mpr (hdn (by
      have h1 : (-f) t = -L := hEq; dsimp at h1; linarith))⟩) (by dsimp; linarith) x hx
  have h1 : (-f) x < -L := h; dsimp at h1; linarith

private lemma tendsto_atBot_nhdsGT_of_deriv_ge_inv {p r₀ C : ℝ} {f : ℝ → ℝ} (hpr₀ : p < r₀)
    (hC : 0 < C) (hf : ContinuousOn f (Ioc p r₀))
    (hd : ∀ r ∈ Ioo p r₀, ∃ d, HasDerivAt f d r ∧ C / (r - p) ≤ d) :
    Tendsto f (𝓝[>] p) atBot := by
  have hmaps : MapsTo Neg.neg (Ico (-r₀) (-p)) (Ioc p r₀) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := tendsto_atBot_of_deriv_le_inv (r₀ := -r₀) (q := -p) (f := fun t ↦ f (-t))
    (neg_lt_neg hpr₀) hC (hf.comp continuous_neg.continuousOn hmaps) fun t ht ↦ by
      obtain ⟨d, hfd, hle⟩ := hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨-d, (hfd.comp t (hasDerivAt_neg t)).congr_deriv (by ring), ?_⟩
      rw [show -p - t = -t - p by ring, neg_div]; linarith
  have hneg : Tendsto Neg.neg (𝓝[>] p) (𝓝[<] (-p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun r (hr : p < r) ↦ neg_lt_neg hr⟩
  simpa only [Function.comp_def, neg_neg] using h.comp hneg

private lemma tendsto_atTop_nhdsGT_of_deriv_le_inv {p r₀ C : ℝ} {f : ℝ → ℝ} (hpr₀ : p < r₀)
    (hC : 0 < C) (hf : ContinuousOn f (Ioc p r₀))
    (hd : ∀ r ∈ Ioo p r₀, ∃ d, HasDerivAt f d r ∧ d ≤ -C / (r - p)) :
    Tendsto f (𝓝[>] p) atTop := by
  have h := tendsto_atBot_nhdsGT_of_deriv_ge_inv hpr₀ hC hf.neg fun r hr ↦ by
    obtain ⟨d, hfd, hle⟩ := hd r hr
    exact ⟨-d, hfd.neg, by rw [neg_div] at hle; linarith⟩
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using tendsto_neg_atBot_atTop.comp h

private lemma tendsto_nhdsGT_of_continuousOn_Icc {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) : Tendsto f (𝓝[>] p) (𝓝 (f p)) :=
  (hf.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))

private lemma contDiffOn_left_deriv_data {p q : ℝ} (hpq : p < q) {D : ℝ → ℝ}
    (hD : ContDiffOn ℝ 1 D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) :
    let d := derivWithin D (Icc p q) p
    0 ≤ d ∧ HasDerivWithinAt D d (Ici p) p ∧
      Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d) ∧
      (∀ r ∈ Ioo p q, HasDerivAt D (derivWithin D (Icc p q) r) r) ∧
      Tendsto (derivWithin D (Icc p q)) (𝓝[>] p) (𝓝 d) := by
  intro d
  have hD_diff := hD.differentiableOn one_ne_zero
  have hd_within : HasDerivWithinAt D d (Icc p q) p :=
    (hD_diff p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
  have hd_Ici : HasDerivWithinAt D d (Ici p) p := hd_within.mono_of_mem_nhdsWithin <| by
    rw [mem_nhdsWithin]
    exact ⟨Iio q, isOpen_Iio, hpq, fun r ⟨hrq, hrp⟩ ↦ ⟨hrp, hrq.le⟩⟩
  have hslope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hd_Ici).mono_left
      (nhdsWithin_mono p (s := Ioi p) (t := Ici p \ {p})
        fun _ hr ↦ ⟨le_of_lt hr, ne_of_gt hr⟩)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (_ : p < r) ↦ by
        simp [slope_def_field, hDp])
  have hd_nn : 0 ≤ d := ge_of_tendsto hslope
    (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦
      div_nonneg (hD_pos r hr).le (sub_nonneg.mpr hr.1.le))
  have hD'_Ioo : ∀ r ∈ Ioo p q, HasDerivAt D (derivWithin D (Icc p q) r) r := fun r hr ↦
    (hD_diff r (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hD'_cont := hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl
  exact ⟨hd_nn, hd_Ici, hslope, hD'_Ioo, tendsto_nhdsGT_of_continuousOn_Icc hpq hD'_cont⟩

private lemma threshold_lower_bound {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) {c_star : ℝ}
    (hc_iff : ∀ c', singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c') :
    h p + 2 * Real.sqrt (derivWithin D (Icc p q) p * g p) ≤ c_star := by
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_pos r hr)
  obtain ⟨-, hd_Ici, -, -, -⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  have hgc_Ici : ContinuousWithinAt g (Ici p) p := (hg p (left_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (inter_mem_nhdsWithin (Ici p) (Iio_mem_nhds hpq))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩))
  have hdg_d := (hasDerivWithinAt_mul_of_left_zero hDp hd_Ici hgc_Ici).mono Ioi_subset_Ici_self
  have hlow := (Real.hasDerivWithinAt_Ioi_iff_dini.mp hdg_d).2
  have hzs := singularFlux_spec hpq hh hD.continuousOn hg hdg c_star le_rfl
  exact (singularFlux_lower_bound_of_left_zero hpq hh hD.continuousOn hg hdg hf hzs.1 hzs.2.1
    ((hc_iff c_star).mpr le_rfl) hzs.2.2.le).2.2 _ hlow.ge

/-! ### 3. Phase-Line Theory for Positive Left Diffusivity Derivative (`0 < d`) -/

private lemma flux_div_sub_lower_bound {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hdg : ∀ r ∈ Ioo p q, 0 < D r * g r)
    {c' : ℝ} {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r) (hzp : z p = 0) :
    ∃ M_k : ℝ, 1 ≤ M_k ∧ ∀ r ∈ Ioo p q, -M_k ≤ z r / (r - p) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.sub continuousOn_const)
  let M_k := max M₀ 1
  have hmono : MonotoneOn (fun r ↦ z r + M_k * r) (Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
      (hzc.add (continuousOn_const.mul continuousOn_id))
      (f' := fun r ↦ h r - c' - D r * g r / z r + M_k)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (((hz r hr).2.add ((hasDerivAt_id r).const_mul M_k)).congr_deriv
          (by ring)).hasDerivWithinAt)
      fun r hr ↦ by
        rw [interior_Icc] at hr
        have hdiv : 0 < -(D r * g r / z r) := by
          rw [← div_neg]; exact div_pos (hdg r hr) (neg_pos.mpr (hz r hr).1)
        have h1 : |h r - c'| ≤ M_k :=
          (Real.norm_eq_abs _ ▸ hM₀ r (Ioo_subset_Icc_self hr)).trans (le_max_left _ _)
        linarith [(abs_le.mp h1).1]
  refine ⟨M_k, le_max_right _ _, fun r hr ↦ ?_⟩
  have hle := hmono (left_mem_Icc.mpr hpq.le) (Ioo_subset_Icc_self hr) hr.1.le
  dsimp only at hle; rw [hzp, zero_add] at hle
  rw [le_div_iff₀ (sub_pos.mpr hr.1)]; linarith

private lemma hasDerivAt_flux_div_sub {p q : ℝ} {h D g : ℝ → ℝ} {c' : ℝ} {z : ℝ → ℝ}
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r)
    {r : ℝ} (hr : r ∈ Ioo p q) :
    let k : ℝ → ℝ := fun t ↦ z t / (t - p)
    HasDerivAt k ((k r ^ 2 - (h r - c') * k r + (D r / (r - p)) * g r) / ((-k r) * (r - p))) r := by
  intro k
  have hrp : 0 < r - p := sub_pos.mpr hr.1
  have hzr : z r < 0 := (hz r hr).1
  have hkr : k r ≠ 0 := div_ne_zero hzr.ne hrp.ne'
  refine ((hz r hr).2.div ((hasDerivAt_id r).sub_const p) hrp.ne').congr_deriv ?_
  have hzq : z r = k r * (r - p) := by dsimp [k]; field_simp [hrp.ne']
  dsimp only [id]; rw [hzq]; field_simp [hrp.ne', hkr]; ring

private lemma exists_quad_err_left {p q d c' K ε_Q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_slope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d))
    (hdisc : 4 * d * g p ≤ (h p - c') ^ 2) (hK : 0 < K) (hε : 0 < ε_Q) :
    ∃ r₁ ∈ Ioo p q, ∀ r ∈ Ioc p r₁, ∀ s : ℝ, |s| ≤ K →
      |(s ^ 2 - (h r - c') * s + (D r / (r - p)) * g r) -
        (s - quadRootMinus d (g p) (h p) c') * (s - quadRootPlus d (g p) (h p) c')| ≤ ε_Q := by
  have hs_sum := quadRootMinus_add_quadRootPlus d (g p) (h p) c'
  have hs_mul := quadRootMinus_mul_quadRootPlus hdisc
  have hdg_lim : Tendsto (fun r ↦ (D r / (r - p)) * g r) (𝓝[>] p) (𝓝 (d * g p)) :=
    hD_slope.mul (tendsto_nhdsGT_of_continuousOn_Icc hpq hg)
  have hev : ∀ᶠ r in 𝓝[>] p,
      |h r - h p| < ε_Q / (2 * K) ∧ |(D r / (r - p)) * g r - d * g p| < ε_Q / 2 :=
    (((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).eventually
        (Metric.ball_mem_nhds (h p) (div_pos hε (by positivity : (0 : ℝ) < 2 * K)))).and
      (hdg_lim.eventually (Metric.ball_mem_nhds (d * g p) (half_pos hε)))).mono
      fun r ⟨h1, h2⟩ ↦ ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2⟩
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let r₁ := (p + min q u) / 2
  have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpq hpu]
  have hr₁q : r₁ < q := by dsimp [r₁]; linarith [min_le_left q u, lt_min hpq hpu]
  have hr₁u : r₁ ≤ u := by dsimp [r₁]; linarith [min_le_right q u, lt_min hpq hpu]
  refine ⟨r₁, ⟨hpr₁, hr₁q⟩, fun r hr s hs ↦ ?_⟩
  obtain ⟨hh_e, hdg_e⟩ := hu ⟨hr.1, hr.2.trans hr₁u⟩
  have hid : (s - quadRootMinus d (g p) (h p) c') * (s - quadRootPlus d (g p) (h p) c') =
      s ^ 2 - (h p - c') * s + d * g p := by rw [← hs_sum, ← hs_mul]; ring
  rw [hid, show s ^ 2 - (h r - c') * s + (D r / (r - p)) * g r -
      (s ^ 2 - (h p - c') * s + d * g p) =
      -(h r - h p) * s + ((D r / (r - p)) * g r - d * g p) by ring]
  have ht1 : |-(h r - h p) * s| ≤ ε_Q / 2 := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul hh_e.le hs (abs_nonneg s) (by positivity)).trans
      (by field_simp [hK.ne']; exact le_rfl)
  linarith [abs_add_le (-(h r - h p) * s) ((D r / (r - p)) * g r - d * g p)]

private lemma eventually_gt_of_lt_quadRootMinus {p q d c' L : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hdg : ∀ r ∈ Ioo p q, 0 < D r * g r)
    (hD_slope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d))
    (hdisc : 4 * d * g p ≤ (h p - c') ^ 2) (hL : L < quadRootMinus d (g p) (h p) c')
    {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r) (hzp : z p = 0) :
    ∀ᶠ r in 𝓝[>] p, L < z r / (r - p) := by
  let k : ℝ → ℝ := fun r ↦ z r / (r - p)
  let sM := quadRootMinus d (g p) (h p) c'; let sP := quadRootPlus d (g p) (h p) c'
  have hsMP : sM ≤ sP := quadRootMinus_le_quadRootPlus d (g p) (h p) c'
  obtain ⟨M_k, hMk1, hk_lo⟩ := flux_div_sub_lower_bound hpq hh hdg hzc hz hzp
  let L' := (L + sM) / 2
  have hLL' : L < L' := by dsimp [L']; linarith
  have hL'sM : L' < sM := by dsimp [L']; linarith
  let δ₀ := (sM - L') * (sP - L')
  have hδ₀ : 0 < δ₀ := mul_pos (by linarith) (by linarith)
  let K := max M_k |L'| + 1
  obtain ⟨r₁, hr₁, herr⟩ := exists_quad_err_left hpq hh hg hD_slope hdisc (K := K)
    (by positivity) (half_pos hδ₀)
  refine eventually_of_mem (Ioc_mem_nhdsGT hr₁.1) fun r hr ↦ ?_
  by_contra hle; push Not at hle
  have hkr_lt : k r < L' := hle.trans_lt hLL'
  have hk_cont : ContinuousOn k (Ioc p r) :=
    (hzc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hr.2.trans hr₁.2.le)))).div
      (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr ht.1.ne'
  have hQ_ge : ∀ t ∈ Ioo p r, ∀ s : ℝ, -M_k ≤ s → s ≤ L' →
      δ₀ / 2 ≤ s ^ 2 - (h t - c') * s + (D t / (t - p)) * g t := fun t ht s hs1 hs2 ↦ by
    have hs_abs : |s| ≤ K := abs_le.mpr
      ⟨by dsimp [K]; linarith [le_max_left M_k |L'|],
       by dsimp [K]; linarith [le_abs_self L', le_max_right M_k |L'|]⟩
    have he := herr t ⟨ht.1, ht.2.le.trans hr.2⟩ s hs_abs
    have hfac : δ₀ ≤ (s - sM) * (s - sP) := by
      have hid : (s - sM) * (s - sP) = (sM - s) * (sP - s) := by ring
      rw [hid]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [(abs_le.mp he).1]
  have hbar : ∀ t ∈ Ioc p r, k t < L' := barrier_lt_left hk_cont (fun t ht ↦ by
    have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr.2.trans_lt hr₁.2)⟩
    refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, fun hkt ↦ ?_⟩
    have hk_neg : 0 < -k t := neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
    have hnum := hQ_ge t ht (k t) (hk_lo t ht_oo) hkt.le
    exact div_pos (by linarith) (mul_pos hk_neg (sub_pos.mpr ht.1))) hkr_lt
  have hatBot : Tendsto k (𝓝[>] p) atBot := tendsto_atBot_nhdsGT_of_deriv_ge_inv hr.1
    (div_pos (half_pos hδ₀) (by positivity : 0 < M_k)) hk_cont fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr.2.trans_lt hr₁.2)⟩
      have hkt_lt := hbar t (Ioo_subset_Ioc_self ht)
      have hnum := hQ_ge t ht (k t) (hk_lo t ht_oo) hkt_lt.le
      have hk_neg : 0 < -k t :=
        neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
      have hk_leM : -k t ≤ M_k := by linarith [hk_lo t ht_oo]
      refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, ?_⟩
      rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr ht.1))
        (mul_pos hk_neg (sub_pos.mpr ht.1))]
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk_leM (sub_pos.mpr ht.1).le) (half_pos hδ₀).le
      have hm2 := mul_le_mul_of_nonneg_right hnum (mul_pos (by positivity : 0 < M_k)
        (sub_pos.mpr ht.1)).le
      exact hm1.trans hm2
  obtain ⟨t, ht_lt, ht_pq⟩ := (hatBot.eventually (eventually_lt_atBot (-M_k)) |>.and
    (Ioo_mem_nhdsGT hpq)).exists
  exact ht_lt.not_ge (hk_lo t ht_pq)

private lemma eventually_lt_of_gt_quadRootPlus {p q d c' U : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hdg : ∀ r ∈ Ioo p q, 0 < D r * g r)
    (hD_slope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d))
    (hdisc : 4 * d * g p ≤ (h p - c') ^ 2) (hU : quadRootPlus d (g p) (h p) c' < U)
    {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r) (hzp : z p = 0) :
    ∀ᶠ r in 𝓝[>] p, z r / (r - p) < U := by
  by_cases hU0 : 0 ≤ U
  · exact eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦
      (div_neg_of_neg_of_pos (hz r hr).1 (sub_pos.mpr hr.1)).trans_le hU0
  · push Not at hU0
    let k : ℝ → ℝ := fun r ↦ z r / (r - p)
    let sM := quadRootMinus d (g p) (h p) c'; let sP := quadRootPlus d (g p) (h p) c'
    have hsMP : sM ≤ sP := quadRootMinus_le_quadRootPlus d (g p) (h p) c'
    obtain ⟨M_k, hMk1, hk_lo⟩ := flux_div_sub_lower_bound hpq hh hdg hzc hz hzp
    let δ₀ := (U - sM) * (U - sP)
    have hδ₀ : 0 < δ₀ := mul_pos (by linarith) (by linarith)
    obtain ⟨r₁, hr₁, herr⟩ := exists_quad_err_left hpq hh hg hD_slope hdisc (K := M_k + |U| + 1)
      (by positivity) (half_pos hδ₀)
    have hQ_ge : ∀ t ∈ Ioc p r₁, ∀ s : ℝ, U ≤ s → s ≤ 0 →
        δ₀ / 2 ≤ s ^ 2 - (h t - c') * s + (D t / (t - p)) * g t := fun t ht s hs1 hs2 ↦ by
      have hs_abs : |s| ≤ M_k + |U| + 1 := by
        rw [abs_of_nonpos hs2, abs_of_neg hU0]; linarith
      have he := herr t ht s hs_abs
      have hfac : δ₀ ≤ (s - sM) * (s - sP) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith [(abs_le.mp he).1]
    have hk_cont : ContinuousOn k (Ioc p r₁) :=
      (hzc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr₁.2.le))).div
        (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr ht.1.ne'
    have hex : ∃ r₂ ∈ Ioc p r₁, k r₂ < U := by
      by_contra hge; push Not at hge
      have hatBot : Tendsto k (𝓝[>] p) atBot := tendsto_atBot_nhdsGT_of_deriv_ge_inv hr₁.1
        (div_pos (half_pos hδ₀) (by positivity : 0 < M_k)) hk_cont fun t ht ↦ by
          have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans hr₁.2⟩
          have hk_neg : k t < 0 := div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1)
          have hnum := hQ_ge t (Ioo_subset_Ioc_self ht) (k t) (hge t (Ioo_subset_Ioc_self ht))
            hk_neg.le
          have hk_leM : -k t ≤ M_k := by linarith [hk_lo t ht_oo]
          refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, ?_⟩
          rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr ht.1))
            (mul_pos (neg_pos.mpr hk_neg) (sub_pos.mpr ht.1))]
          have hm1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk_leM (sub_pos.mpr ht.1).le) (half_pos hδ₀).le
          have hm2 := mul_le_mul_of_nonneg_right hnum (mul_pos (by positivity : 0 < M_k)
            (sub_pos.mpr ht.1)).le
          exact hm1.trans hm2
      obtain ⟨t, ht_lt, ht_r₁⟩ := (hatBot.eventually (eventually_lt_atBot U) |>.and
        (Ioc_mem_nhdsGT hr₁.1)).exists
      exact ht_lt.not_ge (hge t ht_r₁)
    obtain ⟨r₂, hr₂, hkr₂⟩ := hex
    have hbar : ∀ t ∈ Ioc p r₂, k t < U := barrier_lt_left
      (hk_cont.mono (Ioc_subset_Ioc_right hr₂.2)) (fun t ht ↦ by
        have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans_lt hr₁.2)⟩
        refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, fun hkt ↦ ?_⟩
        have hk_neg : 0 < -k t :=
          neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
        have hnum := hQ_ge t ⟨ht.1, ht.2.le.trans hr₂.2⟩ (k t) hkt.ge (hkt ▸ hU0.le)
        exact div_pos (by linarith) (mul_pos hk_neg (sub_pos.mpr ht.1))) hkr₂
    exact eventually_of_mem (Ioc_mem_nhdsGT hr₂.1) hbar

private lemma tendsto_quadRootPlus_of_frequently_gt {p q d c' L : ℝ} (hpq : p < q)
    {h D g : ℝ → ℝ} (hh : ContinuousOn h (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hdg : ∀ r ∈ Ioo p q, 0 < D r * g r)
    (hD_slope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d))
    (hdisc : 4 * d * g p ≤ (h p - c') ^ 2)
    (hL_gt : quadRootMinus d (g p) (h p) c' < L) (hL_lt : L < quadRootPlus d (g p) (h p) c')
    (hsP_neg : quadRootPlus d (g p) (h p) c' < 0)
    {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r) (hzp : z p = 0)
    (hfreq : ∀ r₁ ∈ Ioo p q, ∃ r ∈ Ioo p r₁, L < z r / (r - p)) :
    Tendsto (fun r ↦ z r / (r - p)) (𝓝[>] p) (𝓝 (quadRootPlus d (g p) (h p) c')) := by
  let k : ℝ → ℝ := fun r ↦ z r / (r - p)
  let sM := quadRootMinus d (g p) (h p) c'; let sP := quadRootPlus d (g p) (h p) c'
  rw [tendsto_order]
  refine ⟨fun A hA ↦ ?_,
    fun U hU ↦ eventually_lt_of_gt_quadRootPlus hpq hh hg hdg hD_slope hdisc hU hzc hz hzp⟩
  obtain ⟨M_k, hMk1, hk_lo⟩ := flux_div_sub_lower_bound hpq hh hdg hzc hz hzp
  let A' := max A ((L + sP) / 2)
  have hLA' : L < A' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hA'sP : A' < sP := max_lt hA (by linarith)
  have hAA' : A ≤ A' := le_max_left _ _
  let δ₀ := (L - sM) * (sP - A')
  have hδ₀ : 0 < δ₀ := mul_pos (by linarith) (by linarith)
  obtain ⟨r₁, hr₁, herr⟩ := exists_quad_err_left hpq hh hg hD_slope hdisc (K := M_k + |L| + 1)
    (by positivity) (half_pos hδ₀)
  have hQ_le : ∀ t ∈ Ioc p r₁, ∀ s ∈ Icc L A',
      s ^ 2 - (h t - c') * s + (D t / (t - p)) * g t ≤ -(δ₀ / 2) := fun t ht s hs ↦ by
    have hs_abs : |s| ≤ M_k + |L| + 1 := by
      have hs_neg : s < 0 := hs.2.trans_lt (hA'sP.trans hsP_neg)
      rw [abs_of_neg hs_neg, abs_of_neg (hL_lt.trans hsP_neg)]; linarith [hs.1]
    have he := herr t ht s hs_abs
    have hfac : (s - sM) * (s - sP) ≤ -δ₀ := by
      have hid : (s - sM) * (s - sP) = -((s - sM) * (sP - s)) := by ring
      rw [hid]; linarith [mul_le_mul (by linarith [hs.1] : L - sM ≤ s - sM)
        (by linarith [hs.2] : sP - A' ≤ sP - s) (by linarith) (by linarith [hs.1])]
    linarith [(abs_le.mp he).2]
  obtain ⟨r₂, hr₂, hkr₂⟩ := hfreq r₁ hr₁
  have hk_cont : ContinuousOn k (Ioc p r₂) :=
    (hzc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hr₂.2.trans hr₁.2).le))).div
      (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr ht.1.ne'
  have hbar_L : ∀ t ∈ Ioc p r₂, L < k t := barrier_gt_left hk_cont (fun t ht ↦ by
    have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans hr₁.2)⟩
    refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, fun hkt ↦ ?_⟩
    have hk_neg : 0 < -k t := neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
    have hnum := hQ_le t ⟨ht.1, (ht.2.trans hr₂.2).le⟩ (k t) ⟨hkt.ge, hkt.le.trans hLA'.le⟩
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hk_neg (sub_pos.mpr ht.1))) hkr₂
  have hex : ∃ r₃ ∈ Ioc p r₂, A' < k r₃ := by
    by_contra hle; push Not at hle
    have hatTop : Tendsto k (𝓝[>] p) atTop := tendsto_atTop_nhdsGT_of_deriv_le_inv hr₂.1
      (div_pos (half_pos hδ₀) (by positivity : 0 < M_k)) hk_cont fun t ht ↦ by
        have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans hr₁.2)⟩
        have hk_neg : 0 < -k t :=
          neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
        have hnum := hQ_le t ⟨ht.1, (ht.2.trans hr₂.2).le⟩ (k t)
          ⟨(hbar_L t (Ioo_subset_Ioc_self ht)).le, hle t (Ioo_subset_Ioc_self ht)⟩
        have hk_leM : -k t ≤ M_k := by linarith [hk_lo t ht_oo]
        refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, ?_⟩
        rw [show -(δ₀ / 2 / M_k) / (t - p) = (-(δ₀ / 2)) / (M_k * (t - p)) by field_simp,
          div_le_div_iff₀ (mul_pos hk_neg (sub_pos.mpr ht.1))
            (mul_pos (by positivity : 0 < M_k) (sub_pos.mpr ht.1))]
        have hm1 := mul_le_mul_of_nonneg_right hnum
          (mul_pos (by positivity : 0 < M_k) (sub_pos.mpr ht.1)).le
        have hm2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hk_leM (sub_pos.mpr ht.1).le) (half_pos hδ₀).le
        linarith
    obtain ⟨t, ht_pos, ht_pq⟩ := (hatTop.eventually (eventually_gt_atTop 0) |>.and
      (Ioo_mem_nhdsGT hpq)).exists
    exact ht_pos.not_ge (div_neg_of_neg_of_pos (hz t ht_pq).1 (sub_pos.mpr ht_pq.1)).le
  obtain ⟨r₃, hr₃, hkr₃⟩ := hex
  have hbar_A : ∀ t ∈ Ioc p r₃, A' < k t := barrier_gt_left
    (hk_cont.mono (Ioc_subset_Ioc_right hr₃.2)) (fun t ht ↦ by
      have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₃.2.trans_lt (hr₂.2.trans hr₁.2))⟩
      refine ⟨_, hasDerivAt_flux_div_sub hz ht_oo, fun hkt ↦ ?_⟩
      have hk_neg : 0 < -k t :=
        neg_pos.mpr (div_neg_of_neg_of_pos (hz t ht_oo).1 (sub_pos.mpr ht.1))
      have hnum := hQ_le t ⟨ht.1, (ht.2.trans_le hr₃.2).le.trans hr₂.2.le⟩ (k t)
        ⟨hLA'.le.trans hkt.ge, hkt.le⟩
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hk_neg (sub_pos.mpr ht.1))) hkr₃
  exact eventually_of_mem (Ioc_mem_nhdsGT hr₃.1) fun r hr ↦ hAA'.trans_lt (hbar_A r hr)

private lemma tendsto_flux_div_D_of_tendsto_div_sub {p q d L : ℝ} (hpq : p < q) {D z : ℝ → ℝ}
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hd : d ≠ 0)
    (hD_slope : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝 d))
    (hk_lim : Tendsto (fun r ↦ z r / (r - p)) (𝓝[>] p) (𝓝 L)) :
    Tendsto (fun r ↦ z r / D r) (𝓝[>] p) (𝓝 (L / d)) := by
  refine (hk_lim.div hD_slope hd).congr' (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ ?_)
  have hne : r - p ≠ 0 := sub_ne_zero.mpr hr.1.ne'
  have hDne : D r ≠ 0 := (hD_pos r hr).ne'
  simp only [Pi.div_apply]; field_simp

/-! ### 4. Ratio and Barrier Theory for Zero Left Diffusivity Derivative (`d = 0`) -/

private lemma hasDerivAt_D_div_flux {p q : ℝ} {h D D' g : ℝ → ℝ} {c' : ℝ} {z : ℝ → ℝ}
    (hD' : ∀ r ∈ Ioo p q, HasDerivAt D (D' r) r)
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r)
    {r : ℝ} (hr : r ∈ Ioo p q) :
    let v : ℝ → ℝ := fun t ↦ D t / z t
    HasDerivAt v ((g r * v r ^ 2 - (h r - c') * v r + D' r) / z r) r := by
  intro v
  have hne : z r ≠ 0 := (hz r hr).1.ne
  refine ((hD' r hr).div (hz r hr).2 hne).congr_deriv ?_
  dsimp [v]; field_simp [hne]; ring

private lemma eventually_gt_D_div_flux_of_deriv_zero {p q c' L : ℝ} (hpq : p < q)
    {h D g z : ℝ → ℝ} (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0)
    (hd_zero : derivWithin D (Icc p q) p = 0)
    (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ r ∈ Ioo p q, z r < 0 ∧ HasDerivAt z (h r - c' - D r * g r / z r) r)
    (hzp : z p = 0) (hL : L < 0) (hpos : 0 < h p - c' + (-L) * g p) :
    ∀ᶠ r in 𝓝[>] p, L < D r / z r := by
  obtain ⟨-, -, -, hD'_Ioo, hD'_lim⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  rw [hd_zero] at hD'_lim
  let D' := derivWithin D (Icc p q)
  let v : ℝ → ℝ := fun r ↦ D r / z r
  have hP_lim : Tendsto (fun t ↦ g t * L ^ 2 - (h t - c') * L + D' t) (𝓝[>] p)
      (𝓝 (g p * L ^ 2 - (h p - c') * L + 0)) :=
    (((tendsto_nhdsGT_of_continuousOn_Icc hpq hg).mul tendsto_const_nhds).sub
      (((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).sub tendsto_const_nhds).mul
        tendsto_const_nhds)).add hD'_lim
  have hP_pos : 0 < g p * L ^ 2 - (h p - c') * L + 0 := by
    have hid : g p * L ^ 2 - (h p - c') * L + 0 = (-L) * (h p - c' + (-L) * g p) := by ring
    rw [hid]; exact mul_pos (neg_pos.mpr hL) hpos
  have hR_lim : Tendsto (fun t ↦ h t - c' + (-L) * g t) (𝓝[>] p) (𝓝 (h p - c' + (-L) * g p)) :=
    ((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).sub tendsto_const_nhds).add
      (tendsto_const_nhds.mul (tendsto_nhdsGT_of_continuousOn_Icc hpq hg))
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hP_lim.eventually (Ioi_mem_nhds hP_pos)).and (hR_lim.eventually (Ioi_mem_nhds hpos)))
  let r₁ := (p + min q u) / 2
  have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpq hpu]
  have hr₁q : r₁ < q := by dsimp [r₁]; linarith [min_le_left q u, lt_min hpq hpu]
  have hr₁u : r₁ ≤ u := by dsimp [r₁]; linarith [min_le_right q u, lt_min hpq hpu]
  have hex : ∃ r₂ ∈ Ioo p r₁, L < v r₂ := by
    by_contra hle; push Not at hle
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z
      (fun t ↦ h t - c' - D t * g t / z t) hpr₁
      (hzc.mono (Icc_subset_Icc_right hr₁q.le))
      fun t ht ↦ (hz t ⟨ht.1, ht.2.trans hr₁q⟩).2
    have hξ_oo : ξ ∈ Ioo p q := ⟨hξ.1, hξ.2.trans hr₁q⟩
    have hR_ξ : 0 < h ξ - c' + (-L) * g ξ := (hu ⟨hξ.1, hξ.2.le.trans hr₁u⟩).2
    have hv_le : -L ≤ D ξ / (-z ξ) := by
      have h1 : D ξ / z ξ ≤ L := hle ξ hξ
      rw [div_neg]; linarith
    have hmul : (-L) * g ξ ≤ -(D ξ * g ξ / z ξ) := by
      have h1 := mul_le_mul_of_nonneg_right hv_le (hg_pos ξ hξ_oo).le
      have heq : D ξ / (-z ξ) * g ξ = -(D ξ * g ξ / z ξ) := by ring
      linarith
    have hneg_sl : (z r₁ - z p) / (r₁ - p) < 0 := by
      rw [hzp, sub_zero]
      exact div_neg_of_neg_of_pos (hz r₁ ⟨hpr₁, hr₁q⟩).1 (sub_pos.mpr hpr₁)
    linarith
  obtain ⟨r₂, hr₂, hvr₂⟩ := hex
  have hv_cont : ContinuousOn v (Ioc p r₂) :=
    (hD.continuousOn.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right
      (hr₂.2.trans hr₁q).le))).div
      (hzc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hr₂.2.trans hr₁q).le)))
      fun t ht ↦ (hz t ⟨ht.1, ht.2.trans_lt (hr₂.2.trans hr₁q)⟩).1.ne
  have hbar : ∀ t ∈ Ioc p r₂, L < v t := barrier_gt_left hv_cont (fun t ht ↦ by
    have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans hr₁q)⟩
    refine ⟨_, hasDerivAt_D_div_flux hD'_Ioo hz ht_oo, fun hvt ↦ ?_⟩
    have hP_t : 0 < g t * L ^ 2 - (h t - c') * L + D' t :=
      (hu ⟨ht.1, (ht.2.trans hr₂.2).le.trans hr₁u⟩).1
    change (g t * v t ^ 2 - (h t - c') * v t + D' t) / z t < 0
    rw [hvt]
    exact div_neg_of_pos_of_neg hP_t (hz t ht_oo).1) hvr₂
  exact eventually_of_mem (Ioc_mem_nhdsGT hr₂.1) hbar

private lemma tendsto_flux_div_D_gt_threshold_zero {p q c_star c : ℝ} (hpq : p < q)
    {h D g : ℝ → ℝ} (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) (hgp : 0 < g p)
    (hd_zero : derivWithin D (Icc p q) p = 0) (hhp_le : h p ≤ c_star) (hc_gt : c_star < c)
    (hzp_star : singularFlux p q h D g c_star 0 p = 0)
    (hzp : singularFlux p q h D g c 0 p = 0) :
    Tendsto (fun r ↦ singularFlux p q h D g c 0 r / D r) (𝓝[>] p)
      (𝓝 (g p / quadRootMinus 0 (g p) (h p) c)) := by
  have hhc : h p < c := hhp_le.trans_lt hc_gt
  rw [quadRootMinus_eq_sub_of_zero hhc]
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_pos r hr)
  obtain ⟨-, -, hD_slope, hD'_Ioo, hD'_lim⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  rw [hd_zero] at hD_slope hD'_lim
  let D' := derivWithin D (Icc p q)
  let z := singularFlux p q h D g c 0; let z_star := singularFlux p q h D g c_star 0
  have hzs := singularFlux_spec hpq hh hD.continuousOn hg hdg c le_rfl
  have hzss := singularFlux_spec hpq hh hD.continuousOn hg hdg c_star le_rfl
  have hstrict := singularFlux_strict_of_lt_speed_or_right hpq hc_gt.le
    ((hD.continuousOn.mul hg).mono Ioo_subset_Icc_self) (fun r hr ↦ (hdg r hr).le)
    hzss.1 hzss.2.1 hzs.1 hzs.2.1 (by rw [hzss.2.2, hzs.2.2]) (Or.inl hc_gt)
  let v : ℝ → ℝ := fun r ↦ D r / z r
  let v₀ : ℝ := (h p - c) / g p
  have hv₀_neg : v₀ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hhc) hgp
  let η₀ := min ((c - c_star) / (2 * g p)) (-v₀ / 2)
  have hη₀_pos : 0 < η₀ := lt_min (div_pos (sub_pos.mpr hc_gt) (by positivity)) (by linarith)
  let v_top := -η₀
  have hη₀_le : η₀ ≤ -v₀ / 2 := min_le_right _ _
  have hv_top_gt : v₀ < v_top := by dsimp [v_top]; linarith
  have hv_top_neg : v_top < 0 := neg_lt_zero.mpr hη₀_pos
  have hv_freq : ∀ r₁ ∈ Ioo p q, (∀ t ∈ Ioo p r₁, g t < 2 * g p) →
      ∃ r ∈ Ioo p r₁, v r < v_top := fun r₁ hr₁ hg_hi ↦ by
    let u : ℝ → ℝ := fun t ↦ z t - z_star t
    obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope u
      (fun t ↦ (h t - c - D t * g t / z t) - (h t - c_star - D t * g t / z_star t)) hr₁.1
      ((hzs.1.sub hzss.1).mono (Icc_subset_Icc_right hr₁.2.le))
      fun t ht ↦ (hzs.2.1 t ⟨ht.1, ht.2.trans hr₁.2⟩).2.sub
        (hzss.2.1 t ⟨ht.1, ht.2.trans hr₁.2⟩).2
    have hr_oo : r ∈ Ioo p q := ⟨hr.1, hr.2.trans hr₁.2⟩
    have hu_pos : 0 < (u r₁ - u p) / (r₁ - p) := by
      have hup : u p = 0 := by dsimp [u]; linarith
      rw [hup, sub_zero]
      exact div_pos (sub_pos.mpr (hstrict r₁ hr₁)) (sub_pos.mpr hr₁.1)
    have hzs_term : 0 < D r * g r / (-z_star r) :=
      div_pos (hdg r hr_oo) (neg_pos.mpr (hzss.2.1 r hr_oo).1)
    have hrew : (h r - c - D r * g r / z r) - (h r - c_star - D r * g r / z_star r) =
        -(c - c_star) + g r * (-v r) - D r * g r / (-z_star r) := by
      dsimp [v]; field_simp [(hzs.2.1 r hr_oo).1.ne, (hzss.2.1 r hr_oo).1.ne]; ring
    have hgv : c - c_star < g r * (-v r) := by linarith
    have hgr_pos : 0 < g r := hg_pos r hr_oo
    have hvr_lt : (c - c_star) / (2 * g p) < -v r := calc
      (c - c_star) / (2 * g p) < (c - c_star) / g r :=
        div_lt_div_of_pos_left (sub_pos.mpr hc_gt) hgr_pos (hg_hi r hr)
      _ < -v r := (div_lt_iff₀ hgr_pos).mpr (by linarith)
    refine ⟨r, hr, ?_⟩
    have hle : η₀ ≤ (c - c_star) / (2 * g p) := min_le_left _ _
    dsimp [v_top]; linarith
  have hv_lim : Tendsto v (𝓝[>] p) (𝓝 v₀) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · refine eventually_gt_D_div_flux_of_deriv_zero hpq hh hD hg hD_pos hg_pos hDp hd_zero
        hzs.1 hzs.2.1 hzp (ha.trans hv₀_neg) ?_
      have h1 : h p - c = v₀ * g p := by dsimp [v₀]; field_simp [hgp.ne']
      rw [h1]; nlinarith [hgp]
    · let ε := min (b - v₀) ((v_top - v₀) / 2)
      have hε : 0 < ε := lt_min (sub_pos.mpr hb) (half_pos (sub_pos.mpr hv_top_gt))
      let U := v₀ + ε
      have hUv_top : U < v_top := by dsimp [U]; linarith [min_le_right (b - v₀) ((v_top - v₀) / 2)]
      have hUb : U ≤ b := by dsimp [U]; linarith [min_le_left (b - v₀) ((v_top - v₀) / 2)]
      let δ₁ := g p * (-v_top) * ε
      have hδ₁ : 0 < δ₁ := mul_pos (mul_pos hgp (neg_pos.mpr hv_top_neg)) hε
      let K_v := |v₀| + 1
      have hKv : 0 < K_v := by positivity
      let δ := min (g p) (min (δ₁ / (6 * K_v ^ 2)) (min (δ₁ / (6 * K_v)) (δ₁ / 6)))
      have hδ : 0 < δ := lt_min hgp (lt_min (div_pos hδ₁ (by positivity))
        (lt_min (div_pos hδ₁ (by positivity)) (by positivity)))
      have hev := (((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).eventually
          (Metric.ball_mem_nhds (h p) hδ)).and
        ((tendsto_nhdsGT_of_continuousOn_Icc hpq hg).eventually
          (Metric.ball_mem_nhds (g p) hδ))).and
        ((hD'_lim.eventually (Metric.ball_mem_nhds 0 hδ)).and
          (hD_slope.eventually (Iio_mem_nhds one_pos)))
      obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
      let r₁ := (p + min q u) / 2
      have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpq hpu]
      have hr₁q : r₁ < q := by dsimp [r₁]; linarith [min_le_left q u, lt_min hpq hpu]
      have hr₁u : r₁ ≤ u := by dsimp [r₁]; linarith [min_le_right q u, lt_min hpq hpu]
      have hP_le : ∀ t ∈ Ioc p r₁, ∀ s ∈ Icc U v_top,
          g t * s ^ 2 - (h t - c) * s + D' t ≤ -(δ₁ / 2) := fun t ht s hs ↦ by
        obtain ⟨⟨hh_b, hg_b⟩, ⟨hD'_b, _⟩⟩ := hu ⟨ht.1, ht.2.trans hr₁u⟩
        have hh_e : |h t - h p| < δ := by simpa [Real.dist_eq] using hh_b
        have hg_e : |g t - g p| < δ := by simpa [Real.dist_eq] using hg_b
        have hD'_e : |D' t| < δ := by simpa [Real.dist_eq] using hD'_b
        have hs_abs : |s| ≤ K_v := by
          dsimp [K_v, U] at hs ⊢
          rw [abs_of_neg (hs.2.trans_lt hv_top_neg), abs_of_neg hv₀_neg]; linarith [hs.1]
        have hid : g p * s * (s - v₀) = g p * s ^ 2 - (h p - c) * s := by
          dsimp [v₀]; field_simp [hgp.ne']
        have hdiff : g t * s ^ 2 - (h t - c) * s + D' t - g p * s * (s - v₀) =
            (g t - g p) * s ^ 2 + (-(h t - h p) * s + D' t) := by rw [hid]; ring
        have hδ1 : δ ≤ δ₁ / (6 * K_v ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
        have hδ2 : δ ≤ δ₁ / (6 * K_v) :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hδ3 : δ ≤ δ₁ / 6 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have ht1 : |(g t - g p) * s ^ 2| ≤ δ₁ / 6 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
          have hs2 : s ^ 2 ≤ K_v ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
          exact (mul_le_mul hg_e.le hs2 (sq_nonneg s) hδ.le).trans
            (by calc δ * K_v ^ 2 ≤ (δ₁ / (6 * K_v ^ 2)) * K_v ^ 2 :=
                      mul_le_mul_of_nonneg_right hδ1 (by positivity)
                  _ = δ₁ / 6 := by field_simp [hKv.ne'])
        have ht2 : |-(h t - h p) * s| ≤ δ₁ / 6 := by
          rw [abs_mul, abs_neg]
          exact (mul_le_mul hh_e.le hs_abs (abs_nonneg s) hδ.le).trans
            (by calc δ * K_v ≤ (δ₁ / (6 * K_v)) * K_v := mul_le_mul_of_nonneg_right hδ2 hKv.le
                  _ = δ₁ / 6 := by field_simp [hKv.ne'])
        have herr_le : |g t * s ^ 2 - (h t - c) * s + D' t - g p * s * (s - v₀)| ≤ δ₁ / 2 := by
          rw [hdiff]
          linarith [abs_add_le ((g t - g p) * s ^ 2) (-(h t - h p) * s + D' t),
            abs_add_le (-(h t - h p) * s) (D' t)]
        have hfac : g p * s * (s - v₀) ≤ -δ₁ := by
          have hid2 : g p * s * (s - v₀) = -(g p * (-s) * (s - v₀)) := by ring
          rw [hid2]; dsimp [δ₁]
          have h1 : g p * (-v_top) * ε ≤ g p * (-s) * (s - v₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hgp.le)
              (by dsimp [U] at hs; linarith [hs.1]) hε.le
              (mul_nonneg hgp.le (by linarith [hs.2, hv_top_neg]))
          linarith
        linarith [(abs_le.mp herr_le).2]
      have hg_hi : ∀ t ∈ Ioo p r₁, g t < 2 * g p := fun t ht ↦ by
        have hg_b : |g t - g p| < δ := by
          simpa [Real.dist_eq] using (hu ⟨ht.1, ht.2.le.trans hr₁u⟩).1.2
        linarith [(abs_lt.mp hg_b).2, min_le_left (g p)
          (min (δ₁ / (6 * K_v ^ 2)) (min (δ₁ / (6 * K_v)) (δ₁ / 6)))]
      obtain ⟨r₂, hr₂, hvr₂⟩ := hv_freq r₁ ⟨hpr₁, hr₁q⟩ hg_hi
      have hv_cont : ContinuousOn v (Ioc p r₂) :=
        (hD.continuousOn.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right
          (hr₂.2.trans hr₁q).le))).div
          (hzs.1.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hr₂.2.trans hr₁q).le)))
          fun t ht ↦ (hzs.2.1 t ⟨ht.1, ht.2.trans_lt (hr₂.2.trans hr₁q)⟩).1.ne
      have hbar_top : ∀ t ∈ Ioc p r₂, v t < v_top := barrier_lt_left hv_cont (fun t ht ↦ by
        have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans hr₁q)⟩
        refine ⟨_, hasDerivAt_D_div_flux hD'_Ioo hzs.2.1 ht_oo, fun hvt ↦ ?_⟩
        have hP := hP_le t ⟨ht.1, (ht.2.trans hr₂.2).le⟩ (v t) ⟨hUv_top.le.trans hvt.ge, hvt.le⟩
        exact div_pos_of_neg_of_neg (by linarith) (hzs.2.1 t ht_oo).1) hvr₂
      have hex_U : ∃ r₃ ∈ Ioc p r₂, v r₃ < U := by
        by_contra hge; push Not at hge
        have hC_pos : 0 < (δ₁ / 2) * (-v_top) := mul_pos (half_pos hδ₁) (neg_pos.mpr hv_top_neg)
        have hatBot : Tendsto v (𝓝[>] p) atBot := tendsto_atBot_nhdsGT_of_deriv_ge_inv hr₂.1
          hC_pos hv_cont fun t ht ↦ by
            have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₂.2.trans hr₁q)⟩
            have hvt_lt := hbar_top t (Ioo_subset_Ioc_self ht)
            have hP := hP_le t ⟨ht.1, (ht.2.trans hr₂.2).le⟩ (v t)
              ⟨hge t (Ioo_subset_Ioc_self ht), hvt_lt.le⟩
            have hD_lt : D t / (t - p) < 1 := (hu ⟨ht.1, (ht.2.trans hr₂.2).le.trans hr₁u⟩).2.2
            have hD_le : D t ≤ t - p := by
              rw [div_lt_iff₀ (sub_pos.mpr ht.1)] at hD_lt; linarith
            have hz_neg : z t < 0 := (hzs.2.1 t ht_oo).1
            have hz_bnd : -z t * (-v_top) ≤ t - p := by
              have h1 : D t = (-z t) * (-v t) := by dsimp [v]; field_simp [hz_neg.ne]
              have h2 : (-z t) * (-v_top) ≤ (-z t) * (-v t) :=
                mul_le_mul_of_nonneg_left (by linarith) (neg_pos.mpr hz_neg).le
              linarith
            refine ⟨_, hasDerivAt_D_div_flux hD'_Ioo hzs.2.1 ht_oo, ?_⟩
            have h1 : (δ₁ / 2) / (-z t) ≤
                (g t * v t ^ 2 - (h t - c) * v t + D' t) / z t := by
              rw [show (δ₁ / 2) / (-z t) = (-(δ₁ / 2)) / z t by ring]
              exact div_le_div_of_nonpos_of_le hz_neg.le hP
            have h2 : (δ₁ / 2) * (-v_top) / (t - p) ≤ (δ₁ / 2) / (-z t) := by
              rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (neg_pos.mpr hz_neg)]
              have hm := mul_le_mul_of_nonneg_left hz_bnd (half_pos hδ₁).le
              linarith
            exact h2.trans h1
        obtain ⟨t, ht_lt, ht_r₂⟩ := (hatBot.eventually (eventually_lt_atBot U) |>.and
          (Ioc_mem_nhdsGT hr₂.1)).exists
        exact ht_lt.not_ge (hge t ht_r₂)
      obtain ⟨r₃, hr₃, hvr₃⟩ := hex_U
      have hbar_U : ∀ t ∈ Ioc p r₃, v t < U := barrier_lt_left
        (hv_cont.mono (Ioc_subset_Ioc_right hr₃.2)) (fun t ht ↦ by
          have ht_oo : t ∈ Ioo p q := ⟨ht.1, ht.2.trans (hr₃.2.trans_lt (hr₂.2.trans hr₁q))⟩
          refine ⟨_, hasDerivAt_D_div_flux hD'_Ioo hzs.2.1 ht_oo, fun hvt ↦ ?_⟩
          have hP := hP_le t ⟨ht.1, (ht.2.trans_le hr₃.2).le.trans hr₂.2.le⟩ (v t)
            ⟨hvt.ge, hvt.le.trans hUv_top.le⟩
          exact div_pos_of_neg_of_neg (by linarith) (hzs.2.1 t ht_oo).1) hvr₃
      exact eventually_of_mem (Ioc_mem_nhdsGT hr₃.1) fun r hr ↦ (hbar_U r hr).trans_le hUb
  have hinv : Tendsto (fun r ↦ (1 : ℝ) / v r) (𝓝[>] p) (𝓝 (1 / v₀)) :=
    tendsto_const_nhds.div hv_lim hv₀_neg.ne
  rw [show (1 : ℝ) / v₀ = g p / (h p - c) by dsimp [v₀]; field_simp [hgp.ne']] at hinv
  exact hinv.congr' (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r _ ↦ by
    dsimp only [v]; rw [one_div, inv_div])

private lemma tendsto_flux_div_sub_of_threshold_deriv_zero {p q c_star : ℝ} (hpq : p < q)
    {h D g : ℝ → ℝ} (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ r ∈ Ioo p q, 0 < D r * g r)
    (hdg_tend0 : Tendsto (fun r ↦ D r * g r / (r - p)) (𝓝[>] p) (𝓝 0))
    (hc_iff : ∀ c', singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c') (hc_gt : h p < c_star) :
    Tendsto (fun r ↦ singularFlux p q h D g c_star 0 r / (r - p)) (𝓝[>] p)
      (𝓝 (h p - c_star)) := by
  let z := singularFlux p q h D g c_star 0
  have hzs := singularFlux_spec hpq hh hD hg hdg c_star le_rfl
  have hzp : z p = 0 := (hc_iff c_star).mpr le_rfl
  have hdg_nn : ∀ r ∈ Ioo p q, 0 ≤ D r * g r := fun r hr ↦ (hdg r hr).le
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := (h p - c_star - a) / 2; have hε : 0 < ε := half_pos (sub_pos.mpr ha)
    obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      ((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).eventually
        (Ici_mem_nhds (sub_lt_self (h p) hε)))
    let r₁ := min q u; have hpr₁ : p < r₁ := lt_min hpq hpu
    have hmono : StrictMonoOn (fun r ↦ z r - (h p - ε - c_star) * (r - p)) (Icc p r₁) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p r₁)
        ((hzs.1.mono (Icc_subset_Icc_right (min_le_left _ _))).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (f' := fun r ↦ h r - c_star - D r * g r / z r - (h p - ε - c_star))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hlin : HasDerivAt (fun t ↦ (h p - ε - c_star) * (t - p)) (h p - ε - c_star) r := by
            simpa using ((hasDerivAt_id' r).sub_const p).const_mul (h p - ε - c_star)
          exact ((hzs.2.1 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).2.sub hlin).hasDerivWithinAt)
        fun r hr ↦ by
          rw [interior_Icc] at hr
          have hr_oo : r ∈ Ioo p q := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
          have hr_h : h p - ε ≤ h r := hu ⟨hr.1, hr.2.le.trans (min_le_right _ _)⟩
          have hdiv : 0 < -(D r * g r / z r) := by
            rw [← div_neg]; exact div_pos (hdg r hr_oo) (neg_pos.mpr (hzs.2.1 r hr_oo).1)
          linarith
    refine eventually_of_mem (Ioo_mem_nhdsGT hpr₁) fun r hr ↦ ?_
    have hlt := hmono (left_mem_Icc.mpr hpr₁.le) (Ioo_subset_Icc_self hr) hr.1
    simp only [hzp, sub_self, mul_zero] at hlt
    have hdiv : h p - ε - c_star < z r / (r - p) := by rw [lt_div_iff₀ (sub_pos.mpr hr.1)]; linarith
    exact (by dsimp [ε]; linarith : a < h p - ε - c_star).trans hdiv
  · let ε := min ((c_star - h p) / 2) (b - (h p - c_star))
    have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hc_gt)) (sub_pos.mpr hb)
    have hε_le₁ : ε ≤ (c_star - h p) / 2 := min_le_left _ _
    have hε_le₂ : ε ≤ b - (h p - c_star) := min_le_right _ _
    let L := h p - c_star + ε / 2; let M₁ := h p - c_star + ε / 4
    have hL_neg : L < 0 := by dsimp [L]; linarith
    have hM₁_lt_L : M₁ < L := by dsimp [M₁, L]; linarith
    have hM₁_neg : M₁ < 0 := hM₁_lt_L.trans hL_neg
    have hL_lt_b : L < b := by dsimp [L]; linarith
    have hη_pos : 0 < (ε / 16) * (-M₁) := mul_pos (by positivity) (neg_pos.mpr hM₁_neg)
    obtain ⟨u₀, hpu₀, hu₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (((tendsto_nhdsGT_of_continuousOn_Icc hpq hh).eventually (Iio_mem_nhds (by linarith :
        h p < h p + ε / 16))).and (hdg_tend0.eventually (Iio_mem_nhds hη_pos)))
    let u := min q u₀; have hpu : p < u := lt_min hpq hpu₀
    refine eventually_of_mem (Ioo_mem_nhdsGT hpu) fun r hr ↦ lt_of_le_of_lt ?_ hL_lt_b
    by_contra! hL_lt
    let w : ℝ → ℝ := fun φ ↦ M₁ * (φ - p)
    have hw_lt : w r < z r := (mul_lt_mul_of_pos_right hM₁_lt_L (sub_pos.mpr hr.1)).trans
      (by rwa [← lt_div_iff₀ (sub_pos.mpr hr.1)])
    have hr_lt_q : r < q := hr.2.trans_le (min_le_left _ _)
    have hr_Icc : r ∈ Icc p q := ⟨hr.1.le, hr_lt_q.le⟩
    have hcont_c := tendsto_singularFlux_of_tendsto_nhdsLT hpq hh hD hg hdg c_star hr_Icc
    obtain ⟨c', ⟨hc'_gt, hc'_w⟩, hc'_lt⟩ :=
      ((((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] c_star) (𝓝 c_star)).eventually
        (Ioi_mem_nhds (sub_lt_self c_star (by positivity : 0 < ε / 8)))).and
        (hcont_c.eventually (Ioi_mem_nhds hw_lt))).and self_mem_nhdsWithin).exists
    have hzc' := singularFlux_spec hpq hh hD hg hdg c' le_rfl
    have hle := le_of_singularFlux_barrier_right hr.1.le
      (fun φ hφ ↦ hdg_nn φ ⟨hφ.1, hφ.2.trans hr_lt_q⟩)
      (w := w) (w' := fun _ ↦ M₁)
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun φ hφ ↦ mul_neg_of_neg_of_pos hM₁_neg (sub_pos.mpr hφ.1))
      (fun φ _ ↦ (((hasDerivAt_id φ).sub_const p).const_mul M₁).congr_deriv (by ring))
      (fun φ hφ ↦ by
        obtain ⟨hh_lt, hdg_lt⟩ := hu₀ ⟨hφ.1, (hφ.2.trans hr.2).le.trans (min_le_right _ _)⟩
        have hdiv_lt : -(D φ * g φ / w φ) < ε / 16 := by
          rw [show -(D φ * g φ / w φ) = (D φ * g φ / (φ - p)) / (-M₁) by
            dsimp [w]; field_simp [(sub_pos.mpr hφ.1).ne', hM₁_neg.ne],
            div_lt_iff₀ (neg_pos.mpr hM₁_neg)]
          exact hdg_lt
        dsimp only [id] at hc'_gt; dsimp [M₁]; linarith)
      (hzc'.1.mono (Icc_subset_Icc_right hr_lt_q.le))
      (fun φ hφ ↦ hzc'.2.1 φ ⟨hφ.1, hφ.2.trans hr_lt_q⟩) hc'_w.le
    have hzp_ge : 0 ≤ singularFlux p q h D g c' 0 p := by
      have h1 := hle p (left_mem_Icc.mpr hr.1.le)
      simpa [w] using h1
    have hzp_le : singularFlux p q h D g c' 0 p ≤ 0 :=
      singularFlux_nonpos_left hpq hzc'.1 fun φ hφ ↦ (hzc'.2.1 φ hφ).1
    exact hc'_lt.not_ge ((hc_iff c').mp (le_antisymm hzp_le hzp_ge))

/-! ### 5. Main Left-Endpoint Slope Theorems -/

/-- **Supercritical left-endpoint slope (`c_* < c`)**: for `D p = 0`, `0 < g p`, `D, g > 0` on
`(p, q)`, and `c_* < c`, the flux quotient `z r / D r` converges to
`g p / quadRootMinus d (g p) (h p) c` as `r → p⁺` for both `d = D'(p⁺) > 0` and `d = 0`. -/
theorem tendsto_flux_div_diffusivity_left_pos_reaction_of_gt_threshold {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) (hgp : 0 < g p) {c_star c : ℝ}
    (hc_iff : ∀ c', singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c') (hc_gt : c_star < c) :
    let d := derivWithin D (Icc p q) p
    Tendsto (fun r ↦ singularFlux p q h D g c 0 r / D r) (𝓝[>] p)
      (𝓝 (g p / quadRootMinus d (g p) (h p) c)) := by
  intro d
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_pos r hr)
  obtain ⟨hd_nn, -, hD_slope, -, -⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  have hlb := threshold_lower_bound hpq hf hh hD hg hD_pos hg_pos hDp hc_iff
  have hzp_star : singularFlux p q h D g c_star 0 p = 0 := (hc_iff c_star).mpr le_rfl
  have hzp : singularFlux p q h D g c 0 p = 0 := (hc_iff c).mpr hc_gt.le
  rcases hd_nn.eq_or_lt with hd_zero | hd_pos
  · have hd0 : d = 0 := hd_zero.symm
    rw [hd0]
    have hhp_le : h p ≤ c_star := by
      rw [← hd_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hlb; exact hlb
    exact tendsto_flux_div_D_gt_threshold_zero hpq hh hD hg hD_pos hg_pos hDp hgp hd_zero.symm
      hhp_le hc_gt hzp_star hzp
  · have hdg_p : 0 < d * g p := mul_pos hd_pos hgp
    have hdisc_star : 4 * d * g p ≤ (h p - c_star) ^ 2 := by
      have h1 : 2 * Real.sqrt (d * g p) ≤ c_star - h p := by linarith
      nlinarith [Real.sq_sqrt hdg_p.le, Real.sqrt_nonneg (d * g p)]
    have hhp_lt_star : h p < c_star := by linarith [Real.sqrt_pos.mpr hdg_p]
    have hhp_lt : h p < c := hhp_lt_star.trans hc_gt
    have hdisc_lt : 4 * d * g p < (h p - c) ^ 2 := by nlinarith
    let sM := quadRootMinus d (g p) (h p) c; let sP := quadRootPlus d (g p) (h p) c
    let sM_s := quadRootMinus d (g p) (h p) c_star; let sP_s := quadRootPlus d (g p) (h p) c_star
    have hsM_lt : sM < sM_s := by
      dsimp [sM, sM_s]; rw [quadRootMinus_def, quadRootMinus_def]
      have hsq : Real.sqrt ((h p - c_star) ^ 2 - 4 * d * g p) <
          Real.sqrt ((h p - c) ^ 2 - 4 * d * g p) :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr hdisc_star) (by nlinarith)
      linarith
    have hsM_neg : sM < 0 := quadRootMinus_neg (Or.inl hhp_lt)
    have hsP_neg : sP < 0 := quadRootPlus_neg hdisc_lt.le hhp_lt hdg_p
    have hsMs_neg : sM_s < 0 := quadRootMinus_neg (Or.inl hhp_lt_star)
    have hsPs_neg : sP_s < 0 := quadRootPlus_neg hdisc_star hhp_lt_star hdg_p
    have hsM_mul : sM * sP = d * g p := quadRootMinus_mul_quadRootPlus hdisc_lt.le
    have hsMs_mul : sM_s * sP_s = d * g p := quadRootMinus_mul_quadRootPlus hdisc_star
    have hsMs_lt_sP : sM_s < sP := by
      have hle : sM_s ≤ sP_s := quadRootMinus_le_quadRootPlus d (g p) (h p) c_star
      have hlt : sP_s < sP := by nlinarith
      exact hle.trans_lt hlt
    let L := (sM + sM_s) / 2
    have hzs := singularFlux_spec hpq hh hD.continuousOn hg hdg c le_rfl
    have hzss := singularFlux_spec hpq hh hD.continuousOn hg hdg c_star le_rfl
    have hmono := singularFlux_mono_speed hpq.le hc_gt.le (fun r hr ↦ (hdg r hr).le)
      hzss.1 hzss.2.1 hzs.1 hzs.2.1 (by rw [hzss.2.2, hzs.2.2])
    have hev_star := eventually_gt_of_lt_quadRootMinus hpq hh hg hdg hD_slope hdisc_star
      (by dsimp [L]; linarith : L < sM_s) hzss.1 hzss.2.1 hzp_star
    have hfreq : ∀ r₁ ∈ Ioo p q, ∃ r ∈ Ioo p r₁, L < singularFlux p q h D g c 0 r / (r - p) := by
      intro r₁ hr₁
      obtain ⟨r, hr_gt, hr_mem⟩ := (hev_star.and (Ioo_mem_nhdsGT hr₁.1)).exists
      refine ⟨r, hr_mem, hr_gt.trans_le ?_⟩
      exact div_le_div_of_nonneg_right
        (hmono r ⟨hr_mem.1.le, (hr_mem.2.trans hr₁.2).le⟩) (sub_nonneg.mpr hr_mem.1.le)
    have hk_lim := tendsto_quadRootPlus_of_frequently_gt hpq hh hg hdg hD_slope hdisc_lt.le
      (by dsimp [L]; linarith) (by dsimp [L]; linarith) hsP_neg hzs.1 hzs.2.1 hzp hfreq
    have hlim := tendsto_flux_div_D_of_tendsto_div_sub hpq hD_pos hd_pos.ne' hD_slope hk_lim
    have heq : sP / d = g p / sM := by
      rw [div_eq_div_iff hd_pos.ne' hsM_neg.ne, mul_comm, hsM_mul, mul_comm]
    rwa [show quadRootPlus d (g p) (h p) c / d = g p / quadRootMinus d (g p) (h p) c from heq]
      at hlim

/-- **Critical left-endpoint slope (`c = c_*`) with `0 < D'(p⁺)`**: the flux quotient
`z_* r / D r` converges to `g p / quadRootPlus d (g p) (h p) c_*` as `r → p⁺`. -/
theorem tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_pos {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) (hgp : 0 < g p)
    (hd_pos : 0 < derivWithin D (Icc p q) p) {c_star : ℝ}
    (hc_iff : ∀ c', singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c') :
    let d := derivWithin D (Icc p q) p
    Tendsto (fun r ↦ singularFlux p q h D g c_star 0 r / D r) (𝓝[>] p)
      (𝓝 (g p / quadRootPlus d (g p) (h p) c_star)) := by
  intro d
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_pos r hr)
  have hdg_nn : ∀ r ∈ Ioo p q, 0 ≤ D r * g r := fun r hr ↦ (hdg r hr).le
  obtain ⟨-, -, hD_slope, -, -⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  have hlb := threshold_lower_bound hpq hf hh hD hg hD_pos hg_pos hDp hc_iff
  have hdg_p : 0 < d * g p := mul_pos hd_pos hgp
  have hdisc : 4 * d * g p ≤ (h p - c_star) ^ 2 := by
    have h1 : 2 * Real.sqrt (d * g p) ≤ c_star - h p := by linarith
    nlinarith [Real.sq_sqrt hdg_p.le, Real.sqrt_nonneg (d * g p)]
  have hhp_lt : h p < c_star := by linarith [Real.sqrt_pos.mpr hdg_p]
  let sM := quadRootMinus d (g p) (h p) c_star; let sP := quadRootPlus d (g p) (h p) c_star
  have hsP_neg : sP < 0 := quadRootPlus_neg hdisc hhp_lt hdg_p
  have hs_mul : sM * sP = d * g p := quadRootMinus_mul_quadRootPlus hdisc
  let z := singularFlux p q h D g c_star 0
  have hzs := singularFlux_spec hpq hh hD.continuousOn hg hdg c_star le_rfl
  have hzp : z p = 0 := (hc_iff c_star).mpr le_rfl
  have hk_lim : Tendsto (fun r ↦ z r / (r - p)) (𝓝[>] p) (𝓝 sM) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦
      eventually_gt_of_lt_quadRootMinus hpq hh hg hdg hD_slope hdisc ha hzs.1 hzs.2.1 hzp,
      fun b hb ↦ ?_⟩
    rcases (quadRootMinus_le_quadRootPlus d (g p) (h p) c_star).eq_or_lt with hEq | hsMP
    · have hb' : quadRootPlus d (g p) (h p) c_star < b := hEq ▸ hb
      exact eventually_lt_of_gt_quadRootPlus hpq hh hg hdg hD_slope hdisc hb' hzs.1 hzs.2.1 hzp
    · by_contra hnot
      let L := min ((sM + b) / 2) ((sM + sP) / 2)
      have hsM_L : sM < L := lt_min (by linarith) (by linarith)
      have hL_sP : L < sP := (min_le_right _ _).trans_lt (by linarith)
      have hL_b : L < b := (min_le_left _ _).trans_lt (by linarith)
      have hfreq : ∀ r₁ ∈ Ioo p q, ∃ r ∈ Ioo p r₁, L < z r / (r - p) := fun r₁ hr₁ ↦ by
        by_contra hall; push Not at hall
        exact hnot (eventually_of_mem (Ioo_mem_nhdsGT hr₁.1) fun r hr ↦ (hall r hr).trans_lt hL_b)
      have hk_sP := tendsto_quadRootPlus_of_frequently_gt hpq hh hg hdg hD_slope hdisc hsM_L hL_sP
        hsP_neg hzs.1 hzs.2.1 hzp hfreq
      let M₁ := (sM + sP) / 2
      have hM₁_gt : sM < M₁ := by dsimp [M₁]; linarith
      have hM₁_lt : M₁ < sP := by dsimp [M₁]; linarith
      have hM₁_neg : M₁ < 0 := hM₁_lt.trans hsP_neg
      let δ := (M₁ - sM) * (sP - M₁)
      have hδ : 0 < δ := mul_pos (by linarith) (by linarith)
      obtain ⟨r₁, hr₁, herr⟩ := exists_quad_err_left hpq hh hg hD_slope hdisc (K := |M₁| + 1)
        (by positivity) (half_pos hδ)
      obtain ⟨r₀, hr₀_gt, hr₀_mem⟩ := ((hk_sP.eventually (Ioi_mem_nhds hM₁_lt)).and
        (Ioo_mem_nhdsGT hr₁.1)).exists
      let w : ℝ → ℝ := fun φ ↦ M₁ * (φ - p)
      have hw_lt : w r₀ < z r₀ := by
        dsimp [w]; rwa [← lt_div_iff₀ (sub_pos.mpr hr₀_mem.1)]
      have hr₀_q : r₀ < q := hr₀_mem.2.trans hr₁.2
      have hcont_c := tendsto_singularFlux_of_tendsto_nhdsLT hpq hh hD.continuousOn hg hdg c_star
        ⟨hr₀_mem.1.le, hr₀_q.le⟩
      have hgap : 0 < δ / (2 * (-M₁)) := div_pos hδ (by linarith)
      obtain ⟨c', ⟨hc'_gt, hc'_w⟩, hc'_lt⟩ :=
        ((((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] c_star)
          (𝓝 c_star)).eventually (Ioi_mem_nhds (sub_lt_self c_star hgap))).and
          (hcont_c.eventually (Ioi_mem_nhds hw_lt))).and self_mem_nhdsWithin).exists
      have hzc' := singularFlux_spec hpq hh hD.continuousOn hg hdg c' le_rfl
      have hle := le_of_singularFlux_barrier_right hr₀_mem.1.le
        (fun φ hφ ↦ hdg_nn φ ⟨hφ.1, hφ.2.trans hr₀_q⟩)
        (w := w) (w' := fun _ ↦ M₁)
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (fun φ hφ ↦ mul_neg_of_neg_of_pos hM₁_neg (sub_pos.mpr hφ.1))
        (fun φ _ ↦ (((hasDerivAt_id φ).sub_const p).const_mul M₁).congr_deriv (by ring))
        (fun φ hφ ↦ by
          have he := herr φ ⟨hφ.1, (hφ.2.trans hr₀_mem.2).le⟩ M₁ (by linarith)
          have hfac : (M₁ - sM) * (M₁ - sP) = -δ := by dsimp [δ]; ring
          have hQ : M₁ ^ 2 - (h φ - c_star) * M₁ + (D φ / (φ - p)) * g φ ≤ -(δ / 2) := by
            linarith [(abs_le.mp he).2, hfac]
          have hc_term : (c' - c_star) * M₁ < δ / 2 := by
            dsimp only [id] at hc'_gt
            have h1 : c_star - c' < δ / (2 * (-M₁)) := by linarith
            rw [lt_div_iff₀ (by linarith : 0 < 2 * (-M₁))] at h1; linarith
          have hQ' : M₁ ^ 2 - (h φ - c') * M₁ + (D φ / (φ - p)) * g φ ≤ 0 := by linarith
          have hdiv : 0 ≤ (M₁ ^ 2 - (h φ - c') * M₁ + (D φ / (φ - p)) * g φ) / M₁ :=
            div_nonneg_of_nonpos hQ' hM₁_neg.le
          have hid : M₁ - (h φ - c' - D φ * g φ / w φ) =
              (M₁ ^ 2 - (h φ - c') * M₁ + (D φ / (φ - p)) * g φ) / M₁ := by
            dsimp [w]; field_simp [(sub_pos.mpr hφ.1).ne', hM₁_neg.ne]; ring
          linarith)
        (hzc'.1.mono (Icc_subset_Icc_right hr₀_q.le))
        (fun φ hφ ↦ hzc'.2.1 φ ⟨hφ.1, hφ.2.trans hr₀_q⟩) hc'_w.le
      have hzp_ge : 0 ≤ singularFlux p q h D g c' 0 p := by
        have h1 := hle p (left_mem_Icc.mpr hr₀_mem.1.le); simpa [w] using h1
      have hzp_le : singularFlux p q h D g c' 0 p ≤ 0 :=
        singularFlux_nonpos_left hpq hzc'.1 fun φ hφ ↦ (hzc'.2.1 φ hφ).1
      exact hc'_lt.not_ge ((hc_iff c').mp (le_antisymm hzp_le hzp_ge))
  have hlim := tendsto_flux_div_D_of_tendsto_div_sub hpq hD_pos hd_pos.ne' hD_slope hk_lim
  have heq : sM / d = g p / sP := by
    rw [div_eq_div_iff hd_pos.ne' hsP_neg.ne, hs_mul, mul_comm]
  rwa [show sM / d = g p / quadRootPlus d (g p) (h p) c_star from heq] at hlim

/-- **Critical left-endpoint slope (`c = c_*`) with `D'(p⁺) = 0`**: the flux quotient
`z_* r / D r` diverges to `-∞` as `r → p⁺`. -/
theorem tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_zero {p q : ℝ}
    (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hg_pos : ∀ r ∈ Ioo p q, 0 < g r) (hDp : D p = 0) (hgp : 0 < g p)
    (hd_zero : derivWithin D (Icc p q) p = 0) {c_star : ℝ}
    (hc_iff : ∀ c', singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c') :
    Tendsto (fun r ↦ singularFlux p q h D g c_star 0 r / D r) (𝓝[>] p) atBot := by
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_pos r hr)
  obtain ⟨-, -, hD_slope, -, -⟩ := contDiffOn_left_deriv_data hpq hD hD_pos hDp
  rw [hd_zero] at hD_slope
  have hlb := threshold_lower_bound hpq hf hh hD hg hD_pos hg_pos hDp hc_iff
  rw [hd_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hlb
  let z := singularFlux p q h D g c_star 0
  have hzs := singularFlux_spec hpq hh hD.continuousOn hg hdg c_star le_rfl
  have hzp : z p = 0 := (hc_iff c_star).mpr le_rfl
  rcases hlb.eq_or_lt with hEq | hlt
  · rw [tendsto_atBot]; intro M
    let M' := max (-M) 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hev := eventually_gt_D_div_flux_of_deriv_zero hpq hh hD hg hD_pos hg_pos hDp hd_zero
      hzs.1 hzs.2.1 hzp (L := -(1 / M')) (neg_lt_zero.mpr (by positivity))
      (by rw [hEq, sub_self, zero_add, neg_neg]; positivity)
    filter_upwards [hev, Ioo_mem_nhdsGT hpq] with r hr_gt hr_oo
    have hDr : 0 < D r := hD_pos r hr_oo
    have hzr : z r < 0 := (hzs.2.1 r hr_oo).1
    have h1 : D r / (-z r) < 1 / M' := by rw [div_neg]; linarith
    have h2 : M' * D r < -z r := by
      rw [div_lt_div_iff₀ (neg_pos.mpr hzr) hM'_pos] at h1; linarith
    have h3 : z r / D r < -M' := by rw [div_lt_iff₀ hDr]; linarith
    linarith [le_max_left (-M) 1]
  · have hdg_tend0 : Tendsto (fun r ↦ D r * g r / (r - p)) (𝓝[>] p) (𝓝 0) := by
      simpa only [zero_mul, mul_div_right_comm] using
        hD_slope.mul (tendsto_nhdsGT_of_continuousOn_Icc hpq hg)
    have hk_lim := tendsto_flux_div_sub_of_threshold_deriv_zero hpq hh hD.continuousOn hg hdg
      hdg_tend0 hc_iff hlt
    have hD_slope_pos : Tendsto (fun r ↦ D r / (r - p)) (𝓝[>] p) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hD_slope, eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦
        div_pos (hD_pos r hr) (sub_pos.mpr hr.1)⟩
    have hbot := hk_lim.neg_mul_atTop (sub_neg.mpr hlt)
      (tendsto_inv_nhdsGT_zero.comp hD_slope_pos)
    refine hbot.congr' (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ ?_)
    have hne : r - p ≠ 0 := sub_ne_zero.mpr hr.1.ne'
    have hDne : D r ≠ 0 := (hD_pos r hr).ne'
    dsimp only [Function.comp_def]; field_simp

end ThresholdSlope

end ODE

end
