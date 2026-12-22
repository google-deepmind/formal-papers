/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Threshold Speed, Speed Bounds, and Boundary Slope Asymptotics for Singular Flux ODEs

Threshold theory for the singular first-order traveling-wave reduction

`z'(φ) = h(φ) - c - (D(φ) g(φ)) / z(φ)`, `z(φ) < 0` on `(p, q)`,

on a compact interval `[p, q]` (`p < q`) with `h, D, g ∈ C⁰[p, q]`, `D g > 0` on `(p, q)`,
`(D g)(p) = 0`, and `Real.upperRightDini (fun r ↦ D r * g r) p < ⊤`:

* `ODE.mul_eq_zero_of_singularFlux_left_zero`: if `z p = 0`, then `(D * g) p = 0`.
* `ODE.singularFlux_lower_bound_of_left_zero`: `[BCM1]` lower bound `diffQuot f p ≤ c` and
  `h p + 2 * Real.sqrt κ ≤ c` for every `κ ≤ lowerRightDini (D * g) p`.
* `ODE.singularFlux_left_zero_of_mp_bound`: `[Marcelli-Papalini]` integral mean-value upper
  speed sufficiency ensuring `z p = 0`.
* `ODE.exists_singularFlux_threshold`: existence and sharp characterization of the critical
  threshold speed `c_*`, upper/lower bounds, and shooting interval `[β_val, 0]` for `c > c_*`.
* `ODE.tendsto_singularFlux_div_left_of_threshold`: `[BCM1, Cor 9.4]` critical boundary slope
  asymptotics `z φ / (φ - p) → h p - c_*` as `φ → p⁺`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set Topology

noncomputable section

namespace ODE

section Threshold

private lemma compact_abs_bound {F : ℝ → ℝ} {p q : ℝ} (hF : ContinuousOn F (Icc p q)) :
    ∃ M ≥ 1, ∀ φ ∈ Icc p q, |F φ| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hF.abs
  refine ⟨max C 1, le_max_right C 1, fun φ hφ ↦ (hC ⟨φ, hφ, rfl⟩).trans (le_max_left C 1)⟩

private lemma nonneg_Icc_of_Ioo {p q : ℝ} (hpq : p < q) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc p q)) (hnn : ∀ s ∈ Ioo p q, 0 ≤ f s) :
    ∀ φ ∈ Icc p q, 0 ≤ f φ := fun φ hφ ↦ by
  have hne : (𝓝[Ioo p q] φ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hφ)
  exact ge_of_tendsto ((hf φ hφ).mono_left (nhdsWithin_mono φ Ioo_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun s hs ↦ hnn s hs)

private lemma singularFlux_nonpos_Icc {p q : ℝ} (hpq : p < q) {z : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc p q)) (hz : ∀ φ ∈ Ioo p q, z φ < 0) :
    ∀ φ ∈ Icc p q, z φ ≤ 0 := fun φ hφ ↦
  neg_nonneg.mp (nonneg_Icc_of_Ioo hpq hzc.neg (fun s hs ↦ neg_nonneg.mpr (hz s hs).le) φ hφ)

private lemma singularFlux_neg_ab_of_le {p q : ℝ} {z_top : ℝ → ℝ}
    (hzc : ContinuousOn z_top (Icc p q)) (hz_neg : ∀ φ ∈ Ioo p q, z_top φ < 0)
    {zN : ℕ → ℝ → ℝ} (hz_le : ∀ n, ∀ φ ∈ Icc p q, zN n φ ≤ z_top φ)
    (a b : ℝ) (hpa : p < a) (hab : a ≤ b) (hbq : b < q) :
    ∃ δ > 0, ∀ n, ∀ φ ∈ Icc a b, zN n φ ≤ -δ := by
  have hIcc_sub : Icc a b ⊆ Ioo p q := fun φ hφ ↦ ⟨hpa.trans_le hφ.1, hφ.2.trans_lt hbq⟩
  obtain ⟨φ_m, hφ_m_mem, hφ_m_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hzc.mono (hIcc_sub.trans Ioo_subset_Icc_self))
  exact ⟨-z_top φ_m, neg_pos.mpr (hz_neg φ_m (hIcc_sub hφ_m_mem)), fun n φ hφ ↦ by
    have h1 := hz_le n φ (Ioo_subset_Icc_self (hIcc_sub hφ))
    have h2 : z_top φ ≤ z_top φ_m := hφ_m_max hφ; linarith⟩

private lemma singularFlux_limit_of_anti {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    {c_seq ℓ_seq : ℕ → ℝ} {c_lim ℓ_lim : ℝ}
    (hc_anti : Antitone c_seq) (hℓ_anti : Antitone ℓ_seq) (hℓ_le : ∀ n, ℓ_seq n ≤ 0)
    (hc_tend : Tendsto c_seq atTop (𝓝 c_lim)) (hℓ_tend : Tendsto ℓ_seq atTop (𝓝 ℓ_lim))
    (hc_ge : ∀ n, c_lim ≤ c_seq n) (hℓ_ge : ∀ n, ℓ_lim ≤ ℓ_seq n) (hℓ_lim_le : ℓ_lim ≤ 0)
    (hz_p0 : ∀ n, singularFlux p q h D g (c_seq n) (ℓ_seq n) p = 0) :
    singularFlux p q h D g c_lim ℓ_lim p = 0 := by
  have hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ := fun φ hφ ↦ (hdg φ hφ).le
  let z_tgt := singularFlux p q h D g c_lim ℓ_lim
  have hzt := singularFlux_spec hpq hh hD hg hdg c_lim hℓ_lim_le
  let zN : ℕ → ℝ → ℝ := fun n ↦ singularFlux p q h D g (c_seq n) (ℓ_seq n)
  have hzN := fun n ↦ singularFlux_spec hpq hh hD hg hdg (c_seq n) (hℓ_le n)
  have hzN_q : ∀ n, zN n q = ℓ_seq n := fun n ↦ (hzN n).2.2
  have hz_anti : ∀ {m n : ℕ}, m ≤ n → ∀ φ ∈ Icc p q, zN n φ ≤ zN m φ := fun {m n} hmn ↦
    singularFlux_mono_speed hpq.le (hc_anti hmn) hdg_nn (hzN n).1 (hzN n).2.1
      (hzN m).1 (hzN m).2.1 (by rw [hzN_q n, hzN_q m]; exact hℓ_anti hmn)
  have hzt_q : z_tgt q = ℓ_lim := hzt.2.2
  have hzt_le : ∀ n : ℕ, ∀ φ ∈ Icc p q, z_tgt φ ≤ zN n φ := fun n ↦
    singularFlux_mono_speed hpq.le (hc_ge n) hdg_nn hzt.1 hzt.2.1 (hzN n).1 (hzN n).2.1
      (by rw [hzt_q, hzN_q n]; exact hℓ_ge n)
  let z_lim : ℝ → ℝ := fun φ ↦ ⨅ n : ℕ, zN n φ
  have hz_tend : ∀ φ ∈ Icc p q, Tendsto (fun n ↦ zN n φ) atTop (𝓝 (z_lim φ)) := fun φ hφ ↦
    tendsto_atTop_ciInf (fun m n hmn ↦ hz_anti hmn φ hφ)
      ⟨z_tgt φ, by rintro _ ⟨n, rfl⟩; exact hzt_le n φ hφ⟩
  obtain ⟨B0, _, hB0⟩ := compact_abs_bound hzt.1
  obtain ⟨hlim_cont, hlim_sol⟩ := singularFlux_of_tendsto hpq hh hD hg hc_tend
    (fun n ↦ ⟨(hzN n).1, (hzN n).2.1⟩) hz_tend
    ⟨B0, fun n φ hφ ↦ by linarith [(abs_le.mp (hB0 φ hφ)).1, hzt_le n φ hφ]⟩
    (singularFlux_neg_ab_of_le (hzN 0).1 (fun φ hφ ↦ ((hzN 0).2.1 φ hφ).1)
      fun n ↦ hz_anti (Nat.zero_le n))
  have heq := eqOn_of_singularFlux_right_eq hpq.le hdg_nn hlim_cont hlim_sol hzt.1 hzt.2.1
    ((tendsto_nhds_unique (hz_tend q (right_mem_Icc.mpr hpq.le))
      (by simpa only [hzN_q] using hℓ_tend)).trans hzt_q.symm)
  have hzN_p0 : ∀ n, zN n p = 0 := hz_p0
  exact (heq (left_mem_Icc.mpr hpq.le)).symm.trans (tendsto_nhds_unique
    (hz_tend p (left_mem_Icc.mpr hpq.le)) (by simpa only [hzN_p0] using tendsto_const_nhds))

/-- **Left-endpoint product vanishing**: if a solution `z < 0` on `(p, q)` satisfies `z p = 0`,
then `(D * g) p = 0`. -/
theorem mul_eq_zero_of_singularFlux_left_zero {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    {c : ℝ} {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hzp : z p = 0) : D p * g p = 0 := by
  have hdg_nn := nonneg_Icc_of_Ioo hpq (hD.mul hg)
    (fun φ hφ ↦ (hdg φ hφ).le) p (left_mem_Icc.mpr hpq.le)
  by_contra hne
  have hpos : 0 < D p * g p := lt_of_le_of_ne hdg_nn (Ne.symm hne)
  let m₀ := (D p * g p) / 2; have hm₀_pos : 0 < m₀ := half_pos hpos
  obtain ⟨M_h, _, hMh⟩ := compact_abs_bound (hh.sub (continuousOn_const (c := c)))
  have hdg_ev : ∀ᶠ φ in 𝓝[Icc p q] p, m₀ ≤ D φ * g φ :=
    ((hD.mul hg) p (left_mem_Icc.mpr hpq.le)).eventually
      (Ici_mem_nhds (show m₀ < (D * g) p from by dsimp [m₀]; linarith))
  have hz_ev : ∀ᶠ φ in 𝓝[Icc p q] p, -z φ ≤ m₀ / (M_h + 1) :=
    (hzc p (left_mem_Icc.mpr hpq.le)).neg.eventually
      (Iic_mem_nhds (show -z p < m₀ / (M_h + 1) from by rw [hzp, neg_zero]; positivity))
  obtain ⟨u, hpu, hu⟩ := (nhdsGT_basis p).eventually_iff.mp
    ((nhdsWithin_Ioo_eq_nhdsGT hpq ▸ nhdsWithin_mono p Ioo_subset_Icc_self) (hdg_ev.and hz_ev))
  let r₁ := min q u; have hpr₁ : p < r₁ := lt_min hpq hpu
  have hmono : StrictMonoOn z (Icc p r₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p r₁)
      (hzc.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (f' := fun φ ↦ h φ - c - D φ * g φ / z φ)
      (fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        exact (hz φ ⟨hφ.1, hφ.2.trans_le (min_le_left _ _)⟩).2.hasDerivWithinAt)
      fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        have hφ_Ioo : φ ∈ Ioo p q := ⟨hφ.1, hφ.2.trans_le (min_le_left _ _)⟩
        obtain ⟨hdg_ge, hz_le⟩ := hu ⟨hφ.1, hφ.2.trans_le (min_le_right _ _)⟩
        have hdiv_ge : M_h + 1 ≤ D φ * g φ / (-z φ) := by
          rw [le_div_iff₀ (neg_pos.mpr (hz φ hφ_Ioo).1)]
          exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans (by
            rw [mul_div_cancel₀ _ (by positivity : M_h + 1 ≠ 0)]; exact hdg_ge)
        have hcs : -M_h ≤ h φ - c := (abs_le.mp (hMh φ (Ioo_subset_Icc_self hφ_Ioo))).1
        have heq_neg : -(D φ * g φ / z φ) = D φ * g φ / (-z φ) := by rw [← div_neg]
        linarith
  have hlt := hmono (left_mem_Icc.mpr hpr₁.le) ⟨by linarith, by linarith⟩
    (by linarith : p < (p + r₁) / 2)
  linarith [(hz ((p + r₁) / 2) ⟨by linarith, by linarith [min_le_left q u]⟩).1]

/-- **`[BCM1]` speed lower bound**: if `z` solves on `[p, q]` with `z p = 0`, `z q ≤ 0`, and
`f' = h` on `[p, q]`, then `diffQuot f p φ < c` on `(p, q]` (so `≤ c`), and for every `κ : ℝ`
with `(κ : EReal) ≤ Real.lowerRightDini (fun r ↦ D r * g r) p`, `h p + 2 * Real.sqrt κ ≤ c`. -/
theorem singularFlux_lower_bound_of_left_zero {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    {c : ℝ} {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hzp : z p = 0) (hzq : z q ≤ 0) :
    (∀ φ ∈ Ioc p q, diffQuot f p φ ≤ c) ∧ (∀ φ ∈ Ioo p q, diffQuot f p φ < c) ∧
      ∀ κ : ℝ, (κ : EReal) ≤ Real.lowerRightDini (fun r ↦ D r * g r) p →
        h p + 2 * Real.sqrt κ ≤ c := by
  have hf_cont : ContinuousOn f (Icc p q) := fun φ hφ ↦ (hf φ hφ).continuousWithinAt
  have hdq_lt : ∀ φ ∈ Ioc p q, diffQuot f p φ < c := by
    let u : ℝ → ℝ := fun φ ↦ z φ - (f φ - f p - c * (φ - p))
    have hu_mono : StrictMonoOn u (Icc p q) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p q) (hzc.sub ((hf_cont.sub
        continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))))
        (f' := fun φ ↦ -(D φ * g φ / z φ))
        (fun φ hφ ↦ by
          rw [interior_Icc] at hφ
          have hlin : HasDerivAt (fun s ↦ f s - f p - c * (s - p)) (h φ - c) φ :=
            ((((hf φ (Ioo_subset_Icc_self hφ)).hasDerivAt (Icc_mem_nhds hφ.1 hφ.2)).sub_const
              (f p)).sub (((hasDerivAt_id' φ).sub_const p).const_mul c)).congr_deriv (by ring)
          exact (((hz φ hφ).2.sub hlin).congr_deriv (by ring)).hasDerivWithinAt)
        fun φ hφ ↦ by
          rw [interior_Icc] at hφ; rw [← div_neg]
          exact div_pos (hdg φ hφ) (neg_pos.mpr (hz φ hφ).1)
    intro φ hφ
    have h0_lt := hu_mono (left_mem_Icc.mpr hpq.le) (Ioc_subset_Icc_self hφ) hφ.1
    have hzφ_le : z φ ≤ 0 :=
      hφ.2.eq_or_lt.elim (fun heq ↦ heq ▸ hzq) fun hlt ↦ (hz φ ⟨hφ.1, hlt⟩).1.le
    rw [diffQuot_def, div_lt_iff₀ (sub_pos.mpr hφ.1)]; dsimp [u] at h0_lt; linarith [hzp]
  refine ⟨fun φ hφ ↦ (hdq_lt φ hφ).le, fun φ hφ ↦ hdq_lt φ (Ioo_subset_Ioc_self hφ), fun κ hκ ↦ ?_⟩
  rcases le_or_gt κ 0 with hκ_le | hκ_pos
  · have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hf p (left_mem_Icc.mpr hpq.le)).mono Ioo_subset_Icc_self)
    rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun (h : p ∈ Ioo p q) ↦ lt_irrefl p h.1),
      nhdsWithin_Ioo_eq_nhdsGT hpq] at hslope
    have hhp_le := le_of_tendsto (hslope.congr fun φ ↦ (diffQuot_eq_slope f p φ).symm)
      (by filter_upwards [Ioo_mem_nhdsGT hpq] with φ hφ
          exact (hdq_lt φ (Ioo_subset_Ioc_self hφ)).le)
    rwa [Real.sqrt_eq_zero_of_nonpos hκ_le, mul_zero, add_zero]
  · by_contra! hlt
    have hdgp := mul_eq_zero_of_singularFlux_left_zero hpq hh hD hg hdg hzc hz hzp
    let gap := (h p + 2 * Real.sqrt κ - c) / 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_const.continuousAt.mul Real.continuous_sqrt.continuousAt :
        ContinuousAt (fun t : ℝ ↦ 2 * Real.sqrt t) κ).eventually
        (Metric.ball_mem_nhds (2 * Real.sqrt κ) (half_pos (sub_pos.mpr hlt))))
    let κ' := κ - min (κ / 2) (δ / 2)
    have hκ'_pos : 0 < κ' := by dsimp [κ']; linarith [min_le_left (κ / 2) (δ / 2)]
    have hκ'_lt : κ' < κ := by dsimp [κ']; linarith [lt_min (half_pos hκ_pos) (half_pos hδ_pos)]
    have hκ'_gap : |2 * Real.sqrt κ' - 2 * Real.sqrt κ| < gap := by
      have hdist : dist κ' κ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hκ'_lt)]
        dsimp [κ']; linarith [min_le_right (κ / 2) (δ / 2)]
      dsimp [gap]; simpa only [Real.dist_eq, Pi.mul_apply] using hδ (y := κ') hdist
    let ε := (h p + 2 * Real.sqrt κ' - c) / 2
    have hε_pos : 0 < ε := by have := (abs_lt.mp hκ'_gap).1; dsimp [ε, gap] at *; linarith
    let η := h p - ε - c + 2 * Real.sqrt κ'; have hη_eq : η = ε := by dsimp [η, ε]; ring
    have hdini_lt : (κ' : EReal) < Real.lowerRightDini (fun r ↦ D r * g r) p :=
      (EReal.coe_lt_coe_iff.mpr hκ'_lt).trans_le hκ
    rw [lowerRightDini_eq_liminf_diffQuot] at hdini_lt
    have hev_dg := (Filter.eventually_lt_of_lt_liminf hdini_lt (by isBoundedDefault)).mono
      fun _ hr ↦ EReal.coe_lt_coe_iff.mp hr
    have hev_h : ∀ᶠ r in 𝓝[>] p, h p - ε ≤ h r := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hpq]
      exact ((hh p (left_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_mono p Ioo_subset_Icc_self)).eventually
        (Ici_mem_nhds (sub_lt_self (h p) hε_pos))
    obtain ⟨u, hpu, hu⟩ := (nhdsGT_basis p).eventually_iff.mp (hev_dg.and hev_h)
    let r₁ := (p + min q u) / 2; have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpq hpu]
    have hr₁q : r₁ < q := by dsimp [r₁]; linarith [min_le_left q u, lt_min hpq hpu]
    have hr₁u : r₁ < u := by dsimp [r₁]; linarith [min_le_right q u, lt_min hpq hpu]
    obtain ⟨M_h, _, hMh⟩ := compact_abs_bound (hh.sub (continuousOn_const (c := c)))
    have hmono_zMh : MonotoneOn (fun r ↦ z r + M_h * r) (Icc p q) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
        (hzc.add (continuousOn_const.mul continuousOn_id))
        (f' := fun r ↦ h r - c - D r * g r / z r + M_h)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (((hz r hr).2.add ((hasDerivAt_id r).const_mul M_h)).congr_deriv
            (by ring)).hasDerivWithinAt)
        fun r hr ↦ by
          rw [interior_Icc] at hr
          have hdiv_pos : 0 < -(D r * g r / z r) := by
            rw [← div_neg]; exact div_pos (hdg r hr) (neg_pos.mpr (hz r hr).1)
          have hcs : -M_h ≤ h r - c := (abs_le.mp (hMh r (Ioo_subset_Icc_self hr))).1; linarith
    have hs_ge : ∀ r ∈ Ioo p q, -M_h ≤ z r / (r - p) := fun r hr ↦ by
      have hle := hmono_zMh (left_mem_Icc.mpr hpq.le) (Ioo_subset_Icc_self hr) hr.1.le
      simp only [hzp, zero_add] at hle; rw [le_div_iff₀ (sub_pos.mpr hr.1)]; linarith
    let s : ℝ → ℝ := fun r ↦ z r / (r - p)
    have hs_log_mono : MonotoneOn (fun r ↦ s r - η * Real.log (r - p)) (Ioc p r₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc p r₁)
        (((hzc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr₁q.le))).div
          (continuousOn_id.sub continuousOn_const) fun r hr ↦ sub_ne_zero.mpr hr.1.ne').sub
          (continuousOn_const.mul (Real.continuousOn_log.comp
            (continuousOn_id.sub continuousOn_const) fun r hr ↦ sub_ne_zero.mpr hr.1.ne')))
        (f' := fun r ↦ ((h r - c - D r * g r / z r) * (r - p) - z r) / (r - p) ^ 2 - η / (r - p))
        (fun r hr ↦ by
          rw [interior_Ioc] at hr; have hrp_pos : 0 < r - p := sub_pos.mpr hr.1
          have hlog : HasDerivAt (fun t ↦ η * Real.log (t - p)) (η / (r - p)) r :=
            ((((hasDerivAt_id' r).sub_const p).log hrp_pos.ne').const_mul η).congr_deriv
              (by rw [div_eq_mul_inv]; ring)
          exact ((((hz r ⟨hr.1, hr.2.trans hr₁q⟩).2.div ((hasDerivAt_id' r).sub_const p)
            hrp_pos.ne').sub hlog).congr_deriv (by ring)).hasDerivWithinAt)
        fun r hr ↦ by
          rw [interior_Ioc] at hr; have hr_Ioo : r ∈ Ioo p q := ⟨hr.1, hr.2.trans hr₁q⟩
          have hrp_pos : 0 < r - p := sub_pos.mpr hr.1
          obtain ⟨hdg_gt, hh_ge⟩ := hu ⟨hr.1, hr.2.trans hr₁u⟩
          rw [diffQuot_def, hdgp, sub_zero, lt_div_iff₀ hrp_pos] at hdg_gt
          have hs_neg : 0 < -s r := neg_pos.mpr (div_neg_of_neg_of_pos (hz r hr_Ioo).1 hrp_pos)
          have hamgm : 2 * Real.sqrt κ' ≤ -s r + κ' / (-s r) := by
            have h1 : 2 * Real.sqrt κ' * (-s r) ≤ (-s r) ^ 2 + κ' := by
              nlinarith [sq_nonneg (-s r - Real.sqrt κ'), Real.sq_sqrt hκ'_pos.le]
            calc 2 * Real.sqrt κ' = (2 * Real.sqrt κ' * (-s r)) / (-s r) :=
                  (mul_div_cancel_right₀ _ hs_neg.ne').symm
              _ ≤ ((-s r) ^ 2 + κ') / (-s r) := div_le_div_of_nonneg_right h1 hs_neg.le
              _ = -s r + κ' / (-s r) := by field_simp [hs_neg.ne']; ring
          have hdg_div : κ' / (-s r) ≤ -(D r * g r / z r) := by
            have h1 := div_le_div_of_nonneg_right hdg_gt.le (neg_pos.mpr (hz r hr_Ioo).1).le
            have heq1 : κ' / (-s r) = κ' * (r - p) / (-z r) := by
              dsimp [s]; field_simp [hrp_pos.ne', (hz r hr_Ioo).1.ne]
            have heq2 : -(D r * g r / z r) = D r * g r / (-z r) := by rw [← div_neg]
            linarith
          rw [show ((h r - c - D r * g r / z r) * (r - p) - z r) / (r - p) ^ 2 - η / (r - p) =
              (h r - c - D r * g r / z r - s r - η) / (r - p) by
            dsimp [s]; field_simp [hrp_pos.ne']]
          exact div_nonneg (by dsimp [η] at *; linarith) hrp_pos.le
    let t_exp := (-M_h - 1 - s r₁) / η
    have ht_exp_neg : t_exp < 0 :=
      div_neg_of_neg_of_pos (by linarith [hs_ge r₁ ⟨hpr₁, hr₁q⟩]) (hη_eq ▸ hε_pos)
    let r := p + (r₁ - p) * Real.exp t_exp
    have hrp_pos : 0 < r - p := by
      dsimp [r]; rw [add_sub_cancel_left]; exact mul_pos (sub_pos.mpr hpr₁) (Real.exp_pos t_exp)
    have hpr : p < r := by linarith
    have hr_lt_r₁ : r < r₁ := by
      have := Real.exp_lt_one_iff.mpr ht_exp_neg; dsimp [r]; nlinarith [sub_pos.mpr hpr₁]
    have hmono_r := hs_log_mono ⟨hpr, hr_lt_r₁.le⟩ ⟨hpr₁, le_rfl⟩ hr_lt_r₁.le
    have hlog_diff : η * (Real.log (r - p) - Real.log (r₁ - p)) = -M_h - 1 - s r₁ := by
      rw [← Real.log_div hrp_pos.ne' (sub_pos.mpr hpr₁).ne',
        show (r - p) / (r₁ - p) = Real.exp t_exp by
          dsimp [r]; field_simp [(sub_pos.mpr hpr₁).ne']; ring,
        Real.log_exp]
      dsimp [t_exp]; field_simp [(hη_eq ▸ hε_pos).ne']
    linarith [hs_ge r ⟨hpr, hr_lt_r₁.trans hr₁q⟩]

/-- **`[Marcelli-Papalini]` upper speed sufficiency**: if `diffQuot f p ≤ M_f` on `(p, q]`,
`∫ s in p..φ, D s * g s / (s - p) ≤ μ ^ 2 * (φ - p)` on `(p, q]` (`0 < μ`), and `M_f + 2 * μ ≤ c`,
then any solution `z` on `[p, q]` with `z q = 0` satisfies `z p = 0`. -/
theorem singularFlux_left_zero_of_mp_bound {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hD : ContinuousOn D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hint : IntervalIntegrable (fun s ↦ D s * g s / (s - p)) volume p q)
    {M_f μ c : ℝ} (hMf : ∀ s ∈ Ioc p q, diffQuot f p s ≤ M_f)
    (hμ_pos : 0 < μ) (hMP : ∀ φ ∈ Ioc p q, ∫ s in p..φ, D s * g s / (s - p) ≤ μ ^ 2 * (φ - p))
    (hc : M_f + 2 * μ ≤ c) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hzq : z q = 0) : z p = 0 := by
  have hint_sub : ∀ x y, p ≤ x → x ≤ y → y ≤ q →
      IntervalIntegrable (fun s ↦ D s * g s / (s - p)) volume x y := fun x y hpx hxy hyq ↦
    hint.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le hpq.le]; exact Icc_subset_Icc hpx hyq)
  let I_mp : ℝ → ℝ := fun φ ↦ ∫ s in p..φ, D s * g s / (s - p)
  let w : ℝ → ℝ := fun φ ↦ f φ - f p - c * (φ - p) + μ⁻¹ * I_mp φ
  have hI_cont : ContinuousOn I_mp (Icc p q) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := p) (b := q))
    rwa [uIcc_of_le hpq.le] at h1
  have hf_cont : ContinuousOn f (Icc p q) := fun φ hφ ↦ (hf φ hφ).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc p q) :=
    ((hf_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
      (continuousOn_const.mul hI_cont)
  have hw_le_neg : ∀ φ ∈ Ioc p q, w φ ≤ -μ * (φ - p) := fun φ hφ ↦ by
    have hsub_pos := sub_pos.mpr hφ.1
    have hf_le : f φ - f p ≤ M_f * (φ - p) := by
      have hd := hMf φ hφ; rwa [diffQuot_def, div_le_iff₀ hsub_pos] at hd
    have hmp_le : μ⁻¹ * I_mp φ ≤ μ * (φ - p) :=
      (mul_le_mul_of_nonneg_left (hMP φ hφ) (inv_nonneg.mpr hμ_pos.le)).trans_eq
        (by field_simp [hμ_pos.ne'])
    dsimp [w]; nlinarith [hsub_pos]
  let w' : ℝ → ℝ := fun φ ↦ h φ - c + μ⁻¹ * (D φ * g φ / (φ - p))
  have hw_deriv : ∀ φ ∈ Ioo p q, HasDerivAt w (w' φ) φ := fun φ hφ ↦ by
    have hf_at : HasDerivAt (fun s ↦ f s - f p - c * (s - p)) (h φ - c) φ :=
      ((((hf φ (Ioo_subset_Icc_self hφ)).hasDerivAt (Icc_mem_nhds hφ.1 hφ.2)).sub_const (f p)).sub
        (((hasDerivAt_id' φ).sub_const p).const_mul c)).congr_deriv (by ring)
    let a := (p + φ) / 2; let b := (φ + q) / 2
    have hpa : p < a := by dsimp [a]; linarith [hφ.1]
    have haφ : a < φ := by dsimp [a]; linarith [hφ.1]
    have hφb : φ < b := by dsimp [b]; linarith [hφ.2]
    have hbq : b < q := by dsimp [b]; linarith [hφ.2]
    have hIcc_ab : Icc a b ⊆ Ioc p q := fun s hs ↦ ⟨hpa.trans_le hs.1, (hs.2.trans_lt hbq).le⟩
    have hcont_rhs : ContinuousOn (fun s ↦ D s * g s / (s - p)) (Icc a b) :=
      ((hD.mono (hIcc_ab.trans Ioc_subset_Icc_self)).mul
        (hg.mono (hIcc_ab.trans Ioc_subset_Icc_self))).div
        (continuousOn_id.sub continuousOn_const) fun s hs ↦ sub_ne_zero.mpr (hIcc_ab hs).1.ne'
    have hI_at : HasDerivAt I_mp (D φ * g φ / (φ - p)) φ :=
      ((intervalIntegral.integral_hasDerivAt_right
        ((hcont_rhs.mono (Icc_subset_Icc_right hφb.le)).intervalIntegrable_of_Icc haφ.le)
        ((hcont_rhs.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo φ ⟨haφ, hφb⟩)
        (hcont_rhs.continuousAt (Icc_mem_nhds haφ hφb))).const_add (I_mp a)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds haφ hφb) fun s hs ↦
          (intervalIntegral.integral_add_adjacent_intervals (hint_sub p a le_rfl hpa.le
            (haφ.trans hφ.2).le) (hint_sub a s hpa.le hs.1 (hs.2.trans hbq.le))).symm)
    exact hf_at.add (hI_at.const_mul μ⁻¹)
  have hw_super : ∀ φ ∈ Ioo p q, h φ - c - D φ * g φ / w φ ≤ w' φ := fun φ hφ ↦ by
    have h1 : μ * (φ - p) ≤ -w φ := by linarith [hw_le_neg φ (Ioo_subset_Ioc_self hφ)]
    have h2 := mul_le_mul_of_nonneg_left
      (inv_anti₀ (mul_pos hμ_pos (sub_pos.mpr hφ.1)) h1) (hdg φ hφ).le
    rw [← div_eq_mul_inv, show D φ * g φ * (μ * (φ - p))⁻¹ = μ⁻¹ * (D φ * g φ / (φ - p)) by
      field_simp [hμ_pos.ne', (sub_pos.mpr hφ.1).ne']] at h2
    have heq_neg : -(D φ * g φ / w φ) = D φ * g φ / (-w φ) := by rw [← div_neg]
    dsimp [w']; linarith
  have hle_z := le_of_singularFlux_barrier_right hpq.le (fun φ hφ ↦ (hdg φ hφ).le)
    hw_cont (fun φ hφ ↦ (hw_le_neg φ (Ioo_subset_Ioc_self hφ)).trans_lt
      (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hμ_pos) (sub_pos.mpr hφ.1)))
    hw_deriv hw_super hzc hz
    (by rw [hzq]; linarith [hw_le_neg q ⟨hpq, le_rfl⟩, mul_pos hμ_pos (sub_pos.mpr hpq)])
  exact le_antisymm (singularFlux_nonpos_Icc hpq hzc (fun s hs ↦ (hz s hs).1) p
    (left_mem_Icc.mpr hpq.le)) ((by simp [w, I_mp] : w p = 0) ▸ hle_z p (left_mem_Icc.mpr hpq.le))

/-- **Existence and characterization of the critical threshold `c_*`**: given `p < q`,
`f ∈ C¹[p, q]`, `D, g ∈ C⁰[p, q]` with `D * g > 0` on `(p, q)`, `(D * g) p = 0`, and
`Real.upperRightDini (fun r ↦ D r * g r) p < ⊤`, there exists a sharp threshold speed `c_*`
obeying the `[BCM1]` lower bound and `[Marcelli-Papalini]`/`[BCM1]` upper bounds, characterizing
existence of solutions reaching `z p = 0` (`c_* ≤ c`), and admitting for every `c > c_*` a
nondegenerate shooting interval `[β_val, 0]` (`β_val < 0`) of terminal slopes `z q = ℓ`. -/
theorem exists_singularFlux_threshold {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf : ∀ φ ∈ Icc p q, HasDerivWithinAt f (h φ) (Icc p q) φ)
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (hdgp : D p * g p = 0) (hdg_top : Real.upperRightDini (fun r ↦ D r * g r) p < ⊤) :
    ∃ c_star : ℝ,
      max (sSup (diffQuot f p '' Ioc p q))
        (h p + 2 * Real.sqrt (Real.lowerRightDini (fun r ↦ D r * g r) p).toReal) ≤ c_star ∧
      c_star ≤ sSup (diffQuot f p '' Ioc p q) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - p)⁻¹ *
          ∫ s in p..φ, D s * g s / (s - p)) '' Ioc p q)) ∧
      c_star ≤ sSup (diffQuot f p '' Ioc p q) +
        2 * Real.sqrt (sSup (diffQuot (fun r ↦ D r * g r) p '' Ioc p q)) ∧
      (∀ c : ℝ, (∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
        (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧
        z p = 0 ∧ z q ≤ 0) ↔ c_star ≤ c) ∧
      (∀ c : ℝ, singularFlux p q h D g c 0 p = 0 ↔ c_star ≤ c) ∧
      ∀ c : ℝ, c_star < c → ∃ β_val < 0, ∀ ℓ : ℝ,
        (∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
          (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧
          z p = 0 ∧ z q = ℓ) ↔ ℓ ∈ Icc β_val 0 := by
  classical
  have hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ := fun φ hφ ↦ (hdg φ hφ).le
  have hdg_nn_Ioc : ∀ φ ∈ Ioc p q, 0 ≤ D φ * g φ := fun φ hφ ↦
    nonneg_Icc_of_Ioo hpq (hD.mul hg) hdg_nn φ (Ioc_subset_Icc_self hφ)
  have hdg_cont := hD.mul hg
  have hf_cont : ContinuousOn f (Icc p q) := fun φ hφ ↦ (hf φ hφ).continuousWithinAt
  have hbdd_f : BddAbove (diffQuot f p '' Ioc p q) := by
    obtain ⟨M_f0, _, hMf0⟩ := compact_abs_bound hh
    refine ⟨M_f0, ?_⟩; rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f h hφ.1
      (hf_cont.mono (Icc_subset_Icc_right hφ.2))
      fun s hs ↦ (hf s ⟨hs.1.le, hs.2.le.trans hφ.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hφ.2))
    rw [diffQuot_def, ← hξ_eq]; exact (abs_le.mp (hMf0 ξ ⟨hξ.1.le, hξ.2.le.trans hφ.2⟩)).2
  let M_f := sSup (diffQuot f p '' Ioc p q)
  have hint_q := intervalIntegrable_div_sub_of_upperRightDini_lt_top hpq hdg_cont hdgp hdg_nn_Ioc
    hdg_top (right_mem_Icc.mpr hpq.le)
  let mp_fn : ℝ → ℝ := fun φ ↦ (φ - p)⁻¹ * ∫ s in p..φ, D s * g s / (s - p)
  have hbdd_mp : BddAbove (mp_fn '' Ioc p q) :=
    ⟨sSup (diffQuot (fun r ↦ D r * g r) p '' Ioc p q), by
      rintro _ ⟨φ, hφ, rfl⟩
      exact inv_mul_integral_div_sub_le_sSup_diffQuot hpq hdg_cont hdgp hdg_nn_Ioc hdg_top hφ⟩
  let M_mp := sSup (mp_fn '' Ioc p q)
  have hmp_pos : 0 < M_mp :=
    (mul_pos (inv_pos.mpr (sub_pos.mpr hpq)) (intervalIntegral.intervalIntegral_pos_of_pos_on
      hint_q (fun s hs ↦ div_pos (hdg s hs) (sub_pos.mpr hs.1)) hpq)).trans_le
      (le_csSup hbdd_mp ⟨q, ⟨hpq, le_rfl⟩, rfl⟩)
  let μ := Real.sqrt M_mp; let C : Set ℝ := {c : ℝ | singularFlux p q h D g c 0 p = 0}
  have h_ex_iff_C : ∀ c : ℝ, (∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
        (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧
        z p = 0 ∧ z q ≤ 0) ↔ c ∈ C := fun c ↦ by
    refine ⟨fun ⟨z, hzc, hz, hzp, hzq⟩ ↦ ?_, fun hc ↦ ?_⟩
    · have hs := singularFlux_spec hpq hh hD hg hdg c le_rfl
      have hsq : singularFlux p q h D g c 0 q = 0 := hs.2.2
      have hle := singularFlux_mono_speed hpq.le le_rfl hdg_nn hzc hz hs.1 hs.2.1
        (by rw [hsq]; exact hzq)
      exact le_antisymm (singularFlux_nonpos_Icc hpq hs.1 (fun s hs' ↦ (hs.2.1 s hs').1) p
        (left_mem_Icc.mpr hpq.le)) (hzp ▸ hle p (left_mem_Icc.mpr hpq.le))
    · have hs := singularFlux_spec hpq hh hD hg hdg c le_rfl
      exact ⟨singularFlux p q h D g c 0, hs.1, hs.2.1, hc, hs.2.2.le⟩
  have hC_up : ∀ {c₁ c₂ : ℝ}, c₁ ∈ C → c₁ ≤ c₂ → c₂ ∈ C := fun {c₁ c₂} hc₁ hc12 ↦ by
    have h1 := singularFlux_spec hpq hh hD hg hdg c₁ le_rfl
    have h2 := singularFlux_spec hpq hh hD hg hdg c₂ le_rfl
    have hle0 : singularFlux p q h D g c₁ 0 p ≤ singularFlux p q h D g c₂ 0 p :=
      singularFlux_mono_speed hpq.le hc12 hdg_nn h1.1 h1.2.1 h2.1 h2.2.1
        (by rw [h1.2.2, h2.2.2]) p (left_mem_Icc.mpr hpq.le)
    rw [hc₁] at hle0
    exact le_antisymm (singularFlux_nonpos_Icc hpq h2.1 (fun s hs' ↦ (h2.2.1 s hs').1) p
      (left_mem_Icc.mpr hpq.le)) hle0
  have hC_nonempty : (M_f + 2 * μ) ∈ C := by
    have hs := singularFlux_spec hpq hh hD hg hdg (M_f + 2 * μ) le_rfl
    exact singularFlux_left_zero_of_mp_bound hpq hD hg hdg hf hint_q
      (fun φ hφ ↦ le_csSup hbdd_f ⟨φ, hφ, rfl⟩) (Real.sqrt_pos.mpr hmp_pos)
      (fun φ hφ ↦ by
        have hpos := sub_pos.mpr hφ.1; rw [Real.sq_sqrt hmp_pos.le]
        have h2 := mul_le_mul_of_nonneg_left (le_csSup hbdd_mp ⟨φ, hφ, rfl⟩) hpos.le
        dsimp [mp_fn] at h2; rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at h2)
      le_rfl hs.1 hs.2.1 hs.2.2
  have hdini_nonneg : 0 ≤ Real.lowerRightDini (fun r ↦ D r * g r) p := by
    have h1 := le_lowerRightDini_of_le_diffQuot (F := fun r ↦ D r * g r) (κ := (0 : ℝ)) hpq
      fun s hs ↦ by
        rw [diffQuot_def, hdgp, sub_zero]; exact div_nonneg (hdg_nn_Ioc s hs) (sub_pos.mpr hs.1).le
    simp only [EReal.coe_zero] at h1; exact h1
  let κ₀ := (Real.lowerRightDini (fun r ↦ D r * g r) p).toReal
  have hκ₀_coe : (κ₀ : EReal) = Real.lowerRightDini (fun r ↦ D r * g r) p :=
    EReal.coe_toReal (Real.lowerRightDini_le_upperRightDini _ p |>.trans_lt hdg_top).ne
      (lt_of_lt_of_le EReal.bot_lt_zero hdini_nonneg).ne'
  have hC_lower : ∀ c ∈ C, max M_f (h p + 2 * Real.sqrt κ₀) ≤ c := fun c hc ↦ by
    have hs := singularFlux_spec hpq hh hD hg hdg c le_rfl
    obtain ⟨hdq_le, _, hκ_le⟩ := singularFlux_lower_bound_of_left_zero hpq hh hD hg hdg hf
      hs.1 hs.2.1 hc hs.2.2.le
    exact max_le (csSup_le ⟨_, q, ⟨hpq, le_rfl⟩, rfl⟩ (by rintro _ ⟨φ, hφ, rfl⟩; exact hdq_le φ hφ))
      (hκ_le κ₀ hκ₀_coe.le)
  let c_star := sInf C
  have hC_bdd : BddBelow C := ⟨max M_f (h p + 2 * Real.sqrt κ₀), hC_lower⟩
  have hc_star_lower := le_csInf ⟨M_f + 2 * μ, hC_nonempty⟩ hC_lower
  have hc_star_mp : c_star ≤ M_f + 2 * μ := csInf_le hC_bdd hC_nonempty
  have hc_star_dg :
      c_star ≤ M_f + 2 * Real.sqrt (sSup (diffQuot (fun r ↦ D r * g r) p '' Ioc p q)) :=
    hc_star_mp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (csSup_le ⟨mp_fn q, q, ⟨hpq, le_rfl⟩, rfl⟩ (by
        rintro _ ⟨φ, hφ, rfl⟩
        exact inv_mul_integral_div_sub_le_sSup_diffQuot hpq hdg_cont hdgp hdg_nn_Ioc hdg_top hφ)))
      zero_le_two))
  have hc_star_mem : c_star ∈ C := by
    let c_seq : ℕ → ℝ := fun n ↦ c_star + 1 / ((n : ℝ) + 1)
    have hc_seq_gt : ∀ n : ℕ, c_star < c_seq n :=
      fun n ↦ by dsimp [c_seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hc_seq_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact singularFlux_limit_of_anti hpq hh hD hg hdg
      (fun m n hmn ↦ by dsimp [c_seq]; gcongr) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (by simpa only [c_seq, add_zero] using tendsto_const_nhds.add hc_seq_tend)
      tendsto_const_nhds (fun n ↦ (hc_seq_gt n).le) (fun _ ↦ le_rfl) le_rfl fun n ↦ by
        obtain ⟨c', hc', hc'_lt⟩ := exists_lt_of_csInf_lt ⟨M_f + 2 * μ, hC_nonempty⟩ (hc_seq_gt n)
        exact hC_up hc' hc'_lt.le
  have hC_iff : ∀ c : ℝ, c ∈ C ↔ c_star ≤ c :=
    fun c ↦ ⟨fun hc ↦ csInf_le hC_bdd hc, fun hc ↦ hC_up hc_star_mem hc⟩
  refine ⟨c_star, hc_star_lower, hc_star_mp, hc_star_dg,
    fun c ↦ (h_ex_iff_C c).trans (hC_iff c), hC_iff, fun c hc_gt ↦ ?_⟩
  let S : Set ℝ := {ℓ : ℝ | ℓ ≤ 0 ∧ singularFlux p q h D g c ℓ p = 0}
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, (hC_iff c).mpr hc_gt.le⟩
  have hS_up : ∀ {ℓ₁ ℓ₂ : ℝ}, ℓ₁ ∈ S → ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ 0 → ℓ₂ ∈ S := fun {ℓ₁ ℓ₂} hℓ₁ h12 h20 ↦ by
    have hs1 := singularFlux_spec hpq hh hD hg hdg c hℓ₁.1
    have hs2 := singularFlux_spec hpq hh hD hg hdg c h20
    have hle := singularFlux_mono_speed hpq.le le_rfl hdg_nn hs1.1 hs1.2.1 hs2.1 hs2.2.1
      (by rw [hs1.2.2, hs2.2.2]; exact h12)
    exact ⟨h20, le_antisymm (singularFlux_nonpos_Icc hpq hs2.1 (fun s hs' ↦ (hs2.2.1 s hs').1) p
      (left_mem_Icc.mpr hpq.le)) (hℓ₁.2 ▸ hle p (left_mem_Icc.mpr hpq.le))⟩
  let ℓ₀ := -(c - c_star) * (q - p)
  have hℓ₀_neg : ℓ₀ < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (sub_pos.mpr hc_gt)) (sub_pos.mpr hpq)
  have hℓ₀_mem : ℓ₀ ∈ S := by
    let z_star := singularFlux p q h D g c_star 0
    have hzs := singularFlux_spec hpq hh hD hg hdg c_star le_rfl
    let w : ℝ → ℝ := fun φ ↦ z_star φ - (c - c_star) * (φ - p)
    have hsℓ := singularFlux_spec hpq hh hD hg hdg c hℓ₀_neg.le
    have hle := le_of_singularFlux_barrier_right hpq.le hdg_nn (w := w)
      (w' := fun φ ↦ h φ - c - D φ * g φ / z_star φ)
      (hzs.1.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun φ hφ ↦ by
        have h1 := (hzs.2.1 φ hφ).1; have h2 : 0 < (c - c_star) * (φ - p) :=
          mul_pos (sub_pos.mpr hc_gt) (sub_pos.mpr hφ.1); dsimp [w]; linarith)
      (fun φ hφ ↦ ((hzs.2.1 φ hφ).2.sub (((hasDerivAt_id' φ).sub_const p).const_mul
        (c - c_star))).congr_deriv (by ring))
      (fun φ hφ ↦ by
        have h2 : 0 < (c - c_star) * (φ - p) := mul_pos (sub_pos.mpr hc_gt) (sub_pos.mpr hφ.1)
        have hle_neg : -(z_star φ) ≤ -w φ := by dsimp [w]; linarith
        have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ (neg_pos.mpr (hzs.2.1 φ hφ).1) hle_neg)
          (hdg φ hφ).le
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_neg, div_neg] at h1; linarith)
      hsℓ.1 hsℓ.2.1 (by
        have hzq0 : z_star q = 0 := hzs.2.2
        have hℓq : singularFlux p q h D g c ℓ₀ q = ℓ₀ := hsℓ.2.2
        dsimp [w]; rw [hzq0, hℓq]; dsimp [ℓ₀]; exact le_of_eq (by ring))
    have hzp0 : z_star p = 0 := hc_star_mem
    have hwp : w p = 0 := by dsimp [w]; rw [hzp0, sub_self, mul_zero, sub_zero]
    exact ⟨hℓ₀_neg.le, le_antisymm (singularFlux_nonpos_Icc hpq hsℓ.1
      (fun s hs' ↦ (hsℓ.2.1 s hs').1) p (left_mem_Icc.mpr hpq.le))
      (hwp ▸ hle p (left_mem_Icc.mpr hpq.le))⟩
  obtain ⟨M_h, hMh_pos, hMh⟩ := compact_abs_bound (hh.sub (continuousOn_const (c := c)))
  have hS_bdd : BddBelow S := ⟨-Real.sqrt (Real.exp (M_h * (q - p))), fun ℓ hℓ ↦ by
    have hsℓ := singularFlux_spec hpq hh hD hg hdg c hℓ.1; let zℓ := singularFlux p q h D g c ℓ
    have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul hpq.le
      (continuousOn_const.add (hsℓ.1.pow 2)) (continuousOn_const (c := M_h))
      intervalIntegrable_const (f' := fun φ ↦ 2 * zℓ φ * (h φ - c - D φ * g φ / zℓ φ))
      (fun φ hφ ↦ ((hsℓ.2.1 φ hφ).2.pow 2 |>.congr_deriv (by ring)).const_add 1)
      fun φ hφ ↦ by
        have hz_neg := (hsℓ.2.1 φ hφ).1
        have hEq : 2 * zℓ φ * (h φ - c - D φ * g φ / zℓ φ) =
            2 * zℓ φ * (h φ - c) - 2 * (D φ * g φ) := by dsimp [zℓ]; field_simp [hz_neg.ne]
        have h1 := abs_le.mp (hMh φ (Ioo_subset_Icc_self hφ)); dsimp only [Pi.sub_apply] at h1
        have hdg_pos : 0 < 2 * (D φ * g φ) := mul_pos zero_lt_two (hdg φ hφ)
        have hcs : 2 * zℓ φ * (h φ - c) ≤ 2 * (-zℓ φ) * M_h := by nlinarith [hz_neg.le]
        have hsq_b : 2 * (-zℓ φ) * M_h ≤ M_h * (1 + zℓ φ ^ 2) := by
          nlinarith [sq_nonneg (-zℓ φ - 1), zero_le_one.trans hMh_pos]
        simp only [Pi.add_apply, Pi.pow_apply]
        change 2 * zℓ φ * (h φ - c - D φ * g φ / zℓ φ) ≤ M_h * (1 + zℓ φ ^ 2); linarith
    simp only [Pi.add_apply, Pi.pow_apply] at hgron
    rw [hsℓ.2.2, hℓ.2, zero_pow two_ne_zero, add_zero, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (q - p) M_h] at hgron
    have habs : |ℓ| ≤ Real.sqrt (Real.exp (M_h * (q - p))) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    linarith [(abs_le.mp habs).1]⟩
  let β_val := sInf S; have hβ_neg : β_val < 0 := (csInf_le hS_bdd hℓ₀_mem).trans_lt hℓ₀_neg
  have hβ_mem : β_val ∈ S := by
    let ℓ_seq : ℕ → ℝ := fun n ↦ β_val + (-β_val) / ((n : ℝ) + 2)
    have hℓ_gt : ∀ n : ℕ, β_val < ℓ_seq n := fun n ↦ by
      dsimp [ℓ_seq]; linarith [div_pos (neg_pos.mpr hβ_neg) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hℓ_neg : ∀ n : ℕ, ℓ_seq n < 0 := fun n ↦ by
      have h1 : (-β_val) / ((n : ℝ) + 2) < -β_val := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [neg_pos.mpr hβ_neg]
      dsimp [ℓ_seq]; linarith
    have hℓ_sub_tend : Tendsto (fun n : ℕ ↦ (-β_val) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact ⟨hβ_neg.le, singularFlux_limit_of_anti hpq hh hD hg hdg (fun _ _ _ ↦ le_rfl)
      (fun m n hmn ↦ by
        dsimp [ℓ_seq]
        have h1 : (-β_val) / ((n : ℝ) + 2) ≤ (-β_val) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (neg_pos.mpr hβ_neg).le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith)
      (fun n ↦ (hℓ_neg n).le) tendsto_const_nhds
      (by simpa only [ℓ_seq, add_zero] using tendsto_const_nhds.add hℓ_sub_tend)
      (fun _ ↦ le_rfl) (fun n ↦ (hℓ_gt n).le) hβ_neg.le fun n ↦ by
        obtain ⟨ℓ', hℓ', hℓ'_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0_mem⟩ (hℓ_gt n)
        exact (hS_up hℓ' hℓ'_lt.le (hℓ_neg n).le).2⟩
  refine ⟨β_val, hβ_neg, fun ℓ ↦ ⟨fun ⟨z, hzc, hz, hzp, hzq⟩ ↦ ?_, fun ⟨hβℓ, hℓ0⟩ ↦ ?_⟩⟩
  · have hℓ_le : ℓ ≤ 0 := hzq ▸ singularFlux_nonpos_Icc hpq hzc (fun s hs ↦ (hz s hs).1) q
      (right_mem_Icc.mpr hpq.le)
    have heq := eqOn_singularFlux hpq hh hD hg hdg c hℓ_le hzc hz hzq
    exact ⟨csInf_le hS_bdd ⟨hℓ_le, (heq (left_mem_Icc.mpr hpq.le)).symm.trans hzp⟩, hℓ_le⟩
  · have hs := singularFlux_spec hpq hh hD hg hdg c hℓ0
    exact ⟨singularFlux p q h D g c ℓ, hs.1, hs.2.1, (hS_up hβ_mem hβℓ hℓ0).2, hs.2.2⟩

/-- **`[BCM1, Cor 9.4]` critical boundary slope asymptotics**: if `D p = 0`, `D` has right
derivative `d` at `p`, `g p = 0`, `c_*` is a threshold speed
(`∀ c < c_*, ¬ ∃ z, z p = 0 ∧ z q ≤ 0`), `h p < c_*`, and `z` solves at speed `c_*` with
`z p = 0` and `z q ≤ 0`, then `z φ / (φ - p) → h p - c_*` as `φ → p⁺`. -/
theorem tendsto_singularFlux_div_left_of_threshold {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    {d : ℝ} (hDp : D p = 0) (hDd : HasDerivWithinAt D d (Ici p) p) (hgp : g p = 0)
    {c_star : ℝ}
    (hc_thresh : ∀ c < c_star, ¬ ∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
      (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧
      z p = 0 ∧ z q ≤ 0)
    (hc_gt : h p < c_star) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c_star - D φ * g φ / z φ) φ)
    (hzp : z p = 0) (hzq : z q ≤ 0) :
    Tendsto (fun φ ↦ z φ / (φ - p)) (𝓝[>] p) (𝓝 (h p - c_star)) := by
  have hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ := fun φ hφ ↦ (hdg φ hφ).le
  have hgc_Ici : ContinuousWithinAt g (Ici p) p := (hg p (left_mem_Icc.mpr hpq.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (inter_mem_nhdsWithin (Ici p) (Iio_mem_nhds hpq))
      fun _ hs ↦ Ico_subset_Icc_self ⟨hs.1, hs.2⟩))
  have hdg_tend0 : Tendsto (fun r ↦ D r * g r / (r - p)) (𝓝[>] p) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hasDerivWithinAt_mul_zero_of_left_zero hDp hDd hgc_Ici hgp).mono Ioi_subset_Ici_self)
    rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl p))] at hs
    refine hs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r _; simp [slope_def_field, hDp, hgp])
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := (h p - c_star - a) / 2; have hε_pos : 0 < ε := half_pos (sub_pos.mpr ha)
    have hev_h : ∀ᶠ r in 𝓝[>] p, h p - ε ≤ h r := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hpq]
      exact ((hh p (left_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_mono p Ioo_subset_Icc_self)).eventually
        (Ici_mem_nhds (sub_lt_self (h p) hε_pos))
    obtain ⟨u, hpu, hu⟩ := (nhdsGT_basis p).eventually_iff.mp hev_h
    let r₁ := min q u; have hpr₁ : p < r₁ := lt_min hpq hpu
    have hmono : StrictMonoOn (fun r ↦ z r - (h p - ε - c_star) * (r - p)) (Icc p r₁) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p r₁)
        ((hzc.mono (Icc_subset_Icc_right (min_le_left _ _))).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (f' := fun r ↦ h r - c_star - D r * g r / z r - (h p - ε - c_star))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hlin : HasDerivAt (fun t ↦ (h p - ε - c_star) * (t - p)) (h p - ε - c_star) r := by
            simpa using ((hasDerivAt_id' r).sub_const p).const_mul (h p - ε - c_star)
          exact ((hz r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).2.sub hlin).hasDerivWithinAt)
        fun r hr ↦ by
          rw [interior_Icc] at hr
          have hr_Ioo : r ∈ Ioo p q := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
          have hr_h := hu ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
          have hdiv_pos : 0 < -(D r * g r / z r) := by
            rw [← div_neg]; exact div_pos (hdg r hr_Ioo) (neg_pos.mpr (hz r hr_Ioo).1)
          linarith
    filter_upwards [Ioo_mem_nhdsGT hpr₁] with r hr
    have hlt := hmono (left_mem_Icc.mpr hpr₁.le) (Ioo_subset_Icc_self hr) hr.1
    simp only [hzp, sub_self, mul_zero] at hlt
    have hdiv_gt : h p - ε - c_star < z r / (r - p) := by
      rw [lt_div_iff₀ (sub_pos.mpr hr.1)]; linarith
    exact (by dsimp [ε]; linarith : a < h p - ε - c_star).trans hdiv_gt
  · let ε := min ((c_star - h p) / 2) (b - (h p - c_star))
    have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hc_gt)) (sub_pos.mpr hb)
    have hε_le_half : ε ≤ (c_star - h p) / 2 := min_le_left _ _
    have hε_le_b : h p - c_star + ε ≤ b := by
      linarith [min_le_right ((c_star - h p) / 2) (b - (h p - c_star))]
    let L := h p - c_star + ε / 2; let M₁ := h p - c_star + ε / 4
    have hL_neg : L < 0 := by dsimp [L]; linarith
    have hM₁_lt_L : M₁ < L := by dsimp [M₁, L]; linarith
    have hM₁_neg : M₁ < 0 := hM₁_lt_L.trans hL_neg
    let η₁ := min ((ε / 4) * (-L)) ((ε / 16) * (-M₁))
    have hη₁_pos : 0 < η₁ := lt_min (mul_pos (by positivity) (neg_pos.mpr hL_neg))
      (mul_pos (by positivity) (neg_pos.mpr hM₁_neg))
    have hev_h : ∀ᶠ r in 𝓝[>] p, h r < h p + ε / 16 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hpq]
      exact ((hh p (left_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_mono p Ioo_subset_Icc_self)).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨u0, hpu0, hu0⟩ := (nhdsGT_basis p).eventually_iff.mp
      (hev_h.and (hdg_tend0.eventually (Iio_mem_nhds hη₁_pos)))
    let u := min q u0; have hpu : p < u := lt_min hpq hpu0
    let s : ℝ → ℝ := fun r ↦ z r / (r - p)
    have hs_cont : ContinuousOn s (Ioo p u) :=
      (hzc.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left _ _)))).div
        (continuousOn_id.sub continuousOn_const) fun r hr ↦ sub_ne_zero.mpr hr.1.ne'
    have hs_up : ∀ {φ₁ φ₂ : ℝ}, φ₁ ∈ Ioo p u → φ₂ ∈ Ioo p u → φ₁ ≤ φ₂ → s φ₁ ≤ L → s φ₂ ≤ L := by
      intro φ₁ φ₂ hφ₁ hφ₂ h12 hs1; by_contra! hgt
      have h12_lt : φ₁ < φ₂ := lt_of_le_of_ne h12 fun hEq ↦ by linarith [hEq ▸ hs1]
      let S := Icc φ₁ φ₂ ∩ s ⁻¹' Iic L; let a := sSup S
      have ha_mem : a ∈ S := ((hs_cont.mono (Icc_subset_Ioo hφ₁.1
        hφ₂.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨φ₁, left_mem_Icc.mpr h12_lt.le, hs1⟩ ⟨φ₂, fun (_ : ℝ) (hx : _ ∈ S) ↦ hx.1.2⟩
      have ha_lt_φ₂ : a < φ₂ := lt_of_le_of_ne ha_mem.1.2 fun hEq ↦ by
        have : s φ₂ ≤ L := hEq ▸ ha_mem.2; linarith
      have ha_Ioo : a ∈ Ioo p u := ⟨hφ₁.1.trans_le ha_mem.1.1, ha_lt_φ₂.trans hφ₂.2⟩
      have hsa : s a = L := le_antisymm ha_mem.2 (by
        by_contra! hsa_lt
        obtain ⟨r, hr_le, hr_mem⟩ := (((hs_cont.continuousAt (Ioo_mem_nhds ha_Ioo.1
          ha_Ioo.2)).mono_left nhdsWithin_le_nhds |>.eventually (Iic_mem_nhds hsa_lt)).and
          (Ioo_mem_nhdsGT ha_lt_φ₂)).exists
        exact absurd (le_csSup ⟨φ₂, fun (_ : ℝ) (hx : _ ∈ S) ↦ hx.1.2⟩
          ⟨⟨ha_mem.1.1.trans hr_mem.1.le, hr_mem.2.le⟩, hr_le⟩) (not_le_of_gt hr_mem.1))
      have hap : 0 < a - p := sub_pos.mpr ha_Ioo.1
      have ha_deriv : HasDerivAt s ((h a - c_star - D a * g a / z a - s a) / (a - p)) a := by
        have hd := (hz a ⟨ha_Ioo.1, ha_Ioo.2.trans_le (min_le_left _ _)⟩).2.div
          ((hasDerivAt_id a).sub_const p) hap.ne'
        refine hd.congr_deriv ?_; dsimp [s]; field_simp [hap.ne']
      have hderiv_neg : (h a - c_star - D a * g a / z a - s a) / (a - p) < 0 := by
        obtain ⟨hh_lt, hdg_lt⟩ := hu0 ⟨ha_Ioo.1, ha_Ioo.2.trans_le (min_le_right _ _)⟩
        have hdiv_lt : -(D a * g a / z a) < ε / 4 := by
          have hza : z a = L * (a - p) := by rw [← hsa]; dsimp [s]; field_simp [hap.ne']
          rw [show -(D a * g a / z a) = (D a * g a / (a - p)) / (-L) by
            rw [hza]; field_simp [hap.ne', hL_neg.ne], div_lt_iff₀ (neg_pos.mpr hL_neg)]
          exact hdg_lt.trans_le (min_le_left _ _)
        exact div_neg_of_neg_of_pos (by dsimp [L] at *; linarith [hsa]) hap
      obtain ⟨r, hr_neg, hr_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp ha_deriv).mono_left
        (nhdsWithin_mono (s := Ioi a) (t := {a}ᶜ) a fun _ h ↦ ne_of_gt h)).congr
        fun r ↦ slope_def_field s a r).eventually (Iio_mem_nhds hderiv_neg) |>.and
        (Ioo_mem_nhdsGT ha_lt_φ₂)).exists
      have hsr_lt : s r < L := by
        have := mul_neg_of_neg_of_pos hr_neg (sub_pos.mpr hr_mem.1)
        rw [div_mul_cancel₀ _ (sub_pos.mpr hr_mem.1).ne'] at this; linarith [hsa]
      exact absurd (le_csSup ⟨φ₂, fun (_ : ℝ) (hx : _ ∈ S) ↦ hx.1.2⟩
        ⟨⟨ha_mem.1.1.trans hr_mem.1.le, hr_mem.2.le⟩, hsr_lt.le⟩) (not_le_of_gt hr_mem.1)
    have hs_le_L : ∀ r ∈ Ioo p u, s r ≤ L := fun r hr ↦ by
      by_contra! hL_lt; let v : ℝ → ℝ := fun φ ↦ M₁ * (φ - p)
      have hv_lt_zr : v r < z r := (mul_lt_mul_of_pos_right hM₁_lt_L (sub_pos.mpr hr.1)).trans
        (by rwa [← lt_div_iff₀ (sub_pos.mpr hr.1)])
      let c_seq : ℕ → ℝ := fun n ↦ c_star - 1 / ((n : ℝ) + 1)
      have hc_seq_lt : ∀ n : ℕ, c_seq n < c_star := fun n ↦ by
        dsimp [c_seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hc_seq_tend : Tendsto c_seq atTop (𝓝 c_star) := by
        simpa only [c_seq, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      let zN : ℕ → ℝ → ℝ := fun n ↦ singularFlux p q h D g (c_seq n) (z q)
      have hzN_spec := fun n ↦ singularFlux_spec hpq hh hD hg hdg (c_seq n) hzq
      have hzN_q : ∀ n, zN n q = z q := fun n ↦ (hzN_spec n).2.2
      have hz_mono : ∀ {m n : ℕ}, m ≤ n → ∀ φ ∈ Icc p q, zN m φ ≤ zN n φ := fun {m n} hmn ↦ by
        have hc_le : c_seq m ≤ c_seq n := by
          dsimp [c_seq]; linarith [one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1)]
        exact singularFlux_mono_speed hpq.le hc_le hdg_nn (hzN_spec m).1 (hzN_spec m).2.1
          (hzN_spec n).1 (hzN_spec n).2.1 (by rw [hzN_q m, hzN_q n])
      have hz_le_z : ∀ n : ℕ, ∀ φ ∈ Icc p q, zN n φ ≤ z φ := fun n ↦
        singularFlux_mono_speed hpq.le (hc_seq_lt n).le hdg_nn (hzN_spec n).1 (hzN_spec n).2.1
          hzc hz (hzN_q n).le
      let z_lim : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, zN n φ
      have hz_tend : ∀ φ ∈ Icc p q, Tendsto (fun n ↦ zN n φ) atTop (𝓝 (z_lim φ)) := fun φ hφ ↦
        tendsto_atTop_ciSup (fun m n hmn ↦ hz_mono hmn φ hφ)
          ⟨z φ, by rintro _ ⟨n, rfl⟩; exact hz_le_z n φ hφ⟩
      obtain ⟨B0, _, hB0⟩ := compact_abs_bound (hzN_spec 0).1
      obtain ⟨hlim_cont, hlim_sol⟩ := singularFlux_of_tendsto hpq hh hD hg hc_seq_tend
        (fun n ↦ ⟨(hzN_spec n).1, (hzN_spec n).2.1⟩) hz_tend
        ⟨B0, fun n φ hφ ↦ by linarith [(abs_le.mp (hB0 φ hφ)).1, hz_mono (Nat.zero_le n) φ hφ]⟩
        (singularFlux_neg_ab_of_le hzc (fun φ hφ ↦ (hz φ hφ).1) hz_le_z)
      have heq_z := eqOn_of_singularFlux_right_eq hpq.le hdg_nn hlim_cont hlim_sol hzc hz
        (tendsto_nhds_unique (hz_tend q (right_mem_Icc.mpr hpq.le))
          (by simpa only [hzN_q] using tendsto_const_nhds))
      have hr_Icc : r ∈ Icc p q := ⟨hr.1.le, (hr.2.trans_le (min_le_left _ _)).le⟩
      have hr_tend : Tendsto (fun n ↦ zN n r) atTop (𝓝 (z r)) := by
        rw [← heq_z hr_Icc]; exact hz_tend r hr_Icc
      obtain ⟨n, _, hn_v⟩ := ((hc_seq_tend.eventually (Ioi_mem_nhds
        (sub_lt_self c_star (by positivity : 0 < ε / 8)))).and
        (hr_tend.eventually (Ioi_mem_nhds hv_lt_zr))).exists
      have hr_lt_q : r < q := hr.2.trans_le (min_le_left _ _)
      have hle_zn := le_of_singularFlux_barrier_right hr.1.le
        (fun φ hφ ↦ hdg_nn φ ⟨hφ.1, hφ.2.trans hr_lt_q⟩)
        (w' := fun _ ↦ M₁) (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (fun φ hφ ↦ mul_neg_of_neg_of_pos hM₁_neg (sub_pos.mpr hφ.1))
        (fun φ _ ↦ (((hasDerivAt_id φ).sub_const p).const_mul M₁).congr_deriv (by ring))
        (fun φ hφ ↦ by
          obtain ⟨hh_lt, hdg_lt⟩ := hu0 ⟨hφ.1, (hφ.2.trans hr.2).trans_le (min_le_right _ _)⟩
          have hdiv_lt : -(D φ * g φ / v φ) < ε / 16 := by
            rw [show -(D φ * g φ / v φ) = (D φ * g φ / (φ - p)) / (-M₁) by
              dsimp [v]; field_simp [(sub_pos.mpr hφ.1).ne', hM₁_neg.ne],
              div_lt_iff₀ (neg_pos.mpr hM₁_neg)]
            exact hdg_lt.trans_le (min_le_right _ _)
          dsimp [M₁]; linarith)
        ((hzN_spec n).1.mono (Icc_subset_Icc_right hr_lt_q.le))
        (fun φ hφ ↦ (hzN_spec n).2.1 φ ⟨hφ.1, hφ.2.trans hr_lt_q⟩) hn_v.le
      have hzp_n_ge : 0 ≤ zN n p := by
        have h1 := hle_zn p (left_mem_Icc.mpr hr.1.le)
        simp only [Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, mul_zero] at h1; exact h1
      have hzp_n_le := singularFlux_nonpos_Icc hpq (hzN_spec n).1
        (fun t ht ↦ ((hzN_spec n).2.1 t ht).1) p (left_mem_Icc.mpr hpq.le)
      exact hc_thresh (c_seq n) (hc_seq_lt n) ⟨zN n, (hzN_spec n).1, (hzN_spec n).2.1,
        le_antisymm hzp_n_le hzp_n_ge, (hzN_q n).symm ▸ hzq⟩
    filter_upwards [Ioo_mem_nhdsGT hpu] with r hr
    exact (hs_le_L r hr).trans_lt (by dsimp [L]; linarith)

end Threshold

end ODE

end
