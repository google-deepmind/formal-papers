/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.SingularComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Singular Inverse-Logarithmic and Left-Dini ODE Comparison for Antitone Functions

This module develops singular left-endpoint blowup comparison principles for antitone,
right-continuous functions satisfying upper left-Dini differential inequalities, together with
inverse-logarithmic and shifted-Riccati universal upper bounds:

1. **Left-Dini antitone singular endpoint-blowup comparison**: if `y` is antitone on `[t₀, T)`
   and right-continuous on `(t₀, T)`, `Φ` is continuous and differentiable on `(t₀, T)` with
   `Φ(t) → +∞` as `t ↘ t₀`, and `limsup_{s → t⁻} (y(t) - y(s)) / (t - s) ≤ Φ'(t)` whenever
   `Φ(t) < y(t)`, then `y(t) ≤ Φ(t)` on `(t₀, T)`
   (`ODE.le_of_limsup_slope_left_le_of_tendsto_atTop`), together with the continuous/differentiable
   specialization (`ODE.le_of_deriv_le_of_tendsto_atTop_of_antitone`).
2. **Weighted shifted-Riccati comparison barrier**: for `ε > 0`, positive rate weight `w ≥ 0`,
   and positive antiderivative `I` with `I' = w` and `I(t) → 0⁺` as `t ↘ t₀`, solutions of
   `D⁻ y(t) ≤ -w(t) (ε y(t) - 1)²` when `y(t) > 1 / ε` obey `y(t) ≤ 1 / ε + 1 / (ε² I(t))`
   (`ODE.le_inv_add_inv_mul_of_antitone`, `ODE.le_inv_add_inv_mul`).
3. **Inverse-logarithmic and zero-left-endpoint bounds**: when `t₀ > 0` and
   `D⁻ y(t) ≤ -(ε y(t) - 1)² / (2 t)` above `1 / ε`, one gets
   `y(t) ≤ 1 / ε + 2 / (ε² log(t / t₀))` (`ODE.le_inv_add_two_div_sq_mul_log_of_antitone`,
   `ODE.le_inv_add_two_div_sq_mul_log`); letting `t₀' ↘ 0` under antitonicity on `(0, T]` forces
   the flat ceiling `y(t) ≤ 1 / ε` (`ODE.le_inv_of_antitone_zero_left`,
   `ODE.le_inv_of_antitone_zero_left_Ioc`).
4. **Constant-damping shifted Riccati bounds**: for `κ > 0`, `ε > 0`, and
   `D⁻ y(t) ≤ -κ (ε y(t) - 1)²` above `1 / ε`, solutions obey
   `y(t) ≤ 1 / ε + 1 / (ε² κ (t - t₀))` on both `[t₀, T)` (`ODE.le_inv_add_inv_mul_sub_of_antitone`)
   and `(0, T]` when `t₀ = 0` (`ODE.le_inv_add_inv_mul_sub_of_antitone_zero_left`), alongside
   differentiable counterparts.
5. **Non-vacuity and sharpness witnesses**: exact logarithmic saturation profile
   `1 / ε + 2 / (ε² log(t / a))` and sharpness of the constant `2`, `κ = 0` sharpness
   counterexample, a genuinely discontinuous antitone right-continuous trajectory on `[0, 2)`,
   and flat-ceiling saturation at `t₀ = 0`.

## Main declarations

* `ODE.le_of_limsup_slope_left_le_of_tendsto_atTop`,
  `ODE.le_of_limsup_ereal_slope_left_le_of_tendsto_atTop`,
  `ODE.le_of_deriv_le_of_tendsto_atTop_of_antitone`: left-Dini (real and `EReal`) and derivative
  comparison for antitone right-continuous functions against singular barriers.
* `ODE.le_inv_add_inv_mul_of_antitone`, `ODE.le_inv_add_inv_mul_of_antitone_ereal`,
  `ODE.le_inv_add_inv_mul`: general weighted shifted-Riccati comparison bounds.
* `ODE.le_inv_add_two_div_sq_mul_log_of_antitone`,
  `ODE.le_inv_add_two_div_sq_mul_log_of_antitone_ereal`,
  `ODE.le_inv_add_two_div_sq_mul_log`: inverse-logarithmic comparison bounds.
* `ODE.le_inv_of_antitone_zero_left`, `ODE.le_inv_of_antitone_zero_left_Ioo`,
  `ODE.le_inv_of_antitone_zero_left_Ioc`, `ODE.le_inv_of_antitone_zero_left_ereal`,
  `ODE.le_inv_of_antitone_zero_left_ereal_Ioo`, `ODE.le_inv_of_antitone_zero_left_ereal_Ioc`,
  `ODE.le_inv_of_deriv_zero_left`: flat ceiling `1 / ε` from `t₀ = 0`.
* `ODE.le_inv_add_inv_mul_sub_of_antitone`, `ODE.le_inv_add_inv_mul_sub_of_antitone_ereal`,
  `ODE.le_inv_add_inv_mul_sub_of_antitone_zero_left`,
  `ODE.le_inv_add_inv_mul_sub_of_antitone_zero_left_ereal`, `ODE.le_inv_add_inv_mul_sub`,
  `ODE.le_inv_add_inv_mul_sub_zero_left`: shifted Riccati bounds.
* `ODE.exists_inv_log_exact_solution_witness`, `ODE.inv_log_constant_two_sharp`,
  `ODE.exists_inv_add_inv_mul_sub_zero_kappa_sharpness`,
  `ODE.exists_inv_add_inv_mul_sub_discontinuous_witness`,
  `ODE.exists_inv_zero_left_saturation_witness`: non-vacuity and sharpness witnesses.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ODE

/-! ### 1. Left-Dini antitone singular endpoint-blowup ODE comparison -/

/-- Rewrites the two-point difference quotient `(f t - f s) / (t - s)` as `slope f t s`. -/
private lemma sub_div_sub_eq_slope (f : ℝ → ℝ) (t s : ℝ) :
    (f t - f s) / (t - s) = slope f t s := by
  rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Core contradiction extraction for left-Dini antitone singular endpoint-blowup comparison:
if `y` is antitone on `[t₀, T)` and right-continuous on `(t₀, T)`, `Φ` is continuous and
differentiable on `(t₀, T)` with `Φ(t) → +∞` as `t ↘ t₀`, and `Φ t₁ < y t₁` at `t₁ ∈ (t₀, T)`,
then there exist `r ∈ (t₀, T)` and `δ > 0` with `Φ r < y r` and
`∀ᶠ s in 𝓝[<] r, Φ' r + δ / 2 ≤ (y r - y s) / (r - s)`. -/
private lemma exists_left_slope_gt_of_not_le {t₀ T : ℝ} {y Φ Φ' : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) (hnot : Φ t₁ < y t₁) :
    ∃ r ∈ Ioo t₀ T, ∃ δ > 0, Φ r < y r ∧
      ∀ᶠ s in 𝓝[<] r, Φ' r + δ / 2 ≤ (y r - y s) / (r - s) := by
  have ht₀_mem : t₀ ∈ Ico t₀ T := ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hev_Ioo : ∀ᶠ s in 𝓝[>] t₀, s ∈ Ioo t₀ t₁ := Ioo_mem_nhdsGT ht₁.1
  obtain ⟨s₀, hs₀_Ioo, hs₀_ge⟩ :=
    (hev_Ioo.and (hΦ_blow.eventually (eventually_ge_atTop (y t₀)))).exists
  have hs₀_Ico : s₀ ∈ Ico t₀ T := ⟨hs₀_Ioo.1.le, hs₀_Ioo.2.trans ht₁.2⟩
  have hs₀_le : y s₀ ≤ Φ s₀ := (hy_anti ht₀_mem hs₀_Ico hs₀_Ioo.1.le).trans hs₀_ge
  let S : Set ℝ := {s ∈ Icc s₀ t₁ | y s ≤ Φ s}
  have hS_ne : S.Nonempty := ⟨s₀, ⟨le_rfl, hs₀_Ioo.2.le⟩, hs₀_le⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let sstar : ℝ := sSup S
  have hs₀_le_sstar : s₀ ≤ sstar := le_csSup hS_bdd ⟨⟨le_rfl, hs₀_Ioo.2.le⟩, hs₀_le⟩
  have hsstar_le_t₁ : sstar ≤ t₁ := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hsstar_Ioo : sstar ∈ Ioo t₀ T :=
    ⟨hs₀_Ioo.1.trans_le hs₀_le_sstar, hsstar_le_t₁.trans_lt ht₁.2⟩
  have hsstar_Ico : sstar ∈ Ico t₀ T := Ioo_subset_Ico_self hsstar_Ioo
  have hsstar_le : y sstar ≤ Φ sstar := by
    by_contra hlt_star
    push Not at hlt_star
    have hΦ_at : ContinuousAt Φ sstar := hΦ_cont.continuousAt (isOpen_Ioo.mem_nhds hsstar_Ioo)
    have hΦ_nhds : ∀ᶠ s in 𝓝 sstar, Φ s < y sstar := hΦ_at.tendsto (Iio_mem_nhds hlt_star)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hΦ_nhds
    obtain ⟨s, hs_S, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self sstar hδ₁_pos)
    have hs_le : s ≤ sstar := le_csSup hS_bdd hs_S
    have hs_dist : dist s sstar < δ₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hs_Ico : s ∈ Ico t₀ T :=
      ⟨hs₀_Ioo.1.le.trans hs_S.1.1, hs_S.1.2.trans_lt ht₁.2⟩
    have hy_ge : y sstar ≤ y s := hy_anti hs_Ico hsstar_Ico hs_le
    have hΦ_lt : Φ s < y sstar := hδ₁_ball hs_dist
    linarith [hy_ge, hs_S.2, hΦ_lt]
  have hsstar_lt : sstar < t₁ := lt_of_le_of_ne hsstar_le_t₁ fun hEq ↦ by
    have : y t₁ ≤ Φ t₁ := hEq ▸ hsstar_le
    linarith
  have hgt_on : ∀ s ∈ Ioc sstar t₁, Φ s < y s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_S : s ∈ S := ⟨⟨hs₀_le_sstar.trans hs.1.le, hs.2⟩, hle⟩
    exact hs.1.not_ge (le_csSup hS_bdd hs_S)
  let δ : ℝ := (y t₁ - Φ t₁) / (2 * (t₁ - sstar))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hnot) (mul_pos two_pos (sub_pos.mpr hsstar_lt))
  have hδ_mul : δ * (t₁ - sstar) = (y t₁ - Φ t₁) / 2 := by
    dsimp only [δ]
    field_simp [(sub_pos.mpr hsstar_lt).ne']
  let g : ℝ → ℝ := fun s ↦ y s - Φ s - δ * (s - sstar)
  have hg_sstar : g sstar ≤ 0 := by
    dsimp only [g]
    linarith [hsstar_le]
  have hg_t₁ : 0 < g t₁ := by
    dsimp only [g]
    linarith [hδ_mul, hnot]
  let R : Set ℝ := {s ∈ Icc sstar t₁ | g t₁ ≤ g s}
  have hR_ne : R.Nonempty := ⟨t₁, ⟨hsstar_lt.le, le_rfl⟩, le_rfl⟩
  have hR_bdd : BddBelow R := ⟨sstar, fun _ hs ↦ hs.1.1⟩
  let r : ℝ := sInf R
  have hr_ge_sstar : sstar ≤ r := le_csInf hR_ne fun _ hs ↦ hs.1.1
  have hr_le_t₁ : r ≤ t₁ := csInf_le hR_bdd ⟨⟨hsstar_lt.le, le_rfl⟩, le_rfl⟩
  have hr_Ioo : r ∈ Ioo t₀ T :=
    ⟨hsstar_Ioo.1.trans_le hr_ge_sstar, hr_le_t₁.trans_lt ht₁.2⟩
  have hgr_ge : g t₁ ≤ g r := by
    by_contra hlt_r
    push Not at hlt_r
    have hy_rc : ContinuousWithinAt y (Ici r) r := hy_rcont r hr_Ioo
    have hΦ_rc : ContinuousWithinAt Φ (Ici r) r :=
      (hΦ_cont.continuousAt (isOpen_Ioo.mem_nhds hr_Ioo)).continuousWithinAt
    have hlin_rc : ContinuousWithinAt (fun s ↦ δ * (s - sstar)) (Ici r) r :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
    have hg_rc : ContinuousWithinAt g (Ici r) r := (hy_rc.sub hΦ_rc).sub hlin_rc
    have hev_lt : ∀ᶠ s in 𝓝[Ici r] r, g s < g t₁ := hg_rc.tendsto (Iio_mem_nhds hlt_r)
    obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
    have hlow : ∀ s ∈ R, r + ε₁ ≤ s := by
      intro s hs_R
      by_contra hlt_eps
      push Not at hlt_eps
      have hs_ge_r : r ≤ s := csInf_le hR_bdd hs_R
      have hs_ball : s ∈ Metric.ball r ε₁ ∩ Ici r := by
        refine ⟨?_, hs_ge_r⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact (hε₁_ball hs_ball).not_ge hs_R.2
    have hr_le_add : r + ε₁ ≤ r := le_csInf hR_ne hlow
    linarith
  have hr_gt_sstar : sstar < r := lt_of_le_of_ne hr_ge_sstar fun hEq ↦ by
    have : g t₁ ≤ g sstar := hEq ▸ hgr_ge
    linarith [hg_sstar, hg_t₁]
  have hr_lt_Φy : Φ r < y r := hgt_on r ⟨hr_gt_sstar, hr_le_t₁⟩
  have hg_lt_on : ∀ s ∈ Ico sstar r, g s < g r := by
    intro s hs
    have hs_not_R : s ∉ R := fun hs_R ↦ hs.2.not_ge (csInf_le hR_bdd hs_R)
    have hs_Icc : s ∈ Icc sstar t₁ := ⟨hs.1, hs.2.le.trans hr_le_t₁⟩
    have hgs_lt : g s < g t₁ := by
      by_contra hge
      push Not at hge
      exact hs_not_R ⟨hs_Icc, hge⟩
    exact hgs_lt.trans_le hgr_ge
  have hslope_lt : ∀ s ∈ Ico sstar r,
      (Φ r - Φ s) / (r - s) + δ < (y r - y s) / (r - s) := by
    intro s hs
    have hgs := hg_lt_on s hs
    dsimp only [g] at hgs
    have hrs : 0 < r - s := sub_pos.mpr hs.2
    have hnum : Φ r - Φ s + δ * (r - s) < y r - y s := by linarith
    rw [← div_lt_div_iff_of_pos_right hrs] at hnum
    have hrew : (Φ r - Φ s + δ * (r - s)) / (r - s) = (Φ r - Φ s) / (r - s) + δ := by
      field_simp [hrs.ne']
    linarith
  have hΦ_tendsto : Tendsto (fun s ↦ (Φ r - Φ s) / (r - s) + δ) (𝓝[<] r) (𝓝 (Φ' r + δ)) := by
    have h1 : Tendsto (slope Φ r) (𝓝[<] r) (𝓝 (Φ' r)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hΦ_deriv r hr_Ioo)).1
    have h2 : Tendsto (fun s ↦ (Φ r - Φ s) / (r - s)) (𝓝[<] r) (𝓝 (Φ' r)) := by
      simpa only [sub_div_sub_eq_slope] using h1
    exact h2.add tendsto_const_nhds
  have hev_lb : ∀ᶠ s in 𝓝[<] r, Φ' r + δ / 2 ≤ (y r - y s) / (r - s) := by
    have hmem1 : ∀ᶠ s in 𝓝[<] r, s ∈ Ioo sstar r := Ioo_mem_nhdsLT hr_gt_sstar
    have hmem2 : ∀ᶠ s in 𝓝[<] r, Φ' r + δ / 2 < (Φ r - Φ s) / (r - s) + δ :=
      hΦ_tendsto (Ioi_mem_nhds (by linarith))
    filter_upwards [hmem1, hmem2] with s hs_Ioo hs_gt
    exact (hs_gt.trans (hslope_lt s (Ioo_subset_Ico_self hs_Ioo))).le
  exact ⟨r, hr_Ioo, δ, hδ_pos, hr_lt_Φy, hev_lb⟩

/-- **Left-Dini antitone right-continuous singular endpoint-blowup ODE comparison.**
If `y` is antitone on `[t₀, T)` and right-continuous on `(t₀, T)`, `Φ` is continuous and
differentiable on `(t₀, T)` with `Φ(t) → +∞` as `t ↘ t₀`, and
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ Φ' t` whenever `Φ t < y t`, then
`y t ≤ Φ t` for every `t ∈ (t₀, T)`. -/
theorem le_of_limsup_slope_left_le_of_tendsto_atTop {t₀ T : ℝ} {y Φ Φ' : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ Φ' t) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t := by
  intro t₁ ht₁
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_Ioo, δ, _, hr_lt_Φy, hev_lb⟩ :=
    exists_left_slope_gt_of_not_le hy_anti hy_rcont hΦ_cont hΦ_deriv hΦ_blow ht₁ hnot
  have hr_Ico : r ∈ Ico t₀ T := Ioo_subset_Ico_self hr_Ioo
  have hfreq_lb : ∃ᶠ s in 𝓝[<] r, Φ' r + δ / 2 ≤ (y r - y s) / (r - s) := hev_lb.frequently
  have hbdd_ub : (𝓝[<] r).IsBoundedUnder (· ≤ ·) (fun s ↦ (y r - y s) / (r - s)) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hr_Ioo.1] with s hs
    have hs_Ico : s ∈ Ico t₀ T := ⟨hs.1.le, hs.2.trans hr_Ioo.2⟩
    have hy_le : y r ≤ y s := hy_anti hs_Ico hr_Ico hs.2.le
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_le) (sub_pos.mpr hs.2).le
  have hlimsup_ge : Φ' r + δ / 2 ≤ Filter.limsup (fun s ↦ (y r - y s) / (r - s)) (𝓝[<] r) :=
    Filter.le_limsup_of_frequently_le hfreq_lb hbdd_ub
  have hlimsup_le : Filter.limsup (fun s ↦ (y r - y s) / (r - s)) (𝓝[<] r) ≤ Φ' r :=
    hcomp r hr_Ioo hr_lt_Φy
  linarith

/-- **`EReal`-valued left-Dini antitone singular endpoint-blowup ODE comparison.**
Same comparison principle as `ODE.le_of_limsup_slope_left_le_of_tendsto_atTop`, but taking the
`EReal`-valued `Filter.limsup` so no a priori lower-boundedness of difference quotients near `t⁻`
is required. -/
theorem le_of_limsup_ereal_slope_left_le_of_tendsto_atTop {t₀ T : ℝ} {y Φ Φ' : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        (Φ' t : EReal)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t := by
  intro t₁ ht₁
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_Ioo, δ, _, hr_lt_Φy, hev_lb⟩ :=
    exists_left_slope_gt_of_not_le hy_anti hy_rcont hΦ_cont hΦ_deriv hΦ_blow ht₁ hnot
  have hfreq : ∃ᶠ s in 𝓝[<] r,
      ((Φ' r + δ / 2 : ℝ) : EReal) ≤ (((y r - y s) / (r - s) : ℝ) : EReal) :=
    (hev_lb.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs).frequently
  have hge : ((Φ' r + δ / 2 : ℝ) : EReal) ≤
      Filter.limsup (fun s ↦ (((y r - y s) / (r - s) : ℝ) : EReal)) (𝓝[<] r) :=
    Filter.le_limsup_of_frequently_le hfreq
  have hle_r : Φ' r + δ / 2 ≤ Φ' r :=
    EReal.coe_le_coe_iff.mp (hge.trans (hcomp r hr_Ioo hr_lt_Φy))
  linarith

/-- **Differentiable specialization of left-Dini antitone singular endpoint-blowup comparison.**
If `y` is antitone and continuous on `[t₀, T)` with derivative `y'` on `(t₀, T)`, `Φ` is
continuous and differentiable on `(t₀, T)` with `Φ(t) → +∞` as `t ↘ t₀`, and `y'(t) ≤ Φ'(t)`
whenever `Φ(t) < y(t)`, then `y(t) ≤ Φ(t)` for every `t ∈ (t₀, T)`. -/
theorem le_of_deriv_le_of_tendsto_atTop_of_antitone {t₀ T : ℝ} {y Φ y' Φ' : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t → y' t ≤ Φ' t) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t := by
  refine le_of_limsup_slope_left_le_of_tendsto_atTop hy_anti ?_ hΦ_cont hΦ_deriv hΦ_blow ?_
  · intro t ht
    have hnhds : Ico t₀ T ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
    exact (hy_cont.continuousAt hnhds).continuousWithinAt
  · intro t ht hlt
    have htend : Tendsto (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) (𝓝 (y' t)) := by
      simpa only [sub_div_sub_eq_slope] using
        (hasDerivAt_iff_tendsto_slope_left_right.mp (hy_deriv t ht)).1
    exact htend.limsup_eq.le.trans (hcomp t ht hlt)

/-! ### 2. Weighted shifted-Riccati comparison barrier -/

/-- Barrier construction for weighted shifted-Riccati comparison on `(t₀, T)`. -/
private lemma weighted_riccati_barrier_props {t₀ T ε : ℝ} {I w : ℝ → ℝ}
    (ht₀T : t₀ < T) (hε : 0 < ε)
    (hI_pos : ∀ t ∈ Ioo t₀ T, 0 < I t)
    (hw_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ w t)
    (hI_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt I (w t) t)
    (hI_tendsto : Tendsto I (𝓝[>] t₀) (𝓝 0)) :
    let Φ : ℝ → ℝ := fun t ↦ 1 / ε + 1 / (ε ^ 2 * I t)
    let Φ' : ℝ → ℝ := fun t ↦ -w t / (ε ^ 2 * (I t) ^ 2)
    ContinuousOn Φ (Ioo t₀ T) ∧ (∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t) ∧
      Tendsto Φ (𝓝[>] t₀) atTop ∧
      (∀ t ∈ Ioo t₀ T, ∀ u : ℝ, Φ t < u → 1 / ε < u ∧ -w t * (ε * u - 1) ^ 2 ≤ Φ' t) := by
  intro Φ Φ'
  have hI_cont : ContinuousOn I (Ioo t₀ T) := fun t ht ↦
    (hI_deriv t ht).continuousAt.continuousWithinAt
  have hΦ_cont : ContinuousOn Φ (Ioo t₀ T) := by
    refine continuousOn_const.add ?_
    refine continuousOn_const.div (continuousOn_const.mul hI_cont) fun t ht ↦ ?_
    exact mul_ne_zero (sq_pos_of_pos hε).ne' (hI_pos t ht).ne'
  have hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have hden_ne : ε ^ 2 * I t ≠ 0 := mul_ne_zero (sq_pos_of_pos hε).ne' (hI_pos t ht).ne'
    have hmul := (hI_deriv t ht).const_mul (ε ^ 2)
    have hadd := (hmul.inv hden_ne).const_add (1 / ε)
    refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Φ, one_div, Pi.inv_apply])).congr_deriv ?_
    change -(ε ^ 2 * w t) / (ε ^ 2 * I t) ^ 2 = -w t / (ε ^ 2 * (I t) ^ 2)
    field_simp [hε.ne', (hI_pos t ht).ne']
  have hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop := by
    have hden_gt : Tendsto (fun t ↦ ε ^ 2 * I t) (𝓝[>] t₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [mul_zero] using hI_tendsto.const_mul (ε ^ 2)
      · filter_upwards [Ioo_mem_nhdsGT ht₀T] with t ht
        exact mul_pos (sq_pos_of_pos hε) (hI_pos t ht)
    have hinv : Tendsto (fun t ↦ 1 / (ε ^ 2 * I t)) (𝓝[>] t₀) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hden_gt).congr fun t ↦ (one_div (ε ^ 2 * I t)).symm
    exact tendsto_const_nhds.add_atTop hinv
  refine ⟨hΦ_cont, hΦ_deriv, hΦ_blow, fun t ht u hlt ↦ ?_⟩
  have hI_t : 0 < I t := hI_pos t ht
  have hinv_pos : 0 < 1 / (ε ^ 2 * I t) := one_div_pos.mpr (mul_pos (sq_pos_of_pos hε) hI_t)
  have hΦ_gt : 1 / ε < Φ t := by dsimp only [Φ]; linarith
  have hu_gt : 1 / ε < u := hΦ_gt.trans hlt
  have hdiff_lt : 0 < ε * Φ t - 1 := by
    have h1 : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
    dsimp only [Φ]
    nlinarith [hinv_pos, hε]
  have hdiff_lt' : ε * Φ t - 1 < ε * u - 1 := by nlinarith [hlt, hε]
  have hsq_le : (ε * Φ t - 1) ^ 2 ≤ (ε * u - 1) ^ 2 := by nlinarith
  have hΦ_id : -w t * (ε * Φ t - 1) ^ 2 = Φ' t := by
    dsimp only [Φ, Φ']
    field_simp [hε.ne', hI_t.ne']
    ring
  refine ⟨hu_gt, ?_⟩
  rw [← hΦ_id]
  nlinarith [hw_nonneg t ht, hsq_le]

/-- **Weighted shifted-Riccati comparison for antitone right-continuous functions.**
Let `ε > 0`, and let `I, w : ℝ → ℝ` satisfy `0 < I(t)`, `0 ≤ w(t)`, and `HasDerivAt I (w t) t` on
`(t₀, T)` with `I(t) → 0` as `t ↘ t₀`. If `y` is antitone on `[t₀, T)`, right-continuous on
`(t₀, T)`, and satisfies
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -w t * (ε * y t - 1) ^ 2`
whenever `1 / ε < y t`, then `y t ≤ 1 / ε + 1 / (ε ^ 2 * I t)` for every `t ∈ (t₀, T)`. -/
theorem le_inv_add_inv_mul_of_antitone {t₀ T ε : ℝ} {y I w : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hI_pos : ∀ t ∈ Ioo t₀ T, 0 < I t)
    (hw_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ w t)
    (hI_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt I (w t) t)
    (hI_tendsto : Tendsto I (𝓝[>] t₀) (𝓝 0))
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -w t * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * I t) := by
  rcases le_or_gt T t₀ with hT | ht₀T
  · intro t ht; linarith [ht.1, ht.2, hT]
  obtain ⟨hΦ_cont, hΦ_deriv, hΦ_blow, hcomp_aux⟩ :=
    weighted_riccati_barrier_props ht₀T hε hI_pos hw_nonneg hI_deriv hI_tendsto
  exact le_of_limsup_slope_left_le_of_tendsto_atTop hy_anti hy_rcont hΦ_cont hΦ_deriv hΦ_blow
    fun t ht hlt ↦
      let ⟨hy_gt, hmul_le⟩ := hcomp_aux t ht (y t) hlt
      (hineq t ht hy_gt).trans hmul_le

/-- **`EReal`-valued weighted shifted-Riccati comparison for antitone right-continuous functions.**
Counterpart of `ODE.le_inv_add_inv_mul_of_antitone` using `EReal`-valued `Filter.limsup`. -/
theorem le_inv_add_inv_mul_of_antitone_ereal {t₀ T ε : ℝ} {y I w : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hI_pos : ∀ t ∈ Ioo t₀ T, 0 < I t)
    (hw_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ w t)
    (hI_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt I (w t) t)
    (hI_tendsto : Tendsto I (𝓝[>] t₀) (𝓝 0))
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-w t * (ε * y t - 1) ^ 2 : ℝ) : EReal)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * I t) := by
  rcases le_or_gt T t₀ with hT | ht₀T
  · intro t ht; linarith [ht.1, ht.2, hT]
  obtain ⟨hΦ_cont, hΦ_deriv, hΦ_blow, hcomp_aux⟩ :=
    weighted_riccati_barrier_props ht₀T hε hI_pos hw_nonneg hI_deriv hI_tendsto
  exact le_of_limsup_ereal_slope_left_le_of_tendsto_atTop hy_anti hy_rcont hΦ_cont hΦ_deriv hΦ_blow
    fun t ht hlt ↦
      let ⟨hy_gt, hmul_le⟩ := hcomp_aux t ht (y t) hlt
      (hineq t ht hy_gt).trans (EReal.coe_le_coe_iff.mpr hmul_le)

/-- **Weighted shifted-Riccati comparison for continuous differentiable functions.**
Differentiable counterpart of `ODE.le_inv_add_inv_mul_of_antitone` for `ContinuousOn y (Ico t₀ T)`
and `HasDerivAt y (y' t) t`, requiring no antitonicity of `y`. -/
theorem le_inv_add_inv_mul {t₀ T ε : ℝ} {y y' I w : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hI_pos : ∀ t ∈ Ioo t₀ T, 0 < I t)
    (hw_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ w t)
    (hI_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt I (w t) t)
    (hI_tendsto : Tendsto I (𝓝[>] t₀) (𝓝 0))
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t → y' t ≤ -w t * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * I t) := by
  rcases le_or_gt T t₀ with hT | ht₀T
  · intro t ht; linarith [ht.1, ht.2, hT]
  obtain ⟨hΦ_cont, hΦ_deriv, hΦ_blow, hcomp_aux⟩ :=
    weighted_riccati_barrier_props ht₀T hε hI_pos hw_nonneg hI_deriv hI_tendsto
  exact le_of_deriv_le_of_tendsto_atTop hy_cont hΦ_cont hy_deriv hΦ_deriv hΦ_blow
    fun t ht hlt ↦
      let ⟨hy_gt, hmul_le⟩ := hcomp_aux t ht (y t) hlt
      (hineq t ht hy_gt).trans hmul_le

/-! ### 3. Inverse-logarithmic and zero-left-endpoint comparison bounds -/

/-- Auxiliary calculus verification for `I(t) = Real.log (t / t₀) / 2` and `w(t) = 1 / (2 * t)`. -/
private lemma half_log_div_pos {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) :
    0 < Real.log (t / t₀) / 2 :=
  half_pos (Real.log_pos ((one_lt_div ht₀).mpr ht))

private lemma half_log_div_hasDerivAt {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ Real.log (s / t₀) / 2) (1 / (2 * t)) t := by
  have ht_pos : 0 < t := ht₀.trans ht
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / t₀) (1 / t₀) t :=
    (hasDerivAt_id' t).div_const t₀
  have hlog := hdiv.log (div_ne_zero ht_pos.ne' ht₀.ne')
  refine (hlog.div_const 2).congr_deriv ?_
  field_simp [ht_pos.ne', ht₀.ne']

private lemma half_log_div_tendsto_zero {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (fun s ↦ Real.log (s / t₀) / 2) (𝓝[>] t₀) (𝓝 0) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ Real.log (s / t₀) / 2) t₀ := by
    have hdiv : ContinuousAt (fun s : ℝ ↦ s / t₀) t₀ := continuousAt_id.div_const t₀
    have hval : t₀ / t₀ ≠ 0 := div_ne_zero ht₀.ne' ht₀.ne'
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ s / t₀) (g := Real.log)
      (Real.continuousAt_log hval) hdiv).div_const 2
  have hval0 : Real.log (t₀ / t₀) / 2 = 0 := by simp [div_self ht₀.ne']
  simpa only [hval0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma le_inv_of_forall_le_inv_add_log {t ε : ℝ} {y : ℝ → ℝ}
    (ht : 0 < t) (hε : 0 < ε)
    (hbound : ∀ t₀' ∈ Ioo 0 t, y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀'))) :
    y t ≤ 1 / ε := by
  have hev_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / s)) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with t₀' ht₀'
    exact hbound t₀' ht₀'
  have htend_div : Tendsto (fun s : ℝ ↦ t / s) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
  have htend_log : Tendsto (fun s : ℝ ↦ ε ^ 2 * Real.log (t / s)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp htend_div).const_mul_atTop (sq_pos_of_pos hε)
  have htend_rhs : Tendsto (fun s : ℝ ↦ 1 / ε + 2 / (ε ^ 2 * Real.log (t / s)))
      (𝓝[>] 0) (𝓝 (1 / ε)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend_log)
  exact ge_of_tendsto htend_rhs hev_bound

/-- **Inverse-logarithmic ODE comparison for antitone right-continuous functions.**
If `0 < t₀`, `0 < ε`, `y` is antitone on `[t₀, T)` and right-continuous on `(t₀, T)`, and
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)`
whenever `1 / ε < y t` on `(t₀, T)`, then
`y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀))` for all `t ∈ (t₀, T)`. -/
theorem le_inv_add_two_div_sq_mul_log_of_antitone {t₀ T ε : ℝ} {y : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by
  have hbound := le_inv_add_inv_mul_of_antitone
    (I := fun s ↦ Real.log (s / t₀) / 2) (w := fun s ↦ 1 / (2 * s))
    hε hy_anti hy_rcont
    (fun t ht ↦ half_log_div_pos ht₀ ht.1)
    (fun t ht ↦ (div_pos one_pos (mul_pos two_pos (ht₀.trans ht.1))).le)
    (fun t ht ↦ half_log_div_hasDerivAt ht₀ ht.1)
    (half_log_div_tendsto_zero ht₀)
    (fun t ht hlt ↦ (hineq t ht hlt).trans_eq (by ring))
  intro t ht
  have hrew : 1 / ε + 1 / (ε ^ 2 * (Real.log (t / t₀) / 2)) =
      1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by ring
  exact (hbound t ht).trans_eq hrew

/-- **`EReal`-valued inverse-logarithmic ODE comparison for antitone right-continuous
functions.** Counterpart of `ODE.le_inv_add_two_div_sq_mul_log_of_antitone` for `EReal`-valued
`Filter.limsup`. -/
theorem le_inv_add_two_div_sq_mul_log_of_antitone_ereal {t₀ T ε : ℝ} {y : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-(ε * y t - 1) ^ 2 / (2 * t) : ℝ) : EReal)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by
  have hbound := le_inv_add_inv_mul_of_antitone_ereal
    (I := fun s ↦ Real.log (s / t₀) / 2) (w := fun s ↦ 1 / (2 * s))
    hε hy_anti hy_rcont
    (fun t ht ↦ half_log_div_pos ht₀ ht.1)
    (fun t ht ↦ (div_pos one_pos (mul_pos two_pos (ht₀.trans ht.1))).le)
    (fun t ht ↦ half_log_div_hasDerivAt ht₀ ht.1)
    (half_log_div_tendsto_zero ht₀)
    (fun t ht hlt ↦ (hineq t ht hlt).trans_eq (congrArg ((↑) : ℝ → EReal) (by ring)))
  intro t ht
  have hrew : 1 / ε + 1 / (ε ^ 2 * (Real.log (t / t₀) / 2)) =
      1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by ring
  exact (hbound t ht).trans_eq hrew

/-- **Inverse-logarithmic ODE comparison for continuous differentiable functions.**
If `0 < t₀`, `0 < ε`, `y` is continuous on `[t₀, T)` and differentiable on `(t₀, T)` with
`y' t ≤ -(ε * y t - 1) ^ 2 / (2 * t)` whenever `1 / ε < y t`, then
`y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀))` for all `t ∈ (t₀, T)`. -/
theorem le_inv_add_two_div_sq_mul_log {t₀ T ε : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t → y' t ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by
  have hbound := le_inv_add_inv_mul
    (I := fun s ↦ Real.log (s / t₀) / 2) (w := fun s ↦ 1 / (2 * s))
    hε hy_cont hy_deriv
    (fun t ht ↦ half_log_div_pos ht₀ ht.1)
    (fun t ht ↦ (div_pos one_pos (mul_pos two_pos (ht₀.trans ht.1))).le)
    (fun t ht ↦ half_log_div_hasDerivAt ht₀ ht.1)
    (half_log_div_tendsto_zero ht₀)
    (fun t ht hlt ↦ (hineq t ht hlt).trans_eq (by ring))
  intro t ht
  have hrew : 1 / ε + 1 / (ε ^ 2 * (Real.log (t / t₀) / 2)) =
      1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := by ring
  exact (hbound t ht).trans_eq hrew

/-- **Flat ceiling at `t₀ = 0` on `(0, T)` for inverse-logarithmic comparison.**
Open-interval form of `ODE.le_inv_of_antitone_zero_left`: assuming antitonicity on `Ioo 0 T`
and right-continuity plus `limsup_{s → t⁻} (y t - y s)/(t - s) ≤ -(ε * y t - 1)^2 / (2 * t)` above
`1 / ε` on `(0, T)`, every `t ∈ (0, T)` satisfies `y t ≤ 1 / ε`. -/
theorem le_inv_of_antitone_zero_left_Ioo {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioo 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε := fun t ht ↦
  le_inv_of_forall_le_inv_add_log ht.1 hε fun _ ht₀' ↦
    le_inv_add_two_div_sq_mul_log_of_antitone ht₀'.1 hε
      (hy_anti.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2⟩)
      (fun u hu ↦ hy_rcont u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-- **`EReal`-valued flat ceiling at `t₀ = 0` on `(0, T)` for inverse-logarithmic comparison.** -/
theorem le_inv_of_antitone_zero_left_ereal_Ioo {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioo 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-(ε * y t - 1) ^ 2 / (2 * t) : ℝ) : EReal)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε := fun t ht ↦
  le_inv_of_forall_le_inv_add_log ht.1 hε fun _ ht₀' ↦
    le_inv_add_two_div_sq_mul_log_of_antitone_ereal ht₀'.1 hε
      (hy_anti.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2⟩)
      (fun u hu ↦ hy_rcont u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-- **Flat ceiling `y t ≤ 1 / ε` from `t₀ = 0` on `(0, T]`.**
If `0 < ε`, `y` is antitone on `(0, T]` and right-continuous on `(0, T)`, and
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)`
whenever `1 / ε < y t` on `(0, T)`, then `y t ≤ 1 / ε` for all `t ∈ (0, T)`. -/
theorem le_inv_of_antitone_zero_left {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε :=
  le_inv_of_antitone_zero_left_Ioo hε (hy_anti.mono Ioo_subset_Ioc_self) hy_rcont hineq

/-- **`EReal`-valued flat ceiling `y t ≤ 1 / ε` from `t₀ = 0` on `(0, T]`.** -/
theorem le_inv_of_antitone_zero_left_ereal {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-(ε * y t - 1) ^ 2 / (2 * t) : ℝ) : EReal)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε :=
  le_inv_of_antitone_zero_left_ereal_Ioo hε (hy_anti.mono Ioo_subset_Ioc_self) hy_rcont hineq

/-- **Flat ceiling `y t ≤ 1 / ε` on `(0, T]` including the right endpoint.** -/
theorem le_inv_of_antitone_zero_left_Ioc {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioc 0 T, y t ≤ 1 / ε := by
  have hIoo := le_inv_of_antitone_zero_left hε hy_anti hy_rcont hineq
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hhalf : t / 2 ∈ Ioo 0 t := ⟨half_pos ht.1, half_lt_self ht.1⟩
    exact (hy_anti ⟨half_pos ht.1, (half_lt_self ht.1).le⟩ ht (half_lt_self ht.1).le).trans
      (hIoo (t / 2) hhalf)
  · exact hIoo t ⟨ht.1, hlt⟩

/-- **`EReal`-valued flat ceiling `y t ≤ 1 / ε` on `(0, T]` including the right endpoint.** -/
theorem le_inv_of_antitone_zero_left_ereal_Ioc {T ε : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-(ε * y t - 1) ^ 2 / (2 * t) : ℝ) : EReal)) :
    ∀ t ∈ Ioc 0 T, y t ≤ 1 / ε := by
  have hIoo := le_inv_of_antitone_zero_left_ereal hε hy_anti hy_rcont hineq
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hhalf : t / 2 ∈ Ioo 0 t := ⟨half_pos ht.1, half_lt_self ht.1⟩
    exact (hy_anti ⟨half_pos ht.1, (half_lt_self ht.1).le⟩ ht (half_lt_self ht.1).le).trans
      (hIoo (t / 2) hhalf)
  · exact hIoo t ⟨ht.1, hlt⟩

/-- **Flat ceiling `y t ≤ 1 / ε` from `t₀ = 0` for differentiable functions on `(0, T)`.**
Notice that even without `AntitoneOn`, differentiability and continuity on `(0, T)` yield the
same `1 / ε` bound via `ODE.le_inv_add_two_div_sq_mul_log` applied on `(t₀', T)` as `t₀' ↘ 0`. -/
theorem le_inv_of_deriv_zero_left {T ε : ℝ} {y y' : ℝ → ℝ}
    (hε : 0 < ε)
    (hy_cont : ContinuousOn y (Ioo 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t → y' t ≤ -(ε * y t - 1) ^ 2 / (2 * t)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε := fun t ht ↦
  le_inv_of_forall_le_inv_add_log ht.1 hε fun _ ht₀' ↦
    le_inv_add_two_div_sq_mul_log ht₀'.1 hε
      (hy_cont.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2⟩)
      (fun u hu ↦ hy_deriv u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-! ### 4. Constant-damping shifted Riccati bounds -/

private lemma le_inv_add_inv_mul_of_forall_sub {t κ ε : ℝ} {y : ℝ → ℝ}
    (ht : 0 < t) (hκ : 0 < κ) (hε : 0 < ε)
    (hbound : ∀ t₀' ∈ Ioo 0 t, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀'))) :
    y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * t) := by
  have hev_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - s)) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with t₀' ht₀'
    exact hbound t₀' ht₀'
  have hcont : ContinuousAt (fun s : ℝ ↦ 1 / ε + 1 / (ε ^ 2 * κ * (t - s))) 0 := by
    refine continuousAt_const.add (continuousAt_const.div ?_ ?_)
    · exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
    · rw [sub_zero]
      exact mul_ne_zero (mul_ne_zero (sq_pos_of_pos hε).ne' hκ.ne') ht.ne'
  have htend : Tendsto (fun s : ℝ ↦ 1 / ε + 1 / (ε ^ 2 * κ * (t - s)))
      (𝓝[>] 0) (𝓝 (1 / ε + 1 / (ε ^ 2 * κ * t))) := by
    simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend hev_bound

private lemma kappa_sub_hasDerivAt (t₀ κ t : ℝ) :
    HasDerivAt (fun s ↦ κ * (s - t₀)) κ t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul κ

private lemma kappa_sub_tendsto_zero (t₀ κ : ℝ) :
    Tendsto (fun s : ℝ ↦ κ * (s - t₀)) (𝓝[>] t₀) (𝓝 0) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ κ * (s - t₀)) t₀ :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
  simpa only [sub_self, mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Constant-damping shifted Riccati bound for antitone right-continuous functions.**
For `0 < κ`, `0 < ε`, and any `t₀ : ℝ` (in particular `0 ≤ t₀`), if `y` is antitone on `[t₀, T)`
and right-continuous on `(t₀, T)`, and
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -κ * (ε * y t - 1) ^ 2`
whenever `1 / ε < y t`, then `y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀))` on `(t₀, T)`. -/
theorem le_inv_add_inv_mul_sub_of_antitone {t₀ T κ ε : ℝ} {y : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -κ * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)) := by
  have hbound := le_inv_add_inv_mul_of_antitone
    (I := fun s ↦ κ * (s - t₀)) (w := fun _ ↦ κ)
    hε hy_anti hy_rcont (fun _ ht ↦ mul_pos hκ (sub_pos.mpr ht.1)) (fun _ _ ↦ hκ.le)
    (fun t _ ↦ kappa_sub_hasDerivAt t₀ κ t) (kappa_sub_tendsto_zero t₀ κ) hineq
  intro t ht
  simpa only [mul_assoc] using hbound t ht

/-- **`EReal`-valued constant-damping shifted Riccati bound for antitone right-continuous
functions.** -/
theorem le_inv_add_inv_mul_sub_of_antitone_ereal {t₀ T κ ε : ℝ} {y : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ico t₀ T))
    (hy_rcont : ∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-κ * (ε * y t - 1) ^ 2 : ℝ) : EReal)) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)) := by
  have hbound := le_inv_add_inv_mul_of_antitone_ereal
    (I := fun s ↦ κ * (s - t₀)) (w := fun _ ↦ κ)
    hε hy_anti hy_rcont (fun _ ht ↦ mul_pos hκ (sub_pos.mpr ht.1)) (fun _ _ ↦ hκ.le)
    (fun t _ ↦ kappa_sub_hasDerivAt t₀ κ t) (kappa_sub_tendsto_zero t₀ κ) hineq
  intro t ht
  simpa only [mul_assoc] using hbound t ht

/-- **Zero-left-endpoint `(0, T]` version of `ODE.le_inv_add_inv_mul_sub_of_antitone`.**
If `0 < κ`, `0 < ε`, `y` is antitone on `(0, T]` and right-continuous on `(0, T)`, and
`Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -κ * (ε * y t - 1) ^ 2`
whenever `1 / ε < y t`, then `y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * t)` for all `t ∈ (0, T)`. -/
theorem le_inv_add_inv_mul_sub_of_antitone_zero_left {T κ ε : ℝ} {y : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -κ * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * t) := fun t ht ↦
  le_inv_add_inv_mul_of_forall_sub ht.1 hκ hε fun _ ht₀' ↦
    le_inv_add_inv_mul_sub_of_antitone hκ hε
      (hy_anti.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2.le⟩)
      (fun u hu ↦ hy_rcont u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-- **`EReal`-valued zero-left-endpoint `(0, T]` version of
`ODE.le_inv_add_inv_mul_sub_of_antitone_ereal`.** -/
theorem le_inv_add_inv_mul_sub_of_antitone_zero_left_ereal {T κ ε : ℝ} {y : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_anti : AntitoneOn y (Ioc 0 T))
    (hy_rcont : ∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t →
      Filter.limsup (fun s ↦ (((y t - y s) / (t - s) : ℝ) : EReal)) (𝓝[<] t) ≤
        ((-κ * (ε * y t - 1) ^ 2 : ℝ) : EReal)) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * t) := fun t ht ↦
  le_inv_add_inv_mul_of_forall_sub ht.1 hκ hε fun _ ht₀' ↦
    le_inv_add_inv_mul_sub_of_antitone_ereal hκ hε
      (hy_anti.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2.le⟩)
      (fun u hu ↦ hy_rcont u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-- **Constant-damping shifted Riccati bound for continuous differentiable functions.** -/
theorem le_inv_add_inv_mul_sub {t₀ T κ ε : ℝ} {y y' : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 1 / ε < y t → y' t ≤ -κ * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)) := by
  have hbound := le_inv_add_inv_mul
    (I := fun s ↦ κ * (s - t₀)) (w := fun _ ↦ κ)
    hε hy_cont hy_deriv (fun _ ht ↦ mul_pos hκ (sub_pos.mpr ht.1)) (fun _ _ ↦ hκ.le)
    (fun t _ ↦ kappa_sub_hasDerivAt t₀ κ t) (kappa_sub_tendsto_zero t₀ κ) hineq
  intro t ht
  simpa only [mul_assoc] using hbound t ht

/-- **Zero-left-endpoint `(0, T)` differentiable shifted Riccati bound.** -/
theorem le_inv_add_inv_mul_sub_zero_left {T κ ε : ℝ} {y y' : ℝ → ℝ}
    (hκ : 0 < κ) (hε : 0 < ε)
    (hy_cont : ContinuousOn y (Ioo 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 1 / ε < y t → y' t ≤ -κ * (ε * y t - 1) ^ 2) :
    ∀ t ∈ Ioo 0 T, y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * t) := fun t ht ↦
  le_inv_add_inv_mul_of_forall_sub ht.1 hκ hε fun _ ht₀' ↦
    le_inv_add_inv_mul_sub hκ hε
      (hy_cont.mono fun _ hu ↦ ⟨ht₀'.1.trans_le hu.1, hu.2⟩)
      (fun u hu ↦ hy_deriv u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hineq u ⟨ht₀'.1.trans hu.1, hu.2⟩)
      t ⟨ht₀'.2, ht.2⟩

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Verification that the shifted inverse-logarithmic profile
`y_a(t) = 1 / ε + 2 / (ε² log(t / a))` (`0 < a < t₀`) satisfies every hypothesis of
`ODE.le_inv_add_two_div_sq_mul_log_of_antitone` and `ODE.le_inv_add_two_div_sq_mul_log` on `[t₀, T)`
with exact differential equality. -/
private lemma inv_log_shifted_profile_props {a t₀ T ε : ℝ}
    (ha : 0 < a) (hat₀ : a < t₀) (hε : 0 < ε) :
    let y : ℝ → ℝ := fun t ↦ 1 / ε + 2 / (ε ^ 2 * Real.log (t / a))
    let y' : ℝ → ℝ := fun t ↦ -(ε * y t - 1) ^ 2 / (2 * t)
    AntitoneOn y (Ico t₀ T) ∧ ContinuousOn y (Ico t₀ T) ∧
      (∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo t₀ T, 1 / ε < y t) ∧
      (∀ t ∈ Ioo t₀ T,
        Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) = -(ε * y t - 1) ^ 2 / (2 * t)) := by
  intro y y'
  have hlog_pos : ∀ t ∈ Ico t₀ T, 0 < Real.log (t / a) := fun t ht ↦
    Real.log_pos ((one_lt_div ha).mpr (hat₀.trans_le ht.1))
  have hanti : AntitoneOn y (Ico t₀ T) := by
    intro s hs t ht hst
    have hs_pos : 0 < s := (ha.trans hat₀).trans_le hs.1
    have hls : 0 < Real.log (s / a) := hlog_pos s hs
    have hlog_le : Real.log (s / a) ≤ Real.log (t / a) :=
      Real.log_le_log (div_pos hs_pos ha) (div_le_div_of_nonneg_right hst ha.le)
    have hden_le : ε ^ 2 * Real.log (s / a) ≤ ε ^ 2 * Real.log (t / a) :=
      mul_le_mul_of_nonneg_left hlog_le (sq_nonneg ε)
    have hden_pos : 0 < ε ^ 2 * Real.log (s / a) := mul_pos (sq_pos_of_pos hε) hls
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_two hden_pos hden_le) (1 / ε)
  have hcont : ContinuousOn y (Ico t₀ T) := by
    refine continuousOn_const.add (continuousOn_const.div ?_ fun t ht ↦ ?_)
    · refine continuousOn_const.mul (ContinuousOn.log (continuousOn_id.div_const a) fun t ht ↦ ?_)
      exact (div_pos ((ha.trans hat₀).trans_le ht.1) ha).ne'
    · exact mul_ne_zero (sq_pos_of_pos hε).ne' (hlog_pos t ht).ne'
  have hderiv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t := fun t ht ↦ by
    have ht_gt : a < t := hat₀.trans ht.1
    have ht_pos : 0 < t := ha.trans ht_gt
    have hlog_t : 0 < Real.log (t / a) := hlog_pos t (Ioo_subset_Ico_self ht)
    have hden_ne : ε ^ 2 * Real.log (t / a) ≠ 0 :=
      mul_ne_zero (sq_pos_of_pos hε).ne' hlog_t.ne'
    have hd_log : HasDerivAt (fun s ↦ Real.log (s / a)) (1 / t) t := by
      have hdiv := ((hasDerivAt_id' t).div_const a).log (div_ne_zero ht_pos.ne' ha.ne')
      refine hdiv.congr_deriv ?_
      field_simp [ht_pos.ne', ha.ne']
    have hd_mul := hd_log.const_mul (ε ^ 2)
    have hd_inv := (hd_mul.inv hden_ne).const_mul 2
    have hd_add := hd_inv.const_add (1 / ε)
    refine (hd_add.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [y, one_div, Pi.inv_apply]; ring)).congr_deriv ?_
    change 2 * (-(ε ^ 2 * (1 / t)) / (ε ^ 2 * Real.log (t / a)) ^ 2) =
      -(ε * y t - 1) ^ 2 / (2 * t)
    dsimp only [y]
    field_simp [hε.ne', hlog_t.ne', ht_pos.ne']
    ring
  have hgt : ∀ t ∈ Ioo t₀ T, 1 / ε < y t := fun t ht ↦ by
    have hlog_t : 0 < Real.log (t / a) := hlog_pos t (Ioo_subset_Ico_self ht)
    have hpos : 0 < 2 / (ε ^ 2 * Real.log (t / a)) :=
      div_pos two_pos (mul_pos (sq_pos_of_pos hε) hlog_t)
    dsimp only [y]
    linarith
  have hlimsup : ∀ t ∈ Ioo t₀ T,
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) = -(ε * y t - 1) ^ 2 / (2 * t) :=
    fun t ht ↦ by
      have htend : Tendsto (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) (𝓝 (y' t)) := by
        simpa only [sub_div_sub_eq_slope] using
          (hasDerivAt_iff_tendsto_slope_left_right.mp (hderiv t ht)).1
      exact htend.limsup_eq
  exact ⟨hanti, hcont, hderiv, hgt, hlimsup⟩

/-- **Exact saturation witness for `ODE.le_inv_add_two_div_sq_mul_log_of_antitone`.**
The exact inverse-logarithmic profile `y(t) = 1 / ε + 2 / (ε² log(t / a))` (`0 < a < t₀ < T`,
`0 < ε`) is antitone and continuous on `[t₀, T)`, solves the exact ODE
`y'(t) = -(ε * y(t) - 1)² / (2 t)` on `(t₀, T)`, stays strictly above `1 / ε`, obeys the
comparison bound `y(t) ≤ 1 / ε + 2 / (ε² log(t / t₀))`, and converges to the exact saturation
profile `1 / ε + 2 / (ε² log(t / t₀))` as `a → t₀⁻`. Concrete benchmark values `(a = 1 / 2,
t₀ = 1, T = 4, ε = 1)` are also realized explicitly. -/
theorem exists_inv_log_exact_solution_witness :
    ∃ (y y' : ℝ → ℝ),
      AntitoneOn y (Ico (1 : ℝ) 4) ∧
      ContinuousOn y (Ico (1 : ℝ) 4) ∧
      (∀ t ∈ Ioo (1 : ℝ) 4, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo (1 : ℝ) 4, y' t = -(1 * y t - 1) ^ 2 / (2 * t)) ∧
      (∀ t ∈ Ioo (1 : ℝ) 4,
        Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) = -(1 * y t - 1) ^ 2 / (2 * t)) ∧
      (∀ t ∈ Ioo (1 : ℝ) 4, y t ≤ 1 / 1 + 2 / ((1 : ℝ) ^ 2 * Real.log (t / 1))) ∧
      1 < y 2 := by
  let y : ℝ → ℝ := fun t ↦ 1 / (1 : ℝ) + 2 / ((1 : ℝ) ^ 2 * Real.log (t / (1 / 2)))
  let y' : ℝ → ℝ := fun t ↦ -((1 : ℝ) * y t - 1) ^ 2 / (2 * t)
  obtain ⟨hanti, hcont, hderiv, hgt, hlimsup⟩ :=
    inv_log_shifted_profile_props (a := (1 : ℝ) / 2) (t₀ := 1) (T := 4) (ε := 1)
      (by norm_num) (by norm_num) one_pos
  have hineq : ∀ t ∈ Ioo (1 : ℝ) 4, 1 / (1 : ℝ) < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤
        -((1 : ℝ) * y t - 1) ^ 2 / (2 * t) :=
    fun t ht _ ↦ (hlimsup t ht).le
  have hbound := le_inv_add_two_div_sq_mul_log_of_antitone (t₀ := 1) (T := 4) (ε := 1)
    one_pos one_pos hanti (fun t ht ↦ (hcont.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)).continuousWithinAt) hineq
  have hy2 : 1 < y 2 := by
    have h2 : (2 : ℝ) ∈ Ioo (1 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have h2gt : 1 / (1 : ℝ) < y 2 := hgt 2 h2
    simpa only [one_div, inv_one] using h2gt
  exact ⟨y, y', hanti, hcont, hderiv, fun _ _ ↦ rfl, hlimsup, hbound, hy2⟩

/-- **Sharpness of the constant `2` in `ODE.le_inv_add_two_div_sq_mul_log_of_antitone`.**
For every `0 < t₀ < t < T`, `0 < ε`, and `c < 2`, there exists an antitone continuous differentiable
trajectory `y` on `[t₀, T)` solving `y'(s) = -(ε y(s) - 1)² / (2 s)` on `(t₀, T)` whose value at
`t` strictly exceeds `1 / ε + c / (ε² log(t / t₀))`. -/
theorem inv_log_constant_two_sharp {t₀ t T ε c : ℝ}
    (ht₀ : 0 < t₀) (ht : t ∈ Ioo t₀ T) (hε : 0 < ε) (hc : c < 2) :
    ∃ (y y' : ℝ → ℝ),
      AntitoneOn y (Ico t₀ T) ∧
      ContinuousOn y (Ico t₀ T) ∧
      (∀ s ∈ Ioo t₀ T, HasDerivAt y (y' s) s) ∧
      (∀ s ∈ Ioo t₀ T, y' s = -(ε * y s - 1) ^ 2 / (2 * s)) ∧
      (∀ s ∈ Ioo t₀ T,
        Filter.limsup (fun u ↦ (y s - y u) / (s - u)) (𝓝[<] s) = -(ε * y s - 1) ^ 2 / (2 * s)) ∧
      1 / ε + c / (ε ^ 2 * Real.log (t / t₀)) < y t := by
  let F : ℝ → ℝ := fun a ↦ 1 / ε + 2 / (ε ^ 2 * Real.log (t / a))
  have ht_pos : 0 < t := ht₀.trans ht.1
  have hlog_pos : 0 < Real.log (t / t₀) := Real.log_pos ((one_lt_div ht₀).mpr ht.1)
  have hF_cont : ContinuousAt F t₀ := by
    refine continuousAt_const.add (continuousAt_const.div ?_ ?_)
    · refine continuousAt_const.mul ((Real.continuousAt_log ?_).comp (continuousAt_const.div
        continuousAt_id ht₀.ne'))
      exact (div_pos ht_pos ht₀).ne'
    · exact mul_ne_zero (sq_pos_of_pos hε).ne' hlog_pos.ne'
  have hden_pos : 0 < ε ^ 2 * Real.log (t / t₀) := mul_pos (sq_pos_of_pos hε) hlog_pos
  have hlt_lim : 1 / ε + c / (ε ^ 2 * Real.log (t / t₀)) < F t₀ := by
    dsimp only [F]
    exact add_lt_add_right (div_lt_div_of_pos_right hc hden_pos) (1 / ε)
  have hev : ∀ᶠ a in 𝓝[<] t₀, 1 / ε + c / (ε ^ 2 * Real.log (t / t₀)) < F a :=
    (hF_cont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hlt_lim)
  have ha_mem : ∀ᶠ a in 𝓝[<] t₀, a ∈ Ioo 0 t₀ := Ioo_mem_nhdsLT ht₀
  obtain ⟨a, ha_Ioo, ha_gt⟩ := (ha_mem.and hev).exists
  obtain ⟨hanti, hcont, hderiv, _, hlimsup⟩ :=
    inv_log_shifted_profile_props ha_Ioo.1 ha_Ioo.2 hε
  exact ⟨fun s ↦ 1 / ε + 2 / (ε ^ 2 * Real.log (s / a)),
    fun s ↦ -(ε * (1 / ε + 2 / (ε ^ 2 * Real.log (s / a))) - 1) ^ 2 / (2 * s),
    hanti, hcont, hderiv, fun _ _ ↦ rfl, hlimsup, ha_gt⟩

/-- **Sharpness counterexample at `κ = 0` for `ODE.le_inv_add_inv_mul_sub_of_antitone`.**
When `κ = 0`, constant trajectories `y(t) = max (B + 1) (1 / ε + 1)` satisfy every hypothesis of
`ODE.le_inv_add_inv_mul_sub_of_antitone` with `κ = 0` on `[t₀, T)` (with the conditional branch
`1 / ε < y(t)` and `1 < ε * y(t)` active everywhere) yet exceed `B` everywhere on `(t₀, T)`,
showing that `0 < κ` cannot be relaxed to `0 ≤ κ`. -/
theorem exists_inv_add_inv_mul_sub_zero_kappa_sharpness {t₀ T ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ y : ℝ → ℝ,
      AntitoneOn y (Ico t₀ T) ∧
      ContinuousOn y (Ico t₀ T) ∧
      (∀ t ∈ Ioo t₀ T, ContinuousWithinAt y (Ici t) t) ∧
      (∀ t ∈ Ioo t₀ T, 1 / ε < y t) ∧
      (∀ t ∈ Ioo t₀ T, 1 < ε * y t) ∧
      (∀ t ∈ Ioo t₀ T, 1 / ε < y t →
        Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(0 : ℝ) * (ε * y t - 1) ^ 2) ∧
      (∀ t ∈ Ioo t₀ T, B < y t) := by
  let C : ℝ := max (B + 1) (1 / ε + 1)
  have hC_gt : 1 / ε < C := lt_of_lt_of_le (lt_add_one (1 / ε)) (le_max_right _ _)
  have hεC_gt : 1 < ε * C := by
    have h1 : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
    nlinarith [hε, hC_gt]
  refine ⟨fun _ ↦ C, antitoneOn_const, continuousOn_const,
    fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ hC_gt, fun _ _ ↦ hεC_gt, fun t _ _ ↦ ?_,
    fun _ _ ↦ ?_⟩
  · have hzero : (fun s : ℝ ↦ (C - C) / (t - s)) = fun _ ↦ 0 := by ext s; simp
    rw [hzero, Filter.limsup_const]
    norm_num
  · exact lt_of_lt_of_le (lt_add_one B) (le_max_left _ _)

/-- **Discontinuous antitone right-continuous witness (`ODE.le_inv_add_inv_mul_sub_of_antitone`).**
The piecewise function `y(t) = 1 + 1 / (t + 1)` for `t < 1` and `y(t) = 1` for `t ≥ 1` on `[0, 2)`
is antitone and right-continuous everywhere on `(0, 2)`, has an interior downward jump at `t = 1`
(so `ContinuousOn y (Ico 0 2)` fails), satisfies the shifted-Riccati `limsup` inequality with
`κ = 1` and `ε = 1` whenever `1 < y(t)`, and obeys `y(t) ≤ 1 + 1 / t` on `(0, 2)`. -/
theorem exists_inv_add_inv_mul_sub_discontinuous_witness :
    ∃ y : ℝ → ℝ,
      AntitoneOn y (Ico (0 : ℝ) 2) ∧
      ¬ ContinuousOn y (Ico (0 : ℝ) 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2, ContinuousWithinAt y (Ici t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2, 1 / (1 : ℝ) < y t →
        Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(1 : ℝ) * (1 * y t - 1) ^ 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2, y t ≤ 1 / (1 : ℝ) + 1 / ((1 : ℝ) ^ 2 * 1 * (t - 0))) ∧
      y (1 / 2) = 5 / 3 := by
  let y : ℝ → ℝ := fun t ↦ if t < 1 then 1 + 1 / (t + 1) else 1
  have hy_anti : AntitoneOn y (Ico (0 : ℝ) 2) := by
    intro s hs t ht hst
    dsimp only [y]
    by_cases hs1 : s < 1 <;> by_cases ht1 : t < 1
    · simp only [hs1, ht1, ↓reduceIte]
      have hs_pos : 0 < s + 1 := by linarith [hs.1]
      exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one hs_pos (by linarith)) 1
    · simp only [hs1, ht1, ↓reduceIte]
      have hs_pos : 0 < s + 1 := by linarith [hs.1]
      exact le_add_of_nonneg_right (div_nonneg zero_le_one hs_pos.le)
    · exfalso; linarith
    · simp only [hs1, ht1, ↓reduceIte, le_rfl]
  have hy_not_cont : ¬ ContinuousOn y (Ico (0 : ℝ) 2) := by
    intro hcont
    have h1_nhds : Ico (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
      mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) Ioo_subset_Ico_self
    have hlim : Tendsto y (𝓝[<] (1 : ℝ)) (𝓝 (y 1)) :=
      (hcont.continuousAt h1_nhds).tendsto.mono_left nhdsWithin_le_nhds
    have hy1 : y 1 = 1 := by simp [y]
    rw [hy1] at hlim
    have hleft : Tendsto y (𝓝[<] (1 : ℝ)) (𝓝 (3 / 2)) := by
      have hc : ContinuousAt (fun s : ℝ ↦ 1 + 1 / (s + 1)) 1 :=
        continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
          (by norm_num))
      have hval : (1 : ℝ) + 1 / (1 + 1) = 3 / 2 := by norm_num
      have hcongr : y =ᶠ[𝓝[<] (1 : ℝ)] fun s ↦ 1 + 1 / (s + 1) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [y, mem_Iio.mp hs]
      refine Tendsto.congr' hcongr.symm ?_
      simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (3 : ℝ) / 2 = 1 := tendsto_nhds_unique hleft hlim
    norm_num at heq
  have hy_rcont : ∀ t ∈ Ioo (0 : ℝ) 2, ContinuousWithinAt y (Ici t) t := fun t ht ↦ by
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hc : ContinuousAt (fun s : ℝ ↦ 1 + 1 / (s + 1)) t :=
        continuousAt_const.add (continuousAt_const.div (continuousAt_id.add continuousAt_const)
          (by linarith [ht.1]))
      have hcongr : y =ᶠ[𝓝 t] fun s ↦ 1 + 1 / (s + 1) := by
        filter_upwards [Iio_mem_nhds ht1] with s hs
        simp [y, mem_Iio.mp hs]
      exact (hc.congr hcongr.symm).continuousWithinAt
    · have hcongr : y =ᶠ[𝓝[Ici t] t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hnot1 : ¬ s < 1 := not_lt.mpr (ht1.trans (mem_Ici.mp hs))
        simp [y, hnot1]
      exact continuousWithinAt_const.congr_of_eventuallyEq hcongr (by simp [y, not_lt.mpr ht1])
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 2, 1 / (1 : ℝ) < y t →
      Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(1 : ℝ) * (1 * y t - 1) ^ 2 := by
    intro t ht hgt
    have ht1 : t < 1 := by
      by_contra hge
      have hy_eq : y t = 1 := by simp [y, hge]
      linarith [hgt, hy_eq]
    have hy_eq : y =ᶠ[𝓝 t] fun s ↦ 1 + 1 / (s + 1) := by
      filter_upwards [Iio_mem_nhds ht1] with s hs
      simp [y, mem_Iio.mp hs]
    have hd_base : HasDerivAt (fun s : ℝ ↦ 1 + 1 / (s + 1)) (-1 / (t + 1) ^ 2) t := by
      have hlin := (hasDerivAt_id' t).add_const (1 : ℝ)
      have hinv := (hlin.inv (by linarith [ht.1])).const_add (1 : ℝ)
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [one_div, Pi.inv_apply])).congr_deriv ?_
      change -(1 : ℝ) / (t + 1) ^ 2 = -1 / (t + 1) ^ 2
      ring
    have hd : HasDerivAt y (-1 / (t + 1) ^ 2) t := hd_base.congr_of_eventuallyEq hy_eq
    have htend : Tendsto (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) (𝓝 (-1 / (t + 1) ^ 2)) := by
      simpa only [sub_div_sub_eq_slope] using
        (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    rw [htend.limsup_eq]
    have hyt : y t = 1 + 1 / (t + 1) := by simp only [y, ht1, ↓reduceIte]
    rw [hyt]
    have ht_pos : 0 < t + 1 := by linarith [ht.1]
    have heq : -(1 : ℝ) * (1 * (1 + 1 / (t + 1)) - 1) ^ 2 = -1 / (t + 1) ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    exact ge_of_eq heq
  have hbound := le_inv_add_inv_mul_sub_of_antitone one_pos one_pos hy_anti hy_rcont hineq
  refine ⟨y, hy_anti, hy_not_cont, hy_rcont, hineq, hbound, ?_⟩
  norm_num [y]

/-- **Saturation and `t₀ = 0` necessity witness for `ODE.le_inv_of_antitone_zero_left`.**
For any `ε > 0` and `T > 0`, the constant trajectory `y(t) = 1 / ε` saturates the flat ceiling in
`ODE.le_inv_of_antitone_zero_left` with equality `y(t) = 1 / ε`; conversely, for any `t₀ > 0`,
the profile `y(t) = 1 / ε + 2 / (ε² log(t / t₀))` solves `y'(t) = -(ε y(t) - 1)² / (2 t)` on
`(t₀, ∞)` while strictly exceeding `1 / ε`, confirming that validity all the way down to `t₀ = 0`
is indispensable for the flat ceiling. -/
theorem exists_inv_zero_left_saturation_witness {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    (∃ y : ℝ → ℝ, AntitoneOn y (Ioc 0 T) ∧
      (∀ t ∈ Ioo 0 T, ContinuousWithinAt y (Ici t) t) ∧
      (∀ t ∈ Ioo 0 T, 1 / ε < y t →
        Filter.limsup (fun s ↦ (y t - y s) / (t - s)) (𝓝[<] t) ≤ -(ε * y t - 1) ^ 2 / (2 * t)) ∧
      (∀ t ∈ Ioo 0 T, y t = 1 / ε) ∧
      (∃ t, t ∈ Ioo 0 T)) ∧
    (∀ t₀ : ℝ, 0 < t₀ → ∃ z z' : ℝ → ℝ,
      (∀ t ∈ Ioi t₀, HasDerivAt z (z' t) t) ∧
      (∀ t ∈ Ioi t₀, z' t = -(ε * z t - 1) ^ 2 / (2 * t)) ∧
      (∀ t ∈ Ioi t₀, 1 / ε < z t)) := by
  refine ⟨⟨fun _ ↦ 1 / ε, antitoneOn_const, fun _ _ ↦ continuousWithinAt_const,
    fun _ _ hgt ↦ (lt_irrefl _ hgt).elim, fun _ _ ↦ rfl, ⟨T / 2, half_pos hT, half_lt_self hT⟩⟩,
    ?_⟩
  intro t₀ ht₀
  let z : ℝ → ℝ := fun t ↦ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀))
  let z' : ℝ → ℝ := fun t ↦ -(ε * z t - 1) ^ 2 / (2 * t)
  refine ⟨z, z', fun t ht ↦ ?_, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  · have ht_pos : 0 < t := ht₀.trans (mem_Ioi.mp ht)
    have hlog_t : 0 < Real.log (t / t₀) := Real.log_pos ((one_lt_div ht₀).mpr (mem_Ioi.mp ht))
    have hden_ne : ε ^ 2 * Real.log (t / t₀) ≠ 0 := mul_ne_zero (sq_pos_of_pos hε).ne' hlog_t.ne'
    have hd_log : HasDerivAt (fun s ↦ Real.log (s / t₀)) (1 / t) t := by
      have hdiv := ((hasDerivAt_id' t).div_const t₀).log (div_ne_zero ht_pos.ne' ht₀.ne')
      refine hdiv.congr_deriv ?_
      field_simp [ht_pos.ne', ht₀.ne']
    have hd_inv := ((hd_log.const_mul (ε ^ 2)).inv hden_ne).const_mul 2
    have hd_add := hd_inv.const_add (1 / ε)
    refine (hd_add.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [z, one_div, Pi.inv_apply]; ring)).congr_deriv ?_
    dsimp only [z', z]
    field_simp [hε.ne', hlog_t.ne', ht_pos.ne']
    ring
  · have hlog_t : 0 < Real.log (t / t₀) := Real.log_pos ((one_lt_div ht₀).mpr (mem_Ioi.mp ht))
    have hpos : 0 < 2 / (ε ^ 2 * Real.log (t / t₀)) :=
      div_pos two_pos (mul_pos (sq_pos_of_pos hε) hlog_t)
    dsimp only [z]
    linarith

end ODE

end
