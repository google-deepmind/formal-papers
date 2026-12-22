/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.TurningBranch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-Orbit Time Map, Strict Monotonicity, Asymptotics, and Mode Counting

Unified theory of the positive-orbit period map `ODE.positiveOrbitTimeMap` around
`c = |μ| ^ (1 / (q - 1))` for `U(x) = μ x² - (2 ε / (q + 1)) |x| ^ (q + 1)` across BOTH
positive-orbit regimes simultaneously (`0 < μ * (1 - q)`, `0 < q`, `ε * |μ| = μ`):
- **Sublinear focusing**: `ε = +1, μ > 0, 0 < q < 1` (finite period limit `2π / ((1 - q) √μ)`).
- **Superlinear defocusing (Bidaut-Véron–Bouhar)**: `ε = -1, μ < 0, 1 < q` (limit `+∞`).

## Main declarations

- **Positive-orbit time map**: `ODE.positiveOrbitTimeMap`,
  `ODE.positiveOrbitTimeMap_eq_integral_planarPotentialU`,
  `ODE.positiveOrbitTimeMap_eq_acp_integral`, `ODE.hasDerivAt_positiveOrbitTimeMap`,
  `ODE.deriv_positiveOrbitTimeMap_pos`, `ODE.continuousOn_positiveOrbitTimeMap`,
  `ODE.strictMonoOn_positiveOrbitTimeMap`.
- **Limits, images, modes, and witnesses**: `ODE.tendsto_positiveOrbitTimeMap_zero`,
  `ODE.tendsto_positiveOrbitTimeMap_zero_of_neg_one_one_lt`,
  `ODE.homoclinic_integral_eq`, `ODE.tendsto_positiveOrbitTimeMap_gamma_of_pos_one_lt_one`,
  `ODE.image_positiveOrbitTimeMap_of_pos_one_lt_one`,
  `ODE.existsUnique_positiveOrbitTimeMap_mode_of_pos_one_lt_one_iff`,
  `ODE.tendsto_positiveOrbitTimeMap_gamma_of_neg_one_one_lt`,
  `ODE.image_positiveOrbitTimeMap_of_neg_one_one_lt`,
  `ODE.existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff`,
  `ODE.existsUnique_positiveOrbitTimeMap_mode_one_of_neg_one_one_lt_iff`,
  `ODE.exists_positiveOrbitTimeMap_mode_witnesses`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace ODE

open Filter MeasureTheory Set Topology

/-! ### 1. Positive-Orbit Time Map, ACP Formula, Differentiability, and Monotonicity -/

/-- Period (time map) of the positive periodic orbit passing through `(c, s)`:
`T(s) = 2 * ∫ u in y(s)..z(s), (√(s^2 - (U(u) - U(c))))⁻¹`. -/
noncomputable def positiveOrbitTimeMap (μ ε q s : ℝ) : ℝ :=
  2 * ∫ u in lowerTurningBranch μ ε q s..upperTurningBranch μ ε q s,
    (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹

theorem positiveOrbitTimeMap_def (μ ε q : ℝ) : positiveOrbitTimeMap μ ε q = fun s ↦
    2 * ∫ u in lowerTurningBranch μ ε q s..upperTurningBranch μ ε q s,
      (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹ := rfl

@[simp, grind =] theorem positiveOrbitTimeMap_apply (μ ε q s : ℝ) :
    positiveOrbitTimeMap μ ε q s =
      2 * ∫ u in lowerTurningBranch μ ε q s..upperTurningBranch μ ε q s,
        (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹ := rfl

theorem positiveOrbitTimeMap_eq_integral_planarPotentialU (μ ε q s : ℝ) :
    positiveOrbitTimeMap μ ε q s =
      2 * ∫ u in lowerTurningBranch μ ε q s..upperTurningBranch μ ε q s,
        (Real.sqrt (s ^ 2 -
          (planarPotentialU μ ε q u - planarPotentialU μ ε q (planarCriticalPoint μ q))))⁻¹ := by
  simp only [positiveOrbitTimeMap_apply, positiveEnergyOffset_apply]

private lemma mu_ne_zero {μ q : ℝ} (hμq : 0 < μ * (1 - q)) : μ ≠ 0 :=
  fun h ↦ by simp [h] at hμq

private lemma image_sin_Ioo : Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
  ext y; refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.sin_pos_of_pos_of_lt_pi ht.1
    (by linarith [ht.2, Real.pi_pos]), by
      simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht.2⟩,
    fun hy ↦ ⟨Real.arcsin y, ⟨Real.arcsin_pos.mpr hy.1, Real.arcsin_lt_pi_div_two.mpr hy.2⟩,
      Real.sin_arcsin (by linarith [hy.1]) hy.2.le⟩⟩

private lemma injOn_sin_Ioo : InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
  Real.strictMonoOn_sin.injOn.mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl))

private lemma sin_abs_deriv_eqOn :
    EqOn (fun t ↦ |Real.cos t| • (Real.sqrt (1 - Real.sin t ^ 2))⁻¹) (fun _ ↦ (1 : ℝ))
      (Ioo 0 (Real.pi / 2)) := fun t ht ↦ by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  dsimp only; rw [smul_eq_mul, abs_of_pos hcos, ← Real.cos_sq', Real.sqrt_sq hcos.le,
    mul_inv_cancel₀ hcos.ne']

private lemma intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2))⁻¹) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, ← image_sin_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt) injOn_sin_Ioo]
  exact (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (Real.pi / 2)) ≠ ⊤)).congr_fun
    sin_abs_deriv_eqOn.symm measurableSet_Ioo

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹ = Real.pi / 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← image_sin_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt) injOn_sin_Ioo,
    setIntegral_congr_fun measurableSet_Ioo sin_abs_deriv_eqOn, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), sub_zero]

private lemma neg_image_Ioo {f : ℝ → ℝ} {a b c d : ℝ} (himg : f '' Ioo a b = Ioo c d) :
    (fun s ↦ -f s) '' Ioo a b = Ioo (-d) (-c) := by
  ext y; refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hm : f s ∈ Ioo c d := himg ▸ ⟨s, hs, rfl⟩
    subst h; exact ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  · have hm : -y ∈ Ioo c d := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← himg] at hm; obtain ⟨s, hs, h⟩ := hm; exact ⟨s, hs, by linarith⟩

private lemma image_branch_comp_mul {b : ℝ → ℝ} {γ c d : ℝ}
    (himg : b '' Ioo 0 γ = Ioo c d) (hmono : StrictMonoOn b (Ioo 0 γ)) {s : ℝ}
    (hs0 : 0 < s) (hsγ : s ≤ γ) :
    (fun t ↦ b (s * t)) '' Ioo (0 : ℝ) 1 = Ioo c (if s = γ then d else b s) := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    have hst : s * t ∈ Ioo 0 γ := ⟨mul_pos hs0 ht.1, (mul_lt_of_lt_one_right hs0 ht.2).trans_le hsγ⟩
    have hz : b (s * t) ∈ Ioo c d := himg ▸ ⟨s * t, hst, rfl⟩
    split_ifs with heq
    · exact hz
    · exact ⟨hz.1, hmono hst ⟨hs0, lt_of_le_of_ne hsγ heq⟩ (mul_lt_of_lt_one_right hs0 ht.2)⟩
  · intro hz
    have hzd : z ∈ Ioo c d := by
      split_ifs at hz with heq
      · exact hz
      · have hbs : b s ∈ Ioo c d := himg ▸ ⟨s, ⟨hs0, lt_of_le_of_ne hsγ heq⟩, rfl⟩
        exact ⟨hz.1, hz.2.trans hbs.2⟩
    rw [← himg] at hzd; obtain ⟨u, hu, rfl⟩ := hzd
    have hus : u < s := by
      split_ifs at hz with heq
      · exact heq ▸ hu.2
      · by_contra hle; push Not at hle
        linarith [hmono.monotoneOn ⟨hs0, lt_of_le_of_ne hsγ heq⟩ hu hle, hz.2]
    exact ⟨u / s, ⟨div_pos hu.1 hs0, (div_lt_one hs0).mpr hus⟩,
      by dsimp only; rw [mul_div_cancel₀ _ hs0.ne']⟩

private lemma image_upperTurningBranch_comp_mul {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s ≤ planarThresholdGamma μ ε q) :
    (fun t ↦ upperTurningBranch μ ε q (s * t)) '' Ioo (0 : ℝ) 1 =
      Ioo (planarCriticalPoint μ q)
        (if s = planarThresholdGamma μ ε q then planarZeroIntercept μ q
          else upperTurningBranch μ ε q s) :=
  image_branch_comp_mul (image_upperTurningBranch_Ioo hμq hq0 hε)
    (strictMonoOn_upperTurningBranch hμq hq0 hε) hs0 hsγ

private lemma image_lowerTurningBranch_comp_mul {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s ≤ planarThresholdGamma μ ε q) :
    (fun t ↦ lowerTurningBranch μ ε q (s * t)) '' Ioo (0 : ℝ) 1 =
      Ioo (if s = planarThresholdGamma μ ε q then 0 else lowerTurningBranch μ ε q s)
        (planarCriticalPoint μ q) := by
  have h := image_branch_comp_mul (neg_image_Ioo (image_lowerTurningBranch_Ioo hμq hq0 hε))
    (strictAntiOn_lowerTurningBranch hμq hq0 hε).neg hs0 hsγ
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    have hm : -lowerTurningBranch μ ε q (s * t) ∈
        Ioo (-planarCriticalPoint μ q)
          (if s = planarThresholdGamma μ ε q then -0 else -lowerTurningBranch μ ε q s) :=
      h ▸ ⟨t, ht, rfl⟩
    refine ⟨?_, by linarith [hm.1]⟩
    split_ifs at hm ⊢ with heq <;> linarith [hm.2]
  · intro hy
    have hm : -y ∈ Ioo (-planarCriticalPoint μ q)
        (if s = planarThresholdGamma μ ε q then -0 else -lowerTurningBranch μ ε q s) := by
      refine ⟨by linarith [hy.2], ?_⟩
      split_ifs at hy ⊢ with heq <;> linarith [hy.1]
    rw [← h] at hm; obtain ⟨t, ht, heq⟩ := hm
    exact ⟨t, ht, by linarith⟩

private lemma branch_comp_deriv {μ ε q s sgn : ℝ} {b : ℝ → ℝ}
    (hs0 : 0 < s) (hsγ : s ≤ planarThresholdGamma μ ε q) (hsgn2 : sgn ^ 2 = 1)
    (hinj : InjOn b (Ioo 0 (planarThresholdGamma μ ε q)))
    (hd : ∀ r ∈ Ioo 0 (planarThresholdGamma μ ε q), HasDerivAt b (deriv b r) r)
    (hsgn : ∀ r ∈ Ioo 0 (planarThresholdGamma μ ε q), 0 < sgn * deriv b r)
    (hE : ∀ r ∈ Ioo 0 (planarThresholdGamma μ ε q), positiveEnergyOffset μ ε q (b r) = r ^ 2) :
    InjOn (fun t ↦ b (s * t)) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ b (s * r)) (deriv b (s * t) * s) (Ioo 0 1) t) ∧
      EqOn (fun t ↦ |deriv b (s * t) * s| •
          (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q (b (s * t))))⁻¹)
        (fun t ↦ sgn * deriv b (s * t) / Real.sqrt (1 - t ^ 2)) (Ioo 0 1) := by
  have hm : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → s * t ∈ Ioo 0 (planarThresholdGamma μ ε q) :=
    fun ht ↦ ⟨mul_pos hs0 ht.1, (mul_lt_of_lt_one_right hs0 ht.2).trans_le hsγ⟩
  refine ⟨fun t₁ ht₁ t₂ ht₂ heq ↦ mul_left_cancel₀ hs0.ne' (hinj (hm ht₁) (hm ht₂) heq),
    fun t ht ↦ ((hd _ (hm ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul s)).hasDerivWithinAt,
    fun t ht ↦ ?_⟩
  have hst := hm ht
  have hpos := hsgn _ hst
  have hsq : Real.sqrt (s ^ 2 - (s * t) ^ 2) = s * Real.sqrt (1 - t ^ 2) := by
    rw [show s ^ 2 - (s * t) ^ 2 = s ^ 2 * (1 - t ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
  have hrt := (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2)).ne'
  have habs_sgn : |sgn| = 1 := by
    have h := congr_arg Real.sqrt hsgn2
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at h
  have habs : |deriv b (s * t) * s| = sgn * deriv b (s * t) * s := by
    calc |deriv b (s * t) * s|
        = 1 * |deriv b (s * t)| * |s| := by rw [one_mul, abs_mul]
      _ = |sgn| * |deriv b (s * t)| * s := by rw [habs_sgn, abs_of_pos hs0]
      _ = |sgn * deriv b (s * t)| * s := by rw [← abs_mul]
      _ = sgn * deriv b (s * t) * s := by rw [abs_of_pos hpos]
  dsimp only; rw [smul_eq_mul, hE _ hst, hsq, habs]
  field_simp [hs0.ne', hrt]

private lemma upperBranch_comp_deriv {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s ≤ planarThresholdGamma μ ε q) :
    InjOn (fun t ↦ upperTurningBranch μ ε q (s * t)) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ upperTurningBranch μ ε q (s * r))
        (deriv (upperTurningBranch μ ε q) (s * t) * s) (Ioo 0 1) t) ∧
      EqOn (fun t ↦ |deriv (upperTurningBranch μ ε q) (s * t) * s| •
          (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q (upperTurningBranch μ ε q (s * t))))⁻¹)
        (fun t ↦ deriv (upperTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) (Ioo 0 1) := by
  have h := branch_comp_deriv (μ := μ) (ε := ε) (q := q) (sgn := 1) hs0 hsγ (by norm_num)
    (strictMonoOn_upperTurningBranch hμq hq0 hε).injOn
    (fun r hr ↦ (hasDerivAt_upperTurningBranch hμq hq0 hε hr.1 hr.2).differentiableAt.hasDerivAt)
    (fun r hr ↦ by rw [one_mul]; exact deriv_upperTurningBranch_pos hμq hq0 hε hr.1 hr.2)
    (fun r hr ↦ (upperTurningBranch_spec hμq hq0 hε hr.1 hr.2).2)
  simpa only [one_mul] using h

private lemma lowerBranch_comp_deriv {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s ≤ planarThresholdGamma μ ε q) :
    InjOn (fun t ↦ lowerTurningBranch μ ε q (s * t)) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ lowerTurningBranch μ ε q (s * r))
        (deriv (lowerTurningBranch μ ε q) (s * t) * s) (Ioo 0 1) t) ∧
      EqOn (fun t ↦ |deriv (lowerTurningBranch μ ε q) (s * t) * s| •
          (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q (lowerTurningBranch μ ε q (s * t))))⁻¹)
        (fun t ↦ -deriv (lowerTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) (Ioo 0 1) := by
  have h := branch_comp_deriv (μ := μ) (ε := ε) (q := q) (sgn := -1) hs0 hsγ (by norm_num)
    (strictAntiOn_lowerTurningBranch hμq hq0 hε).injOn
    (fun r hr ↦ (hasDerivAt_lowerTurningBranch hμq hq0 hε hr.1 hr.2).differentiableAt.hasDerivAt)
    (fun r hr ↦ by
      have hn := deriv_lowerTurningBranch_neg hμq hq0 hε hr.1 hr.2; linarith)
    (fun r hr ↦ (lowerTurningBranch_spec hμq hq0 hε hr.1 hr.2).2)
  simpa only [neg_one_mul] using h

private lemma intervalIntegrable_inv_sqrt_two_turning {U Q : ℝ → ℝ} {y z E : ℝ}
    (hyz : y < z) (hU_deriv : ∀ x, HasDerivAt U (-2 * Q x) x)
    (hlt : ∀ u ∈ Ioo y z, U u < E) (hEy : U y = E) (hEz : U z = E)
    (hQy : 0 < Q y) (hQz : Q z < 0) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y z := by
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun x ↦
    (hU_deriv x).differentiableAt.continuousAt
  have hmeas : AEStronglyMeasurable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume :=
    ((continuous_const.sub hU_cont).measurable.sqrt.inv).aestronglyMeasurable
  have hsub_y : HasDerivAt (fun u ↦ E - U u) (2 * Q y) y := by
    have h := (hU_deriv y).const_sub E
    rwa [neg_mul, neg_neg] at h
  have hsub_z : HasDerivAt (fun u ↦ E - U u) (2 * Q z) z := by
    have h := (hU_deriv z).const_sub E
    rwa [neg_mul, neg_neg] at h
  have hev_y : ∀ᶠ u in 𝓝 y, u ∈ ({y}ᶜ : Set ℝ) → Q y < (u - y)⁻¹ * (E - U u) := by
    rw [← eventually_nhdsWithin_iff]
    have ht := (hasDerivAt_iff_tendsto_slope.mp hsub_y).eventually
      (Ioi_mem_nhds (by linarith : Q y < 2 * Q y))
    filter_upwards [ht] with u hu
    simpa [slope_def_field, hEy, div_eq_inv_mul] using hu
  have hev_z : ∀ᶠ u in 𝓝 z, u ∈ ({z}ᶜ : Set ℝ) → (u - z)⁻¹ * (E - U u) < Q z := by
    rw [← eventually_nhdsWithin_iff]
    have ht := (hasDerivAt_iff_tendsto_slope.mp hsub_z).eventually
      (Iio_mem_nhds (by linarith : 2 * Q z < Q z))
    filter_upwards [ht] with u hu
    simpa [slope_def_field, hEz, div_eq_inv_mul] using hu
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.mp hev_y
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.mp hev_z
  set a := y + min (δ₁ / 2) ((z - y) / 3)
  set b := z - min (δ₂ / 2) ((z - y) / 3)
  have hya : y < a := by
    have : 0 < min (δ₁ / 2) ((z - y) / 3) := lt_min (by linarith) (by linarith)
    linarith
  have hbz : b < z := by
    have : 0 < min (δ₂ / 2) ((z - y) / 3) := lt_min (by linarith) (by linarith)
    linarith
  have hab : a < b := by
    have h1 : min (δ₁ / 2) ((z - y) / 3) ≤ (z - y) / 3 := min_le_right _ _
    have h2 : min (δ₂ / 2) ((z - y) / 3) ≤ (z - y) / 3 := min_le_right _ _
    linarith
  have h_left : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y a := by
    have hdom : IntervalIntegrable
        (fun u ↦ (Real.sqrt (Q y))⁻¹ * (u - y) ^ (-(1 / 2 : ℝ))) volume y a := by
      have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (y - y) (a - y) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (hr.comp_sub_right y).const_mul (Real.sqrt (Q y))⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hya.le] at hdom ⊢
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hdist : dist u y < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      have h1 : min (δ₁ / 2) ((z - y) / 3) ≤ δ₁ / 2 := min_le_left _ _
      linarith [hu.2]
    have hsl := hδ₁_spec hdist hu.1.ne'
    have hge : Q y * (u - y) ≤ E - U u := by
      have hpos : 0 < u - y := sub_pos.mpr hu.1
      have hmul := mul_lt_mul_of_pos_left hsl hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith
    have hsq : Real.sqrt (Q y * (u - y)) = Real.sqrt (Q y) * (u - y) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hQy.le, Real.sqrt_eq_rpow (u - y)]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.rpow_neg (sub_pos.mpr hu.1).le, ← mul_inv, ← hsq]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hQy (sub_pos.mpr hu.1))) (Real.sqrt_le_sqrt hge)
  have h_mid : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab.le ?_
    refine ContinuousOn.inv₀ ((continuousOn_const.sub hU_cont.continuousOn).sqrt) fun u hu ↦ ?_
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (hlt u ⟨hya.trans_le hu.1, hu.2.trans_lt hbz⟩))).ne'
  have h_right : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume b z := by
    have hdom : IntervalIntegrable
        (fun u ↦ (Real.sqrt (-Q z))⁻¹ * (z - u) ^ (-(1 / 2 : ℝ))) volume b z := by
      have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (z - z) (z - b) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (hr.symm.comp_sub_left z).const_mul (Real.sqrt (-Q z))⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hbz.le] at hdom ⊢
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hdist : dist u z < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
      have h2 : min (δ₂ / 2) ((z - y) / 3) ≤ δ₂ / 2 := min_le_left _ _
      linarith [hu.1]
    have hsl := hδ₂_spec hdist hu.2.ne
    have hge : (-Q z) * (z - u) ≤ E - U u := by
      have hneg : u - z < 0 := sub_neg.mpr hu.2
      have hmul := mul_lt_mul_of_neg_left hsl hneg
      rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul
      linarith
    have hsq : Real.sqrt ((-Q z) * (z - u)) = Real.sqrt (-Q z) * (z - u) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (neg_pos.mpr hQz).le, Real.sqrt_eq_rpow (z - u)]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.rpow_neg (sub_pos.mpr hu.2).le, ← mul_inv, ← hsq]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hQz) (sub_pos.mpr hu.2)))
      (Real.sqrt_le_sqrt hge)
  exact (h_left.trans h_mid).trans h_right

private lemma timeMap_halves_integrable {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹) volume
        (lowerTurningBranch μ ε q s) (planarCriticalPoint μ q) ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹) volume
        (planarCriticalPoint μ q) (upperTurningBranch μ ε q s) ∧
      IntervalIntegrable
        (fun t ↦ -deriv (lowerTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) volume 0 1 ∧
      IntervalIntegrable
        (fun t ↦ deriv (upperTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) volume 0 1 := by
  set c := planarCriticalPoint μ q
  have hc : 0 < c := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hy := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hz := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hyz : lowerTurningBranch μ ε q s < upperTurningBranch μ ε q s := hy.1.2.trans hz.1.1
  have hU_deriv : ∀ x, HasDerivAt (planarPotentialU μ ε q) (-2 * planarForceQ μ ε q x) x :=
    fun x ↦ hasDerivAt_planarPotentialU μ ε hq0 x
  have hQy : 0 < planarForceQ μ ε q (lowerTurningBranch μ ε q s) := by
    have hd1 := hasDerivAt_planarPotentialU_of_pos μ ε hq0 hy.1.1
    have hd2 := hU_deriv (lowerTurningBranch μ ε q s)
    linarith [hd1.unique hd2,
      planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hy.1.1 hy.1.2]
  have hQz : planarForceQ μ ε q (upperTurningBranch μ ε q s) < 0 := by
    have hd1 := hasDerivAt_planarPotentialU_of_pos μ ε hq0 (hc.trans hz.1.1)
    have hd2 := hU_deriv (upperTurningBranch μ ε q s)
    linarith [hd1.unique hd2,
      planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hz.1.1]
  let E : ℝ := s ^ 2 + planarPotentialU μ ε q c
  have hsub_eq : ∀ u, E - planarPotentialU μ ε q u = s ^ 2 - positiveEnergyOffset μ ε q u :=
    fun u ↦ by dsimp only [E]; rw [positiveEnergyOffset_apply]; ring
  have hlt : ∀ u ∈ Ioo (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s),
      planarPotentialU μ ε q u < E := fun u hu ↦ by
    have hEs : positiveEnergyOffset μ ε q u < s ^ 2 := by
      rcases lt_trichotomy u c with hlt | rfl | hgt
      · rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
          ⟨hy.1.1.le, hy.1.2.le⟩ ⟨(hy.1.1.trans hu.1).le, hlt.le⟩ hu.1
      · rw [positiveEnergyOffset_planarCriticalPoint]; exact sq_pos_of_pos hs0
      · rw [← hz.2]; exact strictMonoOn_positiveEnergyOffset hμq hq0 hε hgt.le hz.1.1.le hu.2
    linarith [hsub_eq u]
  have hEy : planarPotentialU μ ε q (lowerTurningBranch μ ε q s) = E := by
    linarith [hsub_eq (lowerTurningBranch μ ε q s), hy.2]
  have hEz : planarPotentialU μ ε q (upperTurningBranch μ ε q s) = E := by
    linarith [hsub_eq (upperTurningBranch μ ε q s), hz.2]
  have hint_yz : IntervalIntegrable
      (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹) volume
      (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) := by
    have h := intervalIntegrable_inv_sqrt_two_turning hyz hU_deriv hlt hEy hEz hQy hQz
    exact h.congr fun u _ ↦ by rw [hsub_eq]
  have hfl : IntervalIntegrable
      (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹) volume
      (lowerTurningBranch μ ε q s) c :=
    hint_yz.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hyz.le]; exact ⟨hy.1.2.le, hz.1.1.le⟩))
  have hfu : IntervalIntegrable
      (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹) volume
      c (upperTurningBranch μ ε q s) :=
    hint_yz.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hyz.le]; exact ⟨hy.1.2.le, hz.1.1.le⟩) right_mem_uIcc)
  have hφ_img := image_upperTurningBranch_comp_mul hμq hq0 hε hs0 hsγ.le
  have hψ_img := image_lowerTurningBranch_comp_mul hμq hq0 hε hs0 hsγ.le
  simp only [hsγ.ne, ↓reduceIte] at hφ_img hψ_img
  obtain ⟨hφ_inj, hφ_d, hφ_eq⟩ := upperBranch_comp_deriv hμq hq0 hε hs0 hsγ.le
  obtain ⟨hψ_inj, hψ_d, hψ_eq⟩ := lowerBranch_comp_deriv hμq hq0 hε hs0 hsγ.le
  have hint_y : IntervalIntegrable
      (fun t ↦ -deriv (lowerTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hψ_d hψ_inj
      (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹)).mp
      (by rw [hψ_img]; exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.2.le).mp hfl)
    exact h.congr_fun hψ_eq measurableSet_Ioo
  have hint_z : IntervalIntegrable
      (fun t ↦ deriv (upperTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_d hφ_inj
      (fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹)).mp
      (by rw [hφ_img]; exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1.1.le).mp hfu)
    exact h.congr_fun hφ_eq measurableSet_Ioo
  exact ⟨hfl, hfu, hint_y, hint_z⟩

private lemma intervalIntegrable_acp_diff {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    IntervalIntegrable (fun t ↦ (deriv (upperTurningBranch μ ε q) (s * t) -
      deriv (lowerTurningBranch μ ε q) (s * t)) / Real.sqrt (1 - t ^ 2)) volume 0 1 := by
  obtain ⟨_, _, hint_y, hint_z⟩ := timeMap_halves_integrable hμq hq0 hε hs0 hsγ
  exact (hint_z.add hint_y).congr fun t _ ↦ by ring

/-- Nonsingular Aronson–Crandall–Peletier / Bidaut-Véron–Bouhar integral representation of
`positiveOrbitTimeMap` on `(0, γ)`:
`T(s) = 2 * ∫ t in 0..1, (z'(s * t) - y'(s * t)) / √(1 - t^2)`. -/
theorem positiveOrbitTimeMap_eq_acp_integral {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    positiveOrbitTimeMap μ ε q s =
      2 * ∫ t in (0 : ℝ)..1,
        (deriv (upperTurningBranch μ ε q) (s * t) -
          deriv (lowerTurningBranch μ ε q) (s * t)) / Real.sqrt (1 - t ^ 2) := by
  have hy := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hz := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  obtain ⟨hfl, hfu, hint_y, hint_z⟩ := timeMap_halves_integrable hμq hq0 hε hs0 hsγ
  have hφ_img := image_upperTurningBranch_comp_mul hμq hq0 hε hs0 hsγ.le
  have hψ_img := image_lowerTurningBranch_comp_mul hμq hq0 hε hs0 hsγ.le
  simp only [hsγ.ne, ↓reduceIte] at hφ_img hψ_img
  obtain ⟨hφ_inj, hφ_d, hφ_eq⟩ := upperBranch_comp_deriv hμq hq0 hε hs0 hsγ.le
  obtain ⟨hψ_inj, hψ_d, hψ_eq⟩ := lowerBranch_comp_deriv hμq hq0 hε hs0 hsγ.le
  have h1 : ∫ u in lowerTurningBranch μ ε q s..planarCriticalPoint μ q,
      (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹ =
      ∫ t in (0 : ℝ)..1, -deriv (lowerTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2) := by
    rw [intervalIntegral.integral_of_le hy.1.2.le, integral_Ioc_eq_integral_Ioo, ← hψ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_d hψ_inj,
      setIntegral_congr_fun measurableSet_Ioo hψ_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have h2 : ∫ u in planarCriticalPoint μ q..upperTurningBranch μ ε q s,
      (Real.sqrt (s ^ 2 - positiveEnergyOffset μ ε q u))⁻¹ =
      ∫ t in (0 : ℝ)..1, deriv (upperTurningBranch μ ε q) (s * t) / Real.sqrt (1 - t ^ 2) := by
    rw [intervalIntegral.integral_of_le hz.1.1.le, integral_Ioc_eq_integral_Ioo, ← hφ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_d hφ_inj,
      setIntegral_congr_fun measurableSet_Ioo hφ_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  rw [positiveOrbitTimeMap_apply]; congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hfl hfu, h1, h2,
    ← intervalIntegral.integral_add hint_y hint_z]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma continuous_extend_derivDiff {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContinuousOn (fun r : ℝ ↦ if r ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
      else deriv (upperTurningBranch μ ε q) r - deriv (lowerTurningBranch μ ε q) r)
      (Iio (planarThresholdGamma μ ε q)) := by
  intro r hr
  have hγ := planarThresholdGamma_pos_of_well hμq hq0 hε
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hcongr : (fun u : ℝ ↦ if u ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
        else deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u) =ᶠ[𝓝 r]
        fun _ ↦ 2 / Real.sqrt (μ * (1 - q)) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu; simp [hu.le]
    exact (continuousAt_const.congr hcongr.symm).continuousWithinAt
  · rw [ContinuousWithinAt]
    simp only [le_rfl, ↓reduceIte]
    have hD_lim : Tendsto (fun u ↦ deriv (upperTurningBranch μ ε q) u -
        deriv (lowerTurningBranch μ ε q) u) (𝓝[>] 0) (𝓝 (2 / Real.sqrt (μ * (1 - q)))) := by
      have h := (tendsto_deriv_upperTurningBranch_zero hμq hq0 hε).sub
        (tendsto_deriv_lowerTurningBranch_zero hμq hq0 hε)
      rwa [show 1 / Real.sqrt (μ * (1 - q)) - -1 / Real.sqrt (μ * (1 - q)) =
        2 / Real.sqrt (μ * (1 - q)) by ring] at h
    have hgt_lim : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
        else deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u)
        (𝓝[>] 0) (𝓝 (2 / Real.sqrt (μ * (1 - q)))) :=
      hD_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [hu.not_ge])
    have hle_lim : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
        else deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u)
        (𝓝[≤] 0) (𝓝 (2 / Real.sqrt (μ * (1 - q)))) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0); simp [hu])
    have hnhds : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
        else deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u)
        (𝓝 0) (𝓝 (2 / Real.sqrt (μ * (1 - q)))) := by
      rw [← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
      exact hle_lim.sup hgt_lim
    exact hnhds.mono_left nhdsWithin_le_nhds
  · have hcongr : (fun u : ℝ ↦ if u ≤ 0 then 2 / Real.sqrt (μ * (1 - q))
        else deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u) =ᶠ[𝓝 r]
        fun u ↦ deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u := by
      filter_upwards [Ioo_mem_nhds hgt hr] with u hu; simp [hu.1.not_ge]
    have hcont : ContinuousAt (fun u ↦ deriv (upperTurningBranch μ ε q) u -
        deriv (lowerTurningBranch μ ε q) u) r :=
      (hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hgt hr).continuousAt.sub
        (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hgt hr).continuousAt
    exact (hcont.congr hcongr.symm).continuousWithinAt

private lemma continuous_extend_secondDerivDiff {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContinuousOn (fun r : ℝ ↦ if r ≤ 0 then 0
      else deriv (deriv (upperTurningBranch μ ε q)) r -
        deriv (deriv (lowerTurningBranch μ ε q)) r)
      (Iio (planarThresholdGamma μ ε q)) := by
  intro r hr
  have hγ := planarThresholdGamma_pos_of_well hμq hq0 hε
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hcongr : (fun u : ℝ ↦ if u ≤ 0 then 0
        else deriv (deriv (upperTurningBranch μ ε q)) u -
          deriv (deriv (lowerTurningBranch μ ε q)) u) =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu; simp [hu.le]
    exact (continuousAt_const.congr hcongr.symm).continuousWithinAt
  · rw [ContinuousWithinAt]
    simp only [le_rfl, ↓reduceIte]
    have hlim_c := tendsto_turningBranchSecondDeriv_planarCriticalPoint hμq hq0 hε
    have hz_lim : Tendsto (fun u ↦ turningBranchSecondDeriv μ ε q (upperTurningBranch μ ε q u))
        (𝓝[>] 0) (𝓝 (-2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
          (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2))) :=
      hlim_c.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_upperTurningBranch_zero hμq hq0 hε) (by
          filter_upwards [Ioo_mem_nhdsGT hγ] with u hu
          exact (upperTurningBranch_spec hμq hq0 hε hu.1 hu.2).1.1.ne'))
    have hy_lim : Tendsto (fun u ↦ turningBranchSecondDeriv μ ε q (lowerTurningBranch μ ε q u))
        (𝓝[>] 0) (𝓝 (-2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
          (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2))) :=
      hlim_c.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_lowerTurningBranch_zero hμq hq0 hε) (by
          filter_upwards [Ioo_mem_nhdsGT hγ] with u hu
          exact (lowerTurningBranch_spec hμq hq0 hε hu.1 hu.2).1.2.ne))
    have hsub_lim : Tendsto (fun u ↦ deriv (deriv (upperTurningBranch μ ε q)) u -
        deriv (deriv (lowerTurningBranch μ ε q)) u) (𝓝[>] 0) (𝓝 0) := by
      have h := hz_lim.sub hy_lim
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hγ] with u hu
      rw [(hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hu.1 hu.2).deriv,
        (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hu.1 hu.2).deriv]
    have hgt_lim : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 0
        else deriv (deriv (upperTurningBranch μ ε q)) u -
          deriv (deriv (lowerTurningBranch μ ε q)) u) (𝓝[>] 0) (𝓝 0) :=
      hsub_lim.congr'
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [hu.not_ge])
    have hle_lim : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 0
        else deriv (deriv (upperTurningBranch μ ε q)) u -
          deriv (deriv (lowerTurningBranch μ ε q)) u) (𝓝[≤] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0); simp [hu])
    have hnhds : Tendsto (fun u : ℝ ↦ if u ≤ 0 then 0
        else deriv (deriv (upperTurningBranch μ ε q)) u -
          deriv (deriv (lowerTurningBranch μ ε q)) u) (𝓝 0) (𝓝 0) := by
      conv => arg 2; rw [← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
      exact hle_lim.sup hgt_lim
    exact hnhds.mono_left nhdsWithin_le_nhds
  · have hcongr : (fun u : ℝ ↦ if u ≤ 0 then 0
        else deriv (deriv (upperTurningBranch μ ε q)) u -
          deriv (deriv (lowerTurningBranch μ ε q)) u) =ᶠ[𝓝 r]
        fun u ↦ turningBranchSecondDeriv μ ε q (upperTurningBranch μ ε q u) -
          turningBranchSecondDeriv μ ε q (lowerTurningBranch μ ε q u) := by
      filter_upwards [Ioo_mem_nhds hgt hr] with u hu
      simp [hu.1.not_ge, (hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hu.1 hu.2).deriv,
        (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hu.1 hu.2).deriv]
    have h1 := (hasDerivAt_planarPotentialUDeriv1 μ ε q
      ((planarCriticalPoint_pos (mu_ne_zero hμq)).trans
        (upperTurningBranch_spec hμq hq0 hε hgt hr).1.1)).continuousAt
    have h2 := (hasDerivAt_planarPotentialUDeriv2 μ ε q
      ((planarCriticalPoint_pos (mu_ne_zero hμq)).trans
        (upperTurningBranch_spec hμq hq0 hε hgt hr).1.1)).continuousAt
    have hE := (hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0
      ((planarCriticalPoint_pos (mu_ne_zero hμq)).trans
        (upperTurningBranch_spec hμq hq0 hε hgt hr).1.1)).continuousAt
    have hcz : ContinuousAt (fun u ↦ turningBranchSecondDeriv μ ε q (upperTurningBranch μ ε q u))
        r := by
      have hrat : ContinuousAt (turningBranchSecondDeriv μ ε q) (upperTurningBranch μ ε q r) := by
        rw [turningBranchSecondDeriv_def]
        exact (continuousAt_const.mul ((h1.fun_pow 2).sub
          ((continuousAt_const.mul hE).mul h2))).div (h1.fun_pow 3)
          (pow_ne_zero 3 (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
            (upperTurningBranch_spec hμq hq0 hε hgt hr).1.1).ne')
      exact hrat.comp
        ((continuousOn_upperTurningBranch hμq hq0 hε).continuousAt (Ioo_mem_nhds hgt hr))
    have hy1 := (hasDerivAt_planarPotentialUDeriv1 μ ε q
      (lowerTurningBranch_spec hμq hq0 hε hgt hr).1.1).continuousAt
    have hy2 := (hasDerivAt_planarPotentialUDeriv2 μ ε q
      (lowerTurningBranch_spec hμq hq0 hε hgt hr).1.1).continuousAt
    have hyE := (hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0
      (lowerTurningBranch_spec hμq hq0 hε hgt hr).1.1).continuousAt
    have hcy : ContinuousAt (fun u ↦ turningBranchSecondDeriv μ ε q (lowerTurningBranch μ ε q u))
        r := by
      have hrat : ContinuousAt (turningBranchSecondDeriv μ ε q) (lowerTurningBranch μ ε q r) := by
        rw [turningBranchSecondDeriv_def]
        exact (continuousAt_const.mul ((hy1.fun_pow 2).sub
          ((continuousAt_const.mul hyE).mul hy2))).div (hy1.fun_pow 3)
          (pow_ne_zero 3 (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε
            (lowerTurningBranch_spec hμq hq0 hε hgt hr).1.1
            (lowerTurningBranch_spec hμq hq0 hε hgt hr).1.2).ne)
      exact hrat.comp
        ((continuousOn_lowerTurningBranch hμq hq0 hε).continuousAt (Ioo_mem_nhds hgt hr))
    exact ((hcz.sub hcy).congr hcongr.symm).continuousWithinAt

private lemma hasDerivAt_and_integrable_timeMap {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    IntervalIntegrable (fun t ↦
        (deriv (deriv (upperTurningBranch μ ε q)) (s * t) -
          deriv (deriv (lowerTurningBranch μ ε q)) (s * t)) * t / Real.sqrt (1 - t ^ 2))
        volume 0 1 ∧
      HasDerivAt (positiveOrbitTimeMap μ ε q)
        (2 * ∫ t in (0 : ℝ)..1,
          (deriv (deriv (upperTurningBranch μ ε q)) (s * t) -
            deriv (deriv (lowerTurningBranch μ ε q)) (s * t)) * t / Real.sqrt (1 - t ^ 2)) s := by
  set γ := planarThresholdGamma μ ε q
  let s₁ := s / 2; let s₂ := (s + γ) / 2
  have hs₁ : 0 < s₁ := by dsimp [s₁]; linarith
  have hs_mem : s ∈ Ioo s₁ s₂ := ⟨by dsimp [s₁]; linarith, by dsimp [s₂]; linarith⟩
  have hs₂_lt : s₂ < γ := by dsimp [s₂]; linarith
  let D : ℝ → ℝ := fun r ↦ deriv (upperTurningBranch μ ε q) r - deriv (lowerTurningBranch μ ε q) r
  let D' : ℝ → ℝ := fun r ↦
    deriv (deriv (upperTurningBranch μ ε q)) r - deriv (deriv (lowerTurningBranch μ ε q)) r
  let Dext : ℝ → ℝ := fun r ↦ if r ≤ 0 then 2 / Real.sqrt (μ * (1 - q)) else D r
  let D'ext : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else D' r
  have hD'ext_cont := (continuous_extend_secondDerivDiff hμq hq0 hε).mono
    (fun r (hr : r ∈ Icc 0 s₂) ↦ hr.2.trans_lt hs₂_lt)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD'ext_cont
  let B : ℝ := max M 0
  have hB_nn : 0 ≤ B := le_max_right M 0
  let F : ℝ → ℝ → ℝ := fun x t ↦ D (x * t) / Real.sqrt (1 - t ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ D' (x * t) * t / Real.sqrt (1 - t ^ 2)
  have hmeas_inv : AEStronglyMeasurable (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2))⁻¹)
      (volume.restrict (uIoc 0 1)) :=
    ((Continuous.sqrt (continuous_const.sub (continuous_id.pow 2))).measurable.inv)
      |>.aestronglyMeasurable
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with x hx
    have hcont_num : ContinuousOn (fun t : ℝ ↦ Dext (x * t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuous_extend_derivDiff hμq hq0 hε).comp
        (continuous_const.mul continuous_id).continuousOn
        fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦
          (mul_le_of_le_one_right (hs₁.trans hx.1).le ht.2).trans_lt (hx.2.trans hs₂_lt)
    have hmeas_ext : AEStronglyMeasurable
        (fun t ↦ Dext (x * t) * (Real.sqrt (1 - t ^ 2))⁻¹) (volume.restrict (uIoc 0 1)) :=
      ((hcont_num.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul hmeas_inv
    refine hmeas_ext.congr ?_
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x * t := mul_pos (hs₁.trans hx.1) ht.1
    simp only [F, Dext, hxt.not_ge, ↓reduceIte, div_eq_mul_inv]
  have hF_int : IntervalIntegrable (F s) volume 0 1 :=
    intervalIntegrable_acp_diff hμq hq0 hε hs0 hsγ
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (uIoc 0 1)) := by
    have hcont_num : ContinuousOn (fun t : ℝ ↦ D'ext (s * t) * t) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((continuous_extend_secondDerivDiff hμq hq0 hε).comp
        (continuous_const.mul continuous_id).continuousOn
        fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦
          (mul_le_of_le_one_right hs0.le ht.2).trans_lt hsγ).mul continuousOn_id
    have hmeas_ext : AEStronglyMeasurable
        (fun t ↦ (D'ext (s * t) * t) * (Real.sqrt (1 - t ^ 2))⁻¹)
        (volume.restrict (uIoc 0 1)) :=
      ((hcont_num.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul hmeas_inv
    refine hmeas_ext.congr ?_
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hst : 0 < s * t := mul_pos hs0 ht.1
    simp only [F', D'ext, hst.not_ge, ↓reduceIte, div_eq_mul_inv]
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ x ∈ Ioo s₁ s₂,
      ‖F' x t‖ ≤ B * (Real.sqrt (1 - t ^ 2))⁻¹ := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hxt_pos : 0 < x * t := mul_pos (hs₁.trans hx.1) ht.1
    have hxt_mem : x * t ∈ Icc 0 s₂ :=
      ⟨hxt_pos.le, (mul_le_of_le_one_right (hs₁.trans hx.1).le ht.2).trans hx.2.le⟩
    have hbnd : ‖D' (x * t)‖ ≤ B := by
      have h1 : ‖D'ext (x * t)‖ ≤ M := hM (x * t) hxt_mem
      change ‖if x * t ≤ 0 then 0 else D' (x * t)‖ ≤ M at h1
      simp only [hxt_pos.not_ge, ↓reduceIte] at h1
      exact h1.trans (le_max_left M 0)
    have hrt_nn : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
    dsimp only [F']
    rw [norm_div, norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hrt_nn, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hrt_nn)
    calc ‖D' (x * t)‖ * t ≤ B * 1 :=
        mul_le_mul hbnd ht.2 ht.1.le hB_nn
      _ = B := mul_one B
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ x ∈ Ioo s₁ s₂,
      HasDerivAt (fun x ↦ F x t) (F' x t) x := by
    have hnot1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
    filter_upwards [hnot1] with t ht1 ht x hx
    rw [uIoc_of_le zero_le_one] at ht
    have hxt : x * t ∈ Ioo 0 γ :=
      ⟨mul_pos (hs₁.trans hx.1) ht.1,
        (mul_lt_of_lt_one_right (hs₁.trans hx.1) (lt_of_le_of_ne ht.2 ht1)).trans
          (hx.2.trans hs₂_lt)⟩
    have hdD : HasDerivAt D (D' (x * t)) (x * t) := by
      have h1 := hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hxt.1 hxt.2
      have h2 := hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hxt.1 hxt.2
      exact (h1.sub h2).congr_deriv (by dsimp only [D']; rw [h1.deriv, h2.deriv])
    have hmul : HasDerivAt (fun r : ℝ ↦ r * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    exact ((hdD.comp x hmul).div_const (Real.sqrt (1 - t ^ 2)))
  obtain ⟨hint, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hs_mem.1 hs_mem.2) hF_meas hF_int hF'_meas h_bound
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul B) h_diff
  refine ⟨hint, (hd.const_mul 2).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hs0 hsγ] with x hx
  exact positiveOrbitTimeMap_eq_acp_integral hμq hq0 hε hx.1 hx.2

/-- Differentiation under the integral sign for `positiveOrbitTimeMap` on `(0, γ)`:
`T'(s) = 2 * ∫ t in 0..1, (z''(s * t) - y''(s * t)) * t / √(1 - t^2)`. -/
theorem hasDerivAt_positiveOrbitTimeMap {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    HasDerivAt (positiveOrbitTimeMap μ ε q)
      (2 * ∫ t in (0 : ℝ)..1,
        (deriv (deriv (upperTurningBranch μ ε q)) (s * t) -
          deriv (deriv (lowerTurningBranch μ ε q)) (s * t)) * t / Real.sqrt (1 - t ^ 2)) s :=
  (hasDerivAt_and_integrable_timeMap hμq hq0 hε hs0 hsγ).2

/-- Strict positivity `T'(s) > 0` of the derivative of `positiveOrbitTimeMap` on `(0, γ)`. -/
theorem deriv_positiveOrbitTimeMap_pos {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    0 < deriv (positiveOrbitTimeMap μ ε q) s := by
  obtain ⟨hint, hd⟩ := hasDerivAt_and_integrable_timeMap hμq hq0 hε hs0 hsγ
  rw [hd.deriv]; refine mul_pos two_pos ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hf_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (deriv (deriv (upperTurningBranch μ ε q)) (s * t) -
      deriv (deriv (lowerTurningBranch μ ε q)) (s * t)) * t / Real.sqrt (1 - t ^ 2) := fun t ht ↦
    div_pos (mul_pos (turningBranchSecondDeriv_sub_pos hμq hq0 hε (mul_pos hs0 ht.1)
      ((mul_lt_of_lt_one_right hs0 ht.2).trans hsγ)) ht.1)
      (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact (hf_pos t ht).le)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)).mpr ?_
  exact lt_of_lt_of_le (by simp : 0 < volume (Ioo (0 : ℝ) 1))
    (measure_mono fun t ht ↦ ⟨(hf_pos t ht).ne', ht⟩)

/-- Continuity of `positiveOrbitTimeMap` on `(0, γ)`. -/
theorem continuousOn_positiveOrbitTimeMap {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContinuousOn (positiveOrbitTimeMap μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) :=
  fun _ hs ↦ (hasDerivAt_positiveOrbitTimeMap hμq hq0 hε hs.1 hs.2).continuousAt.continuousWithinAt

/-- Strict monotonicity of `positiveOrbitTimeMap` on `(0, γ)`. -/
theorem strictMonoOn_positiveOrbitTimeMap {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictMonoOn (positiveOrbitTimeMap μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_positiveOrbitTimeMap hμq hq0 hε)
    fun _ hs ↦ by rw [interior_Ioo] at hs; exact deriv_positiveOrbitTimeMap_pos hμq hq0 hε hs.1 hs.2

/-! ### 2. Endpoint Limits, Exact Images, Mode Counting, and Witnesses -/

private lemma lt_of_strictMonoOn_tendsto_left {f : ℝ → ℝ} {a b L₁ s : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hL₁ : Tendsto f (𝓝[>] a) (𝓝 L₁)) (hs : s ∈ Ioo a b) :
    L₁ < f s := by
  have hm : (a + s) / 2 ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have hlo : L₁ ≤ f ((a + s) / 2) := le_of_tendsto hL₁ (by
    filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht
    exact (hmono ⟨ht.1, ht.2.trans hm.2⟩ hm ht.2).le)
  exact hlo.trans_lt (hmono hm hs (by linarith [hs.1]))

private lemma mem_image_of_iv_bounds {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hL₁ : ∀ᶠ s in 𝓝[>] a, f s < y)
    (hL₂ : ∀ s₁ ∈ Ioo a b, ∀ᶠ s in 𝓝[<] b, y < f s) : y ∈ f '' Ioo a b := by
  have hev₁ : ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a b ∧ f s < y :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hab) hL₁
  obtain ⟨s₁, hs₁, hf₁⟩ := hev₁.exists
  have hev₂ : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo s₁ b ∧ y < f s :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hs₁.2) (hL₂ s₁ hs₁)
  obtain ⟨s₂, hs₂, hf₂⟩ := hev₂.exists
  have hsub : Icc s₁ s₂ ⊆ Ioo a b := fun _ ht ↦ ⟨hs₁.1.trans_le ht.1, ht.2.trans_lt hs₂.2⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hs₂.1.le (hcont.mono hsub) ⟨hf₁.le, hf₂.le⟩
  exact ⟨s, hsub hs, hfs⟩

private lemma image_Ioo_of_strictMonoOn_nhds {f : ℝ → ℝ} {a b L₁ L₂ : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Ioo a b)) (hcont : ContinuousOn f (Ioo a b))
    (hL₁ : Tendsto f (𝓝[>] a) (𝓝 L₁)) (hL₂ : Tendsto f (𝓝[<] b) (𝓝 L₂)) :
    f '' Ioo a b = Ioo L₁ L₂ := by
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩
    have hm : (s + b) / 2 ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hhi : f ((s + b) / 2) ≤ L₂ := ge_of_tendsto hL₂ (by
      filter_upwards [Ioo_mem_nhdsLT hm.2] with t ht
      exact (hmono hm ⟨hm.1.trans ht.1, ht.2⟩ ht.1).le)
    exact ⟨lt_of_strictMonoOn_tendsto_left hmono hL₁ hs,
      (hmono hs hm (by linarith [hs.2])).trans_le hhi⟩
  · intro hy
    exact mem_image_of_iv_bounds hab hcont (hL₁.eventually (Iio_mem_nhds hy.1))
      fun _ _ ↦ hL₂.eventually (Ioi_mem_nhds hy.2)

private lemma image_Ioo_of_strictMonoOn_atTop {f : ℝ → ℝ} {a b L₁ : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Ioo a b)) (hcont : ContinuousOn f (Ioo a b))
    (hL₁ : Tendsto f (𝓝[>] a) (𝓝 L₁)) (hTop : Tendsto f (𝓝[<] b) atTop) :
    f '' Ioo a b = Ioi L₁ := by
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩; exact lt_of_strictMonoOn_tendsto_left hmono hL₁ hs
  · intro hy
    exact mem_image_of_iv_bounds hab hcont (hL₁.eventually (Iio_mem_nhds hy))
      fun _ _ ↦ hTop.eventually (Ioi_mem_atTop y)

/-- Unified limit of `positiveOrbitTimeMap` as `s → 0⁺`: `T(s) → 2π / √(μ (1 - q))`. -/
theorem tendsto_positiveOrbitTimeMap_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (positiveOrbitTimeMap μ ε q) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (μ * (1 - q)))) := by
  have hγ := planarThresholdGamma_pos_of_well hμq hq0 hε
  let D : ℝ → ℝ := fun u ↦ deriv (upperTurningBranch μ ε q) u - deriv (lowerTurningBranch μ ε q) u
  have hD_lim : Tendsto D (𝓝[>] 0) (𝓝 (2 / Real.sqrt (μ * (1 - q)))) := by
    have h := (tendsto_deriv_upperTurningBranch_zero hμq hq0 hε).sub
      (tendsto_deriv_lowerTurningBranch_zero hμq hq0 hε)
    rwa [show 1 / Real.sqrt (μ * (1 - q)) - -1 / Real.sqrt (μ * (1 - q)) =
      2 / Real.sqrt (μ * (1 - q)) by ring] at h
  have hpi_lim : Tendsto (fun s ↦ Real.pi * D s) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (μ * (1 - q)))) := by
    simpa only [show Real.pi * (2 / Real.sqrt (μ * (1 - q))) =
      2 * Real.pi / Real.sqrt (μ * (1 - q)) by ring] using hD_lim.const_mul Real.pi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpi_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
    rw [positiveOrbitTimeMap_eq_acp_integral hμq hq0 hε hs.1 hs.2]
    have hDint := intervalIntegrable_acp_diff hμq hq0 hε hs.1 hs.2
    have hle : ∫ t in (0 : ℝ)..1, (2 / Real.sqrt (μ * (1 - q))) * (Real.sqrt (1 - t ^ 2))⁻¹ ≤
        ∫ t in (0 : ℝ)..1, D (s * t) / Real.sqrt (1 - t ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _) hDint ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [div_eq_mul_inv]
      have hst : s * t ∈ Ioo 0 (planarThresholdGamma μ ε q) :=
        ⟨mul_pos hs.1 ht.1, (mul_lt_of_lt_one_right hs.1 ht.2).trans hs.2⟩
      exact mul_le_mul_of_nonneg_right
        (lt_of_strictMonoOn_tendsto_left (strictMonoOn_turningBranchDerivDiff hμq hq0 hε)
          hD_lim hst).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq] at hle
    linarith [show 2 * ((2 / Real.sqrt (μ * (1 - q))) * (Real.pi / 2)) =
      2 * Real.pi / Real.sqrt (μ * (1 - q)) by ring]
  · filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
    rw [positiveOrbitTimeMap_eq_acp_integral hμq hq0 hε hs.1 hs.2]
    have hDint := intervalIntegrable_acp_diff hμq hq0 hε hs.1 hs.2
    have hle : ∫ t in (0 : ℝ)..1, D (s * t) / Real.sqrt (1 - t ^ 2) ≤
        ∫ t in (0 : ℝ)..1, D s * (Real.sqrt (1 - t ^ 2))⁻¹ := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hDint
        (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (strictMonoOn_turningBranchDerivDiff hμq hq0 hε
          ⟨mul_pos hs.1 ht.1, (mul_lt_of_lt_one_right hs.1 ht.2).trans hs.2⟩ hs
          (mul_lt_of_lt_one_right hs.1 ht.2)).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq] at hle
    linarith [show 2 * (D s * (Real.pi / 2)) = Real.pi * D s by ring]

/-- Limit as `s → 0⁺` in the superlinear defocusing (BVB) regime `ε = -1, μ < 0, 1 < q`. -/
theorem tendsto_positiveOrbitTimeMap_zero_of_neg_one_one_lt {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    Tendsto (positiveOrbitTimeMap μ (-1) q) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt (-μ * (q - 1)))) := by
  have h := tendsto_positiveOrbitTimeMap_zero (μ := μ) (ε := -1) (q := q)
    (by nlinarith) (by linarith) (by rw [abs_of_neg hμ]; ring)
  rwa [show μ * (1 - q) = -μ * (q - 1) by ring] at h

private lemma homoclinic_subst_facts {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun u : ℝ ↦ (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹)
        (Ioo 0 (planarZeroIntercept μ q)) ∧
      2 * ∫ u in (0 : ℝ)..planarZeroIntercept μ q, (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹ =
        2 * Real.pi / ((1 - q) * Real.sqrt μ) := by
  set xstar := planarZeroIntercept μ q
  have hxstar : 0 < xstar := planarZeroIntercept_pos hμ.ne' (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hq1_pos : 0 < q + 1 := by linarith
  have hp_pos : 0 < 2 / (1 - q) := div_pos two_pos h1q
  let φ : ℝ → ℝ := fun t ↦ xstar * Real.sin t ^ (2 / (1 - q))
  have himg : φ '' Ioo 0 (Real.pi / 2) = Ioo 0 xstar := by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩
      have hs : Real.sin t ∈ Ioo (0 : ℝ) 1 := image_sin_Ioo ▸ ⟨t, ht, rfl⟩
      exact ⟨mul_pos hxstar (Real.rpow_pos_of_pos hs.1 _), by
        have hlt : Real.sin t ^ (2 / (1 - q)) < 1 := Real.rpow_lt_one hs.1.le hs.2 hp_pos
        nlinarith⟩
    · intro hu
      have hrat : u / xstar ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu.1 hxstar, (div_lt_one hxstar).mpr hu.2⟩
      have hbase : (u / xstar) ^ ((1 - q) / 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hrat.1 _, Real.rpow_lt_one hrat.1.le hrat.2 (by positivity)⟩
      rw [← image_sin_Ioo] at hbase; obtain ⟨t, ht, hst⟩ := hbase
      refine ⟨t, ht, ?_⟩
      dsimp only [φ]
      rw [hst, ← Real.rpow_mul hrat.1.le, show (1 - q) / 2 * (2 / (1 - q)) = 1 by
        field_simp [h1q.ne'], Real.rpow_one, mul_div_cancel₀ _ hxstar.ne']
  have hinj : InjOn φ (Ioo 0 (Real.pi / 2)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 : Real.sin t₁ ∈ Ioo (0 : ℝ) 1 := image_sin_Ioo ▸ ⟨t₁, ht₁, rfl⟩
    have h2 : Real.sin t₂ ∈ Ioo (0 : ℝ) 1 := image_sin_Ioo ▸ ⟨t₂, ht₂, rfl⟩
    have hr := mul_left_cancel₀ hxstar.ne' heq
    have hs : Real.sin t₁ = Real.sin t₂ := by
      have := congr_arg (fun z : ℝ ↦ z ^ ((1 - q) / 2)) hr
      simp only [← Real.rpow_mul h1.1.le, ← Real.rpow_mul h2.1.le,
        show 2 / (1 - q) * ((1 - q) / 2) = 1 by field_simp [h1q.ne'], Real.rpow_one] at this
      exact this
    exact injOn_sin_Ioo ht₁ ht₂ hs
  let φ' : ℝ → ℝ := fun t ↦
    xstar * (2 / (1 - q)) * Real.sin t ^ ((q + 1) / (1 - q)) * Real.cos t
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (φ' t) (Ioo 0 (Real.pi / 2)) t :=
    fun t ht ↦ by
      have hs : Real.sin t ∈ Ioo (0 : ℝ) 1 := image_sin_Ioo ▸ ⟨t, ht, rfl⟩
      have hd := ((Real.hasDerivAt_rpow_const (p := 2 / (1 - q)) (Or.inl hs.1.ne')).comp t
        (Real.hasDerivAt_sin t)).const_mul xstar
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      rw [show 2 / (1 - q) - 1 = (q + 1) / (1 - q) by field_simp [h1q.ne']; ring]; dsimp [φ']; ring
  have hxstar_pow : 2 / (q + 1) * xstar ^ (q + 1) = μ * xstar ^ 2 := by
    have h0 := planarZeroIntercept_rpow_sub_one μ (by linarith) hq1.ne
    rw [abs_of_pos hμ] at h0
    have hpow : xstar ^ (q + 1) = xstar ^ 2 * xstar ^ (q - 1) := by
      conv_lhs => rw [show q + 1 = (2 : ℝ) + (q - 1) by ring]
      rw [Real.rpow_add hxstar, Real.rpow_two]
    rw [hpow, h0]; field_simp [hq1_pos.ne']
  have heqOn : EqOn (fun t ↦ |φ' t| • (Real.sqrt (-planarPotentialU μ 1 q (φ t)))⁻¹)
      (fun _ ↦ 2 / ((1 - q) * Real.sqrt μ)) (Ioo 0 (Real.pi / 2)) := fun t ht ↦ by
    have hsin : Real.sin t ∈ Ioo (0 : ℝ) 1 := image_sin_Ioo ▸ ⟨t, ht, rfl⟩
    have hs : 0 < Real.sin t := hsin.1
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hφ_pos : 0 < φ t := mul_pos hxstar (Real.rpow_pos_of_pos hs _)
    have hφ'_pos : 0 < φ' t := by dsimp [φ']; positivity
    have hsq_sin : (Real.sin t ^ (2 / (1 - q))) ^ 2 =
        Real.sin t ^ (2 * (q + 1) / (1 - q)) * Real.sin t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_two (Real.sin t),
        ← Real.rpow_add hs]
      congr 1; field_simp [h1q.ne']; ring
    have hpow_sin : (Real.sin t ^ (2 / (1 - q))) ^ (q + 1) =
        Real.sin t ^ (2 * (q + 1) / (1 - q)) := by
      rw [← Real.rpow_mul hs.le]; congr 1; ring
    have hnegU : -planarPotentialU μ 1 q (φ t) =
        (Real.sqrt μ * xstar * Real.sin t ^ ((q + 1) / (1 - q)) * Real.cos t) ^ 2 := by
      rw [planarPotentialU_apply, abs_of_pos hφ_pos]; dsimp only [φ]
      rw [mul_pow, Real.mul_rpow hxstar.le (Real.rpow_nonneg hs.le _), hsq_sin, hpow_sin]
      have h1 : 2 * 1 / (q + 1) * (xstar ^ (q + 1) * Real.sin t ^ (2 * (q + 1) / (1 - q))) =
          μ * xstar ^ 2 * Real.sin t ^ (2 * (q + 1) / (1 - q)) := by
        rw [show 2 * 1 / (q + 1) * (xstar ^ (q + 1) * Real.sin t ^ (2 * (q + 1) / (1 - q))) =
          (2 / (q + 1) * xstar ^ (q + 1)) * Real.sin t ^ (2 * (q + 1) / (1 - q)) by ring,
          hxstar_pow]
      have h2 : (Real.sin t ^ ((q + 1) / (1 - q))) ^ 2 = Real.sin t ^ (2 * (q + 1) / (1 - q)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hs.le]; congr 1; ring
      calc -(μ * (xstar ^ 2 * (Real.sin t ^ (2 * (q + 1) / (1 - q)) * Real.sin t ^ 2)) -
              2 * 1 / (q + 1) * (xstar ^ (q + 1) * Real.sin t ^ (2 * (q + 1) / (1 - q))))
          = μ * xstar ^ 2 * Real.sin t ^ (2 * (q + 1) / (1 - q)) * (1 - Real.sin t ^ 2) := by
            rw [h1]; ring
        _ = μ * xstar ^ 2 * (Real.sin t ^ ((q + 1) / (1 - q))) ^ 2 * Real.cos t ^ 2 := by
            rw [← Real.cos_sq', h2]
        _ = (Real.sqrt μ * xstar * Real.sin t ^ ((q + 1) / (1 - q)) * Real.cos t) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hμ.le]
    dsimp only; rw [smul_eq_mul, abs_of_pos hφ'_pos, hnegU,
      Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt μ * xstar * Real.sin t ^ ((q + 1) / (1 - q)) *
        Real.cos t)]
    dsimp only [φ']
    have hμs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have hsr : Real.sin t ^ ((q + 1) / (1 - q)) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp [h1q.ne', hμs, hxstar.ne', hsr, hc.ne']
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (Real.pi / 2)) ≠ ⊤)).congr_fun
      heqOn.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le hxstar.le, integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo heqOn, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), sub_zero]
    field_simp [h1q.ne', (Real.sqrt_pos.mpr hμ).ne']

/-- Exact homoclinic loop period integral in the sublinear focusing regime (`ε = 1, μ > 0,
0 < q < 1`): `2 * ∫ u in 0..x_*, (-U(u))^{-1/2} = 2π / ((1 - q) √μ)`. -/
theorem homoclinic_integral_eq {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * ∫ u in (0 : ℝ)..planarZeroIntercept μ q, (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹ =
      2 * Real.pi / ((1 - q) * Real.sqrt μ) :=
  (homoclinic_subst_facts hμ hq0 hq1).2

private lemma tendsto_homoclinic_trunc_integral {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun s ↦ 2 * ∫ u in lowerTurningBranch μ 1 q s..upperTurningBranch μ 1 q s,
        (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹)
      (𝓝[<] planarThresholdGamma μ 1 q) (𝓝 (2 * Real.pi / ((1 - q) * Real.sqrt μ))) := by
  have hμq : 0 < μ * (1 - q) := mul_pos hμ (sub_pos.mpr hq1)
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  set γ := planarThresholdGamma μ 1 q; set c := planarCriticalPoint μ q
  set xstar := planarZeroIntercept μ q
  have hγ : 0 < γ := planarThresholdGamma_pos_of_well hμq hq0 hε
  have hc : 0 < c := planarCriticalPoint_pos hμ.ne'
  have hcx : c < xstar := planarCriticalPoint_lt_planarZeroIntercept hμ.ne' hq0 hq1.ne
  obtain ⟨hint_all, hval_all⟩ := homoclinic_subst_facts hμ hq0 hq1
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹
  have hg_ii : IntervalIntegrable g volume 0 xstar :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hc.trans hcx).le).mpr hint_all
  have hg_uIcc : IntegrableOn g (uIcc 0 xstar) := by
    rw [uIcc_of_le (hc.trans hcx).le]; exact hint_all.congr_set_ae Ioo_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (Icc 0 xstar) := by
    simpa only [uIcc_of_le (hc.trans hcx).le] using
      intervalIntegral.continuousOn_primitive_interval hg_uIcc
  have hleft : Tendsto (fun s ↦ ∫ u in (0 : ℝ)..lowerTurningBranch μ 1 q s, g u) (𝓝[<] γ)
      (𝓝 0) := by
    have ht : Tendsto (lowerTurningBranch μ 1 q) (𝓝[<] γ) (𝓝[Icc 0 xstar] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_lowerTurningBranch_gamma hμq hq0 hε) (by
          filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
          exact ⟨(lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1.le,
            ((lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.2.trans hcx).le⟩)
    simpa only [Function.comp_def, intervalIntegral.integral_same] using
      (hprim.continuousWithinAt ⟨le_rfl, (hc.trans hcx).le⟩).tendsto.comp ht
  have hright : Tendsto (fun s ↦ ∫ u in (0 : ℝ)..upperTurningBranch μ 1 q s, g u) (𝓝[<] γ)
      (𝓝 (∫ u in (0 : ℝ)..xstar, g u)) := by
    have ht : Tendsto (upperTurningBranch μ 1 q) (𝓝[<] γ) (𝓝[Icc 0 xstar] xstar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_upperTurningBranch_gamma hμq hq0 hε) (by
          filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
          exact ⟨(hc.trans (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1).le,
            (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.2.le⟩)
    exact (hprim.continuousWithinAt ⟨(hc.trans hcx).le, le_rfl⟩).tendsto.comp ht
  have hsub : Tendsto (fun s ↦ 2 * ((∫ u in (0 : ℝ)..upperTurningBranch μ 1 q s, g u) -
      ∫ u in (0 : ℝ)..lowerTurningBranch μ 1 q s, g u)) (𝓝[<] γ)
      (𝓝 (2 * Real.pi / ((1 - q) * Real.sqrt μ))) := by
    have h := (hright.sub hleft).const_mul 2
    rw [sub_zero] at h; rwa [show 2 * ∫ u in (0 : ℝ)..xstar, g u =
      2 * Real.pi / ((1 - q) * Real.sqrt μ) from hval_all] at h
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
  have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hu_y : lowerTurningBranch μ 1 q s ∈ uIcc 0 xstar := by
    rw [uIcc_of_le (hc.trans hcx).le]; exact ⟨hy.1.1.le, (hy.1.2.trans hcx).le⟩
  have hu_z : upperTurningBranch μ 1 q s ∈ uIcc 0 xstar := by
    rw [uIcc_of_le (hc.trans hcx).le]; exact ⟨(hc.trans hz.1.1).le, hz.1.2.le⟩
  have h1 := hg_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hu_y)
  have h2 := hg_ii.mono_set (uIcc_subset_uIcc hu_y hu_z)
  congr 1; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Finite endpoint limit at `s → γ⁻` in the sublinear focusing regime (`ε = 1, μ > 0, 0 < q < 1`):
`T(s) → 2π / ((1 - q) √μ)`. -/
theorem tendsto_positiveOrbitTimeMap_gamma_of_pos_one_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    Tendsto (positiveOrbitTimeMap μ 1 q) (𝓝[<] planarThresholdGamma μ 1 q)
      (𝓝 (2 * Real.pi / ((1 - q) * Real.sqrt μ))) := by
  have hμq : 0 < μ * (1 - q) := mul_pos hμ (sub_pos.mpr hq1)
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  set γ := planarThresholdGamma μ 1 q; set c := planarCriticalPoint μ q
  set xstar := planarZeroIntercept μ q
  have hγ : 0 < γ := planarThresholdGamma_pos_of_well hμq hq0 hε
  have hc : 0 < c := planarCriticalPoint_pos hμ.ne'
  have hcx : c < xstar := planarCriticalPoint_lt_planarZeroIntercept hμ.ne' hq0 hq1.ne
  obtain ⟨hint_all, hval_all⟩ := homoclinic_subst_facts hμ hq0 hq1
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (-planarPotentialU μ 1 q u))⁻¹
  have hsqγ : γ ^ 2 = -planarPotentialU μ 1 q c :=
    sq_planarThresholdGamma_eq_neg_planarPotentialU hμq hq0 hε
  have hg_eq : ∀ u, γ ^ 2 - positiveEnergyOffset μ 1 q u = -planarPotentialU μ 1 q u := fun u ↦ by
    rw [positiveEnergyOffset_apply, hsqγ]; ring
  have hg_fun : (fun u ↦ (Real.sqrt (γ ^ 2 - positiveEnergyOffset μ 1 q u))⁻¹) = g :=
    funext fun u ↦ by dsimp only [g]; rw [hg_eq]
  have hint_hi : IntegrableOn g (Ioo c xstar) := hint_all.mono_set (Ioo_subset_Ioo hc.le le_rfl)
  have hint_lo : IntegrableOn g (Ioo 0 c) := hint_all.mono_set (Ioo_subset_Ioo le_rfl hcx.le)
  have hφ_img := image_upperTurningBranch_comp_mul hμq hq0 hε hγ le_rfl
  have hψ_img := image_lowerTurningBranch_comp_mul hμq hq0 hε hγ le_rfl
  have hγeq : γ = planarThresholdGamma μ 1 q := rfl
  simp only [hγeq, ↓reduceIte] at hφ_img hψ_img
  obtain ⟨hφ_inj, hφ_d, hφ_eq⟩ := upperBranch_comp_deriv hμq hq0 hε hγ le_rfl
  obtain ⟨hψ_inj, hψ_d, hψ_eq⟩ := lowerBranch_comp_deriv hμq hq0 hε hγ le_rfl
  have hint_zγ : IntegrableOn (fun t ↦ deriv (upperTurningBranch μ 1 q) (γ * t) /
      Real.sqrt (1 - t ^ 2)) (Ioo 0 1) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_d hφ_inj
      (fun u ↦ (Real.sqrt (γ ^ 2 - positiveEnergyOffset μ 1 q u))⁻¹)).mp
      (by rw [hφ_img, hg_fun]; exact hint_hi)
    exact h.congr_fun hφ_eq measurableSet_Ioo
  have hint_yγ : IntegrableOn (fun t ↦ -deriv (lowerTurningBranch μ 1 q) (γ * t) /
      Real.sqrt (1 - t ^ 2)) (Ioo 0 1) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hψ_d hψ_inj
      (fun u ↦ (Real.sqrt (γ ^ 2 - positiveEnergyOffset μ 1 q u))⁻¹)).mp
      (by rw [hψ_img, hg_fun]; exact hint_lo)
    exact h.congr_fun hψ_eq measurableSet_Ioo
  have hsum_γ : 2 * ∫ t in (0 : ℝ)..1,
      (deriv (upperTurningBranch μ 1 q) (γ * t) - deriv (lowerTurningBranch μ 1 q) (γ * t)) /
        Real.sqrt (1 - t ^ 2) = 2 * Real.pi / ((1 - q) * Real.sqrt μ) := by
    have h1 : ∫ u in (0 : ℝ)..c, g u = ∫ t in (0 : ℝ)..1,
        -deriv (lowerTurningBranch μ 1 q) (γ * t) / Real.sqrt (1 - t ^ 2) := by
      rw [intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo, ← hg_fun, ← hψ_img,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_d hψ_inj,
        setIntegral_congr_fun measurableSet_Ioo hψ_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
    have h2 : ∫ u in c..xstar, g u = ∫ t in (0 : ℝ)..1,
        deriv (upperTurningBranch μ 1 q) (γ * t) / Real.sqrt (1 - t ^ 2) := by
      rw [intervalIntegral.integral_of_le hcx.le, integral_Ioc_eq_integral_Ioo, ← hg_fun, ← hφ_img,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_d hφ_inj,
        setIntegral_congr_fun measurableSet_Ioo hφ_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [← hval_all]; congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mpr hint_lo)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcx.le).mpr hint_hi), h1, h2,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_yγ)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_zγ)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hg_ii : IntervalIntegrable g volume 0 xstar :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hc.trans hcx).le).mpr hint_all
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_homoclinic_trunc_integral hμ hq0 hq1)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
    rw [positiveOrbitTimeMap_apply]
    have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
    have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
    have hyz : lowerTurningBranch μ 1 q s ≤ upperTurningBranch μ 1 q s := (hy.1.2.trans hz.1.1).le
    have hgi : IntervalIntegrable g volume (lowerTurningBranch μ 1 q s)
        (upperTurningBranch μ 1 q s) := hg_ii.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (hc.trans hcx).le]; exact ⟨hy.1.1.le, (hy.1.2.trans hcx).le⟩)
      (by rw [uIcc_of_le (hc.trans hcx).le]; exact ⟨(hc.trans hz.1.1).le, hz.1.2.le⟩))
    obtain ⟨hl, hu, _, _⟩ := timeMap_halves_integrable hμq hq0 hε hs.1 hs.2
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict hyz hgi
      (hl.trans hu) ?_) zero_le_two
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hEs : positiveEnergyOffset μ 1 q u < s ^ 2 := by
      rcases lt_trichotomy u c with hlt | rfl | hgt
      · rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
          ⟨hy.1.1.le, hy.1.2.le⟩ ⟨(hy.1.1.trans hu.1).le, hlt.le⟩ hu.1
      · rw [positiveEnergyOffset_planarCriticalPoint]; exact sq_pos_of_pos hs.1
      · rw [← hz.2]; exact strictMonoOn_positiveEnergyOffset hμq hq0 hε hgt.le hz.1.1.le hu.2
    have hlt : s ^ 2 - positiveEnergyOffset μ 1 q u ≤ -planarPotentialU μ 1 q u := by
      rw [← hg_eq]; nlinarith [hs.1, hs.2]
    exact inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hEs)) (Real.sqrt_le_sqrt hlt)
  · filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
    rw [positiveOrbitTimeMap_eq_acp_integral hμq hq0 hε hs.1 hs.2, ← hsum_γ]
    have hi_γ : IntervalIntegrable (fun t ↦ (deriv (upperTurningBranch μ 1 q) (γ * t) -
        deriv (lowerTurningBranch μ 1 q) (γ * t)) / Real.sqrt (1 - t ^ 2)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((hint_zγ.add hint_yγ).congr_fun
          (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo)
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegrable_acp_diff hμq hq0 hε hs.1 hs.2) hi_γ ?_) zero_le_two
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle := (strictMonoOn_turningBranchDerivDiff hμq hq0 hε
      ⟨mul_pos hs.1 ht.1, (mul_lt_of_lt_one_right hs.1 ht.2).trans hs.2⟩
      ⟨mul_pos hγ ht.1, mul_lt_of_lt_one_right hγ ht.2⟩
      (mul_lt_mul_of_pos_right hs.2 ht.1)).le
    exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)

/-- Exact image of `positiveOrbitTimeMap` in the sublinear focusing regime
(`ε = 1, μ > 0, 0 < q < 1`): `(2π / √(μ (1 - q)), 2π / ((1 - q) √μ))`. -/
theorem image_positiveOrbitTimeMap_of_pos_one_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    positiveOrbitTimeMap μ 1 q '' Ioo 0 (planarThresholdGamma μ 1 q) =
      Ioo (2 * Real.pi / Real.sqrt (μ * (1 - q))) (2 * Real.pi / ((1 - q) * Real.sqrt μ)) := by
  have hμq : 0 < μ * (1 - q) := mul_pos hμ (sub_pos.mpr hq1)
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  exact image_Ioo_of_strictMonoOn_nhds (planarThresholdGamma_pos_of_well hμq hq0 hε)
    (strictMonoOn_positiveOrbitTimeMap hμq hq0 hε)
    (continuousOn_positiveOrbitTimeMap hμq hq0 hε)
    (tendsto_positiveOrbitTimeMap_zero hμq hq0 hε)
    (tendsto_positiveOrbitTimeMap_gamma_of_pos_one_lt_one hμ hq0 hq1)

/-- Exact mode-`k` uniqueness equivalence in the sublinear focusing regime (`ε = 1, μ > 0,
0 < q < 1`): a unique `s ∈ (0, γ)` solves `T(s) = 2π / k` iff `(1 - q) √μ < k < √(μ (1 - q))`. -/
theorem existsUnique_positiveOrbitTimeMap_mode_of_pos_one_lt_one_iff {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ 1 q) ∧
        positiveOrbitTimeMap μ 1 q s = 2 * Real.pi / (k : ℝ)) ↔
      (1 - q) * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt (μ * (1 - q)) := by
  have hμq : 0 < μ * (1 - q) := mul_pos hμ (sub_pos.mpr hq1)
  have hε : (1 : ℝ) * |μ| = μ := by rw [one_mul, abs_of_pos hμ]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmem : 2 * Real.pi / (k : ℝ) ∈
      Ioo (2 * Real.pi / Real.sqrt (μ * (1 - q))) (2 * Real.pi / ((1 - q) * Real.sqrt μ)) ↔
      (1 - q) * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt (μ * (1 - q)) := by
    rw [mem_Ioo, div_lt_div_iff_of_pos_left h2pi (Real.sqrt_pos.mpr hμq) hk_pos,
      div_lt_div_iff_of_pos_left h2pi hk_pos (mul_pos h1q (Real.sqrt_pos.mpr hμ)), and_comm]
  rw [← hmem, ← image_positiveOrbitTimeMap_of_pos_one_lt_one hμ hq0 hq1]
  have hmono := strictMonoOn_positiveOrbitTimeMap hμq hq0 hε
  exact ⟨fun ⟨s, ⟨hs, hT⟩, _⟩ ↦ ⟨s, hs, hT⟩,
    fun ⟨s, hs, hT⟩ ↦ ⟨s, ⟨hs, hT⟩, fun s' ⟨hs', hT'⟩ ↦ hmono.injOn hs' hs (hT'.trans hT.symm)⟩⟩

/-- Infinite endpoint limit at `s → γ⁻` in the superlinear defocusing (BVB) regime
(`ε = -1, μ < 0, 1 < q`): `T(s) → +∞` since `-U(u) ≤ (-μ) u²` near `0`. -/
theorem tendsto_positiveOrbitTimeMap_gamma_of_neg_one_one_lt {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    Tendsto (positiveOrbitTimeMap μ (-1) q) (𝓝[<] planarThresholdGamma μ (-1) q) atTop := by
  have hμq : 0 < μ * (1 - q) := by nlinarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε : (-1 : ℝ) * |μ| = μ := by rw [abs_of_neg hμ]; ring
  set γ := planarThresholdGamma μ (-1) q; set c := planarCriticalPoint μ q
  have hγ : 0 < γ := planarThresholdGamma_pos_of_well hμq hq0 hε
  have hc : 0 < c := planarCriticalPoint_pos hμ.ne
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hlog : Tendsto (fun s ↦ 2 / Real.sqrt (-μ) * Real.log (c / lowerTurningBranch μ (-1) q s))
      (𝓝[<] γ) atTop := by
    have hy_pos : Tendsto (lowerTurningBranch μ (-1) q) (𝓝[<] γ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_lowerTurningBranch_gamma hμq hq0 hε) (by
          filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
          exact (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1)
    have hdiv : Tendsto (fun s ↦ c / lowerTurningBranch μ (-1) q s) (𝓝[<] γ) atTop :=
      ((tendsto_inv_nhdsGT_zero.comp hy_pos).const_mul_atTop hc).congr fun s ↦ by
        dsimp only [Function.comp_apply]; rw [div_eq_mul_inv]
    exact (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (div_pos two_pos hsmu)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT hγ] with s hs
  have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt (s ^ 2 - positiveEnergyOffset μ (-1) q u))⁻¹
  obtain ⟨hfl, hfu, _, _⟩ := timeMap_halves_integrable hμq hq0 hε hs.1 hs.2
  have hnonneg_u : 0 ≤ ∫ u in c..upperTurningBranch μ (-1) q s, f u :=
    intervalIntegral.integral_nonneg hz.1.1.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv_int : IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt (-μ))⁻¹ * u⁻¹) volume
      (lowerTurningBranch μ (-1) q s) c :=
    (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun u hu ↦ by
      rw [uIcc_of_le hy.1.2.le] at hu; exact (hy.1.1.trans_le hu.1).ne')).const_mul _
  have hcmp : ∫ u in lowerTurningBranch μ (-1) q s..c, (Real.sqrt (-μ))⁻¹ * u⁻¹ ≤
      ∫ u in lowerTurningBranch μ (-1) q s..c, f u := by
    refine intervalIntegral.integral_mono_ae_restrict hy.1.2.le hinv_int hfl ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hy.1.1.trans hu.1
    have hEs : positiveEnergyOffset μ (-1) q u < s ^ 2 := by
      rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
        ⟨hy.1.1.le, hy.1.2.le⟩ ⟨hu0.le, hu.2.le⟩ hu.1
    have hsqγ := sq_planarThresholdGamma_eq_neg_planarPotentialU hμq hq0 hε
    have hle : s ^ 2 - positiveEnergyOffset μ (-1) q u ≤ (-μ) * u ^ 2 := by
      have hU : -planarPotentialU μ (-1) q u ≤ (-μ) * u ^ 2 := by
        rw [planarPotentialU_apply]
        have hterm : 0 ≤ 2 / (q + 1) * |u| ^ (q + 1) := by positivity
        linarith [show -(μ * u ^ 2 - 2 * (-1) / (q + 1) * |u| ^ (q + 1)) =
          (-μ) * u ^ 2 - 2 / (q + 1) * |u| ^ (q + 1) by ring]
      exact (by rw [positiveEnergyOffset_apply]; nlinarith [hs.1, hs.2, hsqγ] :
        s ^ 2 - positiveEnergyOffset μ (-1) q u ≤ -planarPotentialU μ (-1) q u).trans hU
    have hrt : Real.sqrt ((-μ) * u ^ 2) = Real.sqrt (-μ) * u := by
      rw [Real.sqrt_mul (neg_pos.mpr hμ).le, Real.sqrt_sq hu0.le]
    dsimp only [f]
    rw [show (Real.sqrt (-μ))⁻¹ * u⁻¹ = (Real.sqrt (-μ) * u)⁻¹ by rw [mul_inv], ← hrt]
    exact inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hEs)) (Real.sqrt_le_sqrt hle)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1.1 hc] at hcmp
  rw [positiveOrbitTimeMap_apply]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hfl hfu
  change 2 / Real.sqrt (-μ) * Real.log (c / lowerTurningBranch μ (-1) q s) ≤
    2 * ∫ u in lowerTurningBranch μ (-1) q s..upperTurningBranch μ (-1) q s, f u
  linarith [show 2 / Real.sqrt (-μ) * Real.log (c / lowerTurningBranch μ (-1) q s) =
    2 * ((Real.sqrt (-μ))⁻¹ * Real.log (c / lowerTurningBranch μ (-1) q s)) by ring]

/-- Exact image of `positiveOrbitTimeMap` in the superlinear defocusing (BVB) regime
(`ε = -1, μ < 0, 1 < q`): `(2π / √(-μ (q - 1)), ∞)`. -/
theorem image_positiveOrbitTimeMap_of_neg_one_one_lt {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    positiveOrbitTimeMap μ (-1) q '' Ioo 0 (planarThresholdGamma μ (-1) q) =
      Ioi (2 * Real.pi / Real.sqrt (-μ * (q - 1))) := by
  have hμq : 0 < μ * (1 - q) := by nlinarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε : (-1 : ℝ) * |μ| = μ := by rw [abs_of_neg hμ]; ring
  exact image_Ioo_of_strictMonoOn_atTop (planarThresholdGamma_pos_of_well hμq hq0 hε)
    (strictMonoOn_positiveOrbitTimeMap hμq hq0 hε)
    (continuousOn_positiveOrbitTimeMap hμq hq0 hε)
    (tendsto_positiveOrbitTimeMap_zero_of_neg_one_one_lt hμ hq)
    (tendsto_positiveOrbitTimeMap_gamma_of_neg_one_one_lt hμ hq)

/-- Exact mode-`k` uniqueness equivalence in the superlinear defocusing (Bidaut-Véron–Bouhar)
regime (`ε = -1, μ < 0, 1 < q`): for all `k ≥ 1` (including the fundamental mode `k = 1`), there
exists a unique `s ∈ (0, γ)` solving `T(s) = 2π / k` iff `k < √(-μ (q - 1))`. -/
theorem existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ (-1) q) ∧
        positiveOrbitTimeMap μ (-1) q s = 2 * Real.pi / (k : ℝ)) ↔
      (k : ℝ) < Real.sqrt (-μ * (q - 1)) := by
  have hμq : 0 < μ * (1 - q) := by nlinarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hε : (-1 : ℝ) * |μ| = μ := by rw [abs_of_neg hμ]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmem : 2 * Real.pi / (k : ℝ) ∈ Ioi (2 * Real.pi / Real.sqrt (-μ * (q - 1))) ↔
      (k : ℝ) < Real.sqrt (-μ * (q - 1)) := by
    rw [mem_Ioi, div_lt_div_iff_of_pos_left (mul_pos two_pos Real.pi_pos)
      (Real.sqrt_pos.mpr (by nlinarith)) hk_pos]
  rw [← hmem, ← image_positiveOrbitTimeMap_of_neg_one_one_lt hμ hq]
  have hmono := strictMonoOn_positiveOrbitTimeMap hμq hq0 hε
  exact ⟨fun ⟨s, ⟨hs, hT⟩, _⟩ ↦ ⟨s, hs, hT⟩,
    fun ⟨s, hs, hT⟩ ↦ ⟨s, ⟨hs, hT⟩, fun s' ⟨hs', hT'⟩ ↦ hmono.injOn hs' hs (hT'.trans hT.symm)⟩⟩

/-- Explicit fundamental-mode (`k = 1`) specialization in the superlinear defocusing
(Bidaut-Véron–Bouhar) regime (`ε = -1, μ < 0, 1 < q`): a unique positive `2π`-periodic orbit exists
iff `1 < -μ * (q - 1)`. -/
theorem existsUnique_positiveOrbitTimeMap_mode_one_of_neg_one_one_lt_iff {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ (-1) q) ∧
        positiveOrbitTimeMap μ (-1) q s = 2 * Real.pi) ↔
      1 < -μ * (q - 1) := by
  have h := existsUnique_positiveOrbitTimeMap_mode_of_neg_one_one_lt_iff hμ hq (k := 1) le_rfl
  rw [Nat.cast_one, div_one] at h; rw [h, Real.lt_sqrt zero_le_one, one_pow]

/-- Active `k = 1` positive-orbit mode witnesses in BOTH regimes (`μ = 3, ε = 1, q = 1/2` and
`μ = -1, ε = -1, q = 3`), together with a non-existence witness (`μ = -1, ε = -1, q = 3/2`). -/
theorem exists_positiveOrbitTimeMap_mode_witnesses :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma 3 1 (1 / 2)) ∧
      positiveOrbitTimeMap 3 1 (1 / 2) s = 2 * Real.pi) ∧
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma (-1) (-1) 3) ∧
      positiveOrbitTimeMap (-1) (-1) 3 s = 2 * Real.pi) ∧
    ¬ (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma (-1) (-1) (3 / 2)) ∧
      positiveOrbitTimeMap (-1) (-1) (3 / 2) s = 2 * Real.pi) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 - (1 / 2 : ℝ)) * Real.sqrt 3 < ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      have hsq : Real.sqrt 3 / 2 < 1 := by
        rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]; norm_num
      linarith
    have h2 : ((1 : ℕ) : ℝ) < Real.sqrt (3 * (1 - 1 / 2)) := by
      rw [Nat.cast_one, Real.lt_sqrt zero_le_one]; norm_num
    have h := (existsUnique_positiveOrbitTimeMap_mode_of_pos_one_lt_one_iff (μ := 3) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (k := 1) le_rfl).mpr ⟨h1, h2⟩
    simpa only [Nat.cast_one, div_one] using h
  · exact (existsUnique_positiveOrbitTimeMap_mode_one_of_neg_one_one_lt_iff (μ := -1) (q := 3)
      (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [existsUnique_positiveOrbitTimeMap_mode_one_of_neg_one_one_lt_iff (by norm_num)
      (by norm_num)]
    norm_num

end ODE
