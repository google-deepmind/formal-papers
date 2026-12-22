module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.KilledDensity

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Regularity and 1D Heat Equation of the Killed Brownian Transition Density

This module establishes the interior smoothness and 1D heat equation for
`movingBoundaryKilledDensity` on the open moving domain `{(t, x) | 0 < t ∧ x < F t}`:

1. **Kernel derivative bounds and off-diagonal smoothness**:
   uniform bounds on `brownianHeatKernel` and its partials `bhkDt`, `bhkDx`, `bhkDxx` both for
   positive time `r ≥ η > 0` and away from the spatial diagonal `|z| ≥ δ > 0`, together with
   infinite-order vanishing at `r = 0` for `z ≠ 0`.
2. **Joint continuity, Fréchet differentiability, spatial `C²` regularity, and heat PDE**:
   freezing the Fortet integration domain slightly above `t₀` and differentiating under the
   integral yields `continuousOn_movingBoundaryKilledDensity`,
   `hasFDerivAt_movingBoundaryKilledDensity`, `hasDerivAt_movingBoundaryKilledDensity_time`,
   `hasDerivAt_movingBoundaryKilledDensity_space`, `contDiffAt_movingBoundaryKilledDensity_space`,
   and `movingBoundaryKilledDensity_heat_eq`:
   `∂_t p_kill(t, x) = (1 / 2) ∂_{xx} p_kill(t, x)`.

## Main declarations

* `ProbabilityTheory.continuousOn_movingBoundaryKilledDensity`,
  `ProbabilityTheory.hasFDerivAt_movingBoundaryKilledDensity`,
  `ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_time`,
  `ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_space`,
  `ProbabilityTheory.contDiffAt_movingBoundaryKilledDensity_space`,
  `ProbabilityTheory.movingBoundaryKilledDensity_heat_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Kernel Derivative Bounds and Off-Diagonal Smoothness -/

section HeatPDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private def bhkDt (r z : ℝ) : ℝ :=
  if 0 < r then (1 / 2 : ℝ) * (z ^ 2 / r ^ 2 - 1 / r) * brownianHeatKernel r z else 0

private def bhkDx (r z : ℝ) : ℝ :=
  if 0 < r then -(z / r) * brownianHeatKernel r z else 0

private def bhkDxx (r z : ℝ) : ℝ :=
  if 0 < r then (z ^ 2 / r ^ 2 - 1 / r) * brownianHeatKernel r z else 0

private lemma bhkDt_of_pos {r : ℝ} (hr : 0 < r) (z : ℝ) :
    bhkDt r z = (1 / 2 : ℝ) * (z ^ 2 / r ^ 2 - 1 / r) * brownianHeatKernel r z := by
  simp [bhkDt, hr]

private lemma bhkDt_of_nonpos {r : ℝ} (hr : r ≤ 0) (z : ℝ) : bhkDt r z = 0 := by
  simp [bhkDt, hr.not_gt]

private lemma bhkDx_of_pos {r : ℝ} (hr : 0 < r) (z : ℝ) :
    bhkDx r z = -(z / r) * brownianHeatKernel r z := by
  simp [bhkDx, hr]

private lemma bhkDx_of_nonpos {r : ℝ} (hr : r ≤ 0) (z : ℝ) : bhkDx r z = 0 := by
  simp [bhkDx, hr.not_gt]

private lemma bhkDxx_of_pos {r : ℝ} (hr : 0 < r) (z : ℝ) :
    bhkDxx r z = (z ^ 2 / r ^ 2 - 1 / r) * brownianHeatKernel r z := by
  simp [bhkDxx, hr]

private lemma bhkDxx_of_nonpos {r : ℝ} (hr : r ≤ 0) (z : ℝ) : bhkDxx r z = 0 := by
  simp [bhkDxx, hr.not_gt]

private lemma bhkDt_eq_half_bhkDxx (r z : ℝ) : bhkDt r z = (1 / 2 : ℝ) * bhkDxx r z := by
  dsimp only [bhkDt, bhkDxx]
  split_ifs <;> ring

private lemma measurable_bhkDt : Measurable (Function.uncurry bhkDt) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact ((measurable_const.mul ((measurable_snd.pow_const 2 |>.div
    (measurable_fst.pow_const 2)).sub (measurable_const.div measurable_fst))).mul
    measurable_uncurry_brownianHeatKernel)

private lemma measurable_bhkDx : Measurable (Function.uncurry bhkDx) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact ((measurable_snd.div measurable_fst).neg.mul measurable_uncurry_brownianHeatKernel)

private lemma measurable_bhkDxx : Measurable (Function.uncurry bhkDxx) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (((measurable_snd.pow_const 2 |>.div (measurable_fst.pow_const 2)).sub
    (measurable_const.div measurable_fst)).mul measurable_uncurry_brownianHeatKernel)

private lemma pow_mul_exp_neg_le_factorial (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-u) ≤ (Nat.factorial k : ℝ) := by
  have hsum : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u := by
    have hsingle : u ^ k / (Nat.factorial k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1),
        u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans (Real.sum_le_exp_of_nonneg hu (k + 1))
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hpos : (0 : ℝ) < Real.exp u := Real.exp_pos u
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hfac] at hsum
  nlinarith

private lemma brownianHeatKernel_bound_offDiag_all (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r z : ℝ, δ ≤ |z| →
      brownianHeatKernel r z ≤ M ∧ |bhkDx r z| ≤ M ∧ |bhkDxx r z| ≤ M ∧ |bhkDt r z| ≤ M := by
  let C₀ : ℝ := (Real.sqrt Real.pi * δ)⁻¹ * 2
  let C₁ : ℝ := 2 / (Real.sqrt Real.pi * δ ^ 2) * 3
  let C₂ : ℝ := (Real.sqrt Real.pi * δ ^ 3)⁻¹ * 38
  let M : ℝ := max (max C₀ C₁) C₂
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨M, hM_nn, fun r z hz ↦ ?_⟩
  by_cases hr : 0 < r
  · let u : ℝ := z ^ 2 / (2 * r)
    have hu : 0 < u := div_pos (sq_pos_iff.mpr (abs_pos.mp (hδ.trans_le hz))) (by positivity)
    have hsq_u : Real.sqrt u ≤ 1 + u := by
      have : (Real.sqrt u) ^ 2 ≤ (1 + u) ^ 2 := by rw [Real.sq_sqrt hu.le]; nlinarith
      exact le_of_sq_le_sq this (by positivity)
    have hz_pos : 0 < |z| := hδ.trans_le hz
    have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
    have hu_sq : u * Real.sqrt u ≤ u + u ^ 2 := by nlinarith
    have hu_2sq : u ^ 2 * Real.sqrt u ≤ u ^ 2 + u ^ 3 := by nlinarith
    have he1 : u * Real.exp (-u) ≤ 1 := by
      simpa using pow_mul_exp_neg_le_factorial 1 hu.le
    have he2 : u ^ 2 * Real.exp (-u) ≤ 2 := by
      simpa using pow_mul_exp_neg_le_factorial 2 hu.le
    have he3 : u ^ 3 * Real.exp (-u) ≤ 6 :=
      (pow_mul_exp_neg_le_factorial 3 hu.le).trans_eq (by norm_num)
    have he0 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    have hsqrt_eq : (Real.sqrt (2 * Real.pi * r))⁻¹ = Real.sqrt u / (Real.sqrt Real.pi * |z|) := by
      have h1 : Real.sqrt u = |z| / Real.sqrt (2 * r) := by
        rw [show u = z ^ 2 / (2 * r) from rfl, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs]
      have h2 : Real.sqrt (2 * Real.pi * r) = Real.sqrt Real.pi * Real.sqrt (2 * r) := by
        rw [show 2 * Real.pi * r = Real.pi * (2 * r) by ring, Real.sqrt_mul Real.pi_pos.le]
      rw [h1, h2]
      have hsr : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
    have hG_eq : brownianHeatKernel r z =
        (Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u)) := by
      rw [brownianHeatKernel_eq_of_pos hr z, hsqrt_eq]
      dsimp only [u]
      rw [show -z ^ 2 / (2 * r) = -(z ^ 2 / (2 * r)) by ring]
      ring
    have hG_le : brownianHeatKernel r z ≤ C₀ := by
      rw [hG_eq]
      have h1 : Real.sqrt u * Real.exp (-u) ≤ 2 := by nlinarith [Real.exp_pos (-u)]
      have hinv : (Real.sqrt Real.pi * |z|)⁻¹ ≤ (Real.sqrt Real.pi * δ)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
      exact (mul_le_mul hinv h1 (by positivity) (by positivity)).trans_eq (by dsimp [C₀])
    have hDx_le : |bhkDx r z| ≤ C₁ := by
      rw [bhkDx_of_pos hr z, abs_mul, abs_neg, abs_div, abs_of_pos hr,
        abs_of_nonneg (brownianHeatKernel_nonneg _ _), hG_eq]
      have h_id : |z| / r * ((Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u))) =
          (2 / (Real.sqrt Real.pi * z ^ 2)) * (u * Real.sqrt u * Real.exp (-u)) := by
        dsimp only [u]
        have hzs : |z| ^ 2 = z ^ 2 := sq_abs z
        rw [← hzs]
        field_simp [hz_pos.ne', hr.ne']
      rw [h_id]
      have h2 : u * Real.sqrt u * Real.exp (-u) ≤ 3 := by nlinarith [Real.exp_pos (-u)]
      have hinv : 2 / (Real.sqrt Real.pi * z ^ 2) ≤ 2 / (Real.sqrt Real.pi * δ ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hsq : δ ^ 2 ≤ z ^ 2 := by nlinarith [sq_abs z]
        exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      exact mul_le_mul hinv h2 (by positivity) (by positivity)
    have hDxx_le : |bhkDxx r z| ≤ C₂ := by
      rw [bhkDxx_of_pos hr z, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _), hG_eq]
      have h_eq : z ^ 2 / r ^ 2 - 1 / r = (4 * u ^ 2 - 2 * u) / z ^ 2 := by
        dsimp only [u]; field_simp [hr.ne', hz_ne]; ring
      have h_abs : |z ^ 2 / r ^ 2 - 1 / r| ≤ (4 * u ^ 2 + 2 * u) / z ^ 2 := by
        rw [h_eq, abs_div, abs_of_pos (sq_pos_iff.mpr hz_ne)]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg z)
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have hmul : |z ^ 2 / r ^ 2 - 1 / r| *
          ((Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u))) ≤
          (Real.sqrt Real.pi * |z| ^ 3)⁻¹ *
            ((4 * u ^ 2 + 2 * u) * Real.sqrt u * Real.exp (-u)) := by
        calc |z ^ 2 / r ^ 2 - 1 / r| *
              ((Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u)))
            ≤ ((4 * u ^ 2 + 2 * u) / z ^ 2) *
                ((Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u))) :=
              mul_le_mul_of_nonneg_right h_abs (by positivity)
          _ = (Real.sqrt Real.pi * |z| ^ 3)⁻¹ *
                ((4 * u ^ 2 + 2 * u) * Real.sqrt u * Real.exp (-u)) := by
              rw [← sq_abs z]; field_simp [hz_pos.ne']
      have hpoly : (4 * u ^ 2 + 2 * u) * Real.sqrt u * Real.exp (-u) ≤ 38 := by
        nlinarith [Real.exp_pos (-u)]
      have hinv : (Real.sqrt Real.pi * |z| ^ 3)⁻¹ ≤ (Real.sqrt Real.pi * δ ^ 3)⁻¹ := by
        refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        exact pow_le_pow_left₀ hδ.le hz 3
      exact hmul.trans (mul_le_mul hinv hpoly (by positivity) (by positivity))
    have hDt_le : |bhkDt r z| ≤ M := by
      rw [bhkDt_eq_half_bhkDxx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [le_max_right (max C₀ C₁) C₂]
    refine ⟨hG_le.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      hDx_le.trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      hDxx_le.trans (le_max_right _ _), hDt_le⟩
  · have hr_le : r ≤ 0 := not_lt.mp hr
    rw [brownianHeatKernel_of_nonpos hr_le z, bhkDx_of_nonpos hr_le z,
      bhkDxx_of_nonpos hr_le z, bhkDt_of_nonpos hr_le z]
    simp [hM_nn]

private lemma brownianHeatKernel_bound_posTime (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r z : ℝ, η ≤ r →
      brownianHeatKernel r z ≤ M ∧ |bhkDx r z| ≤ M ∧ |bhkDxx r z| ≤ M ∧ |bhkDt r z| ≤ M := by
  let C₀ : ℝ := (Real.sqrt (2 * Real.pi * η))⁻¹
  let C₁ : ℝ := 2 / (Real.sqrt (2 * Real.pi) * η)
  let C₂ : ℝ := 3 / (Real.sqrt (2 * Real.pi) * η * Real.sqrt η)
  let M : ℝ := max (max C₀ C₁) C₂
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨M, hM_nn, fun r z hr_ge ↦ ?_⟩
  have hr : 0 < r := hη.trans_le hr_ge
  let v : ℝ := |z| / Real.sqrt r
  let w : ℝ := v ^ 2 / 2
  have hv_nn : 0 ≤ v := by positivity
  have hw_nn : 0 ≤ w := by positivity
  have hw_eq : -z ^ 2 / (2 * r) = -w := by
    dsimp only [w, v]; rw [div_pow, Real.sq_sqrt hr.le, sq_abs]; ring
  have hew1 : w * Real.exp (-w) ≤ 1 := by simpa using pow_mul_exp_neg_le_factorial 1 hw_nn
  have hew0 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn)
  have hG_le : brownianHeatKernel r z ≤ C₀ := by
    refine (brownianHeatKernel_le_of_pos hr z).trans ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hDx_le : |bhkDx r z| ≤ C₁ := by
    rw [bhkDx_of_pos hr z, abs_mul, abs_neg, abs_div, abs_of_pos hr,
      abs_of_nonneg (brownianHeatKernel_nonneg _ _), brownianHeatKernel_eq_of_pos hr z, hw_eq]
    have h_id : |z| / r * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-w)) =
        (Real.sqrt (2 * Real.pi) * r)⁻¹ * (v * Real.exp (-w)) := by
      dsimp only [v]
      rw [show 2 * Real.pi * r = (2 * Real.pi) * r by ring, Real.sqrt_mul (by positivity)]
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    rw [h_id]
    have hv_le : v ≤ 1 + w := by dsimp only [w]; nlinarith [sq_nonneg (v - 1)]
    have hvw : v * Real.exp (-w) ≤ 2 := by nlinarith [Real.exp_pos (-w)]
    have hinv : (Real.sqrt (2 * Real.pi) * r)⁻¹ ≤ (Real.sqrt (2 * Real.pi) * η)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hr_ge (Real.sqrt_nonneg _))
    exact (mul_le_mul hinv hvw (by positivity) (by positivity)).trans_eq (by dsimp [C₁]; ring)
  have hDxx_le : |bhkDxx r z| ≤ C₂ := by
    rw [bhkDxx_of_pos hr z, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _),
      brownianHeatKernel_eq_of_pos hr z, hw_eq]
    have h_eq : z ^ 2 / r ^ 2 - 1 / r = (2 * w - 1) / r := by
      dsimp only [w, v]; rw [div_pow, Real.sq_sqrt hr.le, sq_abs]; field_simp [hr.ne']
    have h_abs : |z ^ 2 / r ^ 2 - 1 / r| ≤ (2 * w + 1) / r := by
      rw [h_eq, abs_div, abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_one])
    have hmul : |z ^ 2 / r ^ 2 - 1 / r| * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-w)) ≤
        (Real.sqrt (2 * Real.pi) * r * Real.sqrt r)⁻¹ * ((2 * w + 1) * Real.exp (-w)) := by
      calc |z ^ 2 / r ^ 2 - 1 / r| * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-w))
          ≤ ((2 * w + 1) / r) * ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-w)) :=
            mul_le_mul_of_nonneg_right h_abs (by positivity)
        _ = (Real.sqrt (2 * Real.pi) * r * Real.sqrt r)⁻¹ * ((2 * w + 1) * Real.exp (-w)) := by
            rw [show 2 * Real.pi * r = (2 * Real.pi) * r by ring, Real.sqrt_mul (by positivity)]
            have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
            have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp
    have hpoly : (2 * w + 1) * Real.exp (-w) ≤ 3 := by nlinarith [Real.exp_pos (-w)]
    have hinv : (Real.sqrt (2 * Real.pi) * r * Real.sqrt r)⁻¹ ≤
        (Real.sqrt (2 * Real.pi) * η * Real.sqrt η)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hsr : Real.sqrt η ≤ Real.sqrt r := Real.sqrt_le_sqrt hr_ge
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr_ge (Real.sqrt_nonneg _)) hsr
        (Real.sqrt_nonneg _) (by positivity)
    exact hmul.trans ((mul_le_mul hinv hpoly (by positivity) (by positivity)).trans_eq (by
      dsimp [C₂]; ring))
  have hDt_le : |bhkDt r z| ≤ M := by
    rw [bhkDt_eq_half_bhkDxx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [le_max_right (max C₀ C₁) C₂]
  refine ⟨hG_le.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
    hDx_le.trans (le_trans (le_max_right _ _) (le_max_left _ _)),
    hDxx_le.trans (le_max_right _ _), hDt_le⟩

private lemma hasDerivAt_brownianHeatKernel_time_all {z : ℝ} (hz : z ≠ 0) (r₀ : ℝ) :
    HasDerivAt (fun r ↦ brownianHeatKernel r z) (bhkDt r₀ z) r₀ := by
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · have h_ev : (fun r ↦ brownianHeatKernel r z) =ᶠ[𝓝 r₀] 0 := by
      filter_upwards [Iio_mem_nhds hr_neg] with r hr
      exact brownianHeatKernel_of_nonpos hr.le z
    rw [bhkDt_of_nonpos hr_neg.le z]
    exact (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [bhkDt_of_nonpos le_rfl z, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h_bd : ∃ C > 0, ∀ r ∈ Ioo (0 : ℝ) (z ^ 2),
        |brownianHeatKernel r z| ≤ C * Real.sqrt r * |r| := by
      let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (8 / z ^ 4)
      refine ⟨C, by positivity, fun r hr ↦ ?_⟩
      rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _), brownianHeatKernel_eq_of_pos hr.1 z,
        abs_of_pos hr.1]
      let u : ℝ := z ^ 2 / (2 * r)
      have hu : 0 < u := div_pos (sq_pos_iff.mpr hz) (mul_pos (by norm_num) hr.1)
      have he2 : u ^ 2 * Real.exp (-u) ≤ 2 := by simpa using pow_mul_exp_neg_le_factorial 2 hu.le
      have hexp : Real.exp (-u) ≤ 2 / u ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hu)).mpr (by linarith [he2])
      have h2u : 2 / u ^ 2 = 8 * r ^ 2 / z ^ 4 := by
        dsimp only [u]; field_simp [hr.1.ne', hz]; ring
      rw [show -z ^ 2 / (2 * r) = -u by dsimp [u]; ring]
      rw [h2u] at hexp
      have hsr : Real.sqrt (2 * Real.pi * r) = Real.sqrt (2 * Real.pi) * Real.sqrt r := by
        rw [show 2 * Real.pi * r = (2 * Real.pi) * r by ring, Real.sqrt_mul (by positivity)]
      rw [hsr, mul_inv]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ * Real.exp (-u)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ * (8 * r ^ 2 / z ^ 4) := by gcongr
        _ = C * Real.sqrt r * r := by
            have hsr_sq : (Real.sqrt r)⁻¹ * r ^ 2 = Real.sqrt r * r := by
              have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
              field_simp [(Real.sqrt_pos.mpr hr.1).ne']; nlinarith [hsq]
            dsimp only [C]
            rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ * (8 * r ^ 2 / z ^ 4) =
              (Real.sqrt (2 * Real.pi))⁻¹ * (8 / z ^ 4) * ((Real.sqrt r)⁻¹ * r ^ 2) by ring,
              hsr_sq]
            ring
    obtain ⟨C, hC, hbd⟩ := h_bd
    let ρ : ℝ := min (z ^ 2) ((c / C) ^ 2)
    have hρ : 0 < ρ := lt_min (sq_pos_iff.mpr hz) (sq_pos_of_pos (div_pos hc hC))
    filter_upwards [Metric.ball_mem_nhds 0 hρ] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    simp only [brownianHeatKernel_of_nonpos le_rfl z, sub_zero, smul_eq_mul, mul_zero,
      Real.norm_eq_abs]
    by_cases hr_pos : 0 < r
    · have hr_lt : r < z ^ 2 := (le_abs_self r).trans_lt (hr.trans_le (min_le_left _ _))
      have hr_lt2 : r < (c / C) ^ 2 := (le_abs_self r).trans_lt (hr.trans_le (min_le_right _ _))
      have hsr_le : C * Real.sqrt r ≤ c := by
        have : Real.sqrt r ≤ c / C := (Real.sqrt_lt' (div_pos hc hC)).mpr hr_lt2 |>.le
        exact (mul_le_mul_of_nonneg_left this hC.le).trans_eq (mul_div_cancel₀ c hC.ne')
      exact (hbd r ⟨hr_pos, hr_lt⟩).trans (mul_le_mul_of_nonneg_right hsr_le (abs_nonneg r))
    · rw [brownianHeatKernel_of_nonpos (not_lt.mp hr_pos) z, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg r)
  · rw [bhkDt_of_pos hr_pos z]
    exact hasDerivAt_brownianHeatKernel_time hr_pos z

private lemma hasDerivAt_brownianHeatKernel_space_all (r z : ℝ) :
    HasDerivAt (fun y ↦ brownianHeatKernel r y) (bhkDx r z) z := by
  by_cases hr : 0 < r
  · rw [bhkDx_of_pos hr z]; exact hasDerivAt_brownianHeatKernel_space hr z
  · rw [bhkDx_of_nonpos (not_lt.mp hr) z]
    have hfun : (fun y ↦ brownianHeatKernel r y) = fun _ ↦ 0 :=
      funext fun y ↦ brownianHeatKernel_of_nonpos (not_lt.mp hr) y
    rw [hfun]; exact hasDerivAt_const z (0 : ℝ)

private lemma hasDerivAt_bhkDx_space_all (r z : ℝ) :
    HasDerivAt (fun y ↦ bhkDx r y) (bhkDxx r z) z := by
  by_cases hr : 0 < r
  · rw [bhkDxx_of_pos hr z]
    have hfun : bhkDx r = fun y ↦ -(y / r) * brownianHeatKernel r y :=
      funext fun y ↦ bhkDx_of_pos hr y
    rw [hfun]
    have hl : HasDerivAt (fun y : ℝ ↦ -(y / r)) (-(1 / r)) z :=
      ((hasDerivAt_id z).div_const r).neg.congr_deriv (by ring)
    refine (hl.mul (hasDerivAt_brownianHeatKernel_space hr z)).congr_deriv ?_
    field_simp [hr.ne']; ring
  · rw [bhkDxx_of_nonpos (not_lt.mp hr) z]
    have hfun : bhkDx r = fun _ ↦ 0 := funext fun y ↦ bhkDx_of_nonpos (not_lt.mp hr) y
    rw [hfun]; exact hasDerivAt_const z (0 : ℝ)

private lemma bhk_r_inv_pow_mul_exp_bound (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r z : ℝ, 0 < r → δ ≤ |z| →
      r⁻¹ ^ k * brownianHeatKernel r z ≤ M * r := by
  let M : ℝ := (2 : ℝ) ^ (k + 1) / (Real.sqrt Real.pi * δ ^ (2 * k + 3)) *
    ((Nat.factorial (k + 1) : ℝ) + (Nat.factorial (k + 2) : ℝ))
  refine ⟨M, by positivity, fun r z hr hz ↦ ?_⟩
  let u : ℝ := z ^ 2 / (2 * r)
  have hu : 0 < u := div_pos (sq_pos_iff.mpr (abs_pos.mp (hδ.trans_le hz))) (by positivity)
  have hz_pos : 0 < |z| := hδ.trans_le hz
  have hsq_u : Real.sqrt u ≤ 1 + u := by
    have : (Real.sqrt u) ^ 2 ≤ (1 + u) ^ 2 := by rw [Real.sq_sqrt hu.le]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have h1 : Real.sqrt u = |z| / Real.sqrt (2 * r) := by
    rw [show u = z ^ 2 / (2 * r) from rfl, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs]
  have h2 : Real.sqrt (2 * Real.pi * r) = Real.sqrt Real.pi * Real.sqrt (2 * r) := by
    rw [show 2 * Real.pi * r = Real.pi * (2 * r) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hG_eq : brownianHeatKernel r z =
      (Real.sqrt Real.pi * |z|)⁻¹ * (Real.sqrt u * Real.exp (-u)) := by
    rw [brownianHeatKernel_eq_of_pos hr z, h1, h2]
    have hsr : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [u]
    rw [show -z ^ 2 / (2 * r) = -(z ^ 2 / (2 * r)) by ring]
    field_simp
  have hr_inv : r⁻¹ = 2 * u / z ^ 2 := by dsimp only [u]; field_simp [hr.ne', abs_pos.mp hz_pos]
  have h_one : (1 : ℝ) = 2 * r / z ^ 2 * u := by
    dsimp only [u]; field_simp [hr.ne', abs_pos.mp hz_pos]
  have hpow_eq : r⁻¹ ^ k * brownianHeatKernel r z =
      (2 ^ (k + 1) / (Real.sqrt Real.pi * |z| ^ (2 * k + 3))) *
        (u ^ (k + 1) * Real.sqrt u * Real.exp (-u)) * r := by
    rw [hr_inv, hG_eq, ← mul_one ((2 * u / z ^ 2) ^ k * _), h_one]
    have hz_pow : |z| ^ (2 * k + 3) = z ^ 2 * (z ^ 2) ^ k * |z| := by
      have : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      rw [this, ← pow_mul, ← pow_add, ← pow_succ]; ring_nf
    rw [hz_pow, div_pow, mul_pow]
    have hsr : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hz_ne : |z| ≠ 0 := hz_pos.ne'
    have hz2_ne : z ^ 2 ≠ 0 := (sq_pos_iff.mpr (abs_pos.mp hz_pos)).ne'
    field_simp; ring
  have hpol : u ^ (k + 1) * Real.sqrt u * Real.exp (-u) ≤
      (Nat.factorial (k + 1) : ℝ) + (Nat.factorial (k + 2) : ℝ) := by
    have hk1 := pow_mul_exp_neg_le_factorial (k + 1) hu.le
    have hk2 := pow_mul_exp_neg_le_factorial (k + 2) hu.le
    have hu_mul : u ^ (k + 1) * Real.sqrt u ≤ u ^ (k + 1) + u ^ (k + 2) := by
      have : u ^ (k + 1) * Real.sqrt u ≤ u ^ (k + 1) * (1 + u) :=
        mul_le_mul_of_nonneg_left hsq_u (pow_nonneg hu.le _)
      linarith [show u ^ (k + 1) * (1 + u) = u ^ (k + 1) + u ^ (k + 2) by ring]
    calc u ^ (k + 1) * Real.sqrt u * Real.exp (-u)
        ≤ (u ^ (k + 1) + u ^ (k + 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hu_mul (Real.exp_pos _).le
      _ = u ^ (k + 1) * Real.exp (-u) + u ^ (k + 2) * Real.exp (-u) := by ring
      _ ≤ (Nat.factorial (k + 1) : ℝ) + (Nat.factorial (k + 2) : ℝ) := add_le_add hk1 hk2
  have hinv : 2 ^ (k + 1) / (Real.sqrt Real.pi * |z| ^ (2 * k + 3)) ≤
      2 ^ (k + 1) / (Real.sqrt Real.pi * δ ^ (2 * k + 3)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hz _) (Real.sqrt_nonneg _)
  rw [hpow_eq]
  have h_le : 2 ^ (k + 1) / (Real.sqrt Real.pi * |z| ^ (2 * k + 3)) *
      (u ^ (k + 1) * Real.sqrt u * Real.exp (-u)) ≤ M := by
    dsimp only [M]; exact mul_le_mul hinv hpol (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right h_le hr.le

private lemma continuousAt_bhk_offDiag {r z : ℝ} (hz : z ≠ 0) :
    ContinuousAt (Function.uncurry brownianHeatKernel) (r, z) ∧
      ContinuousAt (Function.uncurry bhkDt) (r, z) ∧
      ContinuousAt (Function.uncurry bhkDx) (r, z) ∧
      ContinuousAt (Function.uncurry bhkDxx) (r, z) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hopen : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
    have hmem : {p : ℝ × ℝ | p.1 < 0} ∈ 𝓝 (r, z) := hopen.mem_nhds hr_neg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact continuousAt_const.congr
        (Eventually.mono hmem fun p hp ↦ (brownianHeatKernel_of_nonpos hp.le p.2).symm)
    · exact continuousAt_const.congr
        (Eventually.mono hmem fun p hp ↦ (bhkDt_of_nonpos hp.le p.2).symm)
    · exact continuousAt_const.congr
        (Eventually.mono hmem fun p hp ↦ (bhkDx_of_nonpos hp.le p.2).symm)
    · exact continuousAt_const.congr
        (Eventually.mono hmem fun p hp ↦ (bhkDxx_of_nonpos hp.le p.2).symm)
  · let δ : ℝ := |z| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hz)
    let Mz : ℝ := (3 / 2 : ℝ) * |z|
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := bhk_r_inv_pow_mul_exp_bound 0 δ hδ
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := bhk_r_inv_pow_mul_exp_bound 1 δ hδ
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := bhk_r_inv_pow_mul_exp_bound 2 δ hδ
    let C : ℝ := max M₀ (max (Mz * M₁) (Mz ^ 2 * M₂ + M₁))
    have hC_nn : 0 ≤ C := le_trans hM₀_nn (le_max_left _ _)
    have h_tend : ∀ {f : ℝ × ℝ → ℝ}, f (0, z) = 0 →
        (∀ p : ℝ × ℝ, p.1 ≤ 0 → f p = 0) →
        (∀ p : ℝ × ℝ, 0 < p.1 → |p.2 - z| < δ → |f p| ≤ C * p.1) →
        ContinuousAt f (0, z) := by
      intro f hf0 hf_le hf_pos
      rw [ContinuousAt, hf0, Metric.tendsto_nhds_nhds]
      intro ε hε
      let ρ : ℝ := min δ (ε / (C + 1))
      refine ⟨ρ, lt_min hδ (div_pos hε (by positivity)), fun {p} hp ↦ ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hp
      have hp1 : |p.1| < ρ := (max_lt_iff.mp hp).1
      have hp2 : |p.2 - z| < ρ := (max_lt_iff.mp hp).2
      rw [Real.dist_eq, sub_zero]
      by_cases hpos : 0 < p.1
      · have h2 : |p.2 - z| < δ := hp2.trans_le (min_le_left _ _)
        have h1 : p.1 < ε / (C + 1) := (le_abs_self p.1).trans_lt (hp1.trans_le (min_le_right _ _))
        calc |f p| ≤ C * p.1 := hf_pos p hpos h2
          _ ≤ (C + 1) * p.1 := mul_le_mul_of_nonneg_right (by linarith) hpos.le
          _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      · rw [hf_le p (not_lt.mp hpos), abs_zero]; exact hε
    have h_z_bd : ∀ y : ℝ, |y - z| < δ → δ ≤ |y| ∧ |y| ≤ Mz := fun y hy ↦ by
      have h1 : |z| ≤ |y| + |y - z| := by
        calc |z| = |y - (y - z)| := by ring_nf
          _ ≤ |y| + |y - z| := abs_sub _ _
      have h2 : |y| ≤ |z| + |y - z| := by
        calc |y| = |z + (y - z)| := by ring_nf
          _ ≤ |z| + |y - z| := abs_add_le _ _
      exact ⟨by dsimp [δ] at hy ⊢; linarith, by dsimp [Mz, δ] at hy ⊢; linarith⟩
    have h_dxx_pos : ∀ p : ℝ × ℝ, 0 < p.1 → |p.2 - z| < δ → |bhkDxx p.1 p.2| ≤ C * p.1 := by
      intro p hp1 hp2
      obtain ⟨hz1, hz2⟩ := h_z_bd p.2 hp2
      have h1 := hM₁ p.1 p.2 hp1 hz1
      have h2 := hM₂ p.1 p.2 hp1 hz1
      simp only [pow_one] at h1
      rw [bhkDxx_of_pos hp1 p.2, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
      have htri : |p.2 ^ 2 / p.1 ^ 2 - 1 / p.1| ≤ p.2 ^ 2 * p.1⁻¹ ^ 2 + p.1⁻¹ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_div, abs_sq, abs_of_pos (sq_pos_of_pos hp1), abs_one, abs_of_pos hp1,
          div_eq_mul_inv, inv_pow, one_div]
      have hsq_mz : p.2 ^ 2 ≤ Mz ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.2) hz2 2
      have hC_ge : Mz ^ 2 * M₂ + M₁ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      calc |p.2 ^ 2 / p.1 ^ 2 - 1 / p.1| * brownianHeatKernel p.1 p.2
          ≤ (p.2 ^ 2 * p.1⁻¹ ^ 2 + p.1⁻¹) * brownianHeatKernel p.1 p.2 :=
            mul_le_mul_of_nonneg_right htri (brownianHeatKernel_nonneg _ _)
        _ = p.2 ^ 2 * (p.1⁻¹ ^ 2 * brownianHeatKernel p.1 p.2) +
              p.1⁻¹ * brownianHeatKernel p.1 p.2 := by ring
        _ ≤ Mz ^ 2 * (M₂ * p.1) + M₁ * p.1 :=
            add_le_add (mul_le_mul hsq_mz h2
              (mul_nonneg (pow_nonneg (inv_nonneg.mpr hp1.le) 2) (brownianHeatKernel_nonneg _ _))
              (sq_nonneg Mz)) h1
        _ = (Mz ^ 2 * M₂ + M₁) * p.1 := by ring
        _ ≤ C * p.1 := mul_le_mul_of_nonneg_right hC_ge hp1.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine h_tend (brownianHeatKernel_of_nonpos le_rfl z)
        (fun p hp ↦ brownianHeatKernel_of_nonpos hp p.2) (fun p hp1 hp2 ↦ ?_)
      rw [Function.uncurry_apply_pair, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
      have hbd := hM₀ p.1 p.2 hp1 (h_z_bd p.2 hp2).1
      simp only [pow_zero, one_mul] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le)
    · refine h_tend (bhkDt_of_nonpos le_rfl z) (fun p hp ↦ bhkDt_of_nonpos hp p.2)
        (fun p hp1 hp2 ↦ ?_)
      rw [Function.uncurry_apply_pair, bhkDt_eq_half_bhkDxx, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hle := h_dxx_pos p hp1 hp2
      have hnn : 0 ≤ C * p.1 := mul_nonneg hC_nn hp1.le
      linarith
    · refine h_tend (bhkDx_of_nonpos le_rfl z) (fun p hp ↦ bhkDx_of_nonpos hp p.2)
        (fun p hp1 hp2 ↦ ?_)
      obtain ⟨hz1, hz2⟩ := h_z_bd p.2 hp2
      have h1 := hM₁ p.1 p.2 hp1 hz1
      simp only [pow_one] at h1
      rw [Function.uncurry_apply_pair, bhkDx_of_pos hp1 p.2, abs_mul, abs_neg, abs_div,
        abs_of_pos hp1, abs_of_nonneg (brownianHeatKernel_nonneg _ _), div_eq_mul_inv]
      have hC_ge : Mz * M₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      calc |p.2| * p.1⁻¹ * brownianHeatKernel p.1 p.2
          = |p.2| * (p.1⁻¹ * brownianHeatKernel p.1 p.2) := by ring
        _ ≤ Mz * (M₁ * p.1) := mul_le_mul hz2 h1
            (mul_nonneg (inv_nonneg.mpr hp1.le) (brownianHeatKernel_nonneg _ _))
            (by dsimp [Mz]; positivity)
        _ = (Mz * M₁) * p.1 := by ring
        _ ≤ C * p.1 := mul_le_mul_of_nonneg_right hC_ge hp1.le
    · exact h_tend (bhkDxx_of_nonpos le_rfl z) (fun p hp ↦ bhkDxx_of_nonpos hp p.2) h_dxx_pos
  · have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (r, z) := hopen.mem_nhds hr_pos
    have hG_ca : ContinuousAt (Function.uncurry brownianHeatKernel) (r, z) :=
      continuousOn_brownianHeatKernel.continuousAt hmem
    have hDxx_ca : ContinuousAt (Function.uncurry bhkDxx) (r, z) := by
      have hc : ContinuousAt
          (fun p : ℝ × ℝ ↦ (p.2 ^ 2 / p.1 ^ 2 - 1 / p.1) * brownianHeatKernel p.1 p.2)
          (r, z) :=
        (((continuousAt_snd.pow 2).div (continuousAt_fst.pow 2) (pow_ne_zero 2 hr_pos.ne')).sub
          (continuousAt_const.div continuousAt_fst hr_pos.ne')).mul hG_ca
      exact hc.congr (Eventually.mono hmem fun p hp ↦ (bhkDxx_of_pos hp p.2).symm)
    have hDx_ca : ContinuousAt (Function.uncurry bhkDx) (r, z) := by
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ -(p.2 / p.1) * brownianHeatKernel p.1 p.2)
          (r, z) :=
        ((continuousAt_snd.div continuousAt_fst hr_pos.ne').neg).mul hG_ca
      exact hc.congr (Eventually.mono hmem fun p hp ↦ (bhkDx_of_pos hp p.2).symm)
    have hDt_ca : ContinuousAt (Function.uncurry bhkDt) (r, z) := by
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * bhkDxx p.1 p.2) (r, z) :=
        continuousAt_const.mul hDxx_ca
      exact hc.congr (Eventually.of_forall fun p ↦ (bhkDt_eq_half_bhkDxx p.1 p.2).symm)
    exact ⟨hG_ca, hDt_ca, hDx_ca, hDxx_ca⟩

private lemma exists_movingBoundary_kernel_window {F : ℝ → ℝ}
    (hF : Continuous F) {t₀ x₀' : ℝ} (ht₀ : 0 < t₀) (hx₀' : x₀' < F t₀) :
    ∃ η > 0, ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ 0 < t₀ - η ∧ x₀' + δ < F t₀ ∧
      ∀ t ∈ Ioo (t₀ - η / 2) (t₀ + η / 2), ∀ x ∈ Ioo (x₀' - δ) (x₀' + δ),
        ∀ s ∈ Ioo (0 : ℝ) (t₀ + η),
          ((s ≤ t₀ - η ∧ η / 2 ≤ t - s) ∨ (t₀ - η < s ∧ δ ≤ |x - F s|)) ∧
          brownianHeatKernel (t - s) (x - F s) ≤ M ∧
          |bhkDx (t - s) (x - F s)| ≤ M ∧
          |bhkDxx (t - s) (x - F s)| ≤ M ∧
          |bhkDt (t - s) (x - F s)| ≤ M := by
  let δ : ℝ := (F t₀ - x₀') / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨η₀, hη₀, hη₀_cont⟩ := Metric.continuousAt_iff.mp hF.continuousAt δ hδ
  let η : ℝ := min (η₀ / 2) (t₀ / 2)
  have hη : 0 < η := lt_min (half_pos hη₀) (half_pos ht₀)
  have hη_t₀ : 0 < t₀ - η := by have : η ≤ t₀ / 2 := min_le_right _ _; linarith
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := brownianHeatKernel_bound_offDiag_all δ hδ
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := brownianHeatKernel_bound_posTime (η / 2) (half_pos hη)
  let M : ℝ := max M₁ M₂
  refine ⟨η, hη, δ, hδ, M, le_trans hM₁_nn (le_max_left _ _), hη_t₀,
    by dsimp [δ]; linarith, fun t ht x hx s hs ↦ ?_⟩
  by_cases hs_le : s ≤ t₀ - η
  · have h_rts : η / 2 ≤ t - s := by linarith [ht.1]
    have hb := hM₂ (t - s) (x - F s) h_rts
    exact ⟨Or.inl ⟨hs_le, h_rts⟩,
      hb.1.trans (le_max_right _ _), hb.2.1.trans (le_max_right _ _),
      hb.2.2.1.trans (le_max_right _ _), hb.2.2.2.trans (le_max_right _ _)⟩
  · have hs_gt : t₀ - η < s := lt_of_not_ge hs_le
    have hs_dist : dist s t₀ < η₀ := by
      rw [Real.dist_eq, abs_lt]
      have hη_le : η ≤ η₀ / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith [hs.2]⟩
    have hFs : |F s - F t₀| < δ := by simpa [Real.dist_eq] using hη₀_cont hs_dist
    have hx_dist : |x - x₀'| < δ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : 3 * δ = F t₀ - x₀' := by dsimp [δ]; ring
    have h_sep : δ ≤ |x - F s| := by
      have h_le : x - F s ≤ -δ := by linarith [(abs_lt.mp hFs).1, (abs_lt.mp hx_dist).2]
      exact le_trans (by linarith) (neg_le_abs (x - F s))
    have hb := hM₁ (t - s) (x - F s) h_sep
    exact ⟨Or.inr ⟨hs_gt, h_sep⟩,
      hb.1.trans (le_max_left _ _), hb.2.1.trans (le_max_left _ _),
      hb.2.2.1.trans (le_max_left _ _), hb.2.2.2.trans (le_max_left _ _)⟩

private lemma hasFDerivAt_prod_of_mvt {f ft fx : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hp : p ∈ U)
    (hft_ca : ContinuousAt ft p) (hfx_ca : ContinuousAt fx p)
    (hdt : ∀ q ∈ U, ∀ r ∈ uIcc p.1 q.1,
      HasDerivWithinAt (fun u ↦ f (u, q.2)) (ft (r, q.2)) (uIcc p.1 q.1) r)
    (hdx : ∀ q ∈ U, ∀ y ∈ uIcc p.2 q.2,
      HasDerivWithinAt (fun w ↦ f (p.1, w)) (fx (p.1, y)) (uIcc p.2 q.2) y) :
    HasFDerivAt f
      (ContinuousLinearMap.coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ft p))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fx p))) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.continuousAt_iff.mp hft_ca (ε / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.continuousAt_iff.mp hfx_ca (ε / 4) (by positivity)
  obtain ⟨ρ₃, hρ₃, hball_U⟩ := Metric.isOpen_iff.mp hU_open p hp
  let ρ : ℝ := min (min ρ₁ ρ₂) ρ₃
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) hρ₃
  filter_upwards [Metric.ball_mem_nhds p hρ_pos] with q hq
  have hqU : q ∈ U := hball_U (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq).trans_le
    (min_le_right _ _)))
  rw [Metric.mem_ball, Prod.dist_eq] at hq
  have hq1 : |q.1 - p.1| < ρ := (Real.dist_eq q.1 p.1) ▸ (max_lt_iff.mp hq).1
  have hq2 : |q.2 - p.2| < ρ := (Real.dist_eq q.2 p.2) ▸ (max_lt_iff.mp hq).2
  have hmvt_t : |f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * ft p| ≤ (ε / 4) * |q.1 - p.1| := by
    let g : ℝ → ℝ := fun r ↦ f (r, q.2) - r * ft p
    have hg : ∀ r ∈ uIcc p.1 q.1, HasDerivWithinAt g (ft (r, q.2) - ft p) (uIcc p.1 q.1) r :=
      fun r hr ↦ (hdt q hqU r hr).sub
        (((hasDerivAt_id r).mul_const (ft p)).congr_deriv (one_mul (ft p))).hasDerivWithinAt
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε / 4) hg (fun r hr ↦ ?_)
      (convex_uIcc p.1 q.1) left_mem_uIcc right_mem_uIcc
    · have hge : g q.1 - g p.1 = f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * ft p := by
        dsimp only [g]; ring
      rwa [hge, Real.norm_eq_abs, Real.norm_eq_abs] at hbd
    · rw [Real.norm_eq_abs]
      have hd_rq : dist (r, q.2) p < ρ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt ((abs_sub_left_of_mem_uIcc hr).trans_lt (hq1.trans_le
          (le_trans (min_le_left _ _) (min_le_left _ _))))
          (hq2.trans_le (le_trans (min_le_left _ _) (min_le_left _ _)))
      exact (Real.dist_eq _ _ ▸ hball₁ hd_rq).le
  have hmvt_x : |f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fx p| ≤ (ε / 4) * |q.2 - p.2| := by
    let g : ℝ → ℝ := fun y ↦ f (p.1, y) - y * fx p
    have hg : ∀ y ∈ uIcc p.2 q.2, HasDerivWithinAt g (fx (p.1, y) - fx p) (uIcc p.2 q.2) y :=
      fun y hy ↦ (hdx q hqU y hy).sub
        (((hasDerivAt_id y).mul_const (fx p)).congr_deriv (one_mul (fx p))).hasDerivWithinAt
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε / 4) hg (fun y hy ↦ ?_)
      (convex_uIcc p.2 q.2) left_mem_uIcc right_mem_uIcc
    · have hge : g q.2 - g p.2 = f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fx p := by
        dsimp only [g]; ring
      rwa [hge, Real.norm_eq_abs, Real.norm_eq_abs] at hbd
    · rw [Real.norm_eq_abs]
      have hd_py : dist (p.1, y) p < ρ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hy).trans_lt
          (hq2.trans_le (le_trans (min_le_left _ _) (min_le_right _ _)))
      exact (Real.dist_eq _ _ ▸ hball₂ hd_py).le
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Real.norm_eq_abs, Prod.norm_def]
  have hsplit : f q - f p - ((q.1 - p.1) * ft p + (q.2 - p.2) * fx p) =
      (f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * ft p) +
        (f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fx p) := by ring
  rw [hsplit]
  have hle_max1 : |q.1 - p.1| ≤ max |q.1 - p.1| |q.2 - p.2| := le_max_left _ _
  have hle_max2 : |q.2 - p.2| ≤ max |q.1 - p.1| |q.2 - p.2| := le_max_right _ _
  calc |(f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * ft p) +
        (f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fx p)|
      ≤ |f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * ft p| +
          |f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fx p| := abs_add_le _ _
    _ ≤ (ε / 4) * |q.1 - p.1| + (ε / 4) * |q.2 - p.2| := add_le_add hmvt_t hmvt_x
    _ ≤ (ε / 4) * max |q.1 - p.1| |q.2 - p.2| + (ε / 4) * max |q.1 - p.1| |q.2 - p.2| :=
        add_le_add (mul_le_mul_of_nonneg_left hle_max1 (by positivity))
          (mul_le_mul_of_nonneg_left hle_max2 (by positivity))
    _ ≤ ε * max |q.1 - p.1| |q.2 - p.2| := by
        have : 0 ≤ max |q.1 - p.1| |q.2 - p.2| := le_max_of_le_left (abs_nonneg _)
        nlinarith

/-! ### 2. Interior Regularity and 1D Heat Equation -/

private lemma killedDensity_eq_integral_fixed_window
    {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {t T₁ x : ℝ} (htT : t ≤ T₁) :
    movingBoundaryKilledDensity x₀ F W P t x =
      brownianHeatKernel t (x - x₀) -
        ∫ s in Set.Ioo (0 : ℝ) T₁, brownianHeatKernel (t - s) (x - F s)
          ∂(movingBoundaryPassageLaw x₀ F W P) := by
  rw [movingBoundaryKilledDensity_def]
  congr 1
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) T₁ := Set.Ioo_subset_Ioo_right htT
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) t
  · rw [indicator_of_mem hs1, indicator_of_mem (hsub hs1)]
  · rw [indicator_of_notMem hs1]
    by_cases hs2 : s ∈ Set.Ioo (0 : ℝ) T₁
    · rw [indicator_of_mem hs2]
      have hle : t ≤ s := by
        by_contra hlt; exact hs1 ⟨hs2.1, not_le.mp hlt⟩
      exact (brownianHeatKernel_of_nonpos (sub_nonpos.mpr hle) (x - F s)).symm
    · rw [indicator_of_notMem hs2]

/-- Joint continuity of `movingBoundaryKilledDensity` on `{p : ℝ × ℝ | 0 < p.1 ∧ p.2 < F p.1}`. -/
theorem continuousOn_movingBoundaryKilledDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (Function.uncurry (movingBoundaryKilledDensity x₀ F W P))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < F p.1} := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro ⟨t₀, x₀'⟩ hp₀
  have ht₀ : 0 < t₀ := hp₀.1
  have hx₀' : x₀' < F t₀ := hp₀.2
  obtain ⟨η, hη, δ, hδ, M, _, _, _, hwin⟩ := exists_movingBoundary_kernel_window hF ht₀ hx₀'
  let U : Set (ℝ × ℝ) := Ioo (t₀ - η / 2) (t₀ + η / 2) ×ˢ Ioo (x₀' - δ) (x₀' + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_mem : (t₀, x₀') ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let σ₁ := (movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioo (0 : ℝ) (t₀ + η))
  have hcont1 : ContinuousAt (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (p.2 - x₀)) (t₀, x₀') := by
    have h1 : ContinuousAt (Function.uncurry brownianHeatKernel) (t₀, x₀' - x₀) :=
      continuousOn_brownianHeatKernel.continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (ht₀ : 0 < (t₀, x₀' - x₀).1))
    exact h1.comp_of_eq (continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)) rfl
  have hcont2 : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ s, brownianHeatKernel (p.1 - s) (p.2 - F s) ∂σ₁) (t₀, x₀') := by
    refine continuousAt_of_dominated
      (F := fun (p : ℝ × ℝ) (s : ℝ) ↦ brownianHeatKernel (p.1 - s) (p.2 - F s))
      (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · refine Eventually.of_forall fun p ↦ ?_
      refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
      exact (measurable_uncurry_brownianHeatKernel.comp
        ((measurable_const.sub measurable_id).prodMk
          (measurable_const.sub hF.measurable))).aestronglyMeasurable
    · refine eventually_nhds_iff.mpr ⟨U, fun p hp ↦ ?_, hU_open, hU_mem⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
      exact (hwin p.1 hp.1 p.2 hp.2 s hs).2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rcases (hwin t₀ hU_mem.1 x₀' hU_mem.2 s hs).1 with ⟨_, hpos⟩ | ⟨_, hsep⟩
      · have hca := continuousOn_brownianHeatKernel.continuousAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (by linarith : 0 < (t₀ - s, x₀' - F s).1))
        exact hca.comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
      · have hne : x₀' - F s ≠ 0 := fun heq ↦ by rw [heq, abs_zero] at hsep; linarith
        exact (continuousAt_bhk_offDiag hne).1.comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
  have h_eq : (fun p : ℝ × ℝ ↦ movingBoundaryKilledDensity x₀ F W P p.1 p.2) =ᶠ[𝓝 (t₀, x₀')]
      fun p : ℝ × ℝ ↦
        brownianHeatKernel p.1 (p.2 - x₀) -
          ∫ s, brownianHeatKernel (p.1 - s) (p.2 - F s) ∂σ₁ := by
    filter_upwards [hU_open.mem_nhds hU_mem] with p hp
    exact killedDensity_eq_integral_fixed_window (by linarith [hp.1.2] : p.1 ≤ t₀ + η)
  exact ((hcont1.sub hcont2).congr_of_eventuallyEq h_eq).continuousWithinAt

private lemma hasFDerivAt_fortetIntegral_aux
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t₀ x₀' : ℝ} (ht₀ : 0 < t₀) (hx₀' : x₀' < F t₀) :
    ∃ η > 0,
      HasFDerivAt
        (fun p : ℝ × ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ + η),
          brownianHeatKernel (p.1 - s) (p.2 - F s) ∂(movingBoundaryPassageLaw x₀ F W P))
        (ContinuousLinearMap.coprod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (∫ s in Set.Ioo (0 : ℝ) t₀, bhkDt (t₀ - s) (x₀' - F s)
              ∂(movingBoundaryPassageLaw x₀ F W P)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (∫ s in Set.Ioo (0 : ℝ) t₀, bhkDx (t₀ - s) (x₀' - F s)
              ∂(movingBoundaryPassageLaw x₀ F W P))))
        (t₀, x₀') := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨η, hη, δ, hδ, M, _, _, _, hwin⟩ := exists_movingBoundary_kernel_window hF ht₀ hx₀'
  let U : Set (ℝ × ℝ) := Ioo (t₀ - η / 2) (t₀ + η / 2) ×ˢ Ioo (x₀' - δ) (x₀' + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_mem : (t₀, x₀') ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let σ := movingBoundaryPassageLaw x₀ F W P
  let σ₁ := σ.restrict (Set.Ioo (0 : ℝ) (t₀ + η))
  let L_of : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p s ↦
    ContinuousLinearMap.coprod
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bhkDt (p.1 - s) (p.2 - F s)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bhkDx (p.1 - s) (p.2 - F s)))
  have h_diff : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ + η), ∀ p ∈ U,
      HasFDerivAt (fun q : ℝ × ℝ ↦ brownianHeatKernel (q.1 - s) (q.2 - F s)) (L_of p s) p := by
    intro s hs p hp
    have h_ca_dt : ContinuousAt (fun q : ℝ × ℝ ↦ bhkDt (q.1 - s) (q.2 - F s)) p := by
      rcases (hwin p.1 hp.1 p.2 hp.2 s hs).1 with ⟨_, hpos⟩ | ⟨_, hsep⟩
      · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 - s} :=
          isOpen_lt continuous_const (continuous_fst.sub continuous_const)
        have hG := (continuousOn_brownianHeatKernel.continuousAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (by linarith : 0 < (p.1 - s, p.2 - F s).1))).comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
        have hc : ContinuousAt
            (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((q.2 - F s) ^ 2 / (q.1 - s) ^ 2 - 1 / (q.1 - s)) *
              brownianHeatKernel (q.1 - s) (q.2 - F s)) p :=
          (continuousAt_const.mul ((((continuousAt_snd.sub continuousAt_const).pow 2).div
            ((continuousAt_fst.sub continuousAt_const).pow 2)
            (pow_ne_zero 2 (by linarith : p.1 - s ≠ 0))).sub
            (continuousAt_const.div (continuousAt_fst.sub continuousAt_const)
              (by linarith : p.1 - s ≠ 0)))).mul hG
        exact hc.congr (Eventually.mono (hopen.mem_nhds (by linarith : 0 < p.1 - s)) fun q hq ↦
          (bhkDt_of_pos hq (q.2 - F s)).symm)
      · have hne : p.2 - F s ≠ 0 := fun heq ↦ by rw [heq, abs_zero] at hsep; linarith
        exact (continuousAt_bhk_offDiag hne).2.1.comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
    have h_ca_dx : ContinuousAt (fun q : ℝ × ℝ ↦ bhkDx (q.1 - s) (q.2 - F s)) p := by
      rcases (hwin p.1 hp.1 p.2 hp.2 s hs).1 with ⟨_, hpos⟩ | ⟨_, hsep⟩
      · have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 - s} :=
          isOpen_lt continuous_const (continuous_fst.sub continuous_const)
        have hG := (continuousOn_brownianHeatKernel.continuousAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (by linarith : 0 < (p.1 - s, p.2 - F s).1))).comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
        have hc : ContinuousAt
            (fun q : ℝ × ℝ ↦ -((q.2 - F s) / (q.1 - s)) *
              brownianHeatKernel (q.1 - s) (q.2 - F s)) p :=
          (((continuousAt_snd.sub continuousAt_const).div
            (continuousAt_fst.sub continuousAt_const) (by linarith : p.1 - s ≠ 0)).neg).mul hG
        exact hc.congr (Eventually.mono (hopen.mem_nhds (by linarith : 0 < p.1 - s)) fun q hq ↦
          (bhkDx_of_pos hq (q.2 - F s)).symm)
      · have hne : p.2 - F s ≠ 0 := fun heq ↦ by rw [heq, abs_zero] at hsep; linarith
        exact (continuousAt_bhk_offDiag hne).2.2.1.comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk
            (continuousAt_snd.sub continuousAt_const)) rfl
    refine hasFDerivAt_prod_of_mvt hU_open hp h_ca_dt h_ca_dx ?_ ?_
    · intro q hqU r hr
      have hr_sub : r ∈ Ioo (t₀ - η / 2) (t₀ + η / 2) :=
        ⟨(lt_min hp.1.1 hqU.1.1).trans_le hr.1, hr.2.trans_lt (max_lt hp.1.2 hqU.1.2)⟩
      have hrU : (r, q.2) ∈ U := ⟨hr_sub, hqU.2⟩
      have hd_shift := (hasDerivAt_id r).sub_const s
      rcases (hwin r hrU.1 q.2 hrU.2 s hs).1 with ⟨_, hpos⟩ | ⟨_, hsep⟩
      · have h1 := hasDerivAt_brownianHeatKernel_time (by linarith : 0 < r - s) (q.2 - F s)
        rw [← bhkDt_of_pos (by linarith : 0 < r - s) (q.2 - F s)] at h1
        exact ((h1.comp r hd_shift).congr_deriv (mul_one _)).hasDerivWithinAt
      · have hne : q.2 - F s ≠ 0 := fun heq ↦ by rw [heq, abs_zero] at hsep; linarith
        exact (((hasDerivAt_brownianHeatKernel_time_all hne (r - s)).comp r
          hd_shift).congr_deriv (mul_one _)).hasDerivWithinAt
    · intro q _ y _
      exact (((hasDerivAt_brownianHeatKernel_space_all (p.1 - s) (y - F s)).comp y
        ((hasDerivAt_id y).sub_const (F s))).congr_deriv (mul_one _)).hasDerivWithinAt
  have hF_meas : ∀ᶠ p in 𝓝 (t₀, x₀'),
      AEStronglyMeasurable (fun s ↦ brownianHeatKernel (p.1 - s) (p.2 - F s)) σ₁ :=
    Eventually.of_forall fun p ↦ AEStronglyMeasurable.mono_measure
      (measurable_uncurry_brownianHeatKernel.comp
        ((measurable_const.sub measurable_id).prodMk
          (measurable_const.sub hF.measurable))).aestronglyMeasurable
      Measure.restrict_le_self
  have hF_int : Integrable (fun s ↦ brownianHeatKernel (t₀ - s) (x₀' - F s)) σ₁ := by
    refine (integrable_const M).mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
    exact (hwin t₀ hU_mem.1 x₀' hU_mem.2 s hs).2.1
  have hL_meas : AEStronglyMeasurable (fun s ↦ L_of (t₀, x₀') s) σ₁ := by
    have hm1 : Measurable (fun s ↦ bhkDt (t₀ - s) (x₀' - F s)) :=
      measurable_bhkDt.comp ((measurable_const.sub measurable_id).prodMk
        (measurable_const.sub hF.measurable))
    have hm2 : Measurable (fun s ↦ bhkDx (t₀ - s) (x₀' - F s)) :=
      measurable_bhkDx.comp ((measurable_const.sub measurable_id).prodMk
        (measurable_const.sub hF.measurable))
    let Φ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun ab ↦
      ab.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ab.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hΦ_cont : Continuous Φ :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hL_eq : (fun s ↦ L_of (t₀, x₀') s) =
        fun s ↦ Φ (bhkDt (t₀ - s) (x₀' - F s), bhkDx (t₀ - s) (x₀' - F s)) := by
      funext s
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [L_of, Φ]; ring
    rw [hL_eq]
    exact (hΦ_cont.measurable.comp (hm1.prodMk hm2)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hL_bound : ∀ᵐ s ∂σ₁, ∀ p ∈ U, ‖L_of p s‖ ≤ 2 * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs p hp
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    dsimp only [L_of]
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, smul_eq_mul]
    have hb := hwin p.1 hp.1 p.2 hp.2 s hs
    rw [Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |v.1 * bhkDt (p.1 - s) (p.2 - F s) + v.2 * bhkDx (p.1 - s) (p.2 - F s)|
        ≤ |v.1 * bhkDt (p.1 - s) (p.2 - F s)| + |v.2 * bhkDx (p.1 - s) (p.2 - F s)| :=
          abs_add_le _ _
      _ = |v.1| * |bhkDt (p.1 - s) (p.2 - F s)| + |v.2| * |bhkDx (p.1 - s) (p.2 - F s)| := by
          rw [abs_mul, abs_mul]
      _ ≤ max |v.1| |v.2| * M + max |v.1| |v.2| * M :=
          add_le_add (mul_le_mul (le_max_left _ _) hb.2.2.2.2 (abs_nonneg _) (by positivity))
            (mul_le_mul (le_max_right _ _) hb.2.2.1 (abs_nonneg _) (by positivity))
      _ = 2 * M * max |v.1| |v.2| := by ring
  have hL_diff : ∀ᵐ s ∂σ₁, ∀ p ∈ U,
      HasFDerivAt (fun q : ℝ × ℝ ↦ brownianHeatKernel (q.1 - s) (q.2 - F s)) (L_of p s) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs p hp
    exact h_diff s hs p hp
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hU_mem)
    hF_meas hF_int hL_meas hL_bound (integrable_const (2 * M)) hL_diff
  have h_int_dt : Integrable (fun s ↦ bhkDt (t₀ - s) (x₀' - F s)) σ₁ := by
    refine (integrable_const M).mono' ?_ ?_
    · exact (measurable_bhkDt.comp ((measurable_const.sub measurable_id).prodMk
        (measurable_const.sub hF.measurable))).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]; exact (hwin t₀ hU_mem.1 x₀' hU_mem.2 s hs).2.2.2.2
  have h_int_dx : Integrable (fun s ↦ bhkDx (t₀ - s) (x₀' - F s)) σ₁ := by
    refine (integrable_const M).mono' ?_ ?_
    · exact (measurable_bhkDx.comp ((measurable_const.sub measurable_id).prodMk
        (measurable_const.sub hF.measurable))).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]; exact (hwin t₀ hU_mem.1 x₀' hU_mem.2 s hs).2.2.1
  have h_eval_lin : (∫ s, L_of (t₀, x₀') s ∂σ₁) =
      ContinuousLinearMap.coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (∫ s in Set.Ioo (0 : ℝ) t₀, bhkDt (t₀ - s) (x₀' - F s) ∂σ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (∫ s in Set.Ioo (0 : ℝ) t₀, bhkDx (t₀ - s) (x₀' - F s) ∂σ)) := by
    have hL_int : Integrable (fun s ↦ L_of (t₀, x₀') s) σ₁ :=
      (integrable_const (2 * M)).mono' hL_meas (hL_bound.mono fun s hs ↦ hs (t₀, x₀') hU_mem)
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hL_int (u, v)]
    have hcongr_cut : ∀ f : ℝ → ℝ → ℝ, (∀ r ≤ 0, ∀ z, f r z = 0) →
        ∫ s in Set.Ioo (0 : ℝ) (t₀ + η), f (t₀ - s) (x₀' - F s) ∂σ =
          ∫ s in Set.Ioo (0 : ℝ) t₀, f (t₀ - s) (x₀' - F s) ∂σ := by
      intro f hf0
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) t₀
      · rw [indicator_of_mem hs1, indicator_of_mem (Set.Ioo_subset_Ioo_right (by linarith) hs1)]
      · rw [indicator_of_notMem hs1]
        by_cases hs2 : s ∈ Set.Ioo (0 : ℝ) (t₀ + η)
        · rw [indicator_of_mem hs2]
          have hle : t₀ ≤ s := by by_contra hlt; exact hs1 ⟨hs2.1, not_le.mp hlt⟩
          exact hf0 (t₀ - s) (sub_nonpos.mpr hle) (x₀' - F s)
        · rw [indicator_of_notMem hs2]
    have h_sum : ∫ s, (L_of (t₀, x₀') s) (u, v) ∂σ₁ =
        u * (∫ s, bhkDt (t₀ - s) (x₀' - F s) ∂σ₁) +
          v * (∫ s, bhkDx (t₀ - s) (x₀' - F s) ∂σ₁) := by
      simp only [L_of, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      rw [integral_add (h_int_dt.const_mul u) (h_int_dx.const_mul v),
        integral_const_mul, integral_const_mul]
    rw [h_sum]
    change u * (∫ s in Set.Ioo (0 : ℝ) (t₀ + η), bhkDt (t₀ - s) (x₀' - F s) ∂σ) +
        v * (∫ s in Set.Ioo (0 : ℝ) (t₀ + η), bhkDx (t₀ - s) (x₀' - F s) ∂σ) = _
    rw [hcongr_cut bhkDt (fun r hr z ↦ bhkDt_of_nonpos hr z),
      hcongr_cut bhkDx (fun r hr z ↦ bhkDx_of_nonpos hr z)]
  rw [h_eval_lin] at hfd
  exact ⟨η, hη, hfd⟩

/-- Joint Fréchet differentiability of `movingBoundaryKilledDensity` on `{0 < t ∧ x < F t}`. -/
theorem hasFDerivAt_movingBoundaryKilledDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x : ℝ} (ht : 0 < t) (hx : x < F t) :
    HasFDerivAt (Function.uncurry (movingBoundaryKilledDensity x₀ F W P))
      (ContinuousLinearMap.coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((1 / 2 : ℝ) * ((x - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (x - x₀) -
            ∫ s in Set.Ioo (0 : ℝ) t,
              (1 / 2 : ℝ) * ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) *
                brownianHeatKernel (t - s) (x - F s)
              ∂(movingBoundaryPassageLaw x₀ F W P)))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (-((x - x₀) / t) * brownianHeatKernel t (x - x₀) -
            ∫ s in Set.Ioo (0 : ℝ) t,
              (-((x - F s) / (t - s))) * brownianHeatKernel (t - s) (x - F s)
              ∂(movingBoundaryPassageLaw x₀ F W P))))
      (t, x) := by
  obtain ⟨η, _, hfd_int⟩ := hasFDerivAt_fortetIntegral_aux (x₀ := x₀) (W := W) hW hF ht hx
  have h_free_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (p.2 - x₀))
      (ContinuousLinearMap.coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((1 / 2 : ℝ) * ((x - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (x - x₀)))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (-((x - x₀) / t) * brownianHeatKernel t (x - x₀)))) (t, x) := by
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
    have hG_ca : ContinuousAt (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (p.2 - x₀)) (t, x) :=
      (continuousOn_brownianHeatKernel.continuousAt
        (hU_open.mem_nhds (ht : 0 < (t, x - x₀).1))).comp_of_eq
        (continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)) rfl
    have hca_t : ContinuousAt
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((p.2 - x₀) ^ 2 / p.1 ^ 2 - 1 / p.1) *
          brownianHeatKernel p.1 (p.2 - x₀)) (t, x) :=
      (continuousAt_const.mul ((((continuousAt_snd.sub continuousAt_const).pow 2).div
        (continuousAt_fst.pow 2) (pow_ne_zero 2 ht.ne')).sub
        (continuousAt_const.div continuousAt_fst ht.ne'))).mul hG_ca
    have hca_x : ContinuousAt
        (fun p : ℝ × ℝ ↦ -((p.2 - x₀) / p.1) * brownianHeatKernel p.1 (p.2 - x₀)) (t, x) :=
      (((continuousAt_snd.sub continuousAt_const).div continuousAt_fst ht.ne').neg).mul hG_ca
    refine hasFDerivAt_prod_of_mvt hU_open ht hca_t hca_x ?_ ?_
    · intro q hq r hr
      have hr_pos : 0 < r := (lt_min ht hq).trans_le hr.1
      exact (hasDerivAt_brownianHeatKernel_time hr_pos (q.2 - x₀)).hasDerivWithinAt
    · intro _ _ y _
      exact (((hasDerivAt_brownianHeatKernel_space ht (y - x₀)).comp y
        ((hasDerivAt_id y).sub_const x₀)).congr_deriv (mul_one _)).hasDerivWithinAt
  have hsub := h_free_fd.sub hfd_int
  have h_eq' : Function.uncurry (movingBoundaryKilledDensity x₀ F W P) =ᶠ[𝓝 (t, x)]
      fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (p.2 - x₀) -
        ∫ s in Set.Ioo (0 : ℝ) (t + η), brownianHeatKernel (p.1 - s) (p.2 - F s)
          ∂(movingBoundaryPassageLaw x₀ F W P) := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (by linarith : t < t + η)] with q hq
    exact killedDensity_eq_integral_fixed_window hq.le
  have h_congr_dt : ∫ s in Set.Ioo (0 : ℝ) t, bhkDt (t - s) (x - F s)
      ∂(movingBoundaryPassageLaw x₀ F W P) =
      ∫ s in Set.Ioo (0 : ℝ) t,
        (1 / 2 : ℝ) * ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) *
          brownianHeatKernel (t - s) (x - F s)
        ∂(movingBoundaryPassageLaw x₀ F W P) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ bhkDt_of_pos (sub_pos.mpr hs.2) (x - F s)
  have h_congr_dx : ∫ s in Set.Ioo (0 : ℝ) t, bhkDx (t - s) (x - F s)
      ∂(movingBoundaryPassageLaw x₀ F W P) =
      ∫ s in Set.Ioo (0 : ℝ) t,
        (-((x - F s) / (t - s))) * brownianHeatKernel (t - s) (x - F s)
        ∂(movingBoundaryPassageLaw x₀ F W P) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ bhkDx_of_pos (sub_pos.mpr hs.2) (x - F s)
  refine (hsub.congr_of_eventuallyEq h_eq').congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [sub_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, h_congr_dt, h_congr_dx]
  ring

/-- Time derivative of `movingBoundaryKilledDensity` on `{0 < t ∧ x < F t}`. -/
theorem hasDerivAt_movingBoundaryKilledDensity_time
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x : ℝ} (ht : 0 < t) (hx : x < F t) :
    HasDerivAt (fun s ↦ movingBoundaryKilledDensity x₀ F W P s x)
      ((1 / 2 : ℝ) * ((x - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (x - x₀) -
        ∫ s in Set.Ioo (0 : ℝ) t,
          (1 / 2 : ℝ) * ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) *
            brownianHeatKernel (t - s) (x - F s)
          ∂(movingBoundaryPassageLaw x₀ F W P)) t := by
  have hfd := hasFDerivAt_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht hx
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  simpa [Function.comp_def] using hfd.comp_hasDerivAt t hγ

/-- First spatial derivative of `movingBoundaryKilledDensity` on `{0 < t ∧ x < F t}`. -/
theorem hasDerivAt_movingBoundaryKilledDensity_space
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x : ℝ} (ht : 0 < t) (hx : x < F t) :
    HasDerivAt (movingBoundaryKilledDensity x₀ F W P t)
      (-((x - x₀) / t) * brownianHeatKernel t (x - x₀) -
        ∫ s in Set.Ioo (0 : ℝ) t,
          (-((x - F s) / (t - s))) * brownianHeatKernel (t - s) (x - F s)
          ∂(movingBoundaryPassageLaw x₀ F W P)) x := by
  have hfd := hasFDerivAt_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht hx
  have hγ : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  simpa [Function.comp_def] using hfd.comp_hasDerivAt x hγ

private lemma hasDerivAt_killedDensity_firstDeriv_aux
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x₀' η δ M y : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hwin : ∀ t' ∈ Ioo (t - η / 2) (t + η / 2), ∀ x' ∈ Ioo (x₀' - δ) (x₀' + δ),
      ∀ s ∈ Ioo (0 : ℝ) (t + η),
        ((s ≤ t - η ∧ η / 2 ≤ t' - s) ∨ (t - η < s ∧ δ ≤ |x' - F s|)) ∧
        brownianHeatKernel (t' - s) (x' - F s) ≤ M ∧
        |bhkDx (t' - s) (x' - F s)| ≤ M ∧
        |bhkDxx (t' - s) (x' - F s)| ≤ M ∧
        |bhkDt (t' - s) (x' - F s)| ≤ M)
    (hy : y ∈ Ioo (x₀' - δ) (x₀' + δ)) :
    HasDerivAt
      (fun w : ℝ ↦ -((w - x₀) / t) * brownianHeatKernel t (w - x₀) -
        ∫ s, bhkDx (t - s) (w - F s)
          ∂((movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioo (0 : ℝ) t)))
      (((y - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (y - x₀) -
        ∫ s, bhkDxx (t - s) (y - F s)
          ∂((movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioo (0 : ℝ) t))) y := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ₀ := (movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioo (0 : ℝ) t)
  have ht_mem : t ∈ Ioo (t - η / 2) (t + η / 2) := ⟨by linarith, by linarith⟩
  have h_free : HasDerivAt (fun w : ℝ ↦ -((w - x₀) / t) * brownianHeatKernel t (w - x₀))
      (((y - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (y - x₀)) y := by
    have hl : HasDerivAt (fun w : ℝ ↦ -((w - x₀) / t)) (-(1 / t)) y :=
      ((((hasDerivAt_id y).sub_const x₀).div_const t).neg).congr_deriv (by ring)
    have hr : HasDerivAt (fun w : ℝ ↦ brownianHeatKernel t (w - x₀))
        (-((y - x₀) / t) * brownianHeatKernel t (y - x₀)) y :=
      ((hasDerivAt_brownianHeatKernel_space ht (y - x₀)).comp y
        ((hasDerivAt_id y).sub_const x₀)).congr_deriv (mul_one _)
    refine (hl.mul hr).congr_deriv ?_
    field_simp [ht.ne']; ring
  have h_int : HasDerivAt (fun w : ℝ ↦ ∫ s, bhkDx (t - s) (w - F s) ∂σ₀)
      (∫ s, bhkDxx (t - s) (y - F s) ∂σ₀) y := by
    have hF_meas : ∀ᶠ w in 𝓝 y, AEStronglyMeasurable (fun s ↦ bhkDx (t - s) (w - F s)) σ₀ :=
      Eventually.of_forall fun w ↦
        (measurable_bhkDx.comp ((measurable_const.sub measurable_id).prodMk
          (measurable_const.sub hF.measurable))).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
    have hF_int : Integrable (fun s ↦ bhkDx (t - s) (y - F s)) σ₀ := by
      refine (integrable_const M).mono' hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact (hwin t ht_mem y hy s ⟨hs.1, hs.2.trans (by linarith)⟩).2.2.1
    have hF'_meas : AEStronglyMeasurable (fun s ↦ bhkDxx (t - s) (y - F s)) σ₀ :=
      (measurable_bhkDxx.comp ((measurable_const.sub measurable_id).prodMk
        (measurable_const.sub hF.measurable))).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    have h_bd : ∀ᵐ s ∂σ₀, ∀ w ∈ Ioo (x₀' - δ) (x₀' + δ), ‖bhkDxx (t - s) (w - F s)‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw
      rw [Real.norm_eq_abs]
      exact (hwin t ht_mem w hw s ⟨hs.1, hs.2.trans (by linarith)⟩).2.2.2.1
    have h_df : ∀ᵐ s ∂σ₀, ∀ w ∈ Ioo (x₀' - δ) (x₀' + δ),
        HasDerivAt (fun u ↦ bhkDx (t - s) (u - F s)) (bhkDxx (t - s) (w - F s)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _ w _
      exact ((hasDerivAt_bhkDx_space_all (t - s) (w - F s)).comp w
        ((hasDerivAt_id w).sub_const (F s))).congr_deriv (mul_one _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hy)
      hF_meas hF_int hF'_meas h_bd (integrable_const M) h_df).2
  exact h_free.sub h_int

/-- Second spatial derivative and `C²` spatial regularity of `movingBoundaryKilledDensity` on
`{0 < t ∧ x < F t}`. -/
theorem contDiffAt_movingBoundaryKilledDensity_space
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x : ℝ} (ht : 0 < t) (hx : x < F t) :
    ContDiffAt ℝ 2 (movingBoundaryKilledDensity x₀ F W P t) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨η, hη, δ, hδ, M, _, _, hxδ, hwin⟩ := exists_movingBoundary_kernel_window hF ht hx
  let σ₀ := (movingBoundaryPassageLaw x₀ F W P).restrict (Set.Ioo (0 : ℝ) t)
  have ht_mem : t ∈ Ioo (t - η / 2) (t + η / 2) := ⟨by linarith, by linarith⟩
  let g₁ : ℝ → ℝ := fun y ↦ -((y - x₀) / t) * brownianHeatKernel t (y - x₀) -
    ∫ s, bhkDx (t - s) (y - F s) ∂σ₀
  let g₂ : ℝ → ℝ := fun y ↦ ((y - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (y - x₀) -
    ∫ s, bhkDxx (t - s) (y - F s) ∂σ₀
  have h_nhds : Ioo (x - δ) (x + δ) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hg₁_eq : ∀ y ∈ Ioo (x - δ) (x + δ),
      HasDerivAt (movingBoundaryKilledDensity x₀ F W P t) (g₁ y) y := by
    intro y hy
    have hd := hasDerivAt_movingBoundaryKilledDensity_space hW (x₀ := x₀) hF ht
      (lt_trans hy.2 hxδ)
    refine hd.congr_deriv ?_
    dsimp only [g₁, σ₀]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (bhkDx_of_pos (sub_pos.mpr hs.2) (y - F s)).symm
  have hg₂_eq : ∀ y ∈ Ioo (x - δ) (x + δ), HasDerivAt g₁ (g₂ y) y :=
    fun y hy ↦ hasDerivAt_killedDensity_firstDeriv_aux hW hF ht hη hwin hy
  have hg₂_cont : ContinuousOn g₂ (Ioo (x - δ) (x + δ)) := by
    have h_free : ContinuousOn
        (fun y : ℝ ↦ ((y - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (y - x₀))
        (Ioo (x - δ) (x + δ)) := by
      have hG := (contDiff_brownianHeatKernel (k := 0) t).continuous.comp
        (continuous_sub_right x₀)
      exact (((((continuous_sub_right x₀).pow 2).div_const (t ^ 2)).sub
        continuous_const).mul hG).continuousOn
    have h_int : ContinuousOn (fun y : ℝ ↦ ∫ s, bhkDxx (t - s) (y - F s) ∂σ₀)
        (Ioo (x - δ) (x + δ)) := by
      intro y hy
      refine (continuousAt_of_dominated (F := fun y s ↦ bhkDxx (t - s) (y - F s))
        (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_).continuousWithinAt
      · exact Eventually.of_forall fun w ↦
          (measurable_bhkDxx.comp ((measurable_const.sub measurable_id).prodMk
            (measurable_const.sub hF.measurable))).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self
      · refine eventually_nhds_iff.mpr ⟨Ioo (x - δ) (x + δ), fun w hw ↦ ?_, isOpen_Ioo, hy⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs]
        exact (hwin t ht_mem w hw s ⟨hs.1, hs.2.trans (by linarith)⟩).2.2.2.1
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpos : 0 < t - s := sub_pos.mpr hs.2
        have hG := ((contDiff_brownianHeatKernel (k := 0) (t - s)).continuous.comp
          (continuous_sub_right (F s))).continuousAt (x := y)
        have hc : ContinuousAt
            (fun w : ℝ ↦ ((w - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) *
              brownianHeatKernel (t - s) (w - F s)) y :=
          ((((continuousAt_id.sub continuousAt_const).pow 2).div_const _).sub
            (continuousAt_const (y := 1 / (t - s)))).mul hG
        exact hc.congr (Eventually.of_forall fun w ↦ (bhkDxx_of_pos hpos (w - F s)).symm)
    exact h_free.sub h_int
  have h1 : ContDiffAt ℝ 1 g₁ x := by
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr ?_
    refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g₂ y),
      ⟨Ioo (x - δ) (x + δ), h_nhds, fun y hy ↦ (hg₂_eq y hy).hasFDerivAt⟩, ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨Ioo (x - δ) (x + δ), h_nhds,
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        hg₂_cont⟩
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ?_
  refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g₁ y),
    ⟨Ioo (x - δ) (x + δ), h_nhds, fun y hy ↦ (hg₁_eq y hy).hasFDerivAt⟩, ?_⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp x h1

/-- **1D Heat PDE for the killed transition density**: on `{0 < t ∧ x < F t}`,
`∂_t p_kill(t, x) = (1 / 2) ∂_{xx} p_kill(t, x)`. -/
theorem movingBoundaryKilledDensity_heat_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t x : ℝ} (ht : 0 < t) (hx : x < F t) :
    deriv (fun s ↦ movingBoundaryKilledDensity x₀ F W P s x) t =
      (1 / 2 : ℝ) * deriv (deriv (movingBoundaryKilledDensity x₀ F W P t)) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨η, hη, δ, hδ, M, _, _, hxδ, hwin⟩ := exists_movingBoundary_kernel_window hF ht hx
  let σ := movingBoundaryPassageLaw x₀ F W P
  let σ₀ := σ.restrict (Set.Ioo (0 : ℝ) t)
  let g₁ : ℝ → ℝ := fun y ↦ -((y - x₀) / t) * brownianHeatKernel t (y - x₀) -
    ∫ s, bhkDx (t - s) (y - F s) ∂σ₀
  let g₂ : ℝ → ℝ := fun y ↦ ((y - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (y - x₀) -
    ∫ s, bhkDxx (t - s) (y - F s) ∂σ₀
  have hg₁_ev : deriv (movingBoundaryKilledDensity x₀ F W P t) =ᶠ[𝓝 x] g₁ := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with y hy
    have hd := hasDerivAt_movingBoundaryKilledDensity_space hW (x₀ := x₀) hF ht
      (lt_trans hy.2 hxδ)
    rw [hd.deriv]
    dsimp only [g₁, σ₀]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (bhkDx_of_pos (sub_pos.mpr hs.2) (y - F s)).symm
  have hg₂_at : HasDerivAt g₁ (g₂ x) x :=
    hasDerivAt_killedDensity_firstDeriv_aux hW hF ht hη hwin ⟨by linarith, by linarith⟩
  have hdt := (hasDerivAt_movingBoundaryKilledDensity_time hW (x₀ := x₀) hF ht hx).deriv
  have hdxx : deriv (deriv (movingBoundaryKilledDensity x₀ F W P t)) x = g₂ x := by
    rw [hg₁_ev.deriv_eq, hg₂_at.deriv]
  rw [hdt, hdxx]
  dsimp only [g₂, σ₀]
  have hcongr_dxx : ∫ s in Set.Ioo (0 : ℝ) t, bhkDxx (t - s) (x - F s) ∂σ =
      ∫ s in Set.Ioo (0 : ℝ) t,
        ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) * brownianHeatKernel (t - s) (x - F s) ∂σ :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ bhkDxx_of_pos (sub_pos.mpr hs.2) (x - F s)
  have hpull : ∫ s in Set.Ioo (0 : ℝ) t,
        (1 / 2 : ℝ) * ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) *
          brownianHeatKernel (t - s) (x - F s) ∂σ =
      (1 / 2 : ℝ) * ∫ s in Set.Ioo (0 : ℝ) t,
        ((x - F s) ^ 2 / (t - s) ^ 2 - 1 / (t - s)) * brownianHeatKernel (t - s) (x - F s) ∂σ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    ring
  rw [hpull]
  change _ = (1 / 2 : ℝ) * (((x - x₀) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (x - x₀) -
      ∫ s in Set.Ioo (0 : ℝ) t, bhkDxx (t - s) (x - F s) ∂σ)
  rw [hcongr_dxx]
  ring

end HeatPDE

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.continuousOn_movingBoundaryKilledDensity`. -/
alias continuousOn_movingBoundaryKilledDensity :=
  ProbabilityTheory.continuousOn_movingBoundaryKilledDensity

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.hasFDerivAt_movingBoundaryKilledDensity`. -/
alias hasFDerivAt_movingBoundaryKilledDensity :=
  ProbabilityTheory.hasFDerivAt_movingBoundaryKilledDensity

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_time`. -/
alias hasDerivAt_movingBoundaryKilledDensity_time :=
  ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_time

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_space`. -/
alias hasDerivAt_movingBoundaryKilledDensity_space :=
  ProbabilityTheory.hasDerivAt_movingBoundaryKilledDensity_space

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.contDiffAt_movingBoundaryKilledDensity_space`. -/
alias contDiffAt_movingBoundaryKilledDensity_space :=
  ProbabilityTheory.contDiffAt_movingBoundaryKilledDensity_space

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.movingBoundaryKilledDensity_heat_eq`. -/
alias movingBoundaryKilledDensity_heat_eq :=
  ProbabilityTheory.movingBoundaryKilledDensity_heat_eq

end TauCeti.Probability.IsFilteredPreBrownianReal

end
