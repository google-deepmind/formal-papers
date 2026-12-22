module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linear Capillary-Gravity Dispersion Relation, Phase Speed, and Group Velocity

This module develops the exact hyperbolic dispersion theory of linear capillary-gravity water
waves over a flat horizontal bed of fluid depth `d` under gravitational acceleration `g` and
kinematic surface-tension coefficient `σ`:

1. **Dispersion functions (`WaterWave`)**: effective capillary-gravity restoring acceleration
   `WaterWave.effectiveGravity`, squared intrinsic frequency `WaterWave.capillaryGravityFreqSq`,
   continuously extended squared phase speed `WaterWave.capillaryGravityPhaseSpeedSq`, and
   phase-group product `WaterWave.capillaryGravityGroupProd`.
2. **Symmetry, smoothness, positivity, and shallow-water limit**: even/odd wavenumber parity,
   the factorization `ω_sq(k) = k ^ 2 * c_sq(k)`, `C^∞` smoothness and exact derivative
   `d/dk ω_sq = 2 * W_cg`, strict positivity and strict monotonicity of `ω_sq` on `[0, ∞)` when
   `0 < g`, `0 < d`, `0 ≤ σ`, and unconditional shallow-water limit `c_sq(k) → g * d` as `k → 0`
   together with global continuity of `c_sq` on `ℝ` for arbitrary `g, d, σ ∈ ℝ`.
3. **Pure-gravity subcriticality vs. capillary-gravity minimum speed and Bond dichotomy**:
   hyperbolic sublinearity (`2 * x < sinh (2 * x)`, `tanh x < x`), strict subcriticality
   `c_sq(g, d, 0, k) < g * d`, normal dispersion `d/dk c_sq(g, d, 0, k) < 0` on `(0, ∞)`, strict
   decrease of `c_sq(g, d, 0, ·)` on `[0, ∞)` with limit `0` at `+∞` and nonexistence of a global
   minimizer; for `0 < σ`, coercivity `c_sq → +∞` as `|k| → +∞`, attainment of a strictly positive
   global minimum on `ℝ`, and the sharp critical Bond-number threshold `σ = g * d ^ 2 / 3`
   separating nonzero-wavenumber global minimizers (`σ < g * d ^ 2 / 3`) from the unique
   zero-wavenumber minimizer (`g * d ^ 2 / 3 ≤ σ`).

## Main declarations

* `WaterWave.effectiveGravity`, `WaterWave.effectiveGravity_def`,
  `WaterWave.effectiveGravity_apply`, `WaterWave.effectiveGravity_zero`,
  `WaterWave.effectiveGravity_neg`, `WaterWave.effectiveGravity_pos`.
* `WaterWave.capillaryGravityFreqSq`, `WaterWave.capillaryGravityFreqSq_def`,
  `WaterWave.capillaryGravityFreqSq_apply`, `WaterWave.capillaryGravityFreqSq_zero`,
  `WaterWave.capillaryGravityFreqSq_neg`, `WaterWave.capillaryGravityFreqSq_eq_sq_mul_phaseSpeedSq`,
  `WaterWave.contDiff_capillaryGravityFreqSq`, `WaterWave.hasDerivAt_capillaryGravityFreqSq`,
  `WaterWave.deriv_capillaryGravityFreqSq`, `WaterWave.capillaryGravityFreqSq_pos_of_ne_zero`,
  `WaterWave.capillaryGravityFreqSq_eq_zero_iff`, `WaterWave.capillaryGravityFreqSq_nonneg`,
  `WaterWave.strictMonoOn_capillaryGravityFreqSq_Ici`.
* `WaterWave.capillaryGravityPhaseSpeedSq`, `WaterWave.capillaryGravityPhaseSpeedSq_def`,
  `WaterWave.capillaryGravityPhaseSpeedSq_apply`, `WaterWave.capillaryGravityPhaseSpeedSq_zero`,
  `WaterWave.capillaryGravityPhaseSpeedSq_of_ne_zero`,
  `WaterWave.capillaryGravityPhaseSpeedSq_neg`, `WaterWave.capillaryGravityPhaseSpeedSq_pos`,
  `WaterWave.tendsto_capillaryGravityPhaseSpeedSq_zero`,
  `WaterWave.continuous_capillaryGravityPhaseSpeedSq`,
  `WaterWave.hasDerivAt_capillaryGravityPhaseSpeedSq_of_ne_zero`,
  `WaterWave.deriv_capillaryGravityPhaseSpeedSq_of_ne_zero`.
* `WaterWave.capillaryGravityGroupProd`, `WaterWave.capillaryGravityGroupProd_def`,
  `WaterWave.capillaryGravityGroupProd_apply`, `WaterWave.capillaryGravityGroupProd_zero`,
  `WaterWave.capillaryGravityGroupProd_neg`, `WaterWave.capillaryGravityGroupProd_pos`.
* `WaterWave.two_mul_lt_sinh_two_mul`, `WaterWave.tanh_lt_self_of_pos`,
  `WaterWave.sub_cube_div_three_lt_tanh_of_pos`,
  `WaterWave.div_one_add_sq_div_three_lt_tanh_of_pos`.
* `WaterWave.capillaryGravityPhaseSpeedSq_zero_sigma_lt`,
  `WaterWave.capillaryGravityGroupProd_zero_sigma_lt`,
  `WaterWave.deriv_capillaryGravityPhaseSpeedSq_zero_sigma_neg`,
  `WaterWave.strictAntiOn_capillaryGravityPhaseSpeedSq_zero_sigma_Ici`,
  `WaterWave.tendsto_capillaryGravityPhaseSpeedSq_zero_sigma_atTop`,
  `WaterWave.not_exists_minimizer_capillaryGravityPhaseSpeedSq_zero_sigma`.
* `WaterWave.mul_abs_mul_tanh_le_capillaryGravityPhaseSpeedSq`,
  `WaterWave.tendsto_capillaryGravityPhaseSpeedSq_atTop`,
  `WaterWave.tendsto_capillaryGravityPhaseSpeedSq_atBot`,
  `WaterWave.exists_isMinOn_univ_capillaryGravityPhaseSpeedSq`,
  `WaterWave.tendsto_capillaryGravityPhaseSpeedSq_sub_div_sq_zero`,
  `WaterWave.exists_pos_capillaryGravityPhaseSpeedSq_lt_mul`,
  `WaterWave.minimizer_ne_zero_of_sigma_lt`,
  `WaterWave.exists_pos_isMinOn_univ_capillaryGravityPhaseSpeedSq`,
  `WaterWave.capillaryGravityPhaseSpeedSq_gt_mul_of_le_sigma`,
  `WaterWave.minimizer_eq_zero_iff_of_le_sigma`.
-/

@[expose] public section

noncomputable section

open Filter Set

namespace WaterWave

/-! ### Dispersion relation, phase speed, and phase-group product -/

/-- The effective capillary-gravity restoring acceleration `g + σ * k ^ 2` at gravitational
acceleration `g`, normalized surface-tension coefficient `σ`, and horizontal wavenumber `k`. -/
def effectiveGravity (g σ k : ℝ) : ℝ :=
  g + σ * k ^ 2

/-- Defining formula for `WaterWave.effectiveGravity` as a function of wavenumber. -/
theorem effectiveGravity_def (g σ : ℝ) :
    effectiveGravity g σ = fun k ↦ g + σ * k ^ 2 :=
  rfl

/-- Pointwise evaluation of `WaterWave.effectiveGravity`. -/
@[simp, grind =]
theorem effectiveGravity_apply (g σ k : ℝ) :
    effectiveGravity g σ k = g + σ * k ^ 2 :=
  rfl

/-- The squared intrinsic frequency `(g + σ * k ^ 2) * k * tanh (k * d)` of linear
capillary-gravity waves at gravity `g`, depth `d`, surface tension `σ`, and wavenumber `k`. -/
def capillaryGravityFreqSq (g d σ k : ℝ) : ℝ :=
  (g + σ * k ^ 2) * k * Real.tanh (k * d)

/-- Defining formula for `WaterWave.capillaryGravityFreqSq` as a function of wavenumber. -/
theorem capillaryGravityFreqSq_def (g d σ : ℝ) :
    capillaryGravityFreqSq g d σ = fun k ↦ (g + σ * k ^ 2) * k * Real.tanh (k * d) :=
  rfl

/-- Pointwise evaluation of `WaterWave.capillaryGravityFreqSq`. -/
@[simp, grind =]
theorem capillaryGravityFreqSq_apply (g d σ k : ℝ) :
    capillaryGravityFreqSq g d σ k = (g + σ * k ^ 2) * k * Real.tanh (k * d) :=
  rfl

/-- The squared phase speed of linear capillary-gravity waves, equal to
`(g + σ * k ^ 2) * (tanh (k * d) / k)` for `k ≠ 0` and continuously extended by `g * d` at
`k = 0`. -/
def capillaryGravityPhaseSpeedSq (g d σ k : ℝ) : ℝ :=
  if k = 0 then g * d else (g + σ * k ^ 2) * (Real.tanh (k * d) / k)

/-- Defining formula for `WaterWave.capillaryGravityPhaseSpeedSq` as a function of wavenumber. -/
theorem capillaryGravityPhaseSpeedSq_def (g d σ : ℝ) :
    capillaryGravityPhaseSpeedSq g d σ =
      fun k ↦ if k = 0 then g * d else (g + σ * k ^ 2) * (Real.tanh (k * d) / k) :=
  rfl

/-- Pointwise conditional formula for `WaterWave.capillaryGravityPhaseSpeedSq`. -/
@[grind =]
theorem capillaryGravityPhaseSpeedSq_apply (g d σ k : ℝ) :
    capillaryGravityPhaseSpeedSq g d σ k =
      if k = 0 then g * d else (g + σ * k ^ 2) * (Real.tanh (k * d) / k) :=
  rfl

/-- Shallow-water value `capillaryGravityPhaseSpeedSq g d σ 0 = g * d` at zero wavenumber. -/
@[simp, grind =]
theorem capillaryGravityPhaseSpeedSq_zero (g d σ : ℝ) :
    capillaryGravityPhaseSpeedSq g d σ 0 = g * d := by
  simp [capillaryGravityPhaseSpeedSq]

/-- Nonzero-wavenumber formula for `WaterWave.capillaryGravityPhaseSpeedSq`. -/
@[simp, grind =]
theorem capillaryGravityPhaseSpeedSq_of_ne_zero {g d σ k : ℝ} (hk : k ≠ 0) :
    capillaryGravityPhaseSpeedSq g d σ k = (g + σ * k ^ 2) * (Real.tanh (k * d) / k) := by
  simp [capillaryGravityPhaseSpeedSq, hk]

/-- The capillary-gravity phase-group product
`((g + 3 * σ * k ^ 2) * tanh (k * d) + (g + σ * k ^ 2) * (k * d / cosh (k * d) ^ 2)) / 2`, equal
to half the wavenumber derivative of `WaterWave.capillaryGravityFreqSq`. -/
def capillaryGravityGroupProd (g d σ k : ℝ) : ℝ :=
  ((g + 3 * σ * k ^ 2) * Real.tanh (k * d) +
    (g + σ * k ^ 2) * (k * d / Real.cosh (k * d) ^ 2)) / 2

/-- Defining formula for `WaterWave.capillaryGravityGroupProd` as a function of wavenumber. -/
theorem capillaryGravityGroupProd_def (g d σ : ℝ) :
    capillaryGravityGroupProd g d σ = fun k ↦
      ((g + 3 * σ * k ^ 2) * Real.tanh (k * d) +
        (g + σ * k ^ 2) * (k * d / Real.cosh (k * d) ^ 2)) / 2 :=
  rfl

/-- Pointwise evaluation of `WaterWave.capillaryGravityGroupProd`. -/
@[simp, grind =]
theorem capillaryGravityGroupProd_apply (g d σ k : ℝ) :
    capillaryGravityGroupProd g d σ k =
      ((g + 3 * σ * k ^ 2) * Real.tanh (k * d) +
        (g + σ * k ^ 2) * (k * d / Real.cosh (k * d) ^ 2)) / 2 :=
  rfl

/-- Representation of `WaterWave.capillaryGravityFreqSq` through `WaterWave.effectiveGravity`. -/
theorem capillaryGravityFreqSq_eq_effectiveGravity_mul (g d σ k : ℝ) :
    capillaryGravityFreqSq g d σ k = effectiveGravity g σ k * k * Real.tanh (k * d) :=
  rfl

/-- Representation of `WaterWave.capillaryGravityPhaseSpeedSq` at nonzero wavenumber through
`WaterWave.effectiveGravity`. -/
theorem capillaryGravityPhaseSpeedSq_eq_effectiveGravity_mul_of_ne_zero
    {g d σ k : ℝ} (hk : k ≠ 0) :
    capillaryGravityPhaseSpeedSq g d σ k = effectiveGravity g σ k * (Real.tanh (k * d) / k) :=
  capillaryGravityPhaseSpeedSq_of_ne_zero hk

/-! ### Parity, factorization, frequency calculus, positivity, and shallow-water limit -/

/-- At zero wavenumber, the effective restoring acceleration equals `g`. -/
theorem effectiveGravity_zero (g σ : ℝ) :
    effectiveGravity g σ 0 = g := by
  simp

/-- The effective restoring acceleration is an even function of wavenumber `k`. -/
theorem effectiveGravity_neg (g σ k : ℝ) :
    effectiveGravity g σ (-k) = effectiveGravity g σ k := by
  simp

/-- When `0 < g` and `0 ≤ σ`, the effective restoring acceleration is strictly positive at every
wavenumber `k`. -/
theorem effectiveGravity_pos {g σ : ℝ} (hg : 0 < g) (hσ : 0 ≤ σ) (k : ℝ) :
    0 < effectiveGravity g σ k := by
  rw [effectiveGravity_apply]
  positivity

/-- The squared frequency vanishes at `k = 0`. -/
theorem capillaryGravityFreqSq_zero (g d σ : ℝ) :
    capillaryGravityFreqSq g d σ 0 = 0 := by
  simp

/-- The squared frequency is an even function of wavenumber `k`. -/
theorem capillaryGravityFreqSq_neg (g d σ k : ℝ) :
    capillaryGravityFreqSq g d σ (-k) = capillaryGravityFreqSq g d σ k := by
  rw [capillaryGravityFreqSq_apply, capillaryGravityFreqSq_apply]
  have hkd : -k * d = -(k * d) := by ring
  rw [hkd, Real.tanh_neg]
  ring

/-- The squared phase speed is an even function of wavenumber `k`. -/
@[simp, grind =]
theorem capillaryGravityPhaseSpeedSq_neg (g d σ k : ℝ) :
    capillaryGravityPhaseSpeedSq g d σ (-k) = capillaryGravityPhaseSpeedSq g d σ k := by
  by_cases hk : k = 0
  · simp [hk]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [capillaryGravityPhaseSpeedSq_of_ne_zero hnk, capillaryGravityPhaseSpeedSq_of_ne_zero hk]
    have hkd : -k * d = -(k * d) := by ring
    rw [hkd, Real.tanh_neg]
    ring

/-- Consequently `capillaryGravityPhaseSpeedSq g d σ |k| = capillaryGravityPhaseSpeedSq g d σ k`. -/
@[simp, grind =]
theorem capillaryGravityPhaseSpeedSq_abs (g d σ k : ℝ) :
    capillaryGravityPhaseSpeedSq g d σ |k| = capillaryGravityPhaseSpeedSq g d σ k := by
  rcases abs_choice k with h | h <;> simp [h]

/-- The phase-group product vanishes at `k = 0`. -/
theorem capillaryGravityGroupProd_zero (g d σ : ℝ) :
    capillaryGravityGroupProd g d σ 0 = 0 := by
  simp

/-- The phase-group product is an odd function of wavenumber `k`. -/
theorem capillaryGravityGroupProd_neg (g d σ k : ℝ) :
    capillaryGravityGroupProd g d σ (-k) = -capillaryGravityGroupProd g d σ k := by
  rw [capillaryGravityGroupProd_apply, capillaryGravityGroupProd_apply]
  have hkd : -k * d = -(k * d) := by ring
  rw [hkd, Real.tanh_neg, Real.cosh_neg]
  ring

/-- Exact factorization `ω_sq(g, d, σ, k) = k ^ 2 * c_sq(g, d, σ, k)` for all `k ∈ ℝ`. -/
theorem capillaryGravityFreqSq_eq_sq_mul_phaseSpeedSq (g d σ k : ℝ) :
    capillaryGravityFreqSq g d σ k = k ^ 2 * capillaryGravityPhaseSpeedSq g d σ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [capillaryGravityFreqSq_apply, capillaryGravityPhaseSpeedSq_of_ne_zero hk]
    field_simp

/-- Away from `k = 0`, `c_sq(g, d, σ, k) = ω_sq(g, d, σ, k) / k ^ 2`. -/
theorem capillaryGravityPhaseSpeedSq_eq_freqSq_div_sq {g d σ k : ℝ} (hk : k ≠ 0) :
    capillaryGravityPhaseSpeedSq g d σ k = capillaryGravityFreqSq g d σ k / k ^ 2 := by
  rw [capillaryGravityFreqSq_eq_sq_mul_phaseSpeedSq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hk)]

/-- The squared frequency `k ↦ capillaryGravityFreqSq g d σ k` is smooth of arbitrary order `n`. -/
@[fun_prop]
theorem contDiff_capillaryGravityFreqSq (g d σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (capillaryGravityFreqSq g d σ) := by
  rw [capillaryGravityFreqSq_def]
  fun_prop

private lemma hasDerivAt_tanh_mul_const (d k : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.tanh (x * d)) (d / Real.cosh (k * d) ^ 2) k := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x * d) d k := by
    simpa using (hasDerivAt_id' k).mul_const d
  have hcomp := (Real.hasDerivAt_tanh (k * d)).comp k hlin
  change HasDerivAt (fun x : ℝ ↦ Real.tanh (x * d)) (1 / Real.cosh (k * d) ^ 2 * d) k at hcomp
  exact hcomp.congr_deriv (by ring)

/-- Exact wavenumber derivative of `WaterWave.capillaryGravityFreqSq`:
`d/dk ω_sq(g, d, σ, k) = 2 * W_cg(g, d, σ, k)`. -/
theorem hasDerivAt_capillaryGravityFreqSq (g d σ k : ℝ) :
    HasDerivAt (capillaryGravityFreqSq g d σ) (2 * capillaryGravityGroupProd g d σ k) k := by
  rw [capillaryGravityFreqSq_def]
  have hpoly : HasDerivAt (fun x : ℝ ↦ (g + σ * x ^ 2) * x) (g + 3 * σ * k ^ 2) k := by
    have h1 : HasDerivAt (fun x : ℝ ↦ g + σ * x ^ 2) (0 + σ * (2 * k ^ (2 - 1))) k :=
      (hasDerivAt_const k g).add ((hasDerivAt_pow 2 k).const_mul σ)
    exact (h1.mul (hasDerivAt_id' k)).congr_deriv (by ring)
  refine (hpoly.mul (hasDerivAt_tanh_mul_const d k)).congr_deriv ?_
  rw [capillaryGravityGroupProd_apply]
  ring

/-- `deriv` form of `WaterWave.hasDerivAt_capillaryGravityFreqSq`. -/
@[simp]
theorem deriv_capillaryGravityFreqSq (g d σ k : ℝ) :
    deriv (capillaryGravityFreqSq g d σ) k = 2 * capillaryGravityGroupProd g d σ k :=
  (hasDerivAt_capillaryGravityFreqSq g d σ k).deriv

private lemma tanh_mul_pos {d k : ℝ} (hd : 0 < d) (hk : 0 < k) :
    0 < Real.tanh (k * d) := by
  simpa only [Real.tanh_zero] using Real.tanh_strictMono (mul_pos hk hd)

/-- For `0 < g`, `0 < d`, `0 ≤ σ`, and `k ≠ 0`, the squared frequency is strictly positive. -/
theorem capillaryGravityFreqSq_pos_of_ne_zero
    {g d σ k : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) (hk : k ≠ 0) :
    0 < capillaryGravityFreqSq g d σ k := by
  have hpos : ∀ {x : ℝ}, 0 < x → 0 < capillaryGravityFreqSq g d σ x := by
    intro x hx
    rw [capillaryGravityFreqSq_eq_effectiveGravity_mul]
    exact mul_pos (mul_pos (effectiveGravity_pos hg hσ x) hx) (tanh_mul_pos hd hx)
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt
  · rw [← capillaryGravityFreqSq_neg]
    exact hpos (neg_pos.mpr hklt)
  · exact absurd rfl hk
  · exact hpos hkgt

/-- For `0 ≤ g`, `0 ≤ d`, and `0 ≤ σ`, the squared frequency is nonnegative for all `k ∈ ℝ`. -/
theorem capillaryGravityFreqSq_nonneg
    {g d σ : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hσ : 0 ≤ σ) (k : ℝ) :
    0 ≤ capillaryGravityFreqSq g d σ k := by
  have hnonneg : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ capillaryGravityFreqSq g d σ x := by
    intro x hx
    rw [capillaryGravityFreqSq_apply]
    have ht : 0 ≤ Real.tanh (x * d) := Real.tanh_nonneg_iff.mpr (mul_nonneg hx hd)
    positivity
  rcases le_total 0 k with hk | hk
  · exact hnonneg hk
  · rw [← capillaryGravityFreqSq_neg]
    exact hnonneg (neg_nonneg.mpr hk)

/-- When `0 < g`, `0 < d`, and `0 ≤ σ`, `capillaryGravityFreqSq g d σ k = 0` holds iff `k = 0`. -/
theorem capillaryGravityFreqSq_eq_zero_iff
    {g d σ k : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) :
    capillaryGravityFreqSq g d σ k = 0 ↔ k = 0 :=
  ⟨fun h ↦ by_contra fun hk ↦ (capillaryGravityFreqSq_pos_of_ne_zero hg hd hσ hk).ne' h,
    fun hk ↦ by simp [hk]⟩

/-- When `0 < g`, `0 < d`, and `0 ≤ σ`, the squared phase speed is strictly positive at every
wavenumber `k ∈ ℝ` (including `k = 0`). -/
theorem capillaryGravityPhaseSpeedSq_pos
    {g d σ : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) (k : ℝ) :
    0 < capillaryGravityPhaseSpeedSq g d σ k := by
  by_cases hk : k = 0
  · rw [hk, capillaryGravityPhaseSpeedSq_zero]
    positivity
  · have hfreq : 0 < capillaryGravityFreqSq g d σ k :=
      capillaryGravityFreqSq_pos_of_ne_zero hg hd hσ hk
    rw [capillaryGravityPhaseSpeedSq_eq_freqSq_div_sq hk]
    exact div_pos hfreq ((pow_pos (abs_pos.mpr hk) 2).trans_eq (sq_abs k))

/-- When `0 < g`, `0 < d`, `0 ≤ σ`, and `0 < k`, the phase-group product is strictly positive. -/
theorem capillaryGravityGroupProd_pos
    {g d σ k : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) (hk : 0 < k) :
    0 < capillaryGravityGroupProd g d σ k := by
  rw [capillaryGravityGroupProd_apply]
  have ht : 0 < Real.tanh (k * d) := tanh_mul_pos hd hk
  have hc : 0 < Real.cosh (k * d) ^ 2 := sq_pos_of_pos (Real.cosh_pos (k * d))
  have h1 : 0 < (g + 3 * σ * k ^ 2) * Real.tanh (k * d) := mul_pos (by positivity) ht
  have h2 : 0 < (g + σ * k ^ 2) * (k * d / Real.cosh (k * d) ^ 2) :=
    mul_pos (by positivity) (div_pos (mul_pos hk hd) hc)
  linarith

/-- When `0 < g`, `0 < d`, and `0 ≤ σ`, `k ↦ capillaryGravityFreqSq g d σ k` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_capillaryGravityFreqSq_Ici
    {g d σ : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) :
    StrictMonoOn (capillaryGravityFreqSq g d σ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_capillaryGravityFreqSq g d σ (n := 0)).continuous.continuousOn fun k hk ↦ ?_
  rw [interior_Ici, mem_Ioi] at hk
  rw [deriv_capillaryGravityFreqSq]
  exact mul_pos two_pos (capillaryGravityGroupProd_pos hg hd hσ hk)

private lemma tendsto_tanh_mul_div_nhdsWithin_zero (d : ℝ) :
    Tendsto (fun k : ℝ ↦ Real.tanh (k * d) / k) (nhdsWithin 0 {0}ᶜ) (nhds d) := by
  have hd0 : HasDerivAt (fun k : ℝ ↦ Real.tanh (k * d)) d 0 := by
    simpa using hasDerivAt_tanh_mul_const d 0
  simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd0

/-- Unconditional shallow-water limit: for arbitrary `g, d, σ ∈ ℝ`,
`capillaryGravityPhaseSpeedSq g d σ k → g * d` as `k → 0`. -/
theorem tendsto_capillaryGravityPhaseSpeedSq_zero (g d σ : ℝ) :
    Tendsto (capillaryGravityPhaseSpeedSq g d σ) (nhds 0) (nhds (g * d)) := by
  have hcw : ContinuousWithinAt (capillaryGravityPhaseSpeedSq g d σ) {0}ᶜ 0 := by
    rw [ContinuousWithinAt, capillaryGravityPhaseSpeedSq_zero]
    have heq :
        (fun k : ℝ ↦ (g + σ * k ^ 2) * (Real.tanh (k * d) / k)) =ᶠ[nhdsWithin 0 {0}ᶜ]
          capillaryGravityPhaseSpeedSq g d σ :=
      eventually_nhdsWithin_of_forall fun k hk ↦
        (capillaryGravityPhaseSpeedSq_of_ne_zero (mem_compl_singleton_iff.mp hk)).symm
    have hg0 : Tendsto (fun k : ℝ ↦ g + σ * k ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds g) := by
      have hc : ContinuousAt (fun k : ℝ ↦ g + σ * k ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (hg0.mul (tendsto_tanh_mul_div_nhdsWithin_zero d)).congr' heq
  simpa [ContinuousAt, capillaryGravityPhaseSpeedSq_zero] using
    continuousWithinAt_compl_self.mp hcw

/-- For arbitrary `g, d, σ ∈ ℝ`, `k ↦ capillaryGravityPhaseSpeedSq g d σ k` is continuous on all
of `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_capillaryGravityPhaseSpeedSq (g d σ : ℝ) :
    Continuous (capillaryGravityPhaseSpeedSq g d σ) := by
  rw [continuous_iff_continuousAt]
  intro k
  by_cases hk : k = 0
  · subst hk
    simpa [ContinuousAt, capillaryGravityPhaseSpeedSq_zero] using
      tendsto_capillaryGravityPhaseSpeedSq_zero g d σ
  · have hopen : {0}ᶜ ∈ nhds k := isOpen_compl_singleton.mem_nhds hk
    have heq :
        (fun x : ℝ ↦ capillaryGravityFreqSq g d σ x / x ^ 2) =ᶠ[nhds k]
          capillaryGravityPhaseSpeedSq g d σ :=
      Filter.eventually_of_mem hopen fun x hx ↦
        (capillaryGravityPhaseSpeedSq_eq_freqSq_div_sq (mem_compl_singleton_iff.mp hx)).symm
    have hcont : ContinuousAt (fun x : ℝ ↦ capillaryGravityFreqSq g d σ x / x ^ 2) k :=
      (contDiff_capillaryGravityFreqSq g d σ (n := 0)).continuous.continuousAt.div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 hk)
    exact hcont.congr heq

/-! ### Hyperbolic sublinear and Padé bounds -/

private lemma strictMonoOn_Ici_of_exists_hasDerivAt_pos
    {f : ℝ → ℝ} (hcont : Continuous f)
    (hderiv : ∀ x > 0, ∃ f' > 0, HasDerivAt f f' x) :
    StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  obtain ⟨f', hf'pos, hf'⟩ := hderiv x hx
  rwa [hf'.deriv]

/-- For every `x > 0`, `2 * x < sinh (2 * x)`. -/
theorem two_mul_lt_sinh_two_mul {x : ℝ} (hx : 0 < x) :
    2 * x < Real.sinh (2 * x) :=
  Real.self_lt_sinh_iff.mpr (mul_pos two_pos hx)

/-- For every `x > 0`, `tanh x < x`. -/
theorem tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) :
    Real.tanh x < x := by
  have hmono : StrictMonoOn (fun y : ℝ ↦ y - Real.tanh y) (Ici 0) := by
    refine strictMonoOn_Ici_of_exists_hasDerivAt_pos (by fun_prop) fun y hy ↦ ⟨_, ?_,
      (hasDerivAt_id' y).sub (Real.hasDerivAt_tanh y)⟩
    rw [← Real.one_sub_tanh_sq, sub_sub_cancel]
    exact sq_pos_of_pos (by simpa only [Real.tanh_zero] using Real.tanh_strictMono hy)
  have h0 : 0 - Real.tanh 0 < x - Real.tanh x := hmono self_mem_Ici hx.le hx
  simpa using h0

/-- Cubic lower bound `x - x ^ 3 / 3 < tanh x` for every `x > 0`. -/
theorem sub_cube_div_three_lt_tanh_of_pos {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 3 < Real.tanh x := by
  have hmono : StrictMonoOn (fun y : ℝ ↦ Real.tanh y - y + y ^ 3 / 3) (Ici 0) := by
    refine strictMonoOn_Ici_of_exists_hasDerivAt_pos (by fun_prop) fun y hy ↦ ?_
    have hc : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) (y ^ 2) y :=
      ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by ring)
    refine ⟨_, ?_, ((Real.hasDerivAt_tanh y).sub (hasDerivAt_id' y)).add hc⟩
    rw [← Real.one_sub_tanh_sq]
    have ht0 : 0 < Real.tanh y := by simpa only [Real.tanh_zero] using Real.tanh_strictMono hy
    have htx : Real.tanh y < y := tanh_lt_self_of_pos hy
    nlinarith
  have h0 := hmono self_mem_Ici hx.le hx
  simp only [Real.tanh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at h0
  linarith

/-- Rational lower bound `x / (1 + x ^ 2 / 3) < tanh x` for every `x > 0`, underlying the
critical Bond-number threshold `σ = g * d ^ 2 / 3`. -/
theorem div_one_add_sq_div_three_lt_tanh_of_pos {x : ℝ} (hx : 0 < x) :
    x / (1 + x ^ 2 / 3) < Real.tanh x := by
  have hmono :
      StrictMonoOn (fun y : ℝ ↦ (1 + y ^ 2 / 3) * Real.sinh y - y * Real.cosh y) (Ici 0) := by
    refine strictMonoOn_Ici_of_exists_hasDerivAt_pos (by fun_prop) fun y hy ↦ ?_
    have hq : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / 3) (2 * y / 3) y :=
      ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 3)).congr_deriv (by ring)
    have hd :
        HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2 / 3) * Real.sinh z - z * Real.cosh z)
          ((2 * y / 3) * Real.sinh y + (1 + y ^ 2 / 3) * Real.cosh y -
            (1 * Real.cosh y + y * Real.sinh y)) y :=
      (hq.mul (Real.hasDerivAt_sinh y)).sub ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y))
    refine ⟨_, ?_, hd⟩
    have hc : 0 < Real.cosh y := Real.cosh_pos y
    have htx : Real.tanh y < y := tanh_lt_self_of_pos hy
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ hc] at htx
    have hdiff : 0 < y * Real.cosh y - Real.sinh y := sub_pos.mpr htx
    have hprod : 0 < (y / 3) * (y * Real.cosh y - Real.sinh y) :=
      mul_pos (div_pos hy (by norm_num)) hdiff
    linarith
  have h0 := hmono self_mem_Ici hx.le hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.sinh_zero, mul_zero, Real.cosh_zero] at h0
  have hden : 0 < 1 + x ^ 2 / 3 := by positivity
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  rw [div_lt_iff₀ hden, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, lt_div_iff₀ hc]
  linarith

private lemma tanh_sub_self_lt_pow_five_div_five {x : ℝ} (hx : 0 < x) :
    Real.tanh x - x + x ^ 3 / 3 < x ^ 5 / 5 := by
  have hmono :
      StrictMonoOn (fun y : ℝ ↦ y ^ 5 / 5 - (Real.tanh y - y + y ^ 3 / 3)) (Ici 0) := by
    refine strictMonoOn_Ici_of_exists_hasDerivAt_pos (by fun_prop) fun y hy ↦ ?_
    have h5 : HasDerivAt (fun z : ℝ ↦ z ^ 5 / 5) (y ^ 4) y :=
      ((hasDerivAt_pow 5 y).div_const 5).congr_deriv (by ring)
    have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) (y ^ 2) y :=
      ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by ring)
    refine ⟨_, ?_, h5.sub (((Real.hasDerivAt_tanh y).sub (hasDerivAt_id' y)).add h3)⟩
    rw [← Real.one_sub_tanh_sq]
    have ht0 : 0 < Real.tanh y := by simpa only [Real.tanh_zero] using Real.tanh_strictMono hy
    have htx : Real.tanh y < y := tanh_lt_self_of_pos hy
    have hcub : y - Real.tanh y < y ^ 3 / 3 := by
      linarith [sub_cube_div_three_lt_tanh_of_pos hy]
    have hsum : y + Real.tanh y < 2 * y := by linarith
    have hmul : (y - Real.tanh y) * (y + Real.tanh y) < (y ^ 3 / 3) * (2 * y) :=
      mul_lt_mul'' hcub hsum (sub_pos.mpr htx).le (by linarith)
    have hy4 : 0 < y ^ 4 := by positivity
    nlinarith
  have h0 := hmono self_mem_Ici hx.le hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.tanh_zero,
    sub_self, add_zero] at h0
  linarith

private lemma tendsto_tanh_sub_self_div_cube_zero :
    Tendsto (fun x : ℝ ↦ (Real.tanh x - x) / x ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds (-1 / 3)) := by
  have hbounds : ∀ x : ℝ, x ≠ 0 →
      -1 / 3 ≤ (Real.tanh x - x) / x ^ 3 ∧ (Real.tanh x - x) / x ^ 3 ≤ -1 / 3 + x ^ 2 / 5 := by
    have hpos : ∀ {y : ℝ}, 0 < y →
        -1 / 3 ≤ (Real.tanh y - y) / y ^ 3 ∧
          (Real.tanh y - y) / y ^ 3 ≤ -1 / 3 + y ^ 2 / 5 := by
      intro y hy
      have hy3 : 0 < y ^ 3 := pow_pos hy 3
      constructor
      · rw [le_div_iff₀ hy3]
        linarith [sub_cube_div_three_lt_tanh_of_pos hy]
      · rw [div_le_iff₀ hy3]
        have h5 := tanh_sub_self_lt_pow_five_div_five hy
        have hring : (-1 / 3 + y ^ 2 / 5) * y ^ 3 = -y ^ 3 / 3 + y ^ 5 / 5 := by ring
        linarith
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have h := hpos (neg_pos.mpr hlt)
      have heven : (Real.tanh (-x) - -x) / (-x) ^ 3 = (Real.tanh x - x) / x ^ 3 := by
        rw [Real.tanh_neg]
        ring
      have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
      rwa [heven, hsq] at h
    · exact absurd rfl hx
    · exact hpos hgt
  have hup : Tendsto (fun x : ℝ ↦ -1 / 3 + x ^ 2 / 5) (nhdsWithin 0 {0}ᶜ) (nhds (-1 / 3)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ -1 / 3 + x ^ 2 / 5) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hbounds x (mem_compl_singleton_iff.mp hx)).1)
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hbounds x (mem_compl_singleton_iff.mp hx)).2)

/-! ### Pure-gravity subcriticality and normal dispersion (`σ = 0`) -/

/-- Pure-gravity subcriticality: for `0 < g`, `0 < d`, and `k ≠ 0`, the pure-gravity squared phase
speed satisfies `capillaryGravityPhaseSpeedSq g d 0 k < g * d`. -/
theorem capillaryGravityPhaseSpeedSq_zero_sigma_lt
    {g d k : ℝ} (hg : 0 < g) (hd : 0 < d) (hk : k ≠ 0) :
    capillaryGravityPhaseSpeedSq g d 0 k < g * d := by
  have hka : 0 < |k| := abs_pos.mpr hk
  rw [← capillaryGravityPhaseSpeedSq_abs, capillaryGravityPhaseSpeedSq_of_ne_zero hka.ne']
  have htx : Real.tanh (|k| * d) < |k| * d := tanh_lt_self_of_pos (mul_pos hka hd)
  have hdiv : Real.tanh (|k| * d) / |k| < d := (div_lt_iff₀ hka).mpr (by linarith)
  have hmul : g * (Real.tanh (|k| * d) / |k|) < g * d := mul_lt_mul_of_pos_left hdiv hg
  simpa using hmul

/-- Pure-gravity normal dispersion inequality: for `0 < g`, `0 < d`, and `0 < k`,
`capillaryGravityGroupProd g d 0 k < k * capillaryGravityPhaseSpeedSq g d 0 k`. -/
theorem capillaryGravityGroupProd_zero_sigma_lt
    {g d k : ℝ} (hg : 0 < g) (hd : 0 < d) (hk : 0 < k) :
    capillaryGravityGroupProd g d 0 k < k * capillaryGravityPhaseSpeedSq g d 0 k := by
  set x := k * d
  have hx : 0 < x := mul_pos hk hd
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hc2 : 0 < 4 * Real.cosh x ^ 2 := by positivity
  have hdiff :
      k * capillaryGravityPhaseSpeedSq g d 0 k - capillaryGravityGroupProd g d 0 k =
        g * (Real.sinh (2 * x) - 2 * x) / (4 * Real.cosh x ^ 2) := by
    rw [capillaryGravityPhaseSpeedSq_of_ne_zero hk.ne', capillaryGravityGroupProd_apply]
    change k * ((g + 0 * k ^ 2) * (Real.tanh x / k)) -
        (((g + 3 * 0 * k ^ 2) * Real.tanh x +
          (g + 0 * k ^ 2) * (x / Real.cosh x ^ 2)) / 2) =
      g * (Real.sinh (2 * x) - 2 * x) / (4 * Real.cosh x ^ 2)
    rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
    have hkne : k ≠ 0 := hk.ne'
    field_simp
    ring
  have hpos : 0 < g * (Real.sinh (2 * x) - 2 * x) / (4 * Real.cosh x ^ 2) :=
    div_pos (mul_pos hg (sub_pos.mpr (two_mul_lt_sinh_two_mul hx))) hc2
  linarith

/-- Exact wavenumber derivative of `WaterWave.capillaryGravityPhaseSpeedSq` away from `k = 0`:
`d/dk c_sq(g, d, σ, k) = 2 * (W_cg(g, d, σ, k) - k * c_sq(g, d, σ, k)) / k ^ 2`. -/
theorem hasDerivAt_capillaryGravityPhaseSpeedSq_of_ne_zero
    {g d σ k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (capillaryGravityPhaseSpeedSq g d σ)
      (2 * (capillaryGravityGroupProd g d σ k - k * capillaryGravityPhaseSpeedSq g d σ k) /
        k ^ 2) k := by
  have hopen : {0}ᶜ ∈ nhds k := isOpen_compl_singleton.mem_nhds hk
  have heq :
      (fun x : ℝ ↦ capillaryGravityFreqSq g d σ x / x ^ 2) =ᶠ[nhds k]
        capillaryGravityPhaseSpeedSq g d σ :=
    Filter.eventually_of_mem hopen fun x hx ↦
      (capillaryGravityPhaseSpeedSq_eq_freqSq_div_sq (mem_compl_singleton_iff.mp hx)).symm
  have hk2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * k) k :=
    (hasDerivAt_pow 2 k).congr_deriv (by ring)
  have hquot := (hasDerivAt_capillaryGravityFreqSq g d σ k).div hk2 (pow_ne_zero 2 hk)
  refine (hquot.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [capillaryGravityFreqSq_eq_sq_mul_phaseSpeedSq]
  field_simp

/-- `deriv` formula for `WaterWave.capillaryGravityPhaseSpeedSq` at `k ≠ 0`. -/
theorem deriv_capillaryGravityPhaseSpeedSq_of_ne_zero {g d σ k : ℝ} (hk : k ≠ 0) :
    deriv (capillaryGravityPhaseSpeedSq g d σ) k =
      2 * (capillaryGravityGroupProd g d σ k - k * capillaryGravityPhaseSpeedSq g d σ k) /
        k ^ 2 :=
  (hasDerivAt_capillaryGravityPhaseSpeedSq_of_ne_zero hk).deriv

/-- For `0 < g`, `0 < d`, and `0 < k`, the pure-gravity squared phase speed has strictly negative
wavenumber derivative (`normal dispersion`). -/
theorem deriv_capillaryGravityPhaseSpeedSq_zero_sigma_neg
    {g d k : ℝ} (hg : 0 < g) (hd : 0 < d) (hk : 0 < k) :
    deriv (capillaryGravityPhaseSpeedSq g d 0) k < 0 := by
  rw [deriv_capillaryGravityPhaseSpeedSq_of_ne_zero hk.ne']
  have hnum : 2 * (capillaryGravityGroupProd g d 0 k -
      k * capillaryGravityPhaseSpeedSq g d 0 k) < 0 := by
    linarith [capillaryGravityGroupProd_zero_sigma_lt hg hd hk]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hk)

/-- For `0 < g` and `0 < d`, `k ↦ capillaryGravityPhaseSpeedSq g d 0 k` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_capillaryGravityPhaseSpeedSq_zero_sigma_Ici
    {g d : ℝ} (hg : 0 < g) (hd : 0 < d) :
    StrictAntiOn (capillaryGravityPhaseSpeedSq g d 0) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_capillaryGravityPhaseSpeedSq g d 0).continuousOn fun k hk ↦ ?_
  rw [interior_Ici, mem_Ioi] at hk
  exact deriv_capillaryGravityPhaseSpeedSq_zero_sigma_neg hg hd hk

/-- Short-wave pure-gravity limit: for arbitrary `g, d ∈ ℝ`,
`capillaryGravityPhaseSpeedSq g d 0 k → 0` as `k → +∞`. -/
theorem tendsto_capillaryGravityPhaseSpeedSq_zero_sigma_atTop (g d : ℝ) :
    Tendsto (capillaryGravityPhaseSpeedSq g d 0) atTop (nhds 0) := by
  have hnorm : ∀ᶠ k : ℝ in atTop, ‖capillaryGravityPhaseSpeedSq g d 0 k‖ ≤ |g| / k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [Real.norm_eq_abs, capillaryGravityPhaseSpeedSq_of_ne_zero hk.ne']
    simp only [zero_mul, add_zero, abs_mul, abs_div, abs_of_pos hk]
    have ht : |Real.tanh (k * d)| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    calc
      |g| * (|Real.tanh (k * d)| / k) = |g| * |Real.tanh (k * d)| / k :=
        (mul_div_assoc _ _ _).symm
      _ ≤ |g| * 1 / k := by gcongr
      _ = |g| / k := by ring
  exact squeeze_zero_norm' hnorm (tendsto_const_nhds.div_atTop tendsto_id)

/-- For `0 < g` and `0 < d`, pure-gravity squared phase speed (`σ = 0`) admits no global minimizer
on `ℝ`. -/
theorem not_exists_minimizer_capillaryGravityPhaseSpeedSq_zero_sigma
    {g d : ℝ} (hg : 0 < g) (hd : 0 < d) :
    ¬ ∃ kStar : ℝ, ∀ k : ℝ,
      capillaryGravityPhaseSpeedSq g d 0 kStar ≤ capillaryGravityPhaseSpeedSq g d 0 k := by
  rintro ⟨kStar, hmin⟩
  have hmem : |kStar| + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  have hlt :
      capillaryGravityPhaseSpeedSq g d 0 (|kStar| + 1) <
        capillaryGravityPhaseSpeedSq g d 0 |kStar| :=
    strictAntiOn_capillaryGravityPhaseSpeedSq_zero_sigma_Ici hg hd
      (abs_nonneg kStar) hmem (lt_add_one |kStar|)
  rw [capillaryGravityPhaseSpeedSq_abs] at hlt
  linarith [hmin (|kStar| + 1)]

/-! ### Capillary-gravity coercivity, minimum speed, and Bond-number dichotomy (`σ > 0`) -/

/-- Capillary lower bound: when `0 ≤ g`, `0 ≤ d`, and `k ≠ 0`,
`σ * |k| * tanh (|k| * d) ≤ capillaryGravityPhaseSpeedSq g d σ k`. -/
theorem mul_abs_mul_tanh_le_capillaryGravityPhaseSpeedSq
    {g d σ k : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hk : k ≠ 0) :
    σ * |k| * Real.tanh (|k| * d) ≤ capillaryGravityPhaseSpeedSq g d σ k := by
  have hka : 0 < |k| := abs_pos.mpr hk
  rw [← capillaryGravityPhaseSpeedSq_abs, capillaryGravityPhaseSpeedSq_of_ne_zero hka.ne']
  have ht : 0 ≤ Real.tanh (|k| * d) := Real.tanh_nonneg_iff.mpr (mul_nonneg hka.le hd)
  have hgrav : 0 ≤ g * (Real.tanh (|k| * d) / |k|) := mul_nonneg hg (div_nonneg ht hka.le)
  have hcap : σ * |k| ^ 2 * (Real.tanh (|k| * d) / |k|) = σ * |k| * Real.tanh (|k| * d) := by
    have hkne : |k| ≠ 0 := hka.ne'
    field_simp
  linarith [add_mul g (σ * |k| ^ 2) (Real.tanh (|k| * d) / |k|)]

/-- Short-wave coercivity at `+∞`: when `0 < d` and `0 < σ`,
`capillaryGravityPhaseSpeedSq g d σ k → +∞` as `k → +∞` for arbitrary `g ∈ ℝ`. -/
theorem tendsto_capillaryGravityPhaseSpeedSq_atTop
    {g d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) :
    Tendsto (capillaryGravityPhaseSpeedSq g d σ) atTop atTop := by
  have htanh : Tendsto (fun k : ℝ ↦ Real.tanh (k * d)) atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hd)
  have hcap : Tendsto (fun k : ℝ ↦ (σ * k) * Real.tanh (k * d)) atTop atTop :=
    (tendsto_id.const_mul_atTop hσ).atTop_mul_pos zero_lt_one htanh
  have hsum :
      Tendsto
        (fun k : ℝ ↦ capillaryGravityPhaseSpeedSq g d 0 k + (σ * k) * Real.tanh (k * d))
        atTop atTop :=
    (tendsto_capillaryGravityPhaseSpeedSq_zero_sigma_atTop g d).add_atTop hcap
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hkne : k ≠ 0 := hk.ne'
  rw [capillaryGravityPhaseSpeedSq_of_ne_zero hkne, capillaryGravityPhaseSpeedSq_of_ne_zero hkne]
  field_simp
  ring

/-- Short-wave coercivity at `-∞`: when `0 < d` and `0 < σ`,
`capillaryGravityPhaseSpeedSq g d σ k → +∞` as `k → -∞` for arbitrary `g ∈ ℝ`. -/
theorem tendsto_capillaryGravityPhaseSpeedSq_atBot
    {g d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) :
    Tendsto (capillaryGravityPhaseSpeedSq g d σ) atBot atTop := by
  simpa [Function.comp_def] using
    (tendsto_capillaryGravityPhaseSpeedSq_atTop hd hσ).comp tendsto_neg_atBot_atTop

/-- Attainment of a strictly positive global minimum capillary-gravity squared phase speed:
when `0 < g`, `0 < d`, and `0 < σ`, there exists `kStar ≥ 0` such that
`0 < capillaryGravityPhaseSpeedSq g d σ kStar` and `kStar` minimizes
`capillaryGravityPhaseSpeedSq g d σ` over all of `ℝ`. -/
theorem exists_isMinOn_univ_capillaryGravityPhaseSpeedSq
    {g d σ : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 < σ) :
    ∃ kStar ≥ 0, 0 < capillaryGravityPhaseSpeedSq g d σ kStar ∧
      ∀ k : ℝ, capillaryGravityPhaseSpeedSq g d σ kStar ≤ capillaryGravityPhaseSpeedSq g d σ k := by
  have hcoerc : Tendsto (capillaryGravityPhaseSpeedSq g d σ) atTop atTop :=
    tendsto_capillaryGravityPhaseSpeedSq_atTop hd hσ
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hcoerc (g * d)).exists_forall_of_atTop
  set K := max M 0
  have hK0 : 0 ≤ K := le_max_right M 0
  have hKM : M ≤ K := le_max_left M 0
  obtain ⟨kStar, hkStarMem, hkStarMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hK0⟩
      (continuous_capillaryGravityPhaseSpeedSq g d σ).continuousOn
  rw [isMinOn_iff] at hkStarMin
  have hkStar0 : 0 ≤ kStar := hkStarMem.1
  have hkStarLeZero : capillaryGravityPhaseSpeedSq g d σ kStar ≤ g * d := by
    simpa only [capillaryGravityPhaseSpeedSq_zero] using hkStarMin 0 (left_mem_Icc.mpr hK0)
  have hminNonneg : ∀ x : ℝ, 0 ≤ x →
      capillaryGravityPhaseSpeedSq g d σ kStar ≤ capillaryGravityPhaseSpeedSq g d σ x := by
    intro x hx
    by_cases hxK : x ≤ K
    · exact hkStarMin x ⟨hx, hxK⟩
    · push Not at hxK
      exact hkStarLeZero.trans (hM x (hKM.trans hxK.le))
  refine ⟨kStar, hkStar0, capillaryGravityPhaseSpeedSq_pos hg hd hσ.le kStar, fun k ↦ ?_⟩
  rw [← capillaryGravityPhaseSpeedSq_abs g d σ k]
  exact hminNonneg |k| (abs_nonneg k)

/-- Long-wave dispersive curvature limit (Korteweg–de Vries coefficient): for arbitrary
`g, d, σ ∈ ℝ`, `(capillaryGravityPhaseSpeedSq g d σ k - g * d) / k ^ 2` tends to
`d * (σ - g * d ^ 2 / 3)` as `k → 0` through `ℝ \ {0}`. -/
theorem tendsto_capillaryGravityPhaseSpeedSq_sub_div_sq_zero (g d σ : ℝ) :
    Tendsto (fun k : ℝ ↦ (capillaryGravityPhaseSpeedSq g d σ k - g * d) / k ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (d * (σ - g * d ^ 2 / 3))) := by
  by_cases hd : d = 0
  · subst hd
    have heq :
        (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
          fun k : ℝ ↦ (capillaryGravityPhaseSpeedSq g 0 σ k - g * 0) / k ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [capillaryGravityPhaseSpeedSq_of_ne_zero (mem_compl_singleton_iff.mp hk)]
      simp
    simpa using tendsto_const_nhds.congr' heq
  · have hscale : Tendsto (fun k : ℝ ↦ k * d) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun k : ℝ ↦ k * d) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact mem_compl_singleton_iff.mpr (mul_ne_zero (mem_compl_singleton_iff.mp hk) hd)
    have hcub :
        Tendsto (fun k : ℝ ↦ (Real.tanh (k * d) - k * d) / (k * d) ^ 3)
          (nhdsWithin 0 {0}ᶜ) (nhds (-1 / 3)) :=
      tendsto_tanh_sub_self_div_cube_zero.comp hscale
    have hlin :=
      ((tendsto_const_nhds (x := g * d ^ 3)).mul hcub).add
        ((tendsto_const_nhds (x := σ)).mul (tendsto_tanh_mul_div_nhdsWithin_zero d))
    have htarget : g * d ^ 3 * (-1 / 3) + σ * d = d * (σ - g * d ^ 2 / 3) := by ring
    rw [htarget] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hkne : k ≠ 0 := mem_compl_singleton_iff.mp hk
    rw [capillaryGravityPhaseSpeedSq_of_ne_zero hkne]
    field_simp
    ring

/-- Under subcritical Bond number `σ < g * d ^ 2 / 3` on positive depth `0 < d`, there exists a
strictly positive wavenumber `k > 0` whose squared phase speed is strictly below the shallow-water
value `g * d`. -/
theorem exists_pos_capillaryGravityPhaseSpeedSq_lt_mul
    {g d σ : ℝ} (hd : 0 < d) (hbond : σ < g * d ^ 2 / 3) :
    ∃ k > 0, capillaryGravityPhaseSpeedSq g d σ k < g * d := by
  have hsubIoi : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_gt hx)
  have hlim :
      Tendsto (fun k : ℝ ↦ (capillaryGravityPhaseSpeedSq g d σ k - g * d) / k ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (d * (σ - g * d ^ 2 / 3))) :=
    (tendsto_capillaryGravityPhaseSpeedSq_sub_div_sq_zero g d σ).mono_left
      (nhdsWithin_mono 0 hsubIoi)
  have hneg : d * (σ - g * d ^ 2 / 3) < 0 := mul_neg_of_pos_of_neg hd (sub_neg.mpr hbond)
  have hev : ∀ᶠ k : ℝ in nhdsWithin 0 (Ioi 0),
      (capillaryGravityPhaseSpeedSq g d σ k - g * d) / k ^ 2 < 0 :=
    hlim.eventually (isOpen_Iio.mem_nhds hneg)
  obtain ⟨k, hdiv, hk⟩ := (hev.and self_mem_nhdsWithin).exists
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hsub : capillaryGravityPhaseSpeedSq g d σ k - g * d < 0 := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hdiv (div_nonneg hge hk2.le)
  exact ⟨k, hk, sub_neg.mp hsub⟩

/-- Under subcritical Bond number `σ < g * d ^ 2 / 3` on positive depth `0 < d`, every global
minimizer `kStar` of `capillaryGravityPhaseSpeedSq g d σ` satisfies `kStar ≠ 0`. -/
theorem minimizer_ne_zero_of_sigma_lt
    {g d σ kStar : ℝ} (hd : 0 < d) (hbond : σ < g * d ^ 2 / 3)
    (hmin : ∀ k : ℝ,
      capillaryGravityPhaseSpeedSq g d σ kStar ≤ capillaryGravityPhaseSpeedSq g d σ k) :
    kStar ≠ 0 := by
  obtain ⟨k, _, hklt⟩ := exists_pos_capillaryGravityPhaseSpeedSq_lt_mul hd hbond
  rintro rfl
  have hle := hmin k
  rw [capillaryGravityPhaseSpeedSq_zero] at hle
  linarith

/-- When `0 < g`, `0 < d`, `0 < σ`, and `σ < g * d ^ 2 / 3`,
`capillaryGravityPhaseSpeedSq g d σ` attains its strictly positive global minimum at a strictly
positive finite wavenumber `kStar > 0`. -/
theorem exists_pos_isMinOn_univ_capillaryGravityPhaseSpeedSq
    {g d σ : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 < σ) (hbond : σ < g * d ^ 2 / 3) :
    ∃ kStar > 0, 0 < capillaryGravityPhaseSpeedSq g d σ kStar ∧
      ∀ k : ℝ, capillaryGravityPhaseSpeedSq g d σ kStar ≤ capillaryGravityPhaseSpeedSq g d σ k := by
  obtain ⟨kStar, hkStar0, hpos, hmin⟩ :=
    exists_isMinOn_univ_capillaryGravityPhaseSpeedSq hg hd hσ
  have hne : kStar ≠ 0 := minimizer_ne_zero_of_sigma_lt hd hbond hmin
  exact ⟨kStar, lt_of_le_of_ne hkStar0 hne.symm, hpos, hmin⟩

/-- In the critical and supercritical Bond regime `g * d ^ 2 / 3 ≤ σ` with `0 < g` and `0 < d`,
every nonzero wavenumber has squared phase speed strictly exceeding `g * d`. -/
theorem capillaryGravityPhaseSpeedSq_gt_mul_of_le_sigma
    {g d σ k : ℝ} (hg : 0 < g) (hd : 0 < d) (hbond : g * d ^ 2 / 3 ≤ σ) (hk : k ≠ 0) :
    g * d < capillaryGravityPhaseSpeedSq g d σ k := by
  have hka : 0 < |k| := abs_pos.mpr hk
  set x := |k| * d
  have hx : 0 < x := mul_pos hka hd
  rw [← capillaryGravityPhaseSpeedSq_abs, capillaryGravityPhaseSpeedSq_of_ne_zero hka.ne']
  have ht : 0 < Real.tanh x := by simpa only [Real.tanh_zero] using Real.tanh_strictMono hx
  have hpade : x < (1 + x ^ 2 / 3) * Real.tanh x := by
    have hden : 0 < 1 + x ^ 2 / 3 := by positivity
    have h := (div_lt_iff₀ hden).mp (div_one_add_sq_div_three_lt_tanh_of_pos hx)
    linarith
  have hcoef : g * (1 + x ^ 2 / 3) ≤ g + σ * |k| ^ 2 := by
    have hxk : g * (1 + x ^ 2 / 3) = g + (g * d ^ 2 / 3) * |k| ^ 2 := by
      dsimp only [x]
      ring
    rw [hxk]
    gcongr
  have hdivpos : 0 < Real.tanh x / |k| := div_pos ht hka
  calc
    g * d = g * (x / |k|) := by
      dsimp only [x]
      rw [mul_div_cancel_left₀ d hka.ne']
    _ < g * ((1 + x ^ 2 / 3) * Real.tanh x / |k|) := by
      gcongr
    _ = g * (1 + x ^ 2 / 3) * (Real.tanh x / |k|) := by ring
    _ ≤ (g + σ * |k| ^ 2) * (Real.tanh x / |k|) :=
      mul_le_mul_of_nonneg_right hcoef hdivpos.le

/-- In the critical and supercritical Bond regime `g * d ^ 2 / 3 ≤ σ` with `0 < g` and `0 < d`,
`kStar` globally minimizes `capillaryGravityPhaseSpeedSq g d σ` on `ℝ` if and only if
`kStar = 0`. -/
theorem minimizer_eq_zero_iff_of_le_sigma
    {g d σ kStar : ℝ} (hg : 0 < g) (hd : 0 < d) (hbond : g * d ^ 2 / 3 ≤ σ) :
    (∀ k : ℝ, capillaryGravityPhaseSpeedSq g d σ kStar ≤ capillaryGravityPhaseSpeedSq g d σ k) ↔
      kStar = 0 := by
  constructor
  · intro hmin
    by_contra hk
    have hgt := capillaryGravityPhaseSpeedSq_gt_mul_of_le_sigma hg hd hbond hk
    have hle := hmin 0
    rw [capillaryGravityPhaseSpeedSq_zero] at hle
    linarith
  · rintro rfl k
    rw [capillaryGravityPhaseSpeedSq_zero]
    by_cases hk : k = 0
    · simp [hk]
    · exact (capillaryGravityPhaseSpeedSq_gt_mul_of_le_sigma hg hd hbond hk).le

/-! ### Concrete regime-separation witnesses -/

/-- Concrete subcritical Bond witness (`g = 4`, `d = 1`, `σ = 1`, so `σ = 1 < 4 / 3`):
`capillaryGravityPhaseSpeedSq 4 1 1` attains a strictly positive global minimum at a finite
positive wavenumber `kStar > 0`, while `k = 0` is not a global minimizer. -/
theorem exists_pos_minimizer_four_one_one :
    (∃ kStar > 0, 0 < capillaryGravityPhaseSpeedSq 4 1 1 kStar ∧
      ∀ k : ℝ, capillaryGravityPhaseSpeedSq 4 1 1 kStar ≤ capillaryGravityPhaseSpeedSq 4 1 1 k) ∧
    ¬ ∀ k : ℝ, capillaryGravityPhaseSpeedSq 4 1 1 0 ≤ capillaryGravityPhaseSpeedSq 4 1 1 k := by
  refine ⟨exists_pos_isMinOn_univ_capillaryGravityPhaseSpeedSq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun hmin ↦ ?_⟩
  exact minimizer_ne_zero_of_sigma_lt (by norm_num) (by norm_num) hmin rfl

/-- Concrete supercritical Bond witness (`g = 4`, `d = 1`, `σ = 2`, so `4 / 3 ≤ 2 = σ`):
`kStar = 0` is the unique global minimizer of `capillaryGravityPhaseSpeedSq 4 1 2` on `ℝ`. -/
theorem minimizer_four_one_two_iff_eq_zero (kStar : ℝ) :
    (∀ k : ℝ, capillaryGravityPhaseSpeedSq 4 1 2 kStar ≤ capillaryGravityPhaseSpeedSq 4 1 2 k) ↔
      kStar = 0 :=
  minimizer_eq_zero_iff_of_le_sigma (by norm_num) (by norm_num) (by norm_num)

/-- Concrete pure-gravity witness (`g = 4`, `d = 1`, `σ = 0`):
`capillaryGravityPhaseSpeedSq 4 1 0` is strictly positive everywhere yet admits no global
minimizer on `ℝ`. -/
theorem not_exists_minimizer_four_one_zero :
    (∀ k : ℝ, 0 < capillaryGravityPhaseSpeedSq 4 1 0 k) ∧
      ¬ ∃ kStar : ℝ, ∀ k : ℝ,
        capillaryGravityPhaseSpeedSq 4 1 0 kStar ≤ capillaryGravityPhaseSpeedSq 4 1 0 k :=
  ⟨capillaryGravityPhaseSpeedSq_pos (by norm_num) (by norm_num) (by norm_num),
    not_exists_minimizer_capillaryGravityPhaseSpeedSq_zero_sigma (by norm_num) (by norm_num)⟩

end WaterWave

end
