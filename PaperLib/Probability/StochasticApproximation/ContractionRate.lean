module

public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Contraction-Product Rates, Product-Damping Summability, and Crossing Convergence

Quantitative convergence-rate bounds for scalar contraction-product recurrences (Leluc–Portier
2023, Lemma 3), summability of polynomial weights against subharmonic exponential damping products,
step-weighted summability with one-sided step-Lipschitz crossing convergence, and concrete
attainment and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic`,
  `ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic_npow`,
  `ProbabilityTheory.exists_le_mul_rpow_of_contraction_subharmonic`: subharmonic (`0 < a < 1`,
  `m * μ > 0`) `limsup` rate `(m * μ)⁻¹ * limsup ε` and `O(ν_k^q)` bounds.
* `ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic`,
  `ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic_npow`,
  `ProbabilityTheory.exists_le_mul_rpow_of_contraction_harmonic`: harmonic (`a = 1`,
  `q < m * μ * ν₀`) `limsup` rate `ν₀ * (m * μ * ν₀ - q)⁻¹ * limsup ε` and `O(ν_k^q)` bounds.
* `ProbabilityTheory.summable_poly_mul_prod_one_sub`: summability of
  `(Δ₀ / (k + 1) ^ a₁) * ∏ j ∈ Finset.Icc 1 k, (1 - ν₀ / (j + 1) ^ a₂)` for `ν₀ > 0`, `0 < a₂ < 1`.
* `ProbabilityTheory.tendsto_zero_of_summable_mul_of_step_lip`,
  `ProbabilityTheory.tendsto_zero_of_summable_mul_of_abs_step_lip`: convergence `u_k → 0` from
  `¬ Summable Δ`, `Summable (Δ * u)`, and one- or two-sided step-Lipschitz control.
* `ProbabilityTheory.exists_tendsto_div_rpow_contraction_subharmonic`,
  `ProbabilityTheory.exists_tendsto_div_rpow_contraction_harmonic`,
  `ProbabilityTheory.exists_tendsto_div_polyStepSize_subharmonic_one`,
  `ProbabilityTheory.exists_tendsto_div_polyStepSize_harmonic_two`,
  `ProbabilityTheory.exists_tendsto_atTop_div_polyStepSize_harmonic_critical`,
  `ProbabilityTheory.exists_not_tendsto_zero_of_summable_mul_without_step_lip`: attainment and
  sharpness witnesses.

## References

* Haoxuan Wang, Yuchen Fang, Sen Na, *TR-SSQP: A Trust-Region Method for Constrained Stochastic
  Optimization under Heavy-Tailed Noise*, arXiv:2609.30732 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### Polynomial contraction-product limsup rates -/

section ContractionRate

private lemma tendsto_polyStepSize_nhdsGT_zero {c γ p : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ polyStepSize c γ p (k + 1)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨?_, Eventually.of_forall fun k ↦ polyStepSize_pos hc hγ (k + 1)⟩
  have htop : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + γ) atTop atTop :=
    tendsto_atTop_add_const_right atTop γ
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hmul : Tendsto (fun k : ℕ ↦ c * (((k + 1 : ℕ) : ℝ) + γ) ^ (-p)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hp).comp htop).const_mul c
  refine hmul.congr fun k ↦ ?_
  rw [polyStepSize_apply, Real.rpow_neg (by positivity), div_eq_mul_inv]

private lemma tendsto_polyStepSize_zero {c γ p : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (polyStepSize c γ p) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp
    ((tendsto_polyStepSize_nhdsGT_zero hc hγ hp).mono_right nhdsWithin_le_nhds)

private lemma tendsto_one_add_inv_shift_nhdsGT_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop)

private lemma hasDerivAt_one_add_rpow (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  convert hadd.rpow_const (p := p) (Or.inl (by norm_num)) using 1
  simp

private lemma hasDerivAt_one_sub_mul_rpow (μ m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - μ * t) ^ m) (-(m * μ)) 0 := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - μ * t) (-μ) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ μ * t) (μ * 1) 0 := (hasDerivAt_id 0).const_mul μ
    simpa only [mul_one] using hmul.const_sub 1
  convert hsub.rpow_const (p := m) (Or.inl (by norm_num)) using 1
  simp [mul_comm]

private lemma polyStepSize_div_succ {ν₀ γ a : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (k : ℕ) :
    polyStepSize ν₀ γ a k / polyStepSize ν₀ γ a (k + 1) = (1 + ((k : ℝ) + γ)⁻¹) ^ a := by
  have hk_pos : 0 < (k : ℝ) + γ := by positivity
  have hsplit : ((k + 1 : ℕ) : ℝ) + γ = ((k : ℝ) + γ) * (1 + ((k : ℝ) + γ)⁻¹) := by
    push_cast
    field_simp [hk_pos.ne']
    ring
  rw [polyStepSize_apply, polyStepSize_apply, hsplit, Real.mul_rpow hk_pos.le (by positivity)]
  field_simp [hν₀.ne', (Real.rpow_pos_of_pos hk_pos a).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ((k : ℝ) + γ)⁻¹) a).ne']

private lemma tendsto_one_sub_ratio_div_polyStepSize
    {ν₀ γ a μ m q σ : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha : 0 < a)
    (hsν : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ)⁻¹ / polyStepSize ν₀ γ a (k + 1)) atTop (𝓝 σ)) :
    Tendsto (fun k : ℕ ↦
      (1 - (polyStepSize ν₀ γ a k / polyStepSize ν₀ γ a (k + 1)) ^ q *
        (1 - μ * polyStepSize ν₀ γ a (k + 1)) ^ m) / polyStepSize ν₀ γ a (k + 1))
      atTop (𝓝 (m * μ - a * q * σ)) := by
  let ν : ℕ → ℝ := polyStepSize ν₀ γ a
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ)⁻¹
  have hν_pos : ∀ k, 0 < ν k := polyStepSize_pos hν₀ hγ
  have hs_pos : ∀ k, 0 < s k := fun k ↦ inv_pos.mpr (by positivity)
  have hν_gt : Tendsto (fun k ↦ ν (k + 1)) atTop (𝓝[>] 0) :=
    tendsto_polyStepSize_nhdsGT_zero hν₀ hγ ha
  have hslope_m : Tendsto (fun k ↦ (1 - (1 - μ * ν (k + 1)) ^ m) / ν (k + 1))
      atTop (𝓝 (m * μ)) := by
    have hneg : Tendsto (fun k ↦ -((ν (k + 1))⁻¹ • ((1 - μ * (0 + ν (k + 1))) ^ m -
        (1 - μ * 0) ^ m))) atTop (𝓝 (-(-(m * μ)))) :=
      ((hasDerivAt_one_sub_mul_rpow μ m).tendsto_slope_zero_right.comp hν_gt).neg
    rw [neg_neg] at hneg
    refine hneg.congr fun k ↦ ?_
    simp only [zero_add, mul_zero, sub_zero, Real.one_rpow, smul_eq_mul]
    field_simp [(hν_pos (k + 1)).ne']
    ring
  have hslope_aq : Tendsto (fun k ↦ ((1 + s k) ^ (a * q) - 1) / s k) atTop (𝓝 (a * q)) := by
    refine ((hasDerivAt_one_add_rpow (a * q)).tendsto_slope_zero_right.comp
      (tendsto_one_add_inv_shift_nhdsGT_zero hγ)).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [zero_add, add_zero, Real.one_rpow, smul_eq_mul, div_eq_inv_mul]
  have hpow_m_one : Tendsto (fun k ↦ (1 - μ * ν (k + 1)) ^ m) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 - μ * t) ^ m) 0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl (by norm_num))
    exact (by simpa only [mul_zero, sub_zero, Real.one_rpow] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ (1 - μ * t) ^ m) (𝓝[>] 0) (𝓝 1)).comp hν_gt
  have hcomb := hslope_m.sub ((hslope_aq.mul hsν).mul hpow_m_one)
  rw [mul_one] at hcomb
  refine hcomb.congr fun k ↦ ?_
  have hratio_q : (ν k / ν (k + 1)) ^ q = (1 + s k) ^ (a * q) := by
    dsimp only [ν, s]
    rw [polyStepSize_div_succ hν₀ hγ k, ← Real.rpow_mul (by positivity)]
  rw [hratio_q]
  dsimp only [ν, s]
  field_simp [(hν_pos (k + 1)).ne', (hs_pos k).ne']
  ring

private lemma tendsto_inv_div_polyStepSize_subharmonic
    {ν₀ γ a : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₁ : a < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ)⁻¹ / polyStepSize ν₀ γ a (k + 1)) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ)⁻¹
  have h1s_one : Tendsto (fun k ↦ (1 + s k) ^ a) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ a) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    exact (by simpa only [add_zero, Real.one_rpow] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ (1 + t) ^ a) (𝓝[>] 0) (𝓝 1)).comp
      (tendsto_one_add_inv_shift_nhdsGT_zero hγ)
  have hrpow_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (-(1 - a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr ha₁)).comp
      (tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop)
  have hprod := (h1s_one.const_mul ν₀⁻¹).mul hrpow_zero
  rw [mul_zero] at hprod
  refine hprod.congr fun k ↦ ?_
  have hk_pos : 0 < (k : ℝ) + γ := by positivity
  have hsplit : ((k + 1 : ℕ) : ℝ) + γ = ((k : ℝ) + γ) * (1 + s k) := by
    dsimp only [s]
    push_cast
    field_simp [hk_pos.ne']
    ring
  rw [polyStepSize_apply, hsplit, Real.mul_rpow hk_pos.le (by positivity),
    show -(1 - a) = a - 1 by ring, Real.rpow_sub hk_pos, Real.rpow_one]
  dsimp only [s]
  field_simp [hν₀.ne', hk_pos.ne', (Real.rpow_pos_of_pos hk_pos a).ne']

private lemma tendsto_inv_div_polyStepSize_harmonic
    {ν₀ γ : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ)⁻¹ / polyStepSize ν₀ γ 1 (k + 1)) atTop (𝓝 ν₀⁻¹) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ)⁻¹
  have h1s_one : Tendsto (fun k ↦ ν₀⁻¹ * (1 + s k)) atTop (𝓝 (ν₀⁻¹ * (1 + 0))) :=
    (tendsto_const_nhds.add
      ((tendsto_one_add_inv_shift_nhdsGT_zero hγ).mono_right nhdsWithin_le_nhds)).const_mul ν₀⁻¹
  rw [add_zero, mul_one] at h1s_one
  refine h1s_one.congr fun k ↦ ?_
  have hk_pos : 0 < (k : ℝ) + γ := by positivity
  rw [polyStepSize_apply, Real.rpow_one]
  dsimp only [s]
  push_cast
  field_simp [hν₀.ne', hk_pos.ne']
  ring

private lemma tendsto_zero_of_one_sub_mul_eventually
    {w ν : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hν_pos : ∀ k, 0 < ν k)
    (hν_zero : Tendsto ν atTop (𝓝 0)) (hν_ns : ¬ Summable ν) {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ᶠ k in atTop, δ * ν (k + 1) ≤ 1 → w (k + 1) ≤ (1 - δ * ν (k + 1)) * w k) :
    Tendsto w atTop (𝓝 0) := by
  have hν_shift_ns : ¬ Summable (fun k ↦ ν (k + 1)) := mt (summable_nat_add_iff 1).mp hν_ns
  have hev_ν : ∀ᶠ k in atTop, δ * ν (k + 1) ≤ 1 := by
    have hmul : Tendsto (fun k ↦ δ * ν (k + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (hν_zero.comp (tendsto_add_atTop_nat 1)).const_mul δ
    exact (hmul.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hδν_ns : ¬ Summable (fun k ↦ δ * ν (k + 1)) := fun hs ↦
    hν_shift_ns ((hs.mul_left δ⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hδ.ne' (ν (k + 1)))
  refine tendsto_zero_of_contraction_perturbation hw
    (fun k ↦ mul_nonneg hδ.le (hν_pos (k + 1)).le) (fun _ ↦ le_rfl)
    hδν_ns hev_ν tendsto_const_nhds summable_zero ?_
  filter_upwards [hev_ν, hrec] with k hkν hkrec
  linarith [hkrec hkν]

private lemma tendsto_one_div_nat_add_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)

private lemma limsup_le_of_contraction_rate
    {B r ν ε : ℕ → ℝ} {κ : ℝ}
    (hB : ∀ k, 0 ≤ B k) (hν_pos : ∀ k, 0 < ν k) (hν_zero : Tendsto ν atTop (𝓝 0))
    (hν_ns : ¬ Summable ν) (hκ : 0 < κ)
    (hr : Tendsto (fun k ↦ (1 - r k) / ν (k + 1)) atTop (𝓝 κ))
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop, B (k + 1) ≤ r k * B k + ν (k + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop B ∧ limsup B atTop ≤ κ⁻¹ * limsup ε atTop := by
  let E₀ : ℝ := limsup ε atTop
  have hE₀_nn : 0 ≤ E₀ := le_limsup_of_frequently_le (Eventually.of_forall hε_nn).frequently hε_bdd
  have hstep_bound : ∀ {δ E : ℝ}, 0 < δ → δ < κ → E₀ < E →
      ∀ η > 0, ∀ᶠ n in atTop, B n ≤ E / δ + η := by
    intro δ E hδ_pos hδ_lt hE_gt η hη
    have hev_r : ∀ᶠ k in atTop, δ < (1 - r k) / ν (k + 1) := hr.eventually (lt_mem_nhds hδ_lt)
    have hev_ε : ∀ᶠ k in atTop, ε (k + 1) ≤ E :=
      ((tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hE_gt hε_bdd)).mono
        fun _ h ↦ h.le
    let w : ℕ → ℝ := fun k ↦ max (B k - E / δ) 0
    have hw_zero : Tendsto w atTop (𝓝 0) := by
      refine tendsto_zero_of_one_sub_mul_eventually
        (fun _ ↦ le_max_right _ _) hν_pos hν_zero hν_ns hδ_pos ?_
      filter_upwards [hev_r, hev_ε, hrec] with k hkr hkε hkrec hkν
      have hrk : r k ≤ 1 - δ * ν (k + 1) := by linarith [(lt_div_iff₀ (hν_pos (k + 1))).mp hkr]
      have h1_nn : 0 ≤ 1 - δ * ν (k + 1) := sub_nonneg.mpr hkν
      have hstep_B : B (k + 1) ≤ (1 - δ * ν (k + 1)) * B k + (δ * ν (k + 1)) * (E / δ) := by
        have h1 := mul_le_mul_of_nonneg_right hrk (hB k)
        have h2 := mul_le_mul_of_nonneg_left hkε (hν_pos (k + 1)).le
        have h3 : ν (k + 1) * E = (δ * ν (k + 1)) * (E / δ) := by field_simp [hδ_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_max_left (B k - E / δ) 0) h1_nn
      exact max_le (by linarith [show (1 - δ * ν (k + 1)) * (B k - E / δ) =
        (1 - δ * ν (k + 1)) * B k + (δ * ν (k + 1)) * (E / δ) - E / δ by ring])
        (mul_nonneg h1_nn (le_max_right _ _))
    filter_upwards [hw_zero.eventually (gt_mem_nhds hη)] with n hn
    linarith [le_max_left (B n - E / δ) 0]
  have hB_bdd : IsBoundedUnder (· ≤ ·) atTop B :=
    isBoundedUnder_of_eventually_le (a := (E₀ + 1) / (κ / 2) + 1)
      (hstep_bound (half_pos hκ) (half_lt_self hκ) (lt_add_one E₀) 1 zero_lt_one)
  have hB_cobdd : IsCoboundedUnder (· ≤ ·) atTop B :=
    (isBoundedUnder_of ⟨0, fun k ↦ hB k⟩).isCoboundedUnder_le
  have h_inv_le : ∀ δ : ℝ, 0 < δ → δ < κ → limsup B atTop ≤ δ⁻¹ * E₀ := fun δ hδ_pos hδ_lt ↦ by
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    refine (limsup_le_of_le hB_cobdd (hstep_bound hδ_pos hδ_lt
      (lt_add_of_pos_right E₀ (by positivity : 0 < δ * (ε' / 2)))
      (ε' / 2) (half_pos hε'))).trans (le_of_eq ?_)
    field_simp [hδ_pos.ne']; ring
  refine ⟨hB_bdd, ?_⟩
  let δ : ℕ → ℝ := fun n ↦ κ * (1 - 1 / ((n : ℝ) + 2))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ mul_pos hκ (by
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith)
  have hδ_lim : Tendsto δ atTop (𝓝 κ) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add_zero 2)).const_mul κ
  exact ge_of_tendsto ((hδ_lim.inv₀ hκ.ne').mul_const E₀) (Eventually.of_forall fun n ↦
    h_inv_le (δ n) (hδ_pos n) (by nlinarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]))

private lemma eventually_gt_of_contraction_rate_lower
    {B r ν : ℕ → ℝ} {κ E₀ c : ℝ}
    (hν_pos : ∀ k, 0 < ν k) (hν_zero : Tendsto ν atTop (𝓝 0)) (hν_ns : ¬ Summable ν)
    (hκ : 0 < κ) (hr : Tendsto (fun k ↦ (1 - r k) / ν (k + 1)) atTop (𝓝 κ))
    (hE₀ : 0 ≤ E₀) (hrec : ∀ᶠ k in atTop, r k * B k + ν (k + 1) * E₀ ≤ B (k + 1))
    (hB_nn : ∀ k, 0 ≤ B k) (hc : c < κ⁻¹ * E₀) :
    ∀ᶠ k in atTop, c < B k := by
  rcases lt_or_ge c 0 with hc_neg | _
  · exact Eventually.of_forall fun k ↦ hc_neg.trans_le (hB_nn k)
  have hE₀_pos : 0 < E₀ := by
    by_contra hle
    have hE0 : E₀ = 0 := le_antisymm (not_lt.mp hle) hE₀
    rw [hE0, mul_zero] at hc; linarith
  let δseq : ℕ → ℝ := fun n ↦ κ * (1 + 1 / ((n : ℝ) + 1))
  have hδ_lim : Tendsto (fun n ↦ (δseq n)⁻¹ * E₀) atTop (𝓝 (κ⁻¹ * E₀)) := by
    have hδ : Tendsto δseq atTop (𝓝 κ) := by
      simpa only [add_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_nat_add_zero 1)).const_mul κ
    exact (hδ.inv₀ hκ.ne').mul_const E₀
  obtain ⟨n₀, hn₀⟩ := (hδ_lim.eventually (lt_mem_nhds hc)).exists
  let δ : ℝ := δseq n₀
  have hδ_gt : κ < δ := by
    dsimp only [δ, δseq]; nlinarith [show 0 < 1 / ((n₀ : ℝ) + 1) by positivity]
  have hδ_pos : 0 < δ := hκ.trans hδ_gt
  have hev_r : ∀ᶠ k in atTop, (1 - r k) / ν (k + 1) < δ := hr.eventually (gt_mem_nhds hδ_gt)
  let w : ℕ → ℝ := fun k ↦ max (δ⁻¹ * E₀ - B k) 0
  have hw_zero : Tendsto w atTop (𝓝 0) := by
    refine tendsto_zero_of_one_sub_mul_eventually
      (fun _ ↦ le_max_right _ _) hν_pos hν_zero hν_ns hδ_pos ?_
    filter_upwards [hev_r, hrec] with k hkr hkrec hkν
    have hrk : 1 - δ * ν (k + 1) ≤ r k := by linarith [(div_lt_iff₀ (hν_pos (k + 1))).mp hkr]
    have h1_nn : 0 ≤ 1 - δ * ν (k + 1) := sub_nonneg.mpr hkν
    have hstep_B : (1 - δ * ν (k + 1)) * B k + (δ * ν (k + 1)) * (δ⁻¹ * E₀) ≤ B (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hrk (hB_nn k)
      have h2 : (δ * ν (k + 1)) * (δ⁻¹ * E₀) = ν (k + 1) * E₀ := by field_simp [hδ_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_max_left (δ⁻¹ * E₀ - B k) 0) h1_nn
    exact max_le (by linarith [show (1 - δ * ν (k + 1)) * (δ⁻¹ * E₀ - B k) =
      δ⁻¹ * E₀ - ((1 - δ * ν (k + 1)) * B k + (δ * ν (k + 1)) * (δ⁻¹ * E₀)) by ring])
      (mul_nonneg h1_nn (le_max_right _ _))
  filter_upwards [hw_zero.eventually (gt_mem_nhds (sub_pos.mpr hn₀))] with k hk
  linarith [le_max_left (δ⁻¹ * E₀ - B k) 0]

private lemma contraction_rhs_div_eq {ν : ℕ → ℝ} (hν_pos : ∀ k, 0 < ν k)
    (A ε : ℕ → ℝ) (μ m q : ℝ) (k : ℕ) :
    ((1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) / ν (k + 1) ^ q =
      ((ν k / ν (k + 1)) ^ q * (1 - μ * ν (k + 1)) ^ m) * (A k / ν k ^ q) +
        ν (k + 1) * ε (k + 1) := by
  have hνk := hν_pos k
  have hνk1 := hν_pos (k + 1)
  rw [add_div, Real.div_rpow hνk.le hνk1.le, Real.rpow_add hνk1, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hνk q).ne', (Real.rpow_pos_of_pos hνk1 q).ne']

private lemma contraction_rate_ratio_ineq {ν A ε : ℕ → ℝ} {μ m q : ℝ} (hν_pos : ∀ k, 0 < ν k)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    ∀ᶠ k in atTop,
      A (k + 1) / ν (k + 1) ^ q ≤
        ((ν k / ν (k + 1)) ^ q * (1 - μ * ν (k + 1)) ^ m) * (A k / ν k ^ q) +
          ν (k + 1) * ε (k + 1) := by
  filter_upwards [hrec] with k hk
  have hνk1q : 0 < ν (k + 1) ^ q := Real.rpow_pos_of_pos (hν_pos (k + 1)) q
  exact (div_le_div_of_nonneg_right hk hνk1q.le).trans_eq
    (contraction_rhs_div_eq hν_pos A ε μ m q k)

private lemma contraction_rate_ratio_eq {ν A ε : ℕ → ℝ} {μ m q : ℝ} (hν_pos : ∀ k, 0 < ν k)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) = (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    ∀ᶠ k in atTop,
      A (k + 1) / ν (k + 1) ^ q =
        ((ν k / ν (k + 1)) ^ q * (1 - μ * ν (k + 1)) ^ m) * (A k / ν k ^ q) +
          ν (k + 1) * ε (k + 1) := by
  filter_upwards [hrec] with k hk
  rw [hk, contraction_rhs_div_eq hν_pos A ε μ m q k]

private lemma exists_le_mul_rpow_of_isBoundedUnder_div
    {ν A : ℕ → ℝ} {q : ℝ} (hν_pos : ∀ k, 0 < ν k)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q)) :
    ∃ C ≥ 0, ∀ k, A k ≤ C * ν k ^ q := by
  obtain ⟨M, hM⟩ := hbdd
  rw [eventually_map, eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  let S : Finset ℝ := (Finset.range N).image (fun k ↦ A k / ν k ^ q) ∪ {max M 0}
  have hM_mem : max M 0 ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let C : ℝ := S.max' ⟨max M 0, hM_mem⟩
  have hMC : max M 0 ≤ C := Finset.le_max' S _ hM_mem
  refine ⟨C, (le_max_right M 0).trans hMC, fun k ↦ ?_⟩
  refine (div_le_iff₀ (Real.rpow_pos_of_pos (hν_pos k) q)).mp ?_
  by_cases hk : k < N
  · exact Finset.le_max' S (A k / ν k ^ q)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
  · exact (hN k (Nat.le_of_not_lt hk)).trans ((le_max_left M 0).trans hMC)

/-- **Leluc–Portier subharmonic contraction-product `limsup` rate**: for a subharmonic polynomial
schedule `ν k = polyStepSize ν₀ γ a k` with `0 < ν₀`, `0 < γ`, `0 < a < 1`, `q : ℝ`, and
nonnegative sequences `A, ε` with `ε` bounded above satisfying
`A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)` eventually
(`μ > 0`, `m > 0`), the ratio `A k / ν k ^ q` is bounded above and satisfies
`limsup (fun k ↦ A k / ν k ^ q) atTop ≤ (m * μ)⁻¹ * limsup ε atTop`. -/
theorem limsup_div_rpow_le_of_contraction_subharmonic
    {ν A ε : ℕ → ℝ} {ν₀ γ a μ m q : ℝ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hμ : 0 < μ) (hm : 0 < m)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ a k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ (m * μ)⁻¹ * limsup ε atTop := by
  have hν_eq : ν = polyStepSize ν₀ γ a := funext hν
  subst hν_eq
  have hν_pos : ∀ k, 0 < polyStepSize ν₀ γ a k := polyStepSize_pos hν₀ hγ
  have hν_ns : ¬ Summable (polyStepSize ν₀ γ a) := by
    rw [summable_polyStepSize_iff hν₀ hγ]
    linarith
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize hν₀ hγ ha₀ (μ := μ) (m := m) (q := q)
    (tendsto_inv_div_polyStepSize_subharmonic hν₀ hγ ha₁)
  rw [mul_zero, sub_zero] at hr_lim
  exact limsup_le_of_contraction_rate
    (fun k ↦ div_nonneg (hA k) (Real.rpow_nonneg (hν_pos k).le q))
    hν_pos (tendsto_polyStepSize_zero hν₀ hγ ha₀) hν_ns (mul_pos hm hμ) hr_lim hε_nn hε_bdd
    (contraction_rate_ratio_ineq hν_pos hrec)

/-- **Natural-exponent subharmonic contraction-product `limsup` rate**: specialization of
`ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic` to a positive natural exponent
`m : ℕ` (`0 < m`). -/
theorem limsup_div_rpow_le_of_contraction_subharmonic_npow
    {ν A ε : ℕ → ℝ} {ν₀ γ a μ q : ℝ} {m : ℕ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hμ : 0 < μ) (hm : 0 < m)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ a k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ ((m : ℝ) * μ)⁻¹ * limsup ε atTop := by
  refine limsup_div_rpow_le_of_contraction_subharmonic hν₀ hγ ha₀ ha₁ hμ
    (Nat.cast_pos.mpr hm) hν hA hε_nn hε_bdd ?_
  filter_upwards [hrec] with k hk
  simpa only [Real.rpow_natCast] using hk

/-- **Subharmonic contraction-product big-$O$ bound**: under the hypotheses of
`ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic`, there exists `C ≥ 0` such that
`A k ≤ C * ν k ^ q` for all `k : ℕ`. -/
theorem exists_le_mul_rpow_of_contraction_subharmonic
    {ν A ε : ℕ → ℝ} {ν₀ γ a μ m q : ℝ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hμ : 0 < μ) (hm : 0 < m)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ a k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    ∃ C ≥ 0, ∀ k, A k ≤ C * ν k ^ q :=
  exists_le_mul_rpow_of_isBoundedUnder_div
    (fun k ↦ by rw [hν k]; exact polyStepSize_pos hν₀ hγ k)
    (limsup_div_rpow_le_of_contraction_subharmonic hν₀ hγ ha₀ ha₁ hμ hm hν hA hε_nn hε_bdd
      hrec).1

/-- **Leluc–Portier harmonic contraction-product `limsup` rate**: for a harmonic schedule
`ν k = polyStepSize ν₀ γ 1 k` with `0 < ν₀`, `0 < γ`, and subcritical exponent `q < m * μ * ν₀`,
if nonnegative `A, ε` with `ε` bounded above satisfy
`A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)` eventually, then
`A k / ν k ^ q` is bounded above and satisfies
`limsup (fun k ↦ A k / ν k ^ q) atTop ≤ ν₀ * (m * μ * ν₀ - q)⁻¹ * limsup ε atTop`. -/
theorem limsup_div_rpow_le_of_contraction_harmonic
    {ν A ε : ℕ → ℝ} {ν₀ γ μ m q : ℝ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (hgap : q < m * μ * ν₀)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ 1 k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ ν₀ * (m * μ * ν₀ - q)⁻¹ * limsup ε atTop := by
  have hν_eq : ν = polyStepSize ν₀ γ 1 := funext hν
  subst hν_eq
  have hν_pos : ∀ k, 0 < polyStepSize ν₀ γ 1 k := polyStepSize_pos hν₀ hγ
  have hν_ns : ¬ Summable (polyStepSize ν₀ γ 1) := by
    rw [summable_polyStepSize_iff hν₀ hγ]
    exact lt_irrefl 1
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize hν₀ hγ one_pos (μ := μ) (m := m) (q := q)
    (tendsto_inv_div_polyStepSize_harmonic hν₀ hγ)
  have hκ_eq : m * μ - 1 * q * ν₀⁻¹ = (m * μ * ν₀ - q) / ν₀ := by field_simp [hν₀.ne']
  rw [hκ_eq] at hr_lim
  have hres := limsup_le_of_contraction_rate
    (fun k ↦ div_nonneg (hA k) (Real.rpow_nonneg (hν_pos k).le q))
    hν_pos (tendsto_polyStepSize_zero hν₀ hγ one_pos) hν_ns (div_pos (sub_pos.mpr hgap) hν₀)
    hr_lim hε_nn hε_bdd (contraction_rate_ratio_ineq hν_pos hrec)
  have hinv_eq : ((m * μ * ν₀ - q) / ν₀)⁻¹ = ν₀ * (m * μ * ν₀ - q)⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  rwa [← hinv_eq]

/-- **Natural-exponent harmonic contraction-product `limsup` rate**: specialization of
`ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic` to a natural exponent `m : ℕ`
satisfying `q < (m : ℝ) * μ * ν₀`. -/
theorem limsup_div_rpow_le_of_contraction_harmonic_npow
    {ν A ε : ℕ → ℝ} {ν₀ γ μ q : ℝ} {m : ℕ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (hgap : q < (m : ℝ) * μ * ν₀)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ 1 k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ ν₀ * ((m : ℝ) * μ * ν₀ - q)⁻¹ * limsup ε atTop := by
  refine limsup_div_rpow_le_of_contraction_harmonic hν₀ hγ hgap hν hA hε_nn hε_bdd ?_
  filter_upwards [hrec] with k hk
  simpa only [Real.rpow_natCast] using hk

/-- **Harmonic contraction-product big-$O$ bound**: under the hypotheses of
`ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic`, there exists `C ≥ 0` such that
`A k ≤ C * ν k ^ q` for all `k : ℕ`. -/
theorem exists_le_mul_rpow_of_contraction_harmonic
    {ν A ε : ℕ → ℝ} {ν₀ γ μ m q : ℝ}
    (hν₀ : 0 < ν₀) (hγ : 0 < γ) (hgap : q < m * μ * ν₀)
    (hν : ∀ k, ν k = polyStepSize ν₀ γ 1 k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) ≤ (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    ∃ C ≥ 0, ∀ k, A k ≤ C * ν k ^ q :=
  exists_le_mul_rpow_of_isBoundedUnder_div
    (fun k ↦ by rw [hν k]; exact polyStepSize_pos hν₀ hγ k)
    (limsup_div_rpow_le_of_contraction_harmonic hν₀ hγ hgap hν hA hε_nn hε_bdd hrec).1

end ContractionRate

/-! ### Exponential product damping summability -/

section ProductDampingSummability

/-- **Exponential product damping summability**: for any `Δ₀, a₁ : ℝ`, `ν₀ > 0`, and `0 < a₂ < 1`,
the polynomial-weighted damping product
`(Δ₀ / (k + 1) ^ a₁) * ∏ j ∈ Finset.Icc 1 k, (1 - ν₀ / (j + 1) ^ a₂)` is summable over `k : ℕ`. -/
theorem summable_poly_mul_prod_one_sub
    (Δ₀ : ℝ) {ν₀ : ℝ} (hν₀ : 0 < ν₀) (a₁ : ℝ) {a₂ : ℝ} (ha₂₀ : 0 < a₂) (ha₂₁ : a₂ < 1) :
    Summable (fun k : ℕ ↦
      (Δ₀ / ((k : ℝ) + 1) ^ a₁) *
        ∏ j ∈ Finset.Icc 1 k, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂)) := by
  let a : ℕ → ℝ := polyStepSize 1 1 a₂
  have ha_zero : Tendsto (fun j ↦ ν₀ * a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_polyStepSize_zero one_pos one_pos ha₂₀).const_mul ν₀
  obtain ⟨J₀, hJ₀⟩ := (ha_zero.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let J : ℕ := max J₀ 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hνa_le : ∀ j ≥ J, ν₀ * a j ≤ 1 := fun j hj ↦ (hJ₀ j ((le_max_left _ _).trans hj)).le
  let C₀ : ℝ := |Δ₀| * |∏ j ∈ Finset.Ico 1 J, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂)| *
    Real.exp (ν₀ * stepClock a J)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hdom_summable : Summable (fun k : ℕ ↦ C₀ * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h2 : Summable (polyStepSize 1 1 2) := (summable_polyStepSize_iff one_pos one_pos).mpr
      (by norm_num)
    refine (h2.mul_left C₀).congr fun k ↦ ?_
    rw [polyStepSize_apply, Real.rpow_neg (by positivity), one_div]
  refine Summable.of_norm_bounded_eventually_nat hdom_summable ?_
  have hp_pos : 0 < 1 - a₂ := sub_pos.mpr ha₂₁
  have htop_rpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - a₂)) atTop atTop :=
    (tendsto_rpow_atTop hp_pos).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hexp_decay :
      Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (1 - a₂)) ^ ((2 - a₁) / (1 - a₂)) *
        Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 - a₁) / (1 - a₂)) ν₀ hν₀).comp htop_rpow
  filter_upwards [eventually_ge_atTop J, hexp_decay.eventually (gt_mem_nhds zero_lt_one)]
    with k hkJ hk_exp
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hprod_split :
      ∏ j ∈ Finset.Icc 1 k, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂) =
        (∏ j ∈ Finset.Ico 1 J, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂)) *
          ∏ j ∈ Finset.Ico J (k + 1), (1 - ν₀ * a j) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.prod_Ico_consecutive (fun j : ℕ ↦ 1 - ν₀ / ((j : ℝ) + 1) ^ a₂) hJ1
        (hkJ.trans (Nat.le_add_right k 1))]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [a]; rw [polyStepSize_apply, mul_one_div]
  have htail_nn : 0 ≤ ∏ j ∈ Finset.Ico J (k + 1), (1 - ν₀ * a j) :=
    prod_one_sub_mul_nonneg fun j hj ↦ hνa_le j (Finset.mem_Ico.mp hj).1
  have hclock_ge : ((k : ℝ) + 1) ^ (1 - a₂) ≤ stepClock a (k + 1) := by
    have hsum_ge : ∑ _j ∈ Finset.range (k + 1), ((k : ℝ) + 1) ^ (-a₂) ≤
        ∑ j ∈ Finset.range (k + 1), a j := Finset.sum_le_sum fun j hj ↦ by
      have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        linarith [show (j : ℝ) ≤ k by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      have hj_pos : 0 < (j : ℝ) + 1 := by positivity
      dsimp only [a]; rw [polyStepSize_apply, one_div, ← Real.rpow_neg hj_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hj_pos hj_le (neg_nonpos.mpr ha₂₀.le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ← stepClock_def, show ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-a₂) = ((k : ℝ) + 1) ^ (1 - a₂) by
        rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_one]] at hsum_ge
    exact hsum_ge
  have htail_le : ∏ j ∈ Finset.Ico J (k + 1), (1 - ν₀ * a j) ≤
      Real.exp (ν₀ * stepClock a J) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂)) := by
    refine (prod_one_sub_mul_le_exp_neg_stepClock_sub (hkJ.trans (Nat.le_succ k))
      fun j hj ↦ hνa_le j (Finset.mem_Ico.mp hj).1).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hν₀])
  have hpoly_le : ((k : ℝ) + 1) ^ (-a₁) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂)) ≤
      ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    have hcomb : (((k : ℝ) + 1) ^ (1 - a₂)) ^ ((2 - a₁) / (1 - a₂)) =
        ((k : ℝ) + 1) ^ (2 - a₁) := by
      rw [← Real.rpow_mul hk_pos.le]; congr 1; field_simp [hp_pos.ne']
    rw [hcomb] at hk_exp
    have hmul := mul_le_mul_of_nonneg_left hk_exp.le (Real.rpow_nonneg hk_pos.le (-2 : ℝ))
    have hlhs : ((k : ℝ) + 1) ^ (-2 : ℝ) *
        (((k : ℝ) + 1) ^ (2 - a₁) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂))) =
        ((k : ℝ) + 1) ^ (-a₁) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂)) := by
      rw [← mul_assoc, ← Real.rpow_add hk_pos]; congr 2; ring
    linarith [show ((k : ℝ) + 1) ^ (-2 : ℝ) * 1 = ((k : ℝ) + 1) ^ (-2 : ℝ) by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hk_pos a₁),
    hprod_split, abs_mul, abs_of_nonneg htail_nn, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
  calc |Δ₀| * ((k : ℝ) + 1) ^ (-a₁) *
        (|∏ j ∈ Finset.Ico 1 J, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂)| *
          ∏ j ∈ Finset.Ico J (k + 1), (1 - ν₀ * a j))
      ≤ C₀ * (((k : ℝ) + 1) ^ (-a₁) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂))) := by
        have hle : |Δ₀| * ((k : ℝ) + 1) ^ (-a₁) *
            (|∏ j ∈ Finset.Ico 1 J, (1 - ν₀ / ((j : ℝ) + 1) ^ a₂)| *
              (Real.exp (ν₀ * stepClock a J) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂)))) =
            C₀ * (((k : ℝ) + 1) ^ (-a₁) * Real.exp (-ν₀ * ((k : ℝ) + 1) ^ (1 - a₂))) := by
          dsimp only [C₀]; ring
        rw [← hle]; gcongr
    _ ≤ C₀ * ((k : ℝ) + 1) ^ (-2 : ℝ) := by gcongr

end ProductDampingSummability

/-! ### Step-weighted summability and Lipschitz-crossing convergence -/

section StepLipConvergence

private lemma sum_Ico_sub_succ {k m : ℕ} (hkm : k ≤ m) (u : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico k m, (u i - u (i + 1)) = u k - u m := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [Finset.sum_Ico_succ_top hi, ih]
    ring

/-- **Step-weighted summability with one-sided step-Lipschitz crossing convergence**: if
`u, Δ : ℕ → ℝ` satisfy `0 ≤ u k`, `0 ≤ Δ k`, `¬ Summable Δ`, `Summable (fun k ↦ Δ k * u k)`, and
`u k - u (k + 1) ≤ C * Δ k` for some `C ≥ 0` and all `k : ℕ`, then `u k → 0` as `k → ∞`. -/
theorem tendsto_zero_of_summable_mul_of_step_lip
    {u Δ : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hΔ : ∀ k, 0 ≤ Δ k)
    (hΔ_ns : ¬ Summable Δ) (hsum : Summable (fun k ↦ Δ k * u k))
    {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ k, u k - u (k + 1) ≤ C * Δ k) :
    Tendsto u atTop (𝓝 0) := by
  classical
  by_contra hnt
  rw [Metric.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  have hfreq' : ∀ N : ℕ, ∃ k ≥ N, ε ≤ u k := fun N ↦ by
    obtain ⟨k, hkN, hkε⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu k)] at hkε
    exact ⟨k, hkN, hkε⟩
  by_cases hstay : ∃ N₀ : ℕ, ∀ j ≥ N₀, ε / 2 ≤ u j
  · obtain ⟨N₀, hN₀⟩ := hstay
    have hΔ_shift : Summable (fun k ↦ (ε / 2) * Δ (k + N₀)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hΔ (k + N₀)))
        (fun k ↦ ?_) ((summable_nat_add_iff N₀).mpr hsum)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hN₀ (k + N₀) (Nat.le_add_left _ _)) (hΔ (k + N₀))
    apply hΔ_ns
    rw [← summable_nat_add_iff N₀]
    exact (hΔ_shift.mul_left (ε / 2)⁻¹).congr fun k ↦ inv_mul_cancel_left₀ (by positivity) _
  · push Not at hstay
    rcases hC.eq_or_lt with rfl | hC_pos
    · have hmono : Monotone u := monotone_nat_of_le_succ fun k ↦ by
        linarith [show u k - u (k + 1) ≤ 0 by simpa only [zero_mul] using hlip k]
      obtain ⟨k, _, hk⟩ := hfreq' 0; obtain ⟨m, hkm, hm⟩ := hstay k; linarith [hmono hkm]
    · let η : ℝ := ε ^ 2 / (4 * C)
      have hη : 0 < η := by positivity
      obtain ⟨N, hN⟩ :=
        ((tendsto_sum_nat_add (fun k ↦ Δ k * u k)).eventually (gt_mem_nhds hη)).exists
      obtain ⟨k, hkN, hkε⟩ := hfreq' N
      have hne : ∃ m : ℕ, k ≤ m ∧ u m < ε / 2 := hstay k
      let m : ℕ := Nat.find hne
      have hm_spec : k ≤ m ∧ u m < ε / 2 := Nat.find_spec hne
      have hkm : k < m := by
        by_contra hle; have hmeq : m = k := le_antisymm (not_lt.mp hle) hm_spec.1
        rw [hmeq] at hm_spec; linarith [hm_spec.2, hkε]
      have hmin : ∀ i ∈ Finset.Ico k m, ε / 2 ≤ u i := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; by_contra hlt
        exact Nat.find_min hne hi.2 ⟨hi.1, not_le.mp hlt⟩
      have htele : u k - u m ≤ C * ∑ i ∈ Finset.Ico k m, Δ i := by
        rw [← sum_Ico_sub_succ hkm.le u, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hlip i
      have hsumΔ : ε / (2 * C) < ∑ i ∈ Finset.Ico k m, Δ i := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(by linarith [hkε, hm_spec.2] : ε / 2 < u k - u m).trans_le htele]
      have hblock : η < ∑ i ∈ Finset.Ico k m, Δ i * u i := by
        have h1 : η < (ε / 2) * ∑ i ∈ Finset.Ico k m, Δ i := by
          refine (le_of_eq ?_).trans_lt (mul_lt_mul_of_pos_left hsumΔ (half_pos hε))
          dsimp only [η]; ring
        refine h1.trans_le (by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmin i hi) (hΔ i))
      have htail_ge : ∑ i ∈ Finset.Ico k m, Δ i * u i ≤ ∑' i, Δ (i + N) * u (i + N) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico hkN (Nat.le_succ m)) fun i _ _ ↦ mul_nonneg (hΔ i) (hu i)
        have h2 : ∑ i ∈ Finset.Ico N (m + 1), Δ i * u i =
            ∑ j ∈ Finset.range (m + 1 - N), Δ (j + N) * u (j + N) := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
        have h3 := ((summable_nat_add_iff N).mpr hsum).sum_le_tsum (Finset.range (m + 1 - N))
          fun j _ ↦ mul_nonneg (hΔ (j + N)) (hu (j + N))
        exact h1.trans (h2.symm ▸ h3)
      linarith

/-- **Step-weighted summability with symmetric step-Lipschitz crossing convergence**: corollary of
`ProbabilityTheory.tendsto_zero_of_summable_mul_of_step_lip` assuming `|u (k + 1) - u k| ≤ C * Δ k`
for all `k : ℕ`. -/
theorem tendsto_zero_of_summable_mul_of_abs_step_lip
    {u Δ : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hΔ : ∀ k, 0 ≤ Δ k)
    (hΔ_ns : ¬ Summable Δ) (hsum : Summable (fun k ↦ Δ k * u k))
    {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ k, |u (k + 1) - u k| ≤ C * Δ k) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_summable_mul_of_step_lip hu hΔ hΔ_ns hsum hC fun k ↦
    ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (hlip k)

end StepLipConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def contractionSeq (ν : ℕ → ℝ) (μ m q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (max (1 - μ * ν (k + 1)) 0) ^ m * contractionSeq ν μ m q k + ν (k + 1) ^ (q + 1)

private lemma contractionSeq_nonneg {ν : ℕ → ℝ} (hν : ∀ k, 0 ≤ ν k) (μ m q : ℝ) (k : ℕ) :
    0 ≤ contractionSeq ν μ m q k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) m) ih)
      (Real.rpow_nonneg (hν (k + 1)) (q + 1))

private lemma contractionSeq_eventually_eq {ν : ℕ → ℝ} (hν_zero : Tendsto ν atTop (𝓝 0))
    (μ m q : ℝ) :
    ∀ᶠ k in atTop,
      contractionSeq ν μ m q (k + 1) =
        (1 - μ * ν (k + 1)) ^ m * contractionSeq ν μ m q k + ν (k + 1) ^ (q + 1) * 1 := by
  have hmul : Tendsto (fun k ↦ μ * ν (k + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hν_zero.comp (tendsto_add_atTop_nat 1)).const_mul μ
  filter_upwards [hmul.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [contractionSeq, max_eq_left (sub_nonneg.mpr hk.le), mul_one]

private lemma tendsto_div_rpow_of_contraction_eq
    {ν A : ℕ → ℝ} {μ m q κ : ℝ}
    (hν_pos : ∀ k, 0 < ν k) (hν_zero : Tendsto ν atTop (𝓝 0)) (hν_ns : ¬ Summable ν)
    (hκ : 0 < κ) (hA_nn : ∀ k, 0 ≤ A k)
    (hr_lim : Tendsto (fun k ↦
      (1 - (ν k / ν (k + 1)) ^ q * (1 - μ * ν (k + 1)) ^ m) / ν (k + 1)) atTop (𝓝 κ))
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) = (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * 1) :
    Tendsto (fun k ↦ A k / ν k ^ q) atTop (𝓝 κ⁻¹) := by
  have hup := limsup_le_of_contraction_rate
    (fun k ↦ div_nonneg (hA_nn k) (Real.rpow_nonneg (hν_pos k).le q))
    hν_pos hν_zero hν_ns hκ hr_lim (fun _ ↦ zero_le_one) isBoundedUnder_const
    (contraction_rate_ratio_ineq (ε := fun _ ↦ (1 : ℝ)) hν_pos (hrec.mono fun _ h ↦ h.le))
  rw [limsup_const, mul_one] at hup
  have hlow_eq := contraction_rate_ratio_eq (ε := fun _ ↦ (1 : ℝ)) hν_pos hrec
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact eventually_gt_of_contraction_rate_lower hν_pos hν_zero hν_ns hκ hr_lim zero_le_one
      (hlow_eq.mono fun _ h ↦ h.ge)
      (fun k ↦ div_nonneg (hA_nn k) (Real.rpow_nonneg (hν_pos k).le q))
      (by simpa only [mul_one] using hc)
  · exact eventually_lt_of_limsup_lt (hup.2.trans_lt hc) hup.1

private lemma exists_contractionSeq_tendsto
    {ν₀ γ a μ m q κ : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hκ : 0 < κ)
    (hr_lim : Tendsto (fun k ↦
      (1 - (polyStepSize ν₀ γ a k / polyStepSize ν₀ γ a (k + 1)) ^ q *
        (1 - μ * polyStepSize ν₀ γ a (k + 1)) ^ m) / polyStepSize ν₀ γ a (k + 1)) atTop (𝓝 κ)) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ᶠ k in atTop,
        A (k + 1) = (1 - μ * polyStepSize ν₀ γ a (k + 1)) ^ m * A k +
          polyStepSize ν₀ γ a (k + 1) ^ (q + 1) * 1) ∧
      Tendsto (fun k ↦ A k / polyStepSize ν₀ γ a k ^ q) atTop (𝓝 κ⁻¹) ∧
      limsup (fun k ↦ A k / polyStepSize ν₀ γ a k ^ q) atTop =
        κ⁻¹ * limsup (fun _ : ℕ ↦ (1 : ℝ)) atTop := by
  let ν : ℕ → ℝ := polyStepSize ν₀ γ a
  let A : ℕ → ℝ := contractionSeq ν μ m q
  have hν_pos : ∀ k, 0 < ν k := polyStepSize_pos hν₀ hγ
  have hν_zero : Tendsto ν atTop (𝓝 0) := tendsto_polyStepSize_zero hν₀ hγ ha₀
  have hν_ns : ¬ Summable ν := by
    rw [show ν = polyStepSize ν₀ γ a from rfl, summable_polyStepSize_iff hν₀ hγ]
    exact not_lt.mpr ha₁
  have hrec := contractionSeq_eventually_eq hν_zero μ m q
  have hB_lim := tendsto_div_rpow_of_contraction_eq hν_pos hν_zero hν_ns hκ
    (contractionSeq_nonneg (fun k ↦ (hν_pos k).le) μ m q) hr_lim hrec
  refine ⟨A, rfl, contractionSeq_nonneg (fun k ↦ (hν_pos k).le) μ m q, hrec, hB_lim, ?_⟩
  rw [hB_lim.limsup_eq, limsup_const, mul_one]

/-- **Exact attainment in the subharmonic contraction-product regime**: for any `ν₀ > 0`, `γ > 0`,
`0 < a < 1`, `μ > 0`, `m > 0`, `q : ℝ`, with `ν = polyStepSize ν₀ γ a`, there exists a nonnegative
sequence `A` with `A 0 = 0` eventually satisfying
`A (k + 1) = (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * 1` such that
`A k / ν k ^ q → (m * μ)⁻¹` and `limsup (fun k ↦ A k / ν k ^ q) atTop = (m * μ)⁻¹ * limsup 1`. -/
theorem exists_tendsto_div_rpow_contraction_subharmonic
    {ν₀ γ a μ m q : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hμ : 0 < μ) (hm : 0 < m) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ᶠ k in atTop,
        A (k + 1) = (1 - μ * polyStepSize ν₀ γ a (k + 1)) ^ m * A k +
          polyStepSize ν₀ γ a (k + 1) ^ (q + 1) * 1) ∧
      Tendsto (fun k ↦ A k / polyStepSize ν₀ γ a k ^ q) atTop (𝓝 (m * μ)⁻¹) ∧
      limsup (fun k ↦ A k / polyStepSize ν₀ γ a k ^ q) atTop =
        (m * μ)⁻¹ * limsup (fun _ : ℕ ↦ (1 : ℝ)) atTop := by
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize hν₀ hγ ha₀ (μ := μ) (m := m) (q := q)
    (tendsto_inv_div_polyStepSize_subharmonic hν₀ hγ ha₁)
  rw [mul_zero, sub_zero] at hr_lim
  exact exists_contractionSeq_tendsto hν₀ hγ ha₀ ha₁.le (mul_pos hm hμ) hr_lim

/-- **Exact attainment in the harmonic contraction-product regime**: for any `ν₀ > 0`, `γ > 0`, and
`q < m * μ * ν₀`, with `ν = polyStepSize ν₀ γ 1`, there exists a nonnegative sequence `A` with
`A 0 = 0` eventually satisfying
`A (k + 1) = (1 - μ * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * 1` such that
`A k / ν k ^ q → ν₀ * (m * μ * ν₀ - q)⁻¹` and
`limsup (fun k ↦ A k / ν k ^ q) atTop = ν₀ * (m * μ * ν₀ - q)⁻¹ * limsup 1`. -/
theorem exists_tendsto_div_rpow_contraction_harmonic
    {ν₀ γ μ m q : ℝ} (hν₀ : 0 < ν₀) (hγ : 0 < γ) (hgap : q < m * μ * ν₀) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ᶠ k in atTop,
        A (k + 1) = (1 - μ * polyStepSize ν₀ γ 1 (k + 1)) ^ m * A k +
          polyStepSize ν₀ γ 1 (k + 1) ^ (q + 1) * 1) ∧
      Tendsto (fun k ↦ A k / polyStepSize ν₀ γ 1 k ^ q) atTop
        (𝓝 (ν₀ * (m * μ * ν₀ - q)⁻¹)) ∧
      limsup (fun k ↦ A k / polyStepSize ν₀ γ 1 k ^ q) atTop =
        ν₀ * (m * μ * ν₀ - q)⁻¹ * limsup (fun _ : ℕ ↦ (1 : ℝ)) atTop := by
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize hν₀ hγ one_pos (μ := μ) (m := m) (q := q)
    (tendsto_inv_div_polyStepSize_harmonic hν₀ hγ)
  have hκ_eq : m * μ - 1 * q * ν₀⁻¹ = (m * μ * ν₀ - q) / ν₀ := by field_simp [hν₀.ne']
  rw [hκ_eq] at hr_lim
  have hinv_eq : ((m * μ * ν₀ - q) / ν₀)⁻¹ = ν₀ * (m * μ * ν₀ - q)⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  simpa only [hinv_eq] using
    exists_contractionSeq_tendsto hν₀ hγ one_pos le_rfl (div_pos (sub_pos.mpr hgap) hν₀) hr_lim

private noncomputable def contractionUnitSeq (ν : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - ν (k + 1)) * contractionUnitSeq ν k + ν (k + 1) ^ 2

private lemma contractionUnitSeq_nonneg {ν : ℕ → ℝ} (hν : ∀ k, ν (k + 1) ≤ 1) (k : ℕ) :
    0 ≤ contractionUnitSeq ν k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hν k)) ih) (sq_nonneg _)

private lemma contractionUnitSeq_rec_one {ν : ℕ → ℝ} (k : ℕ) :
    contractionUnitSeq ν (k + 1) =
      (1 - 1 * ν (k + 1)) ^ (1 : ℝ) * contractionUnitSeq ν k + ν (k + 1) ^ (1 + 1 : ℝ) * 1 := by
  rw [contractionUnitSeq, one_mul, Real.rpow_one, mul_one,
    show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma contractionUnitSeq_tendsto_div {ν₀ a κ : ℝ}
    (hν₀ : 0 < ν₀) (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hκ : 0 < κ)
    (hν_le : ∀ k, polyStepSize ν₀ 1 a (k + 1) ≤ 1)
    (hr_lim : Tendsto (fun k ↦
      (1 - (polyStepSize ν₀ 1 a k / polyStepSize ν₀ 1 a (k + 1)) ^ (1 : ℝ) *
        (1 - 1 * polyStepSize ν₀ 1 a (k + 1)) ^ (1 : ℝ)) /
          polyStepSize ν₀ 1 a (k + 1)) atTop (𝓝 κ)) :
    Tendsto (fun k ↦ contractionUnitSeq (polyStepSize ν₀ 1 a) k / polyStepSize ν₀ 1 a k)
      atTop (𝓝 κ⁻¹) := by
  have hν_ns : ¬ Summable (polyStepSize ν₀ 1 a) := by
    rw [summable_polyStepSize_iff hν₀ one_pos]; exact not_lt.mpr ha₁
  have hB_lim := tendsto_div_rpow_of_contraction_eq (polyStepSize_pos hν₀ one_pos)
    (tendsto_polyStepSize_zero hν₀ one_pos ha₀) hν_ns hκ (contractionUnitSeq_nonneg hν_le) hr_lim
    (Eventually.of_forall fun k ↦ contractionUnitSeq_rec_one k)
  exact hB_lim.congr fun k ↦ by simp only [Real.rpow_one]

/-- **Concrete subharmonic non-vacuity witness**: for `ν = polyStepSize 1 1 (1 / 2)` (`μ = 1`,
`m = 1`, `q = 1`, `ε = 1`), the exact recurrence `A 0 = 0`,
`A (k + 1) = (1 - ν (k + 1)) * A k + ν (k + 1) ^ 2` holds for all `k : ℕ` and attains
`A k / ν k → 1`. -/
theorem exists_tendsto_div_polyStepSize_subharmonic_one :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ k, A (k + 1) =
        (1 - polyStepSize 1 1 (1 / 2) (k + 1)) * A k +
          polyStepSize 1 1 (1 / 2) (k + 1) ^ 2) ∧
      Tendsto (fun k ↦ A k / polyStepSize 1 1 (1 / 2) k) atTop (𝓝 1) := by
  let ν : ℕ → ℝ := polyStepSize 1 1 (1 / 2)
  have hν_le : ∀ k, ν (k + 1) ≤ 1 := fun k ↦ by
    dsimp only [ν]; rw [polyStepSize_apply]
    exact (div_le_one (by positivity)).mpr
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) (by norm_num))
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize one_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (μ := 1) (m := 1) (q := 1)
    (tendsto_inv_div_polyStepSize_subharmonic one_pos one_pos (by norm_num))
  rw [show (1 : ℝ) * 1 - (1 / 2) * 1 * 0 = 1 by norm_num] at hr_lim
  have hB_lim := contractionUnitSeq_tendsto_div one_pos (by norm_num) (by norm_num) one_pos
    hν_le hr_lim
  rw [inv_one] at hB_lim
  exact ⟨contractionUnitSeq ν, rfl, contractionUnitSeq_nonneg hν_le, fun _ ↦ rfl, hB_lim⟩

/-- **Concrete harmonic non-vacuity witness**: for `ν = polyStepSize 2 1 1` (`ν₀ = 2`, `μ = 1`,
`m = 1`, `q = 1`, `ε = 1`, where `1 < 1 * 1 * 2`), the exact recurrence `A 0 = 0`,
`A (k + 1) = (1 - 2 / (k + 2)) * A k + (2 / (k + 2)) ^ 2` holds for all `k : ℕ` and attains
`A k / ν k → 2`. -/
theorem exists_tendsto_div_polyStepSize_harmonic_two :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ k, A (k + 1) =
        (1 - 2 / ((k : ℝ) + 2)) * A k + (2 / ((k : ℝ) + 2)) ^ 2) ∧
      Tendsto (fun k ↦ A k / polyStepSize 2 1 1 k) atTop (𝓝 2) := by
  let ν : ℕ → ℝ := polyStepSize 2 1 1
  have hν_apply : ∀ k, ν (k + 1) = 2 / ((k : ℝ) + 2) := fun k ↦ by
    dsimp only [ν]; rw [polyStepSize_apply, Real.rpow_one]; push_cast; ring_nf
  have hν_le : ∀ k, ν (k + 1) ≤ 1 := fun k ↦ by
    rw [hν_apply]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_lim := tendsto_one_sub_ratio_div_polyStepSize two_pos one_pos one_pos
    (μ := 1) (m := 1) (q := 1) (tendsto_inv_div_polyStepSize_harmonic two_pos one_pos)
  rw [show (1 : ℝ) * 1 - 1 * 1 * 2⁻¹ = 1 / 2 by norm_num] at hr_lim
  have hB_lim := contractionUnitSeq_tendsto_div two_pos one_pos le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2) hν_le hr_lim
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hB_lim
  refine ⟨contractionUnitSeq ν, rfl, contractionUnitSeq_nonneg hν_le, fun k ↦ ?_, hB_lim⟩
  rw [contractionUnitSeq, hν_apply]

/-- **Sharpness of the harmonic threshold `q < m * μ * ν₀`**: at the boundary `ν₀ = 1`, `μ = 1`,
`m = 1`, `q = 1` (`q = m * μ * ν₀`), the exact recurrence `A 0 = 0`,
`A (k + 1) = (1 - 1 / (k + 2)) * A k + 1 / (k + 2) ^ 2` satisfies all remaining hypotheses with
`ε_k = 1`, yet `A k / polyStepSize 1 1 1 k → +∞`. -/
theorem exists_tendsto_atTop_div_polyStepSize_harmonic_critical :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ (∀ k, 0 ≤ A k) ∧
      (∀ k, A (k + 1) = (1 - 1 / ((k : ℝ) + 2)) * A k + 1 / ((k : ℝ) + 2) ^ 2) ∧
      Tendsto (fun k ↦ A k / polyStepSize 1 1 1 k) atTop atTop := by
  let ν : ℕ → ℝ := polyStepSize 1 1 1
  let A : ℕ → ℝ := contractionUnitSeq ν
  have hν_apply : ∀ k, ν (k + 1) = 1 / ((k : ℝ) + 2) := fun k ↦ by
    dsimp only [ν]; rw [polyStepSize_apply, Real.rpow_one]; push_cast; ring_nf
  have hν_le : ∀ k, ν (k + 1) ≤ 1 := fun k ↦ by
    rw [hν_apply]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hclock : ∀ k, A k / polyStepSize 1 1 1 k = stepClock (polyStepSize 1 2 1) k := by
    intro k
    induction k with
    | zero => simp [A, contractionUnitSeq, stepClock_zero]
    | succ k ih =>
      have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
      have hdiv_succ : A (k + 1) / polyStepSize 1 1 1 (k + 1) = ((k : ℝ) + 2) * A (k + 1) := by
        rw [polyStepSize_apply, Real.rpow_one, div_div_eq_mul_div, div_one]; push_cast; ring
      have hdiv_curr : A k / polyStepSize 1 1 1 k = ((k : ℝ) + 1) * A k := by
        rw [polyStepSize_apply, Real.rpow_one, div_div_eq_mul_div, div_one]; ring
      rw [hdiv_succ, stepClock_succ, ← ih, hdiv_curr]
      dsimp only [A]; rw [contractionUnitSeq, hν_apply, polyStepSize_apply, Real.rpow_one]
      field_simp [hk2_pos.ne']; ring
  have hdiv : Tendsto (stepClock (polyStepSize 1 2 1)) atTop atTop := by
    rw [tendsto_stepClock_atTop_iff_not_summable (polyStepSize_nonneg zero_le_one two_pos),
      summable_polyStepSize_iff one_pos two_pos]
    exact lt_irrefl 1
  refine ⟨A, rfl, contractionUnitSeq_nonneg hν_le, fun k ↦ ?_,
    hdiv.congr fun k ↦ (hclock k).symm⟩
  dsimp only [A]; rw [contractionUnitSeq, hν_apply, div_pow, one_pow]

/-- **Sharpness of the step-Lipschitz crossing condition**: with `Δ k = 1 / (k + 1)` and
`u k = 1` when `k` is a power of `2` and `0` otherwise, one has `0 ≤ u k`, `0 ≤ Δ k`,
`¬ Summable Δ`, and `Summable (fun k ↦ Δ k * u k)`, yet `¬ Tendsto u atTop (𝓝 0)` (and the
step-Lipschitz hypothesis fails for every `C ≥ 0`). -/
theorem exists_not_tendsto_zero_of_summable_mul_without_step_lip :
    ∃ u Δ : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧ (∀ k, 0 ≤ Δ k) ∧ ¬ Summable Δ ∧
      Summable (fun k ↦ Δ k * u k) ∧ ¬ Tendsto u atTop (𝓝 0) ∧
      ¬ ∃ C ≥ 0, ∀ k, u k - u (k + 1) ≤ C * Δ k := by
  let Δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let u : ℕ → ℝ := fun k ↦ if k = 2 ^ Nat.log 2 k then 1 else 0
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp only [u]; split_ifs <;> norm_num
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ by dsimp only [Δ]; positivity
  have hΔ_ns : ¬ Summable Δ := isRobbinsMonroStepSize_one_div_succ.not_summable
  have hu_pow2 : ∀ n : ℕ, u (2 ^ n) = 1 := fun n ↦ by
    dsimp only [u]; rw [Nat.log_pow one_lt_two, ite_eq_left rfl]
  have hpow2_inj : Function.Injective (fun n : ℕ ↦ 2 ^ n) :=
    StrictMono.injective fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h
  have hcomp_sum : Summable (fun n : ℕ ↦ Δ (2 ^ n) * u (2 ^ n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hΔ_nn _) (hu_nn _)) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) (by norm_num) :
        Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n))
    rw [hu_pow2 n, mul_one]; dsimp only [Δ]
    have h2 : (2 : ℝ) ^ n ≤ (2 ^ n : ℕ) + (1 : ℝ) := by push_cast; linarith
    rw [one_div, one_div, inv_pow]; exact inv_anti₀ (by positivity) h2
  have hsum : Summable (fun k ↦ Δ k * u k) := by
    refine (hpow2_inj.summable_iff (f := fun k ↦ Δ k * u k) ?_).mp hcomp_sum
    intro k hk
    dsimp only [u]
    rw [ite_eq_right fun h ↦ absurd h (fun heq ↦ hk ⟨Nat.log 2 k, heq.symm⟩), mul_zero]
  have hnt : ¬ Tendsto u atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
    have hdist := hN (2 ^ N) (Nat.lt_two_pow_self).le
    rw [hu_pow2 N, Real.dist_eq, sub_zero, abs_one] at hdist; norm_num at hdist
  exact ⟨u, Δ, hu_nn, hΔ_nn, hΔ_ns, hsum, hnt, fun ⟨C, hC, hlip⟩ ↦
    hnt (tendsto_zero_of_summable_mul_of_step_lip hu_nn hΔ_nn hΔ_ns hsum hC hlip)⟩

end Witnesses

end ProbabilityTheory
