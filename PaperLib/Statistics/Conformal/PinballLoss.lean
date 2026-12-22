module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quantile Pinball Loss and Quadratic Excess Lower Bounds

This module develops the real-valued quantile **pinball loss** `ProbabilityTheory.pinballLoss` and
its regularity, subgradient, and expectation-excess lower bounds on probability spaces:

1. **Pointwise algebra, convexity, Lipschitz regularity, and subgradients**:
   `ProbabilityTheory.pinballLoss`, `ProbabilityTheory.pinballLoss_eq_ite`,
   `ProbabilityTheory.pinballLoss_nonneg`, `ProbabilityTheory.pinballLoss_convexOn`,
   `ProbabilityTheory.abs_pinballLoss_sub_le`, and `ProbabilityTheory.pinballLoss_sub_le_subgrad`.
2. **Expectation excess identity and density lower bounds**:
   `ProbabilityTheory.integral_pinballLoss_sub_eq` expresses the expected pinball excess relative
   to an `α`-quantile `αStar` as an integral over `Set.Ico αStar τ` or `Set.Ico τ αStar`;
   `ProbabilityTheory.integral_pinballLoss_sub_ge_of_density` (and `_Iic`, `_withDensity`) derives
   the sharp quadratic lower bound `(p_min / 2) * (τ - αStar)^2` for `τ ∈ [0, 1]`; and
   `ProbabilityTheory.integral_pinballLoss_sub_ge_of_density_Icc` (and `_withDensity_Icc`) extends
   the quadratic lower bound to `τ ∈ [-g, 1 + g]` with an explicit positive constant.

## Main declarations

- `ProbabilityTheory.pinballLoss`, `ProbabilityTheory.pinballLoss_def`,
  `ProbabilityTheory.pinballLoss_apply`, `ProbabilityTheory.pinballLoss_eq_ite`,
  `ProbabilityTheory.pinballLoss_self`, `ProbabilityTheory.pinballLoss_nonneg`,
  `ProbabilityTheory.pinballLoss_convexOn`, `ProbabilityTheory.abs_pinballLoss_sub_le`,
  `ProbabilityTheory.pinballLoss_sub_le_subgrad`.
- `ProbabilityTheory.integral_pinballLoss_sub_eq`,
  `ProbabilityTheory.integral_pinballLoss_sub_ge_of_density`,
  `ProbabilityTheory.integral_pinballLoss_sub_ge_of_density_Iic`,
  `ProbabilityTheory.integral_pinballLoss_sub_ge_of_density_Icc`,
  `ProbabilityTheory.integral_pinballLoss_sub_ge_of_withDensity`,
  `ProbabilityTheory.integral_pinballLoss_sub_ge_of_withDensity_Icc`.

## References

* Simone Cuonzo, Nina Deliu, *Conformal Prediction Intervals with Tail-Specific Guarantees*,
  arXiv:2606.18199 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The quantile pinball loss at level `α`, observation `β`, and threshold `τ`. -/
noncomputable def pinballLoss (α β τ : ℝ) : ℝ := α * (β - τ) - min 0 (β - τ)

@[grind =] theorem pinballLoss_def (α β τ : ℝ) :
    pinballLoss α β τ = α * (β - τ) - min 0 (β - τ) := rfl

alias pinballLoss_apply := pinballLoss_def

/-- Piecewise linear expansion of `ProbabilityTheory.pinballLoss` across `β < τ` and `τ ≤ β`. -/
theorem pinballLoss_eq_ite (α β τ : ℝ) :
    pinballLoss α β τ = if β < τ then (1 - α) * (τ - β) else α * (β - τ) := by
  rw [pinballLoss_apply]; split_ifs with h <;>
    [rw [min_eq_right (by linarith)]; rw [min_eq_left (by linarith)]] <;> ring

@[simp, grind =] theorem pinballLoss_self (α β : ℝ) : pinballLoss α β β = 0 := by
  simp [pinballLoss_apply]

/-- Nonnegativity of `pinballLoss α β τ` for target levels `α ∈ [0, 1]`. -/
theorem pinballLoss_nonneg {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (β τ : ℝ) :
    0 ≤ pinballLoss α β τ := by
  rw [pinballLoss_eq_ite]; split_ifs with h
  · exact mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr h.le)
  · exact mul_nonneg hα.1 (sub_nonneg.mpr (not_lt.mp h))

/-- Convexity of `τ ↦ pinballLoss α β τ` on `ℝ`. -/
theorem pinballLoss_convexOn (α β : ℝ) : ConvexOn ℝ univ (fun τ ↦ pinballLoss α β τ) := by
  have h1 : ConvexOn ℝ univ (fun τ : ℝ ↦ α * (β - τ)) := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -(α * β) * hab)⟩
  have h2 : ConvexOn ℝ univ (fun τ : ℝ ↦ max 0 (τ - β)) := (convexOn_const 0 convex_univ).sup
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]; exact le_of_eq (by linear_combination β * hab)⟩
  have heq : (fun τ ↦ pinballLoss α β τ) = (fun τ ↦ α * (β - τ)) + fun τ ↦ max 0 (τ - β) := by
    ext τ; rw [pinballLoss_apply, Pi.add_apply, sub_eq_add_neg, ← max_neg_neg, neg_zero, neg_sub]
  rw [heq]; exact h1.add h2

private lemma abs_pinballLoss_sub_le_of_le {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {β τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    |pinballLoss α β τ₁ - pinballLoss α β τ₂| ≤ max α (1 - α) * |τ₁ - τ₂| := by
  rw [abs_of_nonpos (sub_nonpos.mpr hτ), neg_sub, pinballLoss_eq_ite, pinballLoss_eq_ite]
  by_cases h1 : β < τ₁ <;> by_cases h2 : β < τ₂ <;> simp only [h1, h2, ↓reduceIte]
  · rw [show (1 - α) * (τ₁ - β) - (1 - α) * (τ₂ - β) = -((1 - α) * (τ₂ - τ₁)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hτ))]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hτ)
  · exact absurd (h1.trans_le hτ) h2
  · have hβ1 : 0 ≤ β - τ₁ := sub_nonneg.mpr (not_lt.mp h1)
    have hβ2 : 0 ≤ τ₂ - β := sub_nonneg.mpr h2.le
    have hmn : 0 ≤ max α (1 - α) := le_trans hα.1 (le_max_left α (1 - α))
    exact abs_le.mpr
      ⟨by linarith [mul_le_mul_of_nonneg_right (le_max_right α (1 - α)) hβ2,
          mul_nonneg hα.1 hβ1, mul_nonneg hmn hβ1],
        by linarith [mul_le_mul_of_nonneg_right (le_max_left α (1 - α)) hβ1,
          mul_nonneg (sub_nonneg.mpr hα.2) hβ2, mul_nonneg hmn hβ2]⟩
  · rw [show α * (β - τ₁) - α * (β - τ₂) = α * (τ₂ - τ₁) by ring,
      abs_of_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr hτ))]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hτ)

/-- Lipschitz continuity of `τ ↦ pinballLoss α β τ` with constant `max α (1 - α)`. -/
theorem abs_pinballLoss_sub_le {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (β τ₁ τ₂ : ℝ) :
    |pinballLoss α β τ₁ - pinballLoss α β τ₂| ≤ max α (1 - α) * |τ₁ - τ₂| := by
  rcases le_total τ₁ τ₂ with h | h
  · exact abs_pinballLoss_sub_le_of_le hα h
  · simpa only [abs_sub_comm] using abs_pinballLoss_sub_le_of_le hα h

/-- Universal subgradient inequality for `pinballLoss` at any indicator-like scalar `err ∈ [0, 1]`
compatible with the sign of `β - τ`. -/
theorem pinballLoss_sub_le_subgrad {α β τ τStar err : ℝ}
    (herr : (β < τ → err = 1) ∧ (τ < β → err = 0) ∧ (0 ≤ err ∧ err ≤ 1)) :
    pinballLoss α β τ - pinballLoss α β τStar ≤ (err - α) * (τ - τStar) := by
  rw [pinballLoss_eq_ite, pinballLoss_eq_ite]; rcases lt_trichotomy β τ with hlt | rfl | hgt
  · rw [herr.1 hlt]; simp only [hlt, ↓reduceIte]
    split_ifs with hStar <;> [linarith; nlinarith [sub_nonneg.mpr (not_lt.mp hStar)]]
  · simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero, zero_sub]
    split_ifs with hStar <;> [nlinarith [sub_nonneg.mpr hStar.le, herr.2.2.2];
      nlinarith [sub_nonneg.mpr (not_lt.mp hStar), herr.2.2.1]]
  · rw [herr.2.1 hgt]; simp only [not_lt.mpr hgt.le, ↓reduceIte]
    split_ifs with hStar <;> [nlinarith [sub_nonneg.mpr hStar.le]; linarith]

private lemma integrable_pinballLoss {P : Measure ℝ} [IsProbabilityMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) (α τ : ℝ) : Integrable (fun x ↦ pinballLoss α x τ) P := by
  refine Integrable.of_bound
    (by simp_rw [pinballLoss_apply]; fun_prop : Continuous _).aestronglyMeasurable
    ((|α| + 1) * (1 + |τ|)) ?_
  filter_upwards [ae_iff.mpr h_supp] with x hx
  have hxt : |x - τ| ≤ 1 + |τ| :=
    (abs_sub x τ).trans (add_le_add_left (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) _)
  have hmin : |min 0 (x - τ)| ≤ 1 + |τ| := by
    rcases le_total 0 (x - τ) with h | h <;> [rw [min_eq_left h, abs_zero]; rw [min_eq_right h]]
    · positivity
    · exact hxt
  rw [Real.norm_eq_abs, pinballLoss_apply]
  calc |α * (x - τ) - min 0 (x - τ)| ≤ |α| * |x - τ| + |min 0 (x - τ)| := by
        simpa [abs_mul] using abs_sub (α * (x - τ)) (min 0 (x - τ))
    _ ≤ (|α| + 1) * (1 + |τ|) := by nlinarith [abs_nonneg α]

private lemma integrable_indicator_Ico_linear {P : Measure ℝ} [IsFiniteMeasure P] {a b c d : ℝ} :
    Integrable ((Ico a b).indicator (fun x : ℝ ↦ c * x + d)) P := by
  refine IntegrableOn.integrable_indicator (IntegrableOn.of_bound (measure_lt_top P (Ico a b))
    (by fun_prop : Continuous fun x : ℝ ↦ c * x + d).aestronglyMeasurable
    (|c| * max |a| |b| + |d|) ?_) measurableSet_Ico
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have hx_abs : |x| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|,
    hx.1], by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  rw [Real.norm_eq_abs]; exact (abs_add_le (c * x) d).trans (by rw [abs_mul]; gcongr)

private lemma pinballLoss_sub_pt {α αStar τ : ℝ} (x : ℝ) :
    pinballLoss α x τ - pinballLoss α x αStar =
      -α * (τ - αStar) + (Iio αStar).indicator (fun _ ↦ τ - αStar) x +
      if αStar ≤ τ then (Ico αStar τ).indicator (fun x ↦ τ - x) x
      else (Ico τ αStar).indicator (fun x ↦ x - τ) x := by
  by_cases hτ : αStar ≤ τ <;> by_cases h1 : x < αStar <;> by_cases h2 : x < τ
  all_goals simp only [pinballLoss_eq_ite, Set.indicator_apply, mem_Iio, mem_Ico, hτ, h1, h2,
    and_true, and_false, ↓reduceIte]
  all_goals try split_ifs
  all_goals first | (exfalso; linarith) | ring

/-- Exact integral excess identity for `pinballLoss` on `[0, 1]`-supported probability measures
relative to a point `αStar` satisfying `P.real (Iio αStar) = α`. -/
theorem integral_pinballLoss_sub_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) {α αStar : ℝ} (h_quant : P.real (Iio αStar) = α) (τ : ℝ) :
    (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P =
      if αStar ≤ τ then ∫ x in Ico αStar τ, (τ - x) ∂P
      else ∫ x in Ico τ αStar, (x - τ) ∂P := by
  rw [← integral_sub (integrable_pinballLoss h_supp α τ) (integrable_pinballLoss h_supp α αStar)]
  have hc : Integrable (fun _ : ℝ ↦ -α * (τ - αStar)) P := integrable_const _
  have hi1 : Integrable ((Iio αStar).indicator (fun _ ↦ τ - αStar)) P :=
    (integrable_const _).indicator measurableSet_Iio
  have hcancel : (∫ _ : ℝ, -α * (τ - αStar) ∂P) +
      ∫ x, (Iio αStar).indicator (fun _ ↦ τ - αStar) x ∂P = 0 := by
    rw [integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Iio,
      setIntegral_const, smul_eq_mul, h_quant]; ring
  simp_rw [pinballLoss_sub_pt]; split_ifs with hτ
  · have hi2 : Integrable ((Ico αStar τ).indicator (fun x : ℝ ↦ τ - x)) P :=
      (integrable_indicator_Ico_linear (P := P) (a := αStar) (b := τ) (c := -1) (d := τ)).congr
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ico αStar τ <;> simp [hx]; ring)
    have h1 := integral_add (hc.add hi1) hi2; have h2 := integral_add hc hi1
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, hcancel, zero_add, integral_indicator measurableSet_Ico]
  · have hi2 : Integrable ((Ico τ αStar).indicator (fun x : ℝ ↦ x - τ)) P :=
      (integrable_indicator_Ico_linear (P := P) (a := τ) (b := αStar) (c := 1) (d := -τ)).congr
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ico τ αStar <;> simp [hx]; ring)
    have h1 := integral_add (hc.add hi1) hi2; have h2 := integral_add hc hi1
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, hcancel, zero_add, integral_indicator measurableSet_Ico]

private lemma mul_setIntegral_le_of_density {P : Measure ℝ} [IsProbabilityMeasure P]
    {p_min : ℝ} (hp_min : 0 ≤ p_min)
    (h_dens : ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s)
    {u : Set ℝ} (hu_meas : MeasurableSet u) (hu_sub : u ⊆ Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_nn : ∀ x ∈ u, 0 ≤ f x) (hf_int_vol : IntegrableOn f u volume)
    (hf_int_P : IntegrableOn f u P) :
    p_min * ∫ x in u, f x ∂volume ≤ ∫ x in u, f x ∂P := by
  have hle : (ENNReal.ofReal p_min) • (volume.restrict u) ≤ P.restrict u := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hvol_lt : volume (s ∩ u) ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc])
      (measure_mono (inter_subset_right.trans hu_sub))
    rw [← ENNReal.ofReal_toReal hvol_lt, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul hp_min]
    exact ENNReal.ofReal_le_ofReal
      (h_dens (s ∩ u) (hs.inter hu_meas) (inter_subset_right.trans hu_sub))
  have hlin := lintegral_mono' hle (le_refl (fun x ↦ ENNReal.ofReal (f x)))
  rw [lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hf_int_vol (ae_restrict_mem hu_meas |>.mono hf_nn),
    ← ofReal_integral_eq_lintegral_ofReal hf_int_P (ae_restrict_mem hu_meas |>.mono hf_nn),
    ← ENNReal.ofReal_mul hp_min] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hu_meas hf_nn)).mp hlin

private lemma pinballLoss_excess_lower_Icc_zero_one {P : Measure ℝ} [IsProbabilityMeasure P]
    {p_min : ℝ}
    (h_dens : ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    p_min / 2 * (b - a) ^ 2 ≤ ∫ x in Ico a b, (b - x) ∂P ∧
      p_min / 2 * (b - a) ^ 2 ≤ ∫ x in Ico a b, (x - a) ∂P := by
  rcases le_or_gt p_min 0 with hp | hp
  · have hn : p_min / 2 * (b - a) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hp zero_le_two) (sq_nonneg _)
    exact ⟨hn.trans (setIntegral_nonneg measurableSet_Ico fun _ hx ↦ sub_nonneg.mpr hx.2.le),
      hn.trans (setIntegral_nonneg measurableSet_Ico fun _ hx ↦ sub_nonneg.mpr hx.1)⟩
  · have hu : Ico a b ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
    have hv1 : ∫ x in Ico a b, (b - x) ∂volume = (b - a) ^ 2 / 2 := by
      have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -(b - t) ^ 2 / 2) (b - x) x := fun x _ ↦
        (((hasDerivAt_id x).const_sub b).pow 2).neg.div_const 2 |>.congr_deriv (by simp)
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable a b)]; ring
    have hv2 : ∫ x in Ico a b, (x - a) ∂volume = (b - a) ^ 2 / 2 := by
      have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (x - a) x := fun x _ ↦
        (((hasDerivAt_id x).sub_const a).pow 2).div_const 2 |>.congr_deriv (by simp)
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable a b)]; ring
    have h1 := mul_setIntegral_le_of_density hp.le h_dens measurableSet_Ico hu (fun _ hx ↦
      sub_nonneg.mpr hx.2.le) (continuousOn_const.sub continuousOn_id |>.integrableOn_Icc.mono_set
      Ico_subset_Icc_self) (continuousOn_const.sub continuousOn_id |>.integrableOn_Icc.mono_set
      Ico_subset_Icc_self)
    have h2 := mul_setIntegral_le_of_density hp.le h_dens measurableSet_Ico hu (fun _ hx ↦
      sub_nonneg.mpr hx.1) (continuousOn_id.sub continuousOn_const |>.integrableOn_Icc.mono_set
      Ico_subset_Icc_self) (continuousOn_id.sub continuousOn_const |>.integrableOn_Icc.mono_set
      Ico_subset_Icc_self)
    rw [hv1] at h1; rw [hv2] at h2
    exact ⟨(by linarith : p_min / 2 * (b - a) ^ 2 = p_min * ((b - a) ^ 2 / 2)).trans_le h1,
      (by linarith : p_min / 2 * (b - a) ^ 2 = p_min * ((b - a) ^ 2 / 2)).trans_le h2⟩

/-- Quadratic excess lower bound `(p_min / 2) * (τ - αStar)^2` for `pinballLoss` at any threshold
`τ ∈ [0, 1]` when `P` is supported on `[0, 1]` with Lebesgue density bounded below by `p_min`. -/
theorem integral_pinballLoss_sub_ge_of_density {P : Measure ℝ} [IsProbabilityMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) {α αStar p_min : ℝ}
    (h_quant : P.real (Iio αStar) = α) (hαStar : αStar ∈ Icc (0 : ℝ) 1)
    (h_dens : ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p_min / 2 * (τ - αStar) ^ 2 ≤ (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P := by
  rw [integral_pinballLoss_sub_eq h_supp h_quant τ]; split_ifs with hle
  · exact (pinballLoss_excess_lower_Icc_zero_one h_dens hαStar hτ hle).1
  · simpa only [sub_sq_comm] using
      (pinballLoss_excess_lower_Icc_zero_one h_dens hτ hαStar (not_le.mp hle).le).2

/-- Closed-ray `Iic` variant of `integral_pinballLoss_sub_ge_of_density` when `P {αStar} = 0`. -/
theorem integral_pinballLoss_sub_ge_of_density_Iic {P : Measure ℝ} [IsProbabilityMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) {α αStar p_min : ℝ}
    (h_atom : P {αStar} = 0) (h_quant : P.real (Iic αStar) = α) (hαStar : αStar ∈ Icc (0 : ℝ) 1)
    (h_dens : ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    p_min / 2 * (τ - αStar) ^ 2 ≤ (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P := by
  have h_io : P.real (Iio αStar) = α := by
    have hEq : P (Iio αStar) = P (Iic αStar) := by
      rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton αStar), h_atom, add_zero]
    rw [Measure.real, hEq]; exact h_quant
  exact integral_pinballLoss_sub_ge_of_density h_supp h_io hαStar h_dens hτ

private lemma quad_tail_step {c p_min b g u v I : ℝ} (hc_p : 2 * c ≤ p_min / 2)
    (hc_a : c ≤ min b 1 / (2 * max g 1)) (hmax_pos : 0 < max g 1) (hb : 0 ≤ b) (hv_pos : 0 < v)
    (hv_le : v ≤ max g 1) (hI_nn : 0 ≤ I) (h_core : p_min / 2 * u ^ 2 ≤ I)
    (huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2) : c * (u + v) ^ 2 ≤ I + b * v := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _)).trans
      (add_nonneg hI_nn (mul_nonneg hb hv_pos.le))
  · have hmul : 2 * (min b 1 / (2 * max g 1)) = min b 1 / max g 1 := by field_simp [hmax_pos.ne']
    have h2c : 2 * c ≤ b / max g 1 := (by linarith : 2 * c ≤ min b 1 / max g 1).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) hmax_pos.le)
    have hc_v : 2 * c * v ^ 2 ≤ b * v :=
      (mul_le_mul_of_nonneg_right h2c (sq_nonneg _)).trans <| by
        rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_assoc]; exact mul_le_of_le_one_right
          (mul_nonneg hb hv_pos.le) ((div_le_one hmax_pos).mpr hv_le)
    have h_core2 : 2 * c * u ^ 2 ≤ I :=
      (mul_le_mul_of_nonneg_right hc_p (sq_nonneg _)).trans h_core
    linarith [mul_le_mul_of_nonneg_left huv hc0.le]

/-- Quadratic excess lower bound for `pinballLoss` on an extended threshold interval `[-g, 1 + g]`
with explicit constant `min (p_min / 4) (min α (1 - α) / (2 * max g 1))`. -/
theorem integral_pinballLoss_sub_ge_of_density_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    (h_supp : P (Icc (0 : ℝ) 1)ᶜ = 0) {α αStar p_min g : ℝ} (h_quant : P.real (Iio αStar) = α)
    (hα : α ∈ Icc (0 : ℝ) 1) (hαStar : αStar ∈ Icc (0 : ℝ) 1)
    (h_dens : ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s)
    {τ : ℝ} (hτ : τ ∈ Icc (-g) (1 + g)) :
    min (p_min / 4) (min α (1 - α) / (2 * max g 1)) * (τ - αStar) ^ 2 ≤
      (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P := by
  set c : ℝ := min (p_min / 4) (min α (1 - α) / (2 * max g 1))
  have hc_p : 2 * c ≤ p_min / 2 := by
    have := min_le_left (p_min / 4) (min α (1 - α) / (2 * max g 1)); linarith
  have hc_a : c ≤ min α (1 - α) / (2 * max g 1) := min_le_right _ _
  have hmax : 0 < max g 1 := lt_of_lt_of_le zero_lt_one (le_max_right g 1)
  by_cases h01 : τ ∈ Icc (0 : ℝ) 1
  · have hb := integral_pinballLoss_sub_ge_of_density h_supp h_quant hαStar h_dens h01
    rcases le_or_gt p_min 0 with hp | hp
    · rw [integral_pinballLoss_sub_eq h_supp h_quant τ]; refine (mul_nonpos_of_nonpos_of_nonneg
        ((min_le_left _ _).trans (by linarith)) (sq_nonneg _)).trans ?_; split_ifs
      · exact setIntegral_nonneg measurableSet_Ico fun _ hx ↦ sub_nonneg.mpr hx.2.le
      · exact setIntegral_nonneg measurableSet_Ico fun _ hx ↦ sub_nonneg.mpr hx.1
    · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith))
        (sq_nonneg _)).trans hb
  · rw [integral_pinballLoss_sub_eq h_supp h_quant τ]
    have hae : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr h_supp
    by_cases hle : αStar ≤ τ
    · have hgt1 : 1 < τ := by by_contra h; exact h01 ⟨hαStar.1.trans hle, not_lt.mp h⟩
      simp only [hle, ↓reduceIte]
      have hset : (Ico αStar τ : Set ℝ) =ᵐ[P] Icc αStar 1 := hae.mono fun _ hx ↦ by
        simp only [mem_Ico, mem_Icc]; exact ⟨fun h ↦ ⟨h.1, hx.2⟩,
          fun h ↦ ⟨h.1, h.2.trans_lt hgt1⟩⟩
      have hPr : P.real (Icc αStar 1) = 1 - α := by
        have hci : (Icc αStar 1 : Set ℝ) =ᵐ[P] Ici αStar := hae.mono fun _ hx ↦ by
          simp only [mem_Icc, mem_Ici]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.2⟩⟩
        rw [measureReal_congr hci, ← compl_Iio, Measure.real, measure_compl measurableSet_Iio
          (measure_ne_top P _), measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp),
          ENNReal.toReal_one, ← Measure.real, h_quant]
      have hI1 : IntegrableOn (fun x : ℝ ↦ 1 - x) (Icc αStar 1) P :=
        (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
      have htail := quad_tail_step hc_p (hc_a.trans (div_le_div_of_nonneg_right (le_min
          (min_le_right _ _) ((min_le_right _ _).trans (by linarith [hα.1]))) (by positivity)))
        hmax (sub_nonneg.mpr hα.2) (sub_pos.mpr hgt1) ((sub_le_sub_right hτ.2 1).trans
        (by linarith [le_max_left g 1])) (setIntegral_nonneg measurableSet_Icc fun _ hx ↦
        sub_nonneg.mpr hx.2) ((pinballLoss_excess_lower_Icc_zero_one h_dens hαStar ⟨zero_le_one,
        le_rfl⟩ hαStar.2).1.trans (setIntegral_mono_set hI1 ((ae_restrict_mem
        measurableSet_Icc).mono fun _ hx ↦ sub_nonneg.mpr hx.2)
        Ico_subset_Icc_self.eventuallySubset))
        (by nlinarith [sq_nonneg ((1 - αStar) - (τ - 1))])
      rw [setIntegral_congr_set hset, setIntegral_congr_fun measurableSet_Icc fun x _ ↦
        (by ring : τ - x = (1 - x) + (τ - 1)), integral_add hI1 integrableOn_const,
        setIntegral_const, smul_eq_mul, hPr]
      rw [show (1 - αStar) + (τ - 1) = τ - αStar by ring] at htail; linarith
    · have hlt0 : τ < 0 := by
        by_contra h; exact h01 ⟨not_lt.mp h, (not_le.mp hle).le.trans hαStar.2⟩
      simp only [hle, ↓reduceIte]
      have hset : (Ico τ αStar : Set ℝ) =ᵐ[P] Ico 0 αStar := hae.mono fun _ hx ↦ by
        simp only [mem_Ico]
        exact ⟨fun h ↦ ⟨hx.1, h.2⟩, fun h ↦ ⟨hlt0.le.trans h.1, h.2⟩⟩
      have hPr : P.real (Ico 0 αStar) = α := by
        have hio : (Ico 0 αStar : Set ℝ) =ᵐ[P] Iio αStar := hae.mono fun _ hx ↦ by
          simp only [mem_Ico, mem_Iio]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.1, h⟩⟩
        rw [measureReal_congr hio, h_quant]
      have hI1 : IntegrableOn (fun x : ℝ ↦ x) (Ico 0 αStar) P :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      have htail := quad_tail_step hc_p (hc_a.trans (div_le_div_of_nonneg_right (le_min
          (min_le_left _ _) ((min_le_left _ _).trans hα.2)) (by positivity))) hmax hα.1
        (neg_pos.mpr hlt0) (by linarith [hτ.1, le_max_left g 1]) (setIntegral_nonneg
        measurableSet_Ico fun _ hx ↦ hx.1) (by simpa only [sub_zero] using
        (pinballLoss_excess_lower_Icc_zero_one h_dens ⟨le_rfl, zero_le_one⟩ hαStar hαStar.1).2)
        (by nlinarith [sq_nonneg (αStar - (-τ))])
      rw [setIntegral_congr_set hset, setIntegral_congr_fun measurableSet_Ico fun x _ ↦
        (by ring : x - τ = x + (-τ)), integral_add hI1 integrableOn_const, setIntegral_const,
        smul_eq_mul, hPr]
      rw [show (αStar + (-τ)) ^ 2 = (τ - αStar) ^ 2 by ring] at htail; linarith

private lemma withDensity_Icc_support_and_lower {p : ℝ → ℝ} {p_min : ℝ}
    [IsProbabilityMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (p x)))] (hp : ∀ x ∈ Icc (0 : ℝ) 1, p_min ≤ p x) :
    let P := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (p x))
    P (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ s, MeasurableSet s → s ⊆ Icc (0 : ℝ) 1 → p_min * volume.real s ≤ P.real s := by
  intro P; refine ⟨?_, fun s hs hsub ↦ ?_⟩
  · rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  · rcases le_or_gt p_min 0 with hpm | hpm
    · exact (mul_nonpos_of_nonpos_of_nonneg hpm measureReal_nonneg).trans measureReal_nonneg
    · have hlin : ENNReal.ofReal p_min * volume s ≤ P s := by
        rw [withDensity_apply _ hs, ← Measure.restrict_eq_self volume hsub,
          ← setLIntegral_const (μ := volume.restrict (Icc (0 : ℝ) 1)) s (ENNReal.ofReal p_min)]
        exact lintegral_mono_ae ((ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)).mono
          fun x hx ↦ ENNReal.ofReal_le_ofReal (hp x hx))
      rw [Measure.real, Measure.real, ← ENNReal.toReal_ofReal hpm.le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top P s) hlin

/-- Direct `withDensity` specialization of `integral_pinballLoss_sub_ge_of_density` on `[0, 1]`. -/
theorem integral_pinballLoss_sub_ge_of_withDensity {p : ℝ → ℝ}
    (hP : IsProbabilityMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (p x))))
    {α αStar p_min : ℝ} (hp : ∀ x ∈ Icc (0 : ℝ) 1, p_min ≤ p x)
    (h_quant : ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (p x))).real (Iio αStar) = α)
    (hαStar : αStar ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let P := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (p x))
    p_min / 2 * (τ - αStar) ^ 2 ≤ (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P :=
  have ⟨h_supp, h_dens⟩ := @withDensity_Icc_support_and_lower p p_min hP hp
  @integral_pinballLoss_sub_ge_of_density _ hP h_supp _ _ _ h_quant hαStar h_dens _ hτ

/-- Direct `withDensity` specialization of `integral_pinballLoss_sub_ge_of_density_Icc` on
`[-g, 1 + g]`. -/
theorem integral_pinballLoss_sub_ge_of_withDensity_Icc {p : ℝ → ℝ}
    (hP : IsProbabilityMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (p x))))
    {α αStar p_min g : ℝ} (hp : ∀ x ∈ Icc (0 : ℝ) 1, p_min ≤ p x)
    (h_quant : ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (p x))).real (Iio αStar) = α)
    (hα : α ∈ Icc (0 : ℝ) 1) (hαStar : αStar ∈ Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Icc (-g) (1 + g)) :
    let P := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (p x))
    min (p_min / 4) (min α (1 - α) / (2 * max g 1)) * (τ - αStar) ^ 2 ≤
      (∫ x, pinballLoss α x τ ∂P) - ∫ x, pinballLoss α x αStar ∂P :=
  have ⟨h_supp, h_dens⟩ := @withDensity_Icc_support_and_lower p p_min hP hp
  @integral_pinballLoss_sub_ge_of_density_Icc _ hP h_supp _ _ _ _ h_quant hα hαStar h_dens _ hτ

end ProbabilityTheory
