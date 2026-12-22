module

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Distributions.GeneralizedInverseGaussian

/-!
# Generalized Incomplete Gamma Functions and Truncated Gaussian Scale Mixtures

This module develops the Chaudhry–Zubair generalized incomplete Gamma function
`Real.generalizedIncompleteGamma` ($\Gamma(a; b; c)$) and its regularized form
`Real.regularizedGeneralizedGamma` ($Q(a; b; c)$), together with sharp integrability
classifications, Macdonald modified Bessel evaluations, bounds, monotonicity, regularity,
and truncated and tail Gaussian scale mixture identities for Gamma and inverse-Gamma kernels.

## Main declarations

* `Real.generalizedIncompleteGamma`, `Real.regularizedGeneralizedGamma`: core definitions with
  untagged `_def` lemmas, boundary clamping, and reductions to `Real.upperIncompleteGamma` and
  `Real.regularizedUpperGamma` at `c = 0`.
* `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi`,
  `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff`,
  `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff`,
  `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_pos_right`,
  `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_pos`,
  `Real.not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero`,
  `Real.generalizedIncompleteGamma_eq_zero_of_nonpos_mid`: sharp integrability thresholds on
  `(b, ∞)` and `(0, ∞)` and origin divergence clamping.
* `Real.generalizedIncompleteGamma_nonneg`, `Real.generalizedIncompleteGamma_pos_of_pos_mid`,
  `Real.generalizedIncompleteGamma_pos`, `Real.generalizedIncompleteGamma_pos_iff`,
  `Real.generalizedIncompleteGamma_zero_mid_pos`, `Real.regularizedGeneralizedGamma_zero_mid_pos`,
  `Real.generalizedIncompleteGamma_anti_mid`, `Real.generalizedIncompleteGamma_anti_right`,
  `Real.generalizedIncompleteGamma_le_zero_mid`,
  `Real.generalizedIncompleteGamma_le_upperIncompleteGamma`,
  `Real.regularizedGeneralizedGamma_le_one`, `Real.hasDerivAt_generalizedIncompleteGamma_mid`,
  `Real.strictAntiOn_generalizedIncompleteGamma_mid`,
  `Real.strictAntiOn_generalizedIncompleteGamma_right`,
  `Real.continuousOn_generalizedIncompleteGamma_mid`,
  `Real.continuousOn_generalizedIncompleteGamma_right`,
  `Real.tendsto_generalizedIncompleteGamma_mid_right`,
  `Real.tendsto_generalizedIncompleteGamma_mid_atTop`: Bessel-$K$ evaluation at `b = 0`, bounds,
  strict antitonicity, joint and marginal continuity, derivatives, and boundary limits.
* `Real.integral_Ioc_exp_neg_mul_gamma_kernel`, `Real.integral_Ioc_exp_neg_mul_sq_gamma_kernel`,
  `Real.integral_Ioi_exp_neg_mul_sq_gamma_kernel`,
  `Real.integral_Ioi_zero_exp_neg_mul_sq_gamma_kernel`,
  `Real.integral_Ioc_exp_neg_mul_invGamma_kernel`,
  `Real.integral_Ioc_invGamma_kernel_mul_exp_neg`,
  `Real.integral_Ioi_zero_exp_neg_mul_invGamma_kernel`,
  `Real.integral_Ioi_zero_exp_neg_norm_sq_mul_invGamma_kernel`,
  `Real.integral_Ioi_exp_neg_mul_invGamma_kernel`,
  `Real.integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel`: truncated, full, and tail Gaussian
  scale mixture integrals for Gamma and inverse-Gamma kernels and their Matérn connections.
* `Real.integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_one`,
  `Real.not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_zero`,
  `Real.not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_neg`,
  `Real.generalizedIncompleteGamma_one_half_zero`,
  `Real.regularizedGeneralizedGamma_one_half_zero`,
  `Real.generalizedIncompleteGamma_zero_one_neg_pos`,
  `Real.generalizedIncompleteGamma_one_one_one_lt_zero`: concrete boundary, $K_{1/2}$, positivity,
  and strict antitonicity witnesses.

## References

* Alfredo Alegría, Fabián Ramírez, Emilio Porcu, *Hybrid Parametric Classes of Isotropic
  Covariance Functions for Spatial Random Fields*, arXiv:2301.05602 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Core definitions -/

/-- The Chaudhry–Zubair generalized incomplete Gamma function
`Γ(a; b; c) = ∫ t in Set.Ioi (max b 0), t ^ (a - 1) * Real.exp (-t - c / t)`.
For `0 < b` it converges for every `a, c : ℝ`; for `b ≤ 0` it converges iff
`0 < c ∨ (c = 0 ∧ 0 < a)`. At `c = 0`, it reduces to `Real.upperIncompleteGamma a b`. -/
def generalizedIncompleteGamma (a b c : ℝ) : ℝ :=
  ∫ t in Ioi (max b 0), t ^ (a - 1) * Real.exp (-t - c / t)

/-- Unfolding lemma for `Real.generalizedIncompleteGamma`. -/
theorem generalizedIncompleteGamma_def (a b c : ℝ) :
    generalizedIncompleteGamma a b c =
      ∫ t in Ioi (max b 0), t ^ (a - 1) * Real.exp (-t - c / t) := by rfl

/-- The regularized generalized incomplete Gamma function `Q(a; b; c) = Γ(a; b; c) / Γ(a)` for
`0 < a`, extended by `0` for `a ≤ 0`. -/
def regularizedGeneralizedGamma (a b c : ℝ) : ℝ :=
  if 0 < a then generalizedIncompleteGamma a b c / Real.Gamma a else 0

/-- Unfolding lemma for `Real.regularizedGeneralizedGamma`. -/
theorem regularizedGeneralizedGamma_def (a b c : ℝ) :
    regularizedGeneralizedGamma a b c =
      if 0 < a then generalizedIncompleteGamma a b c / Real.Gamma a else 0 := by rfl

/-- For `0 ≤ b`, `generalizedIncompleteGamma a b c` is the tail integral over `Set.Ioi b`. -/
theorem generalizedIncompleteGamma_eq_integral {a b c : ℝ} (hb : 0 ≤ b) :
    generalizedIncompleteGamma a b c =
      ∫ t in Ioi b, t ^ (a - 1) * Real.exp (-t - c / t) := by
  rw [generalizedIncompleteGamma_def, max_eq_left hb]

/-- For `b ≤ 0`, `generalizedIncompleteGamma a b c` clamps to `generalizedIncompleteGamma a 0 c`. -/
theorem generalizedIncompleteGamma_of_nonpos_mid {a b c : ℝ} (hb : b ≤ 0) :
    generalizedIncompleteGamma a b c = generalizedIncompleteGamma a 0 c := by
  rw [generalizedIncompleteGamma_def, generalizedIncompleteGamma_def, max_eq_right hb,
    max_self]

/-- At `c = 0`, `Real.generalizedIncompleteGamma` reduces unconditionally to
`Real.upperIncompleteGamma`. -/
@[simp, grind =]
theorem generalizedIncompleteGamma_zero_right (a b : ℝ) :
    generalizedIncompleteGamma a b 0 = upperIncompleteGamma a b := by
  rw [generalizedIncompleteGamma_def, upperIncompleteGamma_def]
  simp only [zero_div, sub_zero]

/-- Outside the positive shape domain, `regularizedGeneralizedGamma a b c = 0`. -/
@[simp, grind =]
theorem regularizedGeneralizedGamma_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b c : ℝ) :
    regularizedGeneralizedGamma a b c = 0 := by
  rw [regularizedGeneralizedGamma_def, ite_eq_right (not_lt.2 ha)]

/-- Inside the positive shape domain, `regularizedGeneralizedGamma a b c = Γ(a; b; c) / Γ(a)`. -/
theorem regularizedGeneralizedGamma_of_pos_left {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    regularizedGeneralizedGamma a b c = generalizedIncompleteGamma a b c / Gamma a := by
  rw [regularizedGeneralizedGamma_def, ite_eq_left ha]

/-- For `b ≤ 0`, `regularizedGeneralizedGamma a b c` clamps to
`regularizedGeneralizedGamma a 0 c`. -/
theorem regularizedGeneralizedGamma_of_nonpos_mid {a b c : ℝ} (hb : b ≤ 0) :
    regularizedGeneralizedGamma a b c = regularizedGeneralizedGamma a 0 c := by
  rw [regularizedGeneralizedGamma_def, regularizedGeneralizedGamma_def,
    generalizedIncompleteGamma_of_nonpos_mid hb]

/-- At `c = 0`, `Real.regularizedGeneralizedGamma` reduces unconditionally to
`Real.regularizedUpperGamma`. -/
@[simp, grind =]
theorem regularizedGeneralizedGamma_zero_right (a b : ℝ) :
    regularizedGeneralizedGamma a b 0 = regularizedUpperGamma a b := by
  rw [regularizedGeneralizedGamma_def, regularizedUpperGamma_def,
    generalizedIncompleteGamma_zero_right]

/-! ### Sharp integrability classification -/

private lemma rpow_mul_exp_neg_sub_div_eq_gigKernel (a c t : ℝ) (ht : 0 < t) :
    t ^ (a - 1) * Real.exp (-t - c / t) = ProbabilityTheory.gigKernel a 2 (2 * c) t := by
  rw [ProbabilityTheory.gigKernel_of_pos a 2 (2 * c) ht]
  congr 2
  rw [mul_div_assoc]
  ring

/-- For EVERY `a, c : ℝ` and every `0 < b`, `t ↦ t ^ (a - 1) * exp (-t - c / t)` is integrable on
`(b, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi {a b c : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi b) := by
  refine ((integrableOn_rpow_mul_exp_neg_Ioi (s := a) hb).const_mul (Real.exp (|c| / b))).mono'
    (by fun_prop : Measurable fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : b < t)
  have ht0 : 0 < t := hb.trans ht
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _))]
  have hexp_bound : Real.exp (-c / t) ≤ Real.exp (|c| / b) := by
    refine exp_le_exp.2 ?_
    calc
      -c / t ≤ |-c / t| := le_abs_self _
      _ = |c| / t := by rw [abs_div, abs_neg, abs_of_pos ht0]
      _ ≤ |c| / b := div_le_div_of_nonneg_left (abs_nonneg c) hb ht.le
  calc
    t ^ (a - 1) * Real.exp (-t - c / t)
        = t ^ (a - 1) * Real.exp (-t) * Real.exp (-c / t) := by
          rw [show -t - c / t = -t + -(c / t) by ring, exp_add, neg_div, mul_assoc]
    _ ≤ (t ^ (a - 1) * Real.exp (-t)) * Real.exp (|c| / b) :=
          mul_le_mul_of_nonneg_left hexp_bound (mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _))
    _ = Real.exp (|c| / b) * (t ^ (a - 1) * Real.exp (-t)) := by ring

/-- **Sharp integrability classification on `(0, ∞)`**:
`t ↦ t ^ (a - 1) * exp (-t - c / t)` is integrable on `(0, ∞)` if and only if
`0 < c ∨ (c = 0 ∧ 0 < a)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff (a c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi 0) ↔
      0 < c ∨ (c = 0 ∧ 0 < a) := by
  have hcongr : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi 0) ↔
      IntegrableOn (ProbabilityTheory.gigKernel a 2 (2 * c)) (Ioi 0) :=
    integrableOn_congr_fun (fun t ht ↦ rpow_mul_exp_neg_sub_div_eq_gigKernel a c t ht)
      measurableSet_Ioi
  rw [hcongr, ProbabilityTheory.integrableOn_gigKernel_Ioi_iff a 2 (2 * c)]
  constructor
  · rintro (⟨_, h2c⟩ | ⟨h2, _, _⟩ | ⟨_, h2c, ha⟩)
    · exact Or.inl (by linarith)
    · norm_num at h2
    · exact Or.inr ⟨by linarith, ha⟩
  · rintro (hc | ⟨rfl, ha⟩)
    · exact Or.inl ⟨two_pos, by linarith⟩
    · exact Or.inr (Or.inr ⟨two_pos, by ring, ha⟩)

/-- **Sharp integrability classification on `(max b 0, ∞)`**:
`t ↦ t ^ (a - 1) * exp (-t - c / t)` is integrable on `(max b 0, ∞)` if and only if
`0 < b ∨ 0 < c ∨ (c = 0 ∧ 0 < a)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff (a b c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi (max b 0)) ↔
      0 < b ∨ 0 < c ∨ (c = 0 ∧ 0 < a) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right hb, integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (not_lt.2 hb)⟩
  · rw [max_eq_left hb.le]
    exact ⟨fun _ ↦ Or.inl hb, fun _ ↦ integrableOn_rpow_mul_exp_neg_sub_div_Ioi hb⟩

/-- For `0 < c` and `0 ≤ b` (and any `a : ℝ`), `t ^ (a - 1) * exp (-t - c / t)` is integrable on
`(b, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_pos_right {a b c : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi b) :=
  ((integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff a c).2 (Or.inl hc)).mono_set
    (Ioi_subset_Ioi hb)

/-- For `0 < a`, `0 ≤ c`, and `0 ≤ b`, `t ^ (a - 1) * exp (-t - c / t)` is integrable on
`(b, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi b) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff a c).2
      (hc.eq_or_lt.elim (fun h ↦ Or.inr ⟨h.symm, ha⟩) Or.inl)
  exact h0.mono_set (Ioi_subset_Ioi hb)

/-- For `0 ≤ b` under `0 < c ∨ (c = 0 ∧ 0 < a)`, `t ^ (a - 1) * exp (-t - c / t)` is integrable on
`(b, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_nonneg {a b c : ℝ} (hb : 0 ≤ b)
    (h : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi b) :=
  ((integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff a c).2 h).mono_set (Ioi_subset_Ioi hb)

/-- Converse integrability guard on `(0, ∞)`: when `c < 0 ∨ (c = 0 ∧ a ≤ 0)`,
`t ^ (a - 1) * exp (-t - c / t)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero {a c : ℝ}
    (hc : c < 0 ∨ (c = 0 ∧ a ≤ 0)) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi 0) := by
  rw [integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff]
  rintro (hpos | ⟨rfl, ha⟩)
  · rcases hc with hneg | ⟨rfl, _⟩ <;> linarith
  · rcases hc with hneg | ⟨_, hale⟩ <;> linarith

/-- When `b ≤ 0` and `c < 0 ∨ (c = 0 ∧ a ≤ 0)`, `generalizedIncompleteGamma a b c = 0` by
divergence at the origin. -/
theorem generalizedIncompleteGamma_eq_zero_of_nonpos_mid {a b c : ℝ} (hb : b ≤ 0)
    (hc : c < 0 ∨ (c = 0 ∧ a ≤ 0)) : generalizedIncompleteGamma a b c = 0 := by
  rw [generalizedIncompleteGamma_of_nonpos_mid hb, generalizedIncompleteGamma_def, max_self]
  exact integral_undef (not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero hc)

/-- When `b ≤ 0` and `c < 0`, `generalizedIncompleteGamma a b c = 0` by exponential divergence at
the origin. -/
theorem generalizedIncompleteGamma_eq_zero_of_nonpos_mid_of_neg_right {a b c : ℝ} (hb : b ≤ 0)
    (hc : c < 0) : generalizedIncompleteGamma a b c = 0 :=
  generalizedIncompleteGamma_eq_zero_of_nonpos_mid hb (Or.inl hc)

/-- When `a ≤ 0` and `b ≤ 0`, `generalizedIncompleteGamma a b 0 = 0` by power divergence at the
origin. -/
theorem generalizedIncompleteGamma_eq_zero_of_nonpos_left_nonpos_mid_zero {a b : ℝ} (ha : a ≤ 0)
    (hb : b ≤ 0) : generalizedIncompleteGamma a b 0 = 0 :=
  generalizedIncompleteGamma_eq_zero_of_nonpos_mid hb (Or.inr ⟨rfl, ha⟩)

/-! ### Evaluations, positivity, bounds, monotonicity, regularity, and limits -/

/-- `generalizedIncompleteGamma a b c` is nonnegative for all `a, b, c : ℝ`. -/
theorem generalizedIncompleteGamma_nonneg (a b c : ℝ) :
    0 ≤ generalizedIncompleteGamma a b c := by
  rw [generalizedIncompleteGamma_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (rpow_nonneg (lt_of_le_of_lt (le_max_right b 0) ht).le _) (exp_nonneg _)

/-- `regularizedGeneralizedGamma a b c` is nonnegative for all `a, b, c : ℝ`. -/
theorem regularizedGeneralizedGamma_nonneg (a b c : ℝ) :
    0 ≤ regularizedGeneralizedGamma a b c := by
  rcases le_or_gt a 0 with ha | ha
  · rw [regularizedGeneralizedGamma_of_nonpos_left ha]
  · rw [regularizedGeneralizedGamma_of_pos_left ha]
    exact div_nonneg (generalizedIncompleteGamma_nonneg a b c) (Gamma_pos_of_pos ha).le

private lemma setIntegral_rpow_mul_exp_neg_sub_div_pos (a c x : ℝ)
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi x))
    (hx : 0 ≤ x) :
    0 < ∫ t in Ioi x, t ^ (a - 1) * Real.exp (-t - c / t) := by
  have hf : ∀ t ∈ Ioi x, 0 < t ^ (a - 1) * Real.exp (-t - c / t) := fun t ht ↦
    mul_pos (rpow_pos_of_pos (hx.trans_lt ht) _) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf t ht).le
  · have hsup :
        Function.support (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) ∩ Ioi x = Ioi x :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- `generalizedIncompleteGamma a b c` is strictly positive whenever `0 < b`, for EVERY
`a, c : ℝ`. -/
theorem generalizedIncompleteGamma_pos_of_pos_mid {a b c : ℝ} (hb : 0 < b) :
    0 < generalizedIncompleteGamma a b c := by
  rw [generalizedIncompleteGamma_eq_integral hb.le]
  exact setIntegral_rpow_mul_exp_neg_sub_div_pos a c b
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi hb) hb.le

/-- `generalizedIncompleteGamma a b c` is strictly positive whenever `0 < c ∨ (c = 0 ∧ 0 < a)`,
for EVERY `b : ℝ`. -/
theorem generalizedIncompleteGamma_pos {a b c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    0 < generalizedIncompleteGamma a b c := by
  rcases le_or_gt b 0 with hb | hb
  · rw [generalizedIncompleteGamma_of_nonpos_mid hb, generalizedIncompleteGamma_def, max_self]
    exact setIntegral_rpow_mul_exp_neg_sub_div_pos a c 0
      ((integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff a c).2 hc) le_rfl
  · exact generalizedIncompleteGamma_pos_of_pos_mid hb

/-- Complete positivity characterization for `Real.generalizedIncompleteGamma`. -/
theorem generalizedIncompleteGamma_pos_iff (a b c : ℝ) :
    0 < generalizedIncompleteGamma a b c ↔ 0 < b ∨ 0 < c ∨ (c = 0 ∧ 0 < a) := by
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have h0 : generalizedIncompleteGamma a b c = 0 :=
      generalizedIncompleteGamma_eq_zero_of_nonpos_mid hnot.1
        ((lt_or_eq_of_le hnot.2.1).imp_right fun hc0 ↦ ⟨hc0, hnot.2.2 hc0⟩)
    linarith
  · rintro (hb | hc)
    · exact generalizedIncompleteGamma_pos_of_pos_mid hb
    · exact generalizedIncompleteGamma_pos hc

/-- For `0 < a` and `0 < b`, `regularizedGeneralizedGamma a b c` is strictly positive for EVERY
`c : ℝ`. -/
theorem regularizedGeneralizedGamma_pos_of_pos_mid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    0 < regularizedGeneralizedGamma a b c := by
  rw [regularizedGeneralizedGamma_of_pos_left ha]
  exact div_pos (generalizedIncompleteGamma_pos_of_pos_mid hb) (Gamma_pos_of_pos ha)

/-- For `0 < a` and `0 ≤ c`, `regularizedGeneralizedGamma a b c` is strictly positive for EVERY
`b : ℝ`. -/
theorem regularizedGeneralizedGamma_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 < regularizedGeneralizedGamma a b c := by
  rw [regularizedGeneralizedGamma_of_pos_left ha]
  exact div_pos
    (generalizedIncompleteGamma_pos (hc.eq_or_lt.elim (fun h ↦ Or.inr ⟨h.symm, ha⟩) Or.inl))
    (Gamma_pos_of_pos ha)

/-- **Bessel-$K$ evaluation at `b = 0`**: for `0 < c` and every `a : ℝ`,
`Γ(a; 0; c) = 2 * c ^ (a / 2) * K_a(2 * √c)`. -/
theorem generalizedIncompleteGamma_zero_mid_pos {a c : ℝ} (hc : 0 < c) :
    generalizedIncompleteGamma a 0 c = 2 * c ^ (a / 2) * besselK a (2 * √c) := by
  rw [generalizedIncompleteGamma_eq_integral le_rfl]
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t - c / t) =
      ∫ t in Ioi (0 : ℝ), ProbabilityTheory.gigKernel a 2 (2 * c) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      rpow_mul_exp_neg_sub_div_eq_gigKernel a c t ht
  rw [hcongr, ProbabilityTheory.integral_gigKernel_Ioi a two_pos (by positivity),
    ProbabilityTheory.gigNormConst_def]
  have hdiv : (2 * c) / 2 = c := by ring
  have hsqrt : Real.sqrt (2 * (2 * c)) = 2 * √c := by
    rw [show 2 * (2 * c) = 2 ^ 2 * c by ring, sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
  rw [hdiv, hsqrt]

/-- Regularized Bessel-$K$ evaluation at `b = 0`: for `0 < a` and `0 < c`,
`Q(a; 0; c) = 2 / Γ(a) * c ^ (a / 2) * K_a(2 * √c)`. -/
theorem regularizedGeneralizedGamma_zero_mid_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    regularizedGeneralizedGamma a 0 c =
      2 / Gamma a * c ^ (a / 2) * besselK a (2 * √c) := by
  rw [regularizedGeneralizedGamma_of_pos_left ha, generalizedIncompleteGamma_zero_mid_pos hc]
  ring

/-- Monotonicity in the lower cutoff `b`: if `b₁ ≤ b₂` and `0 < b₁ ∨ 0 < c ∨ (c = 0 ∧ 0 < a)`, then
`Γ(a; b₂; c) ≤ Γ(a; b₁; c)`. -/
theorem generalizedIncompleteGamma_anti_mid {a b₁ b₂ c : ℝ} (hb : b₁ ≤ b₂)
    (h : 0 < b₁ ∨ 0 < c ∨ (c = 0 ∧ 0 < a)) :
    generalizedIncompleteGamma a b₂ c ≤ generalizedIncompleteGamma a b₁ c := by
  rw [generalizedIncompleteGamma_def, generalizedIncompleteGamma_def]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi (max b₁ 0)) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff a b₁ c).2 h
  refine setIntegral_mono_set hint ?_ (Ioi_subset_Ioi (max_le_max hb le_rfl)).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (rpow_nonneg (lt_of_le_of_lt (le_max_right b₁ 0) ht).le _) (exp_nonneg _)

/-- When `0 < c ∨ (c = 0 ∧ 0 < a)`, `b ↦ Γ(a; b; c)` is antitone on all of `ℝ`. -/
theorem antitone_generalizedIncompleteGamma_mid {a c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    Antitone (fun b ↦ generalizedIncompleteGamma a b c) := fun _ _ hb ↦
  generalizedIncompleteGamma_anti_mid hb (Or.inr hc)

/-- Regularized monotonicity in the lower cutoff `b`. -/
theorem regularizedGeneralizedGamma_anti_mid {a b₁ b₂ c : ℝ} (hb : b₁ ≤ b₂)
    (h : 0 < b₁ ∨ 0 < c ∨ (c = 0 ∧ 0 < a)) :
    regularizedGeneralizedGamma a b₂ c ≤ regularizedGeneralizedGamma a b₁ c := by
  rcases le_or_gt a 0 with ha | ha
  · rw [regularizedGeneralizedGamma_of_nonpos_left ha,
      regularizedGeneralizedGamma_of_nonpos_left ha]
  · rw [regularizedGeneralizedGamma_of_pos_left ha, regularizedGeneralizedGamma_of_pos_left ha]
    exact div_le_div_of_nonneg_right (generalizedIncompleteGamma_anti_mid hb h)
      (Gamma_pos_of_pos ha).le

/-- Monotonicity in `c`: if `c₁ ≤ c₂` and `0 < b ∨ 0 < c₁ ∨ (c₁ = 0 ∧ 0 < a)`, then
`Γ(a; b; c₂) ≤ Γ(a; b; c₁)`. -/
theorem generalizedIncompleteGamma_anti_right {a b c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : 0 < b ∨ 0 < c₁ ∨ (c₁ = 0 ∧ 0 < a)) :
    generalizedIncompleteGamma a b c₂ ≤ generalizedIncompleteGamma a b c₁ := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₁ / t)) (Ioi (max b 0)) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff a b c₁).2 h
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₂ / t)) (Ioi (max b 0)) := by
    refine (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff a b c₂).2 ?_
    rcases h with hb | hc₁ | ⟨rfl, ha⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl (hc₁.trans_le hc))
    · exact hc.eq_or_lt.elim (fun h0 ↦ Or.inr (Or.inr ⟨h0.symm, ha⟩))
        fun hpos ↦ Or.inr (Or.inl hpos)
  rw [generalizedIncompleteGamma_def, generalizedIncompleteGamma_def]
  refine setIntegral_mono_on h2 h1 measurableSet_Ioi fun t (ht : max b 0 < t) ↦ ?_
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right b 0) ht
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (rpow_nonneg ht0.le _)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hc ht0.le) (-t)

/-- When `0 < b ∨ 0 < a`, `c ↦ Γ(a; b; c)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_generalizedIncompleteGamma_right {a b : ℝ} (h : 0 < b ∨ 0 < a) :
    AntitoneOn (fun c ↦ generalizedIncompleteGamma a b c) (Ici 0) := fun _ hc₁ _ _ hle ↦
  generalizedIncompleteGamma_anti_right hle <|
    h.elim Or.inl fun ha ↦ Or.inr (hc₁.eq_or_lt.elim (fun h0 ↦ Or.inr ⟨h0.symm, ha⟩) Or.inl)

/-- Regularized monotonicity in `c`. -/
theorem regularizedGeneralizedGamma_anti_right {a b c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : 0 < b ∨ 0 < c₁ ∨ (c₁ = 0 ∧ 0 < a)) :
    regularizedGeneralizedGamma a b c₂ ≤ regularizedGeneralizedGamma a b c₁ := by
  rcases le_or_gt a 0 with ha | ha
  · rw [regularizedGeneralizedGamma_of_nonpos_left ha,
      regularizedGeneralizedGamma_of_nonpos_left ha]
  · rw [regularizedGeneralizedGamma_of_pos_left ha, regularizedGeneralizedGamma_of_pos_left ha]
    exact div_le_div_of_nonneg_right (generalizedIncompleteGamma_anti_right hc h)
      (Gamma_pos_of_pos ha).le

/-- Comparison with the `b = 0` Bessel-$K$ value: for `0 ≤ b` and `0 < c ∨ (c = 0 ∧ 0 < a)`,
`Γ(a; b; c) ≤ Γ(a; 0; c)`. -/
theorem generalizedIncompleteGamma_le_zero_mid {a b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    generalizedIncompleteGamma a b c ≤ generalizedIncompleteGamma a 0 c :=
  antitone_generalizedIncompleteGamma_mid hc hb

/-- Comparison with the upper incomplete Gamma function: for `0 ≤ c` and `0 < b ∨ 0 < a`,
`Γ(a; b; c) ≤ Γ(a, b)`. -/
theorem generalizedIncompleteGamma_le_upperIncompleteGamma {a b c : ℝ} (hc : 0 ≤ c)
    (h : 0 < b ∨ 0 < a) :
    generalizedIncompleteGamma a b c ≤ upperIncompleteGamma a b := by
  rw [← generalizedIncompleteGamma_zero_right a b]
  exact generalizedIncompleteGamma_anti_right hc (h.elim Or.inl fun ha ↦ Or.inr (Or.inr ⟨rfl, ha⟩))

/-- Regularized upper bound by `regularizedUpperGamma`: for all `a, b : ℝ` and `0 ≤ c`,
`Q(a; b; c) ≤ Q(a, b)`. -/
theorem regularizedGeneralizedGamma_le_regularizedUpperGamma (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    regularizedGeneralizedGamma a b c ≤ regularizedUpperGamma a b := by
  rcases le_or_gt a 0 with ha | ha
  · rw [regularizedGeneralizedGamma_of_nonpos_left ha, regularizedUpperGamma_of_nonpos_left ha]
  · rw [← regularizedGeneralizedGamma_zero_right a b]
    exact regularizedGeneralizedGamma_anti_right hc (Or.inr (Or.inr ⟨rfl, ha⟩))

/-- `regularizedGeneralizedGamma a b c ≤ 1` for all `a, b : ℝ` and `0 ≤ c`. -/
theorem regularizedGeneralizedGamma_le_one (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    regularizedGeneralizedGamma a b c ≤ 1 :=
  (regularizedGeneralizedGamma_le_regularizedUpperGamma a b hc).trans
    (regularizedUpperGamma_le_one a b)

private lemma generalizedIncompleteGamma_sub_of_pos {a c x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    generalizedIncompleteGamma a y c = generalizedIncompleteGamma a x c -
      ∫ t in x..y, t ^ (a - 1) * Real.exp (-t - c / t) := by
  rw [generalizedIncompleteGamma_eq_integral (hx.le.trans hxy),
    generalizedIncompleteGamma_eq_integral hx.le, intervalIntegral.integral_of_le hxy]
  have hint := integrableOn_rpow_mul_exp_neg_sub_div_Ioi (a := a) (c := c) hx
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hxy))
  rw [Ioc_union_Ioi_eq_Ioi hxy] at hu
  linarith

private lemma continuousOn_rpow_mul_exp_neg_sub_div (a c : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) (Ioi 0) :=
  fun t (ht : 0 < t) ↦
    ((continuousAt_rpow_const t (a - 1) (Or.inl ht.ne')).mul
      (continuous_exp.continuousAt.comp
        ((continuousAt_id.neg).sub (continuousAt_const.div continuousAt_id ht.ne'))))
      |>.continuousWithinAt

/-- For EVERY `a, c : ℝ` and every `0 < b`, `x ↦ Γ(a; x; c)` is differentiable at `b` with
derivative `-(b ^ (a - 1) * exp (-b - c / b))`. -/
theorem hasDerivAt_generalizedIncompleteGamma_mid (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x ↦ generalizedIncompleteGamma a x c)
      (-(b ^ (a - 1) * Real.exp (-b - c / b))) b := by
  let x₀ : ℝ := b / 2
  have hx₀ : 0 < x₀ := half_pos hb
  have hxb : x₀ < b := half_lt_self hb
  have hcont := continuousOn_rpow_mul_exp_neg_sub_div a c
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c / t)) volume x₀ b :=
    (hcont.mono (by rw [uIcc_of_le hxb.le]; exact fun t ht ↦ hx₀.trans_le ht.1)).intervalIntegrable
  have hderiv : HasDerivAt (fun y : ℝ ↦ ∫ t in x₀..y, t ^ (a - 1) * Real.exp (-t - c / t))
      (b ^ (a - 1) * Real.exp (-b - c / b)) b :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi b hb)
      ((continuousAt_rpow_const b (a - 1) (Or.inl hb.ne')).mul
        (continuous_exp.continuousAt.comp
          ((continuousAt_id.neg).sub (continuousAt_const.div continuousAt_id hb.ne'))))
  refine (hderiv.const_sub (generalizedIncompleteGamma a x₀ c)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hxb] with y hy
  exact generalizedIncompleteGamma_sub_of_pos hx₀ hy.le

/-- Derivative formula `deriv (fun x ↦ Γ(a; x; c)) b = -(b ^ (a - 1) * exp (-b - c / b))` for
every `a, c : ℝ` and `0 < b`. -/
theorem deriv_generalizedIncompleteGamma_mid (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    deriv (fun x ↦ generalizedIncompleteGamma a x c) b =
      -(b ^ (a - 1) * Real.exp (-b - c / b)) :=
  (hasDerivAt_generalizedIncompleteGamma_mid a c hb).deriv

/-- For EVERY `a, c : ℝ`, `b ↦ Γ(a; b; c)` is continuous on `(0, ∞)`. -/
theorem continuousOn_generalizedIncompleteGamma_mid_Ioi (a c : ℝ) :
    ContinuousOn (fun b ↦ generalizedIncompleteGamma a b c) (Ioi 0) :=
  fun _ hb ↦ (hasDerivAt_generalizedIncompleteGamma_mid a c hb).continuousAt.continuousWithinAt

/-- For EVERY `a, c : ℝ`, `b ↦ Γ(a; b; c)` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_generalizedIncompleteGamma_mid_Ioi (a c : ℝ) :
    StrictAntiOn (fun b ↦ generalizedIncompleteGamma a b c) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_generalizedIncompleteGamma_mid_Ioi a c) fun b hb ↦ ?_
  rw [interior_Ioi] at hb
  rw [deriv_generalizedIncompleteGamma_mid a c hb]
  exact neg_lt_zero.2 (mul_pos (rpow_pos_of_pos hb _) (exp_pos _))

/-- When `0 < c ∨ (c = 0 ∧ 0 < a)`, `b ↦ Γ(a; b; c)` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_generalizedIncompleteGamma_mid {a c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    StrictAntiOn (fun b ↦ generalizedIncompleteGamma a b c) (Ici 0) := by
  intro b₁ hb₁ b₂ _ hlt
  rcases eq_or_lt_of_le hb₁ with rfl | hb₁pos
  · calc
      generalizedIncompleteGamma a b₂ c
          < generalizedIncompleteGamma a (b₂ / 2) c :=
            strictAntiOn_generalizedIncompleteGamma_mid_Ioi a c (half_pos hlt) hlt
              (half_lt_self hlt)
      _ ≤ generalizedIncompleteGamma a 0 c :=
            generalizedIncompleteGamma_le_zero_mid (half_pos hlt).le hc
  · exact strictAntiOn_generalizedIncompleteGamma_mid_Ioi a c hb₁pos (hb₁pos.trans hlt) hlt

/-- Strict antitonicity in `c`: whenever `0 < b ∨ 0 < a`, `c ↦ Γ(a; b; c)` is strictly antitone
on `[0, ∞)`. -/
theorem strictAntiOn_generalizedIncompleteGamma_right {a b : ℝ} (h : 0 < b ∨ 0 < a) :
    StrictAntiOn (fun c ↦ generalizedIncompleteGamma a b c) (Ici 0) := by
  intro c₁ hc₁ c₂ _ hc
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₁ / t)) (Ioi (max b 0)) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff a b c₁).2 <|
      h.elim Or.inl fun ha ↦ Or.inr (hc₁.eq_or_lt.elim (fun h0 ↦ Or.inr ⟨h0.symm, ha⟩) Or.inl)
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₂ / t)) (Ioi (max b 0)) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_iff a b c₂).2 <|
      h.elim Or.inl fun _ ↦ Or.inr (Or.inl (hc₁.trans_lt hc))
  have hdiff : 0 < ∫ t in Ioi (max b 0),
      (t ^ (a - 1) * Real.exp (-t - c₁ / t) - t ^ (a - 1) * Real.exp (-t - c₂ / t)) := by
    have hpos : ∀ t ∈ Ioi (max b 0),
        0 < t ^ (a - 1) * Real.exp (-t - c₁ / t) - t ^ (a - 1) * Real.exp (-t - c₂ / t) := by
      intro t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_right b 0) ht
      have hexp : Real.exp (-t - c₂ / t) < Real.exp (-t - c₁ / t) :=
        exp_lt_exp.2 (sub_lt_sub_left (div_lt_div_of_pos_right hc ht0) (-t))
      exact sub_pos.2 (mul_lt_mul_of_pos_left hexp (rpow_pos_of_pos ht0 _))
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (h1.sub h2)).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
    · have hsup : Function.support
          ((fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₁ / t)) -
            (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - c₂ / t))) ∩
          Ioi (max b 0) = Ioi (max b 0) := by
        ext t
        simp only [mem_inter_iff, Function.mem_support, Pi.sub_apply, ne_eq]
        exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨(hpos t ht).ne', ht⟩⟩
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  rw [integral_sub h1 h2] at hdiff
  dsimp only
  rw [generalizedIncompleteGamma_def, generalizedIncompleteGamma_def]
  linarith

private lemma generalizedIncompleteGamma_eq_integral_indicator (a b c : ℝ) :
    generalizedIncompleteGamma a b c =
      ∫ t : ℝ, (Ioi (max b 0)).indicator (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - c / u)) t := by
  rw [generalizedIncompleteGamma_def, integral_indicator measurableSet_Ioi]

private lemma tendsto_gig_indicator_ae (a b₀ c₀ : ℝ) :
    ∀ᵐ t ∂volume, Tendsto (fun p : ℝ × ℝ ↦
        (Ioi (max p.1 0)).indicator (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - p.2 / u)) t)
      (𝓝 (b₀, c₀))
      (𝓝 ((Ioi (max b₀ 0)).indicator (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - c₀ / u)) t)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne (max b₀ 0)] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (b₀, c₀), t < max p.1 0 :=
      (continuous_fst.max continuous_const).tendsto (b₀, c₀) |>.eventually (eventually_gt_nhds hlt)
    rw [indicator_of_notMem (not_lt.2 hlt.le)]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [hev] with p hp
    simp only [indicator_of_notMem (show t ∉ Ioi (max p.1 0) from not_lt.2 hp.le)]
  · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (b₀, c₀), max p.1 0 < t :=
      (continuous_fst.max continuous_const).tendsto (b₀, c₀) |>.eventually (eventually_lt_nhds hgt)
    rw [indicator_of_mem hgt]
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ t ^ (a - 1) * Real.exp (-t - p.2 / t)) (b₀, c₀) :=
      continuousAt_const.mul
        (continuous_exp.continuousAt.comp (continuousAt_const.sub (continuousAt_snd.div_const t)))
    refine hcont.tendsto.congr' ?_
    filter_upwards [hev] with p hp
    simp only [indicator_of_mem (show t ∈ Ioi (max p.1 0) from hp)]

/-- Joint continuity of `(b, c) ↦ Γ(a; b; c)` on `(0, ∞) × ℝ` for every `a : ℝ`. -/
theorem continuousOn_generalizedIncompleteGamma_prod_pos_mid (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨b₀, c₀⟩ ⟨(hb₀ : 0 < b₀), _⟩
  let U : Set (ℝ × ℝ) := Ioi (b₀ / 2) ×ˢ Ioo (c₀ - 1) (c₀ + 1)
  have hU : U ∈ 𝓝 (b₀, c₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Ioi_mem_nhds (half_lt_self hb₀))
      (Ioo_mem_nhds (sub_one_lt c₀) (lt_add_one c₀))
  let bound : ℝ → ℝ :=
    (Ioi (b₀ / 2)).indicator (fun t : ℝ ↦ Real.exp ((|c₀| + 1) / (b₀ / 2)) *
      (t ^ (a - 1) * Real.exp (-t)))
  have hbound : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_rpow_mul_exp_neg_Ioi (s := a) (half_pos hb₀)).const_mul _)
  have htend : ContinuousAt (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (b₀, c₀) := by
    rw [ContinuousAt]
    simp_rw [generalizedIncompleteGamma_eq_integral_indicator]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound
      (tendsto_gig_indicator_ae a b₀ c₀)
    · filter_upwards with ⟨b, c⟩
      exact ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - c / u)).indicator
        measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [hU] with ⟨b, c⟩ ⟨(hb : b₀ / 2 < b), hc1, hc2⟩
      dsimp only at hc1 hc2
      filter_upwards with t
      dsimp only [bound]
      by_cases ht : max b 0 < t
      · have ht_half : b₀ / 2 < t := (hb.trans_le (le_max_left b 0)).trans ht
        have ht0 : 0 < t := (half_pos hb₀).trans ht_half
        rw [indicator_of_mem (mem_Ioi.2 ht), Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _)
          (exp_nonneg _)), indicator_of_mem (mem_Ioi.2 ht_half)]
        have hcb : |c| ≤ |c₀| + 1 :=
          abs_le.2 ⟨by linarith [neg_abs_le c₀], by linarith [le_abs_self c₀]⟩
        have hexp : Real.exp (-c / t) ≤ Real.exp ((|c₀| + 1) / (b₀ / 2)) := by
          refine exp_le_exp.2 ?_
          calc
            -c / t ≤ |-c / t| := le_abs_self _
            _ = |c| / t := by rw [abs_div, abs_neg, abs_of_pos ht0]
            _ ≤ (|c₀| + 1) / (b₀ / 2) :=
                  div_le_div₀ (by positivity) hcb (half_pos hb₀) ht_half.le
        calc
          t ^ (a - 1) * Real.exp (-t - c / t)
              = (t ^ (a - 1) * Real.exp (-t)) * Real.exp (-c / t) := by
                rw [show -t - c / t = -t + -(c / t) by ring, exp_add, neg_div, mul_assoc]
          _ ≤ (t ^ (a - 1) * Real.exp (-t)) * Real.exp ((|c₀| + 1) / (b₀ / 2)) :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _))
          _ = Real.exp ((|c₀| + 1) / (b₀ / 2)) * (t ^ (a - 1) * Real.exp (-t)) := by ring
      · rw [indicator_of_notMem (mem_Ioi.not.2 ht), norm_zero]
        by_cases ht_half : b₀ / 2 < t
        · rw [indicator_of_mem (mem_Ioi.2 ht_half)]
          exact mul_nonneg (exp_nonneg _)
            (mul_nonneg (rpow_nonneg ((half_pos hb₀).trans ht_half).le _) (exp_nonneg _))
        · rw [indicator_of_notMem (mem_Ioi.not.2 ht_half)]
  exact htend.continuousWithinAt

/-- Joint continuity of `(b, c) ↦ Γ(a; b; c)` on `ℝ × (0, ∞)` for every `a : ℝ`. -/
theorem continuousOn_generalizedIncompleteGamma_prod_pos_right (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (univ ×ˢ Ioi 0) := by
  intro ⟨b₀, c₀⟩ ⟨_, (hc₀ : 0 < c₀)⟩
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioi (c₀ / 2)
  have hU : U ∈ 𝓝 (b₀, c₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod univ_mem (Ioi_mem_nhds (half_lt_self hc₀))
  let bound : ℝ → ℝ :=
    (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - (c₀ / 2) / t))
  have hbound : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff a (c₀ / 2)).2 (Or.inl (half_pos hc₀)))
  have htend : ContinuousAt (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (b₀, c₀) := by
    rw [ContinuousAt]
    simp_rw [generalizedIncompleteGamma_eq_integral_indicator]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound
      (tendsto_gig_indicator_ae a b₀ c₀)
    · filter_upwards with ⟨b, c⟩
      exact ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - c / u)).indicator
        measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [hU] with ⟨b, c⟩ ⟨_, (hc : c₀ / 2 < c)⟩
      filter_upwards with t
      dsimp only [bound]
      by_cases ht : max b 0 < t
      · have ht0 : 0 < t := lt_of_le_of_lt (le_max_right b 0) ht
        rw [indicator_of_mem (mem_Ioi.2 ht), Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _)
          (exp_nonneg _)), indicator_of_mem (mem_Ioi.2 ht0)]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (rpow_nonneg ht0.le _)
        exact sub_le_sub_left (div_le_div_of_nonneg_right hc.le ht0.le) (-t)
      · rw [indicator_of_notMem (mem_Ioi.not.2 ht), norm_zero]
        by_cases ht0 : 0 < t
        · rw [indicator_of_mem (mem_Ioi.2 ht0)]
          exact mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _)
        · rw [indicator_of_notMem (mem_Ioi.not.2 ht0)]
  exact htend.continuousWithinAt

/-- Joint continuity of `(b, c) ↦ Γ(a; b; c)` on `ℝ × [0, ∞)` whenever `0 < a`. -/
theorem continuousOn_generalizedIncompleteGamma_prod_pos_left {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (univ ×ˢ Ici 0) := by
  intro ⟨b₀, c₀⟩ ⟨_, _⟩
  let bound : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t))
  have hbound : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_rpow_mul_exp_neg_Ioi_of_pos ha le_rfl)
  simp_rw [ContinuousWithinAt, generalizedIncompleteGamma_eq_integral_indicator]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound
    ((tendsto_gig_indicator_ae a b₀ c₀).mono fun t ht ↦ ht.mono_left nhdsWithin_le_nhds)
  · filter_upwards with ⟨b, c⟩
    exact ((by fun_prop : Measurable fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u - c / u)).indicator
      measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ⟨b, c⟩ ⟨_, (hc : 0 ≤ c)⟩
    filter_upwards with t
    by_cases ht : max b 0 < t
    · have ht0 : 0 < t := lt_of_le_of_lt (le_max_right b 0) ht
      rw [indicator_of_mem (mem_Ioi.2 ht), Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _)
        (exp_nonneg _))]
      dsimp only [bound]
      rw [indicator_of_mem (mem_Ioi.2 ht0)]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (rpow_nonneg ht0.le _)
      have hdiv : 0 ≤ c / t := div_nonneg hc ht0.le
      linarith
    · rw [indicator_of_notMem (mem_Ioi.not.2 ht), norm_zero]
      by_cases ht0 : 0 < t
      · dsimp only [bound]
        rw [indicator_of_mem (mem_Ioi.2 ht0)]
        exact mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _)
      · dsimp only [bound]
        rw [indicator_of_notMem (mem_Ioi.not.2 ht0)]

/-- When `0 < c ∨ (c = 0 ∧ 0 < a)`, `b ↦ Γ(a; b; c)` is continuous on all of `ℝ`. -/
theorem continuous_generalizedIncompleteGamma_mid {a c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    Continuous (fun b ↦ generalizedIncompleteGamma a b c) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rcases hc with hcpos | ⟨rfl, ha⟩
  · have hpair : ContinuousAt (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (b₀, c) :=
      (continuousOn_generalizedIncompleteGamma_prod_pos_right a).continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds (mem_prod.2 ⟨mem_univ b₀, mem_Ioi.2 hcpos⟩))
    exact hpair.comp (f := fun b ↦ (b, c)) (continuous_id.prodMk continuous_const).continuousAt
  · simp_rw [generalizedIncompleteGamma_zero_right]
    exact (continuous_upperIncompleteGamma ha).continuousAt

/-- When `0 < c ∨ (c = 0 ∧ 0 < a)`, `b ↦ Γ(a; b; c)` is continuous on `[0, ∞)`. -/
theorem continuousOn_generalizedIncompleteGamma_mid {a c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    ContinuousOn (fun b ↦ generalizedIncompleteGamma a b c) (Ici 0) :=
  (continuous_generalizedIncompleteGamma_mid hc).continuousOn

/-- For EVERY `a : ℝ` and `0 < b`, `c ↦ Γ(a; b; c)` is continuous on all of `ℝ`. -/
theorem continuous_generalizedIncompleteGamma_right_of_pos_mid (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Continuous (fun c ↦ generalizedIncompleteGamma a b c) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  have hpair : ContinuousAt (fun p : ℝ × ℝ ↦ generalizedIncompleteGamma a p.1 p.2) (b, c₀) :=
    (continuousOn_generalizedIncompleteGamma_prod_pos_mid a).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (mem_prod.2 ⟨mem_Ioi.2 hb, mem_univ c₀⟩))
  exact hpair.comp (f := fun c ↦ (b, c)) (continuous_const.prodMk continuous_id).continuousAt

/-- Whenever `0 < b ∨ 0 < a`, `c ↦ Γ(a; b; c)` is continuous on `[0, ∞)`. -/
theorem continuousOn_generalizedIncompleteGamma_right {a b : ℝ} (h : 0 < b ∨ 0 < a) :
    ContinuousOn (fun c ↦ generalizedIncompleteGamma a b c) (Ici 0) := by
  rcases h with hb | ha
  · exact (continuous_generalizedIncompleteGamma_right_of_pos_mid a hb).continuousOn
  · have hpair := continuousOn_generalizedIncompleteGamma_prod_pos_left ha
    exact hpair.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun c hc ↦ ⟨mem_univ b, hc⟩)

/-- Right limit at `b = 0⁺`: whenever `0 < c ∨ (c = 0 ∧ 0 < a)`, `Γ(a; b; c) → Γ(a; 0; c)` as
`b → 0⁺`. -/
theorem tendsto_generalizedIncompleteGamma_mid_right {a c : ℝ} (hc : 0 < c ∨ (c = 0 ∧ 0 < a)) :
    Tendsto (fun b ↦ generalizedIncompleteGamma a b c) (𝓝[>] 0)
      (𝓝 (generalizedIncompleteGamma a 0 c)) :=
  (continuous_generalizedIncompleteGamma_mid hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Tail limit at `+∞`: for EVERY `a, c : ℝ`, `Γ(a; b; c) → 0` as `b → ∞`. -/
theorem tendsto_generalizedIncompleteGamma_mid_atTop (a c : ℝ) :
    Tendsto (fun b ↦ generalizedIncompleteGamma a b c) atTop (𝓝 0) := by
  have htend : Tendsto (fun b : ℝ ↦ ∫ t in (1 : ℝ)..b, t ^ (a - 1) * Real.exp (-t - c / t))
      atTop (𝓝 (generalizedIncompleteGamma a 1 c)) := by
    rw [generalizedIncompleteGamma_eq_integral zero_le_one]
    exact intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_rpow_mul_exp_neg_sub_div_Ioi zero_lt_one) tendsto_id
  have hsub : Tendsto
      (fun b : ℝ ↦ generalizedIncompleteGamma a 1 c -
        ∫ t in (1 : ℝ)..b, t ^ (a - 1) * Real.exp (-t - c / t))
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := generalizedIncompleteGamma a 1 c)).sub htend
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  exact (generalizedIncompleteGamma_sub_of_pos zero_lt_one hb).symm

/-- Regularized right limit at `b = 0⁺`: for every `a : ℝ` and `0 ≤ c`,
`Q(a; b; c) → Q(a; 0; c)` as `b → 0⁺`. -/
theorem tendsto_regularizedGeneralizedGamma_mid_right (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun b ↦ regularizedGeneralizedGamma a b c) (𝓝[>] 0)
      (𝓝 (regularizedGeneralizedGamma a 0 c)) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [regularizedGeneralizedGamma_of_nonpos_left ha]
    exact tendsto_const_nhds.congr
      (fun b ↦ (regularizedGeneralizedGamma_of_nonpos_left ha b c).symm)
  · simp_rw [regularizedGeneralizedGamma_of_pos_left ha]
    exact (tendsto_generalizedIncompleteGamma_mid_right
      (hc.eq_or_lt.elim (fun h ↦ Or.inr ⟨h.symm, ha⟩) Or.inl)).div_const (Gamma a)

/-- Regularized tail limit at `+∞`: for EVERY `a, c : ℝ`, `Q(a; b; c) → 0` as `b → ∞`. -/
theorem tendsto_regularizedGeneralizedGamma_mid_atTop (a c : ℝ) :
    Tendsto (fun b ↦ regularizedGeneralizedGamma a b c) atTop (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · exact tendsto_const_nhds.congr
      (fun b ↦ (regularizedGeneralizedGamma_of_nonpos_left ha b c).symm)
  · simp_rw [regularizedGeneralizedGamma_of_pos_left ha]
    simpa only [zero_div] using
      (tendsto_generalizedIncompleteGamma_mid_atTop a c).div_const (Gamma a)

/-! ### Gaussian scale mixture integrals for Gamma and inverse-Gamma kernels -/

private lemma gamma_kernel_exp_mul_eq_of_pos {ν α c : ℝ} (hca : 0 < c + α) {u : ℝ} (hu : 0 < u) :
    Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (α ^ ν / Gamma ν * (c + α) ^ (1 - ν)) *
        (((c + α) * u) ^ (ν - 1) * Real.exp (-((c + α) * u))) := by
  have hpow : (c + α) ^ (1 - ν) * ((c + α) * u) ^ (ν - 1) = u ^ (ν - 1) := by
    rw [mul_rpow hca.le hu.le, ← mul_assoc, ← rpow_add hca,
      show (1 - ν) + (ν - 1) = 0 by ring, rpow_zero, one_mul]
  have hexp : Real.exp (-c * u) * Real.exp (-α * u) = Real.exp (-((c + α) * u)) := by
    rw [← exp_add]; congr 1; ring
  calc
    Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u))
        = (α ^ ν / Gamma ν) * u ^ (ν - 1) * (Real.exp (-c * u) * Real.exp (-α * u)) := by ring
    _ = (α ^ ν / Gamma ν) * ((c + α) ^ (1 - ν) * ((c + α) * u) ^ (ν - 1)) *
          Real.exp (-((c + α) * u)) := by rw [hpow, hexp]
    _ = (α ^ ν / Gamma ν * (c + α) ^ (1 - ν)) *
          (((c + α) * u) ^ (ν - 1) * Real.exp (-((c + α) * u))) := by ring

/-- Integrability of the tail Gamma-Gaussian scale mixture integrand on `Ioi ξ` for
`0 < ν`, `0 < α`, `-α < c`, and `0 ≤ ξ`. -/
theorem integrableOn_exp_neg_mul_gamma_kernel_Ioi {ν α c ξ : ℝ} (hν : 0 < ν) (hca : 0 < c + α)
    (hξ : 0 ≤ ξ) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)))
      (Ioi ξ) := by
  have hint := (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hν hca hξ).const_mul (α ^ ν / Gamma ν)
  refine IntegrableOn.congr_fun hint (fun u _ ↦ ?_) measurableSet_Ioi
  have hexp : Real.exp (-((c + α) * u)) = Real.exp (-c * u) * Real.exp (-α * u) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Integrability of the truncated Gamma-Gaussian scale mixture integrand on `Ioc 0 ξ` for
`0 < ν`, `0 < α`, `-α < c`, and any `ξ : ℝ`. -/
theorem integrableOn_exp_neg_mul_gamma_kernel_Ioc {ν α c : ℝ} (hν : 0 < ν) (hca : 0 < c + α)
    (ξ : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)))
      (Ioc 0 ξ) :=
  (integrableOn_exp_neg_mul_gamma_kernel_Ioi hν hca le_rfl).mono_set Ioc_subset_Ioi_self

/-- **Truncated Gamma-Gaussian scale mixture integral**: for `0 < α`, `-α < c`, and any
`ν, ξ : ℝ`,
`∫ u in Ioc 0 ξ, exp (-c * u) * (α ^ ν / Γ(ν) * u ^ (ν - 1) * exp (-α * u)) =`
`(1 + c / α) ^ (-ν) * P(ν, (c + α) * ξ)` (converging for `0 < ν` by
`Real.integrableOn_exp_neg_mul_gamma_kernel_Ioc`, with both sides vanishing for `ν ≤ 0`). -/
theorem integral_Ioc_exp_neg_mul_gamma_kernel (ν : ℝ) {α c : ℝ} (hα : 0 < α)
    (hca : 0 < c + α) (ξ : ℝ) :
    ∫ u in Ioc 0 ξ, Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + c / α) ^ (-ν) * TauCeti.regularizedGamma ν ((c + α) * ξ) := by
  rcases le_or_gt ξ 0 with hξ | hξ
  · rw [Ioc_eq_empty (not_lt.2 hξ), setIntegral_empty,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right ν (mul_nonpos_of_nonneg_of_nonpos hca.le hξ),
      mul_zero]
  · have hcongr : ∫ u in Ioc 0 ξ,
        Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
        (α ^ ν / Gamma ν * (c + α) ^ (1 - ν)) *
          ∫ u in (0 : ℝ)..ξ, ((c + α) * u) ^ (ν - 1) * Real.exp (-((c + α) * u)) := by
      rw [intervalIntegral.integral_of_le hξ.le, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        gamma_kernel_exp_mul_eq_of_pos hca hu.1
    have hsub : ∫ u in (0 : ℝ)..ξ, ((c + α) * u) ^ (ν - 1) * Real.exp (-((c + α) * u)) =
        (c + α)⁻¹ * ∫ t in (0 : ℝ)..(c + α) * ξ, t ^ (ν - 1) * Real.exp (-t) := by
      have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := ξ) (c := c + α)
        (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-t)) hca.ne'
      simpa only [mul_zero, smul_eq_mul] using h
    have hpow : (c + α) ^ (1 - ν) * (c + α)⁻¹ = (c + α) ^ (-ν) := by
      rw [← rpow_neg_one (c + α), ← rpow_add hca]
      congr 1; ring
    have hratio : α ^ ν * (c + α) ^ (-ν) = (1 + c / α) ^ (-ν) := by
      have h1 : 1 + c / α = (c + α) / α := by field_simp [hα.ne']; ring
      rw [h1, rpow_neg (div_pos hca hα).le, div_rpow hca.le hα.le, inv_div,
        div_eq_mul_inv, rpow_neg hca.le]
    rw [hcongr, hsub, ← TauCeti.lowerIncompleteGamma_eq_integral (mul_pos hca hξ).le]
    calc
      α ^ ν / Gamma ν * (c + α) ^ (1 - ν) *
          ((c + α)⁻¹ * TauCeti.lowerIncompleteGamma ν ((c + α) * ξ))
          = (α ^ ν * ((c + α) ^ (1 - ν) * (c + α)⁻¹)) *
              (TauCeti.lowerIncompleteGamma ν ((c + α) * ξ) / Gamma ν) := by ring
      _ = (1 + c / α) ^ (-ν) * TauCeti.regularizedGamma ν ((c + α) * ξ) := by
            rw [hpow, hratio, ← TauCeti.regularizedGamma_eq_div]

/-- Open-interval form of `Real.integral_Ioc_exp_neg_mul_gamma_kernel`. -/
theorem integral_Ioo_exp_neg_mul_gamma_kernel (ν : ℝ) {α c : ℝ} (hα : 0 < α)
    (hca : 0 < c + α) (ξ : ℝ) :
    ∫ u in Ioo 0 ξ, Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + c / α) ^ (-ν) * TauCeti.regularizedGamma ν ((c + α) * ξ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_Ioc_exp_neg_mul_gamma_kernel ν hα hca ξ]

/-- Interval-integral form of `Real.integral_Ioc_exp_neg_mul_gamma_kernel` for `0 ≤ ξ`. -/
theorem intervalIntegral_exp_neg_mul_gamma_kernel (ν : ℝ) {α c : ℝ} (hα : 0 < α)
    (hca : 0 < c + α) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ u in (0 : ℝ)..ξ, Real.exp (-c * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + c / α) ^ (-ν) * TauCeti.regularizedGamma ν ((c + α) * ξ) := by
  rw [intervalIntegral.integral_of_le hξ, integral_Ioc_exp_neg_mul_gamma_kernel ν hα hca ξ]

/-- **Truncated Cauchy Gaussian-mixture integral** on `Ioc 0 ξ`: for `0 < α` and any
`ν, r, ξ : ℝ`,
`∫ u in Ioc 0 ξ, exp (-u * r ^ 2) * (α ^ ν / Γ(ν) * u ^ (ν - 1) * exp (-α * u)) =`
`(1 + r ^ 2 / α) ^ (-ν) * P(ν, (r ^ 2 + α) * ξ)`. -/
theorem integral_Ioc_exp_neg_mul_sq_gamma_kernel (ν : ℝ) {α : ℝ} (hα : 0 < α)
    (r ξ : ℝ) :
    ∫ u in Ioc 0 ξ, Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + r ^ 2 / α) ^ (-ν) * TauCeti.regularizedGamma ν ((r ^ 2 + α) * ξ) := by
  have hca : 0 < r ^ 2 + α := by positivity
  have heq : ∫ u in Ioc 0 ξ,
      Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      ∫ u in Ioc 0 ξ,
        Real.exp (-r ^ 2 * u) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) :=
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      rw [show -u * r ^ 2 = -r ^ 2 * u by ring]
  rw [heq, integral_Ioc_exp_neg_mul_gamma_kernel ν hα hca ξ]

/-- Open-interval form of the truncated Cauchy Gaussian-mixture integral. -/
theorem integral_Ioo_exp_neg_mul_sq_gamma_kernel (ν : ℝ) {α : ℝ} (hα : 0 < α)
    (r ξ : ℝ) :
    ∫ u in Ioo 0 ξ, Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + r ^ 2 / α) ^ (-ν) * TauCeti.regularizedGamma ν ((r ^ 2 + α) * ξ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_Ioc_exp_neg_mul_sq_gamma_kernel ν hα r ξ]

/-- Interval-integral form of the truncated Cauchy Gaussian-mixture integral for `0 ≤ ξ`. -/
theorem intervalIntegral_exp_neg_mul_sq_gamma_kernel (ν : ℝ) {α : ℝ} (hα : 0 < α)
    (r : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ u in (0 : ℝ)..ξ, Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + r ^ 2 / α) ^ (-ν) * TauCeti.regularizedGamma ν ((r ^ 2 + α) * ξ) := by
  rw [intervalIntegral.integral_of_le hξ, integral_Ioc_exp_neg_mul_sq_gamma_kernel ν hα r ξ]

/-- **Tail Cauchy Gaussian-mixture integral** on `Ioi ξ` for `0 ≤ ξ`:
`∫ u in Ioi ξ, exp (-u * r ^ 2) * (α ^ ν / Γ(ν) * u ^ (ν - 1) * exp (-α * u)) =`
`(1 + r ^ 2 / α) ^ (-ν) * Q(ν, (r ^ 2 + α) * ξ)`. -/
theorem integral_Ioi_exp_neg_mul_sq_gamma_kernel {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (r : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + r ^ 2 / α) ^ (-ν) * regularizedUpperGamma ν ((r ^ 2 + α) * ξ) := by
  have hca : 0 < r ^ 2 + α := by positivity
  have hcongr : ∫ u in Ioi ξ,
      Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (α ^ ν / Gamma ν) * ∫ u in Ioi ξ, u ^ (ν - 1) * Real.exp (-((r ^ 2 + α) * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Real.exp (-((r ^ 2 + α) * u)) = Real.exp (-u * r ^ 2) * Real.exp (-α * u) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]; ring
  have hratio : α ^ ν * (r ^ 2 + α) ^ (-ν) = (1 + r ^ 2 / α) ^ (-ν) := by
    have h1 : 1 + r ^ 2 / α = (r ^ 2 + α) / α := by field_simp [hα.ne']; ring
    rw [h1, rpow_neg (div_pos hca hα).le, div_rpow hca.le hα.le, inv_div,
      div_eq_mul_inv, rpow_neg hca.le]
  rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul ν hca hξ]
  calc
    α ^ ν / Gamma ν * ((r ^ 2 + α) ^ (-ν) * upperIncompleteGamma ν ((r ^ 2 + α) * ξ))
        = (α ^ ν * (r ^ 2 + α) ^ (-ν)) * (upperIncompleteGamma ν ((r ^ 2 + α) * ξ) / Gamma ν) := by
          ring
    _ = (1 + r ^ 2 / α) ^ (-ν) * regularizedUpperGamma ν ((r ^ 2 + α) * ξ) := by
          rw [hratio, ← regularizedUpperGamma_of_pos_left hν]

/-- **Full Cauchy Gaussian-mixture integral** on `Ioi 0`: for `0 < ν`, `0 < α`, and any `r : ℝ`,
`∫ u in Ioi 0, exp (-u * r ^ 2) * (α ^ ν / Γ(ν) * u ^ (ν - 1) * exp (-α * u)) =`
`(1 + r ^ 2 / α) ^ (-ν)`. -/
theorem integral_Ioi_zero_exp_neg_mul_sq_gamma_kernel {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (r : ℝ) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)) =
      (1 + r ^ 2 / α) ^ (-ν) := by
  rw [integral_Ioi_exp_neg_mul_sq_gamma_kernel hν hα r le_rfl, mul_zero,
    regularizedUpperGamma_zero_right hν, mul_one]

/-- Limit of the truncated Cauchy Gaussian-mixture integral as `ξ → ∞`. -/
theorem tendsto_integral_Ioc_exp_neg_mul_sq_gamma_kernel_atTop {ν α : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (r : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioc 0 ξ,
        Real.exp (-u * r ^ 2) * (α ^ ν / Gamma ν * u ^ (ν - 1) * Real.exp (-α * u)))
      atTop (𝓝 ((1 + r ^ 2 / α) ^ (-ν))) := by
  simp_rw [integral_Ioc_exp_neg_mul_sq_gamma_kernel ν hα r]
  have ht := (TauCeti.tendsto_regularizedGamma_atTop hν).comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < r ^ 2 + α))
  simpa only [Function.comp_apply, id_eq, mul_one] using ht.const_mul ((1 + r ^ 2 / α) ^ (-ν))

private lemma invGamma_sub_image_Ioi {β ξ : ℝ} (hβ : 0 < β) (hξ : 0 < ξ) :
    (fun t : ℝ ↦ β / t) '' Ioi (β / ξ) = Ioo 0 ξ := by
  ext u
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (div_pos hβ hξ).trans ht
    refine ⟨div_pos hβ ht0, ?_⟩
    calc
      β / t < β / (β / ξ) := div_lt_div_of_pos_left hβ (div_pos hβ hξ) ht
      _ = ξ := div_div_cancel₀ hβ.ne'
  · rintro ⟨hu0, huξ⟩
    refine ⟨β / u, ?_, div_div_cancel₀ hβ.ne'⟩
    exact div_lt_div_of_pos_left hβ hu0 huξ

private lemma invGamma_sub_image_Ioi_zero {β : ℝ} (hβ : 0 < β) :
    (fun t : ℝ ↦ β / t) '' Ioi 0 = Ioi 0 := by
  ext u
  simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ div_pos hβ ht,
    fun hu ↦ ⟨β / u, div_pos hβ hu, div_div_cancel₀ hβ.ne'⟩⟩

private lemma hasDerivWithinAt_div_left (β : ℝ) (s : Set ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivWithinAt (fun x : ℝ ↦ β / x) (-(β / t ^ 2)) s t := by
  have h : HasDerivAt (fun x : ℝ ↦ β * x⁻¹) (β * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht).const_mul β
  exact (h.congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ div_eq_mul_inv β x) |>.hasDerivWithinAt

private lemma injOn_div_left_Ioi {β : ℝ} (hβ : 0 < β) : InjOn (fun t : ℝ ↦ β / t) (Ioi 0) :=
  fun t₁ _ t₂ _ heq ↦ by
    have h1 : β / (β / t₁) = β / (β / t₂) := congrArg (β / ·) heq
    rwa [div_div_cancel₀ hβ.ne', div_div_cancel₀ hβ.ne'] at h1

private lemma abs_invGamma_deriv_mul_kernel (ν c : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    |-(β / t ^ 2)| •
        (Real.exp (-c * (β / t)) *
          (β ^ ν / Gamma ν * (β / t) ^ (-ν - 1) * Real.exp (-β / (β / t)))) =
      (Gamma ν)⁻¹ * (t ^ (ν - 1) * Real.exp (-t - (β * c) / t)) := by
  have hpow : β ^ ν * (β / t) ^ (-ν - 1) * (β / t ^ 2) = t ^ (ν - 1) := by
    rw [div_rpow hβ.le ht.le]
    have hβp : β ^ ν * β ^ (-ν - 1) * β = 1 := by
      calc
        β ^ ν * β ^ (-ν - 1) * β = β ^ ν * β ^ (-ν - 1) * β ^ (1 : ℝ) := by rw [rpow_one]
        _ = β ^ (ν + (-ν - 1) + 1) := by rw [rpow_add hβ, rpow_add hβ]
        _ = 1 := by rw [show ν + (-ν - 1) + 1 = 0 by ring, rpow_zero]
    have htp : t ^ (-ν - 1) * t ^ (2 : ℝ) = t ^ (1 - ν) := by
      rw [← rpow_add ht, show -ν - 1 + 2 = 1 - ν by ring]
    calc
      β ^ ν * (β ^ (-ν - 1) / t ^ (-ν - 1)) * (β / t ^ 2)
          = (β ^ ν * β ^ (-ν - 1) * β) / (t ^ (-ν - 1) * t ^ (2 : ℝ)) := by
            rw [rpow_two]; ring
      _ = 1 / t ^ (1 - ν) := by rw [hβp, htp]
      _ = t ^ (ν - 1) := by
            rw [one_div, ← rpow_neg ht.le, show -(1 - ν) = ν - 1 by ring]
  have hexp : Real.exp (-c * (β / t)) * Real.exp (-β / (β / t)) =
      Real.exp (-t - (β * c) / t) := by
    rw [← exp_add, show -β / (β / t) = -(β / (β / t)) by ring, div_div_cancel₀ hβ.ne']
    congr 1; ring
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hβ (sq_pos_of_pos ht))]
  calc
    (β / t ^ 2) * (Real.exp (-c * (β / t)) *
        (β ^ ν / Gamma ν * (β / t) ^ (-ν - 1) * Real.exp (-β / (β / t))))
        = (Gamma ν)⁻¹ * (β ^ ν * (β / t) ^ (-ν - 1) * (β / t ^ 2)) *
            (Real.exp (-c * (β / t)) * Real.exp (-β / (β / t))) := by ring
    _ = (Gamma ν)⁻¹ * (t ^ (ν - 1) * Real.exp (-t - (β * c) / t)) := by
          rw [hpow, hexp]; ring

/-- Unconditional integrability on `Ioc 0 ξ` for the truncated inverse-Gamma Gaussian-mixture
integrand when `0 < β` and `0 < ξ` (for ALL `ν, c : ℝ`). -/
theorem integrableOn_exp_neg_mul_invGamma_kernel_Ioc (ν c : ℝ) {β ξ : ℝ} (hβ : 0 < β)
    (hξ : 0 < ξ) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)))
      (Ioc 0 ξ) := by
  rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc, ← invGamma_sub_image_Ioi hβ hξ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : β / ξ < t) ↦
        hasDerivWithinAt_div_left β (Ioi (β / ξ)) ((div_pos hβ hξ).trans ht).ne')
      ((injOn_div_left_Ioi hβ).mono (Ioi_subset_Ioi (div_pos hβ hξ).le))]
  have hint := (integrableOn_rpow_mul_exp_neg_sub_div_Ioi (a := ν) (c := β * c)
    (div_pos hβ hξ)).const_mul (Gamma ν)⁻¹
  refine IntegrableOn.congr_fun hint (fun t (ht : β / ξ < t) ↦ ?_) measurableSet_Ioi
  exact (abs_invGamma_deriv_mul_kernel ν c hβ ((div_pos hβ hξ).trans ht)).symm

/-- Integrability on `Ioi 0` of the inverse-Gamma Gaussian-mixture integrand for `0 < ν`, `0 < β`,
and `0 ≤ c`. -/
theorem integrableOn_exp_neg_mul_invGamma_kernel_Ioi_zero {ν β c : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hc : 0 ≤ c) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)))
      (Ioi 0) := by
  rw [← invGamma_sub_image_Ioi_zero hβ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : 0 < t) ↦ hasDerivWithinAt_div_left β (Ioi 0) ht.ne') (injOn_div_left_Ioi hβ)]
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-t - (β * c) / t)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_iff ν (β * c)).2 <|
      hc.eq_or_lt.elim (fun h ↦ Or.inr ⟨by rw [← h, mul_zero], hν⟩) fun hpos ↦
        Or.inl (mul_pos hβ hpos)
  exact IntegrableOn.congr_fun (hint0.const_mul (Gamma ν)⁻¹)
    (fun t ht ↦ (abs_invGamma_deriv_mul_kernel ν c hβ ht).symm) measurableSet_Ioi

/-- Integrability on `Ioi ξ` of the tail inverse-Gamma Gaussian-mixture integrand for `0 < ν`,
`0 < β`, `0 ≤ ξ`, and `0 ≤ c`. -/
theorem integrableOn_exp_neg_mul_invGamma_kernel_Ioi {ν β ξ c : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 ≤ ξ) (hc : 0 ≤ c) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)))
      (Ioi ξ) :=
  (integrableOn_exp_neg_mul_invGamma_kernel_Ioi_zero hν hβ hc).mono_set (Ioi_subset_Ioi hξ)

/-- **Truncated inverse-Gamma Gaussian-mixture integral**: for `0 < ν`, `0 < β`, `0 < ξ`, and EVERY
`c : ℝ`,
`∫ u in Ioc 0 ξ, exp (-c * u) * (β ^ ν / Γ(ν) * u ^ (-ν - 1) * exp (-β / u)) =`
`Q(ν; β / ξ; β * c)`. -/
theorem integral_Ioc_exp_neg_mul_invGamma_kernel {ν β ξ : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 < ξ) (c : ℝ) :
    ∫ u in Ioc 0 ξ, Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      regularizedGeneralizedGamma ν (β / ξ) (β * c) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← invGamma_sub_image_Ioi hβ hξ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : β / ξ < t) ↦
        hasDerivWithinAt_div_left β (Ioi (β / ξ)) ((div_pos hβ hξ).trans ht).ne')
      ((injOn_div_left_Ioi hβ).mono (Ioi_subset_Ioi (div_pos hβ hξ).le)),
    setIntegral_congr_fun measurableSet_Ioi
      (fun t (ht : β / ξ < t) ↦ abs_invGamma_deriv_mul_kernel ν c hβ ((div_pos hβ hξ).trans ht)),
    integral_const_mul, ← generalizedIncompleteGamma_eq_integral (div_pos hβ hξ).le,
    regularizedGeneralizedGamma_of_pos_left hν, mul_comm, ← div_eq_mul_inv]

/-- Open-interval form of `Real.integral_Ioc_exp_neg_mul_invGamma_kernel`. -/
theorem integral_Ioo_exp_neg_mul_invGamma_kernel {ν β ξ : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 < ξ) (c : ℝ) :
    ∫ u in Ioo 0 ξ, Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      regularizedGeneralizedGamma ν (β / ξ) (β * c) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_Ioc_exp_neg_mul_invGamma_kernel hν hβ hξ c]

/-- Commuted factor order of `Real.integral_Ioc_exp_neg_mul_invGamma_kernel`. -/
theorem integral_Ioc_invGamma_kernel_mul_exp_neg {ν β ξ : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 < ξ) (c : ℝ) :
    ∫ u in Ioc 0 ξ, (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) * Real.exp (-c * u) =
      regularizedGeneralizedGamma ν (β / ξ) (β * c) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun u _ ↦ mul_comm _ _),
    integral_Ioc_exp_neg_mul_invGamma_kernel hν hβ hξ c]

/-- **Full inverse-Gamma Gaussian-mixture integral on `(0, ∞)`**: for `0 < ν`, `0 < β`, and any
`c : ℝ`,
`∫ u in Ioi 0, exp (-c * u) * (β ^ ν / Γ(ν) * u ^ (-ν - 1) * exp (-β / u)) = Q(ν; 0; β * c)`
(converging for `0 ≤ c` by `Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioi_zero`, with both
sides vanishing for `c < 0`). -/
theorem integral_Ioi_zero_exp_neg_mul_invGamma_kernel {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (c : ℝ) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      regularizedGeneralizedGamma ν 0 (β * c) := by
  rw [← invGamma_sub_image_Ioi_zero hβ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t (ht : 0 < t) ↦ hasDerivWithinAt_div_left β (Ioi 0) ht.ne') (injOn_div_left_Ioi hβ),
    setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ abs_invGamma_deriv_mul_kernel ν c hβ ht),
    integral_const_mul, ← generalizedIncompleteGamma_eq_integral le_rfl,
    regularizedGeneralizedGamma_of_pos_left hν, mul_comm, ← div_eq_mul_inv]

/-- Bessel-$K$ closed form of `Real.integral_Ioi_zero_exp_neg_mul_invGamma_kernel` for `0 < c`. -/
theorem integral_Ioi_zero_exp_neg_mul_invGamma_kernel_eq_besselK {ν β c : ℝ} (hν : 0 < ν)
    (hβ : 0 < β) (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      2 / Gamma ν * (β * c) ^ (ν / 2) * besselK ν (2 * √(β * c)) := by
  rw [integral_Ioi_zero_exp_neg_mul_invGamma_kernel hν hβ c,
    regularizedGeneralizedGamma_zero_mid_pos hν (mul_pos hβ hc)]

private lemma regularizedGeneralizedGamma_zero_mul_norm_sq_eq_matern {E : Type*}
    [NormedAddCommGroup E] {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (h : E) :
    regularizedGeneralizedGamma ν 0 (β * ‖h‖ ^ 2) = maternCorrelation ν (2 * √β) h := by
  by_cases hh : h = 0
  · subst hh
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      regularizedGeneralizedGamma_zero_right, regularizedUpperGamma_zero_right hν,
      maternCorrelation_zero]
  · have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
    rw [regularizedGeneralizedGamma_zero_mid_pos hν (mul_pos hβ (sq_pos_of_pos hnorm)),
      maternCorrelation_of_ne_zero ν (2 * √β) hh]
    have hsqrt : 2 * √(β * ‖h‖ ^ 2) = (2 * √β) * ‖h‖ := by
      rw [sqrt_mul hβ.le, sqrt_sq hnorm.le]; ring
    have hpow : (β * ‖h‖ ^ 2) ^ (ν / 2) = (2 : ℝ) ^ (-ν) * ((2 * √β) * ‖h‖) ^ ν := by
      have h1 : β * ‖h‖ ^ 2 = (√β * ‖h‖) ^ 2 := by
        rw [mul_pow, sq_sqrt hβ.le]
      have h2 : (√β * ‖h‖) ^ ν = (2 : ℝ) ^ (-ν) * ((2 * √β) * ‖h‖) ^ ν := by
        rw [show (2 * √β) * ‖h‖ = 2 * (√β * ‖h‖) by ring,
          mul_rpow zero_le_two (mul_nonneg (sqrt_nonneg β) hnorm.le),
          ← mul_assoc, ← rpow_add two_pos, neg_add_cancel, rpow_zero, one_mul]
      rw [h1, ← rpow_natCast (√β * ‖h‖) 2, ← rpow_mul (mul_nonneg (sqrt_nonneg β) hnorm.le),
        show ((2 : ℕ) : ℝ) * (ν / 2) = ν by push_cast; ring, h2]
    have h2 : (2 : ℝ) ^ (1 - ν) = 2 * (2 : ℝ) ^ (-ν) := by
      rw [show (1 - ν : ℝ) = 1 + (-ν) by ring, rpow_add two_pos, rpow_one]
    rw [hsqrt, hpow, h2]
    ring

/-- **Full inverse-Gamma Gaussian-mixture representation of `Real.maternCorrelation`**: for any
normed additive commutative group `E`, `0 < ν`, `0 < β`, and `h : E`,
`∫ u in Ioi 0, exp (-u * ‖h‖ ^ 2) * (β ^ ν / Γ(ν) * u ^ (-ν - 1) * exp (-β / u)) =`
`maternCorrelation ν (2 * √β) h`. -/
theorem integral_Ioi_zero_exp_neg_norm_sq_mul_invGamma_kernel
    {E : Type*} [NormedAddCommGroup E] {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (h : E) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * ‖h‖ ^ 2) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      maternCorrelation ν (2 * √β) h := by
  have heq : ∫ u in Ioi (0 : ℝ),
      Real.exp (-u * ‖h‖ ^ 2) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      ∫ u in Ioi (0 : ℝ),
        Real.exp (-‖h‖ ^ 2 * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show -u * ‖h‖ ^ 2 = -‖h‖ ^ 2 * u by ring]
  rw [heq, integral_Ioi_zero_exp_neg_mul_invGamma_kernel hν hβ (‖h‖ ^ 2),
    regularizedGeneralizedGamma_zero_mul_norm_sq_eq_matern hν hβ h]

/-- Specialization at `β = 1 / (4 * α ^ 2)` (`0 < α`):
`∫ u in Ioi 0, exp (-u * ‖h‖ ^ 2) * ((1 / (4 * α ^ 2)) ^ ν / Γ(ν) * u ^ (-ν - 1) *`
`exp (-(1 / (4 * α ^ 2)) / u)) = maternCorrelation ν α⁻¹ h`. -/
theorem integral_Ioi_zero_exp_neg_norm_sq_mul_invGamma_kernel_inv_four_sq
    {E : Type*} [NormedAddCommGroup E] {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (h : E) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u * ‖h‖ ^ 2) *
        ((1 / (4 * α ^ 2)) ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-(1 / (4 * α ^ 2)) / u)) =
      maternCorrelation ν α⁻¹ h := by
  have h2s : 2 * √(1 / (4 * α ^ 2)) = α⁻¹ := by
    rw [show 1 / (4 * α ^ 2) = (2 * α)⁻¹ ^ 2 by ring, sqrt_sq (by positivity)]
    field_simp [hα.ne']
  rw [integral_Ioi_zero_exp_neg_norm_sq_mul_invGamma_kernel hν (by positivity) h, h2s]

/-- **Tail inverse-Gamma Gaussian-mixture integral on `Ioi ξ`**: for `0 < ν`, `0 < β`, `0 < ξ`,
and `0 ≤ c`,
`∫ u in Ioi ξ, exp (-c * u) * (β ^ ν / Γ(ν) * u ^ (-ν - 1) * exp (-β / u)) =`
`Q(ν; 0; β * c) - Q(ν; β / ξ; β * c)`. -/
theorem integral_Ioi_exp_neg_mul_invGamma_kernel {ν β ξ c : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 < ξ) (hc : 0 ≤ c) :
    ∫ u in Ioi ξ, Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      regularizedGeneralizedGamma ν 0 (β * c) -
        regularizedGeneralizedGamma ν (β / ξ) (β * c) := by
  have hint0 := integrableOn_exp_neg_mul_invGamma_kernel_Ioi_zero hν hβ hc
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi hξ.le))
  rw [Ioc_union_Ioi_eq_Ioi hξ.le, integral_Ioi_zero_exp_neg_mul_invGamma_kernel hν hβ c,
    integral_Ioc_exp_neg_mul_invGamma_kernel hν hβ hξ c] at hu
  linarith

/-- Closed-interval `Ici ξ` form of `Real.integral_Ioi_exp_neg_mul_invGamma_kernel`. -/
theorem integral_Ici_exp_neg_mul_invGamma_kernel {ν β ξ c : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hξ : 0 < ξ) (hc : 0 ≤ c) :
    ∫ u in Ici ξ, Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      regularizedGeneralizedGamma ν 0 (β * c) -
        regularizedGeneralizedGamma ν (β / ξ) (β * c) := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_Ioi_exp_neg_mul_invGamma_kernel hν hβ hξ hc]

/-- **Tail inverse-Gamma Matérn integral on `Ioi ξ`**: for any normed additive commutative group
`E`, `0 < ν`, `0 < β`, `0 < ξ`, and `h : E`,
`∫ u in Ioi ξ, exp (-u * ‖h‖ ^ 2) * (β ^ ν / Γ(ν) * u ^ (-ν - 1) * exp (-β / u)) =`
`maternCorrelation ν (2 * √β) h - Q(ν; β / ξ; β * ‖h‖ ^ 2)`. -/
theorem integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel
    {E : Type*} [NormedAddCommGroup E] {ν β ξ : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hξ : 0 < ξ)
    (h : E) :
    ∫ u in Ioi ξ,
        Real.exp (-u * ‖h‖ ^ 2) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      maternCorrelation ν (2 * √β) h - regularizedGeneralizedGamma ν (β / ξ) (β * ‖h‖ ^ 2) := by
  have heq : ∫ u in Ioi ξ,
      Real.exp (-u * ‖h‖ ^ 2) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) =
      ∫ u in Ioi ξ,
        Real.exp (-‖h‖ ^ 2 * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show -u * ‖h‖ ^ 2 = -‖h‖ ^ 2 * u by ring]
  rw [heq, integral_Ioi_exp_neg_mul_invGamma_kernel hν hβ hξ (sq_nonneg ‖h‖),
    regularizedGeneralizedGamma_zero_mul_norm_sq_eq_matern hν hβ h]

/-- Tail inverse-Gamma Matérn integral at `β = 1 / (4 * α ^ 2)` (`0 < α`). -/
theorem integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel_inv_four_sq
    {E : Type*} [NormedAddCommGroup E] {ν α ξ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hξ : 0 < ξ)
    (h : E) :
    ∫ u in Ioi ξ, Real.exp (-u * ‖h‖ ^ 2) *
        ((1 / (4 * α ^ 2)) ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-(1 / (4 * α ^ 2)) / u)) =
      maternCorrelation ν α⁻¹ h -
        regularizedGeneralizedGamma ν (1 / (4 * ξ * α ^ 2)) (‖h‖ ^ 2 / (4 * α ^ 2)) := by
  have h2s : 2 * √(1 / (4 * α ^ 2)) = α⁻¹ := by
    rw [show 1 / (4 * α ^ 2) = (2 * α)⁻¹ ^ 2 by ring, sqrt_sq (by positivity)]
    field_simp [hα.ne']
  rw [integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel hν (by positivity) hξ h, h2s,
    show 1 / (4 * α ^ 2) / ξ = 1 / (4 * ξ * α ^ 2) by ring,
    show 1 / (4 * α ^ 2) * ‖h‖ ^ 2 = ‖h‖ ^ 2 / (4 * α ^ 2) by ring]

/-- Limit of the truncated inverse-Gamma Gaussian-mixture integral as `ξ → ∞`. -/
theorem tendsto_integral_Ioc_exp_neg_mul_invGamma_kernel_atTop {ν β c : ℝ} (hν : 0 < ν)
    (hβ : 0 < β) (hc : 0 ≤ c) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioc 0 ξ,
        Real.exp (-c * u) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)))
      atTop (𝓝 (regularizedGeneralizedGamma ν 0 (β * c))) := by
  have hdiv : Tendsto (fun ξ : ℝ ↦ β / ξ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hξ ↦ div_pos hβ hξ)
  have ht := (tendsto_regularizedGeneralizedGamma_mid_right ν (mul_nonneg hβ.le hc)).comp hdiv
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  exact (integral_Ioc_exp_neg_mul_invGamma_kernel hν hβ hξ c).symm

/-- Limit of the truncated inverse-Gamma Matérn Gaussian-mixture integral as `ξ → ∞`. -/
theorem tendsto_integral_Ioc_exp_neg_norm_sq_mul_invGamma_kernel_atTop
    {E : Type*} [NormedAddCommGroup E] {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (h : E) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioc 0 ξ,
        Real.exp (-u * ‖h‖ ^ 2) * (β ^ ν / Gamma ν * u ^ (-ν - 1) * Real.exp (-β / u)))
      atTop (𝓝 (maternCorrelation ν (2 * √β) h)) := by
  have ht := tendsto_integral_Ioc_exp_neg_mul_invGamma_kernel_atTop hν hβ (sq_nonneg ‖h‖)
  rw [regularizedGeneralizedGamma_zero_mul_norm_sq_eq_matern hν hβ h] at ht
  refine ht.congr' (Eventually.of_forall fun ξ ↦ setIntegral_congr_fun measurableSet_Ioc
    fun u _ ↦ by rw [show -‖h‖ ^ 2 * u = -u * ‖h‖ ^ 2 by ring])

/-! ### Concrete evaluation and non-vacuity witnesses -/

/-- Positive integrability witness on `(0, ∞)` at `c = 1` for EVERY `a : ℝ`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_one (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t - 1 / t)) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_sub_div_Ioi_of_pos_right zero_lt_one le_rfl

/-- Boundary non-integrability witness on `(0, ∞)` at `a = 0, c = 0`. -/
theorem not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_zero :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t - 0 / t)) (Ioi 0) :=
  not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero (Or.inr ⟨rfl, le_rfl⟩)

/-- Negative-argument non-integrability witness on `(0, ∞)` at `a = 1, c = -1`. -/
theorem not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero_neg :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t - (-1) / t)) (Ioi 0) :=
  not_integrableOn_rpow_mul_exp_neg_sub_div_Ioi_zero (Or.inl (by norm_num))

/-- Closed-form Bessel-$K_{1/2}$ evaluation: for `0 < c`, `Γ(1/2; 0; c) = √π * exp (-2 * √c)`. -/
theorem generalizedIncompleteGamma_one_half_zero {c : ℝ} (hc : 0 < c) :
    generalizedIncompleteGamma (1 / 2) 0 c = √π * Real.exp (-2 * √c) := by
  have h2c : 0 < 2 * √c := by positivity
  rw [generalizedIncompleteGamma_zero_mid_pos hc, besselK_one_half h2c]
  have hsqrt : √(π / (2 * (2 * √c))) = √π / (2 * √(√c)) := by
    rw [sqrt_div pi_pos.le, show 2 * (2 * √c) = 2 ^ 2 * √c by ring,
      sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
  have hpow : c ^ ((1 / 2 : ℝ) / 2) = √(√c) := by
    rw [show ((1 / 2 : ℝ) / 2) = 1 / 2 * (1 / 2) by norm_num, rpow_mul hc.le,
      ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  rw [hsqrt, hpow]
  field_simp [(sqrt_pos.mpr (sqrt_pos.mpr hc)).ne']

/-- Closed-form regularized evaluation at `a = 1 / 2, b = 0`: for `0 ≤ c`,
`Q(1/2; 0; c) = exp (-2 * √c)`. -/
theorem regularizedGeneralizedGamma_one_half_zero {c : ℝ} (hc : 0 ≤ c) :
    regularizedGeneralizedGamma (1 / 2) 0 c = Real.exp (-2 * √c) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · rw [regularizedGeneralizedGamma_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
      generalizedIncompleteGamma_one_half_zero hcpos, Gamma_one_half_eq,
      mul_div_cancel_left₀ _ (sqrt_pos.mpr pi_pos).ne']

/-- Non-positive-order, negative-`c` positivity witness at `b = 1`:
`0 < generalizedIncompleteGamma 0 1 (-1)`. -/
theorem generalizedIncompleteGamma_zero_one_neg_pos :
    0 < generalizedIncompleteGamma 0 1 (-1) :=
  generalizedIncompleteGamma_pos_of_pos_mid zero_lt_one

/-- Strict antitonicity witness in `b`:
`generalizedIncompleteGamma 1 1 1 < generalizedIncompleteGamma 1 0 1`. -/
theorem generalizedIncompleteGamma_one_one_one_lt_zero :
    generalizedIncompleteGamma 1 1 1 < generalizedIncompleteGamma 1 0 1 :=
  strictAntiOn_generalizedIncompleteGamma_mid (Or.inl zero_lt_one)
    (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one

/-- Strict antitonicity witness in `c`:
`generalizedIncompleteGamma 1 0 1 < generalizedIncompleteGamma 1 0 0`. -/
theorem generalizedIncompleteGamma_one_zero_one_lt_zero :
    generalizedIncompleteGamma 1 0 1 < generalizedIncompleteGamma 1 0 0 :=
  strictAntiOn_generalizedIncompleteGamma_right (Or.inr zero_lt_one)
    (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one

end Real

end
