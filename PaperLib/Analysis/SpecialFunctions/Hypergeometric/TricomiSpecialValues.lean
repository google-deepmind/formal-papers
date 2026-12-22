module

public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Special Values and Unit-Interval Representation of Tricomi's `U`

This module establishes the unit-interval Euler-type integral representation of Tricomi's
confluent hypergeometric function `Complex.tricomiU` on the positive real half-line, its
closed-form specializations to the complementary error function `TauCeti.Real.erfc` at
`(1 / 2, 1 / 2)`, the scaled and unnormalized upper incomplete Gamma functions
`Real.scaledUpperGamma` and `Real.upperIncompleteGamma` at `a = 1`, and the elementary power
law at `b = a + 1`. All results are proved under standard Lean axioms.

## Main declarations

* `Real.tricomiU_ofReal_eq_ofReal_integral`, `Real.tricomiU_ofReal_im`,
  `Real.tricomiU_ofReal_re_eq_integral`, `Real.tricomiU_pos`: positive-real Laplace integral
  representation, reality, and strict positivity of `Complex.tricomiU a b x` for `0 < a` and
  `0 < x`.
* `Real.integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div`,
  `Real.integral_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_eq_tricomiU`: unit-interval integral
  representation `∫ v in Ioo 0 1, (1 - v) ^ (a - 1) * v ^ (-b) * exp (-z / v)` for `0 < a` and
  `0 < z`.
* `Real.tricomiU_add_one_middle`: real-axis closed form `(tricomiU a (a + 1) x).re = x ^ (-a)` for
  all `a : ℝ` and `0 < x`.
* `Real.exp_neg_mul_tricomiU_half_half`, `Real.tricomiU_half_half_eq_erfc`,
  `Real.tricomiU_ofReal_half_half_eq_erfc`: complementary error function identity
  `tricomiU (1 / 2) (1 / 2) x = √π * exp x * erfc (√x)` for `0 < x`.
* `Real.tricomiU_one_left_eq_scaledUpperGamma`,
  `Real.tricomiU_ofReal_one_left_eq_scaledUpperGamma`, `Real.exp_neg_mul_tricomiU_one_left`,
  `Real.tricomiU_one_left_eq_upperIncompleteGamma`: incomplete Gamma evaluations
  `tricomiU 1 b x = exp x * scaledUpperGamma (b - 1) x` for all `b : ℝ` and `0 < x`.
* `Real.tricomiU_one_two_at_one`, `Real.integral_Ioo_inv_sq_exp_neg_div_at_one`,
  `Real.tricomiU_one_one_at_one`, `Real.tricomiU_half_half_at_one`,
  `Real.not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_nonpos_left`,
  `Real.not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_zero_right`,
  `Real.not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_neg_right`: concrete evaluations
  and boundary non-integrability results.

## References

* Malte Henkel, Stoimen Stoimenov, *Critical ageing correlators from Schrödinger-invariance*,
  arXiv:2505.22301 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real Nat

namespace Real

/-! ### Part 1: Real Laplace and unit-interval integral representations -/

private lemma one_add_rpow_le_exp_mul {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
      Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]
  · let s : ℝ := r / c
    have hs : 0 < s := div_pos hr hc
    let M : ℝ := max 1 s⁻¹
    have hM1 : 1 ≤ M := le_max_left 1 s⁻¹
    have hMs : s⁻¹ ≤ M := le_max_right 1 s⁻¹
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M ^ c, Real.rpow_pos_of_pos hM_pos c, fun t ht ↦ ?_⟩
    have hlin : 1 + t ≤ M * Real.exp (s * t) := by
      have h1 : 1 + t ≤ M * (s * t + 1) := by
        have hst : t = s⁻¹ * (s * t) := by field_simp [hs.ne']
        have hmul := mul_le_mul_of_nonneg_right hMs (by positivity : 0 ≤ s * t)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * t)) hM_pos.le)
    calc
      (1 + t) ^ c ≤ (M * Real.exp (s * t)) ^ c := Real.rpow_le_rpow (by linarith) hlin hc.le
      _ = M ^ c * (Real.exp (s * t)) ^ c := Real.mul_rpow hM_pos.le (Real.exp_pos _).le
      _ = M ^ c * Real.exp (r * t) := by
          rw [← Real.exp_mul]; congr 2; dsimp [s]; field_simp [hc.ne']

private lemma integrableOn_real_tricomi_integrand {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ}
    (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := one_add_rpow_le_exp_mul (half_pos hx) (b - a - 1)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1))
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) (Ioi 0) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne')).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : 0 < t) ↦
          Or.inl (by change (1 : ℝ) + t ≠ 0; linarith))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos ha (half_pos hx) le_rfl).const_mul
    C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)
        ≤ Real.exp (-x * t) * t ^ (a - 1) * (C * Real.exp (x / 2 * t)) := by
          gcongr; exact hbound t ht
    _ = C * (t ^ (a - 1) * (Real.exp (-x * t) * Real.exp (x / 2 * t))) := by ring
    _ = C * (t ^ (a - 1) * Real.exp (-(x / 2 * t))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma tricomi_integrand_ofReal_eq (a b x : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) =
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
  have h1 : Complex.exp (-(x : ℂ) * t) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
  have h3 : (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) = (((1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith : 0 ≤ 1 + t)]; push_cast; rfl
  rw [h1, h2, h3]; push_cast; rfl

/-- Complex-valued Laplace integral representation of `Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)`
for `0 < a`, any `b : ℝ`, and `0 < x`, showing that its value is real. -/
theorem tricomiU_ofReal_eq_ofReal_integral {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ) =
      (((Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) :
        ℂ) := by
  have haC : (0 : ℝ) < (a : ℂ).re := by simpa using ha
  have hxC : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  have hre : ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) :
        ℂ) := integral_ofReal
  rw [Complex.tricomiU_eq_kummerU haC (b : ℂ) hxC, Complex.kummerU_def, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv,
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ tricomi_integrand_ofReal_eq a b x ht),
    hre, ← Complex.ofReal_mul]

/-- On the positive real half-line with `0 < a` and `b : ℝ`, `Complex.tricomiU a b x` has
vanishing imaginary part. -/
theorem tricomiU_ofReal_im {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  rw [tricomiU_ofReal_eq_ofReal_integral ha b hx, Complex.ofReal_im]

/-- Real Laplace integral representation of `(Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).re` for
`0 < a`, any `b : ℝ`, and `0 < x`. -/
theorem tricomiU_ofReal_re_eq_integral {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).re =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) := by
  rw [tricomiU_ofReal_eq_ofReal_integral ha b hx, Complex.ofReal_re]

/-- Strict positivity of `(Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).re` for `0 < a`, any
`b : ℝ`, and `0 < x`. -/
theorem tricomiU_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (Complex.tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).re := by
  have haC : (0 : ℝ) < (a : ℂ).re := by simpa using ha
  have hxC : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  rw [Complex.tricomiU_eq_kummerU haC (b : ℂ) hxC]
  exact Complex.kummerU_ofReal_re_pos ha b hx

private lemma bijOn_one_add_inv_Ioi_Ioo :
    BijOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun t (ht : 0 < t) ↦ ?_, fun t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) h ↦ ?_,
    fun v ⟨hv0, hv1⟩ ↦ ?_⟩
  · exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  · have h1 : 1 + t₁ = 1 + t₂ := inv_injective h
    linarith
  · refine ⟨v⁻¹ - 1, sub_pos.mpr (one_lt_inv₀ hv0 |>.mpr hv1), ?_⟩
    simp only [add_sub_cancel, inv_inv]

private lemma hasDerivWithinAt_one_add_inv {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun x : ℝ ↦ (1 + x)⁻¹) (-(1 + t) ^ (-2 : ℝ)) (Ioi 0) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add (1 : ℝ)).fun_inv h1t.ne'
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1t.le, Real.rpow_natCast]
  ring

private lemma unit_interval_subst_integrand_eq (a b z : ℝ) {t : ℝ} (ht : 0 < t) :
    |-(1 + t) ^ (-2 : ℝ)| •
        ((1 - (1 + t)⁻¹) ^ (a - 1) * ((1 + t)⁻¹) ^ (-b) * Real.exp (-z / (1 + t)⁻¹)) =
      Real.exp (-z) * (Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
  have h1t : 0 < 1 + t := by linarith
  have habs : |-(1 + t) ^ (-2 : ℝ)| = (1 + t) ^ (-2 : ℝ) := by
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos h1t _)]
  have hsub : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
  have hpow1 : (t / (1 + t)) ^ (a - 1) = t ^ (a - 1) * (1 + t) ^ (1 - a) := by
    rw [Real.div_rpow ht.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le, neg_sub]
  have hpow2 : ((1 + t)⁻¹) ^ (-b) = (1 + t) ^ b := by
    rw [Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le, neg_neg]
  have hexp : Real.exp (-z / (1 + t)⁻¹) = Real.exp (-z) * Real.exp (-z * t) := by
    rw [div_inv_eq_mul, ← Real.exp_add]; congr 1; ring
  have hpow_tot : (1 + t) ^ (-2 : ℝ) * (1 + t) ^ (1 - a) * (1 + t) ^ b =
      (1 + t) ^ (b - a - 1) := by
    rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]
    congr 1; ring
  rw [smul_eq_mul, habs, hsub, hpow1, hpow2, hexp]
  calc
    (1 + t) ^ (-2 : ℝ) * (t ^ (a - 1) * (1 + t) ^ (1 - a) * (1 + t) ^ b *
        (Real.exp (-z) * Real.exp (-z * t)))
        = Real.exp (-z) * (Real.exp (-z * t) * t ^ (a - 1) *
            ((1 + t) ^ (-2 : ℝ) * (1 + t) ^ (1 - a) * (1 + t) ^ b)) := by ring
    _ = Real.exp (-z) * (Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) := by
        rw [hpow_tot]

/-- Integrability on `(0, 1)` of `(1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v)` for
`0 < a`, any `b : ℝ`, and `0 < z`. -/
theorem integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div {a : ℝ} (ha : 0 < a) (b : ℝ)
    {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v))
      (Ioo (0 : ℝ) 1) := by
  rw [← bijOn_one_add_inv_Ioi_Ioo.image_eq]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ hasDerivWithinAt_one_add_inv ht) bijOn_one_add_inv_Ioi_Ioo.injOn]
  exact IntegrableOn.congr_fun
    ((integrableOn_real_tricomi_integrand ha b hz).const_mul (Real.exp (-z)))
    (fun t ht ↦ (unit_interval_subst_integrand_eq a b z ht).symm) measurableSet_Ioi

/-- Unit-interval integral representation of Tricomi's confluent hypergeometric function (DLMF
13.4.4 / Prudnikov 2.3.6.9): for `0 < a`, any `b : ℝ`, and `0 < z`,
`∫ v in Ioo 0 1, (1 - v) ^ (a - 1) * v ^ (-b) * exp (-z / v) =`
`Gamma a * exp (-z) * (Complex.tricomiU a b z).re`. -/
theorem integral_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_eq_tricomiU {a : ℝ} (ha : 0 < a) (b : ℝ)
    {z : ℝ} (hz : 0 < z) :
    ∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v) =
      Real.Gamma a * Real.exp (-z) * (Complex.tricomiU (a : ℂ) (b : ℂ) (z : ℂ)).re := by
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [← bijOn_one_add_inv_Ioi_Ioo.image_eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t ht ↦ hasDerivWithinAt_one_add_inv ht) bijOn_one_add_inv_Ioi_Ioo.injOn]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        |-(1 + t) ^ (-2 : ℝ)| •
          ((1 - (1 + t)⁻¹) ^ (a - 1) * ((1 + t)⁻¹) ^ (-b) * Real.exp (-z / (1 + t)⁻¹)) =
      Real.exp (-z) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun _ ht ↦ unit_interval_subst_integrand_eq a b z ht)
  rw [hcongr, tricomiU_ofReal_re_eq_integral ha b hz]
  field_simp [hΓ]

/-! ### Part 2: Closed-form specializations -/

/-- Real-axis specialization `U(a, a + 1; x) = x ^ (-a)` for all `a : ℝ` and `0 < x`. -/
theorem tricomiU_add_one_middle (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (a : ℂ) ((a + 1 : ℝ) : ℂ) (x : ℂ)).re = x ^ (-a) := by
  have hxC : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  have h := Complex.tricomiU_add_one_middle (a : ℂ) hxC
  rw [Complex.ofReal_add, Complex.ofReal_one, h, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hx.le, Complex.ofReal_re]

/-- Exponential-scaled complementary error function specialization (DLMF 13.6.7): for `0 < x`,
`exp (-x) * (Complex.tricomiU (1 / 2) (1 / 2) x).re = √π * erfc (√x)`. -/
theorem exp_neg_mul_tricomiU_half_half {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (x : ℂ)).re =
      Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt x) := by
  let f : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re -
      Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt u)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f 0 u := by
    intro u (hu : 0 < u)
    have huC : (0 : ℝ) < (u : ℂ).re := by simpa using hu
    have hd_U_c : HasDerivAt (fun w : ℝ ↦ Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (w : ℂ))
        (-(1 / 2 : ℂ) * Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)) u :=
      (Complex.hasDerivAt_tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) huC).comp_ofReal
    have hd_U : HasDerivAt (fun w : ℝ ↦ (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (w : ℂ)).re)
        (-(1 / 2 : ℝ) *
          (Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re) u := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd_U_c
      refine hre.congr_deriv ?_
      change (-(1 / 2 : ℂ) * Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re = _
      simp [Complex.mul_re]
    have hd_exp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have hd_prod := hd_exp.mul hd_U
    have hd_erfc : HasDerivAt (fun w : ℝ ↦ Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt w))
        (-Real.exp (-u) * (Real.sqrt u)⁻¹) u := by
      have h1 := (TauCeti.Real.hasDerivAt_erfc (Real.sqrt u)).comp u (hasDerivAt_sqrt hu.ne')
      refine (h1.const_mul (Real.sqrt Real.pi)).congr_deriv ?_
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [Real.sq_sqrt hu.le]
      field_simp [hpi]
    refine (hd_prod.sub hd_erfc).congr_deriv ?_
    have hcontig := congrArg Complex.re
      (Complex.tricomiU_add_one_middle_sub (1 / 2 : ℂ) (1 / 2 : ℂ) huC)
    have hmid : (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 + 1 : ℂ) (u : ℂ)).re =
        (Real.sqrt u)⁻¹ := by
      have hm := tricomiU_add_one_middle (1 / 2 : ℝ) hu
      rw [show ((1 / 2 + 1 : ℝ) : ℂ) = (1 / 2 : ℂ) + 1 by push_cast; rfl] at hm
      rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at hm
      rw [hm, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    have hsum : (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re +
        (1 / 2 : ℝ) * (Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re =
        (Real.sqrt u)⁻¹ := by
      rw [Complex.sub_re, show ((1 / 2 : ℂ) *
        Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re =
        (1 / 2 : ℝ) * (Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re by
        simp [Complex.mul_re]] at hcontig
      linarith
    calc
      -Real.exp (-u) * (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re +
          Real.exp (-u) * (-(1 / 2 : ℝ) *
            (Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re) -
          (-Real.exp (-u) * (Real.sqrt u)⁻¹)
          = Real.exp (-u) * ((Real.sqrt u)⁻¹ -
              ((Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re +
                (1 / 2 : ℝ) * (Complex.tricomiU (1 / 2 + 1) (1 / 2 + 1) (u : ℂ)).re)) := by
              ring
      _ = 0 := by rw [hsum, sub_self, mul_zero]
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hU_lim : Tendsto (fun u : ℝ ↦ (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re)
        atTop (𝓝 0) := by
      have h1 := Complex.tendsto_cpow_mul_tricomiU_ofReal_atTop (1 / 2 : ℂ) (1 / 2 : ℂ)
      have h2 : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (-(1 / 2 : ℂ))) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun u : ℝ ↦ (Real.sqrt u)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        have hre : Tendsto (fun u : ℝ ↦ (((Real.sqrt u)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt
        refine hre.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
        rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hu.le, Complex.ofReal_inj, Real.rpow_neg hu.le,
          ← Real.sqrt_eq_rpow]
      have hmul : Tendsto (fun u : ℝ ↦
          (u : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((u : ℂ) ^ (1 / 2 : ℂ) * Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)))
          atTop (𝓝 0) := by simpa using h2.mul h1
      have hU_c : Tendsto (fun u : ℝ ↦ Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ))
          atTop (𝓝 0) := by
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
        have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        rw [← mul_assoc, ← Complex.cpow_add _ _ hu0, neg_add_cancel, Complex.cpow_zero, one_mul]
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hU_c
    have hprod : Tendsto
        (fun u : ℝ ↦ Real.exp (-u) * (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (u : ℂ)).re)
        atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul hU_lim
    have herfc : Tendsto (fun u : ℝ ↦ Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt u))
        atTop (𝓝 0) := by
      simpa using (TauCeti.Real.tendsto_erfc_atTop.comp Real.tendsto_sqrt_atTop).const_mul
        (Real.sqrt Real.pi)
    simpa [f] using hprod.sub herfc
  have hconst : ∀ y ∈ Ioi (0 : ℝ), f y = f x := fun y hy ↦ by
    have hmv := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun _ ↦ 0) (C := 0)
      (fun w hw ↦ (hderiv w hw).hasDerivWithinAt) (fun _ _ ↦ by simp) hx hy
    simpa [sub_eq_zero] using hmv
  have hzero : f x = 0 := by
    have hconst_lim : Tendsto f atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact (hconst y hy).symm)
    exact tendsto_nhds_unique hconst_lim hlim
  exact sub_eq_zero.mp hzero

/-- Complementary error function specialization of Tricomi's `U` (DLMF 13.6.7): for `0 < x`,
`(Complex.tricomiU (1 / 2) (1 / 2) x).re = √π * exp x * erfc (√x)`. -/
theorem tricomiU_half_half_eq_erfc {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (x : ℂ)).re =
      Real.sqrt Real.pi * Real.exp x * TauCeti.Real.erfc (Real.sqrt x) := by
  have h := congrArg (fun t ↦ Real.exp x * t) (exp_neg_mul_tricomiU_half_half hx)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  linarith

/-- Complex-valued complementary error function specialization of Tricomi's `U` (DLMF 13.6.7):
for `0 < x`, `Complex.tricomiU (1 / 2) (1 / 2) x = ↑(√π * exp x * erfc (√x))`. -/
theorem tricomiU_ofReal_half_half_eq_erfc {x : ℝ} (hx : 0 < x) :
    Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (x : ℂ) =
      ((Real.sqrt Real.pi * Real.exp x * TauCeti.Real.erfc (Real.sqrt x) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact tricomiU_half_half_eq_erfc hx
  · rw [Complex.ofReal_im]
    have h := tricomiU_ofReal_im (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2 : ℝ) hx
    rwa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h

/-- Upper incomplete Gamma specialization of Tricomi's `U` at `a = 1` (DLMF 13.6.6 / Prudnikov
7.11.4): for every `b : ℝ` and `0 < x`,
`(Complex.tricomiU 1 b x).re = exp x * scaledUpperGamma (b - 1) x`. -/
theorem tricomiU_one_left_eq_scaledUpperGamma (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (1 : ℂ) (b : ℂ) (x : ℂ)).re =
      Real.exp x * Real.scaledUpperGamma (b - 1) x := by
  have hU := tricomiU_ofReal_re_eq_integral zero_lt_one b hx
  rw [Real.Gamma_one, inv_one, one_mul] at hU
  have hcongr :
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ ((1 : ℝ) - 1) * (1 + t) ^ (b - 1 - 1) =
        ∫ t in Ioi (0 : ℝ), (1 + t) ^ (b - 2) * t ^ (0 : ℕ) * Real.exp (-(x * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, pow_zero, mul_one, mul_one,
      show b - 1 - 1 = b - 2 by ring, neg_mul]
    ring
  have hGam := Real.integral_Ioi_one_add_rpow_mul_pow_exp_neg 0 (b - 2) hx
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, pow_zero, mul_one, one_mul, show b - 2 + (0 : ℕ) + 1 = b - 1 by ring] at hGam
  rw [show ((1 : ℝ) : ℂ) = 1 by push_cast; rfl] at hU
  rw [hU, hcongr]
  simpa using hGam

/-- Complex-valued upper incomplete Gamma specialization of Tricomi's `U` at `a = 1`
(DLMF 13.6.6 / Prudnikov 7.11.4): for every `b : ℝ` and `0 < x`,
`Complex.tricomiU 1 b x = ↑(exp x * scaledUpperGamma (b - 1) x)`. -/
theorem tricomiU_ofReal_one_left_eq_scaledUpperGamma (b : ℝ) {x : ℝ} (hx : 0 < x) :
    Complex.tricomiU (1 : ℂ) (b : ℂ) (x : ℂ) =
      ((Real.exp x * Real.scaledUpperGamma (b - 1) x : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact tricomiU_one_left_eq_scaledUpperGamma b hx
  · rw [Complex.ofReal_im]
    have h := tricomiU_ofReal_im zero_lt_one b hx
    rwa [Complex.ofReal_one] at h

/-- Exponential-scaled upper incomplete Gamma specialization at `a = 1`: for every `b : ℝ` and
`0 < x`, `exp (-x) * (Complex.tricomiU 1 b x).re = scaledUpperGamma (b - 1) x`. -/
theorem exp_neg_mul_tricomiU_one_left (b : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (Complex.tricomiU (1 : ℂ) (b : ℂ) (x : ℂ)).re =
      Real.scaledUpperGamma (b - 1) x := by
  rw [tricomiU_one_left_eq_scaledUpperGamma b hx, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- Unnormalized upper incomplete Gamma specialization at `a = 1`: for every `b : ℝ` and `0 < x`,
`(Complex.tricomiU 1 b x).re = exp x * x ^ (1 - b) * upperIncompleteGamma (b - 1) x`. -/
theorem tricomiU_one_left_eq_upperIncompleteGamma (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.tricomiU (1 : ℂ) (b : ℂ) (x : ℂ)).re =
      Real.exp x * x ^ (1 - b) * Real.upperIncompleteGamma (b - 1) x := by
  rw [tricomiU_one_left_eq_scaledUpperGamma b hx, Real.scaledUpperGamma_def, show -(b - 1) = 1 - b
    by ring, mul_assoc]

/-! ### Part 3: Concrete evaluations and boundary sharpness witnesses -/

/-- Base-case evaluation witness: `(Complex.tricomiU 1 2 1).re = 1`. -/
theorem tricomiU_one_two_at_one :
    (Complex.tricomiU (1 : ℂ) (2 : ℂ) (1 : ℂ)).re = 1 := by
  have h := tricomiU_add_one_middle 1 zero_lt_one
  norm_num at h
  exact h

/-- Concrete unit-interval integral witness at `(a, b, z) = (1, 2, 1)`:
`∫ v in Ioo 0 1, v ^ (-2) * exp (-1 / v) = exp (-1)`. -/
theorem integral_Ioo_inv_sq_exp_neg_div_at_one :
    ∫ v in Ioo (0 : ℝ) 1, v ^ (-(2 : ℝ)) * Real.exp (-1 / v) = Real.exp (-1) := by
  have h := integral_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_eq_tricomiU zero_lt_one 2 zero_lt_one
  have hcongr : ∫ v in Ioo (0 : ℝ) 1,
        (1 - v) ^ ((1 : ℝ) - 1) * v ^ (-(2 : ℝ)) * Real.exp (-(1 : ℝ) / v) =
      ∫ v in Ioo (0 : ℝ) 1, v ^ (-(2 : ℝ)) * Real.exp (-1 / v) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]
  rw [hcongr] at h
  rw [h, Real.Gamma_one, one_mul, show ((1 : ℝ) : ℂ) = 1 by norm_num,
    show ((2 : ℝ) : ℂ) = 2 by norm_num, tricomiU_one_two_at_one, mul_one]

/-- Base-case evaluation witness at `(a, b, x) = (1, 1, 1)` (exponential integral):
`(Complex.tricomiU 1 1 1).re = exp 1 * upperIncompleteGamma 0 1`. -/
theorem tricomiU_one_one_at_one :
    (Complex.tricomiU (1 : ℂ) (1 : ℂ) (1 : ℂ)).re =
      Real.exp 1 * Real.upperIncompleteGamma 0 1 := by
  have h := tricomiU_one_left_eq_upperIncompleteGamma 1 zero_lt_one
  norm_num at h
  exact h

/-- Base-case evaluation witness at `(a, b, x) = (1 / 2, 1 / 2, 1)`:
`(Complex.tricomiU (1 / 2) (1 / 2) 1).re = √π * exp 1 * erfc 1`. -/
theorem tricomiU_half_half_at_one :
    (Complex.tricomiU (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)).re =
      Real.sqrt Real.pi * Real.exp 1 * TauCeti.Real.erfc 1 := by
  simpa using tricomiU_half_half_eq_erfc zero_lt_one

private lemma not_integrableOn_rpow_Ioo_zero_half {s : ℝ} (hs : s ≤ 0) :
    ¬ IntegrableOn (fun u : ℝ ↦ u ^ (s - 1)) (Ioo (0 : ℝ) (1 / 2)) := by
  intro hint
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    ((continuousOn_id.rpow_const (s := Ioo (0 : ℝ) (1 / 2)) fun _ hu ↦ Or.inl hu.1.ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioo
  have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Ioo (0 : ℝ) (1 / 2)) := by
    refine hint.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, _⟩
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) hexp
  have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr hIoo
  have hIoi : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Ioi (1 / 2)) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
  have hAll : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hIoc.union hIoi
  exact Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero hs hAll

/-- Sharpness witness for `a > 0`: whenever `a ≤ 0`, the unit-interval integrand
`(1 - v) ^ (a - 1) * v ^ (-b) * exp (-z / v)` fails to be integrable on `(0, 1)` for every
`b, z : ℝ`. -/
theorem not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_nonpos_left {a : ℝ} (ha : a ≤ 0)
    (b z : ℝ) :
    ¬ IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v))
      (Ioo (0 : ℝ) 1) := by
  intro hint
  have hsub : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v))
      (Ioo (1 / 2 : ℝ) 1) :=
    hint.mono_set (fun v ⟨hv1, hv2⟩ ↦ ⟨by linarith, hv2⟩)
  have hbij : BijOn (fun u : ℝ ↦ 1 - u) (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) := by
    refine ⟨fun u ⟨hu0, hu1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun u₁ _ u₂ _ h ↦ by linarith, fun v ⟨hv1, hv2⟩ ↦ ⟨1 - v, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Ioo (0 : ℝ) (1 / 2)) u :=
    fun u _ ↦ ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt
  rw [← hbij.image_eq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hderiv hbij.injOn] at hsub
  let c : ℝ := min ((1 / 2 : ℝ) ^ (-b)) 1 * Real.exp (-2 * |z|)
  have hc : 0 < c := by positivity
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ c * u ^ (a - 1))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (s := Ioo (0 : ℝ) (1 / 2)) fun _ hu ↦
      Or.inl hu.1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hcu : IntegrableOn (fun u : ℝ ↦ c * u ^ (a - 1)) (Ioo (0 : ℝ) (1 / 2)) := by
    refine hsub.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    have hv_pos : 0 < 1 - u := by linarith
    have hv_half : (1 / 2 : ℝ) < 1 - u := by linarith
    have hv_lt : 1 - u < 1 := by linarith
    have hpow_ge : min ((1 / 2 : ℝ) ^ (-b)) 1 ≤ (1 - u) ^ (-b) := by
      rcases le_or_gt 0 (-b) with hb | hb
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow (by norm_num) hv_half.le hb)
      · exact (min_le_right _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv_pos hv_lt.le hb.le)
    have hexp_ge : Real.exp (-2 * |z|) ≤ Real.exp (-z / (1 - u)) := by
      refine Real.exp_le_exp.mpr ?_
      have hinv : (1 - u)⁻¹ ≤ 2 := by
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hv_half.le
      have hz_bd : z * (1 - u)⁻¹ ≤ |z| * 2 := by
        calc
          z * (1 - u)⁻¹ ≤ |z| * (1 - u)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self z) (inv_pos.mpr hv_pos).le
          _ ≤ |z| * 2 := mul_le_mul_of_nonneg_left hinv (abs_nonneg z)
      rw [neg_div, div_eq_mul_inv]
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hu0.le _)),
      abs_neg, abs_one, one_smul, sub_sub_cancel]
    calc
      c * u ^ (a - 1)
          = u ^ (a - 1) * (min ((1 / 2 : ℝ) ^ (-b)) 1 * Real.exp (-2 * |z|)) := by
            dsimp only [c]; ring
      _ ≤ u ^ (a - 1) * ((1 - u) ^ (-b) * Real.exp (-z / (1 - u))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow_ge hexp_ge (Real.exp_pos _).le (Real.rpow_nonneg hv_pos.le _))
              (Real.rpow_nonneg hu0.le _)
      _ = u ^ (a - 1) * (1 - u) ^ (-b) * Real.exp (-z / (1 - u)) := by ring
  have hu : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1)) (Ioo (0 : ℝ) (1 / 2)) :=
    IntegrableOn.congr_fun (hcu.const_mul c⁻¹)
      (fun _ _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) measurableSet_Ioo
  exact not_integrableOn_rpow_Ioo_zero_half ha hu

/-- Sharpness witness at `z = 0`: when `z = 0` and `1 ≤ b`, the unit-interval integrand
`(1 - v) ^ (a - 1) * v ^ (-b) * exp (-0 / v)` fails to be integrable on `(0, 1)` for every
`a : ℝ`. -/
theorem not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_zero_right (a : ℝ) {b : ℝ}
    (hb : 1 ≤ b) :
    ¬ IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-(0 : ℝ) / v))
      (Ioo (0 : ℝ) 1) := by
  intro hint
  have hsub : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-(0 : ℝ) / v))
      (Ioo (0 : ℝ) (1 / 2)) :=
    hint.mono_set (fun v ⟨hv0, hv1⟩ ↦ ⟨hv0, by linarith⟩)
  let c : ℝ := min 1 ((1 / 2 : ℝ) ^ (a - 1))
  have hc : 0 < c := by positivity
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ c * v ^ ((1 - b) - 1))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (s := Ioo (0 : ℝ) (1 / 2)) fun _ hv ↦
      Or.inl hv.1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hcv : IntegrableOn (fun v : ℝ ↦ c * v ^ ((1 - b) - 1)) (Ioo (0 : ℝ) (1 / 2)) := by
    refine hsub.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v ⟨hv0, hv1⟩
    have hv1_pos : 0 < 1 - v := by linarith
    have hv1_half : (1 / 2 : ℝ) < 1 - v := by linarith
    have hv1_lt : 1 - v < 1 := by linarith
    have hpow_ge : c ≤ (1 - v) ^ (a - 1) := by
      rcases le_or_gt 0 (a - 1) with ha1 | ha1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hv1_half.le ha1)
      · exact (min_le_left _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv1_pos hv1_lt.le ha1.le)
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hv0.le _)),
      neg_zero, zero_div, Real.exp_zero, mul_one, show (1 - b) - 1 = -b by ring]
    exact mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hv0.le _)
  have hv : IntegrableOn (fun v : ℝ ↦ v ^ ((1 - b) - 1)) (Ioo (0 : ℝ) (1 / 2)) :=
    IntegrableOn.congr_fun (hcv.const_mul c⁻¹)
      (fun _ _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) measurableSet_Ioo
  exact not_integrableOn_rpow_Ioo_zero_half (by linarith : 1 - b ≤ 0) hv

/-- Sharpness witness for `z > 0`: whenever `z < 0`, the unit-interval integrand
`(1 - v) ^ (a - 1) * v ^ (-b) * exp (-z / v)` fails to be integrable on `(0, 1)` for every
`a, b : ℝ`. -/
theorem not_integrableOn_Ioo_one_sub_rpow_mul_rpow_exp_neg_div_neg_right (a b : ℝ) {z : ℝ}
    (hz : z < 0) :
    ¬ IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v))
      (Ioo (0 : ℝ) 1) := by
  intro hint
  have hsub : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v))
      (Ioo (0 : ℝ) (1 / 2)) :=
    hint.mono_set (fun v ⟨hv0, hv1⟩ ↦ ⟨hv0, by linarith⟩)
  have hz_pos : 0 < -z := neg_pos.mpr hz
  let n : ℕ := Nat.ceil (max 0 (1 - b))
  have hn_ge : 1 - b ≤ (n : ℝ) := (le_max_right 0 (1 - b)).trans (Nat.le_ceil _)
  let c : ℝ := min 1 ((1 / 2 : ℝ) ^ (a - 1)) * ((-z) ^ n / (n ! : ℝ))
  have hc : 0 < c := by positivity
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ c * v ^ ((1 - b - (n : ℝ)) - 1))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (s := Ioo (0 : ℝ) (1 / 2)) fun _ hv ↦
      Or.inl hv.1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hcv : IntegrableOn (fun v : ℝ ↦ c * v ^ ((1 - b - (n : ℝ)) - 1))
      (Ioo (0 : ℝ) (1 / 2)) := by
    refine hsub.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v ⟨hv0, hv1⟩
    have hv1_pos : 0 < 1 - v := by linarith
    have hv1_half : (1 / 2 : ℝ) < 1 - v := by linarith
    have hv1_lt : 1 - v < 1 := by linarith
    have hpow_ge : min 1 ((1 / 2 : ℝ) ^ (a - 1)) ≤ (1 - v) ^ (a - 1) := by
      rcases le_or_gt 0 (a - 1) with ha1 | ha1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hv1_half.le ha1)
      · exact (min_le_left _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv1_pos hv1_lt.le ha1.le)
    have hexp_ge : (-z) ^ n / (n ! : ℝ) * v ^ (-(n : ℝ)) ≤ Real.exp (-z / v) := by
      have hbd := Real.pow_div_factorial_le_exp (-z / v) (div_pos hz_pos hv0).le n
      rw [div_pow, div_div, mul_comm (v ^ n), ← div_div, div_eq_mul_inv,
        ← Real.rpow_natCast v n, ← Real.rpow_neg hv0.le] at hbd
      exact hbd
    have hpow_comb : v ^ ((1 - b - (n : ℝ)) - 1) = v ^ (-b) * v ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hv0]; congr 1; ring
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hv0.le _)), hpow_comb]
    calc
      c * (v ^ (-b) * v ^ (-(n : ℝ)))
          = min 1 ((1 / 2 : ℝ) ^ (a - 1)) * v ^ (-b) * ((-z) ^ n / (n ! : ℝ) * v ^ (-(n : ℝ))) :=
          by dsimp only [c]; ring
      _ ≤ (1 - v) ^ (a - 1) * v ^ (-b) * Real.exp (-z / v) := by
          gcongr
  have hv : IntegrableOn (fun v : ℝ ↦ v ^ ((1 - b - (n : ℝ)) - 1)) (Ioo (0 : ℝ) (1 / 2)) :=
    IntegrableOn.congr_fun (hcv.const_mul c⁻¹)
      (fun _ _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) measurableSet_Ioo
  exact not_integrableOn_rpow_Ioo_zero_half (by linarith : 1 - b - (n : ℝ) ≤ 0) hv

end Real

end
