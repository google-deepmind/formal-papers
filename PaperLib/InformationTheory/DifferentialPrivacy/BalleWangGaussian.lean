module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Measure-Theoretic Univariate Gaussian Mechanisms and Balle--Wang Indistinguishability

This module develops the exact $(\varepsilon, \delta)$-differential privacy theory for univariate
Gaussian mechanisms on top of
`PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability` and
`PaperLib.Probability.GaussianTail.MillsRatio`:

1. **Scaled Gaussian tail integrals and privacy-profile monotonicity**: change-of-variables bridge
   identifying $(2\pi\nu)^{-1/2} \int_a^\infty e^{-z^2 / (2\nu)}\,\mathrm{d}z$ with
   $Q(a / \sqrt{\nu})$, and strict monotonicity of
   $\nu \mapsto 2\, Q\bigl((\varepsilon - \nu / 2) / \sqrt{\nu}\bigr)$ in $\nu > 0$ for every
   $\varepsilon \ge 0$.
2. **Exact Balle--Wang Gaussian indistinguishability**: tight analytic hockey-stick formula
   `InformationTheory.balleWangGaussianDelta`, nonnegativity, domination by the Gaussian tail
   $Q\bigl((\varepsilon - \nu / 2) / \sqrt{\nu}\bigr)$, strict monotonicity in $\nu > 0$, and
   exact $(\varepsilon, \delta)$-indistinguishability of `ProbabilityTheory.gaussianReal`,
   together with the $\ell_2$-sensitivity scalar Gaussian mechanism.
3. **Unconditional base-case and sharpness witnesses**: concrete $(\varepsilon, \delta)$-privacy
   witnesses for unit-shift Gaussians alongside failure witnesses when the additive slack is
   halved below the exact Balle--Wang threshold or when the sensitivity hypothesis is dropped.

## Main declarations

- `InformationTheory.gaussianQ_scaled_tail_eq`,
  `InformationTheory.two_mul_gaussianQ_scaled_tail_eq`,
  `InformationTheory.strictMonoOn_gaussianQ_privacyProfile`,
  `InformationTheory.strictMonoOn_two_mul_gaussianQ_privacyProfile`: scaled Gaussian tail integral
  bridge and strict monotonicity of the Gaussian privacy profile in $\nu > 0$.
- `InformationTheory.balleWangGaussianDelta`, `InformationTheory.balleWangGaussianDelta_def`,
  `InformationTheory.balleWangGaussianDelta_of_nonpos`,
  `InformationTheory.balleWangGaussianDelta_of_pos`,
  `InformationTheory.balleWangGaussianDelta_nonneg`,
  `InformationTheory.balleWangGaussianDelta_le_gaussianQ`,
  `InformationTheory.strictMonoOn_balleWangGaussianDelta`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_iff_balleWang`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_balleWang`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_of_gaussianQ`,
  `InformationTheory.isDifferentiallyPrivate_gaussianScalar_balleWang`: exact Balle--Wang and
  Gaussian-tail indistinguishability and differential privacy for univariate Gaussian mechanisms.
- `InformationTheory.isApproxIndistinguishable_gaussianReal_unit_shift`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_unit_shift_half`,
  `InformationTheory.not_isDifferentiallyPrivate_gaussianScalar_unbounded`: exact sharpness
  witnesses on `gaussianReal 0 1` vs `gaussianReal 1 1` and unbounded sensitivity.

## References

* Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek, Alexandre Graell i Amat, *Privacy-Preserving
  Wireless Federated Learning Exploiting Inherent Hardware Impairments*, arXiv:2102.10639 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Scaled Gaussian tail integrals and privacy-profile monotonicity -/

section TailScaling

/-- Change-of-variables bridge for a scaled Gaussian tail integral: for $\nu > 0$ and
$a \in \mathbb{R}$,
$(2\pi\nu)^{-1/2} \int_a^\infty e^{-z^2 / (2\nu)}\,\mathrm{d}z = Q(a / \sqrt{\nu})$. -/
theorem gaussianQ_scaled_tail_eq {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    (Real.sqrt (2 * Real.pi * ν))⁻¹ * ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / (2 * ν)) =
      gaussianQ (a / Real.sqrt ν) := by
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun z : ℝ ↦ Real.exp (-z ^ 2 / (2 * ν))) (a / Real.sqrt ν) hsν
  have hmul : Real.sqrt ν * (a / Real.sqrt ν) = a := mul_div_cancel₀ a hsν.ne'
  rw [hmul] at hcomp
  have hfun : (fun u : ℝ ↦ Real.exp (-(Real.sqrt ν * u) ^ 2 / (2 * ν))) =
      fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) := by
    funext u
    congr 1
    have hsq : (Real.sqrt ν) ^ 2 = ν := Real.sq_sqrt hν.le
    calc
      -(Real.sqrt ν * u) ^ 2 / (2 * ν) = -((Real.sqrt ν) ^ 2 * u ^ 2) / (2 * ν) := by ring
      _ = -(ν * u ^ 2) / (2 * ν) := by rw [hsq]
      _ = -u ^ 2 / 2 := by field_simp [hν.ne']
  have hint : ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / (2 * ν)) =
      Real.sqrt ν * ∫ u in Set.Ioi (a / Real.sqrt ν), Real.exp (-u ^ 2 / 2) := by
    rw [hfun, smul_eq_mul] at hcomp
    calc
      ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / (2 * ν))
          = Real.sqrt ν * ((Real.sqrt ν)⁻¹ *
              ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / (2 * ν))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsν.ne', one_mul]
      _ = Real.sqrt ν * ∫ u in Set.Ioi (a / Real.sqrt ν), Real.exp (-u ^ 2 / 2) := by
        rw [hcomp]
  rw [hint, gaussianQ_def]
  have hsqrt : Real.sqrt (2 * Real.pi * ν) = Real.sqrt (2 * Real.pi) * Real.sqrt ν :=
    Real.sqrt_mul (by positivity) ν
  rw [hsqrt, mul_inv]
  have hcancel : (Real.sqrt ν)⁻¹ * Real.sqrt ν = 1 := inv_mul_cancel₀ hsν.ne'
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt ν)⁻¹ *
        (Real.sqrt ν * ∫ u in Set.Ioi (a / Real.sqrt ν), Real.exp (-u ^ 2 / 2))
        = ((Real.sqrt ν)⁻¹ * Real.sqrt ν) *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ u in Set.Ioi (a / Real.sqrt ν), Real.exp (-u ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ u in Set.Ioi (a / Real.sqrt ν), Real.exp (-u ^ 2 / 2) := by rw [hcancel, one_mul]

/-- Two-sided scaled Gaussian tail integral: for $\nu > 0$ and $a \in \mathbb{R}$,
$\frac{2}{\sqrt{2\pi\nu}} \int_a^\infty e^{-z^2 / (2\nu)}\,\mathrm{d}z = 2\,Q(a / \sqrt{\nu})$. -/
theorem two_mul_gaussianQ_scaled_tail_eq {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    (2 / Real.sqrt (2 * Real.pi * ν)) * ∫ z in Set.Ioi a, Real.exp (-z ^ 2 / (2 * ν)) =
      2 * gaussianQ (a / Real.sqrt ν) := by
  rw [div_eq_mul_inv, mul_assoc, gaussianQ_scaled_tail_eq hν a]

/-- For every $\varepsilon \ge 0$, the Gaussian tail profile
$\nu \mapsto Q((\varepsilon - \nu/2)/\sqrt{\nu})$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_gaussianQ_privacyProfile {ε : ℝ} (hε : 0 ≤ ε) :
    StrictMonoOn (fun ν : ℝ ↦ gaussianQ ((ε - ν / 2) / Real.sqrt ν)) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  apply strictAnti_gaussianQ
  have hs₁ : 0 < Real.sqrt ν₁ := Real.sqrt_pos.mpr hν₁
  have hs₂ : 0 < Real.sqrt ν₂ := Real.sqrt_pos.mpr hν₂
  have hslt : Real.sqrt ν₁ < Real.sqrt ν₂ := Real.sqrt_lt_sqrt hν₁.le hlt
  have hinv : (Real.sqrt ν₂)⁻¹ < (Real.sqrt ν₁)⁻¹ := inv_strictAnti₀ hs₁ hslt
  have h1 : (ε - ν₂ / 2) / Real.sqrt ν₂ = ε * (Real.sqrt ν₂)⁻¹ - Real.sqrt ν₂ / 2 := by
    have hsq : Real.sqrt ν₂ * Real.sqrt ν₂ = ν₂ := Real.mul_self_sqrt hν₂.le
    field_simp [hs₂.ne']
    nlinarith
  have h2 : (ε - ν₁ / 2) / Real.sqrt ν₁ = ε * (Real.sqrt ν₁)⁻¹ - Real.sqrt ν₁ / 2 := by
    have hsq : Real.sqrt ν₁ * Real.sqrt ν₁ = ν₁ := Real.mul_self_sqrt hν₁.le
    field_simp [hs₁.ne']
    nlinarith
  rw [h1, h2]
  have hmul : ε * (Real.sqrt ν₂)⁻¹ ≤ ε * (Real.sqrt ν₁)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv.le hε
  linarith

/-- For every $\varepsilon \ge 0$, the doubled Gaussian privacy profile
$\nu \mapsto 2\,Q((\varepsilon - \nu/2)/\sqrt{\nu})$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_two_mul_gaussianQ_privacyProfile {ε : ℝ} (hε : 0 ≤ ε) :
    StrictMonoOn (fun ν : ℝ ↦ 2 * gaussianQ ((ε - ν / 2) / Real.sqrt ν)) (Set.Ioi 0) :=
  fun _ h₁ _ h₂ hlt ↦
    mul_lt_mul_of_pos_left (strictMonoOn_gaussianQ_privacyProfile hε h₁ h₂ hlt) two_pos

end TailScaling

/-! ### Exact Balle--Wang Gaussian indistinguishability -/

section BalleWang

/-- Exact Balle--Wang hockey-stick divergence for a Gaussian mechanism with privacy budget
$\varepsilon \in \mathbb{R}$ and squared signal-to-noise ratio $\nu \in \mathbb{R}$:
$\delta_{\mathrm{BW}}(\varepsilon, \nu) = Q\bigl(\frac{\varepsilon - \nu/2}{\sqrt{\nu}}\bigr)
- e^\varepsilon Q\bigl(\frac{\varepsilon + \nu/2}{\sqrt{\nu}}\bigr)$ for $\nu > 0$, and
$\max(1 - e^\varepsilon, 0)$ for $\nu \le 0$. -/
@[expose] def balleWangGaussianDelta (ε ν : ℝ) : ℝ :=
  if ν ≤ 0 then max (1 - Real.exp ε) 0 else
    gaussianQ ((ε - ν / 2) / Real.sqrt ν) -
      Real.exp ε * gaussianQ ((ε + ν / 2) / Real.sqrt ν)

/-- Unfolding formula for `InformationTheory.balleWangGaussianDelta`. -/
lemma balleWangGaussianDelta_def (ε ν : ℝ) :
    balleWangGaussianDelta ε ν =
      if ν ≤ 0 then max (1 - Real.exp ε) 0 else
        gaussianQ ((ε - ν / 2) / Real.sqrt ν) -
          Real.exp ε * gaussianQ ((ε + ν / 2) / Real.sqrt ν) := rfl

/-- When $\nu \le 0$, `balleWangGaussianDelta ε ν = max (1 - Real.exp ε) 0`. -/
lemma balleWangGaussianDelta_of_nonpos (ε : ℝ) {ν : ℝ} (hν : ν ≤ 0) :
    balleWangGaussianDelta ε ν = max (1 - Real.exp ε) 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hν h

/-- When $\varepsilon \ge 0$ and $\nu \le 0$, `balleWangGaussianDelta ε ν = 0`. -/
@[simp] lemma balleWangGaussianDelta_of_nonneg_of_nonpos {ε ν : ℝ} (hε : 0 ≤ ε) (hν : ν ≤ 0) :
    balleWangGaussianDelta ε ν = 0 := by
  rw [balleWangGaussianDelta_of_nonpos ε hν, max_eq_right]
  linarith [Real.one_le_exp hε]

/-- When $\nu > 0$, `balleWangGaussianDelta ε ν` equals the Balle--Wang $Q$-function difference. -/
lemma balleWangGaussianDelta_of_pos (ε : ℝ) {ν : ℝ} (hν : 0 < ν) :
    balleWangGaussianDelta ε ν =
      gaussianQ ((ε - ν / 2) / Real.sqrt ν) -
        Real.exp ε * gaussianQ ((ε + ν / 2) / Real.sqrt ν) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hν)

/-- Upper bound by the single-tail expression: for all $\varepsilon \in \mathbb{R}$ and
$\nu > 0$,
$\delta_{\mathrm{BW}}(\varepsilon, \nu) \le Q\bigl((\varepsilon - \nu/2)/\sqrt{\nu}\bigr)$. -/
theorem balleWangGaussianDelta_le_gaussianQ (ε : ℝ) {ν : ℝ} (hν : 0 < ν) :
    balleWangGaussianDelta ε ν ≤ gaussianQ ((ε - ν / 2) / Real.sqrt ν) := by
  rw [balleWangGaussianDelta_of_pos ε hν]
  have hnonneg : 0 ≤ Real.exp ε * gaussianQ ((ε + ν / 2) / Real.sqrt ν) :=
    mul_nonneg (Real.exp_pos ε).le (gaussianQ_nonneg _)
  linarith

private lemma gaussianReal_real_Iic (m a : ℝ) :
    (gaussianReal m 1).real (Set.Iic a) = gaussianQ (m - a) := by
  rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero a,
    NNReal.coe_one, Real.sqrt_one, div_one, ← gaussianQ_eq_one_sub_cdf]

private lemma gaussianPDFReal_shift_ineq {μ ε x : ℝ} (hμ : 0 < μ) :
    (x ≤ μ / 2 - ε / μ ↔
      Real.exp ε * gaussianPDFReal μ 1 x ≤ gaussianPDFReal 0 1 x) := by
  have h0 : gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    simp [gaussianPDFReal_def]
  have hμ_pdf : gaussianPDFReal μ 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by
    simp [gaussianPDFReal_def]
  rw [h0, hμ_pdf]
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hmul :
      Real.exp ε * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (ε - (x - μ) ^ 2 / 2) := by
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hmul, mul_le_mul_iff_right₀ hc, Real.exp_le_exp]
  have hdiff : -x ^ 2 / 2 - (ε - (x - μ) ^ 2 / 2) = μ * (μ / 2 - ε / μ - x) := by
    field_simp [hμ.ne']
    ring
  constructor
  · intro hx
    have hnonneg : 0 ≤ μ * (μ / 2 - ε / μ - x) := mul_nonneg hμ.le (sub_nonneg.mpr hx)
    linarith
  · intro hle
    have hnonneg : 0 ≤ μ * (μ / 2 - ε / μ - x) := by linarith
    have hsub : 0 ≤ μ / 2 - ε / μ - x := nonneg_of_mul_nonneg_right hnonneg hμ
    linarith

private lemma gaussianReal_hockey_stick_bound {ε ν : ℝ} (hν : 0 < ν) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (gaussianReal 0 1).real E - Real.exp ε * (gaussianReal (Real.sqrt ν) 1).real E ≤
      balleWangGaussianDelta ε ν := by
  set μ : ℝ := Real.sqrt ν
  have hμ : 0 < μ := Real.sqrt_pos.mpr hν
  set a : ℝ := μ / 2 - ε / μ
  set f : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x - Real.exp ε * gaussianPDFReal μ 1 x
  have hf_int : Integrable f :=
    (integrable_gaussianPDFReal 0 1).sub ((integrable_gaussianPDFReal μ 1).const_mul (Real.exp ε))
  have hmeas_eval : ∀ (m : ℝ) {S : Set ℝ}, MeasurableSet S →
      (gaussianReal m 1).real S = ∫ x in S, gaussianPDFReal m 1 x := fun m S hS ↦ by
    rw [measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero S, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg hS fun _ _ ↦ gaussianPDFReal_nonneg m 1 _
  have hexp_E : (gaussianReal 0 1).real E - Real.exp ε * (gaussianReal μ 1).real E =
      ∫ x in E, f x := by
    rw [hmeas_eval 0 hE, hmeas_eval μ hE, ← integral_const_mul,
      ← integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
        ((integrable_gaussianPDFReal μ 1).integrableOn.const_mul (Real.exp ε))]
  have hexp_Iic : (gaussianReal 0 1).real (Set.Iic a) -
      Real.exp ε * (gaussianReal μ 1).real (Set.Iic a) = ∫ x in Set.Iic a, f x := by
    rw [hmeas_eval 0 measurableSet_Iic, hmeas_eval μ measurableSet_Iic, ← integral_const_mul,
      ← integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
        ((integrable_gaussianPDFReal μ 1).integrableOn.const_mul (Real.exp ε))]
  have hIic_eval : (gaussianReal 0 1).real (Set.Iic a) -
      Real.exp ε * (gaussianReal μ 1).real (Set.Iic a) = balleWangGaussianDelta ε ν := by
    rw [gaussianReal_real_Iic 0 a, gaussianReal_real_Iic μ a, balleWangGaussianDelta_of_pos ε hν]
    have ha1 : 0 - a = (ε - ν / 2) / μ := by
      have hsq : μ * μ = ν := Real.mul_self_sqrt hν.le
      dsimp [a]
      field_simp [hμ.ne']
      linarith
    have ha2 : μ - a = (ε + ν / 2) / μ := by
      have hsq : μ * μ = ν := Real.mul_self_sqrt hν.le
      dsimp [a]
      field_simp [hμ.ne']
      linarith
    rw [ha1, ha2]
  rw [hexp_E, ← hIic_eval, hexp_Iic]
  have hsplit : ∫ x in E, f x =
      (∫ x in E ∩ Set.Iic a, f x) + ∫ x in E \ Set.Iic a, f x := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hE.diff measurableSet_Iic) (hf_int.integrableOn) (hf_int.integrableOn),
      Set.inter_union_sdiff]
  have hnonpos_diff : ∫ x in E \ Set.Iic a, f x ≤ 0 := by
    refine setIntegral_nonpos (hE.diff measurableSet_Iic) fun x hx ↦ ?_
    have hnot : ¬ (x ≤ a) := hx.2
    have hlt := not_le.mp ((gaussianPDFReal_shift_ineq hμ).not.mp hnot)
    dsimp [f]
    linarith
  have hle_Iic : ∫ x in E ∩ Set.Iic a, f x ≤ ∫ x in Set.Iic a, f x := by
    refine setIntegral_mono_set hf_int.integrableOn ?_ (Eventually.of_forall Set.inter_subset_right)
    refine ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ ?_
    have hle := (gaussianPDFReal_shift_ineq hμ).mp hx
    dsimp [f]
    linarith
  linarith

/-- Nonnegativity of `InformationTheory.balleWangGaussianDelta` for all
$\varepsilon, \nu \in \mathbb{R}$. -/
theorem balleWangGaussianDelta_nonneg (ε ν : ℝ) : 0 ≤ balleWangGaussianDelta ε ν := by
  by_cases hν : ν ≤ 0
  · rw [balleWangGaussianDelta_of_nonpos ε hν]
    exact le_max_right _ _
  · have h0 := gaussianReal_hockey_stick_bound (not_le.mp hν) (ε := ε) MeasurableSet.empty
    simpa using h0

/-- Lower bound on `balleWangGaussianDelta`: for all $\varepsilon \in \mathbb{R}$ and
$\nu > 0$, $1 - e^\varepsilon \le \delta_{\mathrm{BW}}(\varepsilon, \nu)$. -/
theorem one_sub_exp_le_balleWangGaussianDelta (ε : ℝ) {ν : ℝ} (hν : 0 < ν) :
    1 - Real.exp ε ≤ balleWangGaussianDelta ε ν := by
  have huniv := gaussianReal_hockey_stick_bound hν (ε := ε) MeasurableSet.univ
  simpa using huniv

/-- Strict monotonicity of `balleWangGaussianDelta ε` on $(0, \infty)$ for every
$\varepsilon \in \mathbb{R}$. -/
theorem strictMonoOn_balleWangGaussianDelta (ε : ℝ) :
    StrictMonoOn (balleWangGaussianDelta ε) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun μ ↦
    gaussianQ (ε * μ⁻¹ - μ / 2) - Real.exp ε * gaussianQ (ε * μ⁻¹ + μ / 2)
  have hg_deriv : ∀ μ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2)) μ := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    have hf₁ : HasDerivAt (fun t : ℝ ↦ ε * t⁻¹ - t / 2) (-ε * (μ ^ 2)⁻¹ - 1 / 2) μ := by
      have hinv := (hasDerivAt_inv hμ0).const_mul ε
      have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) μ := (hasDerivAt_id μ).div_const 2
      simpa [mul_neg, neg_mul] using hinv.fun_sub hhalf
    have hf₂ : HasDerivAt (fun t : ℝ ↦ ε * t⁻¹ + t / 2) (-ε * (μ ^ 2)⁻¹ + 1 / 2) μ := by
      have hinv := (hasDerivAt_inv hμ0).const_mul ε
      have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) μ := (hasDerivAt_id μ).div_const 2
      simpa [mul_neg, neg_mul] using hinv.fun_add hhalf
    have hg₁ := (hasDerivAt_gaussianQ (ε * μ⁻¹ - μ / 2)).comp μ hf₁
    have hg₂ := ((hasDerivAt_gaussianQ (ε * μ⁻¹ + μ / 2)).comp μ hf₂).const_mul (Real.exp ε)
    have hpdf_eq : Real.exp ε * gaussianPDFReal 0 1 (ε * μ⁻¹ + μ / 2) =
        gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      rw [← mul_left_comm, ← Real.exp_add]
      congr 2
      field_simp [hμ0]
      ring
    have hval : -gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) * (-ε * (μ ^ 2)⁻¹ - 1 / 2) -
        Real.exp ε * (-gaussianPDFReal 0 1 (ε * μ⁻¹ + μ / 2) * (-ε * (μ ^ 2)⁻¹ + 1 / 2)) =
        gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) := by
      calc
        -gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) * (-ε * (μ ^ 2)⁻¹ - 1 / 2) -
            Real.exp ε * (-gaussianPDFReal 0 1 (ε * μ⁻¹ + μ / 2) * (-ε * (μ ^ 2)⁻¹ + 1 / 2))
            = gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) * (ε * (μ ^ 2)⁻¹ + 1 / 2) +
                (Real.exp ε * gaussianPDFReal 0 1 (ε * μ⁻¹ + μ / 2)) *
                  (-ε * (μ ^ 2)⁻¹ + 1 / 2) := by ring
        _ = gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) * (ε * (μ ^ 2)⁻¹ + 1 / 2) +
              gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) * (-ε * (μ ^ 2)⁻¹ + 1 / 2) := by
          rw [hpdf_eq]
        _ = gaussianPDFReal 0 1 (ε * μ⁻¹ - μ / 2) := by ring
    dsimp [g]
    rw [← hval]
    exact hg₁.fun_sub hg₂
  have hg_mono : StrictMonoOn g (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun μ hμ ↦ (hg_deriv μ hμ).continuousAt.continuousWithinAt)
      fun μ hμ ↦ by
        rw [interior_Ioi] at hμ
        rw [(hg_deriv μ hμ).deriv]
        exact gaussianPDFReal_pos 0 1 _ one_ne_zero
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hEq : ∀ {ν : ℝ}, 0 < ν → balleWangGaussianDelta ε ν = g (Real.sqrt ν) := fun {ν} hν ↦ by
    have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hsq : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν.le
    rw [balleWangGaussianDelta_of_pos ε hν]
    dsimp [g]
    congr 2
    · field_simp [hs.ne']; linarith
    · congr 1
      field_simp [hs.ne']; linarith
  rw [hEq hν₁, hEq hν₂]
  exact hg_mono (Real.sqrt_pos.mpr hν₁) (Real.sqrt_pos.mpr hν₂)
    (Real.sqrt_lt_sqrt hν₁.le hlt)

/-- Exact $(\varepsilon, \delta_{\mathrm{BW}}(\varepsilon, \nu))$-indistinguishability
characterization for univariate Gaussians with equal positive variance $v > 0$:
$\mathcal{N}(\mu_1, v) \approx_{\varepsilon, \delta} \mathcal{N}(\mu_2, v) \iff
\delta_{\mathrm{BW}}\bigl(\varepsilon, (\mu_1 - \mu_2)^2 / v\bigr) \le \delta$. -/
theorem isApproxIndistinguishable_gaussianReal_iff_balleWang {μ₁ μ₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (ε δ : ℝ) :
    IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) ↔
      balleWangGaussianDelta ε ((μ₁ - μ₂) ^ 2 / (v : ℝ)) ≤ δ := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hspos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  let sgn : ℝ := if μ₁ ≤ μ₂ then 1 else -1
  let f : ℝ → ℝ := fun x ↦ sgn * ((x - μ₁) / Real.sqrt v)
  let g : ℝ → ℝ := fun y ↦ μ₁ + Real.sqrt v * (sgn * y)
  have hf : Measurable f :=
    measurable_const.mul ((measurable_id.sub_const _).div_const _)
  have hg : Measurable g :=
    measurable_const.add (measurable_const.mul (measurable_const.mul measurable_id))
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hgf : g ∘ f = id := funext fun x ↦ by
    dsimp [f, g]
    calc
      μ₁ + Real.sqrt v * (sgn * (sgn * ((x - μ₁) / Real.sqrt v)))
          = μ₁ + (sgn * sgn) * (Real.sqrt v * ((x - μ₁) / Real.sqrt v)) := by ring
      _ = μ₁ + 1 * (x - μ₁) := by rw [hsgn_sq, mul_div_cancel₀ _ hspos.ne']
      _ = x := by ring
  let d : ℝ := |μ₂ - μ₁| / Real.sqrt v
  have hmap_base : ∀ m : ℝ, (gaussianReal m v).map f =
      gaussianReal (sgn * ((m - μ₁) / Real.sqrt v)) 1 := fun m ↦ by
    have hf1 : f = (fun y : ℝ ↦ sgn * y) ∘ (fun y : ℝ ↦ y / Real.sqrt v) ∘
        (fun x : ℝ ↦ x - μ₁) := rfl
    have hm1 : Measurable (fun x : ℝ ↦ x - μ₁) := by fun_prop
    have hm2 : Measurable (fun y : ℝ ↦ y / Real.sqrt v) := by fun_prop
    have hm3 : Measurable (fun y : ℝ ↦ sgn * y) := by fun_prop
    rw [hf1, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
      gaussianReal_map_sub_const, gaussianReal_map_div_const, gaussianReal_map_const_mul]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, Real.sq_sqrt hvpos.le,
      NNReal.coe_one]
    rw [show sgn ^ 2 = sgn * sgn from sq sgn, hsgn_sq, one_mul, div_self hvpos.ne']
  have hmap₁ : (gaussianReal μ₁ v).map f = gaussianReal 0 1 := by
    simpa [sub_self, zero_div, mul_zero] using hmap_base μ₁
  have hmap₂ : (gaussianReal μ₂ v).map f = gaussianReal d 1 := by
    rw [hmap_base μ₂]
    congr 1
    dsimp [sgn, d]
    split_ifs with hle
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [neg_one_mul, ← neg_div, abs_of_neg (sub_neg.mpr (not_le.mp hle))]
  have hd_sq : d ^ 2 = (μ₁ - μ₂) ^ 2 / (v : ℝ) := by
    dsimp [d]
    rw [div_pow, sq_abs, Real.sq_sqrt hvpos.le, sub_sq, sub_sq μ₁]
    ring_nf
  have hpush₁ : (gaussianReal 0 1).map g = gaussianReal μ₁ v := by
    rw [← hmap₁, Measure.map_map hg hf, hgf, Measure.map_id]
  have hpush₂ : (gaussianReal d 1).map g = gaussianReal μ₂ v := by
    rw [← hmap₂, Measure.map_map hg hf, hgf, Measure.map_id]
  have hequiv :
      IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) ↔
        IsApproxIndistinguishable ε δ (gaussianReal 0 1) (gaussianReal d 1) :=
    ⟨fun h ↦ hmap₁ ▸ hmap₂ ▸ h.map hf, fun h ↦ hpush₁ ▸ hpush₂ ▸ h.map hg⟩
  rw [hequiv, ← hd_sq]
  by_cases hd0 : d = 0
  · rw [hd0, sq, zero_mul, balleWangGaussianDelta_of_nonpos _ le_rfl,
      isApproxIndistinguishable_iff_forall]
    constructor
    · intro h
      have h0 := (h ∅ MeasurableSet.empty).1
      have h1 := (h Set.univ MeasurableSet.univ).1
      simp only [measureReal_empty, mul_zero, zero_add] at h0
      simp only [probReal_univ, mul_one] at h1
      exact max_le (by linarith) h0
    · intro hδ E _
      rw [approxIndistinguishableReal_iff]
      have hmax := max_le_iff.mp hδ
      have h1 : (gaussianReal 0 1).real E ≤ Real.exp ε * (gaussianReal 0 1).real E + δ := by
        have hP_nonneg : 0 ≤ (gaussianReal 0 1).real E := measureReal_nonneg
        have hP_le : (gaussianReal 0 1).real E ≤ 1 :=
          (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
        by_cases hε : 0 ≤ ε
        · have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
          nlinarith [hmax.2]
        · have hsub : 0 ≤ 1 - Real.exp ε :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (not_le.mp hε).le)
          nlinarith [hmax.1]
      exact ⟨h1, h1⟩
  · have hdpos : 0 < d := lt_of_le_of_ne (div_nonneg (abs_nonneg _) hspos.le) (Ne.symm hd0)
    have hdsq : 0 < d ^ 2 := sq_pos_of_pos hdpos
    have hsqrt_dsq : Real.sqrt (d ^ 2) = d := Real.sqrt_sq hdpos.le
    rw [isApproxIndistinguishable_iff_forall]
    constructor
    · intro h
      set a : ℝ := d / 2 - ε / d
      have hE := (h (Set.Iic a) measurableSet_Iic).1
      have hval : (gaussianReal 0 1).real (Set.Iic a) -
          Real.exp ε * (gaussianReal d 1).real (Set.Iic a) =
          balleWangGaussianDelta ε (d ^ 2) := by
        rw [gaussianReal_real_Iic 0 a, gaussianReal_real_Iic d a,
          balleWangGaussianDelta_of_pos ε hdsq, hsqrt_dsq]
        have ha1 : 0 - a = (ε - d ^ 2 / 2) / d := by
          dsimp [a]; field_simp [hdpos.ne']; ring
        have ha2 : d - a = (ε + d ^ 2 / 2) / d := by
          dsimp [a]; field_simp [hdpos.ne']; ring
        rw [ha1, ha2]
      linarith
    · intro hδ E hE
      rw [approxIndistinguishableReal_iff]
      have h1 : (gaussianReal 0 1).real E -
          Real.exp ε * (gaussianReal d 1).real E ≤ balleWangGaussianDelta ε (d ^ 2) := by
        simpa [hsqrt_dsq] using gaussianReal_hockey_stick_bound hdsq (ε := ε) hE
      let swap : ℝ → ℝ := fun x ↦ d - x
      have hswap_meas : Measurable swap := measurable_const.sub measurable_id
      have hswap₁ : (gaussianReal 0 1).map swap = gaussianReal d 1 := by
        simpa [swap] using (gaussianReal_map_const_sub d (μ := 0) (v := 1))
      have hswap₂ : (gaussianReal d 1).map swap = gaussianReal 0 1 := by
        simpa [swap, sub_self] using (gaussianReal_map_const_sub d (μ := d) (v := 1))
      have h2 : (gaussianReal d 1).real E -
          Real.exp ε * (gaussianReal 0 1).real E ≤ balleWangGaussianDelta ε (d ^ 2) := by
        have hE' : MeasurableSet (swap ⁻¹' E) := hswap_meas hE
        have hbound := gaussianReal_hockey_stick_bound hdsq (ε := ε) hE'
        rw [hsqrt_dsq, ← map_measureReal_apply hswap_meas hE,
          ← map_measureReal_apply hswap_meas hE, hswap₁, hswap₂] at hbound
        exact hbound
      exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `balleWangGaussianDelta` on $[0, \infty)$ for $\varepsilon \ge 0$: if
$0 \le \nu_1 \le \nu_2$, then
$\delta_{\mathrm{BW}}(\varepsilon, \nu_1) \le \delta_{\mathrm{BW}}(\varepsilon, \nu_2)$. -/
theorem balleWangGaussianDelta_mono_of_le {ε ν₁ ν₂ : ℝ} (hε : 0 ≤ ε) (hν₁ : 0 ≤ ν₁)
    (hle : ν₁ ≤ ν₂) : balleWangGaussianDelta ε ν₁ ≤ balleWangGaussianDelta ε ν₂ := by
  by_cases h1 : ν₁ = 0
  · rw [h1, balleWangGaussianDelta_of_nonneg_of_nonpos hε le_rfl]
    exact balleWangGaussianDelta_nonneg ε ν₂
  · have hpos₁ : 0 < ν₁ := lt_of_le_of_ne hν₁ (Ne.symm h1)
    have hpos₂ : 0 < ν₂ := lt_of_lt_of_le hpos₁ hle
    exact (strictMonoOn_balleWangGaussianDelta ε).monotoneOn hpos₁ hpos₂ hle

/-- Exact Balle--Wang $(\varepsilon, \delta)$-indistinguishability for univariate Gaussians with
variance $v > 0$ under an upper bound $(\mu_1 - \mu_2)^2 / v \le \nu$ ($\varepsilon \ge 0$). -/
theorem isApproxIndistinguishable_gaussianReal_balleWang {μ₁ μ₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {ε ν δ : ℝ} (hε : 0 ≤ ε) (hν : (μ₁ - μ₂) ^ 2 / (v : ℝ) ≤ ν)
    (hδ : balleWangGaussianDelta ε ν ≤ δ) :
    IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  rw [isApproxIndistinguishable_gaussianReal_iff_balleWang hv]
  have hnonneg : 0 ≤ (μ₁ - μ₂) ^ 2 / (v : ℝ) := div_nonneg (sq_nonneg _) v.coe_nonneg
  exact (balleWangGaussianDelta_mono_of_le hε hnonneg hν).trans hδ

/-- Gaussian-tail sufficient condition for $(\varepsilon, \delta)$-indistinguishability of
univariate Gaussians: if $(\mu_1 - \mu_2)^2 / v \le \nu$ ($\nu > 0$, $\varepsilon \ge 0$) and
$2\,Q\bigl((\varepsilon - \nu/2)/\sqrt{\nu}\bigr) \le \delta$, then
$\mathcal{N}(\mu_1, v) \approx_{\varepsilon, \delta} \mathcal{N}(\mu_2, v)$. -/
theorem isApproxIndistinguishable_gaussianReal_of_gaussianQ {μ₁ μ₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {ε ν δ : ℝ} (hε : 0 ≤ ε) (hνpos : 0 < ν) (hν : (μ₁ - μ₂) ^ 2 / (v : ℝ) ≤ ν)
    (hδ : 2 * gaussianQ ((ε - ν / 2) / Real.sqrt ν) ≤ δ) :
    IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  refine isApproxIndistinguishable_gaussianReal_balleWang hv hε hν ?_
  have hQpos : 0 < gaussianQ ((ε - ν / 2) / Real.sqrt ν) := gaussianQ_pos _
  exact (balleWangGaussianDelta_le_gaussianQ ε hνpos).trans (by linarith)

/-- Scalar Gaussian differential privacy mechanism: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$
has sensitivity $\Delta$ and noise scale $\sigma > 0$ satisfies
$\delta_{\mathrm{BW}}(\varepsilon, (\Delta/\sigma)^2) \le \delta$ ($\varepsilon \ge 0$), then
$S \mapsto \mathcal{N}(q(S), \sigma^2)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianScalar_balleWang {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ σ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ Δ)
    (hδ : balleWangGaussianDelta ε ((Δ / σ) ^ 2) ≤ δ) :
    IsDifferentiallyPrivate
      (fun S ↦ gaussianReal (q S) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro heq
    have hcoe : ((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal heq
    simp [hσ.ne'] at hcoe
  refine isApproxIndistinguishable_gaussianReal_balleWang hv hε ?_ hδ
  have hle : |q S - q S'| ^ 2 ≤ Δ ^ 2 := by
    have habs : 0 ≤ |q S - q S'| := abs_nonneg _
    have hΔ : 0 ≤ Δ := habs.trans (hq S S' hAdj)
    nlinarith [hq S S' hAdj]
  rw [sq_abs] at hle
  calc
    (q S - q S') ^ 2 / (σ ^ 2) ≤ Δ ^ 2 / σ ^ 2 :=
      div_le_div_of_nonneg_right hle (sq_nonneg σ)
    _ = (Δ / σ) ^ 2 := by rw [div_pow]

end BalleWang

/-! ### Unconditional base-case and sharpness witnesses -/

section Witnesses

/-- Base-case witness: $\mathcal{N}(0, 1)$ and $\mathcal{N}(1, 1)$ are
$(0, \delta_{\mathrm{BW}}(0, 1))$-indistinguishable. -/
lemma isApproxIndistinguishable_gaussianReal_unit_shift :
    IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1)
      (gaussianReal 0 1) (gaussianReal 1 1) := by
  rw [isApproxIndistinguishable_gaussianReal_iff_balleWang one_ne_zero]
  norm_num

/-- Sharpness witness: halving the exact Balle--Wang slack causes
$(0, \delta_{\mathrm{BW}}(0, 1)/2)$ indistinguishability of $\mathcal{N}(0, 1)$ and
$\mathcal{N}(1, 1)$ to fail. -/
lemma not_isApproxIndistinguishable_gaussianReal_unit_shift_half :
    ¬ IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1 / 2)
        (gaussianReal 0 1) (gaussianReal 1 1) := by
  rw [isApproxIndistinguishable_gaussianReal_iff_balleWang one_ne_zero]
  have hpos : 0 < balleWangGaussianDelta 0 1 := by
    rw [balleWangGaussianDelta_of_pos 0 zero_lt_one, Real.exp_zero, one_mul,
      Real.sqrt_one, div_one, div_one]
    have hlt : gaussianQ (1 / 2) < gaussianQ (-1 / 2) := strictAnti_gaussianQ (by norm_num)
    linarith [show (0 - 1 / 2 : ℝ) = -1 / 2 by norm_num,
      show (0 + 1 / 2 : ℝ) = 1 / 2 by norm_num]
  norm_num
  linarith

/-- Negative sensitivity witness: without a sensitivity bound on
$q : (\mathrm{Fin}\,2 \to \mathbb{R}) \to \mathbb{R}$, the scalar Gaussian mechanism
$S \mapsto \mathcal{N}(q(S), 1)$ fails $(1, 1/2)$-DP for $q(S) = S(0)$. -/
lemma not_isDifferentiallyPrivate_gaussianScalar_unbounded :
    ¬ IsDifferentiallyPrivate
        (fun (S : Fin 2 → ℝ) ↦ gaussianReal (S 0) 1) 1 (1 / 2) := by
  intro hDP
  let S : Fin 2 → ℝ := fun _ ↦ 0
  let S' : Fin 2 → ℝ := Function.update S 0 10
  have hInd := ((isDifferentiallyPrivate_iff _ _ _).mp hDP S S'
    (adjacentDatasets_update S 0 10)).approxIndistinguishableReal
    (measurableSet_Iic (a := (5 : ℝ)))
  have hP : (gaussianReal (0 : ℝ) 1).real (Set.Iic 5) = gaussianQ (-5) := by
    simpa using gaussianReal_real_Iic 0 5
  have hQ : (gaussianReal (10 : ℝ) 1).real (Set.Iic 5) = gaussianQ 5 := by
    simpa [show (10 - 5 : ℝ) = 5 by norm_num] using gaussianReal_real_Iic 10 5
  have hle := hInd.1
  simp only [S, S', Function.update_self, hP, hQ] at hle
  have h5 : gaussianQ 5 < (1 / 2) * Real.exp (-25 / 2) := by
    simpa [show (5 : ℝ) ^ 2 = 25 by norm_num] using
      gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) < 5)
  have hm5 : gaussianQ (-5) = 1 - gaussianQ 5 := by simpa using gaussianQ_neg 5
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [hneg]
  have hexp_bound : Real.exp (1 : ℝ) ≤ 4 := by
    have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_neg : Real.exp (-25 / 2 : ℝ) ≤ 1 / 10 := by
    have h12 : (1 : ℝ) + 25 / 2 ≤ Real.exp (25 / 2) := by
      have h := Real.add_one_le_exp (25 / 2 : ℝ)
      linarith
    have hinv : Real.exp (-25 / 2 : ℝ) = (Real.exp (25 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hq5_small : gaussianQ 5 ≤ 1 / 20 := by linarith
  nlinarith [gaussianQ_pos 5]

end Witnesses

end InformationTheory
