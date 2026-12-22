/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# One-Dimensional Sharp Young Convolution Inequality

This module develops Beckner's sharp Young convolution constants and proves the one-dimensional
sharp Young inequality in trilinear and convolution forms via Barthe's optimal-transport proof,
together with strict non-vacuity and exact Gaussian extremizer witnesses.

## Main declarations

- Beckner–Brascamp–Lieb constants: `MeasureTheory.becknerYoungConst`,
  `MeasureTheory.becknerYoungConst_def`, `MeasureTheory.becknerYoungConst_pos`,
  `MeasureTheory.becknerYoungConst_eq_of_holderConjugate`,
  `MeasureTheory.becknerYoungConst_mul_conj`, `MeasureTheory.becknerYoungConst_two`,
  `MeasureTheory.becknerYoungConst_one_div`,
  `MeasureTheory.becknerYoungConst_three_div_two_pow_three`,
  `MeasureTheory.becknerYoungConst_three_div_two_pow_three_lt_one`,
  `MeasureTheory.becknerTrilinearConst`, `MeasureTheory.becknerTrilinearConst_def`,
  `MeasureTheory.becknerTrilinearConst_pos`,
  `MeasureTheory.becknerTrilinearConst_eq_mul_becknerYoungConst`,
  `MeasureTheory.becknerTrilinearConst_two_thirds`.
- 1D Sharp Young trilinear inequality:
  `MeasureTheory.lintegral_lintegral_rpow_add_le_becknerTrilinearConst`.
- 1D Sharp Young convolution inequality: `MeasureTheory.lintegral_rpow_conv_le_becknerYoungConst`.
- Gaussian extremizer witness:
  `MeasureTheory.lintegral_lintegral_rpow_add_gaussian_eq_becknerTrilinearConst`.

## References

* Dylan J. Altschuler, Pandelis Dodos, Konstantin Tikhomirov, Konstantinos Tyros, *A universal
  threshold for geometric embeddings of trees*, arXiv:2504.15212 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix NNReal

/-! ### Section 1: Beckner–Brascamp–Lieb Constants -/

/-- **Beckner's sharp Young constant** $C_p = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2}$, where
$p' = p / (p - 1)$ is the Hölder conjugate of $p > 1$. -/
def becknerYoungConst (p : ℝ) : ℝ := Real.sqrt (p ^ (1 / p) / (p / (p - 1)) ^ (1 - 1 / p))

/-- Defining formula for `becknerYoungConst`. -/
theorem becknerYoungConst_def (p : ℝ) :
    becknerYoungConst p = Real.sqrt (p ^ (1 / p) / (p / (p - 1)) ^ (1 - 1 / p)) := rfl

/-- `becknerYoungConst p` is strictly positive for `1 < p`. -/
theorem becknerYoungConst_pos {p : ℝ} (hp : 1 < p) : 0 < becknerYoungConst p := by
  rw [becknerYoungConst_def]; have hp0 : 0 < p := zero_lt_one.trans hp
  exact Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos hp0 _)
    (Real.rpow_pos_of_pos (div_pos hp0 (sub_pos.mpr hp)) _))

/-- Formula for `becknerYoungConst p` given a Hölder conjugate pair `p.HolderConjugate q`. -/
theorem becknerYoungConst_eq_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) :
    becknerYoungConst p = Real.sqrt (p ^ (1 / p) / q ^ (1 / q)) := by
  rw [becknerYoungConst_def, ← hpq.conjugate_eq, show 1 - 1 / p = 1 / q by
    simpa only [one_div] using hpq.one_sub_inv]

/-- Product of `becknerYoungConst` at conjugate exponents equals `1`. -/
theorem becknerYoungConst_mul_conj {p q : ℝ} (hpq : p.HolderConjugate q) :
    becknerYoungConst p * becknerYoungConst q = 1 := by
  rw [becknerYoungConst_eq_of_holderConjugate hpq, becknerYoungConst_eq_of_holderConjugate hpq.symm]
  have hp0 := Real.rpow_pos_of_pos hpq.pos (1 / p)
  have hq0 := Real.rpow_pos_of_pos hpq.symm.pos (1 / q)
  rw [← Real.sqrt_mul (div_nonneg hp0.le hq0.le), show (p ^ (1 / p) / q ^ (1 / q)) *
    (q ^ (1 / q) / p ^ (1 / p)) = 1 by field_simp [hp0.ne', hq0.ne'], Real.sqrt_one]

/-- At the self-dual exponent `p = 2`, `becknerYoungConst 2 = 1`. -/
@[simp] theorem becknerYoungConst_two : becknerYoungConst 2 = 1 := by
  rw [becknerYoungConst_eq_of_holderConjugate Real.HolderConjugate.two_two,
    div_self (by positivity : (2 : ℝ) ^ (1 / (2 : ℝ)) ≠ 0), Real.sqrt_one]

/-- Formula for `becknerYoungConst (1 / c)` when `0 < c < 1`. -/
theorem becknerYoungConst_one_div {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    becknerYoungConst (1 / c) = Real.sqrt ((1 - c) ^ (1 - c) / c ^ c) := by
  rw [becknerYoungConst_eq_of_holderConjugate (q := 1 / (1 - c))
    (by simpa only [one_div] using Real.HolderConjugate.inv_one_sub_inv hc0 hc1)]; congr 1
  simp only [one_div, inv_inv, Real.inv_rpow hc0.le, Real.inv_rpow (sub_pos.mpr hc1).le]
  rw [div_eq_mul_inv, inv_inv, inv_mul_eq_div]

/-- Exact value `becknerYoungConst (3 / 2) ^ 3 = √3 / 2`. -/
theorem becknerYoungConst_three_div_two_pow_three :
    becknerYoungConst (3 / 2) ^ 3 = Real.sqrt 3 / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / (2 / 3 : ℝ) by norm_num,
    becknerYoungConst_one_div (by norm_num) (by norm_num), show 1 - (2 / 3 : ℝ) = 1 / 3 by norm_num,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have h13 : (1 / 3 : ℝ) ^ (1 / 3 : ℝ) = (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have h23 : (2 / 3 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num)]
  rw [show (1 / 3 : ℝ) ^ (1 / 3 : ℝ) / (2 / 3 : ℝ) ^ (2 / 3 : ℝ) =
      (3 : ℝ) ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) by
    rw [h13, h23, div_mul_eq_div_div, div_eq_mul_inv _ ((3 : ℝ) ^ (-(2 / 3 : ℝ))),
      ← Real.rpow_neg (by norm_num), neg_neg, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add (by norm_num)]; norm_num [div_eq_mul_inv],
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num

/-- Strict improvement of `becknerYoungConst (3 / 2) ^ 3` over the classical constant `1`. -/
theorem becknerYoungConst_three_div_two_pow_three_lt_one : becknerYoungConst (3 / 2) ^ 3 < 1 := by
  rw [becknerYoungConst_three_div_two_pow_three]
  linarith [show Real.sqrt 3 < 2 from
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]

/-- **Beckner's trilinear sharp Young constant**
$B(c_1, c_2, c_3) =
  \bigl(\prod_{i=1}^3 (1 - c_i)^{1 - c_i} / \prod_{i=1}^3 c_i^{c_i}\bigr)^{1/2}$. -/
def becknerTrilinearConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  Real.sqrt (((1 - c₁) ^ (1 - c₁) * (1 - c₂) ^ (1 - c₂) * (1 - c₃) ^ (1 - c₃)) /
    (c₁ ^ c₁ * c₂ ^ c₂ * c₃ ^ c₃))

/-- Defining formula for `becknerTrilinearConst`. -/
theorem becknerTrilinearConst_def (c₁ c₂ c₃ : ℝ) : becknerTrilinearConst c₁ c₂ c₃ =
    Real.sqrt (((1 - c₁) ^ (1 - c₁) * (1 - c₂) ^ (1 - c₂) * (1 - c₃) ^ (1 - c₃)) /
      (c₁ ^ c₁ * c₂ ^ c₂ * c₃ ^ c₃)) := rfl

/-- `becknerTrilinearConst c₁ c₂ c₃` is strictly positive when `c₁, c₂, c₃ ∈ (0, 1)`. -/
theorem becknerTrilinearConst_pos {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) : 0 < becknerTrilinearConst c₁ c₂ c₃ := by
  rw [becknerTrilinearConst_def]
  have := sub_pos.mpr hc₁'; have := sub_pos.mpr hc₂'; have := sub_pos.mpr hc₃'
  exact Real.sqrt_pos.mpr (by positivity)

/-- Factorization of `becknerTrilinearConst` as the product of three `becknerYoungConst` values. -/
theorem becknerTrilinearConst_eq_mul_becknerYoungConst {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) :
    becknerTrilinearConst c₁ c₂ c₃ =
      becknerYoungConst (1 / c₁) * becknerYoungConst (1 / c₂) * becknerYoungConst (1 / c₃) := by
  rw [becknerTrilinearConst_def, becknerYoungConst_one_div hc₁ hc₁',
    becknerYoungConst_one_div hc₂ hc₂', becknerYoungConst_one_div hc₃ hc₃']
  have := sub_pos.mpr hc₁'; have := sub_pos.mpr hc₂'; have := sub_pos.mpr hc₃'
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring

/-- Exact value `becknerTrilinearConst (2 / 3) (2 / 3) (2 / 3) = √3 / 2`. -/
@[simp] theorem becknerTrilinearConst_two_thirds :
    becknerTrilinearConst (2 / 3) (2 / 3) (2 / 3) = Real.sqrt 3 / 2 := by
  rw [becknerTrilinearConst_eq_mul_becknerYoungConst (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), show (1 : ℝ) / (2 / 3 : ℝ) = 3 / 2 by norm_num,
    show becknerYoungConst (3 / 2) * becknerYoungConst (3 / 2) * becknerYoungConst (3 / 2) =
      becknerYoungConst (3 / 2) ^ 3 by ring, becknerYoungConst_three_div_two_pow_three]

/-! ### Section 2: Barthe's 1D Optimal-Transport Proof of Sharp Young's Trilinear Inequality -/

private lemma measurable_trilinear_real {c₁ c₂ c₃ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f₁ p.1 ^ c₁ * f₂ p.2 ^ c₂ * f₃ (p.1 + p.2) ^ c₃)) :=
  ((((hf₁.comp measurable_fst).pow_const c₁).mul ((hf₂.comp measurable_snd).pow_const c₂)).mul
    ((hf₃.comp (measurable_fst.add measurable_snd)).pow_const c₃)).ennreal_ofReal

private lemma exists_gaussian_transport {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f) (hf_one : ∫ x, f x = 1) :
    ∃ T T' : ℝ → ℝ, StrictMono T ∧ Continuous T' ∧ (∀ x, HasDerivAt T (T' x) x) ∧
      (∀ x, 0 < T' x) ∧ (∀ x, f x = gaussianPDFReal 0 1 (T x) * T' x) := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x ↦ (hf_pos x).le),
      hf_one, ENNReal.ofReal_one]⟩
  let F : ℝ → ℝ := cdf μ
  have hF_mono : StrictMono F :=
    TauCeti.Probability.strictMono_cdf_of_eq_withDensity rfl hf_cont.measurable.aemeasurable hf_pos
  have hF_deriv : ∀ x, HasDerivAt F (f x) x := fun x ↦
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl hf_cont.measurable.aemeasurable
      (ae_of_all _ fun t ↦ (hf_pos t).le) hf_cont.continuousAt
  have hF_mem : ∀ x, F x ∈ Ioo 0 1 := fun x ↦ ⟨(cdf_nonneg μ (x - 1)).trans_lt
    (hF_mono (sub_one_lt x)), (hF_mono (lt_add_one x)).trans_le (cdf_le_one μ (x + 1))⟩
  let ν : Measure ℝ := gaussianReal 0 1
  have hν_null : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  let Ψ : ℝ → ℝ := ν.quantile
  have hΨ_cont : ContinuousOn Ψ (Ioo 0 1) := Measure.continuousOn_quantile ν
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
  have hΨ_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt Ψ (gaussianPDFReal 0 1 (Ψ u))⁻¹ u := fun u hu ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (Ψ u)).of_local_left_inverse
      (hΨ_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
      (gaussianPDFReal_pos 0 1 (Ψ u) one_ne_zero).ne'
      (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hv ↦
        Measure.cdf_quantile_of_noAtoms ν hv.1 hv.2)
  let T : ℝ → ℝ := fun x ↦ Ψ (F x); let T' : ℝ → ℝ := fun x ↦ f x / gaussianPDFReal 0 1 (T x)
  have hT_deriv : ∀ x, HasDerivAt T (T' x) x := fun x ↦
    ((hΨ_deriv (F x) (hF_mem x)).comp x (hF_deriv x)).congr_deriv
      (by simp only [T, T', div_eq_mul_inv, mul_comm])
  have hT_cont : Continuous T := continuous_iff_continuousAt.mpr fun x ↦ (hT_deriv x).continuousAt
  have hγ_cont : Continuous (gaussianPDFReal 0 1) := by simp only [gaussianPDFReal_def]; fun_prop
  refine ⟨T, T', fun x y hxy ↦ Measure.strictMonoOn_quantile_of_noAtoms ν (hF_mem x) (hF_mem y)
      (hF_mono hxy), hf_cont.div (hγ_cont.comp hT_cont) fun _ ↦
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne', hT_deriv,
    fun x ↦ div_pos (hf_pos x) (gaussianPDFReal_pos 0 1 _ one_ne_zero), fun x ↦ ?_⟩
  simp [T', mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 (T x) one_ne_zero).ne']

private lemma barthe_orth_norm_sq {a₁ a₂ a₃ u₁ u₂ u₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha12 : 0 < a₁ + a₂) (hsum : a₁ + a₂ + a₃ = 1) :
    (√a₂ / √(a₁ + a₂) * u₁ - √a₁ / √(a₁ + a₂) * u₂) ^ 2 +
      (√(a₁ * a₃) / √(a₁ + a₂) * u₁ + √(a₂ * a₃) / √(a₁ + a₂) * u₂ + √(a₁ + a₂) * u₃) ^ 2 +
      (-√a₁ * u₁ - √a₂ * u₂ + √a₃ * u₃) ^ 2 = u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
  set s₁₂ := √(a₁ + a₂); have hs12_ne : s₁₂ ≠ 0 := (Real.sqrt_pos.mpr ha12).ne'
  rw [show (√a₂ / s₁₂ * u₁ - √a₁ / s₁₂ * u₂) ^ 2 +
      (√(a₁ * a₃) / s₁₂ * u₁ + √(a₂ * a₃) / s₁₂ * u₂ + s₁₂ * u₃) ^ 2 +
      (-√a₁ * u₁ - √a₂ * u₂ + √a₃ * u₃) ^ 2 =
      ((√a₂ ^ 2 + √a₁ ^ 2 * √a₃ ^ 2 + √a₁ ^ 2 * s₁₂ ^ 2) * u₁ ^ 2 +
        (√a₁ ^ 2 + √a₂ ^ 2 * √a₃ ^ 2 + √a₂ ^ 2 * s₁₂ ^ 2) * u₂ ^ 2 +
        ((s₁₂ ^ 2) ^ 2 + √a₃ ^ 2 * s₁₂ ^ 2) * u₃ ^ 2 +
        2 * √a₁ * √a₂ * (√a₃ ^ 2 + s₁₂ ^ 2 - 1) * u₁ * u₂) / s₁₂ ^ 2 by
      rw [Real.sqrt_mul ha₁ a₃, Real.sqrt_mul ha₂ a₃]; field_simp [hs12_ne]; ring,
    Real.sq_sqrt ha₁, Real.sq_sqrt ha₂, Real.sq_sqrt ha₃, Real.sq_sqrt ha12.le,
    show (a₂ + a₁ * a₃ + a₁ * (a₁ + a₂)) * u₁ ^ 2 + (a₁ + a₂ * a₃ + a₂ * (a₁ + a₂)) * u₂ ^ 2 +
      ((a₁ + a₂) ^ 2 + a₃ * (a₁ + a₂)) * u₃ ^ 2 +
      2 * √a₁ * √a₂ * (a₃ + (a₁ + a₂) - 1) * u₁ * u₂ =
      (a₁ + a₂) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) by rw [show a₃ = 1 - a₁ - a₂ by linarith]; ring,
    mul_div_cancel_left₀ _ ha12.ne']

private lemma barthe_orth_inj {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hsum : a₁ + a₂ + a₃ = 1) {T₁ T₂ T₃ : ℝ → ℝ}
    (hT₁ : StrictMono T₁) (hT₂ : StrictMono T₂) (hT₃ : StrictMono T₃)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    Function.Injective (fun p : ℝ × ℝ ↦
      (√a₂ / √(a₁ + a₂) * (√c₁ * T₁ p.1) - √a₁ / √(a₁ + a₂) * (√c₂ * T₂ p.2),
       √(a₁ * a₃) / √(a₁ + a₂) * (√c₁ * T₁ p.1) +
         √(a₂ * a₃) / √(a₁ + a₂) * (√c₂ * T₂ p.2) + √(a₁ + a₂) * (√c₃ * T₃ (p.1 + p.2)))) := by
  have hstep : ∀ {p q : ℝ × ℝ} {lam : ℝ},
      √c₁ * (T₁ p.1 - T₁ q.1) = -√a₁ * lam → √c₂ * (T₂ p.2 - T₂ q.2) = -√a₂ * lam →
      √c₃ * (T₃ (p.1 + p.2) - T₃ (q.1 + q.2)) = √a₃ * lam → 0 < lam → False :=
    fun {p q lam} he1 he2 he3 hgt ↦ by
      have hp1 := hT₁.lt_iff_lt.mp (sub_neg.mp (neg_of_mul_neg_right
        (he1 ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr ha₁)) hgt)
        (Real.sqrt_nonneg c₁)))
      have hp2 := hT₂.lt_iff_lt.mp (sub_neg.mp (neg_of_mul_neg_right
        (he2 ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr ha₂)) hgt)
        (Real.sqrt_nonneg c₂)))
      linarith [he3 ▸ mul_pos (Real.sqrt_pos.mpr ha₃) hgt,
        mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hc₃) (sub_neg.mpr (hT₃ (add_lt_add hp1 hp2)))]
  intro p q hpq; obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
  set s₁₂ := √(a₁ + a₂); set d₁ := √c₁ * (T₁ p.1 - T₁ q.1)
  set d₂ := √c₂ * (T₂ p.2 - T₂ q.2); set d₃ := √c₃ * (T₃ (p.1 + p.2) - T₃ (q.1 + q.2))
  have hd1 : √a₂ / s₁₂ * d₁ - √a₁ / s₁₂ * d₂ = 0 := by
    linarith [sub_eq_zero.mpr h1, show √a₂ / s₁₂ * d₁ - √a₁ / s₁₂ * d₂ =
      (√a₂ / s₁₂ * (√c₁ * T₁ p.1) - √a₁ / s₁₂ * (√c₂ * T₂ p.2)) -
      (√a₂ / s₁₂ * (√c₁ * T₁ q.1) - √a₁ / s₁₂ * (√c₂ * T₂ q.2)) by simp only [d₁, d₂]; ring]
  have hd2 : √(a₁ * a₃) / s₁₂ * d₁ + √(a₂ * a₃) / s₁₂ * d₂ + s₁₂ * d₃ = 0 := by
    linarith [sub_eq_zero.mpr h2, show √(a₁ * a₃) / s₁₂ * d₁ + √(a₂ * a₃) / s₁₂ * d₂ + s₁₂ * d₃ =
      (√(a₁ * a₃) / s₁₂ * (√c₁ * T₁ p.1) + √(a₂ * a₃) / s₁₂ * (√c₂ * T₂ p.2) +
        s₁₂ * (√c₃ * T₃ (p.1 + p.2))) -
      (√(a₁ * a₃) / s₁₂ * (√c₁ * T₁ q.1) + √(a₂ * a₃) / s₁₂ * (√c₂ * T₂ q.2) +
        s₁₂ * (√c₃ * T₃ (q.1 + q.2))) by simp only [d₁, d₂, d₃]; ring]
  set lam := -√a₁ * d₁ - √a₂ * d₂ + √a₃ * d₃
  have hnorm := barthe_orth_norm_sq ha₁.le ha₂.le ha₃.le (add_pos ha₁ ha₂) hsum
    (u₁ := d₁) (u₂ := d₂) (u₃ := d₃)
  change (√a₂ / s₁₂ * d₁ - √a₁ / s₁₂ * d₂) ^ 2 +
    (√(a₁ * a₃) / s₁₂ * d₁ + √(a₂ * a₃) / s₁₂ * d₂ + s₁₂ * d₃) ^ 2 + lam ^ 2 = _ at hnorm
  rw [hd1, hd2] at hnorm
  have hdiff_sq : (d₁ + √a₁ * lam) ^ 2 + (d₂ + √a₂ * lam) ^ 2 + (d₃ - √a₃ * lam) ^ 2 = 0 := by
    calc (d₁ + √a₁ * lam) ^ 2 + (d₂ + √a₂ * lam) ^ 2 + (d₃ - √a₃ * lam) ^ 2
        = (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) + 2 * lam * (√a₁ * d₁ + √a₂ * d₂ - √a₃ * d₃) +
            lam ^ 2 * (√a₁ ^ 2 + √a₂ ^ 2 + √a₃ ^ 2) := by ring
      _ = lam ^ 2 + 2 * lam * (-lam) + lam ^ 2 * 1 := by
          rw [show d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = lam ^ 2 by linarith,
            show √a₁ * d₁ + √a₂ * d₂ - √a₃ * d₃ = -lam by simp only [lam]; ring,
            Real.sq_sqrt ha₁.le, Real.sq_sqrt ha₂.le, Real.sq_sqrt ha₃.le, hsum]
      _ = 0 := by ring
  have hsq0 : ∀ {x y z : ℝ}, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 := fun {x y z} h ↦
    sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
  have hd1_eq : d₁ = -√a₁ * lam := by linarith [hsq0 hdiff_sq]
  have hd2_eq : d₂ = -√a₂ * lam := by
    linarith [hsq0 (show (d₂ + √a₂ * lam) ^ 2 + (d₁ + √a₁ * lam) ^ 2 + (d₃ - √a₃ * lam) ^ 2 = 0
      by linarith)]
  have hd3_eq : d₃ = √a₃ * lam := by
    linarith [hsq0 (show (d₃ - √a₃ * lam) ^ 2 + (d₁ + √a₁ * lam) ^ 2 + (d₂ + √a₂ * lam) ^ 2 = 0
      by linarith)]
  have hlam0 : lam = 0 := by
    rcases lt_trichotomy lam 0 with hlt | hzero | hgt
    · exact False.elim (hstep (p := q) (q := p) (lam := -lam)
        (by simp only [d₁] at hd1_eq; linarith) (by simp only [d₂] at hd2_eq; linarith)
        (by simp only [d₃] at hd3_eq; linarith) (neg_pos.mpr hlt))
    · exact hzero
    · exact False.elim (hstep hd1_eq hd2_eq hd3_eq hgt)
  rw [hlam0, mul_zero] at hd1_eq hd2_eq
  exact Prod.ext
    (hT₁.injective (sub_eq_zero.mp ((mul_eq_zero.mp hd1_eq).resolve_left (by positivity))))
    (hT₂.injective (sub_eq_zero.mp ((mul_eq_zero.mp hd2_eq).resolve_left (by positivity))))

private lemma barthe_det_ge {c₁ c₂ c₃ u₁ u₂ u₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1)
    (hsum : c₁ + c₂ + c₃ = 2) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) :
    (becknerTrilinearConst c₁ c₂ c₃)⁻¹ * u₁ ^ c₁ * u₂ ^ c₂ * u₃ ^ c₃ ≤
      √((1 - c₁) * c₂ * c₃) * u₂ * u₃ + √((1 - c₂) * c₁ * c₃) * u₁ * u₃ +
        √((1 - c₃) * c₁ * c₂) * u₁ * u₂ := by
  set a₁ := 1 - c₁; set a₂ := 1 - c₂; set a₃ := 1 - c₃
  have ha₁ : 0 < a₁ := sub_pos.mpr hc₁'; have ha₂ : 0 < a₂ := sub_pos.mpr hc₂'
  have ha₃ : 0 < a₃ := sub_pos.mpr hc₃'
  have hasum : a₁ + a₂ + a₃ = 1 := by simp only [a₁, a₂, a₃]; linarith
  set p₁ := √(c₂ * c₃ / a₁) * u₂ * u₃; set p₂ := √(c₁ * c₃ / a₂) * u₁ * u₃
  set p₃ := √(c₁ * c₂ / a₃) * u₁ * u₂
  have hmul_sq : ∀ {a x : ℝ}, 0 < a → a * √(x / a) = √(a * x) := fun {a x} ha ↦ by
    have h1 : √(a ^ 2) * √(x / a) = √(a * x) := by
      rw [← Real.sqrt_mul (sq_nonneg a)]; congr 1; field_simp [ha.ne']
    rwa [Real.sqrt_sq ha.le] at h1
  have harith : a₁ * p₁ + a₂ * p₂ + a₃ * p₃ =
      √(a₁ * c₂ * c₃) * u₂ * u₃ + √(a₂ * c₁ * c₃) * u₁ * u₃ + √(a₃ * c₁ * c₂) * u₁ * u₂ := by
    simp only [p₁, p₂, p₃]
    rw [← mul_assoc a₁, ← mul_assoc a₁, hmul_sq ha₁, ← mul_assoc a₂, ← mul_assoc a₂, hmul_sq ha₂,
      ← mul_assoc a₃, ← mul_assoc a₃, hmul_sq ha₃]; simp only [mul_assoc]
  have hrpow_term : ∀ {q a u v : ℝ}, 0 ≤ q → 0 ≤ u → 0 ≤ v →
      (√q * u * v) ^ a = q ^ (a / 2) * u ^ a * v ^ a := fun hq hu hv ↦ by
    rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hu) hv,
      Real.mul_rpow (Real.sqrt_nonneg _) hu, Real.sqrt_eq_rpow, ← Real.rpow_mul hq]; ring_nf
  have hgeom : p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ =
      (becknerTrilinearConst c₁ c₂ c₃)⁻¹ * u₁ ^ c₁ * u₂ ^ c₂ * u₃ ^ c₃ := by
    rw [hrpow_term (by positivity) hu₂.le hu₃.le, hrpow_term (by positivity) hu₁.le hu₃.le,
      hrpow_term (by positivity) hu₁.le hu₂.le]
    have hexp_pair : ∀ (x s t r : ℝ), 0 < x → s + t = r → x ^ (s / 2) * x ^ (t / 2) = √(x ^ r) :=
      fun x s t r hx hst ↦ by
        rw [← Real.rpow_add hx, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; linarith
    have hexp_half : ∀ {a : ℝ}, 0 < a → a ^ (a / 2) = √(a ^ a) := fun ha ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; ring_nf
    have hc_const : (c₂ * c₃ / a₁) ^ (a₁ / 2) * (c₁ * c₃ / a₂) ^ (a₂ / 2) *
        (c₁ * c₂ / a₃) ^ (a₃ / 2) = (becknerTrilinearConst c₁ c₂ c₃)⁻¹ := by
      rw [Real.div_rpow (by positivity) ha₁.le, Real.div_rpow (by positivity) ha₂.le,
        Real.div_rpow (by positivity) ha₃.le, Real.mul_rpow hc₂.le hc₃.le,
        Real.mul_rpow hc₁.le hc₃.le, Real.mul_rpow hc₁.le hc₂.le]
      calc (c₂ ^ (a₁ / 2) * c₃ ^ (a₁ / 2) / a₁ ^ (a₁ / 2)) *
            (c₁ ^ (a₂ / 2) * c₃ ^ (a₂ / 2) / a₂ ^ (a₂ / 2)) *
            (c₁ ^ (a₃ / 2) * c₂ ^ (a₃ / 2) / a₃ ^ (a₃ / 2))
          = (c₁ ^ (a₂ / 2) * c₁ ^ (a₃ / 2)) * (c₂ ^ (a₁ / 2) * c₂ ^ (a₃ / 2)) *
              (c₃ ^ (a₁ / 2) * c₃ ^ (a₂ / 2)) /
              (a₁ ^ (a₁ / 2) * a₂ ^ (a₂ / 2) * a₃ ^ (a₃ / 2)) := by ring
        _ = (√(c₁ ^ c₁) * √(c₂ ^ c₂) * √(c₃ ^ c₃)) /
              (√(a₁ ^ a₁) * √(a₂ ^ a₂) * √(a₃ ^ a₃)) := by
            rw [hexp_pair c₁ a₂ a₃ c₁ hc₁ (by simp only [a₂, a₃]; linarith),
              hexp_pair c₂ a₁ a₃ c₂ hc₂ (by simp only [a₁, a₃]; linarith),
              hexp_pair c₃ a₁ a₂ c₃ hc₃ (by simp only [a₁, a₂]; linarith),
              hexp_half ha₁, hexp_half ha₂, hexp_half ha₃]
        _ = (becknerTrilinearConst c₁ c₂ c₃)⁻¹ := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
              ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
              ← Real.sqrt_div (by positivity), becknerTrilinearConst_def, ← Real.sqrt_inv, inv_div]
    have hu_e : ∀ (u s t r : ℝ), 0 < u → s + t = r → u ^ s * u ^ t = u ^ r :=
      fun u s t r hu hst ↦ by rw [← Real.rpow_add hu, hst]
    calc (c₂ * c₃ / a₁) ^ (a₁ / 2) * u₂ ^ a₁ * u₃ ^ a₁ *
          ((c₁ * c₃ / a₂) ^ (a₂ / 2) * u₁ ^ a₂ * u₃ ^ a₂) *
          ((c₁ * c₂ / a₃) ^ (a₃ / 2) * u₁ ^ a₃ * u₂ ^ a₃)
        = ((c₂ * c₃ / a₁) ^ (a₁ / 2) * (c₁ * c₃ / a₂) ^ (a₂ / 2) * (c₁ * c₂ / a₃) ^ (a₃ / 2)) *
            (u₁ ^ a₂ * u₁ ^ a₃) * (u₂ ^ a₁ * u₂ ^ a₃) * (u₃ ^ a₁ * u₃ ^ a₂) := by ring
      _ = (becknerTrilinearConst c₁ c₂ c₃)⁻¹ * u₁ ^ c₁ * u₂ ^ c₂ * u₃ ^ c₃ := by
          rw [hc_const, hu_e u₁ a₂ a₃ c₁ hu₁ (by simp only [a₂, a₃]; linarith),
            hu_e u₂ a₁ a₃ c₂ hu₂ (by simp only [a₁, a₃]; linarith),
            hu_e u₃ a₁ a₂ c₃ hu₃ (by simp only [a₁, a₂]; linarith)]
  rw [← harith, ← hgeom]
  exact Real.geom_mean_le_arith_mean3_weighted ha₁.le ha₂.le ha₃.le
    (by positivity) (by positivity) (by positivity) hasum

private lemma lintegral_lintegral_rpow_add_le_of_cont_pos
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) (hsum : c₁ + c₂ + c₃ = 2) {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₃_cont : Continuous f₃)
    (hf₁_pos : ∀ x, 0 < f₁ x) (hf₂_pos : ∀ x, 0 < f₂ x) (hf₃_pos : ∀ x, 0 < f₃ x)
    (hf₁_int : Integrable f₁) (hf₂_int : Integrable f₂) (hf₃_int : Integrable f₃)
    (hf₁_one : ∫ x, f₁ x = 1) (hf₂_one : ∫ x, f₂ x = 1) (hf₃_one : ∫ x, f₃ x = 1) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃) ≤
      ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨T₁, T₁', hT₁_mono, hT₁'_cont, hT₁_deriv, hT₁_pos, hT₁_fac⟩ :=
    exists_gaussian_transport hf₁_cont hf₁_pos hf₁_int hf₁_one
  obtain ⟨T₂, T₂', hT₂_mono, hT₂'_cont, hT₂_deriv, hT₂_pos, hT₂_fac⟩ :=
    exists_gaussian_transport hf₂_cont hf₂_pos hf₂_int hf₂_one
  obtain ⟨T₃, T₃', hT₃_mono, hT₃'_cont, hT₃_deriv, hT₃_pos, hT₃_fac⟩ :=
    exists_gaussian_transport hf₃_cont hf₃_pos hf₃_int hf₃_one
  set a₁ := 1 - c₁; set a₂ := 1 - c₂; set a₃ := 1 - c₃
  have ha₁ : 0 < a₁ := sub_pos.mpr hc₁'; have ha₂ : 0 < a₂ := sub_pos.mpr hc₂'
  have ha₃ : 0 < a₃ := sub_pos.mpr hc₃'
  have hasum : a₁ + a₂ + a₃ = 1 := by simp only [a₁, a₂, a₃]; linarith
  set s₁₂ := √(a₁ + a₂); have hs12_pos : 0 < s₁₂ := Real.sqrt_pos.mpr (add_pos ha₁ ha₂)
  let Θ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (√a₂ / s₁₂ * (√c₁ * T₁ p.1) - √a₁ / s₁₂ * (√c₂ * T₂ p.2),
     √(a₁ * a₃) / s₁₂ * (√c₁ * T₁ p.1) + √(a₂ * a₃) / s₁₂ * (√c₂ * T₂ p.2) +
       s₁₂ * (√c₃ * T₃ (p.1 + p.2)))
  let M : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ Matrix.of ![
    ![√a₂ / s₁₂ * (√c₁ * T₁' p.1), -(√a₁ / s₁₂ * (√c₂ * T₂' p.2))],
    ![√(a₁ * a₃) / s₁₂ * (√c₁ * T₁' p.1) + s₁₂ * (√c₃ * T₃' (p.1 + p.2)),
      √(a₂ * a₃) / s₁₂ * (√c₂ * T₂' p.2) + s₁₂ * (√c₃ * T₃' (p.1 + p.2))]]
  let DΘ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p ↦
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) (M p)).toContinuousLinearMap
  have hΘ_inj : InjOn Θ Set.univ := fun p _ q _ h ↦
    barthe_orth_inj ha₁ ha₂ ha₃ hasum hT₁_mono hT₂_mono hT₃_mono hc₁ hc₂ hc₃ h
  have hΘ_fderiv : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), HasFDerivWithinAt Θ (DΘ p) Set.univ p := by
    intro p _; refine HasFDerivAt.hasFDerivWithinAt ?_
    have hd1 := (hT₁_deriv p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hd2 := (hT₂_deriv p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hd3 := (hT₃_deriv (p.1 + p.2)).comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    refine ((((hd1.const_mul √c₁).const_mul (√a₂ / s₁₂)).sub
      ((hd2.const_mul √c₂).const_mul (√a₁ / s₁₂))).prodMk
      ((((hd1.const_mul √c₁).const_mul (√(a₁ * a₃) / s₁₂)).add
        ((hd2.const_mul √c₂).const_mul (√(a₂ * a₃) / s₁₂))).add
        ((hd3.const_mul √c₃).const_mul s₁₂))).congr_fderiv ?_
    simp only [DΘ, M, Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [mul_assoc, mul_left_comm, mul_comm, add_comm, add_assoc]
  have hDΘ_det : ∀ p : ℝ × ℝ, (DΘ p).det = √(a₁ * c₂ * c₃) * T₂' p.2 * T₃' (p.1 + p.2) +
      √(a₂ * c₁ * c₃) * T₁' p.1 * T₃' (p.1 + p.2) +
      √(a₃ * c₁ * c₂) * T₁' p.1 * T₂' p.2 := fun p ↦ by
    simp only [DΘ, M, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show √a₂ / s₁₂ * (√c₁ * T₁' p.1) *
        (√(a₂ * a₃) / s₁₂ * (√c₂ * T₂' p.2) + s₁₂ * (√c₃ * T₃' (p.1 + p.2))) -
        -(√a₁ / s₁₂ * (√c₂ * T₂' p.2)) *
        (√(a₁ * a₃) / s₁₂ * (√c₁ * T₁' p.1) + s₁₂ * (√c₃ * T₃' (p.1 + p.2))) =
        ((√a₂ ^ 2 + √a₁ ^ 2) / s₁₂ ^ 2) * √a₃ * (√c₁ * √c₂) * T₁' p.1 * T₂' p.2 +
        √a₂ * (√c₁ * √c₃) * T₁' p.1 * T₃' (p.1 + p.2) +
        √a₁ * (√c₂ * √c₃) * T₂' p.2 * T₃' (p.1 + p.2) by
      rw [Real.sqrt_mul ha₁.le a₃, Real.sqrt_mul ha₂.le a₃]; field_simp [hs12_pos.ne']; ring,
      Real.sq_sqrt ha₁.le, Real.sq_sqrt ha₂.le, Real.sq_sqrt (add_pos ha₁ ha₂).le,
      add_comm a₂ a₁, div_self (add_pos ha₁ ha₂).ne', one_mul,
      ← Real.sqrt_mul hc₁.le c₂, ← Real.sqrt_mul hc₁.le c₃, ← Real.sqrt_mul hc₂.le c₃,
      ← Real.sqrt_mul ha₁.le, ← Real.sqrt_mul ha₂.le, ← Real.sqrt_mul ha₃.le,
      ← mul_assoc, ← mul_assoc, ← mul_assoc]; ring
  have hB_pos := becknerTrilinearConst_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃'
  have hpoint : ∀ p : ℝ × ℝ, f₁ p.1 ^ c₁ * f₂ p.2 ^ c₂ * f₃ (p.1 + p.2) ^ c₃ ≤
      becknerTrilinearConst c₁ c₂ c₃ *
        (gaussianPDFReal 0 1 (Θ p).1 * gaussianPDFReal 0 1 (Θ p).2 * |(DΘ p).det|) := fun p ↦ by
    rw [hT₁_fac p.1, hT₂_fac p.2, hT₃_fac (p.1 + p.2),
      Real.mul_rpow (gaussianPDFReal_nonneg _ _ _) (hT₁_pos p.1).le,
      Real.mul_rpow (gaussianPDFReal_nonneg _ _ _) (hT₂_pos p.2).le,
      Real.mul_rpow (gaussianPDFReal_nonneg _ _ _) (hT₃_pos (p.1 + p.2)).le]
    have hγ_bound : gaussianPDFReal 0 1 (T₁ p.1) ^ c₁ * gaussianPDFReal 0 1 (T₂ p.2) ^ c₂ *
        gaussianPDFReal 0 1 (T₃ (p.1 + p.2)) ^ c₃ ≤
        gaussianPDFReal 0 1 (Θ p).1 * gaussianPDFReal 0 1 (Θ p).2 := by
      simp only [show ∀ t, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) from
        fun t ↦ by simp [gaussianPDFReal]]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
      have hnorm_le : (Θ p).1 ^ 2 + (Θ p).2 ^ 2 ≤
          c₁ * T₁ p.1 ^ 2 + c₂ * T₂ p.2 ^ 2 + c₃ * T₃ (p.1 + p.2) ^ 2 := by
        have hnb := barthe_orth_norm_sq ha₁.le ha₂.le ha₃.le (add_pos ha₁ ha₂) hasum
          (u₁ := √c₁ * T₁ p.1) (u₂ := √c₂ * T₂ p.2) (u₃ := √c₃ * T₃ (p.1 + p.2))
        change (Θ p).1 ^ 2 + (Θ p).2 ^ 2 + _ = _ at hnb
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₁.le, Real.sq_sqrt hc₂.le,
          Real.sq_sqrt hc₃.le] at hnb
        linarith [sq_nonneg (-√a₁ * (√c₁ * T₁ p.1) - √a₂ * (√c₂ * T₂ p.2) +
          √a₃ * (√c₃ * T₃ (p.1 + p.2)))]
      calc ((√(2 * π))⁻¹ ^ c₁ * Real.exp (-T₁ p.1 ^ 2 / 2 * c₁)) *
            ((√(2 * π))⁻¹ ^ c₂ * Real.exp (-T₂ p.2 ^ 2 / 2 * c₂)) *
            ((√(2 * π))⁻¹ ^ c₃ * Real.exp (-T₃ (p.1 + p.2) ^ 2 / 2 * c₃))
          = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
              Real.exp (-(c₁ * T₁ p.1 ^ 2 + c₂ * T₂ p.2 ^ 2 + c₃ * T₃ (p.1 + p.2) ^ 2) / 2) := by
            rw [show ((√(2 * π))⁻¹ ^ c₁ * Real.exp (-T₁ p.1 ^ 2 / 2 * c₁)) *
                ((√(2 * π))⁻¹ ^ c₂ * Real.exp (-T₂ p.2 ^ 2 / 2 * c₂)) *
                ((√(2 * π))⁻¹ ^ c₃ * Real.exp (-T₃ (p.1 + p.2) ^ 2 / 2 * c₃)) =
                ((√(2 * π))⁻¹ ^ c₁ * (√(2 * π))⁻¹ ^ c₂ * (√(2 * π))⁻¹ ^ c₃) *
                (Real.exp (-T₁ p.1 ^ 2 / 2 * c₁) * Real.exp (-T₂ p.2 ^ 2 / 2 * c₂) *
                  Real.exp (-T₃ (p.1 + p.2) ^ 2 / 2 * c₃)) by ring,
              ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), hsum,
              Real.rpow_two, sq, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * Real.exp (-((Θ p).1 ^ 2 + (Θ p).2 ^ 2) / 2) := by
            gcongr
        _ = (√(2 * π))⁻¹ * Real.exp (-(Θ p).1 ^ 2 / 2) *
              ((√(2 * π))⁻¹ * Real.exp (-(Θ p).2 ^ 2 / 2)) := by
            rw [show -((Θ p).1 ^ 2 + (Θ p).2 ^ 2) / 2 = -(Θ p).1 ^ 2 / 2 + -(Θ p).2 ^ 2 / 2
              by ring, Real.exp_add]; ring
    have := hT₁_pos p.1; have := hT₂_pos p.2; have := hT₃_pos (p.1 + p.2)
    have hdet_pos : 0 < (DΘ p).det := by rw [hDΘ_det]; positivity
    have hdet_ge' : T₁' p.1 ^ c₁ * T₂' p.2 ^ c₂ * T₃' (p.1 + p.2) ^ c₃ ≤
        becknerTrilinearConst c₁ c₂ c₃ * |(DΘ p).det| := by
      have hge := barthe_det_ge hc₁ hc₂ hc₃ hc₁' hc₂' hc₃' hsum
        (hT₁_pos p.1) (hT₂_pos p.2) (hT₃_pos (p.1 + p.2))
      rw [← hDΘ_det, ← abs_of_pos hdet_pos] at hge
      calc T₁' p.1 ^ c₁ * T₂' p.2 ^ c₂ * T₃' (p.1 + p.2) ^ c₃
          = becknerTrilinearConst c₁ c₂ c₃ * ((becknerTrilinearConst c₁ c₂ c₃)⁻¹ *
              T₁' p.1 ^ c₁ * T₂' p.2 ^ c₂ * T₃' (p.1 + p.2) ^ c₃) := by field_simp [hB_pos.ne']
        _ ≤ becknerTrilinearConst c₁ c₂ c₃ * |(DΘ p).det| := by gcongr
    calc (gaussianPDFReal 0 1 (T₁ p.1) ^ c₁ * T₁' p.1 ^ c₁) *
          (gaussianPDFReal 0 1 (T₂ p.2) ^ c₂ * T₂' p.2 ^ c₂) *
          (gaussianPDFReal 0 1 (T₃ (p.1 + p.2)) ^ c₃ * T₃' (p.1 + p.2) ^ c₃)
        = (gaussianPDFReal 0 1 (T₁ p.1) ^ c₁ * gaussianPDFReal 0 1 (T₂ p.2) ^ c₂ *
            gaussianPDFReal 0 1 (T₃ (p.1 + p.2)) ^ c₃) *
            (T₁' p.1 ^ c₁ * T₂' p.2 ^ c₂ * T₃' (p.1 + p.2) ^ c₃) := by ring
      _ ≤ (gaussianPDFReal 0 1 (Θ p).1 * gaussianPDFReal 0 1 (Θ p).2) *
            (becknerTrilinearConst c₁ c₂ c₃ * |(DΘ p).det|) :=
          mul_le_mul hγ_bound hdet_ge' (by positivity)
            (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      _ = becknerTrilinearConst c₁ c₂ c₃ *
            (gaussianPDFReal 0 1 (Θ p).1 * gaussianPDFReal 0 1 (Θ p).2 * |(DΘ p).det|) := by ring
  let G : ℝ × ℝ → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2)
  have hcov : ∫⁻ z in Θ '' Set.univ, G z = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |(DΘ p).det| * G (Θ p) := by
    rw [← setLIntegral_univ (fun p ↦ ENNReal.ofReal |(DΘ p).det| * G (Θ p))]
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hΘ_fderiv
      hΘ_inj G
  have hG_int : ∫⁻ z : ℝ × ℝ, G z = 1 := by
    change ∫⁻ z : ℝ × ℝ, G z ∂(volume.prod volume) = 1; rw [lintegral_prod _ (by fun_prop)]
    have h1 := lintegral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
    simp_rw [G, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _),
      lintegral_const_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal, h1, mul_one, h1]
  have hΘ_meas : Measurable Θ := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ T₁ p.1) :=
      hT₁_mono.monotone.measurable.comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ T₂ p.2) :=
      hT₂_mono.monotone.measurable.comp measurable_snd
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ T₃ (p.1 + p.2)) :=
      hT₃_mono.monotone.measurable.comp (measurable_fst.add measurable_snd)
    exact Measurable.prodMk
      ((measurable_const.mul (measurable_const.mul hm1)).sub
        (measurable_const.mul (measurable_const.mul hm2)))
      (((measurable_const.mul (measurable_const.mul hm1)).add
        (measurable_const.mul (measurable_const.mul hm2))).add
        (measurable_const.mul (measurable_const.mul hm3)))
  have hdet_meas : Measurable (fun p : ℝ × ℝ ↦ |(DΘ p).det|) := by
    simp_rw [hDΘ_det]
    exact (show Continuous (fun p : ℝ × ℝ ↦ √(a₁ * c₂ * c₃) * T₂' p.2 * T₃' (p.1 + p.2) +
        √(a₂ * c₁ * c₃) * T₁' p.1 * T₃' (p.1 + p.2) +
        √(a₃ * c₁ * c₂) * T₁' p.1 * T₂' p.2) by fun_prop).abs.measurable
  rw [lintegral_lintegral (measurable_trilinear_real hf₁_cont.measurable hf₂_cont.measurable
    hf₃_cont.measurable).aemeasurable]
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f₁ p.1 ^ c₁ * f₂ p.2 ^ c₂ * f₃ (p.1 + p.2) ^ c₃)
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
          (ENNReal.ofReal |(DΘ p).det| * G (Θ p)) := lintegral_mono fun p ↦ by
        have h1 := ENNReal.ofReal_le_ofReal (hpoint p)
        rw [ENNReal.ofReal_mul hB_pos.le, ENNReal.ofReal_mul
          (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _))] at h1
        simpa only [G, mul_comm (ENNReal.ofReal |(DΘ p).det|)] using h1
    _ = ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |(DΘ p).det| * G (Θ p) :=
        lintegral_const_mul _ (hdet_meas.ennreal_ofReal.mul
          ((((measurable_gaussianPDFReal 0 1).comp (measurable_fst.comp hΘ_meas)).mul
            ((measurable_gaussianPDFReal 0 1).comp (measurable_snd.comp hΘ_meas))).ennreal_ofReal))
    _ ≤ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) * ∫⁻ z : ℝ × ℝ, G z := by
        rw [← hcov]; exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) := by rw [hG_int, mul_one]

private lemma lintegral_lintegral_rpow_add_le_of_cont_nonneg
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) (hsum : c₁ + c₂ + c₃ = 2) {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) (hf₃_cont : Continuous f₃)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hf₃_nn : ∀ x, 0 ≤ f₃ x)
    (hf₁_int : Integrable f₁) (hf₂_int : Integrable f₂) (hf₃_int : Integrable f₃) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃) ≤
      ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
        ENNReal.ofReal ((∫ x, f₁ x) ^ c₁ * (∫ x, f₂ x) ^ c₂ * (∫ x, f₃ x) ^ c₃) := by
  set I₁ := ∫ x, f₁ x; set I₂ := ∫ x, f₂ x; set I₃ := ∫ x, f₃ x
  have heq0 : ∀ {f : ℝ → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → Integrable f → ∫ x, f x = 0 →
      ∀ x, f x = 0 := fun hf hnn hint h0 x ↦
    congrFun ((hf.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hnn hint).mp h0)) x
  by_cases h0 : I₁ = 0 ∨ I₂ = 0 ∨ I₃ = 0
  · have hzero : ∀ x y : ℝ, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃ = 0 := by
      rcases h0 with h | h | h
      · exact fun x y ↦ by simp [heq0 hf₁_cont hf₁_nn hf₁_int h x, Real.zero_rpow hc₁.ne']
      · exact fun x y ↦ by simp [heq0 hf₂_cont hf₂_nn hf₂_int h y, Real.zero_rpow hc₂.ne']
      · exact fun x y ↦ by simp [heq0 hf₃_cont hf₃_nn hf₃_int h (x + y), Real.zero_rpow hc₃.ne']
    simp [hzero]
  push Not at h0; rcases h0 with ⟨hI₁_ne, hI₂_ne, hI₃_ne⟩
  have hI₁ : 0 < I₁ := lt_of_le_of_ne (integral_nonneg hf₁_nn) (Ne.symm hI₁_ne)
  have hI₂ : 0 < I₂ := lt_of_le_of_ne (integral_nonneg hf₂_nn) (Ne.symm hI₂_ne)
  have hI₃ : 0 < I₃ := lt_of_le_of_ne (integral_nonneg hf₃_nn) (Ne.symm hI₃_ne)
  let γ := gaussianPDFReal 0 1
  have hγ_cont : Continuous γ := by simp only [γ, gaussianPDFReal_def]; fun_prop
  have hγ_pos : ∀ x, 0 < γ x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hγ_int : Integrable γ := integrable_gaussianPDFReal 0 1
  have hγ_one : ∫ x, γ x = 1 := integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
  let δ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let u : (ℝ → ℝ) → ℝ → ℕ → ℝ → ℝ := fun f I n x ↦ (f x + δ n * γ x) / (I + δ n)
  have hu_props : ∀ {f : ℝ → ℝ} {I : ℝ} (n : ℕ), Continuous f → (∀ x, 0 ≤ f x) → Integrable f →
      ∫ x, f x = I → 0 < I →
      Continuous (u f I n) ∧ (∀ x, 0 < u f I n x) ∧ Integrable (u f I n) ∧ ∫ x, u f I n x = 1 :=
    fun {f I} n hfc hfnn hfi hfI hIp ↦ by
      have hδ : 0 < δ n := inv_pos.mpr (by positivity)
      refine ⟨(hfc.add (continuous_const.mul hγ_cont)).div_const _, fun x ↦ div_pos
          (add_pos_of_nonneg_of_pos (hfnn x) (mul_pos hδ (hγ_pos x))) (add_pos hIp hδ),
        (hfi.add (hγ_int.const_mul _)).div_const _, ?_⟩
      rw [integral_div, integral_add hfi (hγ_int.const_mul _), integral_const_mul, hfI, hγ_one,
        mul_one, div_self (add_pos hIp hδ).ne']
  have hmeas_n : ∀ n, Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (u f₁ I₁ n p.1 ^ c₁ * u f₂ I₂ n p.2 ^ c₂ * u f₃ I₃ n (p.1 + p.2) ^ c₃)) := fun n ↦
    measurable_trilinear_real (hu_props n hf₁_cont hf₁_nn hf₁_int rfl hI₁).1.measurable
      (hu_props n hf₂_cont hf₂_nn hf₂_int rfl hI₂).1.measurable
      (hu_props n hf₃_cont hf₃_nn hf₃_int rfl hI₃).1.measurable
  have hstep : ∀ n : ℕ, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (u f₁ I₁ n p.1 ^ c₁ * u f₂ I₂ n p.2 ^ c₂ * u f₃ I₃ n (p.1 + p.2) ^ c₃)
      ∂(volume.prod volume) ≤ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) := fun n ↦ by
    obtain ⟨hc1, hp1, hi1, ho1⟩ := hu_props n hf₁_cont hf₁_nn hf₁_int rfl hI₁
    obtain ⟨hc2, hp2, hi2, ho2⟩ := hu_props n hf₂_cont hf₂_nn hf₂_int rfl hI₂
    obtain ⟨hc3, hp3, hi3, ho3⟩ := hu_props n hf₃_cont hf₃_nn hf₃_int rfl hI₃
    rw [lintegral_prod _ (hmeas_n n).aemeasurable]
    exact lintegral_lintegral_rpow_add_le_of_cont_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃' hsum
      hc1 hc2 hc3 hp1 hp2 hp3 hi1 hi2 hi3 ho1 ho2 ho3
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_lim : ∀ {a b I c : ℝ} (hI : I ≠ 0) (hc : 0 ≤ c),
      Tendsto (fun n ↦ ((a + δ n * b) / (I + δ n)) ^ c) atTop (𝓝 ((a / I) ^ c)) :=
    fun {a b I c} hI hc ↦ by
      have hnum : Tendsto (fun n ↦ a + δ n * b) atTop (𝓝 (a + 0 * b)) :=
        tendsto_const_nhds.add (hδ0.mul_const b)
      have hden : Tendsto (fun n ↦ I + δ n) atTop (𝓝 (I + 0)) := tendsto_const_nhds.add hδ0
      have hdiv := hnum.div hden (by simpa only [add_zero] using hI)
      rw [zero_mul, add_zero, add_zero] at hdiv
      exact (continuousAt_rpow_const _ _ (Or.inr hc)).tendsto.comp hdiv
  have hlim : ∀ p : ℝ × ℝ, Tendsto (fun n ↦ ENNReal.ofReal
      (u f₁ I₁ n p.1 ^ c₁ * u f₂ I₂ n p.2 ^ c₂ * u f₃ I₃ n (p.1 + p.2) ^ c₃)) atTop
      (𝓝 (ENNReal.ofReal
        ((f₁ p.1 / I₁) ^ c₁ * (f₂ p.2 / I₂) ^ c₂ * (f₃ (p.1 + p.2) / I₃) ^ c₃))) := fun p ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hu_lim hI₁_ne hc₁.le).mul (hu_lim hI₂_ne hc₂.le)).mul (hu_lim hI₃_ne hc₃.le))
  have hfatou : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      ((f₁ p.1 / I₁) ^ c₁ * (f₂ p.2 / I₂) ^ c₂ * (f₃ (p.1 + p.2) / I₃) ^ c₃)
      ∂(volume.prod volume) ≤ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) :=
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
            ((f₁ p.1 / I₁) ^ c₁ * (f₂ p.2 / I₂) ^ c₂ * (f₃ (p.1 + p.2) / I₃) ^ c₃)
          ∂(volume.prod volume)
        = ∫⁻ p : ℝ × ℝ, liminf (fun n ↦ ENNReal.ofReal
            (u f₁ I₁ n p.1 ^ c₁ * u f₂ I₂ n p.2 ^ c₂ * u f₃ I₃ n (p.1 + p.2) ^ c₃)) atTop
            ∂(volume.prod volume) := by congr 1; ext p; exact (hlim p).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
            (u f₁ I₁ n p.1 ^ c₁ * u f₂ I₂ n p.2 ^ c₂ * u f₃ I₃ n (p.1 + p.2) ^ c₃)
            ∂(volume.prod volume)) atTop := lintegral_liminf_le hmeas_n
      _ ≤ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently
  rw [lintegral_lintegral (μ := volume) (ν := volume)
    (measurable_trilinear_real hf₁_cont.measurable hf₂_cont.measurable
      hf₃_cont.measurable).aemeasurable]
  simp_rw [show ∀ p : ℝ × ℝ, ENNReal.ofReal (f₁ p.1 ^ c₁ * f₂ p.2 ^ c₂ * f₃ (p.1 + p.2) ^ c₃) =
      ENNReal.ofReal (I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃) *
        ENNReal.ofReal ((f₁ p.1 / I₁) ^ c₁ * (f₂ p.2 / I₂) ^ c₂ * (f₃ (p.1 + p.2) / I₃) ^ c₃) from
    fun p ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [Real.div_rpow (hf₁_nn p.1) hI₁.le, Real.div_rpow (hf₂_nn p.2) hI₂.le,
        Real.div_rpow (hf₃_nn (p.1 + p.2)) hI₃.le]
      field_simp [(Real.rpow_pos_of_pos hI₁ _).ne', (Real.rpow_pos_of_pos hI₂ _).ne',
        (Real.rpow_pos_of_pos hI₃ _).ne']]
  rw [lintegral_const_mul'' _ (measurable_trilinear_real (hf₁_cont.measurable.div_const I₁)
      (hf₂_cont.measurable.div_const I₂) (hf₃_cont.measurable.div_const I₃)).aemeasurable,
    mul_comm (ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃))]
  exact mul_le_mul_right hfatou _

private lemma exists_nonneg_cont_approx_ae {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h) (hh_nn : ∀ x, 0 ≤ h x) :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ n, Continuous (ψ n)) ∧ (∀ n x, 0 ≤ ψ n x) ∧ (∀ n, Integrable (ψ n)) ∧
      Tendsto (fun n ↦ ∫ x, ψ n x) atTop (𝓝 (∫ x, h x)) ∧
      (∀ᵐ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (h x))) := by
  have hex : ∀ n : ℕ, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x, 0 ≤ ψ x) ∧ Integrable ψ ∧
      (∫ x, |h x - ψ x| ≤ (1 / 2 : ℝ) ^ n) := fun n ↦ by
    obtain ⟨φ, hφ_supp, hφ_le, hφ_cont, hφ_int⟩ :=
      hh_int.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity)
    let ψ : ℝ → ℝ := fun x ↦ max (φ x) 0
    have hψ_cont : Continuous ψ := hφ_cont.max continuous_const
    have hψ_int : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport
      (hφ_supp.mono fun x hx hx0 ↦ by
        change max (φ x) 0 ≠ 0 at hx; rw [hx0, max_self] at hx; exact hx rfl)
    refine ⟨ψ, hψ_cont, fun x ↦ le_max_right _ _, hψ_int,
      (integral_mono (hh_int.sub hψ_int).abs (hh_int.sub hφ_int).norm fun x ↦ ?_).trans hφ_le⟩
    rw [Real.norm_eq_abs]; change |h x - max (φ x) 0| ≤ |h x - φ x|
    rcases le_total (φ x) 0 with hx | hx
    · rw [max_eq_right hx, sub_zero, abs_of_nonneg (hh_nn x),
        abs_of_nonneg (sub_nonneg.mpr (hx.trans (hh_nn x)))]; linarith
    · rw [max_eq_left hx]
  choose ψ hψ_cont hψ_nn hψ_int hψ_le using hex
  have hm : ∀ n : ℕ, Measurable (fun x ↦ ENNReal.ofReal |h x - ψ n x|) := fun n ↦
    (continuous_abs.measurable.comp (hh_meas.sub (hψ_cont n).measurable)).ennreal_ofReal
  have hsum : ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal |h x - ψ n x| < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
    calc ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal |h x - ψ n x|
        = ∑' n : ℕ, ENNReal.ofReal (∫ x, |h x - ψ n x|) := by
          congr 1; ext n; exact (ofReal_integral_eq_lintegral_ofReal (hh_int.sub (hψ_int n)).abs
            (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by gcongr with n; exact hψ_le n
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_lim : ∀ᵐ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (h x)) := by
    filter_upwards [(ae_lt_top (Measurable.tsum hm) hsum.ne).mono fun _ hx ↦ hx.ne] with x hx
    have hs : Summable (fun n ↦ |h x - ψ n x|) := by
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hs.tendsto_atTop_zero.congr fun n ↦ by rw [Real.norm_eq_abs, abs_sub_comm]
  refine ⟨ψ, hψ_cont, hψ_nn, hψ_int, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)),
    hae_lim⟩
  rw [Real.norm_eq_abs, abs_sub_comm, ← integral_sub hh_int (hψ_int n)]
  exact abs_integral_le_integral_abs.trans (hψ_le n)

private lemma lintegral_lintegral_rpow_add_le_of_lintegral_eq_one
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) (hsum : c₁ + c₂ + c₃ = 2)
    {f₁ f₂ f₃ : ℝ → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃)
    (hI₁ : ∫⁻ x, f₁ x = 1) (hI₂ : ∫⁻ y, f₂ y = 1) (hI₃ : ∫⁻ z, f₃ z = 1) :
    ∫⁻ x, ∫⁻ y, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃ ≤
      ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) := by
  let h₁ : ℝ → ℝ := fun x ↦ (f₁ x).toReal; let h₂ : ℝ → ℝ := fun x ↦ (f₂ x).toReal
  let h₃ : ℝ → ℝ := fun x ↦ (f₃ x).toReal
  have hh_approx : ∀ {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ x, f x = 1 →
      (∀ᵐ x, ENNReal.ofReal (f x).toReal = f x) ∧
      ∃ ψ : ℕ → ℝ → ℝ, (∀ n, Continuous (ψ n)) ∧ (∀ n x, 0 ≤ ψ n x) ∧
        (∀ n, Integrable (ψ n)) ∧ Tendsto (fun n ↦ ∫ x, ψ n x) atTop (𝓝 1) ∧
        (∀ᵐ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (f x).toReal)) := fun {f} hf hI ↦ by
    have hne : ∫⁻ x, f x ∂volume ≠ ⊤ := hI ▸ ENNReal.one_ne_top
    have hint := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hne
    have hae : ∀ᵐ x, ENNReal.ofReal (f x).toReal = f x :=
      (ae_lt_top hf hne).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne
    have hone : ∫ x, (f x).toReal = 1 := ENNReal.ofReal_eq_one.mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        lintegral_congr_ae hae, hI]
    obtain ⟨ψ, hc, hnn, hi, hlim, hψae⟩ :=
      exists_nonneg_cont_approx_ae hf.ennreal_toReal hint (fun _ ↦ ENNReal.toReal_nonneg)
    exact ⟨hae, ψ, hc, hnn, hi, hone ▸ hlim, hψae⟩
  obtain ⟨hh₁_eq, ψ₁, hψ₁_cont, hψ₁_nn, hψ₁_int, hψ₁_lim, hψ₁_ae⟩ := hh_approx hf₁ hI₁
  obtain ⟨hh₂_eq, ψ₂, hψ₂_cont, hψ₂_nn, hψ₂_int, hψ₂_lim, hψ₂_ae⟩ := hh_approx hf₂ hI₂
  obtain ⟨hh₃_eq, ψ₃, hψ₃_cont, hψ₃_nn, hψ₃_int, hψ₃_lim, hψ₃_ae⟩ := hh_approx hf₃ hI₃
  have hae_add_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun n ↦ ψ₃ n (p.1 + p.2)) atTop (𝓝 (h₃ (p.1 + p.2))) := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards with x
      exact (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae hψ₃_ae
    · exact measurableSet_tendsto_fun
        (fun n ↦ (hψ₃_cont n).measurable.comp (measurable_fst.add measurable_snd))
        (hf₃.ennreal_toReal.comp (measurable_fst.add measurable_snd))
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun n ↦ ENNReal.ofReal (ψ₁ n p.1 ^ c₁ * ψ₂ n p.2 ^ c₂ * ψ₃ n (p.1 + p.2) ^ c₃))
        atTop (𝓝 (ENNReal.ofReal (h₁ p.1 ^ c₁ * h₂ p.2 ^ c₂ * h₃ (p.1 + p.2) ^ c₃))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hψ₁_ae,
      Measure.quasiMeasurePreserving_snd.ae hψ₂_ae, hae_add_lim] with p hp1 hp2 hp3
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((continuousAt_rpow_const _ _ (Or.inr hc₁.le)).tendsto.comp hp1).mul
        ((continuousAt_rpow_const _ _ (Or.inr hc₂.le)).tendsto.comp hp2)).mul
        ((continuousAt_rpow_const _ _ (Or.inr hc₃.le)).tendsto.comp hp3))
  have hRHS_lim : Tendsto (fun n ↦ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
      ENNReal.ofReal ((∫ x, ψ₁ n x) ^ c₁ * (∫ x, ψ₂ n x) ^ c₂ * (∫ x, ψ₃ n x) ^ c₃))
      atTop (𝓝 (ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃))) := by
    have hmul : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x, ψ₁ n x) ^ c₁ * (∫ x, ψ₂ n x) ^ c₂ *
        (∫ x, ψ₃ n x) ^ c₃)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow, mul_one, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((((continuousAt_rpow_const _ _ (Or.inr hc₁.le)).tendsto.comp hψ₁_lim).mul
            ((continuousAt_rpow_const _ _ (Or.inr hc₂.le)).tendsto.comp hψ₂_lim)).mul
            ((continuousAt_rpow_const _ _ (Or.inr hc₃.le)).tendsto.comp hψ₃_lim))
    simpa only [mul_one] using ENNReal.Tendsto.const_mul hmul (Or.inr ENNReal.ofReal_ne_top)
  have hmeas_n : ∀ n, Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (ψ₁ n p.1 ^ c₁ * ψ₂ n p.2 ^ c₂ * ψ₃ n (p.1 + p.2) ^ c₃)) := fun n ↦
    measurable_trilinear_real (hψ₁_cont n).measurable (hψ₂_cont n).measurable
      (hψ₃_cont n).measurable
  have hfatou : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (h₁ p.1 ^ c₁ * h₂ p.2 ^ c₂ * h₃ (p.1 + p.2) ^ c₃)
      ∂(volume.prod volume) ≤ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) :=
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (h₁ p.1 ^ c₁ * h₂ p.2 ^ c₂ * h₃ (p.1 + p.2) ^ c₃)
          ∂(volume.prod volume)
        = ∫⁻ p : ℝ × ℝ, liminf (fun n ↦ ENNReal.ofReal
            (ψ₁ n p.1 ^ c₁ * ψ₂ n p.2 ^ c₂ * ψ₃ n (p.1 + p.2) ^ c₃)) atTop ∂(volume.prod volume) :=
          lintegral_congr_ae (hae_prod.mono fun _ hp ↦ hp.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
            (ψ₁ n p.1 ^ c₁ * ψ₂ n p.2 ^ c₂ * ψ₃ n (p.1 + p.2) ^ c₃) ∂(volume.prod volume))
            atTop := lintegral_liminf_le hmeas_n
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
            ENNReal.ofReal ((∫ x, ψ₁ n x) ^ c₁ * (∫ x, ψ₂ n x) ^ c₂ * (∫ x, ψ₃ n x) ^ c₃))
            atTop := liminf_le_liminf (Eventually.of_forall fun n ↦ by
          rw [lintegral_prod _ (hmeas_n n).aemeasurable]
          exact lintegral_lintegral_rpow_add_le_of_cont_nonneg hc₁ hc₂ hc₃ hc₁' hc₂' hc₃' hsum
            (hψ₁_cont n) (hψ₂_cont n) (hψ₃_cont n) (hψ₁_nn n) (hψ₂_nn n) (hψ₃_nn n)
            (hψ₁_int n) (hψ₂_int n) (hψ₃_int n))
      _ = ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) := hRHS_lim.liminf_eq
  rw [lintegral_lintegral (μ := volume) (ν := volume)
    ((((hf₁.comp measurable_fst).pow_const c₁).mul ((hf₂.comp measurable_snd).pow_const c₂)).mul
      ((hf₃.comp (measurable_fst.add measurable_snd)).pow_const c₃)).aemeasurable,
    ← lintegral_congr_ae (g := fun p : ℝ × ℝ ↦ f₁ p.1 ^ c₁ * f₂ p.2 ^ c₂ * f₃ (p.1 + p.2) ^ c₃)
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (h₁ p.1 ^ c₁ * h₂ p.2 ^ c₂ * h₃ (p.1 + p.2) ^ c₃))]
  · exact hfatou
  · have h3 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        ENNReal.ofReal (h₃ (p.1 + p.2)) = f₃ (p.1 + p.2) := by
      rw [Measure.ae_prod_iff_ae_ae]
      · filter_upwards with x
        exact (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae hh₃_eq
      · exact measurableSet_eq_fun
          (hf₃.ennreal_toReal.comp (measurable_fst.add measurable_snd)).ennreal_ofReal
          (hf₃.comp (measurable_fst.add measurable_snd))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh₁_eq,
      Measure.quasiMeasurePreserving_snd.ae hh₂_eq, h3] with p hp1 hp2 hp3
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hc₁.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hc₂.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hc₃.le, hp1, hp2, hp3]

/-- **Barthe's 1D sharp Young trilinear inequality**: for exponents `c₁, c₂, c₃ ∈ (0, 1)` with
`c₁ + c₂ + c₃ = 2` and any measurable `f₁, f₂, f₃ : ℝ → ℝ≥0∞`,
$$\int_{\mathbb{R}} \int_{\mathbb{R}} f_1(x)^{c_1} f_2(y)^{c_2} f_3(x + y)^{c_3}\,dy\,dx
  \le B(c_1, c_2, c_3) \Bigl(\int_{\mathbb{R}} f_1\Bigr)^{c_1}
  \Bigl(\int_{\mathbb{R}} f_2\Bigr)^{c_2} \Bigl(\int_{\mathbb{R}} f_3\Bigr)^{c_3}.$$ -/
theorem lintegral_lintegral_rpow_add_le_becknerTrilinearConst
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) (hsum : c₁ + c₂ + c₃ = 2)
    {f₁ f₂ f₃ : ℝ → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    ∫⁻ x, ∫⁻ y, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃ ≤
      ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) *
        (∫⁻ x, f₁ x) ^ c₁ * (∫⁻ y, f₂ y) ^ c₂ * (∫⁻ z, f₃ z) ^ c₃ := by
  set I₁ := ∫⁻ x, f₁ x; set I₂ := ∫⁻ y, f₂ y; set I₃ := ∫⁻ z, f₃ z
  have hmeas_out : Measurable (fun x ↦ ∫⁻ y, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃) :=
    ((((hf₁.comp measurable_fst).pow_const c₁).mul ((hf₂.comp measurable_snd).pow_const c₂)).mul
      ((hf₃.comp (measurable_fst.add measurable_snd)).pow_const c₃)).lintegral_prod_right'
  have hmeas_in : ∀ x, Measurable (fun y ↦ f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃) := fun x ↦
    (measurable_const.mul (hf₂.pow_const c₂)).mul
      ((hf₃.comp (measurable_const.add measurable_id)).pow_const c₃)
  by_cases h0 : I₁ = 0 ∨ I₂ = 0 ∨ I₃ = 0
  · have hlhs : ∫⁻ x, ∫⁻ y, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃ = 0 := by
      rcases h0 with h | h | h
      · exact (lintegral_eq_zero_iff hmeas_out).mpr (((lintegral_eq_zero_iff hf₁).mp h).mono
          fun x hx ↦ by simp [hx, ENNReal.zero_rpow_of_pos hc₁])
      · exact (lintegral_eq_zero_iff hmeas_out).mpr (ae_of_all _ fun x ↦
          (lintegral_eq_zero_iff (hmeas_in x)).mpr (((lintegral_eq_zero_iff hf₂).mp h).mono
            fun y hy ↦ by simp [hy, ENNReal.zero_rpow_of_pos hc₂]))
      · exact (lintegral_eq_zero_iff hmeas_out).mpr (ae_of_all _ fun x ↦
          (lintegral_eq_zero_iff (hmeas_in x)).mpr
            (((measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae
              ((lintegral_eq_zero_iff hf₃).mp h)).mono fun y hy ↦ by
              simp [hy, ENNReal.zero_rpow_of_pos hc₃]))
    rw [hlhs]; exact bot_le
  push Not at h0; rcases h0 with ⟨hI₁_ne0, hI₂_ne0, hI₃_ne0⟩
  by_cases htop : I₁ = ⊤ ∨ I₂ = ⊤ ∨ I₃ = ⊤
  · have hB_pos : 0 < ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) :=
      ENNReal.ofReal_pos.mpr (becknerTrilinearConst_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃')
    have h1 : 0 < I₁ ^ c₁ := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI₁_ne0) hc₁.le
    have h2 : 0 < I₂ ^ c₂ := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI₂_ne0) hc₂.le
    have h3 : 0 < I₃ ^ c₃ := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI₃_ne0) hc₃.le
    rcases htop with h | h | h
    · rw [show I₁ ^ c₁ = ⊤ by rw [h, ENNReal.top_rpow_of_pos hc₁], ENNReal.mul_top hB_pos.ne',
        ENNReal.top_mul h2.ne', ENNReal.top_mul h3.ne']; exact le_top
    · rw [show I₂ ^ c₂ = ⊤ by rw [h, ENNReal.top_rpow_of_pos hc₂],
        ENNReal.mul_top (ENNReal.mul_pos hB_pos.ne' h1.ne').ne', ENNReal.top_mul h3.ne']
      exact le_top
    · rw [show I₃ ^ c₃ = ⊤ by rw [h, ENNReal.top_rpow_of_pos hc₃],
        ENNReal.mul_top (ENNReal.mul_pos (ENNReal.mul_pos hB_pos.ne' h1.ne').ne' h2.ne').ne']
      exact le_top
  push Not at htop; rcases htop with ⟨hI₁_top, hI₂_top, hI₃_top⟩
  let g₁ : ℝ → ℝ≥0∞ := fun x ↦ I₁⁻¹ * f₁ x; let g₂ : ℝ → ℝ≥0∞ := fun y ↦ I₂⁻¹ * f₂ y
  let g₃ : ℝ → ℝ≥0∞ := fun z ↦ I₃⁻¹ * f₃ z
  have hg₁_meas : Measurable g₁ := measurable_const.mul hf₁
  have hg₂_meas : Measurable g₂ := measurable_const.mul hf₂
  have hg₃_meas : Measurable g₃ := measurable_const.mul hf₃
  have hmain := lintegral_lintegral_rpow_add_le_of_lintegral_eq_one hc₁ hc₂ hc₃ hc₁' hc₂' hc₃' hsum
    hg₁_meas hg₂_meas hg₃_meas
    (by dsimp [g₁]; rw [lintegral_const_mul _ hf₁]; exact ENNReal.inv_mul_cancel hI₁_ne0 hI₁_top)
    (by dsimp [g₂]; rw [lintegral_const_mul _ hf₂]; exact ENNReal.inv_mul_cancel hI₂_ne0 hI₂_top)
    (by dsimp [g₃]; rw [lintegral_const_mul _ hf₃]; exact ENNReal.inv_mul_cancel hI₃_ne0 hI₃_top)
  have hf_eq : ∀ x y : ℝ, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃ =
      (I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃) * (g₁ x ^ c₁ * g₂ y ^ c₂ * g₃ (x + y) ^ c₃) := fun x y ↦ by
    conv_lhs => rw [show f₁ x = I₁ * g₁ x by
        simp only [g₁, ← mul_assoc, ENNReal.mul_inv_cancel hI₁_ne0 hI₁_top, one_mul],
      show f₂ y = I₂ * g₂ y by
        simp only [g₂, ← mul_assoc, ENNReal.mul_inv_cancel hI₂_ne0 hI₂_top, one_mul],
      show f₃ (x + y) = I₃ * g₃ (x + y) by
        simp only [g₃, ← mul_assoc, ENNReal.mul_inv_cancel hI₃_ne0 hI₃_top, one_mul]]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc₁.le, ENNReal.mul_rpow_of_nonneg _ _ hc₂.le,
      ENNReal.mul_rpow_of_nonneg _ _ hc₃.le]; ring
  have hg_meas : ∀ x, Measurable (fun y ↦ g₁ x ^ c₁ * g₂ y ^ c₂ * g₃ (x + y) ^ c₃) := fun x ↦
    (measurable_const.mul (hg₂_meas.pow_const c₂)).mul
      ((hg₃_meas.comp (measurable_const.add measurable_id)).pow_const c₃)
  have hg_prod_meas : Measurable (fun x ↦ ∫⁻ y, g₁ x ^ c₁ * g₂ y ^ c₂ * g₃ (x + y) ^ c₃) :=
    (((hg₁_meas.comp measurable_fst).pow_const c₁).mul
      ((hg₂_meas.comp measurable_snd).pow_const c₂) |>.mul
      ((hg₃_meas.comp (measurable_fst.add measurable_snd)).pow_const c₃)).lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, f₁ x ^ c₁ * f₂ y ^ c₂ * f₃ (x + y) ^ c₃
      = (I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃) * ∫⁻ x, ∫⁻ y, g₁ x ^ c₁ * g₂ y ^ c₂ * g₃ (x + y) ^ c₃ := by
        simp_rw [hf_eq]; rw [← lintegral_const_mul _ hg_prod_meas]
        congr 1; ext x; exact lintegral_const_mul (I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃) (hg_meas x)
    _ ≤ (I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃) * ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) :=
        mul_le_mul_right hmain _
    _ = ENNReal.ofReal (becknerTrilinearConst c₁ c₂ c₃) * I₁ ^ c₁ * I₂ ^ c₂ * I₃ ^ c₃ := by ring

/-! ### Section 3: One-Dimensional Sharp Young Convolution Inequality -/

/-- **One-dimensional sharp Young convolution inequality**: for `1 < p, q, r` with
`1 / p + 1 / q = 1 + 1 / r` and Hölder conjugate `r'` of `r`, and measurable `f, g : ℝ → ℝ≥0∞`,
$$\Bigl(\int_{\mathbb{R}} \Bigl(\int_{\mathbb{R}} f(y)\,g(z - y)\,dy\Bigr)^r dz\Bigr)^{1/r}
  \le C_p C_q C_{r'} \Bigl(\int_{\mathbb{R}} f^p\Bigr)^{1/p}
  \Bigl(\int_{\mathbb{R}} g^q\Bigr)^{1/q}.$$ -/
theorem lintegral_rpow_conv_le_becknerYoungConst
    {p q r r' : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hrr' : r.HolderConjugate r') (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ y, f y * g (z - y)) ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') *
        (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q) := by
  set h : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y, f y * g (z - y)
  have hh_meas : Measurable h := ((hf.comp measurable_snd).mul
    (hg.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
  set c₁ := 1 / p; set c₂ := 1 / q; set c₃ := 1 / r'
  have hc₁ : 0 < c₁ := div_pos zero_lt_one (zero_lt_one.trans hp)
  have hc₂ : 0 < c₂ := div_pos zero_lt_one (zero_lt_one.trans hq)
  have hc₃ : 0 < c₃ := div_pos zero_lt_one hrr'.symm.pos
  have hc₁' : c₁ < 1 := (div_lt_one (zero_lt_one.trans hp)).mpr hp
  have hc₂' : c₂ < 1 := (div_lt_one (zero_lt_one.trans hq)).mpr hq
  have hc₃' : c₃ < 1 := (div_lt_one hrr'.symm.pos).mpr hrr'.symm.lt
  have hconj : 1 / r + 1 / r' = 1 := by simpa only [one_div] using hrr'.inv_add_inv_eq_one
  have hsum : c₁ + c₂ + c₃ = 2 := by linarith [hpqr, hconj]
  have hconst : becknerTrilinearConst c₁ c₂ c₃ =
      becknerYoungConst p * becknerYoungConst q * becknerYoungConst r' := by
    rw [becknerTrilinearConst_eq_mul_becknerYoungConst hc₁ hc₂ hc₃ hc₁' hc₂' hc₃']
    simp only [c₁, c₂, c₃, one_div, inv_inv]
  set RHS := ENNReal.ofReal (becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') *
    (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q)
  let hn : ℕ → ℝ → ℝ≥0∞ := fun n z ↦ (Set.Icc (-(n : ℝ)) n).indicator (fun z ↦ min (h z) n) z
  have hn_meas : ∀ n, Measurable (hn n) := fun n ↦
    (hh_meas.min measurable_const).indicator measurableSet_Icc
  have hn_mono : Monotone hn := fun m n hmn z ↦ by
    by_cases hm : z ∈ Set.Icc (-(m : ℝ)) m
    · have hn' : z ∈ Set.Icc (-(n : ℝ)) n :=
        ⟨by linarith [hm.1, show (m : ℝ) ≤ n by exact_mod_cast hmn],
         by linarith [hm.2, show (m : ℝ) ≤ n by exact_mod_cast hmn]⟩
      simp only [hn, Set.indicator_of_mem hm, Set.indicator_of_mem hn']
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · simp only [hn, Set.indicator_of_notMem hm, zero_le]
  have hn_sup : ∀ z, ⨆ n : ℕ, hn n z = h z := fun z ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · by_cases hz : z ∈ Set.Icc (-(n : ℝ)) n <;> simp [hn, hz]
    · obtain ⟨N, hN⟩ := exists_nat_ge |z|
      have hsub : h z ≤ ⨆ n : ℕ, min (h z) n := by
        rcases eq_or_ne (h z) ⊤ with htop | hfin
        · rw [htop]; refine le_of_eq (Eq.symm (iSup_eq_top.mpr fun b hb ↦ ?_))
          obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨k, by simp [hk]⟩
        · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hfin
          exact le_iSup_of_le k (by simp [min_eq_left hk.le])
      refine hsub.trans (iSup_le fun k ↦ le_iSup_of_le (max k N) ?_)
      have hmem : z ∈ Set.Icc (-((max k N : ℕ) : ℝ)) (max k N : ℕ) :=
        abs_le.mp (hN.trans (by exact_mod_cast le_max_right k N))
      simp only [hn, Set.indicator_of_mem hmem]
      exact min_le_min le_rfl (by exact_mod_cast le_max_left k N)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h_le_RHS : ∀ n : ℕ, ∫⁻ z, hn n z ^ r ≤ RHS ^ r := fun n ↦ by
    set Hn := ∫⁻ z, hn n z ^ r
    have hHn_lt_top : Hn < ⊤ := by
      calc Hn ≤ ∫⁻ z, (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ (n : ℝ≥0∞) ^ r) z :=
            lintegral_mono fun z ↦ by
              by_cases hz : z ∈ Set.Icc (-(n : ℝ)) n
              · simp only [hn, Set.indicator_of_mem hz]
                exact ENNReal.rpow_le_rpow (min_le_right _ _) hr0.le
              · simp [hn, hz, ENNReal.zero_rpow_of_pos hr0]
        _ = (n : ℝ≥0∞) ^ r * volume (Set.Icc (-(n : ℝ)) n) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr0.le
            (ENNReal.natCast_ne_top n)) measure_Icc_lt_top
    by_cases hHn0 : Hn = 0
    · simp [hHn0]
    have htri := lintegral_lintegral_rpow_add_le_becknerTrilinearConst hc₁ hc₂ hc₃ hc₁' hc₂' hc₃'
      hsum (hf.pow_const p) (hg.pow_const q) ((hn_meas n).pow_const r)
    rw [hconst] at htri
    have hLHS_id : ∫⁻ x, ∫⁻ y, (f x ^ p) ^ c₁ * (g y ^ q) ^ c₂ * (hn n (x + y) ^ r) ^ c₃ =
        ∫⁻ z, h z * hn n z ^ (r - 1) := by
      simp_rw [show ∀ x, (f x ^ p) ^ c₁ = f x from fun x ↦ by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans hp).ne', ENNReal.rpow_one],
        show ∀ y, (g y ^ q) ^ c₂ = g y from fun y ↦ by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans hq).ne', ENNReal.rpow_one],
        show ∀ z, (hn n z ^ r) ^ c₃ = hn n z ^ (r - 1) from fun z ↦ by
          rw [← ENNReal.rpow_mul]; congr 1; rw [show c₃ = 1 - 1 / r by linarith]
          field_simp [hr0.ne'],
        show ∀ x, ∫⁻ y, f x * g y * hn n (x + y) ^ (r - 1) =
            ∫⁻ z, f x * g (z - x) * hn n z ^ (r - 1) from fun x ↦ by
          rw [← lintegral_add_right_eq_self (fun z ↦ f x * g (z - x) * hn n z ^ (r - 1)) x]
          congr 1; ext y; simp [add_comm y x]]
      rw [lintegral_lintegral_swap]
      · congr 1; ext z; exact lintegral_mul_const (hn n z ^ (r - 1))
          (hf.mul (hg.comp (measurable_const.sub measurable_id)))
      · exact (((hf.comp measurable_fst).mul (hg.comp (measurable_snd.sub measurable_fst))).mul
          (((hn_meas n).pow_const (r - 1)).comp measurable_snd)).aemeasurable
    have hHn_bound : Hn ≤ RHS * Hn ^ c₃ := by
      refine (lintegral_mono fun z ↦ ?_).trans (hLHS_id ▸ htri)
      have hz_le : hn n z ≤ h z := by by_cases hz : z ∈ Set.Icc (-(n : ℝ)) n <;> simp [hn, hz]
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_pos.mpr hr).le, ENNReal.rpow_one]
      exact mul_le_mul_left hz_le _
    have hHnc_pos : 0 < Hn ^ c₃ := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hHn0) hc₃.le
    have hHnc_lt_top : Hn ^ c₃ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hc₃.le hHn_lt_top.ne
    have hdiv : Hn ^ (1 / r) ≤ RHS := by
      calc Hn ^ (1 / r) = (Hn ^ (1 / r) * Hn ^ c₃) * (Hn ^ c₃)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hHnc_pos.ne' hHnc_lt_top.ne, mul_one]
        _ = Hn * (Hn ^ c₃)⁻¹ := by
            rw [← ENNReal.rpow_add _ _ hHn0 hHn_lt_top.ne, show 1 / r + c₃ = 1 from hconj,
              ENNReal.rpow_one]
        _ ≤ (RHS * Hn ^ c₃) * (Hn ^ c₃)⁻¹ := mul_le_mul_left hHn_bound _
        _ = RHS := by rw [mul_assoc, ENNReal.mul_inv_cancel hHnc_pos.ne' hHnc_lt_top.ne, mul_one]
    calc Hn = (Hn ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ RHS ^ r := ENNReal.rpow_le_rpow hdiv hr0.le
  have hsup_eq : ∫⁻ z, h z ^ r = ⨆ n : ℕ, ∫⁻ z, hn n z ^ r := by
    rw [← lintegral_iSup (fun n ↦ (hn_meas n).pow_const r)
      (fun m n hmn z ↦ ENNReal.rpow_le_rpow (hn_mono hmn z) hr0.le)]
    congr 1; ext z; rw [← hn_sup z, ENNReal.iSup_rpow_of_pos hr0]
  calc (∫⁻ z, h z ^ r) ^ (1 / r) ≤ (RHS ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (hsup_eq ▸ iSup_le h_le_RHS) (div_pos zero_lt_one hr0).le
    _ = RHS := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-! ### Section 4: Sharpness and Gaussian Extremizer Witness -/

/-- **Gaussian extremizer witness**: at `c₁ = c₂ = c₃ = 2 / 3`, the standard Gaussian density
`gaussianPDF 0 1` achieves equality in `lintegral_lintegral_rpow_add_le_becknerTrilinearConst`,
confirming sharpness of `becknerTrilinearConst (2 / 3) (2 / 3) (2 / 3) = √3 / 2`. -/
theorem lintegral_lintegral_rpow_add_gaussian_eq_becknerTrilinearConst :
    ∫⁻ x, ∫⁻ y, gaussianPDF 0 1 x ^ (2 / 3 : ℝ) * gaussianPDF 0 1 y ^ (2 / 3 : ℝ) *
        gaussianPDF 0 1 (x + y) ^ (2 / 3 : ℝ) =
      ENNReal.ofReal (becknerTrilinearConst (2 / 3) (2 / 3) (2 / 3)) *
        (∫⁻ x, gaussianPDF 0 1 x) ^ (2 / 3 : ℝ) * (∫⁻ y, gaussianPDF 0 1 y) ^ (2 / 3 : ℝ) *
        (∫⁻ z, gaussianPDF 0 1 z) ^ (2 / 3 : ℝ) := by
  have hnorm : ∫⁻ x, gaussianPDF 0 1 x = 1 := by
    simp only [gaussianPDF_def]; exact lintegral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
  rw [hnorm, ENNReal.one_rpow, mul_one, mul_one, mul_one, becknerTrilinearConst_two_thirds]
  have hfun : ∀ x y : ℝ, gaussianPDF 0 1 x ^ (2 / 3 : ℝ) * gaussianPDF 0 1 y ^ (2 / 3 : ℝ) *
      gaussianPDF 0 1 (x + y) ^ (2 / 3 : ℝ) =
      ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) *
        ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (y + x / 2) ^ 2)) := fun x y ↦ by
    simp only [gaussianPDF_def, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hnn : ∀ t : ℝ, 0 ≤ (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) := fun _ ↦ by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hnn y) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hnn (x + y)) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
    calc ((√(2 * π))⁻¹ ^ (2 / 3 : ℝ) * Real.exp (-x ^ 2 / 2 * (2 / 3))) *
          ((√(2 * π))⁻¹ ^ (2 / 3 : ℝ) * Real.exp (-y ^ 2 / 2 * (2 / 3))) *
          ((√(2 * π))⁻¹ ^ (2 / 3 : ℝ) * Real.exp (-(x + y) ^ 2 / 2 * (2 / 3)))
        = (((√(2 * π))⁻¹) ^ (2 / 3 : ℝ) * ((√(2 * π))⁻¹) ^ (2 / 3 : ℝ) *
            ((√(2 * π))⁻¹) ^ (2 / 3 : ℝ)) *
            (Real.exp (-x ^ 2 / 2 * (2 / 3)) * Real.exp (-y ^ 2 / 2 * (2 / 3)) *
              Real.exp (-(x + y) ^ 2 / 2 * (2 / 3))) := by ring
      _ = (2 * π)⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
            Real.exp (-(2 / 3 : ℝ) * (y + x / 2) ^ 2) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
            show (2 / 3 : ℝ) + 2 / 3 + 2 / 3 = 2 by norm_num, Real.rpow_two, inv_pow,
            Real.sq_sqrt (by positivity), ← Real.exp_add, ← Real.exp_add,
            show -x ^ 2 / 2 * (2 / 3) + -y ^ 2 / 2 * (2 / 3) + -(x + y) ^ 2 / 2 * (2 / 3) =
              -(1 / 2 : ℝ) * x ^ 2 + -(2 / 3 : ℝ) * (y + x / 2) ^ 2 by ring,
            Real.exp_add]; ring
  simp_rw [show ∀ x : ℝ, ∫⁻ y, gaussianPDF 0 1 x ^ (2 / 3 : ℝ) * gaussianPDF 0 1 y ^ (2 / 3 : ℝ) *
      gaussianPDF 0 1 (x + y) ^ (2 / 3 : ℝ) =
      ENNReal.ofReal ((2 * π)⁻¹ * √(3 * π / 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * x ^ 2)) from fun x ↦ by
    simp_rw [hfun x]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_add_right_eq_self (fun u ↦ ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * u ^ 2)))
        (x / 2),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_gaussian, show π / (2 / 3 : ℝ) = 3 * π / 2 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_gaussian, ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [show π / (1 / 2 : ℝ) = 2 * π by ring, mul_assoc, ← Real.sqrt_mul (by positivity),
    show 3 * π / 2 * (2 * π) = 3 * π ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
  field_simp [Real.pi_pos.ne']

end MeasureTheory
