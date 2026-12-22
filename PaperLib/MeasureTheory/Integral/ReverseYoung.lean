/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.Function.ReverseHolder

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Reversed Young Convolution Inequality on Unimodular Groups and Multiplicative Rays

Dou–Zhu's reversed Young convolution inequality in the exponent regime $0 < p < 1$, $q < 0$,
$s < 0$ with $1 / q + 1 = 1 / p + 1 / s$ on arbitrary $s$-finite left-invariant
inversion-invariant measurable groups (multiplicative and additive, in `ℝ≥0∞`-valued
`lintegral` and nonnegative real Bochner `integral` forms), multiplicative-ray specializations on
$(0, \infty)$ with Haar measure $\mathrm{d}r / r$ (`MeasureTheory.haarPosReal`) and on
$\mathbb{R} \setminus \{0\}$ with Haar measure $\mathrm{d}x / |x|$
(`MeasureTheory.haarNeZeroReal`), and concrete equality, strictness, and $p > 1$ sharpness
witnesses on `(ZMod 2, +, Measure.count)`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.haarPosReal`: multiplicative Haar measure $\mathrm{d}r / r$ on $(0, \infty)$
  represented on `ℝ`.
* `MeasureTheory.haarNeZeroReal`: multiplicative Haar measure $\mathrm{d}x / |x|$ on
  $\mathbb{R} \setminus \{0\}$ represented on `ℝ`.

## Main results

* `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_conv`,
  `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_add_conv`,
  `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_conv_of_inv`,
  `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_add_conv_of_neg`,
  `MeasureTheory.realSignedLpNorm_mul_le_realSignedLpNorm_conv`: Dou–Zhu reversed Young
  convolution inequalities on $s$-finite left-invariant inversion-invariant measurable groups.
* `MeasureTheory.haarPosReal_def`, `MeasureTheory.haarPosReal_eq_map_exp`,
  `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_conv_haarPosReal`,
  `MeasureTheory.haarNeZeroReal_def`,
  `MeasureTheory.signedLpNorm_mul_le_signedLpNorm_conv_haarNeZeroReal`: exponential pushforward
  and multiplicative-ray reversed Young convolution inequalities on $(0, \infty)$ and
  $\mathbb{R} \setminus \{0\}$.
* `MeasureTheory.reversedYoung_eq_witness_zmod2`, `MeasureTheory.reversedYoung_lt_witness_zmod2`,
  `MeasureTheory.reversedYoung_exponent_sharpness_zmod2`: equality, strictness, and $p > 1$
  exponent-sharpness witnesses on `(ZMod 2, +, Measure.count)`.

## References

* J. Dou and M. Zhu, *Reversed Hardy–Littewood–Sobolev Inequality*, Internat. Math. Res. Notices
  (2014), `doi:10.1093/imrn/rnu241`.
* H. J. Brascamp and E. H. Lieb, *Best constants in Young's inequality, its converse, and its
  generalization to more than three functions*, Adv. Math. **20** (1976), 151–173,
  `doi:10.1016/0001-8708(76)90184-5`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, AMS,
  Providence, RI, 2001, `doi:10.1090/gsm/014`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  `doi:10.1201/b19172`, ISBN 978-1-4987-2713-6.
* Tiantian Zhou, Yutian Lei, *Reversed inequality of the Herbst-type and the related
  Euler-Lagrange system*, arXiv:2607.05928 (2026) (source licensed under CC0 1.0).

## Tags

reversed Young inequality, convolution, unimodular group, multiplicative Haar measure,
signed Lp norm
-/

public section

open Set Function
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Part 1: Reversed Young convolution inequality on unimodular groups -/

section ReversedYoungGroup

private lemma rpow_le_rpow_of_neg {a b : ℝ≥0∞} {z : ℝ} (hz : z < 0) (hab : a ≤ b) :
    b ^ z ≤ a ^ z := by
  have hneg : ∀ x : ℝ≥0∞, x ^ z = (x ^ (-z))⁻¹ := fun x ↦ by
    rw [← ENNReal.rpow_neg, neg_neg]
  rw [hneg b, hneg a]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hab (neg_nonneg.2 hz.le))

private lemma rpow_const_mul_eq {c a : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (r : ℝ) :
    (c * a) ^ r = c ^ r * a ^ r := by
  rw [ENNReal.mul_rpow_eq_ite]
  simp [hc0, hctop]

private lemma rpow_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (z : ℝ) :
    a ^ z ≠ 0 ∧ a ^ z ≠ ⊤ :=
  ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hatop).ne', ENNReal.rpow_ne_top_of_ne_zero ha0 hatop⟩

private lemma rpow_eq_zero_or_top_of_neg_pos {a : ℝ≥0∞} {r : ℝ} (hr : r < 0) (ha : a ≠ ⊤) :
    0 < a ^ r := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ENNReal.zero_rpow_of_neg hr]
  · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) ha

@[to_additive]
private lemma lintegral_inv_mul_left_eq_self {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (F : G → ℝ≥0∞) (x : G) :
    ∫⁻ y, F (y⁻¹ * x) ∂μ = ∫⁻ z, F z ∂μ := by
  rw [show (fun y ↦ F (y⁻¹ * x)) = fun y ↦ F ((x⁻¹ * y)⁻¹) from
      funext fun y ↦ by rw [mul_inv_rev, inv_inv],
    lintegral_mul_left_eq_self (fun w ↦ F w⁻¹) x⁻¹, lintegral_inv_eq_self F]

@[to_additive]
private lemma ae_inv_mul_left {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {P : G → Prop} (hP : ∀ᵐ z ∂μ, P z) (x : G) : ∀ᵐ y ∂μ, P (y⁻¹ * x) := by
  have hnull : μ {z | ¬ P z} = 0 := ae_iff.1 hP
  rw [ae_iff, show {y | ¬ P (y⁻¹ * x)} = (x⁻¹ * ·) ⁻¹' (Inv.inv ⁻¹' {z | ¬ P z}) from by
      ext y; simp [mul_inv_rev],
    MeasureTheory.measure_preimage_mul μ x⁻¹, Measure.measure_preimage_inv μ, hnull]

@[to_additive conv_slice_forward_holder_add]
private lemma conv_slice_forward_holder {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {g h : G → ℝ≥0∞} {p q s r₃ : ℝ} (hq : q < 0) (hs : s < 0) (hr₃ : r₃ < 0)
    (hqrs : 1 / q + 1 / r₃ = 1 / s) (hg : Measurable g) (hh : Measurable h)
    {Sg : Set G} (hSg_eq : Sg = {y | 0 < g y ∧ g y ≠ ⊤}) (hSg_meas : MeasurableSet Sg)
    (hh_ne0 : ∀ᵐ z ∂μ, h z ≠ 0) (hh_top : ∀ᵐ z ∂μ, h z ≠ ⊤)
    (hIh0 : ∫⁻ z, h z ^ s ∂μ ≠ 0) (hIhtop : ∫⁻ z, h z ^ s ∂μ ≠ ⊤) (x : G) :
    (∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μ.restrict Sg) ^ (1 / q) *
        (∫⁻ z, h z ^ s ∂μ) ^ (1 / r₃) ≤
      (∫⁻ y, (g y ^ (p / q) * h (y⁻¹ * x)) ^ s ∂μ.restrict Sg) ^ (1 / s) := by
  let μg := μ.restrict Sg
  let Ih := ∫⁻ z, h z ^ s ∂μ
  let B := ∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μg
  -- Step 1: Establish positive Hölder conjugacy for `(q / s, r₃ / s)`.
  have hqrs_sum : s / q + s / r₃ = 1 := by
    calc s / q + s / r₃ = s * (1 / q + 1 / r₃) := by ring
      _ = 1 := by rw [hqrs, mul_one_div_cancel hs.ne]
  have hqr_conj : (q / s).HolderConjugate (r₃ / s) := by
    rw [Real.holderConjugate_iff]
    have hsq_lt1 : s / q < 1 := by
      have : 0 < s / r₃ := div_pos_of_neg_of_neg hs hr₃
      linarith
    exact ⟨by
      rw [show q / s = (s / q)⁻¹ by rw [inv_div]]
      exact (one_lt_inv₀ (div_pos_of_neg_of_neg hs hq)).2 hsq_lt1,
      by simpa [div_eq_mul_inv] using hqrs_sum⟩
  -- Step 2: Split the `s`-th power integrand on `μ.restrict Sg` for forward Hölder.
  have hcongr_in : (fun y ↦ (g y ^ (p / q) * h (y⁻¹ * x)) ^ s) =ᵐ[μg]
      fun y ↦ (g y ^ (p / q) * h (y⁻¹ * x) ^ (s / q)) ^ s * (h (y⁻¹ * x) ^ (s / r₃)) ^ s := by
    filter_upwards [ae_restrict_mem hSg_meas, ae_restrict_of_ae (ae_inv_mul_left hh_ne0 x),
      ae_restrict_of_ae (ae_inv_mul_left hh_top x)] with y hy hy0 hyt
    rw [hSg_eq] at hy
    have hgq := rpow_ne_zero_ne_top hy.1.ne' hy.2 (p / q)
    rw [rpow_const_mul_eq hgq.1 hgq.2, rpow_const_mul_eq hgq.1 hgq.2, mul_assoc,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hy0 hyt]
    congr 2
    exact (calc s / q * s + s / r₃ * s = s * (s / q + s / r₃) := by ring
      _ = s := by rw [hqrs_sum, mul_one]).symm
  have hm1_pow : (fun y ↦ ((g y ^ (p / q) * h (y⁻¹ * x) ^ (s / q)) ^ s) ^ (q / s)) =ᵐ[μg]
      fun y ↦ g y ^ p * h (y⁻¹ * x) ^ s := by
    filter_upwards [ae_restrict_mem hSg_meas] with y hy
    rw [hSg_eq] at hy
    have hgq := rpow_ne_zero_ne_top hy.1.ne' hy.2 (p / q)
    rw [← ENNReal.rpow_mul, show s * (q / s) = q by field_simp [hs.ne],
      rpow_const_mul_eq hgq.1 hgq.2, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p / q * q = p by field_simp [hq.ne], show s / q * q = s by field_simp [hq.ne]]
  have hm2_pow : ∀ y, ((h (y⁻¹ * x) ^ (s / r₃)) ^ s) ^ (r₃ / s) = h (y⁻¹ * x) ^ s := fun y ↦ by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show s / r₃ * (s * (r₃ / s)) = s by field_simp [hs.ne, hr₃.ne]]
  -- Step 3: Apply forward Hölder and reverse by raising to `1 / s < 0`.
  have h_le_Ih : ∫⁻ y, h (y⁻¹ * x) ^ s ∂μg ≤ Ih :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
      (lintegral_inv_mul_left_eq_self (fun z ↦ h z ^ s) x)
  have h_prod_le : ∫⁻ y, (g y ^ (p / q) * h (y⁻¹ * x)) ^ s ∂μg ≤ B ^ (s / q) * Ih ^ (s / r₃) := by
    rw [lintegral_congr_ae hcongr_in]
    have hfhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μg hqr_conj
      (((hg.pow_const (p / q)).mul
        ((hh.comp (measurable_inv.mul_const x)).pow_const (s / q))).pow_const s).aemeasurable
      (((hh.comp (measurable_inv.mul_const x)).pow_const (s / r₃)).pow_const s).aemeasurable
    dsimp only [Pi.mul_apply, Function.comp_apply] at hfhold
    refine hfhold.trans ?_
    rw [lintegral_congr_ae hm1_pow, lintegral_congr hm2_pow, one_div_div, one_div_div]
    gcongr
    exact (div_pos_of_neg_of_neg hs hr₃).le
  have hIhs := rpow_ne_zero_ne_top hIh0 hIhtop (s / r₃)
  have hB_exp : (B ^ (s / q) * Ih ^ (s / r₃)) ^ (1 / s) = B ^ (1 / q) * Ih ^ (1 / r₃) := by
    rw [mul_comm (B ^ (s / q)), rpow_const_mul_eq hIhs.1 hIhs.2 (1 / s), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm, show s / q * (1 / s) = 1 / q by field_simp [hs.ne],
      show s / r₃ * (1 / s) = 1 / r₃ by field_simp [hs.ne]]
  exact hB_exp ▸ rpow_le_rpow_of_neg (one_div_neg.2 hs) h_prod_le

@[to_additive conv_slice_pointwise_bound_add]
private lemma conv_slice_pointwise_bound {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {g h : G → ℝ≥0∞} {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : Measurable g) (hh : Measurable h)
    (hg_lt_top : ∀ᵐ y ∂μ, g y ≠ ⊤) (hh_ne0 : ∀ᵐ z ∂μ, h z ≠ 0) (hh_top : ∀ᵐ z ∂μ, h z ≠ ⊤)
    (hIh0 : ∫⁻ z, h z ^ s ∂μ ≠ 0) (hIhtop : ∫⁻ z, h z ^ s ∂μ ≠ ⊤)
    (x : G) :
    let Sg := {y : G | 0 < g y ∧ g y ≠ ⊤}
    (∫⁻ y, g y ^ p ∂μ) ^ (1 / (1 - 1 / s)⁻¹) *
        (∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μ.restrict Sg) ^ (1 / q) *
        (∫⁻ z, h z ^ s ∂μ) ^ (1 / (1 - 1 / p)⁻¹) ≤
      ∫⁻ y, g y * h (y⁻¹ * x) ∂μ := by
  let Ig := ∫⁻ y, g y ^ p ∂μ
  let Ih := ∫⁻ z, h z ^ s ∂μ
  let r₁ := (1 - 1 / s)⁻¹
  let r₃ := (1 - 1 / p)⁻¹
  have hr₁_inv : 1 / r₁ = 1 - 1 / s := by simp [r₁]
  have hr₁0 : 0 < r₁ := one_div_pos.1 (by linarith [one_div_neg.2 hs])
  have hr₁1 : r₁ < 1 := (one_lt_div hr₁0).1 (by linarith [one_div_neg.2 hs])
  have hr₁s : 1 / r₁ + 1 / s = 1 := by linarith
  have hr₃_inv : 1 / r₃ = 1 - 1 / p := by simp [r₃]
  have hr₃ : r₃ < 0 := one_div_neg.1 (by linarith [(one_lt_div hp0).2 hp1])
  have hr₁_alt : 1 / r₁ = 1 / p - 1 / q := by linarith
  let Sg : Set G := {y | 0 < g y ∧ g y ≠ ⊤}
  have hSg_meas : MeasurableSet Sg :=
    (measurableSet_lt measurable_const hg).inter (measurableSet_eq_fun hg measurable_const).compl
  let μg : Measure G := μ.restrict Sg
  have hIg_eq : ∫⁻ y, g y ^ p ∂μg = Ig := by
    rw [← lintegral_indicator hSg_meas]
    refine lintegral_congr_ae (hg_lt_top.mono fun y hytop ↦ ?_)
    by_cases hy0 : 0 < g y
    · simp [Sg, hy0, hytop]
    · simp [Sg, nonpos_iff_eq_zero.1 (not_lt.1 hy0), ENNReal.zero_rpow_of_pos hp0]
  have hconv_eq : ∫⁻ y, g y * h (y⁻¹ * x) ∂μ = ∫⁻ y, g y * h (y⁻¹ * x) ∂μg := by
    rw [← lintegral_indicator hSg_meas]
    refine lintegral_congr_ae (hg_lt_top.mono fun y hytop ↦ ?_)
    by_cases hy0 : 0 < g y
    · simp [Sg, hy0, hytop]
    · simp [Sg, nonpos_iff_eq_zero.1 (not_lt.1 hy0)]
  rw [hconv_eq]
  have hrev := signedLpNorm_mul_le_lintegral (μ := μg) hr₁0 hr₁1 hr₁s
    (hg.pow_const (p / r₁)).aemeasurable
    ((hg.pow_const (p / q)).aemeasurable.mul (hh.comp (measurable_inv.mul_const x)).aemeasurable)
  dsimp only [Pi.mul_apply, Function.comp_apply] at hrev
  have hrhs : ∫⁻ y, g y ^ (p / r₁) * (g y ^ (p / q) * h (y⁻¹ * x)) ∂μg =
      ∫⁻ y, g y * h (y⁻¹ * x) ∂μg := by
    refine lintegral_congr_ae ((ae_restrict_mem hSg_meas).mono fun y hy ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hy.1.ne' hy.2,
      show p / r₁ + p / q = 1 by
        calc p / r₁ + p / q = p * (1 / r₁ + 1 / q) := by ring
          _ = 1 := by
            rw [hr₁_alt, show 1 / p - 1 / q + 1 / q = 1 / p by ring, mul_one_div_cancel hp0.ne'],
      ENNReal.rpow_one]
  have hlhs1 : signedLpNorm (fun y ↦ g y ^ (p / r₁)) r₁ μg = Ig ^ (1 / r₁) := by
    rw [signedLpNorm_def, ← hIg_eq]
    congr 1
    exact lintegral_congr fun y ↦ by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hr₁0.ne']
  rw [hrhs, hlhs1] at hrev
  have hf_s := conv_slice_forward_holder (p := p) hq hs hr₃ (by linarith) hg hh rfl hSg_meas
    hh_ne0 hh_top hIh0 hIhtop x
  calc Ig ^ (1 / r₁) * (∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μg) ^ (1 / q) * Ih ^ (1 / r₃)
      = Ig ^ (1 / r₁) * ((∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μg) ^ (1 / q) * Ih ^ (1 / r₃)) := by
        ring
    _ ≤ Ig ^ (1 / r₁) * (∫⁻ y, (g y ^ (p / q) * h (y⁻¹ * x)) ^ s ∂μg) ^ (1 / s) := by gcongr
    _ ≤ ∫⁻ y, g y * h (y⁻¹ * x) ∂μg := by simpa [signedLpNorm_def] using hrev

@[to_additive]
private lemma signedLpNorm_mul_le_signedLpNorm_conv_finite {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {g h : G → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : Measurable g) (hh : Measurable h)
    (hh_top : ∀ᵐ z ∂μ, h z ≠ ⊤)
    (hIg0 : ∫⁻ y, g y ^ p ∂μ ≠ 0) (hIgtop : ∫⁻ y, g y ^ p ∂μ ≠ ⊤)
    (hIh0 : ∫⁻ z, h z ^ s ∂μ ≠ 0) (hIhtop : ∫⁻ z, h z ^ s ∂μ ≠ ⊤) :
    signedLpNorm g p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  let Ig := ∫⁻ y, g y ^ p ∂μ
  let Ih := ∫⁻ z, h z ^ s ∂μ
  let r₁ := (1 - 1 / s)⁻¹
  let r₃ := (1 - 1 / p)⁻¹
  have hr₁_inv : 1 / r₁ = 1 - 1 / s := by simp [r₁]
  have hr₃_inv : 1 / r₃ = 1 - 1 / p := by simp [r₃]
  have hr₁_alt : 1 / r₁ = 1 / p - 1 / q := by linarith
  have hr₃_alt : 1 / r₃ = 1 / s - 1 / q := by linarith
  let Sg : Set G := {y | 0 < g y ∧ g y ≠ ⊤}
  have hSg_meas : MeasurableSet Sg :=
    (measurableSet_lt measurable_const hg).inter (measurableSet_eq_fun hg measurable_const).compl
  let μg : Measure G := μ.restrict Sg
  -- Step 1: Deduce a.e. non-top/nonzero bounds from finite `Ig` and `Ih`.
  have hg_lt_top : ∀ᵐ y ∂μ, g y ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hg.pow_const p).aemeasurable hIgtop] with y hy hytop
    rw [hytop, ENNReal.top_rpow_of_pos hp0] at hy
    exact (lt_irrefl ⊤) hy
  have hh_ne0 : ∀ᵐ z ∂μ, h z ≠ 0 := by
    filter_upwards [ae_lt_top' (hh.pow_const s).aemeasurable hIhtop] with z hz hz0
    rw [hz0, ENNReal.zero_rpow_of_neg hs] at hz
    exact (lt_irrefl ⊤) hz
  have hIg_eq : ∫⁻ y, g y ^ p ∂μg = Ig := by
    rw [← lintegral_indicator hSg_meas]
    refine lintegral_congr_ae (hg_lt_top.mono fun y hytop ↦ ?_)
    by_cases hy0 : 0 < g y
    · simp [Sg, hy0, hytop]
    · simp [Sg, nonpos_iff_eq_zero.1 (not_lt.1 hy0), ENNReal.zero_rpow_of_pos hp0]
  -- Step 2: Raise the slice Reverse-Hölder / forward-Hölder bound to `q < 0`.
  let B : G → ℝ≥0∞ := fun x ↦ ∫⁻ y, g y ^ p * h (y⁻¹ * x) ^ s ∂μg
  have hIgr := rpow_ne_zero_ne_top hIg0 hIgtop (1 / r₁)
  have hIhr := rpow_ne_zero_ne_top hIh0 hIhtop (1 / r₃)
  have hpow_q : ∀ x : G, (∫⁻ y, g y * h (y⁻¹ * x) ∂μ) ^ q ≤
      (Ig ^ (q / r₁) * Ih ^ (q / r₃)) * B x := fun x ↦ by
    have hpt := conv_slice_pointwise_bound hp0 hp1 hq hs hpqs hg hh hg_lt_top hh_ne0 hh_top
      hIh0 hIhtop x
    refine (rpow_le_rpow_of_neg hq hpt).trans_eq ?_
    rw [show Ig ^ (1 / r₁) * B x ^ (1 / q) * Ih ^ (1 / r₃) =
        (Ig ^ (1 / r₁) * Ih ^ (1 / r₃)) * B x ^ (1 / q) by ring,
      rpow_const_mul_eq (mul_ne_zero hIgr.1 hIhr.1) (ENNReal.mul_ne_top hIgr.2 hIhr.2) q,
      rpow_const_mul_eq hIgr.1 hIgr.2 q, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne, ENNReal.rpow_one,
      show 1 / r₁ * q = q / r₁ by ring, show 1 / r₃ * q = q / r₃ by ring]
  -- Step 3: Integrate `B x` by Tonelli and apply `1 / q < 0` to conclude.
  have hB_int : ∫⁻ x, B x ∂μ = Ig * Ih := by
    have hswap : Measurable (Function.uncurry fun x y ↦ g y ^ p * h (y⁻¹ * x) ^ s) :=
      ((hg.comp measurable_snd).pow_const p).mul
        ((hh.comp ((measurable_inv.comp measurable_snd).mul measurable_fst)).pow_const s)
    calc ∫⁻ x, B x ∂μ = ∫⁻ y, ∫⁻ x, g y ^ p * h (y⁻¹ * x) ^ s ∂μ ∂μg :=
          lintegral_lintegral_swap hswap.aemeasurable
      _ = ∫⁻ y, g y ^ p * (∫⁻ x, h (y⁻¹ * x) ^ s ∂μ) ∂μg :=
          lintegral_congr fun y ↦ lintegral_const_mul _
            ((hh.comp (measurable_const_mul y⁻¹)).pow_const s)
      _ = ∫⁻ y, g y ^ p * Ih ∂μg :=
          lintegral_congr fun y ↦ by
            congr 1
            exact lintegral_mul_left_eq_self (fun z ↦ h z ^ s) y⁻¹
      _ = Ig * Ih := by rw [lintegral_mul_const _ (hg.pow_const p), hIg_eq]
  have htotal : ∫⁻ x, (∫⁻ y, g y * h (y⁻¹ * x) ∂μ) ^ q ∂μ ≤ Ig ^ (q / p) * Ih ^ (q / s) := by
    have hctop := ENNReal.mul_ne_top (rpow_ne_zero_ne_top hIg0 hIgtop (q / r₁)).2
      (rpow_ne_zero_ne_top hIh0 hIhtop (q / r₃)).2
    calc ∫⁻ x, (∫⁻ y, g y * h (y⁻¹ * x) ∂μ) ^ q ∂μ
        ≤ ∫⁻ x, (Ig ^ (q / r₁) * Ih ^ (q / r₃)) * B x ∂μ := lintegral_mono hpow_q
      _ = (Ig ^ (q / r₁) * Ig) * (Ih ^ (q / r₃) * Ih) := by
          rw [lintegral_const_mul' _ _ hctop, hB_int]; ring
      _ = Ig ^ (q / p) * Ih ^ (q / s) := by
          conv_lhs => lhs; rhs; rw [← ENNReal.rpow_one Ig]
          conv_lhs => rhs; rhs; rw [← ENNReal.rpow_one Ih]
          rw [← ENNReal.rpow_add _ _ hIg0 hIgtop, ← ENNReal.rpow_add _ _ hIh0 hIhtop,
            show q / r₁ + 1 = q / p by
              calc q / r₁ + 1 = q * (1 / r₁) + 1 := by ring
                _ = q * (1 / p - 1 / q) + 1 := by rw [hr₁_alt]
                _ = q / p := by field_simp [hq.ne]; ring,
            show q / r₃ + 1 = q / s by
              calc q / r₃ + 1 = q * (1 / r₃) + 1 := by ring
                _ = q * (1 / s - 1 / q) + 1 := by rw [hr₃_alt]
                _ = q / s := by field_simp [hq.ne]; ring]
  have hIg_qp := rpow_ne_zero_ne_top hIg0 hIgtop (q / p)
  have hfin := rpow_le_rpow_of_neg (one_div_neg.2 hq) htotal
  rw [signedLpNorm_def, signedLpNorm_def, signedLpNorm_def]
  rwa [rpow_const_mul_eq hIg_qp.1 hIg_qp.2 (1 / q), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show q / p * (1 / q) = 1 / p by field_simp [hq.ne],
    show q / s * (1 / q) = 1 / s by field_simp [hq.ne]] at hfin

@[to_additive]
private lemma signedLpNorm_mul_le_signedLpNorm_conv_top {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {g h : G → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : Measurable g) (hh : Measurable h)
    (hh_top : ∀ᵐ z ∂μ, h z ≠ ⊤) (hIgtop : ∫⁻ y, g y ^ p ∂μ = ⊤)
    (hIh0 : ∫⁻ z, h z ^ s ∂μ ≠ 0) (hIhtop : ∫⁻ z, h z ^ s ∂μ ≠ ⊤) :
    signedLpNorm g p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  let E : ℕ → Set G := fun n ↦ {z | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ h z ^ s}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_le measurable_const (hh.pow_const s)
  have hE_top : ∀ n, μ (E n) < ⊤ := fun n ↦ by
    have hmark : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * μ (E n) < ⊤ :=
      (mul_meas_ge_le_lintegral₀ (μ := μ) (hh.pow_const s).aemeasurable _).trans_lt
        (lt_top_iff_ne_top.2 hIhtop)
    rcases ENNReal.mul_lt_top_iff.1 hmark with h | h0 | h0
    · exact h.2
    · exact absurd h0 (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)).ne'
    · exact h0 ▸ ENNReal.zero_lt_top
  have hE_mono : Monotone E := fun m n hmn z hz ↦ le_trans (ENNReal.ofReal_le_ofReal
    (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))) hz
  have hE_ae_univ : ∀ᵐ z ∂μ, ∃ n, z ∈ E n := by
    filter_upwards [hh_top, ae_lt_top' (hh.pow_const s).aemeasurable hIhtop] with z htz hlt_top
    have hpos_z : 0 < h z ^ s := rpow_eq_zero_or_top_of_neg_pos hs htz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos_z.ne' hlt_top.ne)
    refine ⟨n, ?_⟩
    change ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ h z ^ s
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)
  let gn : ℕ → G → ℝ≥0∞ := fun n y ↦ min (g y) (n : ℝ≥0∞) * (E n).indicator 1 y
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    (hg.min measurable_const).mul (measurable_const.indicator (hE_meas n))
  have hgn_mono : Monotone gn := fun m n hmn y ↦ mul_le_mul'
    (min_le_min le_rfl (by exact_mod_cast hmn))
    (Set.indicator_le_indicator_of_subset (hE_mono hmn) (fun _ ↦ zero_le) y)
  have hgn_le : ∀ n y, gn n y ≤ g y := fun n y ↦ by by_cases hy : y ∈ E n <;> simp [gn, hy]
  have hsup_Ig : ⨆ n : ℕ, ∫⁻ y, gn n y ^ p ∂μ = ⊤ := by
    rw [← lintegral_iSup (fun n ↦ (hgn_meas n).pow_const p)
      (fun m n hmn y ↦ ENNReal.rpow_le_rpow (hgn_mono hmn y) hp0.le)]
    have hae_sup : (fun y ↦ ⨆ n : ℕ, gn n y ^ p) =ᵐ[μ] fun y ↦ g y ^ p := by
      filter_upwards [hE_ae_univ] with y ⟨n₀, hn₀⟩
      have hsup_y : ⨆ n : ℕ, gn n y = g y := by
        refine le_antisymm (iSup_le fun n ↦ hgn_le n y) ?_
        rcases eq_or_ne (g y) ⊤ with htopy | htopy
        · rw [htopy, top_le_iff]
          refine eq_top_iff.2 (ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ ?_)
          obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
          refine le_iSup_of_le (max n₀ k) ?_
          simp only [gn, hE_mono (le_max_left _ _) hn₀, indicator_of_mem, Pi.one_apply, mul_one,
            htopy]
          exact le_min le_top (by exact_mod_cast (le_trans hk.le
            ((Nat.cast_le (α := ℝ)).2 (le_max_right n₀ k))))
        · obtain ⟨k, hk⟩ := exists_nat_ge (g y).toReal
          refine le_iSup_of_le (max n₀ k) ?_
          have hle_k : g y ≤ ((max n₀ k : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal htopy]
            simpa using ENNReal.ofReal_le_ofReal
              (hk.trans ((Nat.cast_le (α := ℝ)).2 (le_max_right n₀ k)))
          simp [gn, hE_mono (le_max_left _ _) hn₀, min_eq_left hle_k]
      rw [← hsup_y]
      exact ((ENNReal.orderIsoRpow p hp0).map_iSup (fun n ↦ gn n y)).symm
    rw [lintegral_congr_ae hae_sup]
    exact hIgtop
  have hgn_top : ∀ n, ∫⁻ y, gn n y ^ p ∂μ ≠ ⊤ := fun n ↦ by
    have hfin : ∫⁻ y, gn n y ^ p ∂μ ≤ (n : ℝ≥0∞) ^ p * μ (E n) := by
      refine (lintegral_mono fun y ↦ ?_).trans_eq
        (by rw [lintegral_indicator (hE_meas n), setLIntegral_const])
      by_cases hy : y ∈ E n
      · simp only [gn, hy, indicator_of_mem, Pi.one_apply, mul_one]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      · simp [gn, hy, ENNReal.zero_rpow_of_pos hp0]
    exact (hfin.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n)).lt_top (hE_top n))).ne
  have hgn_bound : ∀ n, signedLpNorm (gn n) p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ := fun n ↦ by
    have hconv_le : signedLpNorm (fun x ↦ ∫⁻ y, gn n y * h (y⁻¹ * x) ∂μ) q μ ≤
        signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ :=
      signedLpNorm_mono hq.ne fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (hgn_le n y) le_rfl
    rcases eq_or_ne (∫⁻ y, gn n y ^ p ∂μ) 0 with h0 | h0
    · rw [signedLpNorm_def, show (∫⁻ y, gn n y ^ p ∂μ) = 0 from h0,
        ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), zero_mul]
      exact zero_le
    · exact (signedLpNorm_mul_le_signedLpNorm_conv_finite hp0 hp1 hq hs hpqs (hgn_meas n)
        hh hh_top h0 (hgn_top n) hIh0 hIhtop).trans hconv_le
  let RHS := signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ
  have hh_norm : signedLpNorm h s μ ≠ 0 ∧ signedLpNorm h s μ ≠ ⊤ := by
    rw [signedLpNorm_def]
    exact rpow_ne_zero_ne_top hIh0 hIhtop (1 / s)
  have hRHS_top : RHS = ⊤ := by
    by_contra hne
    let B : ℝ≥0∞ := (RHS / signedLpNorm h s μ + 1) ^ p
    have hB_top : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le
      (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hne hh_norm.1, ENNReal.one_ne_top⟩)
    obtain ⟨n, hn⟩ : ∃ n, B < ∫⁻ y, gn n y ^ p ∂μ := by
      by_contra! hall
      exact hB_top (top_le_iff.1 (hsup_Ig ▸ iSup_le hall))
    have hlt_norm : RHS / signedLpNorm h s μ + 1 < signedLpNorm (gn n) p μ := by
      rw [signedLpNorm_def (f := gn n)]
      have hpow := ENNReal.rpow_lt_rpow hn (one_div_pos.2 hp0)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hpow
    have hlt_mul := ENNReal.mul_lt_mul_left (a := signedLpNorm h s μ) hh_norm.1 hh_norm.2 hlt_norm
    have hRHS_lt : RHS < (RHS / signedLpNorm h s μ + 1) * signedLpNorm h s μ := by
      rw [add_mul, one_mul, ENNReal.div_mul_cancel hh_norm.1 hh_norm.2]
      exact ENNReal.lt_add_right hne hh_norm.1
    exact (lt_irrefl RHS) ((hRHS_lt.trans hlt_mul).trans_le (hgn_bound n))
  change signedLpNorm g p μ * signedLpNorm h s μ ≤ RHS
  rw [signedLpNorm_def (f := g), show (∫⁻ y, g y ^ p ∂μ) = ⊤ from hIgtop,
    ENNReal.top_rpow_of_pos (one_div_pos.2 hp0), hRHS_top, ENNReal.top_mul hh_norm.1]

/-- **Dou–Zhu Reversed Young convolution inequality** on an $s$-finite left-invariant
inversion-invariant measurable group `(G, μ)`. -/
@[to_additive signedLpNorm_mul_le_signedLpNorm_add_conv
/-- **Dou–Zhu Reversed Young convolution inequality** on an $s$-finite translation-invariant
negation-invariant additive group `(G, μ)`. -/]
theorem signedLpNorm_mul_le_signedLpNorm_conv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {g h : G → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hh_top : ∀ᵐ x ∂μ, h x ≠ ⊤) :
    signedLpNorm g p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  let gt := hg.mk g
  let ht := hh.mk h
  have hgt_meas := hg.measurable_mk
  have hht_meas := hh.measurable_mk
  have hgt_ae : g =ᵐ[μ] gt := hg.ae_eq_mk
  have hht_ae : h =ᵐ[μ] ht := hh.ae_eq_mk
  have hht_top : ∀ᵐ z ∂μ, ht z ≠ ⊤ := (hh_top.and hht_ae).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1
  have hconv_congr : ∀ x : G, ∫⁻ y, g y * h (y⁻¹ * x) ∂μ = ∫⁻ y, gt y * ht (y⁻¹ * x) ∂μ :=
    fun x ↦ lintegral_congr_ae (by
      filter_upwards [hgt_ae, ae_inv_mul_left hht_ae x] with y h1 h2; rw [h1, h2])
  rw [signedLpNorm_congr_ae hgt_ae, signedLpNorm_congr_ae hht_ae]
  simp_rw [hconv_congr]
  let Ig := ∫⁻ y, gt y ^ p ∂μ
  let Ih := ∫⁻ z, ht z ^ s ∂μ
  rcases eq_or_ne Ig 0 with hIg0 | hIg0
  · rw [signedLpNorm_def, show (∫⁻ y, gt y ^ p ∂μ) = 0 from hIg0,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), zero_mul]
    exact zero_le
  rcases eq_or_ne Ih ⊤ with hIhtop | hIhtop
  · rw [signedLpNorm_def (f := ht), show (∫⁻ z, ht z ^ s ∂μ) = ⊤ from hIhtop,
      ENNReal.top_rpow_of_neg (one_div_neg.2 hs), mul_zero]
    exact zero_le
  have hIh0 : Ih ≠ 0 := fun h0 ↦ by
    have hae0 := (lintegral_eq_zero_iff (hht_meas.pow_const s)).1 h0
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 (by
      simpa [ae_iff] using show ∀ᵐ _ ∂μ, False by
        filter_upwards [hae0, hht_top] with z hz1 hz2
        exact (rpow_eq_zero_or_top_of_neg_pos hs hz2).ne' hz1)
    exact hIg0 (by simp [Ig, hμ0])
  rcases ne_or_eq Ig ⊤ with hIgtop | hIgtop
  · exact signedLpNorm_mul_le_signedLpNorm_conv_finite hp0 hp1 hq hs hpqs hgt_meas hht_meas
      hht_top hIg0 hIgtop hIh0 hIhtop
  · exact signedLpNorm_mul_le_signedLpNorm_conv_top hp0 hp1 hq hs hpqs hgt_meas hht_meas
      hht_top hIgtop hIh0 hIhtop

/-- **Dou–Zhu Reversed Young convolution inequality (explicit inversion-invariance)**. -/
@[to_additive signedLpNorm_mul_le_signedLpNorm_add_conv_of_neg
/-- **Dou–Zhu Reversed Young convolution inequality (explicit negation-invariance)**. -/]
theorem signedLpNorm_mul_le_signedLpNorm_conv_of_inv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    (hinv : ∀ A : Set G, MeasurableSet A → μ A⁻¹ = μ A) {g h : G → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hh_top : ∀ᵐ x ∂μ, h x ≠ ⊤) :
    signedLpNorm g p μ * signedLpNorm h s μ ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  have hinv_inst : μ.IsInvInvariant := ⟨Measure.ext fun A hA ↦ by rw [Measure.inv_apply, hinv A hA]⟩
  exact signedLpNorm_mul_le_signedLpNorm_conv hp0 hp1 hq hs hpqs hg hh hh_top

/-- **Real-valued Reversed Young convolution inequality** for nonnegative Bochner convolution. -/
theorem realSignedLpNorm_mul_le_realSignedLpNorm_conv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] {g h : G → ℝ} {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0)
    (hs : s < 0) (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hg : AEMeasurable g μ)
    (hh : AEMeasurable h μ) (hg0 : 0 ≤ᵐ[μ] g) (hh0 : 0 ≤ᵐ[μ] h)
    (hconv : ∀ᵐ x ∂μ, Integrable (fun y ↦ g y * h (y⁻¹ * x)) μ) :
    realSignedLpNorm g p μ * realSignedLpNorm h s μ ≤
      realSignedLpNorm (fun x ↦ ∫ y, g y * h (y⁻¹ * x) ∂μ) q μ := by
  have hcongr_g : (fun y ↦ ENNReal.ofReal |g y|) =ᵐ[μ] fun y ↦ ENNReal.ofReal (g y) :=
    hg0.mono fun y hy ↦ by dsimp only; rw [abs_of_nonneg hy]
  have hcongr_h : (fun y ↦ ENNReal.ofReal |h y|) =ᵐ[μ] fun y ↦ ENNReal.ofReal (h y) :=
    hh0.mono fun y hy ↦ by dsimp only; rw [abs_of_nonneg hy]
  have hmain := signedLpNorm_mul_le_signedLpNorm_conv (μ := μ) hp0 hp1 hq hs hpqs
    (ENNReal.measurable_ofReal.comp_aemeasurable hg)
    (ENNReal.measurable_ofReal.comp_aemeasurable hh)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hconv_ae : (fun x ↦ ∫⁻ y, (ENNReal.ofReal ∘ g) y * (ENNReal.ofReal ∘ h) (y⁻¹ * x) ∂μ) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal |∫ y, g y * h (y⁻¹ * x) ∂μ| := by
    filter_upwards [hconv] with x hx
    have hnn : 0 ≤ᵐ[μ] fun y ↦ g y * h (y⁻¹ * x) := by
      filter_upwards [hg0, ae_inv_mul_left hh0 x] with y h1 h2
      exact mul_nonneg h1 h2
    have hpt : (fun y ↦ (ENNReal.ofReal ∘ g) y * (ENNReal.ofReal ∘ h) (y⁻¹ * x)) =ᵐ[μ]
        fun y ↦ ENNReal.ofReal (g y * h (y⁻¹ * x)) :=
      hg0.mono fun y hy1 ↦ (ENNReal.ofReal_mul hy1).symm
    rw [lintegral_congr_ae hpt, ← ofReal_integral_eq_lintegral_ofReal hx hnn,
      abs_of_nonneg (integral_nonneg_of_ae hnn)]
  rw [realSignedLpNorm_def, realSignedLpNorm_def, realSignedLpNorm_def,
    signedLpNorm_congr_ae hcongr_g, signedLpNorm_congr_ae hcongr_h,
    ← signedLpNorm_congr_ae hconv_ae]
  exact hmain

end ReversedYoungGroup

/-! ### Part 2: Multiplicative-ray specializations on `(0, ∞)` and `ℝ \ {0}` -/

section MultiplicativeRays

private lemma signedLpNorm_conv_of_measurePreserving_div {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {ν : Measure G} [SFinite ν]
    [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {μ : Measure ℝ} [SFinite μ]
    (Φ : G → ℝ) (hΦ_meas : Measurable Φ) (hΦ_mp : MeasurePreserving Φ ν μ)
    (hΦ_div : ∀ x y : G, Φ x / Φ y = Φ (-y + x))
    {w K : ℝ → ℝ≥0∞} {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hw : AEMeasurable w μ) (hK : AEMeasurable K μ)
    (hK_top : ∀ᵐ r ∂μ, K r ≠ ⊤) :
    signedLpNorm w p μ * signedLpNorm K s μ ≤
      signedLpNorm (fun r ↦ ∫⁻ ρ, w ρ * K (r / ρ) ∂μ) q μ := by
  let wt := hw.mk w
  let Kt := hK.mk K
  have hwt_meas := hw.measurable_mk
  have hKt_meas := hK.measurable_mk
  obtain ⟨NK, hNK_sub, hNK_meas, hNK_zero⟩ := exists_measurable_superset_of_null hK.ae_eq_mk
  have hNK_ν : ν (Φ ⁻¹' NK) = 0 := by
    rw [hΦ_mp.measure_preimage hNK_meas.nullMeasurableSet, hNK_zero]
  have hK_top_ν : ∀ᵐ u ∂ν, Kt (Φ u) ≠ ⊤ :=
    hΦ_mp.quasiMeasurePreserving.ae ((hK_top.and hK.ae_eq_mk).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1)
  have hmain := signedLpNorm_mul_le_signedLpNorm_add_conv (μ := ν) hp0 hp1 hq hs hpqs
    (hwt_meas.comp hΦ_meas).aemeasurable (hKt_meas.comp hΦ_meas).aemeasurable hK_top_ν
  have hw_eq : signedLpNorm w p μ = signedLpNorm (wt ∘ Φ) p ν := by
    rw [signedLpNorm_congr_ae hw.ae_eq_mk, signedLpNorm_def, signedLpNorm_def,
      ← hΦ_mp.lintegral_comp (hwt_meas.pow_const p)]
    rfl
  have hK_eq : signedLpNorm K s μ = signedLpNorm (Kt ∘ Φ) s ν := by
    rw [signedLpNorm_congr_ae hK.ae_eq_mk, signedLpNorm_def, signedLpNorm_def,
      ← hΦ_mp.lintegral_comp (hKt_meas.pow_const s)]
    rfl
  -- Step 1: Identify `∫⁻ w(ρ) K(r / ρ) ∂μ` with `∫⁻ wt(ρ) Kt(r / ρ) ∂μ` for `μ`-a.e. `r`.
  have hNK_zero_x : ∀ x : G, μ ((fun ρ ↦ Φ x / ρ) ⁻¹' NK) = 0 := fun x ↦ by
    have hm : MeasurableSet ((fun ρ ↦ Φ x / ρ) ⁻¹' NK) :=
      hNK_meas.preimage (measurable_const.div measurable_id)
    rw [← hΦ_mp.measure_preimage hm.nullMeasurableSet,
      show Φ ⁻¹' ((fun ρ ↦ Φ x / ρ) ⁻¹' NK) =
        Neg.neg ⁻¹' ((fun z ↦ z + x) ⁻¹' (Φ ⁻¹' NK)) from by ext y; simp [hΦ_div],
      Measure.measure_preimage_neg,
      show (fun z : G ↦ z + x) ⁻¹' (Φ ⁻¹' NK) =
        Neg.neg ⁻¹' ((fun z ↦ -x + z) ⁻¹' (Neg.neg ⁻¹' (Φ ⁻¹' NK))) from by
        ext z; simp [neg_add_rev],
      Measure.measure_preimage_neg, measure_preimage_add, Measure.measure_preimage_neg, hNK_ν]
  have hNK_ind_meas : Measurable fun r ↦ ∫⁻ ρ, NK.indicator (1 : ℝ → ℝ≥0∞) (r / ρ) ∂μ :=
    ((measurable_const.indicator hNK_meas).comp
      (measurable_fst.div measurable_snd)).lintegral_prod_right'
  have hNK_int_zero : ∫⁻ r, ∫⁻ ρ, NK.indicator (1 : ℝ → ℝ≥0∞) (r / ρ) ∂μ ∂μ = 0 := by
    rw [← hΦ_mp.lintegral_comp hNK_ind_meas]
    refine (lintegral_eq_zero_iff (hNK_ind_meas.comp hΦ_meas)).2
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hm : MeasurableSet ((fun ρ ↦ Φ x / ρ) ⁻¹' NK) :=
      hNK_meas.preimage (measurable_const.div measurable_id)
    have hind : (fun ρ ↦ NK.indicator (1 : ℝ → ℝ≥0∞) (Φ x / ρ)) =
        ((fun ρ ↦ Φ x / ρ) ⁻¹' NK).indicator 1 := by
      ext ρ; by_cases hρ : Φ x / ρ ∈ NK <;> simp [hρ]
    change ∫⁻ ρ, NK.indicator (1 : ℝ → ℝ≥0∞) (Φ x / ρ) ∂μ = 0
    rw [hind, lintegral_indicator_one hm, hNK_zero_x x]
  have hconv_lhs : ∀ᵐ r ∂μ, ∫⁻ ρ, w ρ * K (r / ρ) ∂μ = ∫⁻ ρ, wt ρ * Kt (r / ρ) ∂μ := by
    filter_upwards [(lintegral_eq_zero_iff hNK_ind_meas).1 hNK_int_zero] with r hr
    have hK_div : ∀ᵐ ρ ∂μ, K (r / ρ) = Kt (r / ρ) := by
      have hm : MeasurableSet ((fun ρ ↦ r / ρ) ⁻¹' NK) :=
        hNK_meas.preimage (measurable_const.div measurable_id)
      have hind : (fun ρ ↦ NK.indicator (1 : ℝ → ℝ≥0∞) (r / ρ)) =
          ((fun ρ ↦ r / ρ) ⁻¹' NK).indicator 1 := by
        ext ρ; by_cases hρ : r / ρ ∈ NK <;> simp [hρ]
      rw [hind, lintegral_indicator_one hm] at hr
      exact measure_mono_null
        (show {ρ | ¬ K (r / ρ) = Kt (r / ρ)} ⊆ (fun ρ ↦ r / ρ) ⁻¹' NK from
          fun _ hρ ↦ hNK_sub (by simpa using hρ)) hr
    exact lintegral_congr_ae (by filter_upwards [hw.ae_eq_mk, hK_div] with ρ h1 h2; rw [h1, h2])
  -- Step 2: Pull back the right-hand norm along `Φ` and apply the additive group theorem.
  have hconv_meas : Measurable fun r ↦ ∫⁻ ρ, wt ρ * Kt (r / ρ) ∂μ :=
    ((hwt_meas.comp measurable_snd).mul
      (hKt_meas.comp (measurable_fst.div measurable_snd))).lintegral_prod_right'
  have hRHS_eq : signedLpNorm (fun r ↦ ∫⁻ ρ, w ρ * K (r / ρ) ∂μ) q μ =
      signedLpNorm (fun x ↦ ∫⁻ y, (wt ∘ Φ) y * (Kt ∘ Φ) (-y + x) ∂ν) q ν := by
    rw [signedLpNorm_congr_ae hconv_lhs, signedLpNorm_def, signedLpNorm_def,
      ← hΦ_mp.lintegral_comp (hconv_meas.pow_const q)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    congr 1
    have hm_int : Measurable fun ρ ↦ wt ρ * Kt (Φ x / ρ) :=
      hwt_meas.mul (hKt_meas.comp (measurable_const.div measurable_id))
    exact (hΦ_mp.lintegral_comp hm_int).symm.trans (lintegral_congr fun y ↦ by
      change wt (Φ y) * Kt (Φ x / Φ y) = wt (Φ y) * Kt (Φ (-y + x))
      rw [hΦ_div])
  rw [hw_eq, hK_eq, hRHS_eq]
  exact hmain

private lemma volume_isNegInvariant : (volume : Measure ℝ).IsNegInvariant :=
  ⟨Measure.ext fun A _ ↦ by
    rw [Measure.neg_apply, show -A = (-1 * ·) ⁻¹' A from by ext x; simp,
      Real.volume_preimage_mul_left (by norm_num)]
    simp⟩

/-- Multiplicative Haar measure `dr / r` on `(0, ∞)` represented on `ℝ`. -/
@[expose] noncomputable def haarPosReal : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal r⁻¹)

/-- Definitional unfolding of `MeasureTheory.haarPosReal`. -/
theorem haarPosReal_def :
    haarPosReal = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal r⁻¹) :=
  rfl

/-- `haarPosReal` is the pushforward of Lebesgue measure on `ℝ` along `Real.exp`. -/
theorem haarPosReal_eq_map_exp : haarPosReal = Measure.map Real.exp volume := by
  ext s hs
  rw [haarPosReal_def, withDensity_apply _ hs, Measure.map_apply Real.continuous_exp.measurable hs,
    ← lintegral_indicator hs]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (s.indicator (fun r ↦ ENNReal.ofReal r⁻¹))
  rw [image_univ, Real.range_exp, setLIntegral_univ] at hcov
  change ∫⁻ a in Ioi 0, s.indicator (fun r ↦ ENNReal.ofReal r⁻¹) a ∂volume = volume (Real.exp ⁻¹' s)
  rw [hcov]
  have hpt : (fun u ↦ ENNReal.ofReal |Real.exp u| *
      s.indicator (fun r ↦ ENNReal.ofReal r⁻¹) (Real.exp u)) = (Real.exp ⁻¹' s).indicator 1 := by
    ext u
    have hexp : 0 < Real.exp u := Real.exp_pos u
    by_cases hu : Real.exp u ∈ s
    · simp [hu, abs_of_pos hexp, ← ENNReal.ofReal_mul hexp.le]
    · simp [hu]
  rw [hpt, lintegral_indicator_one (Real.continuous_exp.measurable hs)]

/-- **Reversed Young convolution inequality on `(0, ∞)`** with `haarPosReal`. -/
theorem signedLpNorm_mul_le_signedLpNorm_conv_haarPosReal {w K : ℝ → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hw : AEMeasurable w haarPosReal)
    (hK : AEMeasurable K haarPosReal) (hK_top : ∀ᵐ r ∂haarPosReal, K r ≠ ⊤) :
    signedLpNorm w p haarPosReal * signedLpNorm K s haarPosReal ≤
      signedLpNorm (fun r ↦ ∫⁻ ρ, w ρ * K (r / ρ) ∂haarPosReal) q haarPosReal := by
  have hsf : SigmaFinite haarPosReal := by
    rw [haarPosReal_def]
    exact SigmaFinite.withDensity_of_ne_top
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hneg_vol := volume_isNegInvariant
  exact signedLpNorm_conv_of_measurePreserving_div Real.exp Real.continuous_exp.measurable
    ⟨Real.continuous_exp.measurable, haarPosReal_eq_map_exp.symm⟩
    (fun x y ↦ by rw [← Real.exp_sub, sub_eq_neg_add]) hp0 hp1 hq hs hpqs hw hK hK_top

/-- Multiplicative Haar measure `dx / |x|` on `ℝ \ {0}` represented on `ℝ`. -/
@[expose] noncomputable def haarNeZeroReal : Measure ℝ :=
  (volume.restrict {x : ℝ | x ≠ 0}).withDensity (fun x ↦ ENNReal.ofReal |x|⁻¹)

/-- Definitional unfolding of `MeasureTheory.haarNeZeroReal`. -/
theorem haarNeZeroReal_def :
    haarNeZeroReal =
      (volume.restrict {x : ℝ | x ≠ 0}).withDensity (fun x ↦ ENNReal.ofReal |x|⁻¹) :=
  rfl

private noncomputable def mulRealOfZModExp (p : ZMod 2 × ℝ) : ℝ :=
  (if p.1 = 0 then 1 else -1) * Real.exp p.2

private lemma measurable_mulRealOfZModExp : Measurable mulRealOfZModExp :=
  (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    measurable_const).mul (Real.continuous_exp.measurable.comp measurable_snd)

private lemma haarNeZeroReal_eq_map :
    haarNeZeroReal =
      Measure.map mulRealOfZModExp ((Measure.count : Measure (ZMod 2)).prod volume) := by
  ext s hs
  rw [haarNeZeroReal_def, withDensity_apply _ hs, Measure.map_apply measurable_mulRealOfZModExp hs,
    ← lintegral_indicator hs]
  have hset_eq : {x : ℝ | x ≠ 0} = Ioi 0 ∪ Iio 0 := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.not_ge h2.le
  have hIoi_eq : ∀ t : Set ℝ, MeasurableSet t →
      ∫⁻ x in Ioi 0, t.indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume =
        volume (Real.exp ⁻¹' t) := fun t ht ↦ by
    have hcongr : ∫⁻ x in Ioi 0, t.indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume =
        haarPosReal t := by
      rw [haarPosReal_def, withDensity_apply _ ht, ← lintegral_indicator ht]
      exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        by_cases hrt : r ∈ t <;> simp [hrt, abs_of_pos hr]
    rw [hcongr, haarPosReal_eq_map_exp, Measure.map_apply Real.continuous_exp.measurable ht]
  have hneg_part : ∫⁻ x in Iio 0, s.indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume =
      volume ((fun u ↦ -Real.exp u) ⁻¹' s) := by
    have hneg_vol := volume_isNegInvariant
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator
        ((-s).indicator fun r : ℝ ↦ ENNReal.ofReal |r|⁻¹)) :=
      (((continuous_abs.measurable.inv.ennreal_ofReal).indicator hs.neg).indicator
        measurableSet_Ioi)
    have hcongr : ∫⁻ x in Iio 0, s.indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume =
        ∫⁻ x in Ioi 0, (-s).indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
        ← hmp_neg.lintegral_comp hm_ind]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x < 0
      · have hx' : 0 < -x := neg_pos.2 hx
        by_cases hxs : x ∈ s <;> simp [hx, hx', hxs, abs_neg]
      · have hx' : ¬ 0 < -x := by linarith
        simp [hx, hx']
    rw [hcongr, hIoi_eq (-s) hs.neg]
    congr 1
  have hrhs : ((Measure.count : Measure (ZMod 2)).prod volume) (mulRealOfZModExp ⁻¹' s) =
      volume (Real.exp ⁻¹' s) + volume ((fun u ↦ -Real.exp u) ⁻¹' s) := by
    rw [← lintegral_indicator_one (measurable_mulRealOfZModExp hs),
      lintegral_prod _ (measurable_one.indicator (measurable_mulRealOfZModExp hs)).aemeasurable,
      lintegral_count, tsum_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide)]
    have h0 : (∫⁻ u, (mulRealOfZModExp ⁻¹' s).indicator 1 (0, u) ∂volume) =
        volume (Real.exp ⁻¹' s) := by
      rw [← lintegral_indicator_one (Real.continuous_exp.measurable hs)]
      exact lintegral_congr fun u ↦ by by_cases hu : Real.exp u ∈ s <;> simp [mulRealOfZModExp, hu]
    have h1 : (∫⁻ u, (mulRealOfZModExp ⁻¹' s).indicator 1 (1, u) ∂volume) =
        volume ((fun u ↦ -Real.exp u) ⁻¹' s) := by
      have hm_ns : MeasurableSet ((fun u ↦ -Real.exp u) ⁻¹' s) :=
        hs.preimage (Real.continuous_exp.neg.measurable : Measurable fun u ↦ -Real.exp u)
      rw [← lintegral_indicator_one hm_ns]
      exact lintegral_congr fun u ↦ by
        by_cases hu : -Real.exp u ∈ s <;> simp [mulRealOfZModExp, hu]
    rw [h0, h1]
  change ∫⁻ x in {x : ℝ | x ≠ 0}, s.indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) x ∂volume = _
  rw [hset_eq, lintegral_union measurableSet_Iio hdisj, hIoi_eq s hs, hneg_part, hrhs]

/-- **Reversed Young convolution inequality on `ℝ \ {0}`** with `haarNeZeroReal`. -/
theorem signedLpNorm_mul_le_signedLpNorm_conv_haarNeZeroReal {w K : ℝ → ℝ≥0∞} {p q s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0) (hs : s < 0)
    (hpqs : 1 / q + 1 = 1 / p + 1 / s) (hw : AEMeasurable w haarNeZeroReal)
    (hK : AEMeasurable K haarNeZeroReal) (hK_top : ∀ᵐ x ∂haarNeZeroReal, K x ≠ ⊤) :
    signedLpNorm w p haarNeZeroReal * signedLpNorm K s haarNeZeroReal ≤
      signedLpNorm (fun x ↦ ∫⁻ y, w y * K (x / y) ∂haarNeZeroReal) q haarNeZeroReal := by
  have hsf : SigmaFinite haarNeZeroReal := by
    rw [haarNeZeroReal_def]
    exact SigmaFinite.withDensity_of_ne_top
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hneg_vol := volume_isNegInvariant
  have hadd_z : Measurable fun q : ZMod 2 × ZMod 2 ↦ q.1 + q.2 :=
    fun _ _ ↦ (Set.to_countable _).measurableSet
  have hneg_z : Measurable fun a : ZMod 2 ↦ -a := fun _ _ ↦ (Set.to_countable _).measurableSet
  have instAdd : MeasurableAdd₂ (ZMod 2 × ℝ) :=
    ⟨(hadd_z.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.snd.add measurable_snd.snd)⟩
  have instNeg : MeasurableNeg (ZMod 2 × ℝ) :=
    ⟨(hneg_z.comp measurable_fst).prodMk measurable_snd.neg⟩
  have hneg_prod : ((Measure.count : Measure (ZMod 2)).prod (volume : Measure ℝ)).IsNegInvariant :=
    ⟨(Measure.prod_eq fun A B hA _ ↦ by
      have hcount_neg : (Measure.count : Measure (ZMod 2)) (-A) = Measure.count A := by
        rw [Measure.count_apply (Set.to_countable _).measurableSet, Measure.count_apply hA,
          ← Set.image_neg_eq_neg, neg_injective.encard_image]
      rw [Measure.neg_apply, show -(A ×ˢ B) = (-A) ×ˢ (-B) from by ext ⟨a, b⟩; simp,
        Measure.prod_prod, hcount_neg, Measure.measure_neg (volume : Measure ℝ) B]).symm⟩
  have hsign : ∀ a b : ZMod 2, (if -b + a = 0 then (1 : ℤ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  have hdiv : ∀ x y : ZMod 2 × ℝ,
      mulRealOfZModExp x / mulRealOfZModExp y = mulRealOfZModExp (-y + x) := fun ⟨a, u⟩ ⟨b, v⟩ ↦ by
    have hs := congrArg (Int.cast (R := ℝ)) (hsign a b)
    simp only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] at hs
    have hsq : (if b = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by by_cases hb : b = 0 <;> simp [hb]
    simp only [mulRealOfZModExp, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Real.exp_add, Real.exp_neg, hs]
    field_simp [Real.exp_ne_zero v]
    nlinarith [hsq]
  exact signedLpNorm_conv_of_measurePreserving_div mulRealOfZModExp measurable_mulRealOfZModExp
    ⟨measurable_mulRealOfZModExp, haarNeZeroReal_eq_map.symm⟩ hdiv hp0 hp1 hq hs hpqs hw hK hK_top

end MultiplicativeRays

/-! ### Part 3: Equality, strictness, and exponent-sharpness witnesses on `ZMod 2` -/

section Witnesses

private lemma lintegral_count_zmod2 (F : ZMod 2 → ℝ≥0∞) :
    ∫⁻ i, F i ∂Measure.count = F 0 + F 1 := by
  rw [lintegral_count, tsum_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide)]

private lemma signedLpNorm_const_one_zmod2 (r : ℝ) :
    signedLpNorm (fun _ : ZMod 2 ↦ (1 : ℝ≥0∞)) r Measure.count = (2 : ℝ≥0∞) ^ (1 / r) := by
  rw [signedLpNorm_def, lintegral_count_zmod2]
  simp only [ENNReal.one_rpow]
  norm_num

private lemma signedLpNorm_deltaZero_zmod2 {r : ℝ} (hr : 0 < r) :
    signedLpNorm (fun i : ZMod 2 ↦ if i = 0 then (1 : ℝ≥0∞) else 0) r Measure.count = 1 := by
  rw [signedLpNorm_def, lintegral_count_zmod2]
  simp [ENNReal.zero_rpow_of_pos hr]

private lemma lintegral_conv_deltaZero_const_one_zmod2 (_ : ZMod 2) :
    ∫⁻ y : ZMod 2, (if y = 0 then (1 : ℝ≥0∞) else 0) * 1 ∂Measure.count = 1 := by
  rw [lintegral_count_zmod2]
  simp

/-- **Reversed Young equality witness** on `(ZMod 2, +, count)` with `p = 2 / 3`, `s = -1`,
`q = -2`. -/
theorem reversedYoung_eq_witness_zmod2 :
    let g : ZMod 2 → ℝ≥0∞ := fun _ ↦ 1
    let h : ZMod 2 → ℝ≥0∞ := fun _ ↦ 1
    signedLpNorm g (2 / 3) Measure.count * signedLpNorm h (-1) Measure.count =
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) (-2) Measure.count := by
  intro g h
  have hconv : ∀ x : ZMod 2, ∫⁻ y, g y * h (-y + x) ∂Measure.count = 2 := fun x ↦ by
    rw [lintegral_count_zmod2]; simp [g, h]; norm_num
  have hconv_int : ∫⁻ x : ZMod 2, (∫⁻ y, g y * h (-y + x) ∂Measure.count) ^ (-2 : ℝ)
      ∂Measure.count = (2 : ℝ≥0∞) ^ (-1 : ℝ) := by
    simp_rw [hconv]
    rw [lintegral_count_zmod2, show (2 : ℝ≥0∞) ^ (-2 : ℝ) + (2 : ℝ≥0∞) ^ (-2 : ℝ) =
      2 * (2 : ℝ≥0∞) ^ (-2 : ℝ) by ring]
    conv_lhs => lhs; rw [← ENNReal.rpow_one (2 : ℝ≥0∞)]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    norm_num
  change signedLpNorm (fun _ ↦ 1) (2 / 3) Measure.count *
      signedLpNorm (fun _ ↦ 1) (-1) Measure.count =
    signedLpNorm (fun x ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) (-2) Measure.count
  rw [signedLpNorm_const_one_zmod2, signedLpNorm_const_one_zmod2, signedLpNorm_def, hconv_int,
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- **Reversed Young strict-inequality witness** on `(ZMod 2, +, count)` giving
`2⁻¹ < 2 ^ (-1 / 2)`. -/
theorem reversedYoung_lt_witness_zmod2 :
    let g : ZMod 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
    let h : ZMod 2 → ℝ≥0∞ := fun _ ↦ 1
    signedLpNorm g (2 / 3) Measure.count * signedLpNorm h (-1) Measure.count <
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) (-2) Measure.count := by
  intro g h
  have hconv : (fun x : ZMod 2 ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) = fun _ ↦ 1 :=
    funext lintegral_conv_deltaZero_const_one_zmod2
  rw [hconv]
  change signedLpNorm (fun i ↦ if i = 0 then 1 else 0) (2 / 3) Measure.count *
      signedLpNorm (fun _ ↦ 1) (-1) Measure.count <
    signedLpNorm (fun _ ↦ 1) (-2) Measure.count
  rw [signedLpNorm_deltaZero_zmod2 (by norm_num), signedLpNorm_const_one_zmod2,
    signedLpNorm_const_one_zmod2, one_mul]
  exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num)

/-- **Reversed Young exponent-sharpness counterexample** for `p = 2 > 1` on `(ZMod 2, +, count)`. -/
theorem reversedYoung_exponent_sharpness_zmod2 :
    let g : ZMod 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
    let h : ZMod 2 → ℝ≥0∞ := fun _ ↦ 1
    ¬ (signedLpNorm g 2 Measure.count * signedLpNorm h (-1) Measure.count ≤
      signedLpNorm (fun x ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) (-2 / 3) Measure.count) := by
  intro g h hle
  have hconv : (fun x : ZMod 2 ↦ ∫⁻ y, g y * h (-y + x) ∂Measure.count) = fun _ ↦ 1 :=
    funext lintegral_conv_deltaZero_const_one_zmod2
  rw [hconv] at hle
  change signedLpNorm (fun i ↦ if i = 0 then 1 else 0) 2 Measure.count *
      signedLpNorm (fun _ ↦ 1) (-1) Measure.count ≤
    signedLpNorm (fun _ ↦ 1) (-2 / 3) Measure.count at hle
  rw [signedLpNorm_deltaZero_zmod2 (by norm_num), signedLpNorm_const_one_zmod2,
    signedLpNorm_const_one_zmod2, one_mul] at hle
  exact (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num) :
    (2 : ℝ≥0∞) ^ (1 / (-2 / 3 : ℝ)) < (2 : ℝ≥0∞) ^ (1 / (-1 : ℝ))).not_ge hle

end Witnesses

end MeasureTheory
