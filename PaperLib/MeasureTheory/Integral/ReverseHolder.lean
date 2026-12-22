/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Reverse Hölder's Inequality in Extended Nonnegative and Bochner Spaces

This module develops Reverse Hölder's inequality for exponents $\alpha < 1$ with $\alpha \ne 0$
and $\frac{1}{\alpha} + \frac{1}{\beta} = 1$ (equivalently $\beta = \frac{\alpha}{\alpha - 1}$),
in both extended nonnegative (`ℝ≥0∞`) and real Bochner (`ℝ`) forms:
$$\left(\int f^\alpha \, d\mu\right)^{1/\alpha}
  \left(\int g^\beta \, d\mu\right)^{1/\beta} \le \int f g \, d\mu.$$

The `ℝ≥0∞` theorem (`MeasureTheory.lintegral_rpow_mul_lintegral_rpow_le`) requires no integrability
hypotheses and handles all zero and infinite boundary values automatically via the extended-real
power conventions $0^r = \infty$ and $\infty^r = 0$ for $r < 0$. We also provide the iterated
product-measure bound (`MeasureTheory.lintegral_prod_rpow_mul_le`), the proportionality equality
characterization (`MeasureTheory.lintegral_rpow_mul_lintegral_rpow_eq_iff_of_pos`), guarded real
Bochner specializations (`MeasureTheory.integral_rpow_mul_integral_rpow_le_of_pos` and
`MeasureTheory.integral_rpow_mul_integral_rpow_le_of_nonneg`), and concrete equality, strict
inequality, and sharpness witnesses on `Fin 2`. All results are proved unconditionally under
standard Lean axioms.

## Main results

- `MeasureTheory.lintegral_rpow_mul_lintegral_rpow_le`,
  `MeasureTheory.lintegral_rpow_mul_lintegral_rpow_div_le`: Reverse Hölder's inequality in `ℝ≥0∞`
  for arbitrary a.e. measurable functions without integrability assumptions.
- `MeasureTheory.lintegral_prod_rpow_mul_le`: iterated double Reverse Hölder inequality on
  product measure spaces `(X × Y, μ.prod ν)`.
- `MeasureTheory.lintegral_rpow_mul_lintegral_rpow_eq_iff_of_pos`: proportionality equality
  characterization in `ℝ≥0∞` for positive finite integrals.
- `MeasureTheory.integral_rpow_mul_integral_rpow_le_of_pos`,
  `MeasureTheory.integral_rpow_mul_integral_rpow_le_of_nonneg`: real Bochner Reverse Hölder
  inequalities with explicit positivity guards avoiding `Real.rpow 0 neg = 0` truncation.
- `MeasureTheory.reverseHolder_eq_witness_fin2`,
  `MeasureTheory.reverseHolder_lt_witness_fin2`,
  `MeasureTheory.reverseHolder_real_zero_rpow_sharpness_witness`: equality, strict inequality, and
  positivity-guard sharpness witnesses on `Fin 2`.

## References

- G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Chapters 2 and 6 (§2.8, §6.13).
- [V. I. Bogachev, *Measure Theory*][bogachev2007], Vol. I, Springer-Verlag, Berlin, 2007,
  Chapters 2–3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
- [W. Rudin, *Real and Complex Analysis*][rudin1987], 3rd ed., McGraw-Hill Book Company, 1987,
  Chapters 3 and 8, ISBN 0-07-100276-6.
* Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar, *On Sibson's $\alpha$-Mutual
  Information*, arXiv:2202.03951 (2022) (source licensed under CC BY 4.0).

## Tags

reverse Hölder inequality, Hölder conjugate, Lebesgue integral, Bochner integral, product measure
-/

public section

open Filter Set Function
open scoped ENNReal

namespace MeasureTheory

/-! ### Reverse Hölder conjugate exponent helpers -/

section ConjExponents

private lemma neg_mul_one_sub_inv_eq {α β : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1)
    (hαβ : α⁻¹ + β⁻¹ = 1) : (-α) * (1 - α)⁻¹ = β := by
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 hα₁.ne'
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
  have hβ_inv : β⁻¹ = (α - 1) / α := by
    have h := eq_sub_of_add_eq' hαβ
    rw [h]
    field_simp [hα₀]
  have hβ : β = α / (α - 1) := by
    rw [← inv_inv β, hβ_inv, inv_div]
  rw [hβ]
  field_simp [h1α, hsub]
  ring

private lemma one_sub_mul_inv_eq_neg_inv {α β : ℝ} (hα₀ : α ≠ 0) (hαβ : α⁻¹ + β⁻¹ = 1) :
    (1 - α) * α⁻¹ = -β⁻¹ := by
  have h := eq_sub_of_add_eq' hαβ
  rw [h]
  field_simp [hα₀]
  ring

private lemma beta_neg_of_pos_lt_one {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hαβ : α⁻¹ + β⁻¹ = 1) : β < 0 := by
  have h1 : 1 < α⁻¹ := (one_lt_inv₀ hα₀).2 hα₁
  have hβinv : β⁻¹ < 0 := by linarith
  exact inv_lt_zero.1 hβinv

private lemma beta_pos_lt_one_of_neg {α β : ℝ} (hα₀ : α < 0) (hαβ : α⁻¹ + β⁻¹ = 1) :
    0 < β ∧ β < 1 := by
  have hαinv : α⁻¹ < 0 := inv_lt_zero.2 hα₀
  have h1 : 1 < β⁻¹ := by linarith
  have hβ_pos : 0 < β := inv_pos.1 (zero_lt_one.trans h1)
  exact ⟨hβ_pos, by simpa using inv_lt_one_of_one_lt₀ h1⟩

private lemma beta_ne_zero_of_conj {α β : ℝ} (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1) : β ≠ 0 := by
  intro hβ0
  rw [hβ0, inv_zero, add_zero] at hαβ
  exact hα₁.ne (inv_eq_one.1 hαβ)

private lemma inv_add_inv_div_sub_one {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    α⁻¹ + (α / (α - 1))⁻¹ = 1 := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
  rw [inv_div]
  field_simp [hα₀, hsub]
  ring

end ConjExponents

/-! ### Extended nonnegative Reverse Hölder's inequality -/

section ENNRealReverseHolder

private lemma holderConjugate_inv_sub_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α⁻¹.HolderConjugate (1 - α)⁻¹ :=
  Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ hα₀).2 hα₁, by simp [add_sub_cancel]⟩

private lemma ae_ne_zero_of_lintegral_rpow_ne_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) {β : ℝ} (hβ : β < 0)
    (hIg_top : ∫⁻ x, g x ^ β ∂μ ≠ ∞) : ∀ᵐ x ∂μ, g x ≠ 0 :=
  (ae_lt_top' (hg.pow_const β) hIg_top).mono fun x hxgβ hg0 ↦ by
    rw [hg0, ENNReal.zero_rpow_of_neg hβ] at hxgβ
    exact lt_irrefl ∞ hxgβ

private lemma ae_rpow_eq_mul_rpow_neg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ≥0∞} {α : ℝ} (hα₀ : 0 < α)
    (hfg_ae_top : ∀ᵐ x ∂μ, f x * g x < ∞) (hg0_ae : ∀ᵐ x ∂μ, g x ≠ 0) :
    (fun x ↦ f x ^ α) =ᵐ[μ] fun x ↦ (f x * g x) ^ α * g x ^ (-α) := by
  filter_upwards [hfg_ae_top, hg0_ae] with x hxfg hg0
  rcases eq_or_ne (f x) 0 with hf0 | hf0
  · simp [hf0, ENNReal.zero_rpow_of_pos hα₀]
  · have hg_top : g x ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.mul_top hf0] at hxfg
      exact lt_irrefl ∞ hxfg
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc,
      ← ENNReal.rpow_add _ _ hg0 hg_top, add_neg_cancel, ENNReal.rpow_zero, mul_one]

private lemma ae_prod_slice_eq_mk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {h : X × Y → ℝ≥0∞}
    (hh : AEMeasurable h (μ.prod ν)) :
    ∀ᵐ y ∂ν, (fun x ↦ h (x, y)) =ᵐ[μ] (fun x ↦ hh.mk h (x, y)) := by
  let N : Set (X × Y) := toMeasurable (μ.prod ν) {p | h p ≠ hh.mk h p}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : (μ.prod ν) N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hh.ae_eq_mk
  have hN_ae : ∀ᵐ p ∂(μ.prod ν), p ∉ N :=
    ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hN_null)
  have hslice : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∉ N :=
    (Measure.ae_ae_comm hN_meas.compl).1 (Measure.ae_ae_of_ae_prod hN_ae)
  exact hslice.mono fun y hy ↦ hy.mono fun x hx ↦
    by_contra fun hne ↦ hx (subset_toMeasurable _ _ hne)

private lemma lintegral_rpow_mul_lintegral_rpow_le_aux {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1) :
    (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫⁻ x, f x * g x ∂μ := by
  have hβ : β < 0 := beta_neg_of_pos_lt_one hα₀ hα₁ hαβ
  have hβinv : β⁻¹ < 0 := inv_lt_zero.2 hβ
  set If : ℝ≥0∞ := ∫⁻ x, f x ^ α ∂μ
  set Ig : ℝ≥0∞ := ∫⁻ x, g x ^ β ∂μ
  set Ifg : ℝ≥0∞ := ∫⁻ x, f x * g x ∂μ
  -- Step 1: Discharge degenerate boundary cases where LHS = 0 or RHS = ∞.
  rcases eq_or_ne Ifg ∞ with hIfg_top | hIfg_top
  · rw [hIfg_top]; exact le_top
  rcases eq_or_ne If 0 with hIf0 | hIf0
  · rw [hIf0, ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀), zero_mul]; exact zero_le
  rcases eq_or_ne Ig ∞ with hIg_top | hIg_top
  · rw [hIg_top, ENNReal.top_rpow_of_neg hβinv, mul_zero]; exact zero_le
  have hfg_ae_top : ∀ᵐ x ∂μ, f x * g x < ∞ := ae_lt_top' (hf.mul hg) hIfg_top
  have hg0_ae : ∀ᵐ x ∂μ, g x ≠ 0 := ae_ne_zero_of_lintegral_rpow_ne_top hg hβ hIg_top
  have hIg0 : Ig ≠ 0 := by
    intro hIg0
    have hgβ_zero : ∀ᵐ x ∂μ, g x ^ β = 0 := (lintegral_eq_zero_iff' (hg.pow_const β)).1 hIg0
    have hf_zero : ∀ᵐ x ∂μ, f x ^ α = 0 := by
      filter_upwards [hgβ_zero, hfg_ae_top] with x hxgβ hxfg
      have hxg_top : g x = ∞ := by
        rcases (ENNReal.rpow_eq_zero_iff).1 hxgβ with ⟨_, hlt⟩ | ⟨htop, _⟩
        · exact absurd hlt hβ.asymm
        · exact htop
      have hfx0 : f x = 0 := by
        by_contra hfx
        rw [hxg_top, ENNReal.mul_top hfx] at hxfg
        exact lt_irrefl ∞ hxfg
      rw [hfx0, ENNReal.zero_rpow_of_pos hα₀]
    exact hIf0 ((lintegral_eq_zero_iff' (hf.pow_const α)).2 hf_zero)
  -- Step 2: Factor `f^α = (f g)^α g^(-α)` a.e. and apply forward Hölder for `(α⁻¹, (1 - α)⁻¹)`.
  set r : ℝ := α⁻¹
  set s : ℝ := (1 - α)⁻¹
  have hrs : r.HolderConjugate s := holderConjugate_inv_sub_one hα₀ hα₁
  have hpt : ∀ᵐ x ∂μ, f x ^ α ≤ (f x * g x) ^ α * g x ^ (-α) :=
    (ae_rpow_eq_mul_rpow_neg hα₀ hfg_ae_top hg0_ae).le
  have hholder : If ≤ Ifg ^ α * Ig ^ (1 - α) := by
    calc If = ∫⁻ x, f x ^ α ∂μ := rfl
      _ ≤ ∫⁻ x, (f x * g x) ^ α * g x ^ (-α) ∂μ := lintegral_mono_ae hpt
      _ ≤ (∫⁻ x, ((f x * g x) ^ α) ^ r ∂μ) ^ (1 / r) *
            (∫⁻ x, (g x ^ (-α)) ^ s ∂μ) ^ (1 / s) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs
            ((hf.mul hg).pow_const α) (hg.pow_const (-α))
      _ = Ifg ^ α * Ig ^ (1 - α) := by
          have h1 : ∀ x, ((f x * g x) ^ α) ^ r = f x * g x := fun x ↦ by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
          have h2 : ∀ x, (g x ^ (-α)) ^ s = g x ^ β := fun x ↦ by
            rw [← ENNReal.rpow_mul, neg_mul_one_sub_inv_eq hα₀.ne' hα₁ hαβ]
          simp only [h1, h2, r, s, one_div, inv_inv]
          rfl
  -- Step 3: Raise to `α⁻¹ > 0` and multiply by `Ig ^ β⁻¹`.
  have hpow : If ^ α⁻¹ ≤ Ifg * Ig ^ (-β⁻¹) := by
    refine (ENNReal.rpow_le_rpow hholder (inv_nonneg.2 hα₀.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one,
      one_sub_mul_inv_eq_neg_inv hα₀.ne' hαβ]
  calc If ^ α⁻¹ * Ig ^ β⁻¹ ≤ (Ifg * Ig ^ (-β⁻¹)) * Ig ^ β⁻¹ := by gcongr
    _ = Ifg * (Ig ^ (-β⁻¹) * Ig ^ β⁻¹) := by ring
    _ = Ifg := by
      rw [← ENNReal.rpow_add _ _ hIg0 hIg_top, neg_add_cancel, ENNReal.rpow_zero, mul_one]

/-- **Reverse Hölder's inequality in `ℝ≥0∞`**: for any measure space `(X, μ)`, a.e. measurable
functions `f, g : X → ℝ≥0∞`, and exponents `α, β : ℝ` with `α ≠ 0`, `α < 1`, and
`α⁻¹ + β⁻¹ = 1`,
`(∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫⁻ x, f x * g x ∂μ`. -/
theorem lintegral_rpow_mul_lintegral_rpow_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {α β : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1) :
    (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫⁻ x, f x * g x ∂μ := by
  rcases lt_or_gt_of_ne hα₀ with hα_neg | hα_pos
  · obtain ⟨hβ_pos, hβ_lt⟩ := beta_pos_lt_one_of_neg hα_neg hαβ
    rw [mul_comm]
    calc (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ * (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹
        ≤ ∫⁻ x, g x * f x ∂μ :=
          lintegral_rpow_mul_lintegral_rpow_le_aux μ hg hf hβ_pos hβ_lt (add_comm α⁻¹ β⁻¹ ▸ hαβ)
      _ = ∫⁻ x, f x * g x ∂μ := lintegral_congr fun x ↦ mul_comm (g x) (f x)
  · exact lintegral_rpow_mul_lintegral_rpow_le_aux μ hf hg hα_pos hα₁ hαβ

/-- **Reverse Hölder's inequality in `ℝ≥0∞` (explicit conjugate `α / (α - 1)`)**: for `α ≠ 0` and
`α < 1`,
`(∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ (α / (α - 1)) ∂μ) ^ ((α - 1) / α) ≤ ∫⁻ x, f x * g x ∂μ`. -/
theorem lintegral_rpow_mul_lintegral_rpow_div_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) :
    (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ (α / (α - 1)) ∂μ) ^ ((α - 1) / α) ≤
      ∫⁻ x, f x * g x ∂μ := by
  have h := lintegral_rpow_mul_lintegral_rpow_le μ hf hg hα₀ hα₁
    (inv_add_inv_div_sub_one hα₀ hα₁.ne)
  rwa [inv_div] at h

/-- **Iterated double Reverse Hölder inequality on product measure spaces**: for s-finite measures
`μ` on `X` and `ν` on `Y`, a.e. measurable `f, g : X × Y → ℝ≥0∞`, and reverse-Hölder pairs
`(α, β)` and `(α', β')` with `α, α' < 1` and `α, α' ≠ 0`,
`(∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂μ) ^ (β' / β) ∂ν) ^ β'⁻¹ *
  (∫⁻ y, (∫⁻ x, g (x, y) ^ α ∂μ) ^ (α' / α) ∂ν) ^ α'⁻¹ ≤ ∫⁻ p, f p * g p ∂(μ.prod ν)`. -/
theorem lintegral_prod_rpow_mul_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f g : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    {α β α' β' : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hα'₀ : α' ≠ 0) (hα'₁ : α' < 1) (hα'β' : α'⁻¹ + β'⁻¹ = 1) :
    (∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂μ) ^ (β' / β) ∂ν) ^ β'⁻¹ *
      (∫⁻ y, (∫⁻ x, g (x, y) ^ α ∂μ) ^ (α' / α) ∂ν) ^ α'⁻¹ ≤
      ∫⁻ p, f p * g p ∂(μ.prod ν) := by
  have hβ₀ : β ≠ 0 := beta_ne_zero_of_conj hα₁ hαβ
  have hβ₁ : β < 1 := by
    rcases lt_or_gt_of_ne hα₀ with hα_neg | hα_pos
    · exact (beta_pos_lt_one_of_neg hα_neg hαβ).2
    · exact (beta_neg_of_pos_lt_one hα_pos hα₁ hαβ).trans zero_lt_one
  have hβ'₀ : β' ≠ 0 := beta_ne_zero_of_conj hα'₁ hα'β'
  have hβ'₁ : β' < 1 := by
    rcases lt_or_gt_of_ne hα'₀ with hα'_neg | hα'_pos
    · exact (beta_pos_lt_one_of_neg hα'_neg hα'β').2
    · exact (beta_neg_of_pos_lt_one hα'_pos hα'₁ hα'β').trans zero_lt_one
  -- Step 1: Pass to jointly measurable representatives `f', g'` agreeing a.e. on `μ`-slices.
  set f' : X × Y → ℝ≥0∞ := hf.mk f
  set g' : X × Y → ℝ≥0∞ := hg.mk g
  have hf'_meas : Measurable f' := hf.measurable_mk
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hfg_ae : (fun p ↦ f p * g p) =ᵐ[μ.prod ν] (fun p ↦ f' p * g' p) :=
    hf.ae_eq_mk.mul hg.ae_eq_mk
  have hf_slice : ∀ᵐ y ∂ν, (fun x ↦ f (x, y)) =ᵐ[μ] (fun x ↦ f' (x, y)) :=
    ae_prod_slice_eq_mk μ ν hf
  have hg_slice : ∀ᵐ y ∂ν, (fun x ↦ g (x, y)) =ᵐ[μ] (fun x ↦ g' (x, y)) :=
    ae_prod_slice_eq_mk μ ν hg
  have hF_congr : (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂μ) ^ (β' / β)) =ᵐ[ν]
      (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂μ) ^ (β' / β)) :=
    hf_slice.mono fun y hy ↦
      congrArg (· ^ (β' / β)) (lintegral_congr_ae (hy.mono fun x hx ↦ congrArg (· ^ β) hx))
  have hG_congr : (fun y ↦ (∫⁻ x, g (x, y) ^ α ∂μ) ^ (α' / α)) =ᵐ[ν]
      (fun y ↦ (∫⁻ x, g' (x, y) ^ α ∂μ) ^ (α' / α)) :=
    hg_slice.mono fun y hy ↦
      congrArg (· ^ (α' / α)) (lintegral_congr_ae (hy.mono fun x hx ↦ congrArg (· ^ α) hx))
  rw [lintegral_congr_ae hF_congr, lintegral_congr_ae hG_congr, lintegral_congr_ae hfg_ae]
  -- Step 2: Define measurable outer slice functionals `F, G` and rewrite via Tonelli.
  set F : Y → ℝ≥0∞ := fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂μ) ^ β⁻¹
  set G : Y → ℝ≥0∞ := fun y ↦ (∫⁻ x, g' (x, y) ^ α ∂μ) ^ α⁻¹
  have hF_meas : Measurable F := ((hf'_meas.pow_const β).lintegral_prod_left').pow_const β⁻¹
  have hG_meas : Measurable G := ((hg'_meas.pow_const α).lintegral_prod_left').pow_const α⁻¹
  have hF_pow : (fun y ↦ F y ^ β') = fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂μ) ^ (β' / β) := by
    ext y; dsimp [F]; rw [← ENNReal.rpow_mul, inv_mul_eq_div]
  have hG_pow : (fun y ↦ G y ^ α') = fun y ↦ (∫⁻ x, g' (x, y) ^ α ∂μ) ^ (α' / α) := by
    ext y; dsimp [G]; rw [← ENNReal.rpow_mul, inv_mul_eq_div]
  rw [← hF_pow, ← hG_pow,
    lintegral_prod_symm (fun p ↦ f' p * g' p) (hf'_meas.mul hg'_meas).aemeasurable]
  -- Step 3: Apply single-space Reverse Hölder first on `(Y, ν)`, then slicewise on `(X, μ)`.
  calc (∫⁻ y, F y ^ β' ∂ν) ^ β'⁻¹ * (∫⁻ y, G y ^ α' ∂ν) ^ α'⁻¹
      ≤ ∫⁻ y, F y * G y ∂ν :=
        lintegral_rpow_mul_lintegral_rpow_le ν hF_meas.aemeasurable hG_meas.aemeasurable
          hβ'₀ hβ'₁ (add_comm α'⁻¹ β'⁻¹ ▸ hα'β')
    _ ≤ ∫⁻ y, ∫⁻ x, f' (x, y) * g' (x, y) ∂μ ∂ν := by
        refine lintegral_mono fun y ↦ ?_
        exact lintegral_rpow_mul_lintegral_rpow_le μ
          (hf'_meas.comp measurable_prodMk_right).aemeasurable
          (hg'_meas.comp measurable_prodMk_right).aemeasurable
          hβ₀ hβ₁ (add_comm α⁻¹ β⁻¹ ▸ hαβ)

end ENNRealReverseHolder

/-! ### Equality characterization and real Bochner Reverse Hölder -/

section EqualityAndBochner

private lemma lintegral_rpow_mul_lintegral_rpow_eq_iff_aux {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hIf0 : ∫⁻ x, f x ^ α ∂μ ≠ 0) (hIf_top : ∫⁻ x, f x ^ α ∂μ ≠ ∞)
    (hIg0 : ∫⁻ x, g x ^ β ∂μ ≠ 0) (hIg_top : ∫⁻ x, g x ^ β ∂μ ≠ ∞) :
    (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ = ∫⁻ x, f x * g x ∂μ ↔
      (∫⁻ x, f x ^ α ∂μ)⁻¹ • (fun x ↦ f x ^ α) =ᵐ[μ]
        (∫⁻ x, g x ^ β ∂μ)⁻¹ • (fun x ↦ g x ^ β) := by
  have hβ : β < 0 := beta_neg_of_pos_lt_one hα₀ hα₁ hαβ
  set If : ℝ≥0∞ := ∫⁻ x, f x ^ α ∂μ
  set Ig : ℝ≥0∞ := ∫⁻ x, g x ^ β ∂μ
  set Ifg : ℝ≥0∞ := ∫⁻ x, f x * g x ∂μ
  have hg0_ae : ∀ᵐ x ∂μ, g x ≠ 0 := ae_ne_zero_of_lintegral_rpow_ne_top hg hβ hIg_top
  let r : ℝ := α⁻¹
  let s : ℝ := (1 - α)⁻¹
  have hrs : r.HolderConjugate s := holderConjugate_inv_sub_one hα₀ hα₁
  have hr_inv : 1 / r = α := by simp [r]
  have hs_inv : 1 / s = 1 - α := by simp [s]
  have hβα_div : β / α = β - 1 := by
    have hβ0 : β ≠ 0 := beta_ne_zero_of_conj hα₁ hαβ
    rw [div_eq_iff hα₀.ne']
    have h := congrArg (fun z : ℝ ↦ α * β * z) (eq_sub_of_add_eq' hαβ)
    field_simp [hα₀.ne', hβ0] at h
    linarith
  -- Step 1: Translate Reverse Hölder equality into forward Hölder equality `If = Ifg^α * Ig^(1-α)`.
  have heq_holder : (If ^ α⁻¹ * Ig ^ β⁻¹ = Ifg) ↔ (If = Ifg ^ α * Ig ^ (1 - α)) := by
    constructor
    · intro h
      have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ α) h
      rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hα₀.ne', ENNReal.rpow_one] at h1
      have hexp : β⁻¹ * α = -(1 - α) := by
        have h' := eq_sub_of_add_eq' hαβ
        rw [h']
        field_simp [hα₀.ne']
        ring
      rw [hexp] at h1
      rw [← h1, mul_assoc, ← ENNReal.rpow_add _ _ hIg0 hIg_top, neg_add_cancel,
        ENNReal.rpow_zero, mul_one]
    · intro h
      have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ α⁻¹) h
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one,
        one_sub_mul_inv_eq_neg_inv hα₀.ne' hαβ] at h1
      rw [h1, mul_assoc, ← ENNReal.rpow_add _ _ hIg0 hIg_top, neg_add_cancel,
        ENNReal.rpow_zero, mul_one]
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · -- Step 2: Forward direction — extract `0 < Ifg < ∞` and apply Hölder equality rigidity.
    by_cases hIfg_top : Ifg = ∞
    · exfalso
      have hRHS_top : Ifg ^ α * Ig ^ (1 - α) = ∞ := by
        rw [hIfg_top, ENNReal.top_rpow_of_pos hα₀,
          ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hIg0) hIg_top).ne']
      exact hIf_top ((heq_holder.1 heq).trans hRHS_top)
    have hIfg0 : Ifg ≠ 0 := by
      intro h0
      have hle := lintegral_rpow_mul_lintegral_rpow_le_aux μ hf hg hα₀ hα₁ hαβ
      change If ^ α⁻¹ * Ig ^ β⁻¹ ≤ Ifg at hle
      rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
      rcases hle with h1 | h2
      · rcases (ENNReal.rpow_eq_zero_iff).1 h1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact hIf0 h
        · exact absurd h (inv_pos.2 hα₀).not_gt
      · rcases (ENNReal.rpow_eq_zero_iff).1 h2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (inv_lt_zero.2 hβ).not_gt
        · exact hIg_top h
    have hfg_ae_top : ∀ᵐ x ∂μ, f x * g x < ∞ := ae_lt_top' (hf.mul hg) hIfg_top
    have hF_ae : (fun x ↦ f x ^ α) =ᵐ[μ] fun x ↦ (f x * g x) ^ α * g x ^ (-α) :=
      ae_rpow_eq_mul_rpow_neg hα₀ hfg_ae_top hg0_ae
    set F₁ : X → ℝ≥0∞ := fun x ↦ (f x * g x) ^ α
    set G₁ : X → ℝ≥0∞ := fun x ↦ g x ^ (-α)
    have hF₁_pow : (fun x ↦ F₁ x ^ r) = fun x ↦ f x * g x := by
      ext x; dsimp [F₁]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
    have hG₁_pow : (fun x ↦ G₁ x ^ s) = fun x ↦ g x ^ β := by
      ext x; dsimp [G₁]; rw [← ENNReal.rpow_mul, neg_mul_one_sub_inv_eq hα₀.ne' hα₁ hαβ]
    have hF₁_int : ∫⁻ x, F₁ x ^ r ∂μ = Ifg := by rw [hF₁_pow]
    have hG₁_int : ∫⁻ x, G₁ x ^ s ∂μ = Ig := by rw [hG₁_pow]
    have hmul_eq : ∫⁻ x, (F₁ * G₁) x ∂μ = If := (lintegral_congr_ae hF_ae).symm
    have hiff := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hrs
      ((hf.mul hg).pow_const α) (hg.pow_const (-α))
      (hF₁_int ▸ hIfg_top) (hG₁_int ▸ hIg_top) (hF₁_int ▸ hIfg0) (hG₁_int ▸ hIg0)).1
    have hholder_eq : ∫⁻ x, (F₁ * G₁) x ∂μ =
        (∫⁻ x, F₁ x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, G₁ x ^ s ∂μ) ^ (1 / s) := by
      rw [hmul_eq, hF₁_int, hG₁_int, hr_inv, hs_inv]
      exact heq_holder.1 heq
    have hae : Ifg⁻¹ • (fun x ↦ f x * g x) =ᵐ[μ] Ig⁻¹ • (fun x ↦ g x ^ β) := by
      have h0 := hiff hholder_eq
      change (∫⁻ x, F₁ x ^ r ∂μ)⁻¹ • (fun x ↦ F₁ x ^ r) =ᵐ[μ]
        (∫⁻ x, G₁ x ^ s ∂μ)⁻¹ • (fun x ↦ G₁ x ^ s) at h0
      rwa [hF₁_int, hG₁_int, hF₁_pow, hG₁_pow] at h0
    -- Step 3: Solve a.e. proportionality `Ifg⁻¹ (f g) = Ig⁻¹ g^β` for `If⁻¹ f^α = Ig⁻¹ g^β`.
    have hconst : (Ifg * Ig⁻¹) ^ α = If * Ig⁻¹ := by
      have hexp1 : β⁻¹ * α + (-α) = -1 := by
        have h' := eq_sub_of_add_eq' hαβ
        rw [h']
        field_simp [hα₀.ne']
        ring
      rw [← heq, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le,
        ENNReal.mul_rpow_of_nonneg _ _ hα₀.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα₀.ne', ENNReal.rpow_one,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc, ← ENNReal.rpow_add _ _ hIg0 hIg_top,
        hexp1, ENNReal.rpow_neg_one]
    filter_upwards [hae, hfg_ae_top, hg0_ae] with x hx hxfg hg0
    simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rcases eq_or_ne (f x) 0 with hf0 | hf0
    · rw [hf0, zero_mul, mul_zero] at hx
      rw [hf0, ENNReal.zero_rpow_of_pos hα₀, mul_zero, hx]
    · have hg_top : g x ≠ ∞ := fun htop ↦ by
        rw [htop, ENNReal.mul_top hf0] at hxfg
        exact lt_irrefl ∞ hxfg
      have hfg_eq : f x = (Ifg * Ig⁻¹) * g x ^ (β - 1) := by
        have h1 := congrArg (fun z : ℝ≥0∞ ↦ Ifg * z * g x ^ (-1 : ℝ)) hx
        have hL : Ifg * (Ifg⁻¹ * (f x * g x)) * g x ^ (-1 : ℝ) = f x := by
          rw [← mul_assoc Ifg Ifg⁻¹, ENNReal.mul_inv_cancel hIfg0 hIfg_top, one_mul, mul_assoc,
            ← ENNReal.rpow_one (g x), ← ENNReal.rpow_mul, one_mul,
            ← ENNReal.rpow_add _ _ hg0 hg_top, add_neg_cancel, ENNReal.rpow_zero, mul_one]
        have hR : Ifg * (Ig⁻¹ * g x ^ β) * g x ^ (-1 : ℝ) = (Ifg * Ig⁻¹) * g x ^ (β - 1) := by
          rw [mul_assoc Ifg Ig⁻¹, mul_assoc Ifg, mul_assoc Ig⁻¹,
            ← ENNReal.rpow_add _ _ hg0 hg_top, sub_eq_add_neg]
        rw [hL, hR] at h1
        exact h1
      have hfα_eq : f x ^ α = (If * Ig⁻¹) * g x ^ β := by
        rw [hfg_eq, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ← ENNReal.rpow_mul, hconst]
        congr 2
        rw [← hβα_div, div_mul_cancel₀ _ hα₀.ne']
      calc If⁻¹ * f x ^ α
          = If⁻¹ * (If * Ig⁻¹ * g x ^ β) := by rw [hfα_eq]
        _ = (If⁻¹ * If) * (Ig⁻¹ * g x ^ β) := by ring
        _ = Ig⁻¹ * g x ^ β := by rw [ENNReal.inv_mul_cancel hIf0 hIf_top, one_mul]
  · -- Step 4: Converse direction — integrate `f g = (If * Ig⁻¹)^α⁻¹ * g^β`.
    have hmul : (fun x ↦ f x * g x) =ᵐ[μ] fun x ↦ (If * Ig⁻¹) ^ α⁻¹ * g x ^ β := by
      filter_upwards [hae, hg0_ae] with x hx hg0
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rcases eq_or_ne (g x) ∞ with hg_top | hg_top
      · have hgβ0 : g x ^ β = 0 := hg_top ▸ ENNReal.top_rpow_of_neg hβ
        rw [hgβ0, mul_zero, mul_eq_zero] at hx
        have hf0 : f x = 0 := by
          rcases (ENNReal.rpow_eq_zero_iff).1
            (hx.resolve_left (ENNReal.inv_ne_zero.2 hIf_top)) with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hα₀.not_gt
        simp [hf0, hgβ0]
      · have hx' := congrArg (fun z : ℝ≥0∞ ↦ (If * z) ^ α⁻¹) hx
        have hL : (If * (If⁻¹ * f x ^ α)) ^ α⁻¹ = f x := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hIf0 hIf_top, one_mul,
            ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
        have hR : (If * (Ig⁻¹ * g x ^ β)) ^ α⁻¹ = (If * Ig⁻¹) ^ α⁻¹ * g x ^ (β - 1) := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le),
            ← ENNReal.rpow_mul, show β * α⁻¹ = β - 1 by rw [← div_eq_mul_inv, hβα_div]]
        rw [← hL, hx', hR, mul_assoc]
        nth_rw 2 [← ENNReal.rpow_one (g x)]
        rw [← ENNReal.rpow_add _ _ hg0 hg_top, sub_add_cancel]
    have hint : Ifg = (If * Ig⁻¹) ^ α⁻¹ * Ig := by
      rw [show Ifg = ∫⁻ x, f x * g x ∂μ from rfl, lintegral_congr_ae hmul,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hα₀.le)
          (ENNReal.mul_ne_top hIf_top (ENNReal.inv_ne_top.2 hIg0)))]
    have hIg_pow : (Ig⁻¹) ^ α⁻¹ * Ig = Ig ^ β⁻¹ := by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      nth_rw 2 [← ENNReal.rpow_one Ig]
      rw [← ENNReal.rpow_add _ _ hIg0 hIg_top]
      congr 1
      have h' := eq_sub_of_add_eq' hαβ
      linarith
    rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα₀.le), mul_assoc, hIg_pow]

/-- **Equality characterization for Reverse Hölder's inequality in `ℝ≥0∞`**: when both power
integrals `∫⁻ x, f x ^ α ∂μ` and `∫⁻ x, g x ^ β ∂μ` are nonzero and finite, equality holds if and
only if `(∫⁻ x, f x ^ α ∂μ)⁻¹ • (f ^ α) =ᵐ[μ] (∫⁻ x, g x ^ β ∂μ)⁻¹ • (g ^ β)`. -/
theorem lintegral_rpow_mul_lintegral_rpow_eq_iff_of_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {α β : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hIf0 : ∫⁻ x, f x ^ α ∂μ ≠ 0) (hIf_top : ∫⁻ x, f x ^ α ∂μ ≠ ∞)
    (hIg0 : ∫⁻ x, g x ^ β ∂μ ≠ 0) (hIg_top : ∫⁻ x, g x ^ β ∂μ ≠ ∞) :
    (∫⁻ x, f x ^ α ∂μ) ^ α⁻¹ * (∫⁻ x, g x ^ β ∂μ) ^ β⁻¹ = ∫⁻ x, f x * g x ∂μ ↔
      (∫⁻ x, f x ^ α ∂μ)⁻¹ • (fun x ↦ f x ^ α) =ᵐ[μ]
        (∫⁻ x, g x ^ β ∂μ)⁻¹ • (fun x ↦ g x ^ β) := by
  rcases lt_or_gt_of_ne hα₀ with hα_neg | hα_pos
  · obtain ⟨hβ_pos, hβ_lt⟩ := beta_pos_lt_one_of_neg hα_neg hαβ
    rw [mul_comm ((∫⁻ x, f x ^ α ∂μ) ^ α⁻¹),
      lintegral_congr fun x ↦ mul_comm (f x) (g x)]
    exact (lintegral_rpow_mul_lintegral_rpow_eq_iff_aux μ hg hf hβ_pos hβ_lt
      (add_comm α⁻¹ β⁻¹ ▸ hαβ) hIg0 hIg_top hIf0 hIf_top).trans
      ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  · exact lintegral_rpow_mul_lintegral_rpow_eq_iff_aux μ hf hg hα_pos hα₁ hαβ
      hIf0 hIf_top hIg0 hIg_top

private lemma ofReal_integral_eq_and_pos_of_ae_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : μ ≠ 0) {u : X → ℝ} (hu_pos : ∀ᵐ x ∂μ, 0 < u x)
    (hu_int : Integrable u μ) :
    0 < ∫ x, u x ∂μ ∧ ENNReal.ofReal (∫ x, u x ∂μ) = ∫⁻ x, ENNReal.ofReal (u x) ∂μ := by
  have hu_nn : 0 ≤ᵐ[μ] u := hu_pos.mono fun _ h ↦ h.le
  have hof : ENNReal.ofReal (∫ x, u x ∂μ) = ∫⁻ x, ENNReal.ofReal (u x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hu_int hu_nn
  have hlint_pos : 0 < ∫⁻ x, ENNReal.ofReal (u x) ∂μ := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae0 : ∀ᵐ x ∂μ, ENNReal.ofReal (u x) = 0 :=
      (lintegral_eq_zero_iff' hu_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).1 h0
    have hfalse : ∀ᵐ _x ∂μ, False := by
      filter_upwards [hu_pos, hae0] with x hx1 hx2
      exact hx1.not_ge (ENNReal.ofReal_eq_zero.1 hx2)
    exact hμ (ae_eq_bot.1 (by simpa using hfalse))
  have hlint_top : ∫⁻ x, ENNReal.ofReal (u x) ∂μ ≠ ∞ := by
    have hlt := hu_int.hasFiniteIntegral
    refine ne_of_lt ((lintegral_congr_ae (hu_nn.mono fun x hx ↦ ?_)).trans_lt hlt)
    exact (Real.eNorm_eq_ofReal hx).symm
  refine ⟨?_, hof⟩
  rw [integral_eq_lintegral_of_nonneg_ae hu_nn hu_int.aestronglyMeasurable]
  exact ENNReal.toReal_pos hlint_pos.ne' hlint_top

private lemma integral_rpow_mul_integral_rpow_le_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : μ ≠ 0) {f g : X → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {α β : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hfα : Integrable (fun x ↦ f x ^ α) μ) (hgβ : Integrable (fun x ↦ g x ^ β) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hIg_pos : 0 < ∫ x, g x ^ β ∂μ)
    (hG_congr : (fun x ↦ ENNReal.ofReal (g x ^ β)) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x) ^ β) :
    (∫ x, f x ^ α ∂μ) ^ α⁻¹ * (∫ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫ x, f x * g x ∂μ := by
  have hβ₀ : β ≠ 0 := beta_ne_zero_of_conj hα₁ hαβ
  obtain ⟨hIf_pos, hIf_eq⟩ :=
    ofReal_integral_eq_and_pos_of_ae_pos hμ (hf_pos.mono fun x hx ↦ Real.rpow_pos_of_pos hx α) hfα
  have hIg_eq : ENNReal.ofReal (∫ x, g x ^ β ∂μ) = ∫⁻ x, ENNReal.ofReal (g x ^ β) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgβ
      (hg_nn.mono fun x hx ↦ Real.rpow_nonneg hx β)
  have hIfg_nn : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg_of_ae
    (by filter_upwards [hf_pos, hg_nn] with x hx hy; exact mul_nonneg hx.le hy)
  have hIfg_eq : ENNReal.ofReal (∫ x, f x * g x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfg
      (by filter_upwards [hf_pos, hg_nn] with x hx hy; exact mul_nonneg hx.le hy)
  have hf_meas : AEMeasurable f μ := by
    refine AEMeasurable.congr (hfα.aestronglyMeasurable.aemeasurable.pow_const α⁻¹) ?_
    filter_upwards [hf_pos] with x hx
    rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hα₀, Real.rpow_one]
  have hg_meas : AEMeasurable g μ := by
    refine AEMeasurable.congr (hgβ.aestronglyMeasurable.aemeasurable.pow_const β⁻¹) ?_
    filter_upwards [hg_nn] with x hx
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hβ₀, Real.rpow_one]
  rw [← ENNReal.ofReal_le_ofReal_iff hIfg_nn,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hIf_pos α⁻¹).le,
    ← ENNReal.ofReal_rpow_of_pos hIf_pos, ← ENNReal.ofReal_rpow_of_pos hIg_pos,
    hIf_eq, hIg_eq, hIfg_eq]
  have hF_congr : (fun x ↦ ENNReal.ofReal (f x ^ α)) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ α :=
    hf_pos.mono fun x hx ↦ (ENNReal.ofReal_rpow_of_pos hx).symm
  have hFG_congr : (fun x ↦ ENNReal.ofReal (f x * g x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f x) * ENNReal.ofReal (g x) :=
    hf_pos.mono fun x hx ↦ ENNReal.ofReal_mul hx.le
  rw [lintegral_congr_ae hF_congr, lintegral_congr_ae hG_congr, lintegral_congr_ae hFG_congr]
  exact lintegral_rpow_mul_lintegral_rpow_le μ hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal
    hα₀ hα₁ hαβ

/-- **Real-valued Bochner Reverse Hölder's inequality**: for `μ`-almost everywhere positive
functions `f` and `g` on `(X, μ)` and exponents `α, β : ℝ` with `α ≠ 0`, `α < 1`, and
`α⁻¹ + β⁻¹ = 1` such that `f ^ α`, `g ^ β`, and `f * g` are `μ`-integrable,
`(∫ x, f x ^ α ∂μ) ^ α⁻¹ * (∫ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫ x, f x * g x ∂μ`. -/
theorem integral_rpow_mul_integral_rpow_le_of_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    {α β : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hfα : Integrable (fun x ↦ f x ^ α) μ) (hgβ : Integrable (fun x ↦ g x ^ β) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ^ α ∂μ) ^ α⁻¹ * (∫ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫ x, f x * g x ∂μ := by
  have hβ₀ : β ≠ 0 := beta_ne_zero_of_conj hα₁ hαβ
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [Real.zero_rpow (inv_ne_zero hα₀), Real.zero_rpow (inv_ne_zero hβ₀)]
  obtain ⟨hIg_pos, _⟩ :=
    ofReal_integral_eq_and_pos_of_ae_pos hμ (hg_pos.mono fun x hx ↦ Real.rpow_pos_of_pos hx β) hgβ
  exact integral_rpow_mul_integral_rpow_le_aux hμ hf_pos (hg_pos.mono fun _ h ↦ h.le)
    hα₀ hα₁ hαβ hfα hgβ hfg hIg_pos
    (hg_pos.mono fun x hx ↦ (ENNReal.ofReal_rpow_of_pos hx).symm)

/-- **Real-valued Bochner Reverse Hölder's inequality for `α < 0` and nonnegative `g`**: when
`α < 0` (so `0 < β < 1`), `0 <ᵐ[μ] f`, and `0 ≤ᵐ[μ] g`,
`(∫ x, f x ^ α ∂μ) ^ α⁻¹ * (∫ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫ x, f x * g x ∂μ`. -/
theorem integral_rpow_mul_integral_rpow_le_of_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {α β : ℝ} (hα_neg : α < 0) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hfα : Integrable (fun x ↦ f x ^ α) μ) (hgβ : Integrable (fun x ↦ g x ^ β) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ^ α ∂μ) ^ α⁻¹ * (∫ x, g x ^ β ∂μ) ^ β⁻¹ ≤ ∫ x, f x * g x ∂μ := by
  obtain ⟨hβ_pos, _⟩ := beta_pos_lt_one_of_neg hα_neg hαβ
  have hIfg_nn : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg_of_ae
    (by filter_upwards [hf_pos, hg_nn] with x hx hy; exact mul_nonneg hx.le hy)
  have hIg_nn : 0 ≤ ∫ x, g x ^ β ∂μ :=
    integral_nonneg_of_ae (hg_nn.mono fun x hx ↦ Real.rpow_nonneg hx β)
  rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
  · rw [← hIg0, Real.zero_rpow (inv_ne_zero hβ_pos.ne'), mul_zero]
    exact hIfg_nn
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [Real.zero_rpow (inv_ne_zero hα_neg.ne), Real.zero_rpow (inv_ne_zero hβ_pos.ne')]
  exact integral_rpow_mul_integral_rpow_le_aux hμ hf_pos hg_nn
    hα_neg.ne (hα_neg.trans zero_lt_one) hαβ hfα hgβ hfg hIg_pos
    (hg_nn.mono fun x hx ↦ (ENNReal.ofReal_rpow_of_nonneg hx hβ_pos.le).symm)

end EqualityAndBochner

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Equality witness for Reverse Hölder on `Fin 2`**: for `α = 1 / 2`, `β = -1`,
`f = ![1, 4]`, and `g = ![1, 1 / 2]` under counting measure, `f ^ (1 / 2) = g ^ (-1)` holds
pointwise and both sides of Reverse Hölder equal `3`. -/
theorem reverseHolder_eq_witness_fin2 :
    let f : Fin 2 → ℝ := ![1, 4]
    let g : Fin 2 → ℝ := ![1, 1 / 2]
    (∫ x, f x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ *
      (∫ x, g x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ = 3 ∧
      ∫ x, f x * g x ∂Measure.count = 3 := by
  intro f g
  have hL : (∫ x, f x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ *
      (∫ x, g x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ = 3 := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp [f, g, Real.rpow_neg_one]
    norm_num [← Real.sqrt_eq_rpow]
  have hR : ∫ x, f x * g x ∂Measure.count = 3 := by
    rw [integral_fintype Integrable.of_finite]
    simp [f, g]
    norm_num
  exact ⟨hL, hR⟩

/-- **Strict inequality witness for Reverse Hölder on `Fin 2`**: for `α = -1`, `β = 1 / 2`,
`f = ![1, 2]`, and `g = ![1, 4]` under counting measure,
`(∫ f ^ (-1)) ^ (-1) * (∫ g ^ (1 / 2)) ^ 2 = 6 < 9 = ∫ f * g`. -/
theorem reverseHolder_lt_witness_fin2 :
    let f : Fin 2 → ℝ := ![1, 2]
    let g : Fin 2 → ℝ := ![1, 4]
    (∫ x, f x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ *
      (∫ x, g x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ = 6 ∧
      ∫ x, f x * g x ∂Measure.count = 9 ∧
      (∫ x, f x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ *
        (∫ x, g x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ <
        ∫ x, f x * g x ∂Measure.count := by
  intro f g
  have hL : (∫ x, f x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ *
      (∫ x, g x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ = 6 := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp [f, g, Real.rpow_neg_one]
    norm_num [← Real.sqrt_eq_rpow]
  have hR : ∫ x, f x * g x ∂Measure.count = 9 := by
    rw [integral_fintype Integrable.of_finite]
    simp [f, g]
    norm_num
  exact ⟨hL, hR, by linarith⟩

/-- **Sharpness witness for the `0 <ᵐ g` guard in Bochner Reverse Hölder**: when `α = 1 / 2` and
`β = -1 < 0`, setting `f = ![4, 1]` and `g = ![0, 1]` on `(Fin 2, Measure.count)` gives
`(∫ f ^ (1 / 2)) ^ 2 * (∫ g ^ (-1)) ^ (-1) = 9 > 1 = ∫ f * g` under Lean's totalized
`Real.rpow 0 (-1) = 0`, whereas the `ℝ≥0∞` theorem evaluates `0 ^ (-1) = ∞` and yields `0 ≤ 1`. -/
theorem reverseHolder_real_zero_rpow_sharpness_witness :
    let f : Fin 2 → ℝ := ![4, 1]
    let g : Fin 2 → ℝ := ![0, 1]
    ∫ x, f x * g x ∂Measure.count <
      (∫ x, f x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ *
        (∫ x, g x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ := by
  intro f g
  have hL : (∫ x, f x ^ (1 / 2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ)⁻¹ *
      (∫ x, g x ^ (-1 : ℝ) ∂Measure.count) ^ (-1 : ℝ)⁻¹ = 9 := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp [f, g, Real.rpow_neg_one]
    norm_num [← Real.sqrt_eq_rpow]
  have hR : ∫ x, f x * g x ∂Measure.count = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [f, g]
  linarith

end Witnesses

end MeasureTheory
