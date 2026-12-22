/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Weighted Off-Diagonal Schur's Test

Weighted off-diagonal Schur's test for integral operators from $L^p(\nu)$ to $L^q(\mu)$ with
$1 < p \le q < \infty$ on $s$-finite measure spaces: given a nonnegative kernel $K(x, y)$, a
splitting $\delta_1, \delta_2 \ge 0$ with $\delta_1 + \delta_2 = 1$, and measurable weight functions
$h_1 \colon \beta \to [0, \infty]$ ($0 < h_1 < \infty$ $\nu$-a.e.) and $h_2 \colon \alpha \to
[0, \infty]$ satisfying
\[
  \int_\beta K(x, y)^{\delta_1 p'} h_1(y)^{p'}\,d\nu(y) \le C_1 h_2(x)^{p'}
  \quad (\mu\text{-a.e.}),
  \qquad
  \int_\alpha K(x, y)^{\delta_2 q} h_2(x)^q\,d\mu(x) \le C_2 h_1(y)^q
  \quad (\nu\text{-a.e.}),
\]
the integral operator $g \mapsto \bigl(x \mapsto \int_\beta K(x, y) g(y)\,d\nu(y)\bigr)$ satisfies
\[
  \|T_K g\|_{L^q(\mu)} \le C_1^{1 / p'}\,C_2^{1 / q}\,\|g\|_{L^p(\nu)}.
\]
The proof splits $K(x, y) g(y) = \bigl(K(x, y)^{\delta_1} h_1(y)\bigr) \cdot
\bigl(K(x, y)^{\delta_2} g(y) h_1(y)^{-1}\bigr)$ $\nu$-a.e., applies Hölder's inequality with
conjugate exponents $(p', p)$ on $\nu$, substitutes the row bound, and applies Minkowski's integral
inequality (`TauCeti.lintegral_Lp_lintegral_le`) with exponent $q / p \ge 1$ to exchange the outer
$L^{q / p}(\mu)$ and inner $L^1(\nu)$ norms before applying the column bound.

We provide both extended-real (`ℝ≥0∞`) formulations requiring no integrability side conditions and
real-valued Bochner-integral counterparts with explicit `Lᵖ` membership and a.e. fiberwise
integrability, together with concrete positive and negative witnesses on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.lintegral_rpow_lintegral_mul_le_weighted`: extended-real weighted off-diagonal
  Schur's test in `rpow`-lintegral form for real exponents `1 < p ≤ q`.
* `MeasureTheory.eLpNorm_lintegral_mul_le_weighted`: `eLpNorm` form for `p q : ℝ≥0∞` with
  `1 < p ≤ q < ∞`.
* `MeasureTheory.memLp_lintegral_mul_weighted`: `MemLp` conclusion when `C₁ < ∞` and `C₂ < ∞`.
* `MeasureTheory.ae_integrable_integral_mul_weighted`: fiberwise a.e. Bochner integrability for
  real-valued nonnegative kernels and real weights.
* `MeasureTheory.eLpNorm_integral_mul_le_weighted`, `MeasureTheory.memLp_integral_mul_weighted`:
  real-valued Bochner `L^p → L^q` norm bound and `MemLp` membership.
* `MeasureTheory.weightedSchur_indicator_unitIcc_witness`: concrete positive witness on
  `(ℝ, volume)` for `p = 2`, `q = 4`, `δ₁ = δ₂ = 1 / 2` with nonconstant weights and an explicit
  test function.
* `MeasureTheory.not_weightedSchur_const_one`: concrete negative/sharpness witness showing that
  the constant kernel `K = 1` with unit weights `h₁ = h₂ = 1` on `(ℝ, volume)` fails the weighted
  Schur hypotheses and is unbounded from `Lᵖ` to `L^q`.

## References

* Ling-Bing He, Jin-Cheng Jiang, Hung-Wen Kuo, Meng-Hao Liang, *The $L^p$ estimate for the gain
  term of the Boltzmann collision operator and its application*, arXiv:2404.05517 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function
open scoped ENNReal NNReal

namespace MeasureTheory

section ENNRealWeightedSchur

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- Pointwise kernel-splitting identity for positive finite `c : ℝ≥0∞`:
`a * b = (a ^ δ₁ * c) * (a ^ δ₂ * b * c⁻¹)` when `δ₁ + δ₂ = 1` and `0 ≤ δ₁, δ₂`. -/
private theorem kernel_split_eq {a b c : ℝ≥0∞} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ + δ₂ = 1) (hc0 : 0 < c) (hctop : c ≠ ∞) :
    a * b = (a ^ δ₁ * c) * (a ^ δ₂ * b * c⁻¹) := by
  have hc_mul : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0.ne' hctop
  have ha_mul : a ^ δ₁ * a ^ δ₂ = a := by
    rw [← ENNReal.rpow_add_of_nonneg δ₁ δ₂ hδ₁ hδ₂, hδ, ENNReal.rpow_one]
  calc a * b = (a ^ δ₁ * a ^ δ₂) * b * (c * c⁻¹) := by rw [ha_mul, hc_mul, mul_one]
    _ = (a ^ δ₁ * c) * (a ^ δ₂ * b * c⁻¹) := by ring

/-- Pointwise Hölder exponent simplification `(a ^ δ * c) ^ r = a ^ (δ * r) * c ^ r`. -/
private theorem mul_rpow_rpow_eq {a c : ℝ≥0∞} {δ r : ℝ} (hr : 0 ≤ r) :
    (a ^ δ * c) ^ r = a ^ (δ * r) * c ^ r := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul]

/-- **Weighted off-diagonal Schur's test** in extended reals (`ℝ≥0∞`): for `1 < p ≤ q < ∞` with
`p'` Hölder conjugate to `p`, `δ₁, δ₂ ≥ 0` with `δ₁ + δ₂ = 1`, weights `h₁ : β → ℝ≥0∞`
(`0 < h₁ y < ∞` `ν`-a.e.) and `h₂ : α → ℝ≥0∞` satisfying the weighted row and column bounds
`∫⁻ y, K x y ^ (δ₁ * p') * h₁ y ^ p' ∂ν ≤ C₁ * h₂ x ^ p'` (`μ`-a.e.) and
`∫⁻ x, K x y ^ (δ₂ * q) * h₂ x ^ q ∂μ ≤ C₂ * h₁ y ^ q` (`ν`-a.e.), every `g : β → ℝ≥0∞` satisfies
`(∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ) ^ (1 / q) ≤ C₁ ^ (1 / p') * C₂ ^ (1 / q) *
(∫⁻ y, g y ^ p ∂ν) ^ (1 / p)`. -/
theorem lintegral_rpow_lintegral_mul_le_weighted
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' q : ℝ} (hp : 1 < p) (hp_conj : p.HolderConjugate p') (hpq : p ≤ q)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ≥0∞} (hh₁ : AEMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y) (hh₁_top : ∀ᵐ y ∂ν, h₁ y ≠ ∞)
    {h₂ : α → ℝ≥0∞} (hh₂ : AEMeasurable h₂ μ)
    {C₁ C₂ : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, K x y ^ (δ₁ * p') * h₁ y ^ p' ∂ν ≤ C₁ * h₂ x ^ p')
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, K x y ^ (δ₂ * q) * h₂ x ^ q ∂μ ≤ C₂ * h₁ y ^ q)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      C₁ ^ (1 / p') * C₂ ^ (1 / q) * (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp'0 : 0 < p' := hp_conj.symm.pos
  have hq0 : 0 < q := hp0.trans_le hpq
  have hr : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hK_row : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ hx ↦
      (hK.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx.mono fun _ ↦ Eq.symm)
  -- Define `F x y = (K x y ^ δ₂ * h₂ x) ^ p * (g y * (h₁ y)⁻¹) ^ p` for Minkowski on `L^{q/p}`.
  set F : α → β → ℝ≥0∞ := fun x y ↦
    (K x y ^ δ₂ * h₂ x) ^ p * (g y * (h₁ y)⁻¹) ^ p
  have hF_meas : AEMeasurable (uncurry F) (μ.prod ν) :=
    (((hK.pow_const δ₂).mul hh₂.comp_fst).pow_const p).mul
      (((hg.mul hh₁.inv).pow_const p).comp_snd)
  -- Step 1: For a.e. `x`, apply Hölder `(p', p)` to split `K x y * g y` and insert `hrow`.
  have hpoint : ∀ᵐ x ∂μ, (∫⁻ y, K x y * g y ∂ν) ^ q ≤
      C₁ ^ (q / p') * (∫⁻ y, F x y ∂ν) ^ (q / p) := by
    filter_upwards [hrow, hK_row] with x hx_row hKx
    have hf_meas : AEMeasurable (fun y ↦ K x y ^ δ₁ * h₁ y) ν :=
      (hKx.pow_const δ₁).mul hh₁
    have hg_meas : AEMeasurable (fun y ↦ K x y ^ δ₂ * g y * (h₁ y)⁻¹) ν :=
      ((hKx.pow_const δ₂).mul hg).mul hh₁.inv
    have hsplit : (fun y ↦ K x y * g y) =ᵐ[ν]
        fun y ↦ (K x y ^ δ₁ * h₁ y) * (K x y ^ δ₂ * g y * (h₁ y)⁻¹) := by
      filter_upwards [hh₁_pos, hh₁_top] with y hy0 hytop
      exact kernel_split_eq hδ₁ hδ₂ hδ hy0 hytop
    have hHolder : ∫⁻ y, K x y * g y ∂ν ≤
        (∫⁻ y, (K x y ^ δ₁ * h₁ y) ^ p' ∂ν) ^ (1 / p') *
          (∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν) ^ (1 / p) := by
      rw [lintegral_congr_ae hsplit]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp_conj.symm hf_meas hg_meas
    have hfirst : (∫⁻ y, (K x y ^ δ₁ * h₁ y) ^ p' ∂ν) ^ (1 / p') ≤
        (C₁ * h₂ x ^ p') ^ (1 / p') := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      simpa only [mul_rpow_rpow_eq hp'0.le] using hx_row
    have hsecond : h₂ x * (∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν) ^ (1 / p) =
        (∫⁻ y, F x y ∂ν) ^ (1 / p) := by
      have hsub_meas : AEMeasurable (fun y ↦ (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p) ν :=
        hg_meas.pow_const p
      have hfactor : (∫⁻ y, F x y ∂ν) =
          h₂ x ^ p * ∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν := by
        rw [← lintegral_const_mul'' _ hsub_meas]
        refine lintegral_congr fun y ↦ ?_
        simp only [F, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        ring
      rw [hfactor, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hbound : ∫⁻ y, K x y * g y ∂ν ≤ C₁ ^ (1 / p') * (∫⁻ y, F x y ∂ν) ^ (1 / p) := by
      calc ∫⁻ y, K x y * g y ∂ν
          ≤ (∫⁻ y, (K x y ^ δ₁ * h₁ y) ^ p' ∂ν) ^ (1 / p') *
              (∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν) ^ (1 / p) := hHolder
        _ ≤ (C₁ * h₂ x ^ p') ^ (1 / p') *
              (∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν) ^ (1 / p) :=
            mul_le_mul_left hfirst _
        _ = C₁ ^ (1 / p') * h₂ x *
              (∫⁻ y, (K x y ^ δ₂ * g y * (h₁ y)⁻¹) ^ p ∂ν) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp'0.ne', ENNReal.rpow_one]
        _ = C₁ ^ (1 / p') * (∫⁻ y, F x y ∂ν) ^ (1 / p) := by rw [mul_assoc, hsecond]
    calc (∫⁻ y, K x y * g y ∂ν) ^ q
        ≤ (C₁ ^ (1 / p') * (∫⁻ y, F x y ∂ν) ^ (1 / p)) ^ q := ENNReal.rpow_le_rpow hbound hq0.le
      _ = C₁ ^ (q / p') * (∫⁻ y, F x y ∂ν) ^ (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_eq_div, one_div_mul_eq_div]
  -- Step 2: Integrate in `x`, pull out `C₁ ^ (q / p')`, and apply Minkowski's integral inequality.
  have hMink : (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ (q / p) ∂μ) ^ (1 / (q / p)) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν :=
    TauCeti.lintegral_Lp_lintegral_le hF_meas hr
  have hF_meas_outer : AEMeasurable (fun x ↦ (∫⁻ y, F x y ∂ν) ^ (q / p)) μ :=
    (hF_meas.lintegral_prod_right').pow_const (q / p)
  have hK_col : ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ K x y) μ := by
    have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
      hK.ae_eq_mk
    exact (Measure.ae_ae_of_ae_prod hswap).mono fun _ hy ↦
      (hK.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr (hy.mono fun _ ↦ Eq.symm)
  -- Step 3: Bound the inner `y`-integral using `hcol`.
  have hcol_bound : ∀ᵐ y ∂ν,
      (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ≤ C₂ ^ (p / q) * g y ^ p := by
    filter_upwards [hcol, hK_col, hh₁_pos, hh₁_top] with y hy_col hKy hy0 hytop
    have hsub_meas : AEMeasurable (fun x ↦ K x y ^ (δ₂ * q) * h₂ x ^ q) μ :=
      ((hKy.pow_const (δ₂ * q)).mul (hh₂.pow_const q))
    have hpow_int : ∫⁻ x, F x y ^ (q / p) ∂μ =
        (∫⁻ x, K x y ^ (δ₂ * q) * h₂ x ^ q ∂μ) * (g y * (h₁ y)⁻¹) ^ q := by
      rw [← lintegral_mul_const'' _ hsub_meas]
      refine lintegral_congr fun x ↦ ?_
      simp only [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ hp0.ne', mul_rpow_rpow_eq hq0.le]
    have hroot : ((∫⁻ x, K x y ^ (δ₂ * q) * h₂ x ^ q ∂μ) * (g y * (h₁ y)⁻¹) ^ q) ^ (p / q) ≤
        C₂ ^ (p / q) * g y ^ p := by
      calc ((∫⁻ x, K x y ^ (δ₂ * q) * h₂ x ^ q ∂μ) * (g y * (h₁ y)⁻¹) ^ q) ^ (p / q)
          ≤ ((C₂ * h₁ y ^ q) * (g y * (h₁ y)⁻¹) ^ q) ^ (p / q) := by gcongr
        _ = C₂ ^ (p / q) * (h₁ y ^ q * (g y * (h₁ y)⁻¹) ^ q) ^ (p / q) := by
            rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        _ = C₂ ^ (p / q) * ((h₁ y * (g y * (h₁ y)⁻¹)) ^ q) ^ (p / q) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        _ = C₂ ^ (p / q) * g y ^ p := by
            have hcancel : h₁ y * (g y * (h₁ y)⁻¹) = g y := by
              rw [mul_left_comm, ENNReal.mul_inv_cancel hy0.ne' hytop, mul_one]
            rw [hcancel, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
    simpa only [hpow_int, one_div_div] using hroot
  -- Combine Steps 1–3 and raise to the `1 / q` power.
  have houter_le : ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ ≤
      C₁ ^ (q / p') * (∫⁻ y, (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν) ^ (q / p) := by
    calc ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ
        ≤ ∫⁻ x, C₁ ^ (q / p') * (∫⁻ y, F x y ∂ν) ^ (q / p) ∂μ := lintegral_mono_ae hpoint
      _ = C₁ ^ (q / p') * ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ (q / p) ∂μ :=
          lintegral_const_mul'' _ hF_meas_outer
      _ ≤ C₁ ^ (q / p') * (∫⁻ y, (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν) ^ (q / p) := by
          gcongr
          calc ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ (q / p) ∂μ
              = ((∫⁻ x, (∫⁻ y, F x y ∂ν) ^ (q / p) ∂μ) ^ (1 / (q / p))) ^ (q / p) := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (div_pos hq0 hp0).ne', ENNReal.rpow_one]
            _ ≤ (∫⁻ y, (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν) ^ (q / p) :=
                ENNReal.rpow_le_rpow hMink (div_nonneg hq0.le hp0.le)
  have hfinal_int : ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ ≤
      C₁ ^ (q / p') * C₂ * (∫⁻ y, g y ^ p ∂ν) ^ (q / p) := by
    have hnu_le : ∫⁻ y, (∫⁻ x, F x y ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν ≤
        C₂ ^ (p / q) * ∫⁻ y, g y ^ p ∂ν :=
      (lintegral_mono_ae hcol_bound).trans_eq (lintegral_const_mul'' _ (hg.pow_const p))
    calc ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ
        ≤ C₁ ^ (q / p') * (C₂ ^ (p / q) * ∫⁻ y, g y ^ p ∂ν) ^ (q / p) :=
          houter_le.trans (by gcongr)
      _ = C₁ ^ (q / p') * C₂ * (∫⁻ y, g y ^ p ∂ν) ^ (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hq0.le hp0.le), ← ENNReal.rpow_mul,
            show (p / q) * (q / p) = 1 by field_simp, ENNReal.rpow_one, mul_assoc]
  calc (∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ q ∂μ) ^ (1 / q)
      ≤ (C₁ ^ (q / p') * C₂ * (∫⁻ y, g y ^ p ∂ν) ^ (q / p)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hfinal_int (by positivity)
    _ = C₁ ^ (1 / p') * C₂ ^ (1 / q) * (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show q / p' * (1 / q) = 1 / p' by field_simp,
          show q / p * (1 / q) = 1 / p by field_simp]

/-- **Weighted off-diagonal Schur's test** in `eLpNorm` form for `p q : ℝ≥0∞` with
`1 < p ≤ q < ∞` and `p'` Hölder conjugate to `p`. -/
theorem eLpNorm_lintegral_mul_le_weighted
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ≥0∞} (hh₁ : AEMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y) (hh₁_top : ∀ᵐ y ∂ν, h₁ y ≠ ∞)
    {h₂ : α → ℝ≥0∞} (hh₂ : AEMeasurable h₂ μ)
    {C₁ C₂ : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ,
      ∫⁻ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤ C₁ * h₂ x ^ p'.toReal)
    (hcol : ∀ᵐ y ∂ν,
      ∫⁻ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤ C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ ≤
      C₁ ^ (1 / p'.toReal) * C₂ ^ (1 / q.toReal) * eLpNorm g p ν := by
  have hp_top : p ≠ ∞ := (hpq.trans_lt hq_top.lt_top).ne
  have hp'top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp.trans_le hpq)).ne'
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp_conj : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'top
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, K x y * g y ∂ν) μ :=
    (hK.mul hg.comp_snd).lintegral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact lintegral_rpow_lintegral_mul_le_weighted hK hp_real hp_conj hpq_real hδ₁ hδ₂ hδ
    hh₁ hh₁_pos hh₁_top hh₂ hrow hcol hg

/-- **Weighted off-diagonal Schur's test** as `MemLp` membership when `C₁, C₂ : ℝ≥0` are finite. -/
theorem memLp_lintegral_mul_weighted
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ≥0∞} (hh₁ : AEMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y) (hh₁_top : ∀ᵐ y ∂ν, h₁ y ≠ ∞)
    {h₂ : α → ℝ≥0∞} (hh₂ : AEMeasurable h₂ μ)
    {C₁ C₂ : ℝ≥0}
    (hrow : ∀ᵐ x ∂μ,
      ∫⁻ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤ C₁ * h₂ x ^ p'.toReal)
    (hcol : ∀ᵐ y ∂ν,
      ∫⁻ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤ C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ≥0∞} (hg : MemLp g p ν) :
    MemLp (fun x ↦ ∫⁻ y, K x y * g y ∂ν) q μ := by
  have hp'top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp).ne
  have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p' p) hp'top
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (hp.trans_le hpq)).ne' hq_top
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans (hp.trans_le hpq))]
  exact (eLpNorm_lintegral_mul_le_weighted hK hp hpq hq_top hδ₁ hδ₂ hδ hh₁ hh₁_pos hh₁_top hh₂
    hrow hcol hg.aestronglyMeasurable.aemeasurable).trans_lt <|
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hp'_pos).le ENNReal.coe_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.2 hq_pos).le ENNReal.coe_ne_top))
      hg.eLpNorm_lt_top

end ENNRealWeightedSchur

section RealWeightedSchur

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- Convert a real-valued `ℝ`-integral slice bound
`∫ z, K ... ^ a * w z ^ r ∂ρ ≤ C * h ... ^ r` (with slice integrability) into the
corresponding `ℝ≥0∞`-valued `lintegral` bound. -/
private theorem ae_lintegral_ofReal_rpow_le {ι γ : Type*} [MeasurableSpace ι] [MeasurableSpace γ]
    {μ₀ : Measure ι} {ρ : Measure γ} {F : ι → γ → ℝ} {w : γ → ℝ} {h : ι → ℝ} {a r C : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hF_nn : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂ρ, 0 ≤ F x y)
    (hw_nn : ∀ᵐ y ∂ρ, 0 ≤ w y) (hh_nn : ∀ᵐ x ∂μ₀, 0 ≤ h x)
    (hint : ∀ᵐ x ∂μ₀, Integrable (fun y ↦ F x y ^ a * w y ^ r) ρ)
    (hle : ∀ᵐ x ∂μ₀, ∫ y, F x y ^ a * w y ^ r ∂ρ ≤ C * h x ^ r) :
    ∀ᵐ x ∂μ₀, ∫⁻ y, ENNReal.ofReal (F x y) ^ a * ENNReal.ofReal (w y) ^ r ∂ρ ≤
      ENNReal.ofReal C * ENNReal.ofReal (h x) ^ r := by
  filter_upwards [hF_nn, hh_nn, hint, hle] with x hxF hxh hxint hxle
  have hprod_nn : ∀ᵐ y ∂ρ, 0 ≤ F x y ^ a * w y ^ r := by
    filter_upwards [hxF, hw_nn] with y hyF hyw
    exact mul_nonneg (Real.rpow_nonneg hyF a) (Real.rpow_nonneg hyw r)
  have hlhs : ∫⁻ y, ENNReal.ofReal (F x y) ^ a * ENNReal.ofReal (w y) ^ r ∂ρ =
      ENNReal.ofReal (∫ y, F x y ^ a * w y ^ r ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hxint hprod_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [hxF, hw_nn] with y hyF hyw
    rw [ENNReal.ofReal_rpow_of_nonneg hyF ha, ENNReal.ofReal_rpow_of_nonneg hyw hr,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hyF a)]
  rw [hlhs, ENNReal.ofReal_rpow_of_nonneg hxh hr, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hxle

/-- Reduce the real-valued weighted Schur hypotheses on `K : α → β → ℝ` to the `ℝ≥0∞`
`eLpNorm` bound on `x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν`. -/
private theorem eLpNorm_lintegral_ofReal_mul_le_weighted
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2)
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ} (hh₁ : AEStronglyMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y)
    {h₂ : α → ℝ} (hh₂ : AEStronglyMeasurable h₂ μ) (hh₂_nn : ∀ᵐ x ∂μ, 0 ≤ h₂ x)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal) ν)
    (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤
      C₁ * h₂ x ^ p'.toReal)
    (hcol_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal) μ)
    (hcol : ∀ᵐ y ∂ν, ∫ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤
      C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν) q μ ≤
      ENNReal.ofReal C₁ ^ (1 / p'.toReal) * ENNReal.ofReal C₂ ^ (1 / q.toReal) *
        eLpNorm g p ν := by
  have hp'_nn : 0 ≤ p'.toReal := ENNReal.toReal_nonneg
  have hq_nn : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hK_row_nn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y := Measure.ae_ae_of_ae_prod hK_nn
  have hK_col_nn : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ K x y := by
    have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hK_nn
    exact Measure.ae_ae_of_ae_prod hswap
  have hh₁_nn : ∀ᵐ y ∂ν, 0 ≤ h₁ y := hh₁_pos.mono fun _ hy ↦ hy.le
  have hrow_enn : ∀ᵐ x ∂μ,
      ∫⁻ y, ENNReal.ofReal (K x y) ^ (δ₁ * p'.toReal) * ENNReal.ofReal (h₁ y) ^ p'.toReal ∂ν ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal (h₂ x) ^ p'.toReal :=
    ae_lintegral_ofReal_rpow_le (mul_nonneg hδ₁ hp'_nn) hp'_nn hC₁
      hK_row_nn hh₁_nn hh₂_nn hrow_int hrow
  have hcol_enn : ∀ᵐ y ∂ν,
      ∫⁻ x, ENNReal.ofReal (K x y) ^ (δ₂ * q.toReal) * ENNReal.ofReal (h₂ x) ^ q.toReal ∂μ ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal (h₁ y) ^ q.toReal :=
    ae_lintegral_ofReal_rpow_le (F := fun y x ↦ K x y) (mul_nonneg hδ₂ hq_nn) hq_nn hC₂
      hK_col_nn hh₂_nn hh₁_nn hcol_int hcol
  have hmain := eLpNorm_lintegral_mul_le_weighted (K := fun x y ↦ ENNReal.ofReal (K x y))
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hK).aemeasurable hp hpq hq_top
    hδ₁ hδ₂ hδ (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hh₁).aemeasurable
    (hh₁_pos.mono fun _ hy ↦ ENNReal.ofReal_pos.2 hy) (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hh₂).aemeasurable
    hrow_enn hcol_enn hg.eNorm
  simpa only [eLpNorm_eNorm _ hg] using hmain

/-- **Weighted off-diagonal Schur's test** (real-valued fiberwise integrability): under the real
weighted Schur hypotheses with `C₁, C₂ ≥ 0` and `g ∈ Lᵖ(ν)`, the integrand `y ↦ K x y * g y` is
`ν`-integrable for `μ`-almost every `x`. -/
theorem ae_integrable_integral_mul_weighted
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2)
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ} (hh₁ : AEStronglyMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y)
    {h₂ : α → ℝ} (hh₂ : AEStronglyMeasurable h₂ μ) (hh₂_nn : ∀ᵐ x ∂μ, 0 ≤ h₂ x)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal) ν)
    (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤
      C₁ * h₂ x ^ p'.toReal)
    (hcol_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal) μ)
    (hcol : ∀ᵐ y ∂ν, ∫ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤
      C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ} (hg : MemLp g p ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * g y) ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp.trans_le hpq)).ne'
  have hbound := eLpNorm_lintegral_ofReal_mul_le_weighted hK hK_nn hp hpq hq_top hδ₁ hδ₂ hδ
    hh₁ hh₁_pos hh₂ hh₂_nn hC₁ hC₂ hrow_int hrow hcol_int hcol hg.aestronglyMeasurable
  have hmem_dom : MemLp (fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν) q μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hq0]
    exact hbound.trans_lt <| ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      hg.eLpNorm_lt_top
  have hprod_meas : AEStronglyMeasurable (uncurry fun x y ↦ K x y * g y) (μ.prod ν) :=
    hK.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  filter_upwards [MemLp.ae_enorm_lt_top hmem_dom hq0, hprod_meas.prodMk_left,
    Measure.ae_ae_of_ae_prod hK_nn] with x hx_fin hx_meas hx_nn
  refine ⟨hx_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ y, ‖K x y * g y‖ₑ ∂ν = ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν := by
    refine lintegral_congr_ae (hx_nn.mono fun y hy ↦ ?_)
    dsimp only
    rw [eNorm_mul, Real.eNorm_of_nonneg hy]
  rw [heq]
  simpa only [eNorm_eq_self] using hx_fin

/-- **Weighted off-diagonal Schur's test** (real-valued Bochner `eLpNorm` bound): for a
nonnegative kernel `K : α → β → ℝ` satisfying the weighted row and column integral bounds with
constants `C₁, C₂ ≥ 0`, every a.e. strongly measurable `g : β → ℝ` obeys
`eLpNorm (fun x ↦ ∫ y, K x y * g y ∂ν) q μ ≤ ENNReal.ofReal (C₁ ^ (1 / p'.toReal) *
C₂ ^ (1 / q.toReal)) * eLpNorm g p ν`. -/
theorem eLpNorm_integral_mul_le_weighted
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2)
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ} (hh₁ : AEStronglyMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y)
    {h₂ : α → ℝ} (hh₂ : AEStronglyMeasurable h₂ μ) (hh₂_nn : ∀ᵐ x ∂μ, 0 ≤ h₂ x)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal) ν)
    (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤
      C₁ * h₂ x ^ p'.toReal)
    (hcol_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal) μ)
    (hcol : ∀ᵐ y ∂ν, ∫ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤
      C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ ∫ y, K x y * g y ∂ν) q μ ≤
      ENNReal.ofReal (C₁ ^ (1 / p'.toReal) * C₂ ^ (1 / q.toReal)) * eLpNorm g p ν := by
  have hbound := eLpNorm_lintegral_ofReal_mul_le_weighted hK hK_nn hp hpq hq_top hδ₁ hδ₂ hδ
    hh₁ hh₁_pos hh₂ hh₂_nn hC₁ hC₂ hrow_int hrow hcol_int hcol hg
  have hprod_meas : AEStronglyMeasurable (uncurry fun x y ↦ K x y * g y) (μ.prod ν) :=
    hK.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmono : eLpNorm (fun x ↦ ∫ y, K x y * g y ∂ν) q μ ≤
      eLpNorm (fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) * ‖g y‖ₑ ∂ν) q μ := by
    refine eLpNorm_mono_eNorm_ae hprod_meas.integral_prod_right' ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hK_nn] with x hx_nn
    rw [eNorm_eq_self]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
    exact hx_nn.mono fun y hy ↦ by dsimp only; rw [eNorm_mul, Real.eNorm_of_nonneg hy]
  refine hmono.trans (hbound.trans_eq ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC₁ _),
    ENNReal.ofReal_rpow_of_nonneg hC₁ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hC₂ (by positivity)]

/-- **Weighted off-diagonal Schur's test** (real-valued Bochner `MemLp` conclusion): under the
real weighted Schur hypotheses, the Bochner integral operator maps `Lᵖ(ν)` into `L^q(μ)`. -/
theorem memLp_integral_mul_weighted
    {K : α → β → ℝ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hK_nn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ K p.1 p.2)
    {p p' q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate p'] (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ = 1)
    {h₁ : β → ℝ} (hh₁ : AEStronglyMeasurable h₁ ν)
    (hh₁_pos : ∀ᵐ y ∂ν, 0 < h₁ y)
    {h₂ : α → ℝ} (hh₂ : AEStronglyMeasurable h₂ μ) (hh₂_nn : ∀ᵐ x ∂μ, 0 ≤ h₂ x)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal) ν)
    (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ^ (δ₁ * p'.toReal) * h₁ y ^ p'.toReal ∂ν ≤
      C₁ * h₂ x ^ p'.toReal)
    (hcol_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal) μ)
    (hcol : ∀ᵐ y ∂ν, ∫ x, K x y ^ (δ₂ * q.toReal) * h₂ x ^ q.toReal ∂μ ≤
      C₂ * h₁ y ^ q.toReal)
    {g : β → ℝ} (hg : MemLp g p ν) :
    MemLp (fun x ↦ ∫ y, K x y * g y ∂ν) q μ := by
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans (hp.trans_le hpq))]
  exact (eLpNorm_integral_mul_le_weighted hK hK_nn hp hpq hq_top hδ₁ hδ₂ hδ hh₁ hh₁_pos hh₂
    hh₂_nn hC₁ hC₂ hrow_int hrow hcol_int hcol hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

end RealWeightedSchur

section Witnesses

private theorem lintegral_indicator_unitIcc_const (c : ℝ≥0∞) :
    ∫⁻ y : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ c) y ∂volume = c := by
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

/-- Positive `[Nontrivial]` witness: on `(ℝ, volume)` with `p = 2`, `p' = 2`, `q = 4`, and
`δ₁ = δ₂ = 1 / 2`, the rank-one indicator kernel `K x y = 1_{[0, 1]}(x) * 1_{[0, 1]}(y)` with
nonconstant weights `h₁ y = 1 + 1_{[0, 1]}(y)` and `h₂ x = 2` satisfies all weighted off-diagonal
Schur hypotheses with `C₁ = 1`, `C₂ = 16`, yielding an explicit `L² → L⁴` bound on
`g y = 1_{[0, 1]}(y)`. -/
theorem weightedSchur_indicator_unitIcc_witness :
    let μ : Measure ℝ := volume
    let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y
    let h₁ : ℝ → ℝ≥0∞ := fun y ↦ 1 + (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y
    let h₂ : ℝ → ℝ≥0∞ := fun _ ↦ 2
    let g : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
    AEMeasurable (uncurry K) (μ.prod μ) ∧
      (∀ᵐ y ∂μ, 0 < h₁ y) ∧ (∀ᵐ y ∂μ, h₁ y ≠ ∞) ∧
      (∀ᵐ x ∂μ, ∫⁻ y, K x y ^ ((1 / 2 : ℝ) * 2) * h₁ y ^ (2 : ℝ) ∂μ ≤ 1 * h₂ x ^ (2 : ℝ)) ∧
      (∀ᵐ y ∂μ, ∫⁻ x, K x y ^ ((1 / 2 : ℝ) * 4) * h₂ x ^ (4 : ℝ) ∂μ ≤ 16 * h₁ y ^ (4 : ℝ)) ∧
      eLpNorm (fun x ↦ ∫⁻ y, K x y * g y ∂μ) 4 μ ≤
        (1 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (16 : ℝ≥0∞) ^ (1 / (4 : ℝ)) * eLpNorm g 2 μ := by
  intro μ K h₁ h₂ g
  have h1_meas : Measurable ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Icc
  have hK_meas : AEMeasurable (uncurry K) (μ.prod μ) :=
    ((h1_meas.comp measurable_fst).mul (h1_meas.comp measurable_snd)).aemeasurable
  have hh₁_meas : AEMeasurable h₁ μ := (measurable_const.add h1_meas).aemeasurable
  have hh₁_pos : ∀ᵐ y ∂μ, 0 < h₁ y := .of_forall fun y ↦ by
    dsimp only [h₁]
    exact zero_lt_one.trans_le le_self_add
  have hh₁_top : ∀ᵐ y ∂μ, h₁ y ≠ ∞ := .of_forall fun y ↦ by
    dsimp only [h₁]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
  have hh₂_meas : AEMeasurable h₂ μ := aemeasurable_const
  have hrow : ∀ᵐ x ∂μ,
      ∫⁻ y, K x y ^ ((1 / 2 : ℝ) * 2) * h₁ y ^ (2 : ℝ) ∂μ ≤ 1 * h₂ x ^ (2 : ℝ) := by
    refine .of_forall fun x ↦ ?_
    rw [show ((1 / 2 : ℝ) * 2) = 1 by norm_num, one_mul]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hintegrand : (fun y ↦ K x y ^ (1 : ℝ) * h₁ y ^ (2 : ℝ)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (4 : ℝ≥0∞)) := by
        ext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
        · simp [K, h₁, hx, hy]; norm_num
        · simp [K, hx, hy]
      rw [hintegrand, lintegral_indicator_unitIcc_const]
      simp [h₂]; norm_num
    · have hintegrand : (fun y ↦ K x y ^ (1 : ℝ) * h₁ y ^ (2 : ℝ)) = fun _ ↦ 0 := by
        ext y; simp [K, hx]
      rw [hintegrand, lintegral_zero]
      exact zero_le
  have hcol : ∀ᵐ y ∂μ,
      ∫⁻ x, K x y ^ ((1 / 2 : ℝ) * 4) * h₂ x ^ (4 : ℝ) ∂μ ≤ 16 * h₁ y ^ (4 : ℝ) := by
    refine .of_forall fun y ↦ ?_
    rw [show ((1 / 2 : ℝ) * 4) = 2 by norm_num]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · have hintegrand : (fun x ↦ K x y ^ (2 : ℝ) * h₂ x ^ (4 : ℝ)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (16 : ℝ≥0∞)) := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [K, h₂, hx, hy]; norm_num
        · simp [K, hx, hy]
      rw [hintegrand, lintegral_indicator_unitIcc_const]
      have h1le : (1 : ℝ≥0∞) ≤ h₁ y := le_self_add
      have hpow : (1 : ℝ≥0∞) ≤ h₁ y ^ (4 : ℝ) := by
        simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow h1le (by norm_num)
      calc (16 : ℝ≥0∞) = 16 * 1 := (mul_one _).symm
        _ ≤ 16 * h₁ y ^ (4 : ℝ) := mul_le_mul_right hpow 16
    · have hintegrand : (fun x ↦ K x y ^ (2 : ℝ) * h₂ x ^ (4 : ℝ)) = fun _ ↦ 0 := by
        ext x; simp [K, hy]
      rw [hintegrand, lintegral_zero]
      exact zero_le
  have hbound := eLpNorm_lintegral_mul_le_weighted hK_meas (p := 2) (p' := 2) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) hh₁_meas hh₁_pos hh₁_top hh₂_meas (C₁ := 1) (C₂ := 16)
    (by simpa only [ENNReal.toReal_ofNat] using hrow)
    (by simpa only [ENNReal.toReal_ofNat] using hcol) h1_meas.aemeasurable
  refine ⟨hK_meas, hh₁_pos, hh₁_top, hrow, hcol, ?_⟩
  simpa only [ENNReal.toReal_ofNat] using hbound

/-- Negative/sharpness `[Nontrivial]` witness: on `(ℝ, volume)` with `1 < p ≤ q < ∞`, the
constant kernel `K = 1` with unit weights `h₁ = h₂ = 1` fails the weighted Schur row bound
for any finite constant `C₁ < ∞`, and the induced operator on `g = 1_{[0, 1]}` is unbounded:
`eLpNorm (fun x ↦ ∫⁻ y, 1 * g y ∂volume) q volume = ∞` while `eLpNorm g p volume = 1`. -/
theorem not_weightedSchur_const_one {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    (C : ℝ≥0) :
    let μ : Measure ℝ := volume
    let g : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))
    ¬ (∀ᵐ _x ∂μ, ∫⁻ _y, (1 : ℝ≥0∞) ∂μ ≤ C) ∧
      ¬ (eLpNorm (fun _x ↦ ∫⁻ y, (1 : ℝ≥0∞) * g y ∂μ) q μ ≤ C * eLpNorm g p μ) := by
  intro μ g
  have hrow_fail : ¬ (∀ᵐ _x ∂μ, ∫⁻ _y, (1 : ℝ≥0∞) ∂μ ≤ C) := by
    intro h
    obtain ⟨_, hx⟩ := h.exists
    rw [lintegral_one, Real.volume_univ] at hx
    exact (not_le_of_gt (ENNReal.coe_lt_top (r := C))) hx
  have h1_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp.trans_le hpq)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_top : p ≠ ∞ := (hpq.trans_lt hq_top.lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hL : eLpNorm (fun _x : ℝ ↦ ∫⁻ y, (1 : ℝ≥0∞) * g y ∂μ) q μ = ∞ := by
    have hconst : (fun _x : ℝ ↦ ∫⁻ y, (1 : ℝ≥0∞) * g y ∂μ) = fun _ ↦ (1 : ℝ≥0∞) := by
      ext _x
      simp only [one_mul]
      exact lintegral_indicator_unitIcc_const 1
    rw [hconst, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top aestronglyMeasurable_const]
    simp [hq_pos]
  have hR : eLpNorm g p μ = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top h1_meas.aestronglyMeasurable]
    have hpow : (fun y ↦ ‖g y‖ₑ ^ p.toReal) = g := by
      ext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hy, hp_pos]
    rw [hpow, lintegral_indicator_unitIcc_const 1, ENNReal.one_rpow]
  refine ⟨hrow_fail, fun hle ↦ ?_⟩
  rw [hL, hR, mul_one] at hle
  exact (not_le_of_gt (ENNReal.coe_lt_top (r := C))) hle

end Witnesses

end MeasureTheory
