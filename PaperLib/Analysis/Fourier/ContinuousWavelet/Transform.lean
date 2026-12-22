/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Child Wavelets, Continuous Wavelet Transform, and Extremality

This module develops the one-dimensional continuous wavelet transform (CWT) on `ℝ`:

- Dilated and translated child wavelets `Real.childWavelet ψ a b x := (√a)⁻¹ * ψ ((x - b) / a)`
  and the continuous wavelet transform
  `Real.continuousWaveletTransform ψ f a b := ∫ x, f x * childWavelet ψ a b x`, together with
  basic linearity identities.
- $L^2$-norm invariance (`Real.eLpNorm_childWavelet`, `Real.memLp_childWavelet`,
  `Real.integrable_childWavelet_sq`, `Real.integral_childWavelet_sq`) and $L^1$-norm scaling
  (`Real.integral_abs_childWavelet`) for positive scales `a > 0`.
- The Cauchy–Schwarz inequality (`Real.sq_continuousWaveletTransform_le`,
  `Real.abs_continuousWaveletTransform_le`) derived from
  `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`.
- Global extremality for scaled child wavelets `c * childWavelet ψ a₀ b₀`
  (`Real.continuousWaveletTransform_childWavelet_eq`, `Real.isMaxOn_continuousWaveletTransform`,
  `Real.isMinOn_continuousWaveletTransform`) and uniqueness of the extremum when `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`
  has unit $L^2$-norm and `c ≠ 0`
  (`Real.eq_of_abs_continuousWaveletTransform_childWavelet_eq`,
  `Real.eq_of_continuousWaveletTransform_childWavelet_eq`).

## Main declarations

* `Real.childWavelet`, `Real.childWavelet_def`, `Real.childWavelet_apply`,
  `Real.childWavelet_one_zero`.
* `Real.continuousWaveletTransform`, `Real.continuousWaveletTransform_def`,
  `Real.continuousWaveletTransform_apply`, `Real.continuousWaveletTransform_smul`,
  `Real.continuousWaveletTransform_neg`, `Real.continuousWaveletTransform_add`,
  `Real.continuousWaveletTransform_sub`, `Real.continuousWaveletTransform_add_of_memLp`,
  `Real.continuousWaveletTransform_sub_of_memLp`.
* `Real.eLpNorm_childWavelet`, `Real.memLp_childWavelet`, `Real.integrable_childWavelet_sq`,
  `Real.integral_childWavelet_sq`, `Real.integrable_mul_childWavelet`,
  `Real.integral_abs_childWavelet`.
* `Real.sq_continuousWaveletTransform_le`, `Real.abs_continuousWaveletTransform_le`.
* `Real.continuousWaveletTransform_childWavelet_eq`, `Real.isMaxOn_continuousWaveletTransform`,
  `Real.isMinOn_continuousWaveletTransform`.
* `Real.eq_of_abs_continuousWaveletTransform_childWavelet_eq`,
  `Real.eq_of_continuousWaveletTransform_childWavelet_eq`,
  `Real.continuousWaveletTransform_childWavelet_lt_of_ne`,
  `Real.lt_continuousWaveletTransform_childWavelet_of_ne`.

## References

* Grzegorz Rzadkowski, *Approximation of the Gompertz function with a multilogistic function*,
  arXiv:2405.12984 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Real

/-! ### 1. Child Wavelets and Continuous Wavelet Transform -/

/-- The dilated and translated child wavelet `ψ^{a,b}(x) = a^{-1/2} ψ((x - b) / a)` associated
with a mother function `ψ : ℝ → ℝ`, scale `a : ℝ`, and translation `b : ℝ`. -/
@[expose] noncomputable def childWavelet (ψ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (Real.sqrt a)⁻¹ * ψ ((x - b) / a)

/-- Definitional unfolding of `Real.childWavelet`. -/
theorem childWavelet_def (ψ : ℝ → ℝ) :
    childWavelet ψ = fun a b x ↦ (Real.sqrt a)⁻¹ * ψ ((x - b) / a) :=
  rfl

/-- Pointwise evaluation formula for `Real.childWavelet`. -/
@[simp, grind =]
theorem childWavelet_apply (ψ : ℝ → ℝ) (a b x : ℝ) :
    childWavelet ψ a b x = (Real.sqrt a)⁻¹ * ψ ((x - b) / a) :=
  rfl

/-- At unit scale `a = 1` and zero shift `b = 0`, the child wavelet agrees with `ψ`. -/
theorem childWavelet_one_zero (ψ : ℝ → ℝ) : childWavelet ψ 1 0 = ψ := by
  ext x
  simp

/-- The continuous wavelet transform `(T^{\mathrm{wav}} f)(a, b) = ∫ x, f x * ψ^{a,b}(x)` of a
function `f : ℝ → ℝ` with respect to mother wavelet `ψ : ℝ → ℝ` at scale `a` and shift `b`. -/
@[expose] noncomputable def continuousWaveletTransform (ψ f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x : ℝ, f x * childWavelet ψ a b x

/-- Definitional unfolding of `Real.continuousWaveletTransform`. -/
theorem continuousWaveletTransform_def (ψ f : ℝ → ℝ) :
    continuousWaveletTransform ψ f = fun a b ↦ ∫ x : ℝ, f x * childWavelet ψ a b x :=
  rfl

/-- Evaluation formula for `Real.continuousWaveletTransform`. -/
@[simp, grind =]
theorem continuousWaveletTransform_apply (ψ f : ℝ → ℝ) (a b : ℝ) :
    continuousWaveletTransform ψ f a b = ∫ x : ℝ, f x * childWavelet ψ a b x :=
  rfl

/-- Homogeneity of `Real.continuousWaveletTransform` under scalar multiplication of the input
function. -/
theorem continuousWaveletTransform_smul (ψ f : ℝ → ℝ) (c a b : ℝ) :
    continuousWaveletTransform ψ (c • f) a b = c * continuousWaveletTransform ψ f a b := by
  simp only [continuousWaveletTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c (fun x ↦ f x * childWavelet ψ a b x)

/-- Negation invariance of `Real.continuousWaveletTransform`. -/
theorem continuousWaveletTransform_neg (ψ f : ℝ → ℝ) (a b : ℝ) :
    continuousWaveletTransform ψ (-f) a b = -continuousWaveletTransform ψ f a b := by
  simp only [continuousWaveletTransform_apply, Pi.neg_apply, neg_mul]
  exact integral_neg (fun x ↦ f x * childWavelet ψ a b x)

/-- Additivity of `Real.continuousWaveletTransform` when both product integrands are integrable. -/
theorem continuousWaveletTransform_add {ψ f g : ℝ → ℝ} {a b : ℝ}
    (hf : Integrable (fun x ↦ f x * childWavelet ψ a b x))
    (hg : Integrable (fun x ↦ g x * childWavelet ψ a b x)) :
    continuousWaveletTransform ψ (f + g) a b =
      continuousWaveletTransform ψ f a b + continuousWaveletTransform ψ g a b := by
  simp only [continuousWaveletTransform_apply, Pi.add_apply, add_mul]
  exact integral_add hf hg

/-- Subtraction linearity for `Real.continuousWaveletTransform` when both product integrands are
integrable. -/
theorem continuousWaveletTransform_sub {ψ f g : ℝ → ℝ} {a b : ℝ}
    (hf : Integrable (fun x ↦ f x * childWavelet ψ a b x))
    (hg : Integrable (fun x ↦ g x * childWavelet ψ a b x)) :
    continuousWaveletTransform ψ (f - g) a b =
      continuousWaveletTransform ψ f a b - continuousWaveletTransform ψ g a b := by
  simp only [continuousWaveletTransform_apply, Pi.sub_apply, sub_mul]
  exact integral_sub hf hg

/-! ### 2. $L^2$-Norm Invariance and $L^1$ Scaling -/

/-- The `L²` seminorm of `Real.childWavelet ψ a b` equals that of `ψ` for any `a > 0` and
`b : ℝ`. -/
theorem eLpNorm_childWavelet (ψ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eLpNorm (childWavelet ψ a b) 2 volume = eLpNorm ψ 2 volume := by
  have hfn : childWavelet ψ a b =
      (Real.sqrt a)⁻¹ • ((fun y : ℝ ↦ ψ (a⁻¹ • y)) ∘ Homeomorph.addRight (-b)) := by
    ext x
    simp [childWavelet_apply, Homeomorph.addRight, sub_eq_add_neg, div_eq_inv_mul]
  rw [hfn, eLpNorm_const_smul]
  have htrans :
      eLpNorm ((fun y : ℝ ↦ ψ (a⁻¹ • y)) ∘ Homeomorph.addRight (-b)) 2 volume =
        eLpNorm (fun y : ℝ ↦ ψ (a⁻¹ • y)) 2 volume := by
    rw [(Homeomorph.addRight (-b)).isClosedEmbedding.measurableEmbedding.eLpNorm_map_measure
      |>.symm]
    congr 1
    exact (measurePreserving_add_right (volume : Measure ℝ) (-b)).map_eq
  rw [htrans, Measure.eLpNorm_comp_inv_smul volume ψ ha.ne' 2]
  simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, abs_of_pos ha,
    ← Real.sqrt_eq_rpow, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a)),
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg a)),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', ENNReal.ofReal_one, one_mul]

/-- A child wavelet of an `L²(ℝ)` mother function at positive scale `a > 0` belongs to `L²(ℝ)`. -/
theorem memLp_childWavelet {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MemLp (childWavelet ψ a b) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_childWavelet ψ ha b]
  exact hψ.eLpNorm_lt_top

/-- The square of a child wavelet of an `L²(ℝ)` function at scale `a > 0` is integrable. -/
theorem integrable_childWavelet_sq {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    Integrable (fun x : ℝ ↦ childWavelet ψ a b x ^ 2) :=
  (memLp_childWavelet hψ ha b).integrable_sq

private lemma integral_sq_eq_eLpNorm_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ∫ x : ℝ, f x ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  have hae : (fun x : ℝ ↦ f x ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ inner ℝ (hf.toLp f x) (hf.toLp f x) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, ← L2.inner_def, real_inner_self_eq_norm_sq,
    Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]

/-- $L^2$-norm invariance: for `ψ ∈ L²(ℝ)`, `a > 0`, and `b : ℝ`,
`∫ x, childWavelet ψ a b x ^ 2 = ∫ x, ψ x ^ 2`. -/
theorem integral_childWavelet_sq {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    ∫ x : ℝ, childWavelet ψ a b x ^ 2 = ∫ x : ℝ, ψ x ^ 2 := by
  rw [integral_sq_eq_eLpNorm_sq (memLp_childWavelet hψ ha b), integral_sq_eq_eLpNorm_sq hψ,
    eLpNorm_childWavelet ψ ha b]

/-- The product `f * childWavelet ψ a b` is integrable whenever `f, ψ ∈ L²(ℝ)` and `a > 0`. -/
theorem integrable_mul_childWavelet {ψ f : ℝ → ℝ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ ↦ f x * childWavelet ψ a b x) :=
  hf.integrable_mul (memLp_childWavelet hψ ha b)

/-- Additivity of `Real.continuousWaveletTransform` for `L²(ℝ)` inputs at positive scale. -/
theorem continuousWaveletTransform_add_of_memLp {ψ f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    continuousWaveletTransform ψ (f + g) a b =
      continuousWaveletTransform ψ f a b + continuousWaveletTransform ψ g a b :=
  continuousWaveletTransform_add (integrable_mul_childWavelet hf hψ ha b)
    (integrable_mul_childWavelet hg hψ ha b)

/-- Subtraction linearity for `Real.continuousWaveletTransform` on `L²(ℝ)` inputs at positive
scale. -/
theorem continuousWaveletTransform_sub_of_memLp {ψ f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    continuousWaveletTransform ψ (f - g) a b =
      continuousWaveletTransform ψ f a b - continuousWaveletTransform ψ g a b :=
  continuousWaveletTransform_sub (integrable_mul_childWavelet hf hψ ha b)
    (integrable_mul_childWavelet hg hψ ha b)

/-- $L^1$-norm scaling of child wavelets: for any `ψ : ℝ → ℝ`, `a > 0`, and `b : ℝ`,
`∫ x, |childWavelet ψ a b x| = √a * ∫ x, |ψ x|`. -/
theorem integral_abs_childWavelet (ψ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, |childWavelet ψ a b x| = Real.sqrt a * ∫ x : ℝ, |ψ x| := by
  have habs : ∀ x : ℝ, |childWavelet ψ a b x| = (Real.sqrt a)⁻¹ * |ψ ((x - b) / a)| := by
    intro x
    rw [childWavelet_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a))]
  simp_rw [habs, integral_const_mul]
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ |ψ (y / a)|) b,
    Measure.integral_comp_div (fun y : ℝ ↦ |ψ y|) a, abs_of_pos ha, smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    (Real.sqrt a)⁻¹ * a = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by
      rw [Real.mul_self_sqrt ha.le]
    _ = Real.sqrt a := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

/-! ### 3. Cauchy–Schwarz Inequality -/

/-- Squared Cauchy–Schwarz bound for the continuous wavelet transform: for `f, ψ ∈ L²(ℝ)` and
`a > 0`, `(T^{\mathrm{wav}} f)(a, b)^2 ≤ (∫ x, f x ^ 2) * (∫ x, ψ x ^ 2)`. -/
theorem sq_continuousWaveletTransform_le {ψ f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    continuousWaveletTransform ψ f a b ^ 2 ≤ (∫ x : ℝ, f x ^ 2) * (∫ x : ℝ, ψ x ^ 2) := by
  rw [continuousWaveletTransform_apply]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf (memLp_childWavelet hψ ha b)
  rwa [integral_childWavelet_sq hψ ha b] at hcs

/-- Cauchy–Schwarz bound for the continuous wavelet transform: for `f, ψ ∈ L²(ℝ)` and `a > 0`,
`|(T^{\mathrm{wav}} f)(a, b)| ≤ √(∫ x, f x ^ 2) * √(∫ x, ψ x ^ 2)`. -/
theorem abs_continuousWaveletTransform_le {ψ f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    |continuousWaveletTransform ψ f a b| ≤
      Real.sqrt (∫ x : ℝ, f x ^ 2) * Real.sqrt (∫ x : ℝ, ψ x ^ 2) := by
  have hsq := Real.sqrt_le_sqrt (sq_continuousWaveletTransform_le hf hψ ha b)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg (f x))] at hsq

/-! ### 4. Extremality and Uniqueness for Scaled Child Wavelets -/

/-- Exact value of the continuous wavelet transform of a scaled child wavelet `c * ψ^{a₀,b₀}` at
its own scale `a₀ > 0` and shift `b₀` when `ψ ∈ L²(ℝ)` has unit $L^2$-norm. -/
theorem continuousWaveletTransform_childWavelet_eq {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume)
    (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1) {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ c : ℝ) :
    continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a₀ b₀ = c := by
  rw [continuousWaveletTransform_apply]
  have hfn : ∀ x : ℝ, (c * childWavelet ψ a₀ b₀ x) * childWavelet ψ a₀ b₀ x =
      c * childWavelet ψ a₀ b₀ x ^ 2 := fun x ↦ by ring
  simp_rw [hfn, integral_const_mul, integral_childWavelet_sq hψ ha₀ b₀, hnorm, mul_one]

private lemma abs_continuousWaveletTransform_scaled_childWavelet_le {ψ : ℝ → ℝ}
    (hψ : MemLp ψ 2 volume) (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1) {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ c : ℝ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    |continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b| ≤ |c| := by
  have hf : MemLp (fun x ↦ c * childWavelet ψ a₀ b₀ x) 2 volume :=
    (memLp_childWavelet hψ ha₀ b₀).const_mul c
  have hbound := abs_continuousWaveletTransform_le hf hψ ha b
  have hnorm_f : ∫ x : ℝ, (c * childWavelet ψ a₀ b₀ x) ^ 2 = c ^ 2 := by
    have hsq : ∀ x : ℝ, (c * childWavelet ψ a₀ b₀ x) ^ 2 = c ^ 2 * childWavelet ψ a₀ b₀ x ^ 2 :=
      fun x ↦ by ring
    simp_rw [hsq, integral_const_mul, integral_childWavelet_sq hψ ha₀ b₀, hnorm, mul_one]
  rwa [hnorm_f, hnorm, Real.sqrt_one, mul_one, Real.sqrt_sq_eq_abs] at hbound

/-- When `c ≥ 0`, the continuous wavelet transform of `c * childWavelet ψ a₀ b₀` attains its
global maximum over `(0, ∞) × ℝ` at `(a₀, b₀)`. -/
theorem isMaxOn_continuousWaveletTransform {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume)
    (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1) {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsMaxOn
      (fun p : ℝ × ℝ ↦ continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) (a₀, b₀) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  dsimp only
  rw [continuousWaveletTransform_childWavelet_eq hψ hnorm ha₀ b₀ c]
  have hle := abs_continuousWaveletTransform_scaled_childWavelet_le hψ hnorm ha₀ b₀ c hp1 p.2
  rw [abs_of_nonneg hc] at hle
  exact (le_abs_self _).trans hle

/-- When `c ≤ 0`, the continuous wavelet transform of `c * childWavelet ψ a₀ b₀` attains its
global minimum over `(0, ∞) × ℝ` at `(a₀, b₀)`. -/
theorem isMinOn_continuousWaveletTransform {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume)
    (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1) {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : c ≤ 0) :
    IsMinOn
      (fun p : ℝ × ℝ ↦ continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) (a₀, b₀) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  dsimp only [Set.mem_ofPred_eq]
  rw [continuousWaveletTransform_childWavelet_eq hψ hnorm ha₀ b₀ c]
  have hle := abs_continuousWaveletTransform_scaled_childWavelet_le hψ hnorm ha₀ b₀ c hp1 p.2
  rw [abs_of_nonpos hc] at hle
  exact (le_neg.mp hle).trans (neg_abs_le _)

private lemma integral_abs_pos_of_integral_sq_eq_one {ψ : ℝ → ℝ} (hψ1 : Integrable ψ)
    (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1) : 0 < ∫ x : ℝ, |ψ x| := by
  have hnonneg : 0 ≤ ∫ x : ℝ, |ψ x| := integral_nonneg fun x ↦ abs_nonneg (ψ x)
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hae : (fun x : ℝ ↦ |ψ x|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ abs_nonneg (ψ x)) hψ1.abs).mp hzero.symm
    have hsq_ae : (fun x : ℝ ↦ ψ x ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply, abs_eq_zero] at hx ⊢
      simp [hx]
    have hzero_sq : ∫ x : ℝ, ψ x ^ 2 = 0 := by
      rw [integral_congr_ae hsq_ae]
      simp
    linarith
  · exact hpos

private lemma ae_eq_zero_of_ae_periodic_of_integrable {ψ : ℝ → ℝ} (hψ1 : Integrable ψ)
    {T : ℝ} (hT : 0 < T) (hper : ∀ᵐ u ∂volume, ψ u = ψ (u + T)) :
    ψ =ᵐ[volume] 0 := by
  have hper_neg : ∀ᵐ u ∂volume, ψ u = ψ (u + (-T)) := by
    have hqmp := (measurePreserving_add_right (volume : Measure ℝ) (-T)).quasiMeasurePreserving
    filter_upwards [hqmp.ae hper] with u hu
    simpa [add_assoc] using hu.symm
  have hper_nat : ∀ n : ℕ, ∀ᵐ u ∂volume, ψ u = ψ (u + (n : ℝ) * T) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hqmp :=
        (measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) * T)).quasiMeasurePreserving
      filter_upwards [ih, hqmp.ae hper] with u hu₁ hu₂
      rw [hu₁, hu₂]
      congr 1
      push_cast
      ring
  have hper_neg_nat : ∀ n : ℕ, ∀ᵐ u ∂volume, ψ u = ψ (u + (-(n : ℝ)) * T) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hqmp :=
        (measurePreserving_add_right (volume : Measure ℝ) ((-(n : ℝ)) * T)).quasiMeasurePreserving
      filter_upwards [ih, hqmp.ae hper_neg] with u hu₁ hu₂
      rw [hu₁, hu₂]
      congr 1
      push_cast
      ring
  have hper_int : ∀ n : ℤ, ∀ᵐ u ∂volume, ψ u = ψ (u + (n : ℝ) * T) := by
    intro n
    rcases n with n | n
    · exact hper_nat n
    · simpa [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using hper_neg_nat (n + 1)
  let s : ℤ → Set ℝ := fun n ↦ Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)
  have hs_meas : ∀ n : ℤ, MeasurableSet (s n) := fun _ ↦ measurableSet_Ico
  have hset_eq : ∀ n : ℤ, ∫ u in s n, |ψ u| = ∫ u in s 0, |ψ u| := by
    intro n
    rw [← integral_indicator (hs_meas n), ← integral_indicator (hs_meas 0)]
    rw [← integral_add_right_eq_self
      (Set.indicator (s n) (fun u : ℝ ↦ |ψ u|)) ((n : ℝ) * T)]
    refine integral_congr_ae ?_
    filter_upwards [hper_int n] with u hu
    have hmem : u + (n : ℝ) * T ∈ s n ↔ u ∈ s 0 := by
      simp only [s, Set.mem_Ico, Int.cast_zero, zero_mul, zero_add, one_mul]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h0 : u ∈ s 0
    · have hn : u + (n : ℝ) * T ∈ s n := hmem.mpr h0
      rw [Set.indicator_of_mem hn, Set.indicator_of_mem h0, ← hu]
    · have hn : u + (n : ℝ) * T ∉ s n := mt hmem.mp h0
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h0]
  have hc0_nonneg : 0 ≤ ∫ u in s 0, |ψ u| := setIntegral_nonneg (hs_meas 0) fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hc0_nonneg with hc0_zero | hc0_pos
  · have hae_s : ∀ n : ℤ, ∀ᵐ u ∂volume, u ∈ s n → |ψ u| = 0 := by
      intro n
      have hzero : ∫ u in s n, |ψ u| = 0 := (hset_eq n).trans hc0_zero.symm
      have hres : (fun u : ℝ ↦ |ψ u|) =ᵐ[volume.restrict (s n)] 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hψ1.abs.integrableOn).mp hzero
      exact (ae_restrict_iff' (hs_meas n)).mp hres
    filter_upwards [ae_all_iff.mpr hae_s] with u hu
    have hu_mem : u ∈ s ⌊u / T⌋ := by
      simp only [s, Set.mem_Ico]
      have h1 : (⌊u / T⌋ : ℝ) ≤ u / T := Int.floor_le (u / T)
      have h2 : u / T < (⌊u / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (u / T)
      exact ⟨(le_div_iff₀ hT).mp h1, (div_lt_iff₀ hT).mp h2⟩
    simpa [Pi.zero_apply] using hu ⌊u / T⌋ hu_mem
  · have hbound : ∀ N : ℕ, (N : ℝ) * (∫ u in s 0, |ψ u|) ≤ ∫ u : ℝ, |ψ u| := by
      intro N
      have hdisj : Set.Pairwise (Finset.range N : Set ℕ)
          (fun i j ↦ Disjoint (s (i : ℤ)) (s (j : ℤ))) := by
        intro i _ j _ hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        simp only [s, Set.mem_Ico, Int.cast_natCast] at hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : ((i : ℝ) + 1) * T ≤ (j : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hT.le
          linarith [hxi.2, hxj.1]
        · have hle : ((j : ℝ) + 1) * T ≤ (i : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hT.le
          linarith [hxj.2, hxi.1]
      have hsum : ∫ u in ⋃ k ∈ Finset.range N, s (k : ℤ), |ψ u| =
          (N : ℝ) * (∫ u in s 0, |ψ u|) := by
        rw [integral_biUnion_finset (Finset.range N) (fun k _ ↦ hs_meas (k : ℤ)) hdisj
          (fun k _ ↦ hψ1.abs.integrableOn)]
        simp_rw [hset_eq]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [← hsum]
      exact setIntegral_le_integral hψ1.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ u : ℝ, |ψ u|) / (∫ u in s 0, |ψ u|))
    have hlt : ∫ u : ℝ, |ψ u| < (N : ℝ) * (∫ u in s 0, |ψ u|) := (div_lt_iff₀ hc0_pos).mp hN
    exact absurd (hbound N) hlt.not_ge

/-- Uniqueness of the extremum of the continuous wavelet transform for a scaled child wavelet:
if `ψ ∈ L¹(ℝ) ∩ L²(ℝ)` satisfies `∫ ψ² = 1`, `a₀ > 0`, `c ≠ 0`, and
`|(T^{\mathrm{wav}} (c ψ^{a₀, b₀}))(a, b)| = |c|` for some `a > 0` and `b : ℝ`, then
`a = a₀` and `b = b₀`. -/
theorem eq_of_abs_continuousWaveletTransform_childWavelet_eq {ψ : ℝ → ℝ}
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : c ≠ 0) {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hext : |continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b| = |c|) :
    a = a₀ ∧ b = b₀ := by
  have hcw₀ : MemLp (childWavelet ψ a₀ b₀) 2 volume := memLp_childWavelet hψ2 ha₀ b₀
  have hcw : MemLp (childWavelet ψ a b) 2 volume := memLp_childWavelet hψ2 ha b
  have hc_pull :
      continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b =
        c * ∫ x : ℝ, childWavelet ψ a₀ b₀ x * childWavelet ψ a b x := by
    rw [continuousWaveletTransform_apply]
    simp_rw [mul_assoc, integral_const_mul]
  rw [hc_pull, abs_mul] at hext
  have habs_int : |∫ x : ℝ, childWavelet ψ a₀ b₀ x * childWavelet ψ a b x| = 1 := by
    have hmul : |c| * |∫ x : ℝ, childWavelet ψ a₀ b₀ x * childWavelet ψ a b x| = |c| * 1 := by
      simpa [mul_one] using hext
    exact mul_left_cancel₀ (abs_ne_zero.mpr hc) hmul
  have hsign : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      σ * (∫ x : ℝ, childWavelet ψ a₀ b₀ x * childWavelet ψ a b x) = 1 := by
    rcases abs_eq zero_le_one |>.mp habs_int with hpos | hneg
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨σ, hσsq, hσint⟩ := hsign
  have hdiff_int :
      ∫ x : ℝ, (childWavelet ψ a₀ b₀ x - σ * childWavelet ψ a b x) ^ 2 = 0 := by
    have hexpand : ∀ x : ℝ, (childWavelet ψ a₀ b₀ x - σ * childWavelet ψ a b x) ^ 2 =
        childWavelet ψ a₀ b₀ x ^ 2 - 2 * σ * (childWavelet ψ a₀ b₀ x * childWavelet ψ a b x) +
          σ ^ 2 * childWavelet ψ a b x ^ 2 := fun x ↦ by ring
    have hi1 : Integrable (fun x : ℝ ↦ childWavelet ψ a₀ b₀ x ^ 2) := hcw₀.integrable_sq
    have hi2 : Integrable (fun x : ℝ ↦ 2 * σ * (childWavelet ψ a₀ b₀ x * childWavelet ψ a b x)) :=
      (hcw₀.integrable_mul hcw).const_mul (2 * σ)
    have hi12 : Integrable (fun x : ℝ ↦ childWavelet ψ a₀ b₀ x ^ 2 -
        2 * σ * (childWavelet ψ a₀ b₀ x * childWavelet ψ a b x)) := hi1.sub hi2
    have hi3 : Integrable (fun x : ℝ ↦ σ ^ 2 * childWavelet ψ a b x ^ 2) :=
      hcw.integrable_sq.const_mul (σ ^ 2)
    simp_rw [hexpand]
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul, integral_childWavelet_sq hψ2 ha₀ b₀,
      integral_childWavelet_sq hψ2 ha b, hnorm]
    linarith
  have hae_diff : ∀ᵐ x ∂volume, childWavelet ψ a₀ b₀ x = σ * childWavelet ψ a b x := by
    have hsq_zero :
        (fun x : ℝ ↦ (childWavelet ψ a₀ b₀ x - σ * childWavelet ψ a b x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
        (hcw₀.sub (hcw.const_mul σ)).integrable_sq).mp hdiff_int
    filter_upwards [hsq_zero] with x hx
    simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hx
    exact hx
  have h_abs_eq : ∫ x : ℝ, |childWavelet ψ a₀ b₀ x| = ∫ x : ℝ, |childWavelet ψ a b x| := by
    refine integral_congr_ae ?_
    filter_upwards [hae_diff] with x hx
    have hσ_abs : |σ| = 1 := by
      have : σ = 1 ∨ σ = -1 := sq_eq_one_iff.mp hσsq
      rcases this with rfl | rfl <;> norm_num
    rw [hx, abs_mul, hσ_abs, one_mul]
  rw [integral_abs_childWavelet ψ ha₀ b₀, integral_abs_childWavelet ψ ha b] at h_abs_eq
  have h_l1_pos : 0 < ∫ x : ℝ, |ψ x| := integral_abs_pos_of_integral_sq_eq_one hψ1 hnorm
  have hsqrt_eq : Real.sqrt a₀ = Real.sqrt a :=
    mul_right_cancel₀ h_l1_pos.ne' h_abs_eq
  have ha_eq : a = a₀ := by
    have := (Real.sqrt_inj ha₀.le ha.le).mp hsqrt_eq
    exact this.symm
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  have hae_psi : ∀ᵐ x ∂volume, ψ ((x - b₀) / a) = σ * ψ ((x - b) / a) := by
    filter_upwards [hae_diff] with x hx
    simp only [childWavelet_apply] at hx
    have hx' : (Real.sqrt a)⁻¹ * ψ ((x - b₀) / a) = (Real.sqrt a)⁻¹ * (σ * ψ ((x - b) / a)) := by
      linarith
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr ha).ne') hx'
  have hqmp_add : QuasiMeasurePreserving (fun y : ℝ ↦ y + b₀) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) b₀).quasiMeasurePreserving
  have hqmp_smul : QuasiMeasurePreserving (fun u : ℝ ↦ a • u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha.ne'
  have hae_u : ∀ᵐ u ∂volume, ψ u = σ * ψ (u + (b₀ - b) / a) := by
    filter_upwards [hqmp_smul.ae (hqmp_add.ae hae_psi)] with u hu
    simp only [smul_eq_mul] at hu
    have h1 : (a * u + b₀ - b₀) / a = u := by
      field_simp [ha.ne']
      ring
    have h2 : (a * u + b₀ - b) / a = u + (b₀ - b) / a := by
      field_simp [ha.ne']
      ring
    rwa [h1, h2] at hu
  let δ : ℝ := (b₀ - b) / a
  have hae_2δ : ∀ᵐ u ∂volume, ψ u = ψ (u + 2 * δ) := by
    have hqmp_δ : QuasiMeasurePreserving (fun u : ℝ ↦ u + δ) volume volume :=
      (measurePreserving_add_right (volume : Measure ℝ) δ).quasiMeasurePreserving
    filter_upwards [hae_u, hqmp_δ.ae hae_u] with u hu1 hu2
    have hadd : u + δ + δ = u + 2 * δ := by ring
    calc
      ψ u = σ * ψ (u + δ) := hu1
      _ = σ * (σ * ψ (u + δ + δ)) := by rw [hu2]
      _ = σ ^ 2 * ψ (u + 2 * δ) := by rw [hadd]; ring
      _ = ψ (u + 2 * δ) := by rw [hσsq, one_mul]
  by_contra hne
  have hδ_ne : δ ≠ 0 := by
    intro hδ
    apply hne
    have hnum : b₀ - b = 0 := (div_eq_zero_iff.mp hδ).resolve_right ha.ne'
    exact (sub_eq_zero.mp hnum).symm
  have hT_pos : 0 < 2 * |δ| := by positivity
  have hper_T : ∀ᵐ u ∂volume, ψ u = ψ (u + 2 * |δ|) := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · have hqmp_neg : QuasiMeasurePreserving (fun u : ℝ ↦ u + (-2 * δ)) volume volume :=
        (measurePreserving_add_right (volume : Measure ℝ) (-2 * δ)).quasiMeasurePreserving
      filter_upwards [hqmp_neg.ae hae_2δ] with u hu
      have h1 : u + (-2 * δ) + 2 * δ = u := by ring
      have h2 : u + (-2 * δ) = u + 2 * |δ| := by rw [abs_of_neg hδ_neg]; ring
      rw [h1, h2] at hu
      exact hu.symm
    · filter_upwards [hae_2δ] with u hu
      rwa [abs_of_pos hδ_pos]
  have hψ_zero : ψ =ᵐ[volume] 0 := ae_eq_zero_of_ae_periodic_of_integrable hψ1 hT_pos hper_T
  have h_abs_zero : ∫ x : ℝ, |ψ x| = 0 := by
    have h_abs_ae : (fun x : ℝ ↦ |ψ x|) =ᵐ[volume] 0 := by
      filter_upwards [hψ_zero] with x hx
      simp [hx]
    rw [integral_congr_ae h_abs_ae]
    simp
  linarith

/-- Uniqueness of the extremum of `Real.continuousWaveletTransform` when `(T^{\mathrm{wav}}
(c ψ^{a₀, b₀}))(a, b) = c` for `ψ ∈ L¹(ℝ) ∩ L²(ℝ)` with `∫ ψ² = 1` and `c ≠ 0`. -/
theorem eq_of_continuousWaveletTransform_childWavelet_eq {ψ : ℝ → ℝ}
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : c ≠ 0) {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hext : continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b = c) :
    a = a₀ ∧ b = b₀ :=
  eq_of_abs_continuousWaveletTransform_childWavelet_eq hψ1 hψ2 hnorm ha₀ b₀ hc ha
    (by rw [hext])

/-- When `c > 0` and `ψ ∈ L¹(ℝ) ∩ L²(ℝ)` satisfies `∫ ψ² = 1`, the continuous wavelet transform
of `c * childWavelet ψ a₀ b₀` is strictly smaller than `c` at every `(a, b) ≠ (a₀, b₀)` with
`a > 0`. -/
theorem continuousWaveletTransform_childWavelet_lt_of_ne {ψ : ℝ → ℝ}
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hne : (a, b) ≠ (a₀, b₀)) :
    continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b < c := by
  have hle : continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b ≤ c := by
    have hmax := isMaxOn_continuousWaveletTransform hψ2 hnorm ha₀ b₀ hc.le
      (Set.mk_mem_prod (Set.mem_Ioi.mpr ha) (Set.mem_univ b))
    dsimp only [Set.mem_ofPred_eq] at hmax
    rwa [continuousWaveletTransform_childWavelet_eq hψ2 hnorm ha₀ b₀ c] at hmax
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have ⟨ha_eq, hb_eq⟩ := eq_of_continuousWaveletTransform_childWavelet_eq hψ1 hψ2 hnorm ha₀ b₀
    hc.ne' ha heq
  exact Prod.ext ha_eq hb_eq

/-- When `c < 0` and `ψ ∈ L¹(ℝ) ∩ L²(ℝ)` satisfies `∫ ψ² = 1`, the continuous wavelet transform
of `c * childWavelet ψ a₀ b₀` is strictly larger than `c` at every `(a, b) ≠ (a₀, b₀)` with
`a > 0`. -/
theorem lt_continuousWaveletTransform_childWavelet_of_ne {ψ : ℝ → ℝ}
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) (hnorm : ∫ x : ℝ, ψ x ^ 2 = 1)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ) {c : ℝ} (hc : c < 0) {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hne : (a, b) ≠ (a₀, b₀)) :
    c < continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b := by
  have hle : c ≤ continuousWaveletTransform ψ (fun x ↦ c * childWavelet ψ a₀ b₀ x) a b := by
    have hmin := isMinOn_continuousWaveletTransform hψ2 hnorm ha₀ b₀ hc.le
      (Set.mk_mem_prod (Set.mem_Ioi.mpr ha) (Set.mem_univ b))
    dsimp only [Set.mem_ofPred_eq] at hmin
    rwa [continuousWaveletTransform_childWavelet_eq hψ2 hnorm ha₀ b₀ c] at hmin
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have ⟨ha_eq, hb_eq⟩ := eq_of_continuousWaveletTransform_childWavelet_eq hψ1 hψ2 hnorm ha₀ b₀
    hc.ne ha heq.symm
  exact Prod.ext ha_eq hb_eq

end Real
