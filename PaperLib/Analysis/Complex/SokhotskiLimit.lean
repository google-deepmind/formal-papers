module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Sokhotski--Plemelj Kernels, Balanced Heaviside Step, and Quadratic-Phase Limits

Regularized Sokhotski--Plemelj Cauchy kernels `(ω ∓ i ε)⁻¹`, the balanced Heaviside step function
`Real.balancedHeaviside` (`1 / 2` at `0`), symmetric Fourier--Cauchy contour limits with uniform
bounds, and half-line single and nested quadratic-phase Sokhotski--Plemelj limits.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Real

section BalancedHeaviside

/-- The balanced Heaviside step function `U₊`: `1` on `(0, ∞)`, `1 / 2` at `0`, `0` on `(-∞, 0)`. -/
noncomputable def balancedHeaviside (x : ℝ) : ℝ := if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- Definitional unfolding for `Real.balancedHeaviside`. -/
theorem balancedHeaviside_def (x : ℝ) :
    balancedHeaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := rfl

@[simp, grind =] theorem balancedHeaviside_of_pos {x : ℝ} (hx : 0 < x) :
    balancedHeaviside x = 1 := ite_eq_left hx

@[simp, grind =] theorem balancedHeaviside_zero : balancedHeaviside 0 = 1 / 2 := by
  rw [balancedHeaviside_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

@[simp, grind =] theorem balancedHeaviside_of_neg {x : ℝ} (hx : x < 0) :
    balancedHeaviside x = 0 := by
  rw [balancedHeaviside_def, ite_eq_right hx.not_gt, ite_eq_right hx.ne]

/-- The balanced Heaviside step function is nonnegative everywhere. -/
theorem balancedHeaviside_nonneg (x : ℝ) : 0 ≤ balancedHeaviside x := by
  rw [balancedHeaviside_def]; split_ifs <;> norm_num

/-- The balanced Heaviside step function is bounded above by `1`. -/
theorem balancedHeaviside_le_one (x : ℝ) : balancedHeaviside x ≤ 1 := by
  rw [balancedHeaviside_def]; split_ifs <;> norm_num

/-- Exact reflection identity `U₊(x) + U₊(-x) = 1` for every real number `x`, including `0`. -/
theorem balancedHeaviside_add_neg (x : ℝ) : balancedHeaviside x + balancedHeaviside (-x) = 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [balancedHeaviside_of_neg hx, balancedHeaviside_of_pos (neg_pos.mpr hx), zero_add]
  · rw [neg_zero, balancedHeaviside_zero]; norm_num
  · rw [balancedHeaviside_of_pos hx, balancedHeaviside_of_neg (neg_lt_zero.mpr hx), add_zero]

/-- Positive left scaling leaves `Real.balancedHeaviside` invariant. -/
theorem balancedHeaviside_mul_pos_left {a : ℝ} (ha : 0 < a) (x : ℝ) :
    balancedHeaviside (a * x) = balancedHeaviside x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [balancedHeaviside_of_neg (mul_neg_of_pos_of_neg ha hx), balancedHeaviside_of_neg hx]
  · rw [mul_zero]
  · rw [balancedHeaviside_of_pos (mul_pos ha hx), balancedHeaviside_of_pos hx]

/-- Positive right scaling leaves `Real.balancedHeaviside` invariant. -/
theorem balancedHeaviside_mul_pos_right {a : ℝ} (ha : 0 < a) (x : ℝ) :
    balancedHeaviside (x * a) = balancedHeaviside x := by
  rw [mul_comm, balancedHeaviside_mul_pos_left ha]

/-- The balanced Heaviside step function is Borel measurable. -/
theorem measurable_balancedHeaviside : Measurable balancedHeaviside :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

/-- Almost everywhere for Lebesgue measure, `Real.balancedHeaviside` equals `1_{(0, ∞)}`. -/
theorem ae_eq_balancedHeaviside_indicator :
    balancedHeaviside =ᵐ[volume] Set.indicator (Ioi (0 : ℝ)) 1 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  rcases (show x ≠ 0 by simpa using hx).lt_or_gt with hlt | hgt
  · rw [balancedHeaviside_of_neg hlt, Set.indicator_of_notMem (notMem_Ioi.mpr hlt.le)]
  · rw [balancedHeaviside_of_pos hgt, Set.indicator_of_mem hgt, Pi.one_apply]

/-- Positive evaluation witness `U₊(1) = 1`. -/
theorem balancedHeaviside_one : balancedHeaviside 1 = 1 := balancedHeaviside_of_pos one_pos

/-- Negative evaluation witness `U₊(-1) = 0`. -/
theorem balancedHeaviside_neg_one : balancedHeaviside (-1) = 0 :=
  balancedHeaviside_of_neg (by norm_num)

end BalancedHeaviside

section SokhotskiRealKernels

/-- The regularized Sokhotski--Plemelj principal-value kernel `ω / (ω ^ 2 + ε ^ 2)`. -/
noncomputable def sokhotskiRealKernel (ε ω : ℝ) : ℝ := ω / (ω ^ 2 + ε ^ 2)

/-- The regularized Sokhotski--Plemelj Lorentzian (Poisson) kernel `ε / (ω ^ 2 + ε ^ 2)`. -/
noncomputable def sokhotskiDeltaKernel (ε ω : ℝ) : ℝ := ε / (ω ^ 2 + ε ^ 2)

/-- Definitional formula for `Real.sokhotskiRealKernel`. -/
theorem sokhotskiRealKernel_def (ε ω : ℝ) : sokhotskiRealKernel ε ω = ω / (ω ^ 2 + ε ^ 2) := rfl

/-- Definitional formula for `Real.sokhotskiDeltaKernel`. -/
theorem sokhotskiDeltaKernel_def (ε ω : ℝ) : sokhotskiDeltaKernel ε ω = ε / (ω ^ 2 + ε ^ 2) := rfl

@[simp, grind =] theorem sokhotskiRealKernel_zero_right (ε : ℝ) :
    sokhotskiRealKernel ε 0 = 0 := by simp [sokhotskiRealKernel_def]

@[simp, grind =] theorem sokhotskiRealKernel_neg_left (ε ω : ℝ) :
    sokhotskiRealKernel (-ε) ω = sokhotskiRealKernel ε ω := by simp [sokhotskiRealKernel_def]

@[simp, grind =] theorem sokhotskiRealKernel_neg_right (ε ω : ℝ) :
    sokhotskiRealKernel ε (-ω) = -sokhotskiRealKernel ε ω := by
  simp [sokhotskiRealKernel_def, neg_div]

@[simp, grind =] theorem sokhotskiDeltaKernel_zero_left (ω : ℝ) :
    sokhotskiDeltaKernel 0 ω = 0 := by simp [sokhotskiDeltaKernel_def]

@[simp, grind =] theorem sokhotskiDeltaKernel_neg_left (ε ω : ℝ) :
    sokhotskiDeltaKernel (-ε) ω = -sokhotskiDeltaKernel ε ω := by
  simp [sokhotskiDeltaKernel_def, neg_div]

@[simp, grind =] theorem sokhotskiDeltaKernel_neg_right (ε ω : ℝ) :
    sokhotskiDeltaKernel ε (-ω) = sokhotskiDeltaKernel ε ω := by simp [sokhotskiDeltaKernel_def]

/-- The principal-value kernel `ω ↦ ω / (ω ^ 2 + ε ^ 2)` is odd in `ω`. -/
theorem odd_sokhotskiRealKernel (ε : ℝ) : Function.Odd (sokhotskiRealKernel ε) :=
  sokhotskiRealKernel_neg_right ε

/-- The Lorentzian kernel `ω ↦ ε / (ω ^ 2 + ε ^ 2)` is even in `ω`. -/
theorem even_sokhotskiDeltaKernel (ε : ℝ) : Function.Even (sokhotskiDeltaKernel ε) :=
  sokhotskiDeltaKernel_neg_right ε

/-- The Lorentzian kernel is nonnegative when `0 ≤ ε`. -/
theorem sokhotskiDeltaKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (ω : ℝ) :
    0 ≤ sokhotskiDeltaKernel ε ω := by rw [sokhotskiDeltaKernel_def]; positivity

/-- The Lorentzian kernel is strictly positive when `0 < ε`. -/
theorem sokhotskiDeltaKernel_pos {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    0 < sokhotskiDeltaKernel ε ω := by rw [sokhotskiDeltaKernel_def]; positivity

/-- The principal-value kernel is continuous for every nonzero `ε`. -/
theorem continuous_sokhotskiRealKernel {ε : ℝ} (hε : ε ≠ 0) : Continuous (sokhotskiRealKernel ε) :=
  continuous_id.div (by fun_prop) fun ω ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_ne_zero hε)).ne'

/-- The Lorentzian kernel is continuous for every nonzero `ε`. -/
theorem continuous_sokhotskiDeltaKernel {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (sokhotskiDeltaKernel ε) :=
  continuous_const.div (by fun_prop) fun ω ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_ne_zero hε)).ne'

/-- Exact antiderivative evaluation of the Lorentzian kernel over `[a, b]` for `0 < ε`. -/
theorem integral_sokhotskiDeltaKernel {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ∫ ω in a..b, sokhotskiDeltaKernel ε ω = Real.arctan (b / ε) - Real.arctan (a / ε) := by
  have h := integral_inv_sq_add_sq (a := a) (b := b) hε.ne'
  rw [show (∫ ω in a..b, sokhotskiDeltaKernel ε ω) = ε * ∫ ω in a..b, (ε ^ 2 + ω ^ 2)⁻¹ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ω _ ↦ by
        rw [sokhotskiDeltaKernel_def, div_eq_mul_inv, add_comm], h]; field_simp [hε.ne']

/-- The Lorentzian kernel is Lebesgue integrable on `ℝ` for every `ε ≠ 0`. -/
theorem integrable_sokhotskiDeltaKernel {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (sokhotskiDeltaKernel ε) :=
  ((TauCeti.integrable_inv_sq_add_sq hε).const_mul ε).congr
    (.of_forall fun ω ↦ by rw [sokhotskiDeltaKernel_def, div_eq_mul_inv])

/-- The half-line integral of the Lorentzian kernel equals `π / 2` for every `0 < ε`. -/
theorem integral_Ioi_sokhotskiDeltaKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ ω in Ioi (0 : ℝ), sokhotskiDeltaKernel ε ω = Real.pi / 2 :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (integrable_sokhotskiDeltaKernel hε.ne').integrableOn
      tendsto_id)
    (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Tendsto.atTop_div_const hε tendsto_id)).congr fun R ↦ by
        change Real.arctan (R / ε) = ∫ ω in (0 : ℝ)..R, sokhotskiDeltaKernel ε ω
        rw [integral_sokhotskiDeltaKernel hε 0 R, zero_div, arctan_zero, sub_zero])

end SokhotskiRealKernels

end Real

namespace Complex

section SokhotskiComplexKernels

/-- The regularized upper-half-plane Sokhotski--Plemelj Cauchy kernel `(ω - i ε)⁻¹`. -/
noncomputable def sokhotskiKernelSub (ε ω : ℝ) : ℂ := ((ω : ℂ) - Complex.I * (ε : ℂ))⁻¹

/-- The regularized lower-half-plane Sokhotski--Plemelj Cauchy kernel `(ω + i ε)⁻¹`. -/
noncomputable def sokhotskiKernelAdd (ε ω : ℝ) : ℂ := ((ω : ℂ) + Complex.I * (ε : ℂ))⁻¹

/-- Definitional formula for `Complex.sokhotskiKernelSub`. -/
theorem sokhotskiKernelSub_def (ε ω : ℝ) :
    sokhotskiKernelSub ε ω = ((ω : ℂ) - Complex.I * (ε : ℂ))⁻¹ := rfl

/-- Definitional formula for `Complex.sokhotskiKernelAdd`. -/
theorem sokhotskiKernelAdd_def (ε ω : ℝ) :
    sokhotskiKernelAdd ε ω = ((ω : ℂ) + Complex.I * (ε : ℂ))⁻¹ := rfl

@[simp, grind =] theorem sokhotskiKernelSub_neg_left (ε ω : ℝ) :
    sokhotskiKernelSub (-ε) ω = sokhotskiKernelAdd ε ω := by
  simp [sokhotskiKernelSub_def, sokhotskiKernelAdd_def, sub_neg_eq_add]

@[simp, grind =] theorem sokhotskiKernelAdd_neg_left (ε ω : ℝ) :
    sokhotskiKernelAdd (-ε) ω = sokhotskiKernelSub ε ω := by
  simp [sokhotskiKernelSub_def, sokhotskiKernelAdd_def, sub_eq_add_neg]

@[simp, grind =] theorem sokhotskiKernelSub_neg_right (ε ω : ℝ) :
    sokhotskiKernelSub ε (-ω) = -sokhotskiKernelAdd ε ω := by
  rw [sokhotskiKernelSub_def, sokhotskiKernelAdd_def, ← inv_neg]; congr 1; push_cast; ring

@[simp, grind =] theorem sokhotskiKernelAdd_neg_right (ε ω : ℝ) :
    sokhotskiKernelAdd ε (-ω) = -sokhotskiKernelSub ε ω := by
  rw [sokhotskiKernelAdd_def, sokhotskiKernelSub_def, ← inv_neg]; congr 1; push_cast; ring

@[simp, grind =] theorem conj_sokhotskiKernelSub (ε ω : ℝ) :
    starRingEnd ℂ (sokhotskiKernelSub ε ω) = sokhotskiKernelAdd ε ω := by
  rw [sokhotskiKernelSub_def, sokhotskiKernelAdd_def, map_inv₀, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring_nf

@[simp, grind =] theorem conj_sokhotskiKernelAdd (ε ω : ℝ) :
    starRingEnd ℂ (sokhotskiKernelAdd ε ω) = sokhotskiKernelSub ε ω := by
  rw [sokhotskiKernelAdd_def, sokhotskiKernelSub_def, map_inv₀, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring_nf

/-- Complex conjugation of `(ω - i ε)⁻¹` equals `-((-ω) - i ε)⁻¹`. -/
theorem conj_sokhotskiKernelSub_eq_neg_neg (ε ω : ℝ) :
    starRingEnd ℂ (sokhotskiKernelSub ε ω) = -sokhotskiKernelSub ε (-ω) := by
  rw [conj_sokhotskiKernelSub, sokhotskiKernelSub_neg_right, neg_neg]

/-- Real and imaginary decomposition of `(ω - i ε)⁻¹`. -/
theorem sokhotskiKernelSub_eq_add (ε ω : ℝ) :
    sokhotskiKernelSub ε ω =
      (Real.sokhotskiRealKernel ε ω : ℂ) + Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) := by
  rw [sokhotskiKernelSub_def, Real.sokhotskiRealKernel_def, Real.sokhotskiDeltaKernel_def]
  by_cases h : ω ^ 2 + ε ^ 2 = 0
  · simp [show ω = 0 by nlinarith [sq_nonneg ω, sq_nonneg ε],
      show ε = 0 by nlinarith [sq_nonneg ω, sq_nonneg ε]]
  · have hcast : ((ω ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [inv_eq_iff_eq_inv]; apply eq_inv_of_mul_eq_one_left; push_cast at hcast ⊢
    field_simp [hcast]; linear_combination -((ε : ℂ) ^ 2) * Complex.I_sq

/-- Real and imaginary decomposition of `(ω + i ε)⁻¹`. -/
theorem sokhotskiKernelAdd_eq_sub (ε ω : ℝ) :
    sokhotskiKernelAdd ε ω =
      (Real.sokhotskiRealKernel ε ω : ℂ) - Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) := by
  rw [← sokhotskiKernelSub_neg_left, sokhotskiKernelSub_eq_add,
    Real.sokhotskiRealKernel_neg_left, Real.sokhotskiDeltaKernel_neg_left]; push_cast; ring

@[simp] theorem re_sokhotskiKernelSub (ε ω : ℝ) :
    (sokhotskiKernelSub ε ω).re = Real.sokhotskiRealKernel ε ω := by
  rw [sokhotskiKernelSub_eq_add]; simp

@[simp] theorem im_sokhotskiKernelSub (ε ω : ℝ) :
    (sokhotskiKernelSub ε ω).im = Real.sokhotskiDeltaKernel ε ω := by
  rw [sokhotskiKernelSub_eq_add]; simp

@[simp] theorem re_sokhotskiKernelAdd (ε ω : ℝ) :
    (sokhotskiKernelAdd ε ω).re = Real.sokhotskiRealKernel ε ω := by
  rw [sokhotskiKernelAdd_eq_sub]; simp

@[simp] theorem im_sokhotskiKernelAdd (ε ω : ℝ) :
    (sokhotskiKernelAdd ε ω).im = -Real.sokhotskiDeltaKernel ε ω := by
  rw [sokhotskiKernelAdd_eq_sub]; simp

/-- The upper-half-plane Sokhotski--Plemelj kernel is continuous for `ε ≠ 0`. -/
theorem continuous_sokhotskiKernelSub {ε : ℝ} (hε : ε ≠ 0) : Continuous (sokhotskiKernelSub ε) := by
  rw [show sokhotskiKernelSub ε = fun ω : ℝ ↦
      (Real.sokhotskiRealKernel ε ω : ℂ) + Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) from
    funext (sokhotskiKernelSub_eq_add ε)]
  exact (Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hε)).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sokhotskiDeltaKernel hε)))

/-- The lower-half-plane Sokhotski--Plemelj kernel is continuous for `ε ≠ 0`. -/
theorem continuous_sokhotskiKernelAdd {ε : ℝ} (hε : ε ≠ 0) : Continuous (sokhotskiKernelAdd ε) := by
  rw [show sokhotskiKernelAdd ε = fun ω : ℝ ↦ sokhotskiKernelSub (-ε) ω from
    funext fun ω ↦ (sokhotskiKernelSub_neg_left ε ω).symm]
  exact continuous_sokhotskiKernelSub (neg_ne_zero.mpr hε)

/-- Exact modulus of `(ω - i ε)⁻¹`: `‖(ω - i ε)⁻¹‖ = (√(ω ^ 2 + ε ^ 2))⁻¹`. -/
theorem norm_sokhotskiKernelSub_eq (ε ω : ℝ) :
    ‖sokhotskiKernelSub ε ω‖ = (Real.sqrt (ω ^ 2 + ε ^ 2))⁻¹ := by
  rw [sokhotskiKernelSub_def, norm_inv, Complex.norm_def, Complex.normSq_apply]; simp [pow_two]

/-- Exact modulus of `(ω + i ε)⁻¹`: `‖(ω + i ε)⁻¹‖ = (√(ω ^ 2 + ε ^ 2))⁻¹`. -/
theorem norm_sokhotskiKernelAdd_eq (ε ω : ℝ) :
    ‖sokhotskiKernelAdd ε ω‖ = (Real.sqrt (ω ^ 2 + ε ^ 2))⁻¹ := by
  rw [← sokhotskiKernelSub_neg_left, norm_sokhotskiKernelSub_eq, neg_sq]

/-- For nonzero `ω`, `‖(ω - i ε)⁻¹‖ ≤ |ω|⁻¹` uniformly in `ε ∈ ℝ`. -/
theorem norm_sokhotskiKernelSub_le_inv_abs {ε ω : ℝ} (hω : ω ≠ 0) :
    ‖sokhotskiKernelSub ε ω‖ ≤ |ω|⁻¹ := by
  rw [norm_sokhotskiKernelSub_eq, ← Real.sqrt_sq_eq_abs ω]
  exact inv_anti₀ (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hω))
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))

/-- For nonzero `ω`, `‖(ω + i ε)⁻¹‖ ≤ |ω|⁻¹` uniformly in `ε ∈ ℝ`. -/
theorem norm_sokhotskiKernelAdd_le_inv_abs {ε ω : ℝ} (hω : ω ≠ 0) :
    ‖sokhotskiKernelAdd ε ω‖ ≤ |ω|⁻¹ := by
  rw [← sokhotskiKernelSub_neg_left]; exact norm_sokhotskiKernelSub_le_inv_abs hω

/-- Explicit evaluation witness `sokhotskiKernelSub 1 0 = i`. -/
theorem sokhotskiKernelSub_one_zero : sokhotskiKernelSub 1 0 = Complex.I := by
  rw [sokhotskiKernelSub_eq_add]; simp [Real.sokhotskiRealKernel_def, Real.sokhotskiDeltaKernel_def]

/-- Explicit evaluation witness `sokhotskiKernelSub 1 1 = (1 + i) / 2`. -/
theorem sokhotskiKernelSub_one_one : sokhotskiKernelSub 1 1 = (1 + Complex.I) / 2 := by
  rw [sokhotskiKernelSub_eq_add]
  simp only [Real.sokhotskiRealKernel_def, Real.sokhotskiDeltaKernel_def]; norm_num; ring

end SokhotskiComplexKernels

section FourierCauchyLimits

/-- Symmetric improper Cauchy integral `lim_{R → ∞} ∫_{-R}^{R} (ω - i ε)⁻¹ dω = i π` (`0 < ε`). -/
theorem tendsto_integral_symm_sokhotskiKernelSub {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ ↦ ∫ ω in -R..R, sokhotskiKernelSub ε ω) atTop
      (𝓝 (Complex.I * Real.pi)) := by
  have heval (R : ℝ) : (∫ ω in -R..R, sokhotskiKernelSub ε ω) =
      Complex.I * ((Real.arctan (R / ε) - Real.arctan (-R / ε) : ℝ) : ℂ) := by
    have h1 : Continuous fun ω : ℝ ↦ (Real.sokhotskiRealKernel ε ω : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hε.ne')
    have h2 : Continuous fun ω : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel ε ω : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sokhotskiDeltaKernel hε.ne'))
    rw [intervalIntegral.integral_congr fun ω _ ↦ sokhotskiKernelSub_eq_add ε ω,
      intervalIntegral.integral_add (h1.intervalIntegrable (-R) R) (h2.intervalIntegrable (-R) R),
      intervalIntegral.integral_ofReal,
      intervalIntegral.integral_eq_zero_of_odd (.of_forall (Real.odd_sokhotskiRealKernel ε)) R,
      Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, Real.integral_sokhotskiDeltaKernel hε (-R) R]
  have hreal : Tendsto (fun R : ℝ ↦ Real.arctan (R / ε) - Real.arctan (-R / ε))
      atTop (𝓝 Real.pi) := by
    simpa [sub_neg_eq_add, add_halves] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (Tendsto.atTop_div_const hε tendsto_id)).sub
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (Tendsto.atBot_div_const hε tendsto_neg_atTop_atBot))
  exact ((Complex.continuous_ofReal.tendsto Real.pi).comp hreal |>.const_mul Complex.I).congr
    fun R ↦ (heval R).symm

/-- Symmetric improper Cauchy integral `lim_{R → ∞} ∫_{-R}^{R} (ω + i ε)⁻¹ dω = -i π` (`0 < ε`). -/
theorem tendsto_integral_symm_sokhotskiKernelAdd {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ ↦ ∫ ω in -R..R, sokhotskiKernelAdd ε ω) atTop
      (𝓝 (-(Complex.I * Real.pi))) := by
  refine (tendsto_integral_symm_sokhotskiKernelSub hε).neg.congr fun R ↦ ?_
  have hcomp := intervalIntegral.integral_comp_neg (a := -R) (b := R) (sokhotskiKernelSub ε)
  simp only [neg_neg] at hcomp; rw [← hcomp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun ω _ ↦ by rw [sokhotskiKernelSub_neg_right, neg_neg]

private theorem fourierCauchySub_eq_real {ε : ℝ} (hε : 0 < ε) (x R : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ ω in -R..R, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * sokhotskiKernelSub ε ω) =
      ((Real.pi⁻¹ * ((∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω) +
        ∫ ω in (0 : ℝ)..R, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω) : ℝ) : ℂ) := by
  let Kr := Real.sokhotskiRealKernel ε; let Kd := Real.sokhotskiDeltaKernel ε
  have hR' := Real.continuous_sokhotskiRealKernel hε.ne'
  have hD' := Real.continuous_sokhotskiDeltaKernel hε.ne'
  have hre : Continuous fun ω ↦ Real.cos (ω * x) * Kr ω - Real.sin (ω * x) * Kd ω := by fun_prop
  have him1 : Continuous fun ω ↦ Real.sin (ω * x) * Kr ω := by fun_prop
  have him2 : Continuous fun ω ↦ Real.cos (ω * x) * Kd ω := by fun_prop
  have hre_c : Continuous fun ω : ℝ ↦
      ((Real.cos (ω * x) * Kr ω - Real.sin (ω * x) * Kd ω : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hre
  have him_c : Continuous fun ω : ℝ ↦
      Complex.I * ((Real.sin (ω * x) * Kr ω + Real.cos (ω * x) * Kd ω : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (him1.add him2))
  have heven (g : ℝ → ℝ) (hgc : Continuous g) (hg : Function.Even g) :
      (∫ ω in -R..R, g ω) = 2 * ∫ ω in (0 : ℝ)..R, g ω := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) g
    rw [neg_zero] at hcomp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (-R) 0)
      (hgc.intervalIntegrable 0 R), ← hcomp, intervalIntegral.integral_congr fun ω _ ↦ hg ω]; ring
  rw [intervalIntegral.integral_congr (g := fun ω : ℝ ↦
      ((Real.cos (ω * x) * Kr ω - Real.sin (ω * x) * Kd ω : ℝ) : ℂ) +
      Complex.I * ((Real.sin (ω * x) * Kr ω + Real.cos (ω * x) * Kd ω : ℝ) : ℂ)) fun ω _ ↦ by
      rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sokhotskiKernelSub_eq_add]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination (Real.sin (ω * x) : ℂ) * (Kd ω : ℂ) * Complex.I_sq,
    intervalIntegral.integral_add (hre_c.intervalIntegrable (-R) R)
      (him_c.intervalIntegrable (-R) R),
    intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_zero_of_odd (.of_forall fun ω ↦ by simp [Kr, Kd, neg_mul]; ring) R,
    Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    intervalIntegral.integral_add (him1.intervalIntegrable (-R) R) (him2.intervalIntegrable (-R) R),
    heven _ him1 (fun ω ↦ by simp [Kr, neg_mul]), heven _ him2 (fun ω ↦ by simp [Kd, neg_mul])]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [← mul_add (2 : ℂ), ← mul_assoc, ← mul_assoc,
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I * 2 = (Real.pi : ℂ)⁻¹ by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]]

private theorem integrable_cos_mul_sokhotskiDeltaKernel {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable fun ω : ℝ ↦ Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω :=
  (Real.integrable_sokhotskiDeltaKernel hε.ne').mono'
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_sokhotskiDeltaKernel hε.ne')).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sokhotskiDeltaKernel_pos hε ω)]
      exact mul_le_of_le_one_left (Real.sokhotskiDeltaKernel_nonneg hε.le ω)
        (Real.abs_cos_le_one _))

private theorem integral_Ioi_cos_mul_sokhotskiDeltaKernel {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ ω in Ioi (0 : ℝ), Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω =
      Real.pi / 2 * Real.exp (-(ε * |x|)) := by
  let γ : NNReal := ⟨ε, hε.le⟩; have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp hε.ne'
  have hpdf (ω : ℝ) : ProbabilityTheory.cauchyPDFReal 0 γ ω =
      Real.pi⁻¹ * Real.sokhotskiDeltaKernel ε ω := by
    rw [ProbabilityTheory.cauchyPDFReal_def, Real.sokhotskiDeltaKernel_def,
      show (γ : ℝ) = ε from rfl, sub_zero]
    field_simp [Real.pi_ne_zero, (by positivity : ω ^ 2 + ε ^ 2 ≠ 0),
      (by positivity : ε ^ 2 + ω ^ 2 ≠ 0)]
  have hint : Integrable fun ω : ℝ ↦
      Complex.exp ((x : ℂ) * (ω : ℂ) * Complex.I) * (ProbabilityTheory.cauchyPDFReal 0 γ ω : ℂ) :=
    (ProbabilityTheory.integrable_cauchyPDFReal (0 : ℝ) (γ := γ)).norm.mono'
      (((by fun_prop : Continuous fun ω : ℝ ↦ Complex.exp ((x : ℂ) * (ω : ℂ) * Complex.I)).mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul
          (Real.continuous_sokhotskiDeltaKernel hε.ne')).congr
            fun ω ↦ (hpdf ω).symm))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [norm_mul, show (x : ℂ) * (ω : ℂ) * Complex.I = ((x * ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have h1 := (integral_re hint).trans (by
    rw [RCLike.re_to_complex,
      congrArg Complex.re (TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ x),
      Complex.ofReal_re])
  simp only [RCLike.re_to_complex] at h1
  rw [show (∫ ω : ℝ, (Complex.exp ((x : ℂ) * (ω : ℂ) * Complex.I) *
        (ProbabilityTheory.cauchyPDFReal 0 γ ω : ℂ)).re) =
      Real.pi⁻¹ * ∫ ω : ℝ, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [hpdf, show (x : ℂ) * (ω : ℂ) * Complex.I = ((ω * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero]; ring] at h1
  let f : ℝ → ℝ := fun ω ↦ Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    (integrable_cos_mul_sokhotskiDeltaKernel hε x).integrableOn
    (integrable_cos_mul_sokhotskiDeltaKernel hε x).integrableOn
  rw [show (∫ ω in Iic (0 : ℝ), f ω) = ∫ ω in Ioi (0 : ℝ), f ω by
      have hneg := integral_comp_neg_Ioi (0 : ℝ) f; rw [neg_zero] at hneg; rw [← hneg]
      exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by simp [f, neg_mul],
    show (∫ ω : ℝ, f ω) = Real.pi * Real.exp (-(ε * |x|)) by
      rw [show (γ : ℝ) = ε from rfl] at h1
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]] at hsum; linarith

private theorem tendsto_integral_sin_mul_sokhotskiRealKernel_atTop
    {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω)
      atTop (𝓝 (Real.pi / 2 * Real.exp (-(ε * x)))) := by
  let d : ℝ → ℝ := fun ω ↦ ε ^ 2 * (Real.sin (ω * x) / ω) / (ω ^ 2 + ε ^ 2)
  have hdiff : IntegrableOn d (Ioi 0) := by
    refine ((TauCeti.integrable_inv_sq_add_sq hε.ne').const_mul (ε ^ 2 * x)).integrableOn.mono'
      (by fun_prop : Measurable d).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω0 : 0 < ω)
    have hsin : |Real.sin (ω * x) / ω| ≤ x := by
      rw [abs_div, abs_of_pos hω0, div_le_iff₀ hω0]
      exact Real.abs_sin_le_abs.trans_eq (by rw [abs_of_pos (mul_pos hω0 hx), mul_comm])
    have hden : 0 < ω ^ 2 + ε ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hε), abs_of_pos hden,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (sq_nonneg ε))
      (inv_nonneg.mpr hden.le)
  let G : ℝ → ℝ → ℝ := fun t ω ↦ ε * Real.cos (ω * t) * Real.sokhotskiDeltaKernel ε ω
  have hprod : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (0 : ℝ) x)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mul_prod
        ((Real.integrable_sokhotskiDeltaKernel hε.ne').const_mul ε).integrableOn).mono'
      (((continuous_const.mul (Real.continuous_cos.comp (continuous_snd.mul continuous_fst))).mul
        ((Real.continuous_sokhotskiDeltaKernel hε.ne').comp continuous_snd)).aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [one_mul, Real.norm_eq_abs]
    change |ε * Real.cos (p.2 * p.1) * Real.sokhotskiDeltaKernel ε p.2| ≤
      ε * Real.sokhotskiDeltaKernel ε p.2
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (Real.sokhotskiDeltaKernel_pos hε p.2),
      mul_right_comm]
    exact mul_le_of_le_one_right (mul_nonneg hε.le (Real.sokhotskiDeltaKernel_nonneg hε.le p.2))
      (Real.abs_cos_le_one _)
  have hlhs : (∫ t in Ioc (0 : ℝ) x, ∫ ω in Ioi (0 : ℝ), G t ω) =
      Real.pi / 2 * (1 - Real.exp (-(ε * x))) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by
      rw [show G t = fun ω ↦ ε * (Real.cos (ω * t) * Real.sokhotskiDeltaKernel ε ω) by
          ext ω; simp [G, mul_assoc],
        integral_const_mul, integral_Ioi_cos_mul_sokhotskiDeltaKernel hε t, abs_of_pos ht.1]
      ring : ∀ t ∈ Ioc (0 : ℝ) x, _ = Real.pi / 2 * (ε * Real.exp (-(ε * t)))),
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const_mul]
    have hc := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := 0) (b := x)
      (neg_ne_zero.mpr hε.ne')
    simp only [mul_zero, smul_eq_mul, integral_exp, Real.exp_zero] at hc
    rw [show (∫ t in (0 : ℝ)..x, ε * Real.exp (-(ε * t))) =
        ε * ∫ t in (0 : ℝ)..x, Real.exp (-ε * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf, hc]; field_simp [hε.ne']; ring
  have hrhs : (∫ ω in Ioi (0 : ℝ), ∫ t in Ioc (0 : ℝ) x, G t ω) = ∫ ω in Ioi (0 : ℝ), d ω := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    have hc := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := x) hω.ne'
    simp only [mul_zero, smul_eq_mul, integral_cos, Real.sin_zero, sub_zero] at hc
    rw [← intervalIntegral.integral_of_le hx.le, show (fun t ↦ G t ω) =
        fun t ↦ (ε * Real.sokhotskiDeltaKernel ε ω) * Real.cos (ω * t) by ext t; simp [G]; ring,
      intervalIntegral.integral_const_mul, hc, Real.sokhotskiDeltaKernel_def]; simp only [d]; ring
  have hsub := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hx).sub
    (by rw [← hlhs, MeasureTheory.integral_integral_swap hprod, hrhs]
        exact intervalIntegral_tendsto_integral_Ioi 0 hdiff tendsto_id :
      Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R, d ω) atTop
        (𝓝 (Real.pi / 2 * (1 - Real.exp (-(ε * x))))))
  rw [show Real.pi / 2 - Real.pi / 2 * (1 - Real.exp (-(ε * x))) =
      Real.pi / 2 * Real.exp (-(ε * x)) by ring] at hsub
  refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hint_sin : IntervalIntegrable (fun ω : ℝ ↦ Real.sin (x * ω) / ω) volume 0 R := by
    refine (intervalIntegrable_const (c := x)).mono_fun
      (by fun_prop : Measurable fun ω : ℝ ↦ Real.sin (x * ω) / ω).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
    rcases eq_or_ne ω 0 with rfl | hω; · simp [hx.le]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hω)]
      exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos hx])
  rw [← intervalIntegral.integral_sub hint_sin ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    hR).mpr (hdiff.mono_set Ioc_subset_Ioi_self))]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω _
  have hω0 : ω ≠ 0 := by simpa using hω
  rw [Real.sokhotskiRealKernel_def, mul_comm x ω]; simp only [d]
  field_simp [hω0, (add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos hε)).ne']; ring

/-- **Fourier--Cauchy contour limit**: for every `ε > 0` and every `x ∈ ℝ`,
`lim_{R → ∞} (2 π i)⁻¹ ∫_{-R}^{R} e^{i ω x} / (ω - i ε) dω = U₊(x) e^{-ε x}`. -/
theorem tendsto_fourierCauchySub_atTop {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ω in -R..R, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * sokhotskiKernelSub ε ω)
      atTop (𝓝 ((Real.balancedHeaviside x * Real.exp (-(ε * x)) : ℝ) : ℂ)) := by
  have hcos : Tendsto
      (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω)
      atTop (𝓝 (Real.pi / 2 * Real.exp (-(ε * |x|)))) := by
    rw [← integral_Ioi_cos_mul_sokhotskiDeltaKernel hε x]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrable_cos_mul_sokhotskiDeltaKernel hε x).integrableOn tendsto_id
  have hreal : Tendsto (fun R : ℝ ↦ Real.pi⁻¹ *
        ((∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω) +
          ∫ ω in (0 : ℝ)..R, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω))
      atTop (𝓝 (Real.balancedHeaviside x * Real.exp (-(ε * x)))) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hsin : Tendsto
          (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω)
          atTop (𝓝 (-(Real.pi / 2 * Real.exp (-(ε * -x))))) :=
        (tendsto_integral_sin_mul_sokhotskiRealKernel_atTop hε (neg_pos.mpr hx)).neg.congr
          fun R ↦ by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun ω _ ↦ by
              rw [mul_neg, Real.sin_neg, neg_mul, neg_neg]
      simpa [Real.balancedHeaviside_of_neg hx, abs_of_neg hx] using
        (hsin.add hcos).const_mul Real.pi⁻¹
    · have h := ((by simp : Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
          Real.sin (ω * 0) * Real.sokhotskiRealKernel ε ω) atTop (𝓝 0)).add hcos).const_mul
        Real.pi⁻¹
      rwa [show Real.pi⁻¹ * (0 + Real.pi / 2 * Real.exp (-(ε * |0|))) =
          Real.balancedHeaviside 0 * Real.exp (-(ε * 0)) by
        simp [Real.balancedHeaviside_zero]; field_simp [Real.pi_ne_zero]] at h
    · have h := ((tendsto_integral_sin_mul_sokhotskiRealKernel_atTop hε hx).add hcos).const_mul
        Real.pi⁻¹
      rwa [show Real.pi⁻¹ * (Real.pi / 2 * Real.exp (-(ε * x)) +
          Real.pi / 2 * Real.exp (-(ε * |x|))) = Real.balancedHeaviside x * Real.exp (-(ε * x)) by
        rw [Real.balancedHeaviside_of_pos hx, abs_of_pos hx, one_mul]
        field_simp [Real.pi_ne_zero]; ring] at h
  exact ((Complex.continuous_ofReal.tendsto _).comp hreal).congr fun R ↦
    (fourierCauchySub_eq_real hε x R).symm

/-- Iterated Fourier--Cauchy limit recovering the balanced Heaviside step function `U₊(x)` at
every real point `x`, including the jump point `x = 0`. -/
theorem tendsto_limUnder_fourierCauchySub_nhdsWithin (x : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ limUnder atTop fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ω in -R..R, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * sokhotskiKernelSub ε ω)
      (𝓝[>] 0) (𝓝 (Real.balancedHeaviside x : ℂ)) := by
  have hcont : Continuous fun ε : ℝ ↦
      ((Real.balancedHeaviside x * Real.exp (-(ε * x)) : ℝ) : ℂ) := by fun_prop
  have htend : Tendsto
      (fun ε : ℝ ↦ ((Real.balancedHeaviside x * Real.exp (-(ε * x)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (Real.balancedHeaviside x : ℂ)) := by
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    simp
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ((tendsto_fourierCauchySub_atTop hε x).limUnder_eq).symm

private theorem abs_integral_mul_sin_div_sq_add_sq_le {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    |∫ u in (0 : ℝ)..T, u * Real.sin u / (u ^ 2 + a ^ 2)| ≤ 4 := by
  let f : ℝ → ℝ := fun u ↦ u * Real.sin u / (u ^ 2 + a ^ 2)
  have hcont : Continuous f := (continuous_id.mul Real.continuous_sin).div (by fun_prop) fun u ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos ha)).ne'
  have h01 (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |∫ u in (0 : ℝ)..b, f u| ≤ 1 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := b)
      (f := f) fun u hu ↦ by
        rw [uIoc_of_le hb0] at hu; have hden : 0 < u ^ 2 + a ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hu.1, abs_of_pos hden, div_le_one hden]
        exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hu.1.le).trans
          (by rw [abs_of_pos hu.1, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hb0, one_mul] at hle; exact hle.trans hb1
  rcases le_or_gt T 1 with hle1 | hgt1
  · exact (h01 T hT hle1).trans (by norm_num)
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 T)]
    let p : ℝ → ℝ := fun u ↦ u / (u ^ 2 + a ^ 2)
    let p' : ℝ → ℝ := fun u ↦ (a ^ 2 - u ^ 2) / (u ^ 2 + a ^ 2) ^ 2
    let q : ℝ → ℝ := fun u ↦ -Real.cos u
    have hp'_cont : Continuous p' := (continuous_const.sub (continuous_pow 2)).div
      (((continuous_pow 2).add continuous_const).pow 2) fun u ↦
        pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos ha)).ne'
    have hibp : (∫ u in (1 : ℝ)..T, f u) =
        p T * q T - p 1 * q 1 - ∫ u in (1 : ℝ)..T, p' u * q u := by
      rw [intervalIntegral.integral_congr (g := fun u ↦ p u * Real.sin u)
        fun u _ ↦ by simp [f, p, div_mul_eq_mul_div]]
      exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun u _ ↦ ((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).add_const (a ^ 2))
          (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos ha)).ne').congr_deriv
          (by simp only [p', id_eq, Nat.cast_ofNat]; ring))
        (fun u _ ↦ ((Real.hasDerivAt_cos u).neg).congr_deriv (neg_neg _))
        (hp'_cont.intervalIntegrable 1 T) (Real.continuous_sin.intervalIntegrable 1 T)
    have hbd (u : ℝ) (hu : 1 ≤ u) : |p u * q u| ≤ 1 := by
      have hu0 : 0 < u := lt_of_lt_of_le one_pos hu; have hden : 0 < u ^ 2 + a ^ 2 := by positivity
      simp only [p, q, abs_mul, abs_neg, abs_div, abs_of_pos hu0, abs_of_pos hden]
      calc u / (u ^ 2 + a ^ 2) * |Real.cos u| ≤ u / u ^ 2 * 1 :=
            mul_le_mul (div_le_div_of_nonneg_left hu0.le (sq_pos_of_pos hu0)
              (le_add_of_nonneg_right (sq_nonneg a))) (Real.abs_cos_le_one u) (abs_nonneg _)
              (by positivity)
        _ = u⁻¹ := by field_simp [hu0.ne']
        _ ≤ 1 := inv_le_one_of_one_le₀ hu
    have htail : |∫ u in (1 : ℝ)..T, p' u * q u| ≤ 1 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (μ := volume) (f := fun u ↦ p' u * q u) hgt1.le
      have h2 : (∫ u in (1 : ℝ)..T, |p' u * q u|) ≤ ∫ u in (1 : ℝ)..T, (u ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hgt1.le
          ((hp'_cont.mul Real.continuous_cos.neg).abs.intervalIntegrable 1 T)
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [uIcc_of_le hgt1.le] at hu
            exact ((continuous_pow 2).continuousAt.inv₀
              (pow_ne_zero 2 (by linarith [hu.1]))).continuousWithinAt) fun u hu ↦ ?_
        have hu0 : 0 < u := by linarith [hu.1]
        have hden : 0 < u ^ 2 + a ^ 2 := by positivity
        simp only [p', q, abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hden)]
        calc |a ^ 2 - u ^ 2| / (u ^ 2 + a ^ 2) ^ 2 * |Real.cos u|
            ≤ (a ^ 2 + u ^ 2) / (u ^ 2 + a ^ 2) ^ 2 * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq
                (by rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg u)])) (sq_nonneg _))
                (Real.abs_cos_le_one u) (abs_nonneg _) (by positivity)
          _ = (u ^ 2 + a ^ 2)⁻¹ := by field_simp [hden.ne']; ring
          _ ≤ (u ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hu0) (le_add_of_nonneg_right (sq_nonneg a))
      have h3 : (∫ u in (1 : ℝ)..T, (u ^ 2)⁻¹) = 1 - T⁻¹ := by
        have hz := integral_zpow (a := (1 : ℝ)) (b := T) (n := -2)
          (Or.inr ⟨by norm_num, fun h ↦ by rw [uIcc_of_le hgt1.le] at h; linarith [h.1]⟩)
        rw [show (∫ u in (1 : ℝ)..T, (u ^ 2)⁻¹) = (T⁻¹ - 1) / (-2 + 1) by
          simpa [zpow_neg, zpow_ofNat] using hz]; ring
      linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ T)]
    rw [hibp]
    linarith [abs_add_le (∫ u in (0 : ℝ)..1, f u)
        (p T * q T - p 1 * q 1 - ∫ u in (1 : ℝ)..T, p' u * q u),
      abs_sub (p T * q T - p 1 * q 1) (∫ u in (1 : ℝ)..T, p' u * q u),
      abs_sub (p T * q T) (p 1 * q 1), h01 1 zero_le_one le_rfl, hbd T hgt1.le, hbd 1 le_rfl]

/-- **Uniform Fourier--Cauchy bound**: for all `ε > 0`, `R ≥ 0`, and `x ∈ ℝ`,
`‖(2 π i)⁻¹ ∫_{-R}^{R} e^{i ω x} / (ω - i ε) dω‖ ≤ 1 / 2 + 4 / π`. -/
theorem norm_fourierCauchySub_le {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (x : ℝ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ ω in -R..R, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * sokhotskiKernelSub ε ω‖ ≤
      1 / 2 + 4 / Real.pi := by
  rw [fourierCauchySub_eq_real hε x R, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hcos : |∫ ω in (0 : ℝ)..R, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω| ≤
      Real.pi / 2 := by
    calc _ ≤ ∫ ω in (0 : ℝ)..R, |Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω| :=
            intervalIntegral.abs_integral_le_integral_abs hR
      _ ≤ ∫ ω in (0 : ℝ)..R, Real.sokhotskiDeltaKernel ε ω :=
          intervalIntegral.integral_mono_on hR
            (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
              (Real.continuous_sokhotskiDeltaKernel hε.ne')).abs.intervalIntegrable 0 R)
            ((Real.continuous_sokhotskiDeltaKernel hε.ne').intervalIntegrable 0 R) fun ω _ ↦ by
              rw [abs_mul, abs_of_pos (Real.sokhotskiDeltaKernel_pos hε ω)]
              exact mul_le_of_le_one_left (Real.sokhotskiDeltaKernel_nonneg hε.le ω)
                (Real.abs_cos_le_one _)
      _ = Real.arctan (R / ε) - Real.arctan (0 / ε) := Real.integral_sokhotskiDeltaKernel hε 0 R
      _ ≤ Real.pi / 2 := by
          rw [zero_div, Real.arctan_zero, sub_zero]; exact (Real.arctan_lt_pi_div_two (R / ε)).le
  have hsin_pos {y : ℝ} (hy : 0 < y) :
      |∫ ω in (0 : ℝ)..R, Real.sin (ω * y) * Real.sokhotskiRealKernel ε ω| ≤ 4 := by
    have hc := intervalIntegral.integral_comp_mul_right
      (f := fun u : ℝ ↦ u * Real.sin u / (u ^ 2 + (ε * y) ^ 2)) (a := 0) (b := R) hy.ne'
    rw [zero_mul, smul_eq_mul] at hc
    rw [show (∫ ω in (0 : ℝ)..R, Real.sin (ω * y) * Real.sokhotskiRealKernel ε ω) =
        ∫ u in (0 : ℝ)..(R * y), u * Real.sin u / (u ^ 2 + (ε * y) ^ 2) by
      rw [← show y * (∫ ω in (0 : ℝ)..R, ω * y * Real.sin (ω * y) / ((ω * y) ^ 2 + (ε * y) ^ 2)) =
          ∫ u in (0 : ℝ)..(R * y), u * Real.sin u / (u ^ 2 + (ε * y) ^ 2) by
        rw [hc, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul],
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [Real.sokhotskiRealKernel_def]
      field_simp [hy.ne', (by positivity : ω ^ 2 + ε ^ 2 ≠ 0),
        (by positivity : (ω * y) ^ 2 + (ε * y) ^ 2 ≠ 0)]]
    exact abs_integral_mul_sin_div_sq_add_sq_le (mul_pos hε hy) (mul_nonneg hR hy.le)
  have hsin : |∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω| ≤ 4 := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [show (∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω) =
          -(∫ ω in (0 : ℝ)..R, Real.sin (ω * (-x)) * Real.sokhotskiRealKernel ε ω) by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun ω _ ↦ by
          rw [mul_neg, Real.sin_neg, neg_mul, neg_neg], abs_neg]; exact hsin_pos (neg_pos.mpr hx)
    · simp
    · exact hsin_pos hx
  calc Real.pi⁻¹ * |(∫ ω in (0 : ℝ)..R, Real.sin (ω * x) * Real.sokhotskiRealKernel ε ω) +
          ∫ ω in (0 : ℝ)..R, Real.cos (ω * x) * Real.sokhotskiDeltaKernel ε ω|
      ≤ Real.pi⁻¹ * (4 + Real.pi / 2) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsin hcos))
          (inv_nonneg.mpr Real.pi_pos.le)
    _ = 1 / 2 + 4 / Real.pi := by field_simp [Real.pi_ne_zero]; ring

end FourierCauchyLimits

section QuadraticPhaseLimits

private theorem norm_exp_I_mul_sq (c ω : ℝ) :
    ‖Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)‖ = 1 := by
  rw [show Complex.I * (c : ℂ) * (ω : ℂ) ^ 2 = ((c * ω ^ 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_I_mul_sq_eq (c ω : ℝ) :
    Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) =
      (Real.cos (c * ω ^ 2) : ℂ) - (Real.sin (c * ω ^ 2) : ℂ) * Complex.I := by
  rw [show -(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) = ((-(c * ω ^ 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

private theorem integrableOn_Ioi_inv_sq : IntegrableOn (fun ω : ℝ ↦ (ω ^ 2)⁻¹) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos).congr_fun
    (fun ω (hω : 1 < ω) ↦ by
      dsimp only
      rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]) measurableSet_Ioi

private noncomputable def quadFactor (c ε ω : ℝ) : ℂ :=
  (2 * Complex.I * (c : ℂ) * (ω : ℂ))⁻¹ * sokhotskiKernelSub ε ω

private noncomputable def quadFactorDeriv (c ε ω : ℝ) : ℂ :=
  -(2 * (ω : ℂ) - Complex.I * (ε : ℂ)) /
    (2 * Complex.I * (c : ℂ) * (ω : ℂ) ^ 2 * ((ω : ℂ) - Complex.I * (ε : ℂ)) ^ 2)

private theorem ofReal_sub_I_mul_ne_zero {ω : ℝ} (hω : ω ≠ 0) (ε : ℝ) :
    ((ω : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := fun h ↦ hω <| by simpa using congrArg Complex.re h

private theorem continuousOn_quadFactor {c : ℝ} (hc : c ≠ 0) (ε : ℝ) :
    ContinuousOn (quadFactor c ε) (Ici 1) :=
  (ContinuousOn.inv₀ (by fun_prop) fun ω (hω : 1 ≤ ω) ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc)) (Complex.ofReal_ne_zero.mpr (by linarith))).mul
    (ContinuousOn.inv₀ (by fun_prop) fun ω (hω : 1 ≤ ω) ↦ ofReal_sub_I_mul_ne_zero (by linarith) ε)

private theorem continuousOn_quadFactorDeriv {c : ℝ} (hc : c ≠ 0) (ε : ℝ) :
    ContinuousOn (quadFactorDeriv c ε) (Ici 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun ω (hω : 1 ≤ ω) ↦ by
    have hω0 : ω ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω0)))
      (pow_ne_zero 2 (ofReal_sub_I_mul_ne_zero hω0 ε))

private theorem hasDerivAt_quadFactor {c ε ω : ℝ} (hc : c ≠ 0) (hω : 0 < ω) :
    HasDerivAt (quadFactor c ε) (quadFactorDeriv c ε ω) ω := by
  have hd_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ω := (hasDerivAt_id ω).ofReal_comp
  have hd_prod : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) - Complex.I * (ε : ℂ)))
      (2 * (ω : ℂ) - Complex.I * (ε : ℂ)) ω :=
    (hd_id.mul (hd_id.sub_const _)).congr_deriv (by ring)
  have hne : (ω : ℂ) * ((ω : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') (ofReal_sub_I_mul_ne_zero hω.ne' ε)
  rw [show quadFactor c ε = fun t : ℝ ↦
      (2 * Complex.I * (c : ℂ))⁻¹ * ((t : ℂ) * ((t : ℂ) - Complex.I * (ε : ℂ)))⁻¹ by
    ext t; rw [quadFactor, sokhotskiKernelSub_def, mul_inv, mul_assoc, ← mul_inv]]
  exact ((hd_prod.inv hne).const_mul (2 * Complex.I * (c : ℂ))⁻¹).congr_deriv (by
    rw [quadFactorDeriv]; field_simp [Complex.ofReal_ne_zero.mpr hc, Complex.I_ne_zero, hne])

private theorem norm_quadFactor_le {c ε ω : ℝ} (hω : 0 < ω) :
    ‖quadFactor c ε ω‖ ≤ (2 * |c| * ω ^ 2)⁻¹ := by
  rw [quadFactor, norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hω]
  calc (2 * |c| * ω)⁻¹ * ‖sokhotskiKernelSub ε ω‖ ≤ (2 * |c| * ω)⁻¹ * |ω|⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_sokhotskiKernelSub_le_inv_abs hω.ne') (by positivity)
    _ = (2 * |c| * ω ^ 2)⁻¹ := by rw [abs_of_pos hω, ← mul_inv]; ring_nf

private theorem norm_quadFactorDeriv_le {c ε ω : ℝ} (hc : c ≠ 0) (hω : 1 ≤ ω) :
    ‖quadFactorDeriv c ε ω‖ ≤ (2 + |ε|) / (2 * |c|) * (ω ^ 3)⁻¹ := by
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω
  rw [quadFactorDeriv, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω0]
  have hnum : ‖2 * (ω : ℂ) - Complex.I * (ε : ℂ)‖ ≤ (2 + |ε|) * ω :=
    (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω0]
      nlinarith [abs_nonneg ε])
  have hsub : ω ^ 2 ≤ ‖(ω : ℂ) - Complex.I * (ε : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sq_nonneg ε]
  calc _ ≤ ((2 + |ε|) * ω) / (2 * |c| * ω ^ 2 * ω ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = (2 + |ε|) / (2 * |c|) * (ω ^ 3)⁻¹ := by field_simp [abs_ne_zero.mpr hc, hω0.ne']

/-- Shared IBP-at-infinity engine for half-line quadratic-phase integrals. -/
private theorem tendsto_quadPhase_mul_atTop {c ε : ℝ} (hc : c ≠ 0) {g g' : ℝ → ℂ}
    (hcont : Continuous fun ω : ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω * g ω)
    (hg : ContinuousOn g (Ici 1)) (hg' : ContinuousOn g' (Ici 1))
    (hderiv : ∀ ω, 1 ≤ ω → HasDerivAt g (g' ω) ω)
    (hbd : Tendsto (fun R : ℝ ↦ quadFactor c ε R * g R *
      Complex.exp (Complex.I * (c : ℂ) * (R : ℂ) ^ 2)) atTop (𝓝 0))
    (htail : IntegrableOn (fun ω : ℝ ↦
      (quadFactorDeriv c ε ω * g ω + quadFactor c ε ω * g' ω) *
        Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) (Ioi 1)) :
    Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
        Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω * g ω) atTop
      (𝓝 ((∫ ω in (0 : ℝ)..1,
          Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω * g ω) -
        quadFactor c ε 1 * g 1 * Complex.exp (Complex.I * (c : ℂ) * (1 : ℂ) ^ 2) -
        ∫ ω in Ioi (1 : ℝ), (quadFactorDeriv c ε ω * g ω + quadFactor c ε ω * g' ω) *
          Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2))) := by
  let I01 : ℂ := ∫ ω in (0 : ℝ)..1,
    Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω * g ω
  let B1 : ℂ := quadFactor c ε 1 * g 1 * Complex.exp (Complex.I * (c : ℂ) * (1 : ℂ) ^ 2)
  let tail : ℝ → ℂ := fun ω ↦ (quadFactorDeriv c ε ω * g ω + quadFactor c ε ω * g' ω) *
    Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)
  have hlim : Tendsto (fun R : ℝ ↦ I01 + (quadFactor c ε R * g R *
        Complex.exp (Complex.I * (c : ℂ) * (R : ℂ) ^ 2) - B1 - ∫ ω in (1 : ℝ)..R, tail ω))
      atTop (𝓝 (I01 + (0 - B1 - ∫ ω in Ioi (1 : ℝ), tail ω))) :=
    tendsto_const_nhds.add ((hbd.sub tendsto_const_nhds).sub
      (intervalIntegral_tendsto_integral_Ioi 1 htail tendsto_id))
  rw [show I01 + (0 - B1 - ∫ ω in Ioi (1 : ℝ), tail ω) =
      I01 - B1 - ∫ ω in Ioi (1 : ℝ), tail ω by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 R)]
  congr 1
  have hu'_cont : ContinuousOn (fun ω : ℝ ↦ quadFactorDeriv c ε ω * g ω +
      quadFactor c ε ω * g' ω) (uIcc 1 R) := by
    rw [uIcc_of_le hR]
    exact (((continuousOn_quadFactorDeriv hc ε).mul hg).add
      ((continuousOn_quadFactor hc ε).mul hg')).mono Icc_subset_Ici_self
  have hu : ∀ ω ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ quadFactor c ε x * g x)
      (quadFactorDeriv c ε ω * g ω + quadFactor c ε ω * g' ω) ω := fun ω hω ↦ by
    rw [uIcc_of_le hR] at hω
    exact (hasDerivAt_quadFactor hc (by linarith [hω.1])).mul (hderiv ω hω.1)
  have hv : ∀ ω ∈ uIcc (1 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (t : ℂ) ^ 2))
        (2 * Complex.I * (c : ℂ) * (ω : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) ω :=
    fun ω _ ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ω := (hasDerivAt_id ω).ofReal_comp
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (ω : ℂ)) ω :=
        ((h.mul h).congr_of_eventuallyEq (.of_forall fun t ↦ sq (t : ℂ))).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_exp _).comp ω (hsq.const_mul (Complex.I * (c : ℂ)))).congr_deriv
        (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_cont.intervalIntegrable
    ((by fun_prop : Continuous fun ω : ℝ ↦ 2 * Complex.I * (c : ℂ) * (ω : ℂ) *
      Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)).intervalIntegrable 1 R)
  rw [Complex.ofReal_one] at hibp; rw [← hibp]
  refine intervalIntegral.integral_congr fun ω hω ↦ ?_
  rw [uIcc_of_le hR] at hω; rw [quadFactor]
  field_simp [Complex.ofReal_ne_zero.mpr hc,
    Complex.ofReal_ne_zero.mpr (by linarith [hω.1] : ω ≠ 0), Complex.I_ne_zero]

/-- **Half-line quadratic-phase Cauchy integral convergence**: for every `c ≠ 0` and `ε ≠ 0`,
`∫_0^R e^{i c ω^2} / (ω - i ε) dω` converges to a finite complex limit as `R → ∞`. -/
theorem tendsto_quadPhaseCauchySub_atTop {c ε : ℝ} (hc : c ≠ 0) (hε : ε ≠ 0) :
    ∃ z : ℂ, Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
        Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω)
      atTop (𝓝 z) := by
  have hcont : Continuous fun ω : ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) * sokhotskiKernelSub ε ω * (1 : ℂ) :=
    ((by fun_prop : Continuous fun ω : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)).mul
      (continuous_sokhotskiKernelSub hε)).mul continuous_const
  have hbd : Tendsto (fun R : ℝ ↦ quadFactor c ε R * 1 *
      Complex.exp (Complex.I * (c : ℂ) * (R : ℂ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity : 0 < 2 * |c|)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [mul_one, norm_mul, norm_exp_I_mul_sq, mul_one]; exact norm_quadFactor_le hR
  have htail : IntegrableOn (fun ω : ℝ ↦ (quadFactorDeriv c ε ω * 1 + quadFactor c ε ω * 0) *
      Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) (Ioi 1) := by
    refine (integrableOn_Ioi_inv_sq.const_mul ((2 + |ε|) / (2 * |c|))).mono'
      ((((((continuousOn_quadFactorDeriv hc ε).mul continuousOn_const).add
        ((continuousOn_quadFactor hc ε).mul continuousOn_const)).mul
        (by fun_prop : Continuous fun ω : ℝ ↦
          Complex.exp (Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)).continuousOn).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 1 < ω)
    rw [mul_one, mul_zero, add_zero, norm_mul, norm_exp_I_mul_sq, mul_one]
    exact (norm_quadFactorDeriv_le hc hω.le).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by positivity))
  exact ⟨_, (tendsto_quadPhase_mul_atTop hc hcont continuousOn_const continuousOn_const
    (fun ω _ ↦ hasDerivAt_const ω 1) hbd htail).congr fun R ↦ by simp only [mul_one]⟩

private theorem abs_sin_mul_div_bound {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    |a * Real.sin u / (u * (u + a))| ≤ max 2 (2 * a) * (1 + u ^ 2)⁻¹ := by
  have hden : 0 < u * (u + a) := by positivity
  rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hden]
  rcases le_or_gt u 1 with hu1 | hu1
  · calc a * |Real.sin u| / (u * (u + a)) ≤ a * |u| / (u * (u + a)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs ha.le) hden.le
      _ = a / (u + a) := by rw [abs_of_pos hu]; field_simp [hu.ne']
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      _ ≤ 2 * (1 + u ^ 2)⁻¹ := by rw [le_mul_inv_iff₀ (by positivity)]; nlinarith
      _ ≤ max 2 (2 * a) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc a * |Real.sin u| / (u * (u + a)) ≤ a * 1 / (u * u) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) ha.le) (by positivity) (by nlinarith)
      _ = a / u ^ 2 := by ring
      _ ≤ (2 * a) * (1 + u ^ 2)⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hu), mul_right_comm, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          have hu2 : 1 < u ^ 2 := by nlinarith
          nlinarith
      _ ≤ max 2 (2 * a) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem im_quadPhaseCauchySub_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (limUnder atTop fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
      Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) * sokhotskiKernelSub ε ω).im =
      (∫ t in Ioi (0 : ℝ), Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹) -
        (1 / 2) * (Real.pi / 2 -
          ∫ u in Ioi (0 : ℝ), c * ε ^ 2 * Real.sin u / (u * (u + c * ε ^ 2))) := by
  obtain ⟨z, hz⟩ := tendsto_quadPhaseCauchySub_atTop (c := -c) (neg_ne_zero.mpr hc.ne') hε.ne'
  have hz' : Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
      Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) * sokhotskiKernelSub ε ω) atTop (𝓝 z) :=
    hz.congr fun R ↦ intervalIntegral.integral_congr fun ω _ ↦ by push_cast; ring_nf
  rw [hz'.limUnder_eq]
  have hcos_cont : Continuous fun ω : ℝ ↦ Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω :=
    (Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))).mul
      (Real.continuous_sokhotskiDeltaKernel hε.ne')
  have hsin_cont : Continuous fun ω : ℝ ↦ Real.sin (c * ω ^ 2) * Real.sokhotskiRealKernel ε ω :=
    (Real.continuous_sin.comp (continuous_const.mul (continuous_pow 2))).mul
      (Real.continuous_sokhotskiRealKernel hε.ne')
  have hcos_int : IntegrableOn (fun ω : ℝ ↦
      Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω) (Ioi 0) :=
    (Real.integrable_sokhotskiDeltaKernel hε.ne').integrableOn.mono'
      hcos_cont.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sokhotskiDeltaKernel_pos hε ω)]
        exact mul_le_of_le_one_left (Real.sokhotskiDeltaKernel_nonneg hε.le ω)
          (Real.abs_cos_le_one _))
  have hcos_chg : (∫ ω in Ioi (0 : ℝ), Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω) =
      ∫ t in Ioi (0 : ℝ), Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹ := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun ω : ℝ ↦ Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω) 0 hε
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [← show ε * (∫ t in Ioi (0 : ℝ),
        Real.cos (c * (ε * t) ^ 2) * Real.sokhotskiDeltaKernel ε (ε * t)) =
        ∫ ω in Ioi (0 : ℝ), Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul], ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.sokhotskiDeltaKernel_def, show c * (ε * t) ^ 2 = c * ε ^ 2 * t ^ 2 by ring]
    field_simp [hε.ne', (by positivity : (ε * t) ^ 2 + ε ^ 2 ≠ 0),
      (by positivity : 1 + t ^ 2 ≠ 0)]; ring
  set a : ℝ := c * ε ^ 2; have ha : 0 < a := by positivity
  have hrem_int : IntegrableOn (fun u : ℝ ↦ a * Real.sin u / (u * (u + a))) (Ioi 0) := by
    refine (integrable_inv_one_add_sq.const_mul (max 2 (2 * a))).integrableOn.mono'
      (by fun_prop : Measurable fun u : ℝ ↦ _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact abs_sin_mul_div_bound ha hu
  have hquad_atTop : Tendsto (fun R : ℝ ↦ c * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
  have hsin_lim : Tendsto (fun R : ℝ ↦
      ∫ ω in (0 : ℝ)..R, Real.sin (c * ω ^ 2) * Real.sokhotskiRealKernel ε ω) atTop
      (𝓝 ((1 / 2) * (Real.pi / 2 - ∫ u in Ioi (0 : ℝ), a * Real.sin u / (u * (u + a))))) := by
    refine (((TauCeti.Contour.tendsto_integral_sin_div_atTop.comp hquad_atTop).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hrem_int hquad_atTop)).const_mul (1 / 2 : ℝ)).congr'
      ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hchg := intervalIntegral.integral_comp_mul_deriv''
      (f := fun ω : ℝ ↦ c * ω ^ 2) (f' := fun ω : ℝ ↦ 2 * c * ω)
      (g := fun u : ℝ ↦ Real.sin u / (u + a)) (a := 0) (b := R)
      (by fun_prop : Continuous fun ω : ℝ ↦ c * ω ^ 2).continuousOn
      (fun ω _ ↦ ((hasDerivAt_pow 2 ω).const_mul c).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring) |>.hasDerivWithinAt)
      (by fun_prop : Continuous fun ω : ℝ ↦ 2 * c * ω).continuousOn
      (ContinuousOn.div Real.continuous_sin.continuousOn (by fun_prop) fun u hu ↦ by
        obtain ⟨ω, _, rfl⟩ := hu; positivity)
    simp only [sq, mul_zero] at hchg
    rw [show (∫ ω in (0 : ℝ)..R, Real.sin (c * ω ^ 2) * Real.sokhotskiRealKernel ε ω) =
        (1 / 2) * ∫ u in (0 : ℝ)..(c * R ^ 2), Real.sin u / (u + a) by
      rw [show c * R ^ 2 = c * (R * R) by ring, ← hchg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.sokhotskiRealKernel_def, show ω * ω = ω ^ 2 by ring]
      field_simp [hc.ne', (by positivity : ω ^ 2 + ε ^ 2 ≠ 0),
        (by positivity : c * ω ^ 2 + a ≠ 0)]; ring]
    congr 1; have hcR : 0 ≤ c * R ^ 2 := by positivity
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u / u) volume 0 (c * R ^ 2) := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (by fun_prop : Measurable fun u : ℝ ↦ Real.sin u / u).aestronglyMeasurable
        (.of_forall fun u ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, norm_one]
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [abs_div, div_le_one (abs_pos.mpr hu)]; exact Real.abs_sin_le_abs
    dsimp only [Function.comp_apply]
    rw [← intervalIntegral.integral_sub hint1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hcR).mpr (hrem_int.mono_set Ioc_subset_Ioi_self))]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hcR] at hu; field_simp [hu.1.ne', (add_pos hu.1 ha).ne']; ring
  have hcos_lim : Tendsto (fun R : ℝ ↦
      ∫ ω in (0 : ℝ)..R, Real.cos (c * ω ^ 2) * Real.sokhotskiDeltaKernel ε ω) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹)) := by
    rw [← hcos_chg]; exact intervalIntegral_tendsto_integral_Ioi 0 hcos_int tendsto_id
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto z).comp hz')
    ((hcos_lim.sub hsin_lim).congr fun R ↦ ?_)
  have hcont_c : Continuous fun ω : ℝ ↦
      Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) * sokhotskiKernelSub ε ω :=
    (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2))).mul (continuous_sokhotskiKernelSub hε.ne')
  have him_eq := Complex.imCLM.intervalIntegral_comp_comm
    (hcont_c.intervalIntegrable (μ := volume) 0 R)
  dsimp only [Complex.imCLM_apply] at him_eq; dsimp only [Function.comp_apply]
  rw [← him_eq, ← intervalIntegral.integral_sub (hcos_cont.intervalIntegrable 0 R)
    (hsin_cont.intervalIntegrable 0 R)]
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [exp_neg_I_mul_sq_eq, sokhotskiKernelSub_eq_add]
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, sub_zero, zero_add, add_zero, zero_sub]; ring

/-- **Half-line quadratic-phase Sokhotski--Plemelj imaginary limit**: for every `c > 0`,
`lim_{ε → 0⁺} Im (lim_{R → ∞} ∫_0^R e^{-i c ω^2} / (ω - i ε) dω) = π / 4`. -/
theorem tendsto_im_quadPhaseCauchySub_nhdsWithin {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun ε : ℝ ↦ (limUnder atTop fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R,
        Complex.exp (-(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2)) * sokhotskiKernelSub ε ω).im)
      (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
  have hdct1 : Tendsto (fun ε : ℝ ↦
      ∫ t in Ioi (0 : ℝ), Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹)
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    rw [show Real.pi / 2 = ∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ by
      rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun ε ↦ ((Real.continuous_cos.comp
        (continuous_const.mul (continuous_pow 2))).mul
        (Continuous.inv₀ (by fun_prop) fun t ↦
          (by positivity : 1 + t ^ 2 ≠ 0))).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + t ^ 2))]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2))
          (Real.abs_cos_le_one _))
      integrable_inv_one_add_sq.integrableOn
      (Eventually.of_forall fun t ↦ by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hdct2 : Tendsto (fun ε : ℝ ↦
      ∫ u in Ioi (0 : ℝ), c * ε ^ 2 * Real.sin u / (u * (u + c * ε ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ 2 * (1 + u ^ 2)⁻¹)
      (Eventually.of_forall fun ε ↦ (by fun_prop : Measurable fun u : ℝ ↦
        c * ε ^ 2 * Real.sin u / (u * (u + c * ε ^ 2))).aestronglyMeasurable)
      ?_ (integrable_inv_one_add_sq.const_mul 2).integrableOn ?_
    · filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (inv_pos.mpr hc))] with ε hε
      have hεpos : 0 < ε := hε.1
      have ha_le : c * ε ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [hε.1, Real.sqrt_nonneg c⁻¹]) hε.2.le
        rw [Real.sq_sqrt (inv_nonneg.mpr hc.le)] at h
        exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_inv_cancel₀ hc.ne')
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, ← show max 2 (2 * (c * ε ^ 2)) = 2 from max_eq_left (by linarith)]
      exact abs_sin_mul_div_bound (by positivity) hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hcont : ContinuousAt (fun ε : ℝ ↦ c * ε ^ 2 * Real.sin u / (u * (u + c * ε ^ 2))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hu.ne'])
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at hdct2
  have hcomb : Tendsto (fun ε : ℝ ↦
      (∫ t in Ioi (0 : ℝ), Real.cos (c * ε ^ 2 * t ^ 2) * (1 + t ^ 2)⁻¹) -
        (1 / 2) * (Real.pi / 2 -
          ∫ u in Ioi (0 : ℝ), c * ε ^ 2 * Real.sin u / (u * (u + c * ε ^ 2))))
      (𝓝[>] 0) (𝓝 (Real.pi / 2 - (1 / 2) * (Real.pi / 2 - 0))) :=
    hdct1.sub ((tendsto_const_nhds.sub hdct2).const_mul (1 / 2 : ℝ))
  rw [show Real.pi / 2 - 1 / 2 * (Real.pi / 2 - 0) = Real.pi / 4 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (im_quadPhaseCauchySub_eq hc hε).symm

private noncomputable def innerQuadPhase (c₂ ε ω : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..ω, (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t

private theorem norm_innerQuadIntegrand_le (c₂ ε t : ℝ) :
    ‖(Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t‖ ≤
      |c₂| * |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [norm_mul, show Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2 = Complex.I * ((c₂ * t ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
    have h1 : ‖Complex.exp (Complex.I * ((c₂ * t ^ 2 : ℝ) : ℂ)) - 1‖ ≤ |c₂ * t ^ 2| := by
      rw [← Real.norm_eq_abs]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    calc _ ≤ |c₂ * t ^ 2| * |t|⁻¹ :=
          mul_le_mul h1 (norm_sokhotskiKernelSub_le_inv_abs ht) (norm_nonneg _) (abs_nonneg _)
      _ = |c₂| * |t| := by rw [abs_mul, abs_pow]; field_simp [abs_ne_zero.mpr ht]

private theorem norm_innerQuadIntegrand_le_two_div {t : ℝ} (ht : 0 < t) (c₂ ε : ℝ) :
    ‖(Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t‖ ≤ 2 / t := by
  rw [norm_mul]
  have h1 : ‖Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_exp_I_mul_sq, norm_one]; norm_num)
  calc _ ≤ 2 * |t|⁻¹ :=
        mul_le_mul h1 (norm_sokhotskiKernelSub_le_inv_abs ht.ne') (norm_nonneg _) (by norm_num)
    _ = 2 / t := by rw [abs_of_pos ht, div_eq_mul_inv]

private theorem continuous_innerQuadIntegrand (c₂ ε : ℝ) :
    Continuous fun t : ℝ ↦
      (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t := by
  by_cases hε : ε = 0
  · subst hε; rw [continuous_iff_continuousAt]; intro t
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, Complex.exp_zero,
        sub_self, zero_mul]
      exact squeeze_zero_norm (fun u ↦ norm_innerQuadIntegrand_le c₂ 0 u)
        (by simpa using tendsto_const_nhds (x := |c₂|).mul ((continuous_abs (G := ℝ)).tendsto 0))
    · refine ContinuousAt.mul (by fun_prop) ?_
      rw [show sokhotskiKernelSub 0 = fun u : ℝ ↦ (u : ℂ)⁻¹ from
        funext fun u ↦ by simp [sokhotskiKernelSub_def]]
      exact Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr ht)
  · exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1).mul (continuous_sokhotskiKernelSub hε)

private theorem norm_innerQuadPhase_le_abs_sq (c₂ ε ω : ℝ) :
    ‖innerQuadPhase c₂ ε ω‖ ≤ |c₂| * |ω| ^ 2 := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |c₂| * |ω|) (a := 0) (b := ω)
    (f := fun t : ℝ ↦ (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) *
      sokhotskiKernelSub ε t) fun t ht ↦ by
      have htabs : |t| ≤ |ω| := by
        rcases le_total 0 ω with h0 | h0
        · rw [uIoc_of_le h0] at ht; rw [abs_of_pos ht.1, abs_of_nonneg h0]; exact ht.2
        · rw [uIoc_of_ge h0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
      exact (norm_innerQuadIntegrand_le c₂ ε t).trans
        (mul_le_mul_of_nonneg_left htabs (abs_nonneg _))
  simpa [innerQuadPhase, sq, mul_assoc] using hle

private theorem norm_innerQuadPhase_le_linear {ω : ℝ} (hω : 1 ≤ ω) (c₂ ε : ℝ) :
    ‖innerQuadPhase c₂ ε ω‖ ≤ (|c₂| + 2) * ω := by
  have hcont := continuous_innerQuadIntegrand c₂ ε
  rw [innerQuadPhase, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 ω)]
  have h1 : ‖∫ t in (0 : ℝ)..1,
      (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t‖ ≤ |c₂| := by
    simpa [innerQuadPhase] using norm_innerQuadPhase_le_abs_sq c₂ ε 1
  have h2 : ‖∫ t in (1 : ℝ)..ω,
      (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε t‖ ≤
      2 * (ω - 1) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) (a := 1) (b := ω)
      (f := fun t : ℝ ↦ (Complex.exp (Complex.I * (c₂ : ℂ) * (t : ℂ) ^ 2) - 1) *
        sokhotskiKernelSub ε t) fun t ht ↦ by
        rw [uIoc_of_le hω] at ht
        have ht0 : 0 < t := lt_trans one_pos ht.1
        exact (norm_innerQuadIntegrand_le_two_div ht0 c₂ ε).trans
          ((div_le_iff₀ ht0).mpr (by linarith [ht.1]))
    rwa [abs_of_nonneg (sub_nonneg.mpr hω)] at hle
  calc _ ≤ |c₂| + 2 * (ω - 1) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (|c₂| + 2) * ω := by nlinarith [abs_nonneg c₂]

private theorem hasDerivAt_innerQuadPhase (c₂ ε ω : ℝ) :
    HasDerivAt (innerQuadPhase c₂ ε)
      ((Complex.exp (Complex.I * (c₂ : ℂ) * (ω : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε ω) ω :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_innerQuadIntegrand c₂ ε).intervalIntegrable 0 ω)
    ((continuous_innerQuadIntegrand c₂ ε).stronglyMeasurableAtFilter volume (𝓝 ω))
    (continuous_innerQuadIntegrand c₂ ε).continuousAt

private theorem continuous_outerNestedIntegrand (c₁ c₂ ε : ℝ) :
    Continuous fun ω₄ : ℝ ↦ Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) *
      sokhotskiKernelSub ε ω₄ * innerQuadPhase c₂ ε ω₄ := by
  have hg : Continuous (innerQuadPhase c₂ ε) :=
    continuous_iff_continuousAt.mpr fun ω ↦ (hasDerivAt_innerQuadPhase c₂ ε ω).continuousAt
  by_cases hε : ε = 0
  · subst hε; rw [continuous_iff_continuousAt]; intro ω
    by_cases hω : ω = 0
    · subst hω; rw [ContinuousAt]
      simp only [innerQuadPhase, intervalIntegral.integral_same, mul_zero]
      refine squeeze_zero_norm (fun t ↦ ?_)
        (by simpa using tendsto_const_nhds (x := |c₂|).mul ((continuous_abs (G := ℝ)).tendsto 0))
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [norm_mul, norm_mul, norm_exp_I_mul_sq, one_mul]
        calc _ ≤ |t|⁻¹ * (|c₂| * |t| ^ 2) :=
              mul_le_mul (norm_sokhotskiKernelSub_le_inv_abs ht0)
                (norm_innerQuadPhase_le_abs_sq c₂ 0 t) (norm_nonneg _) (by positivity)
          _ = |c₂| * |t| := by field_simp [abs_ne_zero.mpr ht0]
    · refine ((by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (Complex.I * (c₁ : ℂ) * (u : ℂ) ^ 2)).continuousAt.mul ?_).mul
        hg.continuousAt
      rw [show sokhotskiKernelSub 0 = fun u : ℝ ↦ (u : ℂ)⁻¹ from
        funext fun u ↦ by simp [sokhotskiKernelSub_def]]
      exact Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hω)
  · exact ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * (c₁ : ℂ) * (u : ℂ) ^ 2)).mul
      (continuous_sokhotskiKernelSub hε)).mul hg

private theorem tendsto_sokhotskiKernelSub_nhdsWithin {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun ε : ℝ ↦ sokhotskiKernelSub ε ω) (𝓝[>] 0) (𝓝 (sokhotskiKernelSub 0 ω)) :=
  ((ContinuousAt.sub continuousAt_const
    (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).inv₀
    (by simpa using Complex.ofReal_ne_zero.mpr hω) :
      ContinuousAt (fun ε : ℝ ↦ sokhotskiKernelSub ε ω) 0).tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_innerQuadPhase_nhdsWithin (c₂ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    Tendsto (fun ε : ℝ ↦ innerQuadPhase c₂ ε ω) (𝓝[>] 0) (𝓝 (innerQuadPhase c₂ 0 ω)) := by
  simp only [innerQuadPhase, intervalIntegral.integral_of_le hω]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |c₂| * ω)
    (Eventually.of_forall fun ε ↦ (continuous_innerQuadIntegrand c₂ ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (norm_innerQuadIntegrand_le c₂ ε t).trans
        (by rw [abs_of_pos ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact tendsto_const_nhds.mul (tendsto_sokhotskiKernelSub_nhdsWithin ht.1.ne')

private noncomputable def nestedTail (c₁ c₂ ε ω : ℝ) : ℂ :=
  (quadFactorDeriv c₁ ε ω * innerQuadPhase c₂ ε ω +
    quadFactor c₁ ε ω *
      ((Complex.exp (Complex.I * (c₂ : ℂ) * (ω : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε ω)) *
    Complex.exp (Complex.I * (c₁ : ℂ) * (ω : ℂ) ^ 2)

private theorem norm_nestedTail_le {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ ε : ℝ) {ω : ℝ} (hω : 1 ≤ ω) :
    ‖nestedTail c₁ c₂ ε ω‖ ≤ ((2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) + |c₁|⁻¹) * (ω ^ 2)⁻¹ := by
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω; have hc1 : |c₁| ≠ 0 := abs_ne_zero.mpr hc₁
  rw [nestedTail, norm_mul, norm_exp_I_mul_sq, mul_one]
  have h1 : ‖quadFactorDeriv c₁ ε ω * innerQuadPhase c₂ ε ω‖ ≤
      (2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) * (ω ^ 2)⁻¹ := by
    rw [norm_mul]
    calc _ ≤ ((2 + |ε|) / (2 * |c₁|) * (ω ^ 3)⁻¹) * ((|c₂| + 2) * ω) :=
            mul_le_mul (norm_quadFactorDeriv_le hc₁ hω) (norm_innerQuadPhase_le_linear hω c₂ ε)
              (norm_nonneg _) (by positivity)
      _ = (2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) * (ω ^ 2)⁻¹ := by field_simp [hc1, hω0.ne']
  have h2 : ‖quadFactor c₁ ε ω *
      ((Complex.exp (Complex.I * (c₂ : ℂ) * (ω : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε ω)‖ ≤
      |c₁|⁻¹ * (ω ^ 2)⁻¹ := by
    rw [norm_mul]
    calc _ ≤ (2 * |c₁| * ω ^ 2)⁻¹ * (2 / ω) :=
            mul_le_mul (norm_quadFactor_le hω0) (norm_innerQuadIntegrand_le_two_div hω0 c₂ ε)
              (norm_nonneg _) (by positivity)
      _ = |c₁|⁻¹ * (ω ^ 3)⁻¹ := by field_simp [hc1, hω0.ne']
      _ ≤ |c₁|⁻¹ * (ω ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith)) (by positivity)
  calc _ ≤ (2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) * (ω ^ 2)⁻¹ + |c₁|⁻¹ * (ω ^ 2)⁻¹ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ((2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) + |c₁|⁻¹) * (ω ^ 2)⁻¹ := by ring

private theorem continuousOn_nestedTail {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ ε : ℝ) :
    ContinuousOn (nestedTail c₁ c₂ ε) (Ici 1) := by
  have hg : Continuous (innerQuadPhase c₂ ε) :=
    continuous_iff_continuousAt.mpr fun ω ↦ (hasDerivAt_innerQuadPhase c₂ ε ω).continuousAt
  exact (((continuousOn_quadFactorDeriv hc₁ ε).mul hg.continuousOn).add
    ((continuousOn_quadFactor hc₁ ε).mul (continuous_innerQuadIntegrand c₂ ε).continuousOn)).mul
    (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (Complex.I * (c₁ : ℂ) * (ω : ℂ) ^ 2)).continuousOn

private theorem tendsto_nestedQuadPhaseSub_explicit {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ ε : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
        Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub ε ω₄ *
          innerQuadPhase c₂ ε ω₄) atTop
      (𝓝 ((∫ ω₄ in (0 : ℝ)..1,
          Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub ε ω₄ *
            innerQuadPhase c₂ ε ω₄) -
        quadFactor c₁ ε 1 * innerQuadPhase c₂ ε 1 *
          Complex.exp (Complex.I * (c₁ : ℂ) * (1 : ℂ) ^ 2) -
        ∫ ω₄ in Ioi (1 : ℝ), nestedTail c₁ c₂ ε ω₄)) := by
  have hg : Continuous (innerQuadPhase c₂ ε) :=
    continuous_iff_continuousAt.mpr fun ω ↦ (hasDerivAt_innerQuadPhase c₂ ε ω).continuousAt
  have hbd : Tendsto (fun R : ℝ ↦ quadFactor c₁ ε R * innerQuadPhase c₂ ε R *
      Complex.exp (Complex.I * (c₁ : ℂ) * (R : ℂ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (tendsto_inv_atTop_zero.const_mul ((|c₂| + 2) / (2 * |c₁|))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    rw [norm_mul, norm_mul, norm_exp_I_mul_sq, mul_one]
    calc _ ≤ (2 * |c₁| * R ^ 2)⁻¹ * ((|c₂| + 2) * R) :=
            mul_le_mul (norm_quadFactor_le hR0) (norm_innerQuadPhase_le_linear hR c₂ ε)
              (norm_nonneg _) (by positivity)
      _ = (|c₂| + 2) / (2 * |c₁|) * R⁻¹ := by field_simp [abs_ne_zero.mpr hc₁, hR0.ne']
  have htail : IntegrableOn (nestedTail c₁ c₂ ε) (Ioi 1) := by
    refine (integrableOn_Ioi_inv_sq.const_mul
      ((2 + |ε|) * (|c₂| + 2) / (2 * |c₁|) + |c₁|⁻¹)).mono'
      ((continuousOn_nestedTail hc₁ c₂ ε |>.mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 1 < ω)
    exact norm_nestedTail_le hc₁ c₂ ε hω.le
  exact tendsto_quadPhase_mul_atTop hc₁ (continuous_outerNestedIntegrand c₁ c₂ ε) hg.continuousOn
    (continuous_innerQuadIntegrand c₂ ε).continuousOn
    (fun ω _ ↦ hasDerivAt_innerQuadPhase c₂ ε ω) hbd htail

/-- **Half-line nested quadratic-phase Cauchy convergence**: for `c₁ ≠ 0`, `ε ∈ ℝ`, and `c₂ ∈ ℝ`,
the nested improper integral converges to a finite complex limit as `R → ∞`. -/
theorem tendsto_nestedQuadPhaseSub_atTop {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (ε c₂ : ℝ) :
    ∃ w : ℂ, Tendsto (fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
        Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub ε ω₄ *
          ∫ ω₂ in (0 : ℝ)..ω₄,
            (Complex.exp (Complex.I * (c₂ : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε ω₂)
      atTop (𝓝 w) :=
  ⟨_, tendsto_nestedQuadPhaseSub_explicit hc₁ c₂ ε⟩

/-- **Full complex `ε → 0⁺` limit of the nested quadratic-phase Sokhotski--Plemelj integral**:
the unregularized improper limit as `R → ∞` exists and equals the `ε → 0⁺` limit of the
regularized improper integrals. -/
theorem tendsto_nestedQuadPhaseSub_nhdsWithin {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    ∃ w : ℂ,
      Tendsto (fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
          Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * ((ω₄ : ℂ)⁻¹ *
            ∫ ω₂ in (0 : ℝ)..ω₄,
              (Complex.exp (Complex.I * (c₂ : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * (ω₂ : ℂ)⁻¹))
        atTop (𝓝 w) ∧
      Tendsto (fun ε : ℝ ↦ limUnder atTop fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
          Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub ε ω₄ *
            ∫ ω₂ in (0 : ℝ)..ω₄,
              (Complex.exp (Complex.I * (c₂ : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * sokhotskiKernelSub ε ω₂)
        (𝓝[>] 0) (𝓝 w) := by
  refine ⟨(∫ ω₄ in (0 : ℝ)..1,
      Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub 0 ω₄ *
        innerQuadPhase c₂ 0 ω₄) -
    quadFactor c₁ 0 1 * innerQuadPhase c₂ 0 1 *
      Complex.exp (Complex.I * (c₁ : ℂ) * (1 : ℂ) ^ 2) -
    ∫ ω₄ in Ioi (1 : ℝ), nestedTail c₁ c₂ 0 ω₄, ?_, ?_⟩
  · refine (tendsto_nestedQuadPhaseSub_explicit hc₁ c₂ 0).congr fun R ↦
      intervalIntegral.integral_congr fun ω₄ _ ↦ by
        simp only [innerQuadPhase, sokhotskiKernelSub_def, Complex.ofReal_zero, mul_zero, sub_zero,
          mul_assoc]
  · have hp1 : Tendsto (fun ε : ℝ ↦ ∫ ω₄ in (0 : ℝ)..1,
        Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub ε ω₄ *
          innerQuadPhase c₂ ε ω₄) (𝓝[>] 0)
        (𝓝 (∫ ω₄ in (0 : ℝ)..1,
          Complex.exp (Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2) * sokhotskiKernelSub 0 ω₄ *
            innerQuadPhase c₂ 0 ω₄)) := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |c₂|)
        (Eventually.of_forall fun ε ↦
          (continuous_outerNestedIntegrand c₁ c₂ ε).aestronglyMeasurable)
        (Eventually.of_forall fun ε ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω₄ hω₄
          rw [norm_mul, norm_mul, norm_exp_I_mul_sq, one_mul]
          calc _ ≤ |ω₄|⁻¹ * (|c₂| * |ω₄| ^ 2) :=
                mul_le_mul (norm_sokhotskiKernelSub_le_inv_abs hω₄.1.ne')
                  (norm_innerQuadPhase_le_abs_sq c₂ ε ω₄) (norm_nonneg _) (by positivity)
            _ = |c₂| * ω₄ := by rw [abs_of_pos hω₄.1]; field_simp [hω₄.1.ne']
            _ ≤ |c₂| := by nlinarith [hω₄.2, abs_nonneg c₂])
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω₄ hω₄
      exact (tendsto_const_nhds.mul (tendsto_sokhotskiKernelSub_nhdsWithin hω₄.1.ne')).mul
        (tendsto_innerQuadPhase_nhdsWithin c₂ hω₄.1.le)
    have hp2 : Tendsto (fun ε : ℝ ↦ quadFactor c₁ ε 1 * innerQuadPhase c₂ ε 1 *
        Complex.exp (Complex.I * (c₁ : ℂ) * (1 : ℂ) ^ 2)) (𝓝[>] 0)
        (𝓝 (quadFactor c₁ 0 1 * innerQuadPhase c₂ 0 1 *
          Complex.exp (Complex.I * (c₁ : ℂ) * (1 : ℂ) ^ 2))) :=
      ((tendsto_const_nhds.mul (tendsto_sokhotskiKernelSub_nhdsWithin one_ne_zero)).mul
        (tendsto_innerQuadPhase_nhdsWithin c₂ zero_le_one)).mul tendsto_const_nhds
    have hp3 : Tendsto (fun ε : ℝ ↦ ∫ ω₄ in Ioi (1 : ℝ), nestedTail c₁ c₂ ε ω₄) (𝓝[>] 0)
        (𝓝 (∫ ω₄ in Ioi (1 : ℝ), nestedTail c₁ c₂ 0 ω₄)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω₄ ↦ (3 * (|c₂| + 2) / (2 * |c₁|) + |c₁|⁻¹) * (ω₄ ^ 2)⁻¹)
        (Eventually.of_forall fun ε ↦ (continuousOn_nestedTail hc₁ c₂ ε |>.mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        ?_ (integrableOn_Ioi_inv_sq.const_mul _) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω₄ (hω₄ : 1 < ω₄)
        refine (norm_nestedTail_le hc₁ c₂ ε hω₄.le).trans ?_
        rw [abs_of_pos hε.1]; gcongr; linarith [hε.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω₄ (hω₄ : 1 < ω₄)
        have hω0 : ω₄ ≠ 0 := by linarith
        have hker := tendsto_sokhotskiKernelSub_nhdsWithin hω0
        have hqd : Tendsto (fun ε : ℝ ↦ quadFactorDeriv c₁ ε ω₄) (𝓝[>] 0)
            (𝓝 (quadFactorDeriv c₁ 0 ω₄)) :=
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by
            simp only [Complex.ofReal_zero, mul_zero, sub_zero]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
              (Complex.ofReal_ne_zero.mpr hc₁)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω0)))
              (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω0))) :
            ContinuousAt (fun ε : ℝ ↦ quadFactorDeriv c₁ ε ω₄) 0).tendsto.mono_left
              nhdsWithin_le_nhds
        exact ((hqd.mul (tendsto_innerQuadPhase_nhdsWithin c₂ (by linarith))).add
          ((tendsto_const_nhds.mul hker).mul (tendsto_const_nhds.mul hker))).mul tendsto_const_nhds
    refine ((hp1.sub hp2).sub hp3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact ((tendsto_nestedQuadPhaseSub_explicit hc₁ c₂ ε).limUnder_eq).symm

/-- **Real part of the nested quadratic-phase Sokhotski--Plemelj limit**: as `ε → 0⁺`, the real
part of the regularized improper nested integral converges to the improper principal-value real
integral, whose `R → ∞` limit also exists. -/
theorem tendsto_nestedQuadPhaseSub_re_nhdsWithin {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    ∃ L : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
          (Real.cos (c₁ * ω₄ ^ 2) / ω₄ *
              ∫ ω₂ in (0 : ℝ)..ω₄, (Real.cos (c₂ * ω₂ ^ 2) - 1) / ω₂) -
            (Real.sin (c₁ * ω₄ ^ 2) / ω₄ *
              ∫ ω₂ in (0 : ℝ)..ω₄, Real.sin (c₂ * ω₂ ^ 2) / ω₂))
        atTop (𝓝 L) ∧
      Tendsto (fun ε : ℝ ↦ (limUnder atTop fun R : ℝ ↦ ∫ ω₄ in (0 : ℝ)..R,
          Complex.exp (-(Complex.I * (c₁ : ℂ) * (ω₄ : ℂ) ^ 2)) * sokhotskiKernelSub ε ω₄ *
            ∫ ω₂ in (0 : ℝ)..ω₄,
              (Complex.exp (-(Complex.I * (c₂ : ℂ) * (ω₂ : ℂ) ^ 2)) - 1) *
                sokhotskiKernelSub ε ω₂).re)
        (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨w, hw0, hweps⟩ := tendsto_nestedQuadPhaseSub_nhdsWithin (neg_ne_zero.mpr hc₁) (-c₂)
  refine ⟨w.re, ?_, ?_⟩
  · refine ((Complex.continuous_re.tendsto w).comp hw0).congr fun R ↦ ?_
    dsimp only [Function.comp_apply]
    have houter_cont : Continuous fun ω₄ : ℝ ↦
        Complex.exp (Complex.I * ((-c₁ : ℝ) : ℂ) * (ω₄ : ℂ) ^ 2) * ((ω₄ : ℂ)⁻¹ *
          ∫ ω₂ in (0 : ℝ)..ω₄,
            (Complex.exp (Complex.I * ((-c₂ : ℝ) : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * (ω₂ : ℂ)⁻¹) := by
      simpa only [innerQuadPhase, sokhotskiKernelSub_def, Complex.ofReal_zero, mul_zero, sub_zero,
        mul_assoc] using continuous_outerNestedIntegrand (-c₁) (-c₂) 0
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (houter_cont.intervalIntegrable (μ := volume) 0 R)
    dsimp only [Complex.reCLM_apply] at hre; rw [← hre]
    refine intervalIntegral.integral_congr fun ω₄ _ ↦ ?_
    have hint_in : IntervalIntegrable (fun ω₂ : ℝ ↦
        (Complex.exp (Complex.I * ((-c₂ : ℝ) : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * (ω₂ : ℂ)⁻¹)
        volume 0 ω₄ := by
      simpa only [sokhotskiKernelSub_def, Complex.ofReal_zero, mul_zero, sub_zero] using
        (continuous_innerQuadIntegrand (-c₂) 0).intervalIntegrable 0 ω₄
    have hre_in := Complex.reCLM.intervalIntegral_comp_comm hint_in
    have him_in := Complex.imCLM.intervalIntegral_comp_comm hint_in
    dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_in him_in
    have hexp_neg (c ω : ℝ) :
        Complex.exp (Complex.I * ((-c : ℝ) : ℂ) * (ω : ℂ) ^ 2) =
          (Real.cos (c * ω ^ 2) : ℂ) - (Real.sin (c * ω ^ 2) : ℂ) * Complex.I := by
      rw [show Complex.I * ((-c : ℝ) : ℂ) * (ω : ℂ) ^ 2 = -(Complex.I * (c : ℂ) * (ω : ℂ) ^ 2) by
        push_cast; ring, exp_neg_I_mul_sq_eq]
    have hre_inner : (∫ ω₂ in (0 : ℝ)..ω₄,
        (Complex.exp (Complex.I * ((-c₂ : ℝ) : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * (ω₂ : ℂ)⁻¹).re =
        ∫ ω₂ in (0 : ℝ)..ω₄, (Real.cos (c₂ * ω₂ ^ 2) - 1) / ω₂ := by
      rw [← hre_in]; refine intervalIntegral.integral_congr fun ω₂ _ ↦ ?_
      rw [hexp_neg, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
        sub_zero, zero_mul, div_eq_mul_inv]
    have him_inner : (∫ ω₂ in (0 : ℝ)..ω₄,
        (Complex.exp (Complex.I * ((-c₂ : ℝ) : ℂ) * (ω₂ : ℂ) ^ 2) - 1) * (ω₂ : ℂ)⁻¹).im =
        -(∫ ω₂ in (0 : ℝ)..ω₄, Real.sin (c₂ * ω₂ ^ 2) / ω₂) := by
      rw [← him_in, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ω₂ _ ↦ ?_
      rw [hexp_neg, ← Complex.ofReal_inv]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
        mul_one, zero_sub, add_zero, div_eq_mul_inv]; ring
    rw [← mul_assoc, hexp_neg, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_sub, add_zero, hre_inner, him_inner, div_eq_mul_inv]; ring
  · refine ((Complex.continuous_re.tendsto w).comp hweps).congr fun ε ↦ ?_
    refine congrArg Complex.re (congrArg (limUnder atTop) (funext fun R ↦ ?_))
    refine intervalIntegral.integral_congr fun ω₄ _ ↦ ?_
    congr 1
    · congr 1; congr 1; push_cast; ring
    · refine intervalIntegral.integral_congr fun ω₂ _ ↦ ?_
      congr 1; congr 1; congr 1; push_cast; ring

end QuadraticPhaseLimits

end Complex
