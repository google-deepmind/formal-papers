module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Monomial

/-!
# Unit-Circle Green Kernel and Inverse Operator for $(1 - \partial_x^2)$

Exact Green kernel `Fourier.unitHelmholtzKernel`, piecewise derivative
`Fourier.unitHelmholtzDeriv`, convolution inverse `Fourier.unitHelmholtzConv` ($\Lambda^{-2}$),
and derivative convolution `Fourier.unitHelmholtzDerivConv` ($\partial_x \Lambda^{-2}$) for the
$1$-periodic Helmholtz operator $\Lambda^2 = 1 - \partial_x^2$ on $\mathbb{R}/\mathbb{Z}$.

## Main declarations

* `Fourier.unitHelmholtzKernel`, `Fourier.unitHelmholtzDeriv`,
  `Fourier.periodic_unitHelmholtzKernel`, `Fourier.even_unitHelmholtzKernel`,
  `Fourier.continuous_unitHelmholtzKernel`, `Fourier.unitHelmholtzKernel_ge_pos`,
  `Fourier.unitHelmholtzKernel_le`, `Fourier.integral_unitHelmholtzKernel`,
  `Fourier.lipschitzWith_unitHelmholtzKernel`, `Fourier.abs_unitHelmholtzDeriv_le`,
  `Fourier.hasDerivAt_unitHelmholtzKernel`, `Fourier.hasDerivAt_unitHelmholtzDeriv`,
  `Fourier.tendsto_unitHelmholtzDeriv_jump_zero`: Green kernel and piecewise derivative.
* `Fourier.unitHelmholtzConv`, `Fourier.unitHelmholtzDerivConv`,
  `Fourier.periodic_unitHelmholtzConv`, `Fourier.unitHelmholtzConv_pos_of_nonneg`,
  `Fourier.eq_zero_of_unitHelmholtzConv_eq_zero`, `Fourier.abs_unitHelmholtzConv_le`,
  `Fourier.abs_unitHelmholtzDerivConv_le`: convolution operators, positivity, and bounds.
* `Fourier.hasDerivAt_unitHelmholtzConv`, `Fourier.hasDerivAt_unitHelmholtzDerivConv`,
  `Fourier.second_deriv_unitHelmholtzConv`, `Fourier.contDiff_two_unitHelmholtzConv`,
  `Fourier.eq_zero_of_sub_second_deriv_eq_zero`, `Fourier.eq_unitHelmholtzConv_of_periodic`:
  $C^1$/$C^2$ regularity, classical ODE inversion $u - u'' = f$, and uniqueness.
* `Fourier.unitCircleLift`, `Fourier.torusCosCoeff_unitHelmholtzConv`,
  `Fourier.torusSinCoeff_unitHelmholtzConv`, `Fourier.torusCosCoeff_unitHelmholtzDerivConv`,
  `Fourier.torusSinCoeff_unitHelmholtzDerivConv`, `Fourier.unitHelmholtzMultiplierCLM`,
  `Fourier.toLower_unitCircleConvSobolev_eq_periodicMultiplierCLM`,
  `Fourier.unitHelmholtzForward_unitCircleConvSobolev`: Fourier and
  `UnitAddTorus.PeriodicSobolev 1 1 m` spectral multiplier bridge.
* `Fourier.unitHelmholtzConv_one`, `Fourier.unitHelmholtzConv_cos_two_pi`,
  `Fourier.witness_unitHelmholtzConv_pos`, `Fourier.witness_unitHelmholtzDeriv_jump`: exact
  evaluations and non-vacuity/jump witnesses.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Interval Real Topology NNReal

namespace Fourier

/-! ### 1. Green Kernel and Piecewise Derivative -/

section KernelDefs

private lemma sinh_half_pos : 0 < Real.sinh (1 / 2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)

private lemma two_sinh_half_pos : 0 < 2 * Real.sinh (1 / 2 : ℝ) := by linarith [sinh_half_pos]

private lemma toIcoMod_one_zero_eq_sub_floor (x : ℝ) :
    toIcoMod one_pos 0 x = x - Int.floor x := by
  have hdiv : toIcoDiv one_pos 0 x = Int.floor x := by
    rw [toIcoDiv_eq_iff, zsmul_eq_mul, mul_one, zero_add]
    exact ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  rw [toIcoMod, hdiv, zsmul_eq_mul, mul_one]

private lemma toIcoMod_one_zero_eq_self {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    toIcoMod one_pos 0 x = x :=
  (toIcoMod_eq_self one_pos).mpr (by simpa [zero_add] using hx)

private lemma exists_add_int_mem_Ico (x : ℝ) : ∃ k : ℤ, x + k ∈ Set.Ico 0 1 := by
  refine ⟨-toIcoDiv one_pos 0 x, ?_⟩
  have hmem := toIcoMod_mem_Ico' one_pos x
  have hsum : toIcoMod one_pos 0 x + (toIcoDiv one_pos 0 x : ℝ) = x := by
    simpa [zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul one_pos 0 x
  rwa [show x + ((-toIcoDiv one_pos 0 x : ℤ) : ℝ) = toIcoMod one_pos 0 x by push_cast; linarith]

private lemma hyp_identities (a b : ℝ) :
    Real.cosh (a - b) = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b ∧
      Real.sinh (a - b) = Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b ∧
      Real.cosh (a + b) - Real.cosh (a - b) = 2 * Real.sinh a * Real.sinh b ∧
      Real.sinh (a + b) - Real.sinh (a - b) = 2 * Real.cosh a * Real.sinh b := by
  simp only [Real.cosh_eq, Real.sinh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  have hb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hb]; ring)

/-- The $1$-periodic Green kernel for $(1 - \partial_x^2)^{-1}$ on $\mathbb{R}/\mathbb{Z}$,
extending $\frac{\cosh(x - 1/2)}{2\sinh(1/2)}$ from $[0, 1)$ to $\mathbb{R}$. -/
def unitHelmholtzKernel (x : ℝ) : ℝ :=
  Real.cosh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2))

/-- Definitional unfolding of `unitHelmholtzKernel`. -/
theorem unitHelmholtzKernel_def :
    unitHelmholtzKernel = fun x ↦
      Real.cosh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by rfl

/-- Pointwise evaluation formula for `unitHelmholtzKernel`. -/
@[simp]
theorem unitHelmholtzKernel_apply (x : ℝ) :
    unitHelmholtzKernel x =
      Real.cosh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by rfl

/-- Floor-part representation of `unitHelmholtzKernel`. -/
theorem unitHelmholtzKernel_eq_floor (x : ℝ) :
    unitHelmholtzKernel x = Real.cosh (x - Int.floor x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzKernel_apply, toIcoMod_one_zero_eq_sub_floor]

/-- Piecewise derivative of `unitHelmholtzKernel` away from $\mathbb{Z}$, extending
$\frac{\sinh(x - 1/2)}{2\sinh(1/2)}$ from $[0, 1)$ to $\mathbb{R}$. -/
def unitHelmholtzDeriv (x : ℝ) : ℝ :=
  Real.sinh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2))

/-- Definitional unfolding of `unitHelmholtzDeriv`. -/
theorem unitHelmholtzDeriv_def :
    unitHelmholtzDeriv = fun x ↦
      Real.sinh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by rfl

/-- Pointwise evaluation formula for `unitHelmholtzDeriv`. -/
@[simp]
theorem unitHelmholtzDeriv_apply (x : ℝ) :
    unitHelmholtzDeriv x =
      Real.sinh (toIcoMod one_pos 0 x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by rfl

/-- Floor-part representation of `unitHelmholtzDeriv`. -/
theorem unitHelmholtzDeriv_eq_floor (x : ℝ) :
    unitHelmholtzDeriv x = Real.sinh (x - Int.floor x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzDeriv_apply, toIcoMod_one_zero_eq_sub_floor]

end KernelDefs

/-! ### 2. Periodicity, Symmetry, Bounds, Lipschitz Regularity, and Jump Discontinuity -/

section KernelProperties

/-- Shift invariance `unitHelmholtzKernel (x + 1) = unitHelmholtzKernel x`. -/
theorem unitHelmholtzKernel_add_one (x : ℝ) :
    unitHelmholtzKernel (x + 1) = unitHelmholtzKernel x := by
  simp only [unitHelmholtzKernel_apply, toIcoMod_add_right]

/-- `unitHelmholtzKernel` is `1`-periodic. -/
theorem periodic_unitHelmholtzKernel : Function.Periodic unitHelmholtzKernel 1 :=
  unitHelmholtzKernel_add_one

/-- Exact closed form of `unitHelmholtzKernel` on `[0, 1)`. -/
theorem unitHelmholtzKernel_eq_on_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    unitHelmholtzKernel x = Real.cosh (x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzKernel_apply, toIcoMod_one_zero_eq_self hx]

/-- Exact closed form of `unitHelmholtzKernel` on `[0, 1]`. -/
theorem unitHelmholtzKernel_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    unitHelmholtzKernel x = Real.cosh (x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have h1 : toIcoMod one_pos 0 (1 : ℝ) = 0 := by
      simpa [zero_add] using toIcoMod_apply_right one_pos (0 : ℝ)
    rw [unitHelmholtzKernel_apply, h1, zero_sub,
      show (1 : ℝ) - 1 / 2 = -(0 - 1 / 2) by norm_num, Real.cosh_neg]; norm_num
  · exact unitHelmholtzKernel_eq_on_Ico ⟨hx.1, hlt⟩

/-- Value of `unitHelmholtzKernel` at `0`. -/
theorem unitHelmholtzKernel_zero :
    unitHelmholtzKernel 0 = Real.cosh (1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzKernel_eq_on_Icc ⟨le_rfl, zero_le_one⟩, zero_sub, Real.cosh_neg]

/-- Evenness of `unitHelmholtzKernel`: `unitHelmholtzKernel (-x) = unitHelmholtzKernel x`. -/
theorem even_unitHelmholtzKernel (x : ℝ) :
    unitHelmholtzKernel (-x) = unitHelmholtzKernel x := by
  obtain ⟨k, hk⟩ := exists_add_int_mem_Ico x
  set u := x + k
  have h1 : unitHelmholtzKernel x = unitHelmholtzKernel u := by
    simpa [u, zsmul_eq_mul] using (periodic_unitHelmholtzKernel.int_mul k x).symm
  have h2 : unitHelmholtzKernel (-x) = unitHelmholtzKernel (1 - u) := by
    calc
      unitHelmholtzKernel (-x) = unitHelmholtzKernel (-x + ((1 - k : ℤ) : ℝ) * 1) :=
        (periodic_unitHelmholtzKernel.int_mul (1 - k) (-x)).symm
      _ = unitHelmholtzKernel (1 - u) := by congr 1; push_cast; simp only [u]; ring
  rw [h1, h2, unitHelmholtzKernel_eq_on_Icc (Set.Ico_subset_Icc_self hk),
    unitHelmholtzKernel_eq_on_Icc ⟨by linarith [hk.2], by linarith [hk.1]⟩,
    show (1 - u) - 1 / 2 = -(u - 1 / 2) by ring, Real.cosh_neg]

/-- Global continuity of `unitHelmholtzKernel`. -/
theorem continuous_unitHelmholtzKernel : Continuous unitHelmholtzKernel := by
  let g : ℝ → ℝ := fun x ↦ Real.cosh (x - 1 / 2) / (2 * Real.sinh (1 / 2))
  have hshift : ∀ (n : ℤ) {x : ℝ}, x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) →
      unitHelmholtzKernel x = g (x - n) := fun n x hx ↦ by
    dsimp only [g]
    rw [← unitHelmholtzKernel_eq_on_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simpa [zsmul_eq_mul] using (periodic_unitHelmholtzKernel.sub_int_mul_eq n).symm
  rw [continuous_iff_continuousAt]
  intro x₀
  set n : ℤ := Int.floor x₀
  rcases eq_or_lt_of_le (Int.floor_le x₀) with h_eq | h_lt
  · rw [← h_eq]
    have hr : ContinuousWithinAt unitHelmholtzKernel (Set.Ici (n : ℝ)) (n : ℝ) :=
      (by fun_prop : ContinuousWithinAt (fun x ↦ g (x - n))
          (Set.Ici (n : ℝ)) n).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhdsGE (by linarith : (n : ℝ) < (n : ℝ) + 1)) fun x hx ↦
          hshift n hx)
        (hshift n ⟨le_rfl, by linarith⟩)
    have hl : ContinuousWithinAt unitHelmholtzKernel (Set.Iic (n : ℝ)) (n : ℝ) :=
      (by fun_prop : ContinuousWithinAt (fun x ↦ g (x - ((n - 1 : ℤ) : ℝ)))
          (Set.Iic (n : ℝ)) n).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhdsLE (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < n))
          fun x hx ↦ hshift (n - 1) ⟨hx.1, by push_cast at hx ⊢; linarith [hx.2]⟩)
        (hshift (n - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
    exact continuousAt_iff_continuous_left_right.mpr ⟨hl, hr⟩
  · refine (by fun_prop : ContinuousAt (fun x ↦ g (x - n)) x₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h_lt, Int.lt_floor_add_one x₀⟩] with x hx
    exact hshift n (Set.Ioo_subset_Icc_self hx)

/-- Uniform strictly positive lower bound for `unitHelmholtzKernel`. -/
theorem unitHelmholtzKernel_ge_pos (x : ℝ) :
    0 < (2 * Real.sinh (1 / 2))⁻¹ ∧ (2 * Real.sinh (1 / 2))⁻¹ ≤ unitHelmholtzKernel x := by
  refine ⟨inv_pos.mpr two_sinh_half_pos, ?_⟩
  rw [unitHelmholtzKernel_apply, div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr two_sinh_half_pos.le) (Real.one_le_cosh _)

/-- `unitHelmholtzKernel x` is strictly positive everywhere on `ℝ`. -/
theorem unitHelmholtzKernel_pos (x : ℝ) : 0 < unitHelmholtzKernel x :=
  (unitHelmholtzKernel_ge_pos x).1.trans_le (unitHelmholtzKernel_ge_pos x).2

/-- Uniform upper bound `unitHelmholtzKernel x ≤ Real.cosh (1 / 2) / (2 * Real.sinh (1 / 2))`. -/
theorem unitHelmholtzKernel_le (x : ℝ) :
    unitHelmholtzKernel x ≤ Real.cosh (1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzKernel_apply]
  have hmem := toIcoMod_mem_Ico' one_pos x
  have habs : |toIcoMod one_pos 0 x - 1 / 2| ≤ |(1 / 2 : ℝ)| := by
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, abs_le]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  exact div_le_div_of_nonneg_right (Real.cosh_le_cosh.mpr habs) two_sinh_half_pos.le

/-- Normalized integral `∫ x in (0 : ℝ)..1, unitHelmholtzKernel x = 1`. -/
theorem integral_unitHelmholtzKernel : ∫ x in (0 : ℝ)..1, unitHelmholtzKernel x = 1 := by
  rw [intervalIntegral.integral_congr fun x hx ↦
      unitHelmholtzKernel_eq_on_Icc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.sinh (t - 1 / 2) / (2 * Real.sinh (1 / 2)))
      (fun x _ ↦ by
        simpa using (((hasDerivAt_id x).sub_const _).sinh).div_const (2 * Real.sinh (1 / 2)))
      ((by fun_prop : Continuous fun x : ℝ ↦
        Real.cosh (x - 1 / 2) / (2 * Real.sinh (1 / 2))).intervalIntegrable 0 1),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
    Real.sinh_neg]
  field_simp [two_sinh_half_pos.ne']; ring

/-- Shift invariance `unitHelmholtzDeriv (x + 1) = unitHelmholtzDeriv x`. -/
theorem unitHelmholtzDeriv_add_one (x : ℝ) :
    unitHelmholtzDeriv (x + 1) = unitHelmholtzDeriv x := by
  simp only [unitHelmholtzDeriv_apply, toIcoMod_add_right]

/-- `unitHelmholtzDeriv` is `1`-periodic. -/
theorem periodic_unitHelmholtzDeriv : Function.Periodic unitHelmholtzDeriv 1 :=
  unitHelmholtzDeriv_add_one

/-- Exact closed form of `unitHelmholtzDeriv` on `[0, 1)`. -/
theorem unitHelmholtzDeriv_eq_on_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    unitHelmholtzDeriv x = Real.sinh (x - 1 / 2) / (2 * Real.sinh (1 / 2)) := by
  rw [unitHelmholtzDeriv_apply, toIcoMod_one_zero_eq_self hx]

/-- Global uniform bound `|unitHelmholtzDeriv x| ≤ 1 / 2`. -/
theorem abs_unitHelmholtzDeriv_le (x : ℝ) : |unitHelmholtzDeriv x| ≤ 1 / 2 := by
  rw [unitHelmholtzDeriv_apply, abs_div, abs_of_pos two_sinh_half_pos]
  have hmem := toIcoMod_mem_Ico' one_pos x
  have hle : |Real.sinh (toIcoMod one_pos 0 x - 1 / 2)| ≤ Real.sinh (1 / 2) := by
    rw [abs_le]
    exact ⟨by rw [← Real.sinh_neg]; exact Real.sinh_le_sinh.mpr (by linarith [hmem.1]),
      Real.sinh_le_sinh.mpr (by linarith [hmem.2])⟩
  exact (div_le_div_of_nonneg_right hle two_sinh_half_pos.le).trans_eq
    (by field_simp [sinh_half_pos.ne'])

/-- Norm bound `‖unitHelmholtzDeriv x‖ ≤ 1 / 2`. -/
theorem norm_unitHelmholtzDeriv_le (x : ℝ) : ‖unitHelmholtzDeriv x‖ ≤ 1 / 2 := by
  rw [Real.norm_eq_abs]; exact abs_unitHelmholtzDeriv_le x

private lemma notMem_int_of_mem_Ioo {k : ℤ} {x : ℝ} (hx : x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    x ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, rfl⟩
  have h1 : k < n := by exact_mod_cast hx.1
  have h2 : n < k + 1 := by exact_mod_cast hx.2
  omega

private lemma eventuallyEq_unitHelmholtz_floor {x : ℝ}
    (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    unitHelmholtzKernel =ᶠ[𝓝 x]
        (fun t : ℝ ↦ Real.cosh (t - (Int.floor x : ℝ) - 1 / 2) / (2 * Real.sinh (1 / 2))) ∧
      unitHelmholtzDeriv =ᶠ[𝓝 x]
        (fun t : ℝ ↦ Real.sinh (t - (Int.floor x : ℝ) - 1 / 2) / (2 * Real.sinh (1 / 2))) := by
  set n : ℤ := Int.floor x
  have hmem : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) :=
    ⟨lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx ⟨n, h⟩, Int.lt_floor_add_one x⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    rw [unitHelmholtzKernel_eq_floor, Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
  · filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    rw [unitHelmholtzDeriv_eq_floor, Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]

/-- Pointwise derivative of `unitHelmholtzKernel` away from $\mathbb{Z}$. -/
theorem hasDerivAt_unitHelmholtzKernel {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasDerivAt unitHelmholtzKernel (unitHelmholtzDeriv x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - (Int.floor x : ℝ) - 1 / 2) /
      (2 * Real.sinh (1 / 2)))
      (Real.sinh (x - (Int.floor x : ℝ) - 1 / 2) / (2 * Real.sinh (1 / 2))) x := by
    simpa using (((hasDerivAt_id x).sub_const (Int.floor x : ℝ)).sub_const
      (1 / 2 : ℝ)).cosh.div_const (2 * Real.sinh (1 / 2))
  rw [← unitHelmholtzDeriv_eq_floor] at hd
  exact hd.congr_of_eventuallyEq (eventuallyEq_unitHelmholtz_floor hx).1

/-- Second derivative identity `HasDerivAt unitHelmholtzDeriv (unitHelmholtzKernel x) x` away
from $\mathbb{Z}$. -/
theorem hasDerivAt_unitHelmholtzDeriv {x : ℝ} (hx : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasDerivAt unitHelmholtzDeriv (unitHelmholtzKernel x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - (Int.floor x : ℝ) - 1 / 2) /
      (2 * Real.sinh (1 / 2)))
      (Real.cosh (x - (Int.floor x : ℝ) - 1 / 2) / (2 * Real.sinh (1 / 2))) x := by
    simpa using (((hasDerivAt_id x).sub_const (Int.floor x : ℝ)).sub_const
      (1 / 2 : ℝ)).sinh.div_const (2 * Real.sinh (1 / 2))
  rw [← unitHelmholtzKernel_eq_floor] at hd
  exact hd.congr_of_eventuallyEq (eventuallyEq_unitHelmholtz_floor hx).2

private lemma lipschitzOn_Icc_unitHelmholtzKernel (k : ℤ) :
    LipschitzOnWith (1 / 2 : ℝ≥0) unitHelmholtzKernel (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  have hIoo : LipschitzOnWith (1 / 2 : ℝ≥0) unitHelmholtzKernel
      (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_derivWithin_le
      (fun x hx ↦ (hasDerivAt_unitHelmholtzKernel
        (notMem_int_of_mem_Ioo hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hasDerivAt_unitHelmholtzKernel (notMem_int_of_mem_Ioo hx)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioo (k : ℝ) ((k : ℝ) + 1) x hx), ← NNReal.coe_le_coe, coe_nnNorm]
    simpa [NNReal.coe_div] using norm_unitHelmholtzDeriv_le x
  rw [← closure_Ioo (by linarith : (k : ℝ) ≠ (k : ℝ) + 1)]
  exact hIoo.closure continuous_unitHelmholtzKernel.continuousOn

/-- Global Lipschitz bound `LipschitzWith (1 / 2) unitHelmholtzKernel`. -/
theorem lipschitzWith_unitHelmholtzKernel :
    LipschitzWith (1 / 2 : ℝ≥0) unitHelmholtzKernel := by
  have htri : ∀ {a c b : ℝ}, a ≤ c → c ≤ b →
      dist (unitHelmholtzKernel a) (unitHelmholtzKernel c) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist a c →
      dist (unitHelmholtzKernel c) (unitHelmholtzKernel b) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist c b →
      dist (unitHelmholtzKernel a) (unitHelmholtzKernel b) ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist a b := fun {a c b} hac hcb h1 h2 ↦ by
    have hd : dist a c + dist c b = dist a b := by
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hac),
        abs_of_nonpos (sub_nonpos.mpr hcb), abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))]; ring
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans (by rw [← mul_add, hd]))
  have hper_le : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 →
      dist (unitHelmholtzKernel a) (unitHelmholtzKernel b) ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist a b := fun a b hab hdiff ↦ by
    set k : ℤ := Int.floor a
    have ha : a ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
    by_cases hb : b ≤ (k : ℝ) + 1
    · exact (lipschitzOn_Icc_unitHelmholtzKernel k).dist_le_mul a ha b ⟨ha.1.trans hab, hb⟩
    · push Not at hb
      set c : ℝ := (k : ℝ) + 1
      have hc : ((k + 1 : ℤ) : ℝ) = c := by simp only [c]; push_cast; ring
      exact htri ha.2 hb.le
        ((lipschitzOn_Icc_unitHelmholtzKernel k).dist_le_mul a ha c ⟨by linarith, le_rfl⟩)
        ((lipschitzOn_Icc_unitHelmholtzKernel (k + 1)).dist_le_mul c
          (by rw [hc]; exact ⟨le_rfl, by linarith⟩) b
          (by rw [hc]; exact ⟨hb.le, by linarith [ha.2]⟩))
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]; exact this b a (le_of_not_ge hab)
  have hstep : ∀ n : ℕ, ∀ x y : ℝ, x ≤ y → y - x ≤ (n + 1 : ℝ) →
      dist (unitHelmholtzKernel x) (unitHelmholtzKernel y) ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by
    intro n; induction n with
    | zero => intro x y hxy hlen; exact hper_le x y hxy (by simpa using hlen)
    | succ n ih =>
      intro x y hxy hlen
      by_cases hs : y - x ≤ 1
      · exact hper_le x y hxy hs
      · push Not at hs
        exact htri (by linarith : x ≤ x + 1) (by linarith : x + 1 ≤ y)
          (hper_le x (x + 1) (by linarith) (by norm_num))
          (ih (x + 1) y (by linarith) (by push_cast at hlen ⊢; linarith))
  obtain ⟨n, hn⟩ := exists_nat_ge (b - a)
  exact hstep n a b hab (by linarith)

/-- Exact value `unitHelmholtzDeriv 0 = -1 / 2`. -/
theorem unitHelmholtzDeriv_zero : unitHelmholtzDeriv 0 = -1 / 2 := by
  rw [unitHelmholtzDeriv_eq_on_Ico ⟨le_rfl, zero_lt_one⟩, zero_sub, Real.sinh_neg]
  field_simp [sinh_half_pos.ne']

private lemma tendsto_unitHelmholtzDeriv_Ico {x₀ L : ℝ} {s : Set ℝ}
    (hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[s] x₀)
    (hval : Real.sinh (x₀ - 1 / 2) / (2 * Real.sinh (1 / 2)) = L) :
    Tendsto unitHelmholtzDeriv (𝓝[s] x₀) (𝓝 L) := by
  have ht : Tendsto (fun x : ℝ ↦ Real.sinh (x - 1 / 2) / (2 * Real.sinh (1 / 2)))
      (𝓝[s] x₀) (𝓝 (Real.sinh (x₀ - 1 / 2) / (2 * Real.sinh (1 / 2)))) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Real.sinh (x - 1 / 2) / (2 * Real.sinh (1 / 2))).continuousWithinAt
  rw [hval] at ht
  exact ht.congr' (eventually_of_mem hnhds fun x hx ↦ (unitHelmholtzDeriv_eq_on_Ico hx).symm)

/-- Right-hand limit of `unitHelmholtzDeriv` at `0`: `-1 / 2`. -/
theorem unitHelmholtzDeriv_zero_right :
    Tendsto unitHelmholtzDeriv (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  refine tendsto_unitHelmholtzDeriv_Ico
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio 1, Iio_mem_nhds zero_lt_one, fun x hx ↦ ⟨hx.2.le, hx.1⟩⟩) ?_
  rw [← unitHelmholtzDeriv_eq_on_Ico ⟨le_rfl, zero_lt_one⟩, unitHelmholtzDeriv_zero]

/-- Left-hand limit of `unitHelmholtzDeriv` at `1`: `1 / 2`. -/
theorem unitHelmholtzDeriv_one_left :
    Tendsto unitHelmholtzDeriv (𝓝[<] 1) (𝓝 (1 / 2)) := by
  refine tendsto_unitHelmholtzDeriv_Ico
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi 0, Ioi_mem_nhds zero_lt_one, fun x hx ↦ ⟨hx.1.le, hx.2⟩⟩) ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; field_simp [sinh_half_pos.ne']

/-- Left-hand limit of `unitHelmholtzDeriv` at `0`: `1 / 2`. -/
theorem unitHelmholtzDeriv_zero_left :
    Tendsto unitHelmholtzDeriv (𝓝[<] 0) (𝓝 (1 / 2)) := by
  have hmap : Tendsto (fun t : ℝ ↦ t + 1) (𝓝[<] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ t + 1) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t + 1 < 1; linarith [show t < 0 from ht]
  exact (unitHelmholtzDeriv_one_left.comp hmap).congr fun t ↦ unitHelmholtzDeriv_add_one t

/-- Jump discontinuity of size `-1` across `0` for `unitHelmholtzDeriv`. -/
theorem tendsto_unitHelmholtzDeriv_jump_zero :
    Tendsto (fun t ↦ unitHelmholtzDeriv t - unitHelmholtzDeriv (-t)) (𝓝[>] 0) (𝓝 (-1)) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ -t) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change -t < 0; linarith [show 0 < t from ht]
  have hsub := unitHelmholtzDeriv_zero_right.sub (unitHelmholtzDeriv_zero_left.comp hneg)
  rwa [show (-1 / 2 : ℝ) - 1 / 2 = -1 by norm_num] at hsub

/-- `unitHelmholtzDeriv` is discontinuous at `0`. -/
theorem not_continuousAt_unitHelmholtzDeriv_zero : ¬ ContinuousAt unitHelmholtzDeriv 0 := by
  intro hc
  have h1 : Tendsto unitHelmholtzDeriv (𝓝[<] 0) (𝓝 (-1 / 2)) := by
    rw [← unitHelmholtzDeriv_zero]; exact hc.continuousWithinAt
  exact (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2)
    (tendsto_nhds_unique unitHelmholtzDeriv_zero_left h1)

end KernelProperties

/-! ### 3. Convolution Operator `unitHelmholtzConv` and Derivative Convolution -/

section Convolution

/-- The $1$-periodic Helmholtz inverse convolution operator $\Lambda^{-2} f = g \ast f$ on
$\mathbb{R}/\mathbb{Z}$. -/
def unitHelmholtzConv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, unitHelmholtzKernel (x - y) * f y

/-- Definitional unfolding of `unitHelmholtzConv`. -/
theorem unitHelmholtzConv_def (f : ℝ → ℝ) :
    unitHelmholtzConv f = fun x ↦ ∫ y in (0 : ℝ)..1, unitHelmholtzKernel (x - y) * f y := by rfl

/-- Pointwise evaluation formula for `unitHelmholtzConv`. -/
@[simp]
theorem unitHelmholtzConv_apply (f : ℝ → ℝ) (x : ℝ) :
    unitHelmholtzConv f x = ∫ y in (0 : ℝ)..1, unitHelmholtzKernel (x - y) * f y := by rfl

/-- The derivative convolution $\partial_x \Lambda^{-2} f = g' \ast f$ on
$\mathbb{R}/\mathbb{Z}$. -/
def unitHelmholtzDerivConv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, unitHelmholtzDeriv (x - y) * f y

/-- Definitional unfolding of `unitHelmholtzDerivConv`. -/
theorem unitHelmholtzDerivConv_def (f : ℝ → ℝ) :
    unitHelmholtzDerivConv f = fun x ↦ ∫ y in (0 : ℝ)..1, unitHelmholtzDeriv (x - y) * f y := by
  rfl

/-- Pointwise evaluation formula for `unitHelmholtzDerivConv`. -/
@[simp]
theorem unitHelmholtzDerivConv_apply (f : ℝ → ℝ) (x : ℝ) :
    unitHelmholtzDerivConv f x = ∫ y in (0 : ℝ)..1, unitHelmholtzDeriv (x - y) * f y := by rfl

private lemma intervalIntegrable_unitHelmholtzKernel_mul {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (x : ℝ) :
    IntervalIntegrable (fun y ↦ unitHelmholtzKernel (x - y) * f y) volume a b :=
  hf.continuousOn_mul
    (continuous_unitHelmholtzKernel.comp (continuous_const.sub continuous_id)).continuousOn

private lemma measurable_unitHelmholtzDeriv : Measurable unitHelmholtzDeriv := by
  rw [show unitHelmholtzDeriv =
      fun x ↦ Real.sinh (x - Int.floor x - 1 / 2) / (2 * Real.sinh (1 / 2)) from
    funext unitHelmholtzDeriv_eq_floor]
  exact (Real.continuous_sinh.measurable.comp
    ((measurable_id.sub (measurable_from_top.comp Int.measurable_floor)).sub
      measurable_const)).div_const _

private lemma intervalIntegrable_unitHelmholtzDeriv_mul {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (x : ℝ) :
    IntervalIntegrable (fun y ↦ unitHelmholtzDeriv (x - y) * f y) volume a b := by
  have hm : AEStronglyMeasurable (fun y ↦ unitHelmholtzDeriv (x - y)) volume :=
    (measurable_unitHelmholtzDeriv.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact ⟨hf.1.bdd_mul hm.restrict
      (Filter.Eventually.of_forall fun y ↦ norm_unitHelmholtzDeriv_le (x - y)),
    hf.2.bdd_mul hm.restrict
      (Filter.Eventually.of_forall fun y ↦ norm_unitHelmholtzDeriv_le (x - y))⟩

private lemma integral_unitHelmholtzDeriv : ∫ x in (0 : ℝ)..1, unitHelmholtzDeriv x = 0 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hx ↦
      unitHelmholtzDeriv_eq_on_Ico (Set.Ioo_subset_Ico_self hx),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.cosh (t - 1 / 2) / (2 * Real.sinh (1 / 2)))
      (fun x _ ↦ by
        simpa using (((hasDerivAt_id x).sub_const _).cosh).div_const (2 * Real.sinh (1 / 2)))
      ((by fun_prop : Continuous fun x : ℝ ↦
        Real.sinh (x - 1 / 2) / (2 * Real.sinh (1 / 2))).intervalIntegrable 0 1),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
    Real.cosh_neg, sub_self]

private lemma intervalIntegral_periodic_sub_left {k : ℝ → ℝ}
    (hk : Function.Periodic k 1) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, k (x - y) = ∫ u in (0 : ℝ)..1, k u := by
  rw [intervalIntegral.integral_comp_sub_left k x]
  simpa [show x - 1 + 1 = x - 0 by ring, zero_add] using hk.intervalIntegral_add_eq (x - 1) 0

/-- `unitHelmholtzConv f` is `1`-periodic for every `f : ℝ → ℝ`. -/
theorem periodic_unitHelmholtzConv (f : ℝ → ℝ) : Function.Periodic (unitHelmholtzConv f) 1 := by
  intro x; simp only [unitHelmholtzConv_apply]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show x + 1 - y = (x - y) + 1 by ring, unitHelmholtzKernel_add_one]

/-- `unitHelmholtzDerivConv f` is `1`-periodic for every `f : ℝ → ℝ`. -/
theorem periodic_unitHelmholtzDerivConv (f : ℝ → ℝ) :
    Function.Periodic (unitHelmholtzDerivConv f) 1 := by
  intro x; simp only [unitHelmholtzDerivConv_apply]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show x + 1 - y = (x - y) + 1 by ring, unitHelmholtzDeriv_add_one]

/-- `unitHelmholtzConv 0 x = 0`. -/
theorem unitHelmholtzConv_zero (x : ℝ) : unitHelmholtzConv 0 x = 0 := by simp

/-- `unitHelmholtzDerivConv 0 x = 0`. -/
theorem unitHelmholtzDerivConv_zero (x : ℝ) : unitHelmholtzDerivConv 0 x = 0 := by simp

/-- `unitHelmholtzConv` preserves constant functions: `unitHelmholtzConv (fun _ ↦ c) x = c`. -/
theorem unitHelmholtzConv_const (c x : ℝ) : unitHelmholtzConv (fun _ ↦ c) x = c := by
  rw [unitHelmholtzConv_apply]; simp_rw [mul_comm _ c, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_periodic_sub_left periodic_unitHelmholtzKernel x,
    integral_unitHelmholtzKernel, mul_one]

/-- `unitHelmholtzDerivConv` annihilates constant functions. -/
theorem unitHelmholtzDerivConv_const (c x : ℝ) : unitHelmholtzDerivConv (fun _ ↦ c) x = 0 := by
  rw [unitHelmholtzDerivConv_apply]; simp_rw [mul_comm _ c, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_periodic_sub_left periodic_unitHelmholtzDeriv x,
    integral_unitHelmholtzDeriv, mul_zero]

/-- Additivity of `unitHelmholtzConv`. -/
theorem unitHelmholtzConv_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (x : ℝ) :
    unitHelmholtzConv (f + g) x = unitHelmholtzConv f x + unitHelmholtzConv g x := by
  simp only [unitHelmholtzConv_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_unitHelmholtzKernel_mul hf x)
    (intervalIntegrable_unitHelmholtzKernel_mul hg x)

/-- Scalar homogeneity of `unitHelmholtzConv`. -/
theorem unitHelmholtzConv_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    unitHelmholtzConv (c • f) x = c * unitHelmholtzConv f x := by
  simp only [unitHelmholtzConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    intervalIntegral.integral_const_mul]

/-- Additivity of `unitHelmholtzDerivConv`. -/
theorem unitHelmholtzDerivConv_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (x : ℝ) :
    unitHelmholtzDerivConv (f + g) x =
      unitHelmholtzDerivConv f x + unitHelmholtzDerivConv g x := by
  simp only [unitHelmholtzDerivConv_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_unitHelmholtzDeriv_mul hf x)
    (intervalIntegrable_unitHelmholtzDeriv_mul hg x)

/-- Scalar homogeneity of `unitHelmholtzDerivConv`. -/
theorem unitHelmholtzDerivConv_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    unitHelmholtzDerivConv (c • f) x = c * unitHelmholtzDerivConv f x := by
  simp only [unitHelmholtzDerivConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    intervalIntegral.integral_const_mul]

/-- Elliptic positivity lower bound for `unitHelmholtzConv` on nonnegative `f`. -/
theorem unitHelmholtzConv_ge_integral_of_nonneg {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) (x : ℝ) :
    (2 * Real.sinh (1 / 2))⁻¹ * ∫ y in (0 : ℝ)..1, f y ≤ unitHelmholtzConv f x := by
  rw [unitHelmholtzConv_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (hf.const_mul _)
    (intervalIntegrable_unitHelmholtzKernel_mul hf x) fun y hy ↦
    mul_le_mul_of_nonneg_right (unitHelmholtzKernel_ge_pos (x - y)).2 (hnn y hy)

/-- Nonnegativity of `unitHelmholtzConv f` when `f ≥ 0` on `[0, 1]`. -/
theorem unitHelmholtzConv_nonneg_of_nonneg {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) (x : ℝ) :
    0 ≤ unitHelmholtzConv f x :=
  (mul_nonneg (unitHelmholtzKernel_ge_pos x).1.le
    (intervalIntegral.integral_nonneg zero_le_one hnn)).trans
    (unitHelmholtzConv_ge_integral_of_nonneg hf hnn x)

/-- Strict positivity everywhere of `unitHelmholtzConv f` for continuous `f ≥ 0` on `[0, 1]`
with at least one strictly positive point `x₀ ∈ [0, 1]`. -/
theorem unitHelmholtzConv_pos_of_nonneg_on_Icc {f : ℝ → ℝ} (hc : Continuous f)
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) {x₀ : ℝ} (hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : 0 < f x₀) (x : ℝ) : 0 < unitHelmholtzConv f x := by
  have hpos_int : 0 < ∫ y in (0 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hopen0 : IsOpen {y : ℝ | 0 < f y} := isOpen_lt continuous_const hc
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen0 x₀ hx₀
    have hne : ({y : ℝ | 0 < f y} ∩ Set.Ioo 0 1).Nonempty := by
      set r := min (δ / 2) (1 / 4)
      have hr : 0 < r := lt_min (by linarith) (by norm_num)
      by_cases hhalf : x₀ ≤ 1 / 2
      · refine ⟨x₀ + r, hball ?_, ⟨by linarith [hx₀_mem.1],
          by linarith [min_le_right (δ / 2) (1 / 4)]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [min_le_left (δ / 2) (1 / 4)]⟩
      · refine ⟨x₀ - r, hball ?_, ⟨by linarith [min_le_right (δ / 2) (1 / 4)],
          by linarith [hx₀_mem.2]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left (δ / 2) (1 / 4)], by linarith⟩
    have h_ae_nn : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)), 0 ≤ f y := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun y hy ↦ hnn y (Set.Ioc_subset_Icc_self hy)
    rw [setIntegral_pos_iff_support_of_nonneg_ae h_ae_nn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable 0 1))]
    exact lt_of_lt_of_le ((hopen0.inter isOpen_Ioo).measure_pos volume hne)
      (measure_mono fun y hy ↦ ⟨hy.1.ne', Set.Ioo_subset_Ioc_self hy.2⟩)
  exact lt_of_lt_of_le (mul_pos (unitHelmholtzKernel_ge_pos x).1 hpos_int)
    (unitHelmholtzConv_ge_integral_of_nonneg (hc.intervalIntegrable 0 1) hnn x)

/-- Strict positivity everywhere of `unitHelmholtzConv f` for continuous, `1`-periodic,
nonnegative `f` that is strictly positive at some point `x₀`. -/
theorem unitHelmholtzConv_pos_of_nonneg {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (hnn : ∀ y, 0 ≤ f y) {x₀ : ℝ} (hx₀ : 0 < f x₀) (x : ℝ) :
    0 < unitHelmholtzConv f x := by
  obtain ⟨k, hk⟩ := exists_add_int_mem_Ico x₀
  have hpe : f (x₀ + k) = f x₀ := by simpa [zsmul_eq_mul] using hper.int_mul k x₀
  exact unitHelmholtzConv_pos_of_nonneg_on_Icc hc (fun y _ ↦ hnn y)
    (Set.Ico_subset_Icc_self hk) (hpe ▸ hx₀) x

/-- Vanishing rigidity on `[0, 1]`. -/
theorem eq_zero_on_Icc_of_unitHelmholtzConv_eq_zero {f : ℝ → ℝ} (hc : Continuous f)
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) {x₀ : ℝ} (h0 : unitHelmholtzConv f x₀ = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : f y = 0 := by
  by_contra hne
  exact (unitHelmholtzConv_pos_of_nonneg_on_Icc hc hnn hy
    (lt_of_le_of_ne (hnn y hy) (Ne.symm hne)) x₀).ne' h0

/-- Vanishing rigidity on `ℝ` for continuous, `1`-periodic, nonnegative `f`. -/
theorem eq_zero_of_unitHelmholtzConv_eq_zero {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (hnn : ∀ y, 0 ≤ f y) {x₀ : ℝ}
    (h0 : unitHelmholtzConv f x₀ = 0) (y : ℝ) : f y = 0 := by
  by_contra hne
  exact (unitHelmholtzConv_pos_of_nonneg hc hper hnn
    (lt_of_le_of_ne (hnn y) (Ne.symm hne)) x₀).ne' h0

private lemma intervalIntegral_abs_mul_le {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hh : IntervalIntegrable h volume 0 1)
    (hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ h y) :
    |∫ y in (0 : ℝ)..1, g y| ≤ ∫ y in (0 : ℝ)..1, h y :=
  (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hg.abs hh hle)

/-- Uniform `L¹` bound for `unitHelmholtzConv f`. -/
theorem abs_unitHelmholtzConv_le_L1 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    |unitHelmholtzConv f x| ≤
      (Real.cosh (1 / 2) / (2 * Real.sinh (1 / 2))) * ∫ y in (0 : ℝ)..1, |f y| := by
  rw [unitHelmholtzConv_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_abs_mul_le (intervalIntegrable_unitHelmholtzKernel_mul hf x)
    (hf.abs.const_mul _) fun y _ ↦ ?_
  rw [abs_mul, abs_of_pos (unitHelmholtzKernel_pos (x - y))]
  exact mul_le_mul_of_nonneg_right (unitHelmholtzKernel_le (x - y)) (abs_nonneg _)

/-- Sharp uniform `L^∞` contraction bound `|unitHelmholtzConv f x| ≤ M`. -/
theorem abs_unitHelmholtzConv_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {M : ℝ} (hbdd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M) (x : ℝ) :
    |unitHelmholtzConv f x| ≤ M := by
  have heq : ∫ y in (0 : ℝ)..1, unitHelmholtzKernel (x - y) * M = M := by
    simp_rw [mul_comm _ M, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_periodic_sub_left periodic_unitHelmholtzKernel x,
      integral_unitHelmholtzKernel, mul_one]
  rw [unitHelmholtzConv_apply, ← heq]
  refine intervalIntegral_abs_mul_le (intervalIntegrable_unitHelmholtzKernel_mul hf x)
    ((continuous_unitHelmholtzKernel.comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1 |>.mul_const M) fun y hy ↦ ?_
  rw [abs_mul, abs_of_pos (unitHelmholtzKernel_pos (x - y))]
  exact mul_le_mul_of_nonneg_left (hbdd y hy) (unitHelmholtzKernel_pos (x - y)).le

/-- Uniform `L¹` bound for `unitHelmholtzDerivConv f`. -/
theorem abs_unitHelmholtzDerivConv_le_L1 {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    |unitHelmholtzDerivConv f x| ≤ (1 / 2) * ∫ y in (0 : ℝ)..1, |f y| := by
  rw [unitHelmholtzDerivConv_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_abs_mul_le (intervalIntegrable_unitHelmholtzDeriv_mul hf x)
    (hf.abs.const_mul _) fun y _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_unitHelmholtzDeriv_le (x - y)) (abs_nonneg _)

/-- Uniform `L^∞` bound `|unitHelmholtzDerivConv f x| ≤ (1 / 2) * M`. -/
theorem abs_unitHelmholtzDerivConv_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    {M : ℝ} (hbdd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ M) (x : ℝ) :
    |unitHelmholtzDerivConv f x| ≤ (1 / 2) * M := by
  have hL1 := abs_unitHelmholtzDerivConv_le_L1 hf x
  have hM : ∫ y in (0 : ℝ)..1, |f y| ≤ ∫ _ in (0 : ℝ)..1, M :=
    intervalIntegral.integral_mono_on zero_le_one hf.abs intervalIntegrable_const hbdd
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hM
  linarith

end Convolution

/-! ### 4. $C^1$ and $C^2$ Regularity, ODE Inversion, and Uniqueness -/

section ODERegularity

private lemma continuousAt_unitHelmholtzDeriv_of_notMem {u : ℝ}
    (hu : u ∉ Set.range (Int.cast : ℤ → ℝ)) : ContinuousAt unitHelmholtzDeriv u :=
  (by fun_prop : ContinuousAt
      (fun x : ℝ ↦ Real.sinh (x - (Int.floor u : ℝ) - 1 / 2) /
        (2 * Real.sinh (1 / 2))) u).congr
    (eventuallyEq_unitHelmholtz_floor hu).2.symm

private lemma countable_int_shift (x₀ : ℝ) :
    ({y : ℝ | ∃ k : ℤ, x₀ - y = k} : Set ℝ).Countable := by
  refine (Set.countable_range (fun k : ℤ ↦ x₀ - k)).mono ?_
  rintro y ⟨k, hk⟩; exact ⟨k, by linarith⟩

/-- Pointwise differentiability of `unitHelmholtzConv f` for any `f` integrable on `[0, 1]`. -/
theorem hasDerivAt_unitHelmholtzConv {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x₀ : ℝ) :
    HasDerivAt (unitHelmholtzConv f) (unitHelmholtzDerivConv f x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ unitHelmholtzKernel (x - y) * f y
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact Filter.Eventually.of_forall fun x ↦
      (intervalIntegrable_unitHelmholtzKernel_mul hf x).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun y ↦ unitHelmholtzDeriv (x₀ - y) * f y)
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (measurable_unitHelmholtzDeriv.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  have h_lipsch : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) 1 →
      LipschitzOnWith (Real.nnabs ((1 / 2) * |f y|)) (fun x ↦ F x y) Set.univ :=
    Filter.Eventually.of_forall fun y _ ↦ by
      rw [lipschitzOnWith_univ, lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      simp only [F, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg (f y)))]
      have hK := lipschitzWith_unitHelmholtzKernel.dist_le_mul (x₁ - y) (x₂ - y)
      rw [Real.dist_eq, Real.dist_eq, show x₁ - y - (x₂ - y) = x₁ - x₂ by ring] at hK
      calc
        |unitHelmholtzKernel (x₁ - y) - unitHelmholtzKernel (x₂ - y)| * |f y|
            ≤ (((1 / 2 : ℝ≥0) : ℝ) * |x₁ - x₂|) * |f y| :=
          mul_le_mul_of_nonneg_right hK (abs_nonneg _)
        _ = (1 / 2 : ℝ) * |f y| * |x₁ - x₂| := by norm_num [NNReal.coe_div]; ring
  have h_diff : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ F x y) (unitHelmholtzDeriv (x₀ - y) * f y) x₀ := by
    filter_upwards [compl_mem_ae_iff.mpr ((countable_int_shift x₀).measure_zero volume)]
      with y hy _
    have hnot : x₀ - y ∉ Set.range (Int.cast : ℤ → ℝ) := fun ⟨k, hk⟩ ↦ hy ⟨k, hk.symm⟩
    simpa [F, Function.comp_def] using
      ((hasDerivAt_unitHelmholtzKernel hnot).comp x₀ ((hasDerivAt_id x₀).sub_const y)).mul_const
        (f y)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    Filter.univ_mem hF_meas (intervalIntegrable_unitHelmholtzKernel_mul hf x₀) hF'_meas
    h_lipsch (hf.abs.const_mul (1 / 2)) h_diff).2

/-- Explicit derivative identity `deriv (unitHelmholtzConv f) x = unitHelmholtzDerivConv f x`. -/
theorem deriv_unitHelmholtzConv {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (x : ℝ) :
    deriv (unitHelmholtzConv f) x = unitHelmholtzDerivConv f x :=
  (hasDerivAt_unitHelmholtzConv hf x).deriv

/-- $C^1(\mathbb{R})$ regularity of `unitHelmholtzConv f` for any `f` integrable on `[0, 1]`. -/
theorem contDiff_one_unitHelmholtzConv {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ContDiff ℝ 1 (unitHelmholtzConv f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_unitHelmholtzConv hf x).differentiableAt, ?_⟩
  rw [show deriv (unitHelmholtzConv f) = unitHelmholtzDerivConv f from
    funext (deriv_unitHelmholtzConv hf)]
  simp_rw [unitHelmholtzDerivConv_def, intervalIntegral.integral_of_le zero_le_one]
  have h_bound : ∀ x : ℝ, ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)),
      ‖unitHelmholtzDeriv (x - y) * f y‖ ≤ (1 / 2) * |f y| := fun x ↦
    Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_unitHelmholtzDeriv_le (x - y)) (abs_nonneg _)
  have h_meas : ∀ x : ℝ, AEStronglyMeasurable (fun y ↦ unitHelmholtzDeriv (x - y) * f y)
      (volume.restrict (Set.Ioc 0 1)) := fun x ↦
    (measurable_unitHelmholtzDeriv.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcont_param : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)),
      ContinuousAt (fun x ↦ unitHelmholtzDeriv (x - y) * f y) x₀ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr ((countable_int_shift x₀).measure_zero volume)]
      with y hy _
    have hnot : x₀ - y ∉ Set.range (Int.cast : ℤ → ℝ) := fun ⟨k, hk⟩ ↦ hy ⟨k, hk.symm⟩
    exact ((continuousAt_unitHelmholtzDeriv_of_notMem hnot).comp_of_eq
      (continuousAt_id.sub continuousAt_const) rfl).mul continuousAt_const
  exact continuousAt_of_dominated (Filter.Eventually.of_forall h_meas)
    (Filter.Eventually.of_forall h_bound) (hf.abs.1.const_mul (1 / 2)) hcont_param

private lemma integral_lin_comb_mul {f g₁ g₂ : ℝ → ℝ} (hf : Continuous f)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b p q : ℝ) :
    ∫ y in a..b, (1 / (2 * Real.sinh (1 / 2))) * (p * (g₁ y * f y) - q * (g₂ y * f y)) =
      (1 / (2 * Real.sinh (1 / 2))) *
        (p * (∫ y in a..b, g₁ y * f y) - q * (∫ y in a..b, g₂ y * f y)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun y ↦ p * (g₁ y * f y)) (g := fun y ↦ q * (g₂ y * f y))
      ((continuous_const.mul (hg₁.mul hf)).intervalIntegrable a b)
      ((continuous_const.mul (hg₂.mul hf)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma unitHelmholtz_local_decomp {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (x₀ : ℝ) :
    ∀ x ∈ Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2),
      unitHelmholtzConv f x =
        (1 / (2 * Real.sinh (1 / 2))) *
          (Real.cosh x *
              ((∫ y in (x₀ - 1 / 2)..x, Real.cosh (y + 1 / 2) * f y) +
               (∫ y in x..(x₀ + 1 / 2), Real.cosh (y - 1 / 2) * f y)) -
           Real.sinh x *
              ((∫ y in (x₀ - 1 / 2)..x, Real.sinh (y + 1 / 2) * f y) +
               (∫ y in x..(x₀ + 1 / 2), Real.sinh (y - 1 / 2) * f y))) ∧
      unitHelmholtzDerivConv f x =
        (1 / (2 * Real.sinh (1 / 2))) *
          (Real.sinh x *
              ((∫ y in (x₀ - 1 / 2)..x, Real.cosh (y + 1 / 2) * f y) +
               (∫ y in x..(x₀ + 1 / 2), Real.cosh (y - 1 / 2) * f y)) -
           Real.cosh x *
              ((∫ y in (x₀ - 1 / 2)..x, Real.sinh (y + 1 / 2) * f y) +
               (∫ y in x..(x₀ + 1 / 2), Real.sinh (y - 1 / 2) * f y))) := by
  intro x hx
  set s : ℝ := x₀ - 1 / 2
  set t : ℝ := x₀ + 1 / 2
  have hs_end : s + 1 = t := by simp only [s, t]; ring
  set C : ℝ := 1 / (2 * Real.sinh (1 / 2))
  have hper_k : Function.Periodic (fun y ↦ unitHelmholtzKernel (x - y) * f y) 1 := fun y ↦ by
    dsimp only
    rw [show x - (y + 1) = (x - y) - 1 by ring, periodic_unitHelmholtzKernel.sub_eq, hper y]
  have hper_d : Function.Periodic (fun y ↦ unitHelmholtzDeriv (x - y) * f y) 1 := fun y ↦ by
    dsimp only
    rw [show x - (y + 1) = (x - y) - 1 by ring, periodic_unitHelmholtzDeriv.sub_eq, hper y]
  have hcont_k : Continuous (fun y ↦ unitHelmholtzKernel (x - y) * f y) :=
    (continuous_unitHelmholtzKernel.comp (continuous_const.sub continuous_id)).mul hc
  have hshift_k : unitHelmholtzConv f x =
      (∫ y in s..x, unitHelmholtzKernel (x - y) * f y) +
        (∫ y in x..t, unitHelmholtzKernel (x - y) * f y) := by
    have h0 : (∫ y in (0 : ℝ)..1, unitHelmholtzKernel (x - y) * f y) =
        ∫ y in s..(s + 1), unitHelmholtzKernel (x - y) * f y := by
      simpa [zero_add] using hper_k.intervalIntegral_add_eq 0 s
    rw [unitHelmholtzConv_apply, h0, hs_end]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_k.intervalIntegrable (μ := volume) s x)
      (hcont_k.intervalIntegrable (μ := volume) x t)).symm
  have hshift_d : unitHelmholtzDerivConv f x =
      (∫ y in s..x, unitHelmholtzDeriv (x - y) * f y) +
        (∫ y in x..t, unitHelmholtzDeriv (x - y) * f y) := by
    have h0 : (∫ y in (0 : ℝ)..1, unitHelmholtzDeriv (x - y) * f y) =
        ∫ y in s..(s + 1), unitHelmholtzDeriv (x - y) * f y := by
      simpa [zero_add] using hper_d.intervalIntegral_add_eq 0 s
    rw [unitHelmholtzDerivConv_apply, h0, hs_end]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_unitHelmholtzDeriv_mul (hc.intervalIntegrable s x) x)
      (intervalIntegrable_unitHelmholtzDeriv_mul (hc.intervalIntegrable x t) x)).symm
  have hk_l : ∫ y in s..x, unitHelmholtzKernel (x - y) * f y =
      C * (Real.cosh x * (∫ y in s..x, Real.cosh (y + 1 / 2) * f y) -
           Real.sinh x * (∫ y in s..x, Real.sinh (y + 1 / 2) * f y)) := by
    rw [← integral_lin_comb_mul hc (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1.le] at hy
    rw [unitHelmholtzKernel_eq_on_Icc ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hx.2]⟩,
      show x - y - 1 / 2 = x - (y + 1 / 2) by ring, (hyp_identities _ _).1]; ring
  have hk_r : ∫ y in x..t, unitHelmholtzKernel (x - y) * f y =
      C * (Real.cosh x * (∫ y in x..t, Real.cosh (y - 1 / 2) * f y) -
           Real.sinh x * (∫ y in x..t, Real.sinh (y - 1 / 2) * f y)) := by
    rw [← integral_lin_comb_mul hc (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2.le] at hy
    rw [← unitHelmholtzKernel_add_one (x - y),
      unitHelmholtzKernel_eq_on_Icc ⟨by linarith [hy.2, hx.1], by linarith [hy.1]⟩,
      show x - y + 1 - 1 / 2 = x - (y - 1 / 2) by ring, (hyp_identities _ _).1]; ring
  have hd_l : ∫ y in s..x, unitHelmholtzDeriv (x - y) * f y =
      C * (Real.sinh x * (∫ y in s..x, Real.cosh (y + 1 / 2) * f y) -
           Real.cosh x * (∫ y in s..x, Real.sinh (y + 1 / 2) * f y)) := by
    rw [← integral_lin_comb_mul hc (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr_Ioo_of_le hx.1.le fun y hy ↦ ?_
    rw [unitHelmholtzDeriv_eq_on_Ico ⟨sub_nonneg.mpr hy.2.le, by linarith [hy.1, hx.2]⟩,
      show x - y - 1 / 2 = x - (y + 1 / 2) by ring, (hyp_identities _ _).2.1]; ring
  have hd_r : ∫ y in x..t, unitHelmholtzDeriv (x - y) * f y =
      C * (Real.sinh x * (∫ y in x..t, Real.cosh (y - 1 / 2) * f y) -
           Real.cosh x * (∫ y in x..t, Real.sinh (y - 1 / 2) * f y)) := by
    rw [← integral_lin_comb_mul hc (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr_Ioo_of_le hx.2.le fun y hy ↦ ?_
    rw [← unitHelmholtzDeriv_add_one (x - y),
      unitHelmholtzDeriv_eq_on_Ico ⟨by linarith [hy.2, hx.1], by linarith [hy.1]⟩,
      show x - y + 1 - 1 / 2 = x - (y - 1 / 2) by ring, (hyp_identities _ _).2.1]; ring
  exact ⟨by rw [hshift_k, hk_l, hk_r]; simp only [C]; ring,
    by rw [hshift_d, hd_l, hd_r]; simp only [C]; ring⟩

private lemma hasDerivAt_split_integral {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) (s t x₀ : ℝ) :
    HasDerivAt (fun x ↦ (∫ y in s..x, g₁ y) + (∫ y in x..t, g₂ y)) (g₁ x₀ - g₂ x₀) x₀ := by
  convert (intervalIntegral.integral_hasDerivAt_right (hg₁.intervalIntegrable s x₀)
    (hg₁.stronglyMeasurableAtFilter volume (𝓝 x₀)) hg₁.continuousAt).add
    (intervalIntegral.integral_hasDerivAt_left (hg₂.intervalIntegrable x₀ t)
      (hg₂.stronglyMeasurableAtFilter volume (𝓝 x₀)) hg₂.continuousAt) using 1

/-- Second-order differentiation of the convolution operator: for continuous `1`-periodic `f`,
`HasDerivAt (unitHelmholtzDerivConv f) (unitHelmholtzConv f x₀ - f x₀) x₀`. -/
theorem hasDerivAt_unitHelmholtzDerivConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (x₀ : ℝ) :
    HasDerivAt (unitHelmholtzDerivConv f) (unitHelmholtzConv f x₀ - f x₀) x₀ := by
  set s : ℝ := x₀ - 1 / 2
  set t : ℝ := x₀ + 1 / 2
  set C : ℝ := 1 / (2 * Real.sinh (1 / 2))
  let A : ℝ → ℝ := fun x ↦
    (∫ y in s..x, Real.cosh (y + 1 / 2) * f y) + (∫ y in x..t, Real.cosh (y - 1 / 2) * f y)
  let B : ℝ → ℝ := fun x ↦
    (∫ y in s..x, Real.sinh (y + 1 / 2) * f y) + (∫ y in x..t, Real.sinh (y - 1 / 2) * f y)
  have hA : HasDerivAt A (2 * Real.sinh x₀ * Real.sinh (1 / 2) * f x₀) x₀ := by
    convert hasDerivAt_split_integral
      (g₁ := fun y ↦ Real.cosh (y + 1 / 2) * f y)
      (g₂ := fun y ↦ Real.cosh (y - 1 / 2) * f y) (by fun_prop) (by fun_prop) s t x₀ using 1
    rw [show Real.cosh (x₀ + 1 / 2) * f x₀ - Real.cosh (x₀ - 1 / 2) * f x₀ =
        (Real.cosh (x₀ + 1 / 2) - Real.cosh (x₀ - 1 / 2)) * f x₀ by ring,
      (hyp_identities _ _).2.2.1]
  have hB : HasDerivAt B (2 * Real.cosh x₀ * Real.sinh (1 / 2) * f x₀) x₀ := by
    convert hasDerivAt_split_integral
      (g₁ := fun y ↦ Real.sinh (y + 1 / 2) * f y)
      (g₂ := fun y ↦ Real.sinh (y - 1 / 2) * f y) (by fun_prop) (by fun_prop) s t x₀ using 1
    rw [show Real.sinh (x₀ + 1 / 2) * f x₀ - Real.sinh (x₀ - 1 / 2) * f x₀ =
        (Real.sinh (x₀ + 1 / 2) - Real.sinh (x₀ - 1 / 2)) * f x₀ by ring,
      (hyp_identities _ _).2.2.2]
  have hG'_loc_deriv : HasDerivAt (fun x ↦ C * (Real.sinh x * A x - Real.cosh x * B x))
      (C * (Real.cosh x₀ * A x₀ - Real.sinh x₀ * B x₀) - f x₀) x₀ := by
    convert (((Real.hasDerivAt_sinh x₀).mul hA).sub
      ((Real.hasDerivAt_cosh x₀).mul hB)).const_mul C using 1
    have h1 : Real.cosh x₀ ^ 2 = Real.sinh x₀ ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq x₀]
    simp only [C]; field_simp [sinh_half_pos.ne']; rw [h1]; ring
  have hmem0 : x₀ ∈ Set.Ioo s t := ⟨by simp only [s]; linarith, by simp only [t]; linarith⟩
  have hdecomp := unitHelmholtz_local_decomp hc hper x₀
  rw [(hdecomp x₀ hmem0).1]
  refine hG'_loc_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmem0] with x hx
  exact (hdecomp x hx).2

/-- Second derivative of `unitHelmholtzConv f` for continuous `1`-periodic `f`. -/
theorem hasDerivAt_deriv_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (x₀ : ℝ) :
    HasDerivAt (deriv (unitHelmholtzConv f)) (unitHelmholtzConv f x₀ - f x₀) x₀ := by
  rw [show deriv (unitHelmholtzConv f) = unitHelmholtzDerivConv f from
    funext (deriv_unitHelmholtzConv (hc.intervalIntegrable 0 1))]
  exact hasDerivAt_unitHelmholtzDerivConv hc hper x₀

/-- Classical ODE inversion: `(1 - ∂_x^2)(unitHelmholtzConv f) = f` everywhere on `ℝ`. -/
theorem second_deriv_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (x : ℝ) :
    unitHelmholtzConv f x - deriv (deriv (unitHelmholtzConv f)) x = f x := by
  have h2 := (hasDerivAt_deriv_unitHelmholtzConv hc hper x).deriv; linarith

/-- $C^2(\mathbb{R})$ regularity of `unitHelmholtzConv f` for continuous `1`-periodic `f`. -/
theorem contDiff_two_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) : ContDiff ℝ 2 (unitHelmholtzConv f) := by
  have hf : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable 0 1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_unitHelmholtzConv hf x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_unitHelmholtzConv hc hper x).differentiableAt, ?_⟩
  rw [show deriv (deriv (unitHelmholtzConv f)) = fun x ↦ unitHelmholtzConv f x - f x from
    funext fun x ↦ (hasDerivAt_deriv_unitHelmholtzConv hc hper x).deriv]
  exact (contDiff_one_unitHelmholtzConv hf).continuous.sub hc

/-- Uniqueness of homogeneous `1`-periodic solutions to `u - u'' = 0`. -/
theorem eq_zero_of_sub_second_deriv_eq_zero {u : ℝ → ℝ} (hper : Function.Periodic u 1)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hode : ∀ x, u x - deriv (deriv u) x = 0) (x : ℝ) : u x = 0 := by
  let W₁ : ℝ → ℝ := fun t ↦ (u t - deriv u t) * Real.exp t
  let W₂ : ℝ → ℝ := fun t ↦ (u t + deriv u t) * Real.exp (-t)
  have hW₁ : ∀ t : ℝ, HasDerivAt W₁ 0 t := fun t ↦ by
    have hd := ((hu1 t).hasDerivAt.sub (hu2 t).hasDerivAt).mul (Real.hasDerivAt_exp t)
    have ho : deriv (deriv u) t = u t := (sub_eq_zero.mp (hode t)).symm
    rwa [show (deriv u t - deriv (deriv u) t) * Real.exp t + (u - deriv u) t * Real.exp t = 0 by
      simp only [Pi.sub_apply, ho]; ring] at hd
  have hW₂ : ∀ t : ℝ, HasDerivAt W₂ 0 t := fun t ↦ by
    have hd := ((hu1 t).hasDerivAt.add (hu2 t).hasDerivAt).mul ((hasDerivAt_neg t).exp)
    have ho : deriv (deriv u) t = u t := (sub_eq_zero.mp (hode t)).symm
    rwa [show (deriv u t + deriv (deriv u) t) * Real.exp (-t) +
      (u + deriv u) t * (Real.exp (-t) * -1) = 0 by simp only [Pi.add_apply, ho]; ring] at hd
  have hW₁_c : ∀ t : ℝ, W₁ t = W₁ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hW₁ s).differentiableAt) (fun s ↦ (hW₁ s).deriv) t 0
  have hW₂_c : ∀ t : ℝ, W₂ t = W₂ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hW₂ s).differentiableAt) (fun s ↦ (hW₂ s).deriv) t 0
  have hper_du : Function.Periodic (deriv u) 1 := fun t ↦ by
    have hd : HasDerivAt (u ∘ fun s ↦ s + 1) (deriv u (t + 1)) t := by
      simpa using (hu1 (t + 1)).hasDerivAt.comp t ((hasDerivAt_id t).add_const 1)
    rw [show (u ∘ fun s ↦ s + 1) = u from funext hper] at hd; exact hd.deriv.symm
  have hper_u0 : u 1 = u 0 := by simpa using hper 0
  have hper_du0 : deriv u 1 = deriv u 0 := by simpa using hper_du 0
  have hC₁ : u 0 - deriv u 0 = 0 := by
    have h1 := hW₁_c 1; simp only [W₁, hper_u0, hper_du0, Real.exp_zero, mul_one] at h1
    exact (mul_eq_zero.mp (by linarith : (u 0 - deriv u 0) * (Real.exp 1 - 1) = 0)).resolve_right
      (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
  have hC₂ : u 0 + deriv u 0 = 0 := by
    have h1 := hW₂_c 1; simp only [W₂, hper_u0, hper_du0, neg_zero, Real.exp_zero, mul_one] at h1
    exact (mul_eq_zero.mp (by linarith : (u 0 + deriv u 0) * (Real.exp (-1) - 1) = 0)).resolve_right
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
  have hx1 : u x - deriv u x = 0 :=
    (mul_eq_zero.mp (by simpa [W₁, hC₁] using hW₁_c x)).resolve_right (Real.exp_pos x).ne'
  have hx2 : u x + deriv u x = 0 :=
    (mul_eq_zero.mp (by simpa [W₂, hC₂] using hW₂_c x)).resolve_right (Real.exp_pos (-x)).ne'
  linarith

/-- Uniqueness of `1`-periodic classical solutions to `u - u'' = f`:
every such solution equals `unitHelmholtzConv f`. -/
theorem eq_unitHelmholtzConv_of_periodic {f u : ℝ → ℝ} (hc : Continuous f)
    (hper_f : Function.Periodic f 1) (hper_u : Function.Periodic u 1)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hode : ∀ x, u x - deriv (deriv u) x = f x) (x : ℝ) :
    u x = unitHelmholtzConv f x := by
  let G := unitHelmholtzConv f
  have hf : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable 0 1
  have hG1 : Differentiable ℝ G := fun t ↦ (hasDerivAt_unitHelmholtzConv hf t).differentiableAt
  have hG2 : Differentiable ℝ (deriv G) :=
    fun t ↦ (hasDerivAt_deriv_unitHelmholtzConv hc hper_f t).differentiableAt
  have hdiff_d1 : deriv (u - G) = fun t ↦ deriv u t - deriv G t :=
    funext fun t ↦ ((hu1 t).hasDerivAt.sub (hG1 t).hasDerivAt).deriv
  have hdiff_zero : (u - G) x = 0 := by
    refine eq_zero_of_sub_second_deriv_eq_zero (fun t ↦ ?_) (hu1.sub hG1)
      (by rw [hdiff_d1]; exact hu2.sub hG2) (fun t ↦ ?_) x
    · simp only [Pi.sub_apply, G]; rw [hper_u t, periodic_unitHelmholtzConv f t]
    · have hd2 : deriv (fun s ↦ deriv u s - deriv G s) t = deriv (deriv u) t - deriv (deriv G) t :=
        ((hu2 t).hasDerivAt.sub (hG2 t).hasDerivAt).deriv
      have hGode := second_deriv_unitHelmholtzConv hc hper_f t
      rw [hdiff_d1, hd2]; simp only [Pi.sub_apply, G]; linarith [hode t]
  simp only [Pi.sub_apply] at hdiff_zero; linarith

end ODERegularity

/-! ### 5. Fourier Coefficients and Bridge to `UnitAddTorus.PeriodicSobolev 1 1 m` -/

section FourierBridge

open UnitAddTorus

/-- Lift of a `1`-periodic function `f : ℝ → ℝ` to `UnitAddTorus (Fin 1)`. -/
def unitCircleLift {f : ℝ → ℝ} (hper : Function.Periodic f 1) : UnitAddTorus (Fin 1) → ℝ :=
  fun z ↦ hper.lift (z 0)

/-- Definitional unfolding of `unitCircleLift`. -/
theorem unitCircleLift_def {f : ℝ → ℝ} (hper : Function.Periodic f 1) :
    unitCircleLift hper = fun z ↦ hper.lift (z 0) := by rfl

/-- Pointwise evaluation formula for `unitCircleLift`. -/
@[simp]
theorem unitCircleLift_apply {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (z : UnitAddTorus (Fin 1)) : unitCircleLift hper z = hper.lift (z 0) := by rfl

/-- Evaluation of `unitCircleLift` on embedded points `fun _ ↦ (x : UnitAddCircle)`. -/
theorem unitCircleLift_coe {f : ℝ → ℝ} (hper : Function.Periodic f 1) (x : ℝ) :
    unitCircleLift hper (fun _ ↦ (x : UnitAddCircle)) = f x := hper.lift_coe x

/-- Continuity of `unitCircleLift hper` when `f` is continuous. -/
theorem continuous_unitCircleLift {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) : Continuous (unitCircleLift hper) :=
  (hc.quotient_liftOn' _).comp (continuous_apply 0)

private lemma integral_unitAddTorus_finOne_eq_intervalIntegral (g : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z : UnitAddTorus (Fin 1), g z = ∫ x in (0 : ℝ)..1, g (fun _ ↦ (x : UnitAddCircle)) := by
  have h1 : ∫ z : UnitAddTorus (Fin 1), g z = ∫ b : UnitAddCircle, g (fun _ ↦ b) :=
    ((volume_preserving_funUnique (Fin 1) UnitAddCircle).symm.integral_comp' g).symm
  rw [h1, ← UnitAddCircle.intervalIntegral_preimage 0 (fun b : UnitAddCircle ↦ g (fun _ ↦ b)),
    zero_add]

private lemma mFourier_neg_coe_finOne (k : Fin 1 → ℤ) (x : ℝ) :
    (mFourier (-k) (fun _ ↦ (x : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * (k 0 : ℝ) * x) ∧
    (mFourier (-k) (fun _ ↦ (x : UnitAddCircle))).im =
      -Real.sin (2 * Real.pi * (k 0 : ℝ) * x) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * ∑ i : Fin 1, (((-k) i : ℤ) : ℂ) * (x : ℂ)) =
      ((-(2 * Real.pi * (k 0 : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.neg_apply,
      Int.cast_neg]
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [Real.cos_neg, Real.sin_neg]
  exact ⟨by ring, by ring⟩

/-- Real cosine Fourier coefficient of `unitCircleLift hper`. -/
theorem torusCosCoeff_unitCircleLift {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleLift hper) k =
      ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k 0 : ℝ) * x) * f x := by
  rw [torusCosCoeff_def, integral_unitAddTorus_finOne_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, (mFourier_neg_coe_finOne k x).1, unitCircleLift_coe]

/-- Real sine Fourier coefficient `torusSinCoeff` of `unitCircleLift hper`. -/
theorem torusSinCoeff_unitCircleLift {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (k : Fin 1 → ℤ) :
    torusSinCoeff (unitCircleLift hper) k =
      -∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k 0 : ℝ) * x) * f x := by
  rw [torusSinCoeff_def, integral_unitAddTorus_finOne_eq_intervalIntegral,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, (mFourier_neg_coe_finOne k x).2, unitCircleLift_coe, neg_mul]

private lemma torusCoeff_deriv_of_periodic {w w' : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hper_w : Function.Periodic w 1) (hper_w' : Function.Periodic w' 1)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleLift hper_w') k =
      -(2 * Real.pi * (k 0 : ℝ)) * torusSinCoeff (unitCircleLift hper_w) k ∧
    torusSinCoeff (unitCircleLift hper_w') k =
      (2 * Real.pi * (k 0 : ℝ)) * torusCosCoeff (unitCircleLift hper_w) k := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt
  set ω : ℝ := 2 * Real.pi * (k 0 : ℝ)
  have hw1 : w 1 = w 0 := by simpa using hper_w 0
  have hω : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ ω * t) ω x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul ω
  have hcos_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ Real.cos (ω * x)) (u' := fun x ↦ -ω * Real.sin (ω * x)) (v := w) (v' := w')
    (Continuous.continuousOn (by fun_prop)) hw_cont.continuousOn
    (fun x _ ↦ by convert (hω x).cos using 1; ring)
    (fun x _ ↦ hw x) (Continuous.intervalIntegrable (by fun_prop) 0 1) (hw'.intervalIntegrable 0 1)
  have hsin_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ Real.sin (ω * x)) (u' := fun x ↦ ω * Real.cos (ω * x)) (v := w) (v' := w')
    (Continuous.continuousOn (by fun_prop)) hw_cont.continuousOn
    (fun x _ ↦ by convert (hω x).sin using 1; ring)
    (fun x _ ↦ hw x) (Continuous.intervalIntegrable (by fun_prop) 0 1) (hw'.intervalIntegrable 0 1)
  have hcos1 : Real.cos (ω * 1) = 1 := by
    rw [show ω * 1 = 0 + (k 0 : ℝ) * (2 * Real.pi) by simp only [ω]; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsin1 : Real.sin (ω * 1) = 0 := by
    rw [show ω * 1 = 0 + (k 0 : ℝ) * (2 * Real.pi) by simp only [ω]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [hcos1, one_mul, mul_zero, Real.cos_zero, one_mul, hw1, sub_self, zero_sub] at hcos_ibp
  rw [hsin1, zero_mul, mul_zero, Real.sin_zero, zero_mul, sub_self, zero_sub] at hsin_ibp
  simp_rw [mul_assoc (-ω), intervalIntegral.integral_const_mul] at hcos_ibp
  simp_rw [mul_assoc ω, intervalIntegral.integral_const_mul] at hsin_ibp
  refine ⟨?_, ?_⟩
  · rw [torusCosCoeff_unitCircleLift, torusSinCoeff_unitCircleLift]
    change ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * w' x =
      -ω * -∫ x in (0 : ℝ)..1, Real.sin (ω * x) * w x; linarith
  · rw [torusSinCoeff_unitCircleLift, torusCosCoeff_unitCircleLift]
    change -∫ x in (0 : ℝ)..1, Real.sin (ω * x) * w' x =
      ω * ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * w x; linarith

private lemma continuous_unitHelmholtzDerivConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) : Continuous (unitHelmholtzDerivConv f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_unitHelmholtzDerivConv hc hper x).continuousAt

private lemma torusCoeff_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusCosCoeff (unitCircleLift hper) k ∧
      torusSinCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k =
        (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusSinCoeff (unitCircleLift hper) k := by
  let u := unitHelmholtzConv f
  have hu_cont : Continuous u := (contDiff_two_unitHelmholtzConv hc hper).continuous
  have h1 := torusCoeff_deriv_of_periodic (hasDerivAt_unitHelmholtzConv (hc.intervalIntegrable 0 1))
    (continuous_unitHelmholtzDerivConv hc hper)
    (periodic_unitHelmholtzConv f) (periodic_unitHelmholtzDerivConv f) k
  have hper_sub : Function.Periodic (fun x ↦ u x - f x) 1 := fun x ↦ by
    dsimp only [u]; rw [periodic_unitHelmholtzConv f x, hper x]
  have h2 := torusCoeff_deriv_of_periodic (hasDerivAt_unitHelmholtzDerivConv hc hper)
    (hu_cont.sub hc) (periodic_unitHelmholtzDerivConv f) hper_sub k
  have hsub_cos : torusCosCoeff (unitCircleLift hper_sub) k =
      torusCosCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k -
        torusCosCoeff (unitCircleLift hper) k := by
    simp only [torusCosCoeff_unitCircleLift, mul_sub]
    exact intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsub_sin : torusSinCoeff (unitCircleLift hper_sub) k =
      torusSinCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k -
        torusSinCoeff (unitCircleLift hper) k := by
    simp only [torusSinCoeff_unitCircleLift, mul_sub]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    ring
  have hpos : 0 < 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by positivity
  refine ⟨(eq_inv_mul_iff_mul_eq₀ hpos.ne').mpr ?_, (eq_inv_mul_iff_mul_eq₀ hpos.ne').mpr ?_⟩
  · have hc1 : torusCosCoeff (unitCircleLift hper_sub) k =
        -(2 * Real.pi * (k 0 : ℝ)) ^ 2 *
          torusCosCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k := by
      rw [h2.1, h1.2]; ring
    linarith
  · have hs1 : torusSinCoeff (unitCircleLift hper_sub) k =
        -(2 * Real.pi * (k 0 : ℝ)) ^ 2 *
          torusSinCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k := by
      rw [h2.2, h1.1]; ring
    linarith

/-- Cosine Fourier coefficients of `unitHelmholtzConv f`. -/
theorem torusCosCoeff_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusCosCoeff (unitCircleLift hper) k :=
  (torusCoeff_unitHelmholtzConv hc hper k).1

/-- Sine Fourier coefficients of `unitHelmholtzConv f`. -/
theorem torusSinCoeff_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusSinCoeff (unitCircleLift (periodic_unitHelmholtzConv f)) k =
      (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)⁻¹ * torusSinCoeff (unitCircleLift hper) k :=
  (torusCoeff_unitHelmholtzConv hc hper k).2

/-- Cosine Fourier coefficients of `unitHelmholtzDerivConv f`. -/
theorem torusCosCoeff_unitHelmholtzDerivConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleLift (periodic_unitHelmholtzDerivConv f)) k =
      -(2 * Real.pi * (k 0 : ℝ) / (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)) *
        torusSinCoeff (unitCircleLift hper) k := by
  rw [(torusCoeff_deriv_of_periodic (hasDerivAt_unitHelmholtzConv (hc.intervalIntegrable 0 1))
    (continuous_unitHelmholtzDerivConv hc hper) (periodic_unitHelmholtzConv f)
    (periodic_unitHelmholtzDerivConv f) k).1, torusSinCoeff_unitHelmholtzConv hc hper k]; ring

/-- Sine Fourier coefficients of `unitHelmholtzDerivConv f`. -/
theorem torusSinCoeff_unitHelmholtzDerivConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusSinCoeff (unitCircleLift (periodic_unitHelmholtzDerivConv f)) k =
      (2 * Real.pi * (k 0 : ℝ) / (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2)) *
        torusCosCoeff (unitCircleLift hper) k := by
  rw [(torusCoeff_deriv_of_periodic (hasDerivAt_unitHelmholtzConv (hc.intervalIntegrable 0 1))
    (continuous_unitHelmholtzDerivConv hc hper) (periodic_unitHelmholtzConv f)
    (periodic_unitHelmholtzDerivConv f) k).2, torusCosCoeff_unitHelmholtzConv hc hper k]; ring

/-- Canonical `L²(periodicBoxMeasure 1 1)` element of a continuous `1`-periodic function `f`. -/
def unitCircleToL2 {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1) :
    Lp ℝ 2 (periodicBoxMeasure 1 1) :=
  ContinuousMap.toLp 2 (periodicBoxMeasure 1 1) ℝ
    ⟨unitCircleLift hper, continuous_unitCircleLift hc hper⟩

private lemma unitCircleToL2_ae {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1) :
    ((unitCircleToL2 hc hper : Lp ℝ 2 (periodicBoxMeasure 1 1)) :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] unitCircleLift hper :=
  (ae_periodicBoxMeasure_iff one_pos).mp
    (ContinuousMap.coeFn_toAEEqFun (periodicBoxMeasure 1 1)
      ⟨unitCircleLift hper, continuous_unitCircleLift hc hper⟩)

/-- `unitCircleToL2` preserves cosine Fourier coefficients. -/
@[simp]
theorem torusCosCoeff_unitCircleToL2 {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusCosCoeff (unitCircleToL2 hc hper) k = torusCosCoeff (unitCircleLift hper) k :=
  torusCosCoeff_congr_ae (unitCircleToL2_ae hc hper) k

/-- `unitCircleToL2` preserves sine Fourier coefficients. -/
@[simp]
theorem torusSinCoeff_unitCircleToL2 {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) (k : Fin 1 → ℤ) :
    torusSinCoeff (unitCircleToL2 hc hper) k = torusSinCoeff (unitCircleLift hper) k :=
  torusSinCoeff_congr_ae (unitCircleToL2_ae hc hper) k

private lemma periodicFreqSq_one_finOne (k : Fin 1 → ℤ) :
    periodicFreqSq 1 k = (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
  rw [periodicFreqSq_def]; simp [Finset.univ_unique, Fin.default_eq_zero]

/-- Spectral multiplier `(1 - ∂_x^2)⁻¹ = (1 + periodicFreqSq 1 k)⁻¹` on
`UnitAddTorus.PeriodicSobolev 1 1 m`, constructed from `UnitAddTorus.periodicMultiplierCLM`. -/
def unitHelmholtzMultiplierCLM (m : ℕ) :
    PeriodicSobolev 1 1 m →L[ℝ] PeriodicSobolev 1 1 m :=
  periodicMultiplierCLM (d := 1) (L := 1) (m := m) (s := 0)
    (fun k ↦ (1 + periodicFreqSq 1 k)⁻¹) (fun k ↦ by rw [periodicFreqSq_neg])
    ⟨1, fun k ↦ by
      have h1 : 1 ≤ 1 + periodicFreqSq 1 k := one_le_one_add_periodicFreqSq 1 k
      rw [abs_of_pos (inv_pos.mpr (by linarith)), pow_zero, mul_one]
      exact inv_le_one_of_one_le₀ h1⟩

/-- Definitional unfolding of `unitHelmholtzMultiplierCLM`. -/
theorem unitHelmholtzMultiplierCLM_def (m : ℕ) :
    unitHelmholtzMultiplierCLM m =
      periodicMultiplierCLM (d := 1) (L := 1) (m := m) (s := 0)
        (fun k ↦ (1 + periodicFreqSq 1 k)⁻¹) (fun k ↦ by rw [periodicFreqSq_neg])
        ⟨1, fun k ↦ by
          have h1 : 1 ≤ 1 + periodicFreqSq 1 k := one_le_one_add_periodicFreqSq 1 k
          rw [abs_of_pos (inv_pos.mpr (by linarith)), pow_zero, mul_one]
          exact inv_le_one_of_one_le₀ h1⟩ := by rfl

/-- Cosine Fourier coefficients of `unitHelmholtzMultiplierCLM m u`. -/
@[simp]
theorem torusCosCoeff_unitHelmholtzMultiplierCLM (m : ℕ) (u : PeriodicSobolev 1 1 m)
    (k : Fin 1 → ℤ) :
    torusCosCoeff (unitHelmholtzMultiplierCLM m u).val k =
      (1 + periodicFreqSq 1 k)⁻¹ * torusCosCoeff u.val k := by
  unfold unitHelmholtzMultiplierCLM; exact torusCosCoeff_periodicMultiplierCLM (s := 0) _ _ _ u k

/-- Sine Fourier coefficients of `unitHelmholtzMultiplierCLM m u`. -/
@[simp]
theorem torusSinCoeff_unitHelmholtzMultiplierCLM (m : ℕ) (u : PeriodicSobolev 1 1 m)
    (k : Fin 1 → ℤ) :
    torusSinCoeff (unitHelmholtzMultiplierCLM m u).val k =
      (1 + periodicFreqSq 1 k)⁻¹ * torusSinCoeff u.val k := by
  unfold unitHelmholtzMultiplierCLM; exact torusSinCoeff_periodicMultiplierCLM (s := 0) _ _ _ u k

/-- If `unitCircleToL2 hc hper` lies in `H^m_{\mathrm{per}}([0, 1])`, then the convolution
`unitHelmholtzConv f` lies in `H^{m + 2}_{\mathrm{per}}([0, 1])`. -/
theorem memPeriodicSobolev_unitHelmholtzConv {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) {m : ℕ}
    (hm : MemPeriodicSobolev 1 m (unitCircleToL2 hc hper)) :
    MemPeriodicSobolev 1 (m + 2)
      (unitCircleToL2 (contDiff_two_unitHelmholtzConv hc hper).continuous
        (periodic_unitHelmholtzConv f)) := by
  rw [memPeriodicSobolev_iff] at hm ⊢
  refine hm.congr fun k ↦ ?_
  rw [torusCosCoeff_unitCircleToL2, torusSinCoeff_unitCircleToL2,
    torusCosCoeff_unitCircleToL2, torusSinCoeff_unitCircleToL2,
    torusCosCoeff_unitHelmholtzConv hc hper k, torusSinCoeff_unitHelmholtzConv hc hper k,
    ← periodicFreqSq_one_finOne k, pow_add]
  have hpos : (1 + periodicFreqSq 1 k) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq 1 k)).ne'
  field_simp [hpos]

/-- Canonical `PeriodicSobolev 1 1 (m + 2)` lift of `unitHelmholtzConv f`. -/
def unitCircleConvSobolev {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1)
    {m : ℕ} (hm : MemPeriodicSobolev 1 m (unitCircleToL2 hc hper)) :
    PeriodicSobolev 1 1 (m + 2) :=
  ⟨unitCircleToL2 (contDiff_two_unitHelmholtzConv hc hper).continuous
      (periodic_unitHelmholtzConv f),
    memPeriodicSobolev_unitHelmholtzConv hc hper hm⟩

/-- Definitional unfolding of `unitCircleConvSobolev`. -/
theorem unitCircleConvSobolev_def {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1)
    {m : ℕ} (hm : MemPeriodicSobolev 1 m (unitCircleToL2 hc hper)) :
    (unitCircleConvSobolev hc hper hm).val =
      unitCircleToL2 (contDiff_two_unitHelmholtzConv hc hper).continuous
        (periodic_unitHelmholtzConv f) := by rfl

/-- Canonical `PeriodicSobolev 1 1 0` lift of any continuous `1`-periodic function `f`. -/
def unitCircleToSobolevZero {f : ℝ → ℝ} (hc : Continuous f) (hper : Function.Periodic f 1) :
    PeriodicSobolev 1 1 0 :=
  ⟨unitCircleToL2 hc hper, memPeriodicSobolev_zero_order one_pos _⟩

/-- On `PeriodicSobolev 1 1 m`, `unitHelmholtzConv f` agrees with the spectral multiplier
`UnitAddTorus.periodicMultiplierCLM` with symbol `(1 + periodicFreqSq 1 k)⁻¹`. -/
theorem toLower_unitCircleConvSobolev_eq_periodicMultiplierCLM {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) {m : ℕ}
    (hm : MemPeriodicSobolev 1 m (unitCircleToL2 hc hper)) :
    PeriodicSobolev.toLower (Nat.le_add_right m 2) (unitCircleConvSobolev hc hper hm) =
      unitHelmholtzMultiplierCLM m ⟨unitCircleToL2 hc hper, hm⟩ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_toLower, unitCircleConvSobolev_def, torusCosCoeff_unitCircleToL2,
      torusCosCoeff_unitHelmholtzConv hc hper k, torusCosCoeff_unitHelmholtzMultiplierCLM,
      torusCosCoeff_unitCircleToL2, periodicFreqSq_one_finOne k]
  · rw [PeriodicSobolev.val_toLower, unitCircleConvSobolev_def, torusSinCoeff_unitCircleToL2,
      torusSinCoeff_unitHelmholtzConv hc hper k, torusSinCoeff_unitHelmholtzMultiplierCLM,
      torusSinCoeff_unitCircleToL2, periodicFreqSq_one_finOne k]

/-- The $H^2_{\mathrm{per}}([0, 1])$ lift of `unitHelmholtzConv f` equals
`unitHelmholtzMultiplierCLM 0 (unitCircleToSobolevZero hc hper)` in `H^0_{\mathrm{per}}([0, 1])`. -/
theorem unitCircleConvSobolev_zero_eq_periodicMultiplierCLM {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) :
    PeriodicSobolev.toLower (Nat.zero_le 2)
        (unitCircleConvSobolev hc hper (memPeriodicSobolev_zero_order one_pos _)) =
      unitHelmholtzMultiplierCLM 0 (unitCircleToSobolevZero hc hper) :=
  toLower_unitCircleConvSobolev_eq_periodicMultiplierCLM hc hper
    (memPeriodicSobolev_zero_order one_pos _)

/-- Forward Helmholtz operator `(1 - Δ) = periodicMultiplierCLM (1 + periodicFreqSq 1 k)`
inverts `unitCircleConvSobolev hc hper hm` in `PeriodicSobolev 1 1 m`. -/
theorem unitHelmholtzForward_unitCircleConvSobolev {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) {m : ℕ}
    (hm : MemPeriodicSobolev 1 m (unitCircleToL2 hc hper)) :
    periodicMultiplierCLM (d := 1) (L := 1) (m := m) (s := 1)
        (fun k ↦ 1 + periodicFreqSq 1 k) (fun k ↦ by rw [periodicFreqSq_neg])
        ⟨1, fun k ↦ by
          rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq 1 k)),
            one_mul, pow_one]⟩
        (unitCircleConvSobolev hc hper hm) =
      ⟨unitCircleToL2 hc hper, hm⟩ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicMultiplierCLM, unitCircleConvSobolev_def,
      torusCosCoeff_unitCircleToL2, torusCosCoeff_unitHelmholtzConv hc hper k,
      torusCosCoeff_unitCircleToL2, periodicFreqSq_one_finOne k, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  · rw [torusSinCoeff_periodicMultiplierCLM, unitCircleConvSobolev_def,
      torusSinCoeff_unitCircleToL2, torusSinCoeff_unitHelmholtzConv hc hper k,
      torusSinCoeff_unitCircleToL2, periodicFreqSq_one_finOne k, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]

end FourierBridge

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma cos_two_pi_add_one (t : ℝ) :
    Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Exact evaluation on the constant unit function `f ≡ 1`. -/
theorem unitHelmholtzConv_one (x : ℝ) : unitHelmholtzConv (fun _ ↦ 1) x = 1 :=
  unitHelmholtzConv_const 1 x

/-- Exact evaluation on the fundamental cosine mode `f t = Real.cos (2 * Real.pi * t)`. -/
theorem unitHelmholtzConv_cos_two_pi (x : ℝ) :
    unitHelmholtzConv (fun t ↦ Real.cos (2 * Real.pi * t)) x =
      Real.cos (2 * Real.pi * x) / (1 + (2 * Real.pi) ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
  let u : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t) / (1 + (2 * Real.pi) ^ 2)
  have h2pi : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hu1 : ∀ t : ℝ, HasDerivAt u (-2 * Real.pi * Real.sin (2 * Real.pi * t) /
      (1 + (2 * Real.pi) ^ 2)) t := fun t ↦ by
    convert ((h2pi t).cos).div_const (1 + (2 * Real.pi) ^ 2) using 1; ring
  have hu2 : ∀ t : ℝ, HasDerivAt (deriv u)
      (-(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * t) / (1 + (2 * Real.pi) ^ 2)) t := fun t ↦ by
    rw [show deriv u = fun s ↦ -2 * Real.pi * Real.sin (2 * Real.pi * s) /
        (1 + (2 * Real.pi) ^ 2) from funext fun s ↦ (hu1 s).deriv]
    convert (((h2pi t).sin).const_mul (-2 * Real.pi)).div_const (1 + (2 * Real.pi) ^ 2) using 1
    ring
  have hode : ∀ t, u t - deriv (deriv u) t = f t := fun t ↦ by
    rw [(hu2 t).deriv]; simp only [u, f]
    field_simp [(by positivity : (1 + (2 * Real.pi) ^ 2 : ℝ) ≠ 0)]; ring
  exact (eq_unitHelmholtzConv_of_periodic (by fun_prop) (fun t ↦ cos_two_pi_add_one t)
    (fun t ↦ by simp only [u]; rw [cos_two_pi_add_one t])
    (fun t ↦ (hu1 t).differentiableAt) (fun t ↦ (hu2 t).differentiableAt) hode x).symm

/-- Non-vacuity witness for positivity of `unitHelmholtzConv`. -/
theorem witness_unitHelmholtzConv_pos :
    let f : ℝ → ℝ := fun x ↦ 1 + Real.cos (2 * Real.pi * x)
    Continuous f ∧ Function.Periodic f 1 ∧ (∀ y, 0 ≤ f y) ∧ 0 < f 0 ∧
      ∀ x, 0 < unitHelmholtzConv f x := by
  dsimp only
  have hper : Function.Periodic (fun x : ℝ ↦ 1 + Real.cos (2 * Real.pi * x)) 1 := fun t ↦ by
    dsimp only; rw [cos_two_pi_add_one t]
  have hnn : ∀ y : ℝ, 0 ≤ 1 + Real.cos (2 * Real.pi * y) := fun y ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * y)]
  exact ⟨by fun_prop, hper, hnn, by simp,
    fun x ↦ unitHelmholtzConv_pos_of_nonneg (by fun_prop) hper hnn (x₀ := 0) (by simp) x⟩

/-- Concrete jump-discontinuity witness for `unitHelmholtzDeriv` across `0`. -/
theorem witness_unitHelmholtzDeriv_jump :
    unitHelmholtzDeriv (1 / 4) - unitHelmholtzDeriv (-1 / 4) =
        Real.sinh (-1 / 4) / Real.sinh (1 / 2) ∧
      unitHelmholtzDeriv (1 / 4) - unitHelmholtzDeriv (-1 / 4) < 0 ∧
      ¬ ContinuousAt unitHelmholtzDeriv 0 := by
  have h1 : unitHelmholtzDeriv (1 / 4) = Real.sinh (-1 / 4) / (2 * Real.sinh (1 / 2)) := by
    rw [unitHelmholtzDeriv_eq_on_Ico (by constructor <;> norm_num)]; norm_num
  have h2 : unitHelmholtzDeriv (-1 / 4) = Real.sinh (1 / 4) / (2 * Real.sinh (1 / 2)) := by
    have hper := (periodic_unitHelmholtzDeriv (-1 / 4 : ℝ)).symm
    rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at hper
    rw [hper, unitHelmholtzDeriv_eq_on_Ico (by constructor <;> norm_num)]; norm_num
  have hdiff : unitHelmholtzDeriv (1 / 4) - unitHelmholtzDeriv (-1 / 4) =
      Real.sinh (-1 / 4) / Real.sinh (1 / 2) := by
    rw [h1, h2, show Real.sinh (1 / 4) = -Real.sinh (-1 / 4) by rw [← Real.sinh_neg]; norm_num]
    field_simp [sinh_half_pos.ne']; ring
  exact ⟨hdiff, hdiff ▸ div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (by norm_num)) sinh_half_pos,
    not_continuousAt_unitHelmholtzDeriv_zero⟩

end Witnesses

end Fourier
