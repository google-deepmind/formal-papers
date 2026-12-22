module

public import PaperLib.Analysis.Fourier.WienerAlgebra

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Fourier Multipliers and Katznelson's $C^1$ Embedding

This module develops bounded Fourier multipliers on `DiscreteConvolution.AddLpOneAlgebra ℤ`
(shift, Cayley, resolvent, and strongly continuous Schrödinger propagators), cubic nonlinearity
Lipschitz estimates, and Katznelson's quantitative
$C^1(\mathbb{T}_T) \hookrightarrow A(\mathbb{T}_T)$ embedding with continuous parameter dependence.

## Main declarations

* `DiscreteConvolution.AddLpOneAlgebra.{fourierMultiplier, shiftMultiplier, cayleyMultiplier,
  resolventMultiplier, schrodingerMultiplier, continuous_schrodingerMultiplier_apply}`,
  `AddCircle.fourierSynthesis_shiftMultiplier`: bounded Fourier multipliers and propagators.
* `DiscreteConvolution.AddLpOneAlgebra.{cubicAlg, norm_cubicAlg_sub_le, norm_single_one_mul}`:
  cubic nonlinearity bounds and modulation isometry.
* `AddCircle.{periodicToContinuousMap, katznelsonConst, katznelson_mem_wienerSubalgebra,
  katznelson_wienerNorm_le, norm_eval_le_wienerNorm, wienerNorm_mul_le,
  continuous_fourierAnalysis_of_contDiff, continuous_wienerNorm_of_contDiff}`: periodic-to-circle
  bridge, Katznelson's quantitative $C^1 \hookrightarrow A(\mathbb{T}_T)$ embedding, and parameter
  continuity.

## References

* H. Helson, J.-P. Kahane, Y. Katznelson, and W. Rudin, *The functions which operate on Fourier
  transforms*, Acta Math. **102** (1959), 135–157, `doi:10.1007/bf02559571`.
* E. Kaniuth, *A Course in Commutative Banach Algebras*, Grad. Texts in Math. **246**, Springer,
  New York, 2009, `doi:10.1007/978-0-387-72476-8`.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge Univ. Press, 2004,
  `doi:10.1017/cbo9781139165372`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, `doi:10.1002/9781118165621`.
* N. Wiener, *Tauberian theorems*, Ann. of Math. **33** (1932), 1–100, `doi:10.2307/1968102`.
* David Blessing, J. D. Mireles James, *Weighted Birkhoff Averages and the Parameterization
  Method*, arXiv:2306.16597 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace DiscreteConvolution
namespace AddLpOneAlgebra

/-! ### Bounded Fourier multipliers on `AddLpOneAlgebra ℤ` -/

section FourierMultipliers

private theorem memℓp_mul_symbol (m : ℤ → ℂ) (M : ℝ) (hm : ∀ k, ‖m k‖ ≤ M)
    (a : AddLpOneAlgebra ℤ) : Memℓp (fun k : ℤ ↦ m k * a.ofConv k) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _))
    (a.summable_norm_ofConv.mul_left M)

private theorem norm_toConv_mul_symbol_le (m : ℤ → ℂ) (M : ℝ) (hm : ∀ k, ‖m k‖ ≤ M)
    (a : AddLpOneAlgebra ℤ) :
    ‖toConv ⟨fun k : ℤ ↦ m k * a.ofConv k, memℓp_mul_symbol m M hm a⟩‖ ≤ M * ‖a‖ :=
  hasSum_le
    (fun k ↦ by
      change ‖m k * a.ofConv k‖ ≤ M * ‖a.ofConv k‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _))
    (hasSum_norm _) ((hasSum_norm a).mul_left M)

/-- The bounded linear Fourier multiplier on `AddLpOneAlgebra ℤ` multiplying the `k`-th frequency
coefficient by `m k`, where `‖m k‖ ≤ M` uniformly. -/
def fourierMultiplier (m : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M) :
    AddLpOneAlgebra ℤ →L[ℂ] AddLpOneAlgebra ℤ where
  toFun a := toConv ⟨fun k : ℤ ↦ m k * a.ofConv k, memℓp_mul_symbol m M hm a⟩
  map_add' a b := by ext k; simp [mul_add]
  map_smul' c a := by ext k; simp [mul_left_comm]
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun a b ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, show
      toConv ⟨fun k : ℤ ↦ m k * a.ofConv k, memℓp_mul_symbol m M hm a⟩ -
        toConv ⟨fun k : ℤ ↦ m k * b.ofConv k, memℓp_mul_symbol m M hm b⟩ =
        toConv ⟨fun k : ℤ ↦ m k * (a - b).ofConv k, memℓp_mul_symbol m M hm (a - b)⟩ by
      ext k; simp [mul_sub]]
    exact norm_toConv_mul_symbol_le m M hm (a - b)

@[simp, grind =] theorem ofConv_fourierMultiplier_apply (m : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) (a : AddLpOneAlgebra ℤ) (k : ℤ) :
    (fourierMultiplier m M hM hm a).ofConv k = m k * a.ofConv k := (rfl)

/-- Norm bound for a bounded Fourier multiplier on `AddLpOneAlgebra ℤ`. -/
theorem norm_fourierMultiplier_le (m : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M)
    (a : AddLpOneAlgebra ℤ) : ‖fourierMultiplier m M hM hm a‖ ≤ M * ‖a‖ :=
  norm_toConv_mul_symbol_le m M hm a

/-- Operator norm bound for a bounded Fourier multiplier on `AddLpOneAlgebra ℤ`. -/
theorem opNorm_fourierMultiplier_le (m : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M) :
    ‖fourierMultiplier m M hM hm‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_fourierMultiplier_le m M hM hm)

/-- A Fourier multiplier with unimodular symbol (`∀ k, ‖m k‖ = 1`) is an isometry. -/
theorem norm_fourierMultiplier_eq_of_norm_eq_one (m : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) (h1 : ∀ k, ‖m k‖ = 1) (a : AddLpOneAlgebra ℤ) :
    ‖fourierMultiplier m M hM hm a‖ = ‖a‖ := by
  rw [← tsum_norm_ofConv, ← tsum_norm_ofConv]
  exact tsum_congr fun k ↦ by rw [ofConv_fourierMultiplier_apply, norm_mul, h1 k, one_mul]

/-- Composition of two bounded Fourier multipliers multiplies their symbols pointwise. -/
theorem fourierMultiplier_comp (m₁ m₂ : ℤ → ℂ) (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : ∀ k, ‖m₁ k‖ ≤ M₁) (hm₂ : ∀ k, ‖m₂ k‖ ≤ M₂) :
    (fourierMultiplier m₁ M₁ hM₁ hm₁).comp (fourierMultiplier m₂ M₂ hM₂ hm₂) =
      fourierMultiplier (fun k ↦ m₁ k * m₂ k) (M₁ * M₂) (mul_nonneg hM₁ hM₂)
        (fun k ↦ by rw [norm_mul]; exact mul_le_mul (hm₁ k) (hm₂ k) (norm_nonneg _) hM₁) := by
  ext a k; simp [mul_assoc]

/-- The constant-`1` Fourier multiplier is the identity operator on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem fourierMultiplier_one (M : ℝ) (hM : 0 ≤ M) (hm : ∀ _ : ℤ, ‖(1 : ℂ)‖ ≤ M) :
    fourierMultiplier (fun _ ↦ (1 : ℂ)) M hM hm = ContinuousLinearMap.id ℂ _ := by
  ext a k; simp

/-! ### Shift, Cayley, resolvent, and Schrödinger multipliers -/

private theorem norm_shiftSymbol (T h : ℝ) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k * h / T)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ) / (T : ℂ)) =
      ((2 * Real.pi * (k : ℝ) * h / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Frequency-side translation multiplier `k ↦ exp(2πi k h / T)` on `AddLpOneAlgebra ℤ`. -/
def shiftMultiplier (T h : ℝ) : AddLpOneAlgebra ℤ →L[ℂ] AddLpOneAlgebra ℤ :=
  fourierMultiplier (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * k * h / T)) 1 zero_le_one
    (fun k ↦ (norm_shiftSymbol T h k).le)

@[simp, grind =] theorem ofConv_shiftMultiplier_apply (T h : ℝ) (a : AddLpOneAlgebra ℤ) (k : ℤ) :
    (shiftMultiplier T h a).ofConv k =
      Complex.exp (2 * Real.pi * Complex.I * k * h / T) * a.ofConv k := (rfl)

/-- `shiftMultiplier T h` is an isometry on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem norm_shiftMultiplier (T h : ℝ) (a : AddLpOneAlgebra ℤ) :
    ‖shiftMultiplier T h a‖ = ‖a‖ :=
  norm_fourierMultiplier_eq_of_norm_eq_one _ 1 zero_le_one _ (norm_shiftSymbol T h) a

@[simp] theorem shiftMultiplier_zero (T : ℝ) :
    shiftMultiplier T 0 = ContinuousLinearMap.id ℂ _ := by ext a k; simp

/-- Composition law for `shiftMultiplier T`: shifts add. -/
theorem shiftMultiplier_add (T h₁ h₂ : ℝ) (a : AddLpOneAlgebra ℤ) :
    shiftMultiplier T (h₁ + h₂) a = shiftMultiplier T h₁ (shiftMultiplier T h₂ a) := by
  ext k; simp only [ofConv_shiftMultiplier_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private theorem norm_cayleySymbol (μ : ℤ → ℝ) (k : ℤ) :
    ‖-(((μ k : ℂ) - Complex.I) / ((μ k : ℂ) + Complex.I))‖ = 1 := by
  have hne : (μ k : ℂ) + Complex.I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hstar : star ((μ k : ℂ) + Complex.I) = (μ k : ℂ) - Complex.I := by simp [sub_eq_add_neg]
  rw [norm_neg, norm_div, ← hstar, norm_star, div_self (norm_ne_zero_iff.2 hne)]

/-- The Cayley transform Fourier multiplier `k ↦ -(μ k - i) / (μ k + i)` on `AddLpOneAlgebra ℤ`. -/
def cayleyMultiplier (μ : ℤ → ℝ) : AddLpOneAlgebra ℤ →L[ℂ] AddLpOneAlgebra ℤ :=
  fourierMultiplier (fun k ↦ -(((μ k : ℂ) - Complex.I) / ((μ k : ℂ) + Complex.I))) 1 zero_le_one
    (fun k ↦ (norm_cayleySymbol μ k).le)

@[simp, grind =] theorem ofConv_cayleyMultiplier_apply (μ : ℤ → ℝ) (a : AddLpOneAlgebra ℤ)
    (k : ℤ) :
    (cayleyMultiplier μ a).ofConv k =
      -(((μ k : ℂ) - Complex.I) / ((μ k : ℂ) + Complex.I)) * a.ofConv k := (rfl)

/-- `cayleyMultiplier μ` is an isometry on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem norm_cayleyMultiplier (μ : ℤ → ℝ) (a : AddLpOneAlgebra ℤ) :
    ‖cayleyMultiplier μ a‖ = ‖a‖ :=
  norm_fourierMultiplier_eq_of_norm_eq_one _ 1 zero_le_one _ (norm_cayleySymbol μ) a

private theorem norm_resolventSymbol_le (μ : ℤ → ℝ) (k : ℤ) :
    ‖((μ k : ℂ) + Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ ((show (1 : ℝ) = |((μ k : ℂ) + Complex.I).im| by simp).trans_le
    (Complex.abs_im_le_norm _))

/-- The resolvent Fourier multiplier `k ↦ (μ k + i)⁻¹` on `AddLpOneAlgebra ℤ`. -/
def resolventMultiplier (μ : ℤ → ℝ) : AddLpOneAlgebra ℤ →L[ℂ] AddLpOneAlgebra ℤ :=
  fourierMultiplier (fun k ↦ ((μ k : ℂ) + Complex.I)⁻¹) 1 zero_le_one
    (norm_resolventSymbol_le μ)

@[simp, grind =] theorem ofConv_resolventMultiplier_apply (μ : ℤ → ℝ) (a : AddLpOneAlgebra ℤ)
    (k : ℤ) : (resolventMultiplier μ a).ofConv k = ((μ k : ℂ) + Complex.I)⁻¹ * a.ofConv k := (rfl)

/-- `resolventMultiplier μ` is contractive on `AddLpOneAlgebra ℤ`. -/
theorem norm_resolventMultiplier_le (μ : ℤ → ℝ) (a : AddLpOneAlgebra ℤ) :
    ‖resolventMultiplier μ a‖ ≤ ‖a‖ :=
  (norm_fourierMultiplier_le _ 1 zero_le_one (norm_resolventSymbol_le μ) a).trans_eq (one_mul _)

private theorem norm_schrodingerSymbol (ε t : ℝ) (k : ℤ) :
    ‖Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ) =
      ((-(ε / 2 * (k : ℝ) ^ 2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The free Schrödinger Fourier multiplier `k ↦ exp(-i (ε / 2) k² t)` on `AddLpOneAlgebra ℤ`. -/
def schrodingerMultiplier (ε t : ℝ) : AddLpOneAlgebra ℤ →L[ℂ] AddLpOneAlgebra ℤ :=
  fourierMultiplier
    (fun k ↦ Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)))
    1 zero_le_one (fun k ↦ (norm_schrodingerSymbol ε t k).le)

@[simp, grind =] theorem ofConv_schrodingerMultiplier_apply (ε t : ℝ) (a : AddLpOneAlgebra ℤ)
    (k : ℤ) :
    (schrodingerMultiplier ε t a).ofConv k =
      Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) * a.ofConv k := (rfl)

/-- `schrodingerMultiplier ε t` is an isometry on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem norm_schrodingerMultiplier (ε t : ℝ) (a : AddLpOneAlgebra ℤ) :
    ‖schrodingerMultiplier ε t a‖ = ‖a‖ :=
  norm_fourierMultiplier_eq_of_norm_eq_one _ 1 zero_le_one _ (norm_schrodingerSymbol ε t) a

/-- At `t = 0`, `schrodingerMultiplier ε 0` is the identity operator on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem schrodingerMultiplier_zero (ε : ℝ) :
    schrodingerMultiplier ε 0 = ContinuousLinearMap.id ℂ _ := by ext a k; simp

/-- Group law for `schrodingerMultiplier ε`: time translations compose additively. -/
theorem schrodingerMultiplier_add (ε t s : ℝ) (a : AddLpOneAlgebra ℤ) :
    schrodingerMultiplier ε (t + s) a =
      schrodingerMultiplier ε t (schrodingerMultiplier ε s a) := by
  ext k; simp only [ofConv_schrodingerMultiplier_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Strong continuity of the Schrödinger multiplier group `t ↦ schrodingerMultiplier ε t a`. -/
theorem continuous_schrodingerMultiplier_apply (ε : ℝ) (a : AddLpOneAlgebra ℤ) :
    Continuous fun t : ℝ ↦ schrodingerMultiplier ε t a := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let m : ℝ → ℤ → ℂ := fun t k ↦
    Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))
  have hnorm (t : ℝ) : ‖schrodingerMultiplier ε t a - schrodingerMultiplier ε t₀ a‖ =
      ∑' k : ℤ, ‖(m t k - m t₀ k) * a.ofConv k‖ := by
    rw [← tsum_norm_ofConv]
    exact tsum_congr fun k ↦ by
      simp only [ofConv_sub_apply, ofConv_schrodingerMultiplier_apply, m, sub_mul]
  simp_rw [hnorm]
  have hlim : Tendsto (fun t : ℝ ↦ ∑' k : ℤ, ‖(m t k - m t₀ k) * a.ofConv k‖) (𝓝 t₀)
      (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (a.summable_norm_ofConv.mul_left 2) (fun k ↦ ?_)
      (Eventually.of_forall fun t k ↦ ?_)
    · have hc : Continuous fun t : ℝ ↦ ‖(m t k - m t₀ k) * a.ofConv k‖ :=
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).mul continuous_const).norm
      simpa using (hc.continuousAt (x := t₀)).tendsto
    · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
      rw [norm_schrodingerSymbol, norm_schrodingerSymbol]; norm_num
  simpa only [tsum_zero] using hlim

end FourierMultipliers

/-! ### Cubic nonlinearity and modulation isometry -/

section Nonlinearities
variable {G : Type*} [AddGroup G]

/-- The cubic nonlinearity `a * star a * a` in `AddLpOneAlgebra G`. -/
def cubicAlg (a : AddLpOneAlgebra G) : AddLpOneAlgebra G := a * star a * a

/-- Definitional equation `cubicAlg a = a * star a * a`. -/
theorem cubicAlg_def (a : AddLpOneAlgebra G) : cubicAlg a = a * star a * a := (rfl)

/-- Cubic norm bound `‖cubicAlg a‖ ≤ ‖a‖ ^ 3`. -/
theorem norm_cubicAlg_le (a : AddLpOneAlgebra G) : ‖cubicAlg a‖ ≤ ‖a‖ ^ 3 :=
  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq
    (by rw [norm_star]; ring)

/-- Local Lipschitz bound for `cubicAlg` in `AddLpOneAlgebra G`. -/
theorem norm_cubicAlg_sub_le (a b : AddLpOneAlgebra G) :
    ‖cubicAlg a - cubicAlg b‖ ≤ (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
  have hsplit : cubicAlg a - cubicAlg b =
      (a - b) * star a * a + b * (star a - star b) * a + b * star b * (a - b) := by
    simp only [cubicAlg_def, sub_mul, mul_sub]; abel
  have hmul3 (x y z : AddLpOneAlgebra G) : ‖x * y * z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h1 : ‖(a - b) * star a * a‖ ≤ ‖a‖ ^ 2 * ‖a - b‖ :=
    (hmul3 _ _ _).trans_eq (by rw [norm_star]; ring)
  have h2 : ‖b * (star a - star b) * a‖ ≤ ‖a‖ * ‖b‖ * ‖a - b‖ :=
    (hmul3 _ _ _).trans_eq (by rw [← star_sub, norm_star]; ring)
  have h3 : ‖b * star b * (a - b)‖ ≤ ‖b‖ ^ 2 * ‖a - b‖ :=
    (hmul3 _ _ _).trans_eq (by rw [norm_star]; ring)
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Left multiplication by a unit point mass `single m 1` shifts coordinates by `g ↦ g - m`. -/
theorem ofConv_single_one_mul (m : G) (a : AddLpOneAlgebra G) (g : G) :
    (single m 1 * a).ofConv g = a.ofConv (g - m) := by
  rw [ofConv_mul_apply, tsum_eq_single m (fun h hh ↦ by rw [ofConv_single_of_ne 1 hh, zero_mul]),
    ofConv_single_self, one_mul]

/-- Modulation isometry: left multiplication by `single m 1` preserves the $\ell^1$ norm. -/
@[simp] theorem norm_single_one_mul (m : G) (a : AddLpOneAlgebra G) : ‖single m 1 * a‖ = ‖a‖ := by
  have hsum : HasSum (fun g : G ↦ ‖(single m 1 * a).ofConv g‖) ‖a‖ := by
    simpa only [Function.comp_def, Equiv.subRight_apply, ofConv_single_one_mul] using
      (Equiv.subRight m).hasSum_iff.2 (hasSum_norm a)
  exact (hasSum_norm (single m 1 * a)).unique hsum

end Nonlinearities

end AddLpOneAlgebra
end DiscreteConvolution

namespace AddCircle
open DiscreteConvolution

/-! ### Shift bridge and Wiener-norm evaluation and product bounds -/

section WienerBounds
variable {T : ℝ} [hT : Fact (0 < T)]

/-- Fourier synthesis intertwines `AddLpOneAlgebra.shiftMultiplier T h` with circle translation. -/
theorem fourierSynthesis_shiftMultiplier (h : ℝ) (a : AddLpOneAlgebra ℤ) (x : AddCircle T) :
    fourierSynthesis T (AddLpOneAlgebra.shiftMultiplier T h a) x =
      fourierSynthesis T a (x + (h : AddCircle T)) := by
  rw [fourierSynthesis_apply, fourierSynthesis_apply]
  refine tsum_congr fun k ↦ ?_
  conv_rhs =>
    rw [fourier_apply, smul_add, toCircle_add, Circle.coe_mul, ← fourier_apply, fourier_coe_apply']
  rw [AddLpOneAlgebra.ofConv_shiftMultiplier_apply]; ring

/-- Real-coordinate form of `fourierSynthesis_shiftMultiplier`. -/
theorem fourierSynthesis_shiftMultiplier_coe (h : ℝ) (a : AddLpOneAlgebra ℤ) (x : ℝ) :
    fourierSynthesis T (AddLpOneAlgebra.shiftMultiplier T h a) (x : AddCircle T) =
      fourierSynthesis T a ((x + h : ℝ) : AddCircle T) := by
  rw [fourierSynthesis_shiftMultiplier, QuotientAddGroup.mk_add]

private theorem fourierSynthesis_symm_eq (f : wienerSubalgebra T) :
    fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) = (f : C(AddCircle T, ℂ)) := by
  rw [← coe_fourierSynthesisStarAlgEquiv_apply, (fourierSynthesisStarAlgEquiv T).apply_symm_apply]

/-- The $\ell^1$ norm of `(fourierSynthesisStarAlgEquiv T).symm f` equals `wienerNorm f`. -/
@[simp] theorem norm_fourierSynthesisStarAlgEquiv_symm (f : wienerSubalgebra T) :
    ‖(fourierSynthesisStarAlgEquiv T).symm f‖ =
      wienerNorm ((f : C(AddCircle T, ℂ)) : AddCircle T → ℂ) := by
  rw [← wienerNorm_fourierSynthesis (T := T), fourierSynthesis_symm_eq]

/-- Every `f ∈ wienerSubalgebra T` satisfies the pointwise bound `‖f x‖ ≤ wienerNorm f`. -/
theorem norm_eval_le_wienerNorm {f : C(AddCircle T, ℂ)} (hf : f ∈ wienerSubalgebra T)
    (x : AddCircle T) : ‖f x‖ ≤ wienerNorm (f : AddCircle T → ℂ) := by
  let a := (fourierSynthesisStarAlgEquiv T).symm ⟨f, hf⟩
  have ha : fourierSynthesis T a = f := fourierSynthesis_symm_eq ⟨f, hf⟩
  calc ‖f x‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x
    _ ≤ ‖a‖ := ha ▸ norm_fourierSynthesis_le a
    _ = wienerNorm (f : AddCircle T → ℂ) := by rw [← wienerNorm_fourierSynthesis (T := T), ha]

/-- Submultiplicativity of `wienerNorm` on `wienerSubalgebra T`. -/
theorem wienerNorm_mul_le {f g : C(AddCircle T, ℂ)}
    (hf : f ∈ wienerSubalgebra T) (hg : g ∈ wienerSubalgebra T) :
    wienerNorm ((f * g : C(AddCircle T, ℂ)) : AddCircle T → ℂ) ≤
      wienerNorm (f : AddCircle T → ℂ) * wienerNorm (g : AddCircle T → ℂ) := by
  let a := (fourierSynthesisStarAlgEquiv T).symm ⟨f, hf⟩
  let b := (fourierSynthesisStarAlgEquiv T).symm ⟨g, hg⟩
  have ha : fourierSynthesis T a = f := fourierSynthesis_symm_eq ⟨f, hf⟩
  have hb : fourierSynthesis T b = g := fourierSynthesis_symm_eq ⟨g, hg⟩
  rw [← (show fourierSynthesis T (a * b) = f * g by rw [fourierSynthesis_mul, ha, hb]),
    wienerNorm_fourierSynthesis]
  exact (AddLpOneAlgebra.norm_mul_le a b).trans_eq <| by
    rw [← wienerNorm_fourierSynthesis (T := T) a, ← wienerNorm_fourierSynthesis (T := T) b, ha, hb]

end WienerBounds

/-! ### Periodic-to-circle bridge and Katznelson's $C^1$ embedding -/

section Katznelson

/-- Lift a continuous `T`-periodic function `f : ℝ → ℂ` to a continuous map on `AddCircle T`. -/
def periodicToContinuousMap {T : ℝ} {f : ℝ → ℂ} (hper : Function.Periodic f T)
    (hcont : Continuous f) : C(AddCircle T, ℂ) :=
  ⟨hper.lift, continuous_coinduced_dom.2 hcont⟩

@[simp, grind =] theorem periodicToContinuousMap_coe {T : ℝ} {f : ℝ → ℂ}
    (hper : Function.Periodic f T) (hcont : Continuous f) (x : ℝ) :
    periodicToContinuousMap hper hcont (x : AddCircle T) = f x := hper.lift_coe x

/-- Explicit constant in Katznelson's $C^1(\mathbb{T}_T) \hookrightarrow A(\mathbb{T}_T)$ bound. -/
def katznelsonConst (T : ℝ) : ℝ :=
  Real.sqrt (∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 : ℝ)) * Real.sqrt 2 * max 1 (T / (2 * Real.pi))

/-- Definitional equation for `katznelsonConst T`. -/
theorem katznelsonConst_def (T : ℝ) :
    katznelsonConst T =
      Real.sqrt (∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 : ℝ)) * Real.sqrt 2 *
        max 1 (T / (2 * Real.pi)) := (rfl)

/-- `katznelsonConst T` is strictly positive for every `T : ℝ`. -/
theorem katznelsonConst_pos (T : ℝ) : 0 < katznelsonConst T := by
  have hsum : Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ) := by
    simp_rw [← TauCeti.CircleSobolev.weight_def]
    exact (TauCeti.CircleSobolev.summable_weight_iff (r := -2)).2 (by norm_num)
  have h0 : (1 : ℝ) ≤ ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 : ℝ) := by
    simpa using hsum.le_tsum (0 : ℤ) fun n _ ↦ by positivity
  rw [katznelsonConst_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 two_pos))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem periodic_deriv {T : ℝ} {f : ℝ → ℂ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  rw [← deriv_comp_add_const f T x, show (fun y : ℝ ↦ f (y + T)) = f from funext hper]

private theorem norm_ofContinuousMap_le_of_forall_le {T : ℝ} [hT : Fact (0 < T)]
    (F : C(AddCircle T, ℂ)) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ y : AddCircle T, ‖F y‖ ≤ M) :
    ‖TauCeti.CircleSobolev.ofContinuousMap T F‖ ≤ M := by
  have htoLp : TauCeti.CircleSobolev.toLpₗᵢ T (TauCeti.CircleSobolev.ofContinuousMap T F) =
      ContinuousMap.toLp 2 (haarAddCircle (T := T)) ℂ F :=
    fourierBasis.repr.injective (lp.ext (funext fun n ↦ by
      rw [fourierBasis_repr, fourierBasis_repr, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ,
        TauCeti.CircleSobolev.coeff_ofContinuousMap, fourierCoeff_toLp]))
  rw [← (TauCeti.CircleSobolev.toLpₗᵢ T).norm_map, htoLp]
  have hae : ∀ᵐ y ∂haarAddCircle (T := T),
      ‖(ContinuousMap.toLp 2 (haarAddCircle (T := T)) ℂ F : AddCircle T → ℂ) y‖ ≤ M := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := T)) (𝕜 := ℂ) F]
      with y hy
    rw [hy]; exact hF y
  simpa [MeasureTheory.measureUnivNNReal, measure_univ] using
    MeasureTheory.Lp.norm_le_of_ae_bound hM hae

private theorem exists_circleSobolev_one_of_contDiff {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ 1 f) :
    ∃ a : TauCeti.CircleSobolev 1 ℂ,
      TauCeti.CircleSobolev.toContinuousMap T (by norm_num) a =
        periodicToContinuousMap hper hf.continuous ∧
      TauCeti.CircleSobolev.derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a =
        TauCeti.CircleSobolev.ofContinuousMap T
          (periodicToContinuousMap (periodic_deriv hper) (hf.continuous_deriv le_rfl)) := by
  let F := periodicToContinuousMap hper hf.continuous
  let G := periodicToContinuousMap (periodic_deriv hper) (hf.continuous_deriv le_rfl)
  refine TauCeti.CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq T F G fun x ↦ ?_
  rw [show (fun y : ℝ ↦ F y) = f from funext fun y ↦ periodicToContinuousMap_coe hper _ y,
    periodicToContinuousMap_coe]
  exact (hf.differentiable one_ne_zero x).hasDerivAt

/-- **Katznelson's $C^1$ embedding theorem**: every `T`-periodic $C^1$ function on `ℝ` lifts into
the Wiener algebra `wienerSubalgebra T`. -/
theorem katznelson_mem_wienerSubalgebra {T : ℝ} [Fact (0 < T)] {f : ℝ → ℂ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ 1 f) :
    periodicToContinuousMap hper hf.continuous ∈ wienerSubalgebra T := by
  obtain ⟨a, haF, -⟩ := exists_circleSobolev_one_of_contDiff hper hf
  rw [← haF]; exact toContinuousMap_mem_wienerSubalgebra (by norm_num) a

/-- **Katznelson's quantitative Wiener-norm bound**: for any `T`-periodic $C^1$ function `f` with
`‖f x‖ ≤ M₀` and `‖deriv f x‖ ≤ M₁` everywhere, `wienerNorm` of its circle lift is bounded by
`katznelsonConst T * (M₀ + M₁)`. -/
theorem katznelson_wienerNorm_le {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℂ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ 1 f) {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf₀ : ∀ x : ℝ, ‖f x‖ ≤ M₀) (hf₁ : ∀ x : ℝ, ‖deriv f x‖ ≤ M₁) :
    wienerNorm (periodicToContinuousMap hper hf.continuous : AddCircle T → ℂ) ≤
      katznelsonConst T * (M₀ + M₁) := by
  obtain ⟨a, haF, haG⟩ := exists_circleSobolev_one_of_contDiff hper hf
  have hF_norm : ‖TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) a‖ ≤ M₀ := by
    rw [← TauCeti.CircleSobolev.ofContinuousMap_toContinuousMap T (by norm_num) a, haF]
    exact norm_ofContinuousMap_le_of_forall_le _ hM₀ fun y ↦
      QuotientAddGroup.induction_on y fun x ↦ by rw [periodicToContinuousMap_coe]; exact hf₀ x
  have hG_norm :
      ‖TauCeti.CircleSobolev.derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a‖ ≤ M₁ := by
    rw [haG]
    exact norm_ofContinuousMap_le_of_forall_le _ hM₁ fun y ↦
      QuotientAddGroup.induction_on y fun x ↦ by rw [periodicToContinuousMap_coe]; exact hf₁ x
  set C : ℝ := max 1 (T / (2 * Real.pi))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCT : T / (2 * Real.pi) ≤ C := le_max_right _ _
  have hTdiv : 0 ≤ T / (2 * Real.pi) := div_nonneg hT.out.le (by positivity)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have ha_sq : ‖a‖ ^ 2 ≤ (Real.sqrt 2 * C * (M₀ + M₁)) ^ 2 := by
    have hsob :=
      TauCeti.CircleSobolev.norm_sq_le_of_derivative T (show (0 : ℝ) + 1 = 1 by norm_num) a
    have h1 : 1 ≤ C ^ 2 := by nlinarith
    have h2 : (T / (2 * Real.pi)) ^ 2 ≤ C ^ 2 := by nlinarith
    calc ‖a‖ ^ 2 ≤ 2 * M₀ ^ 2 + 2 * (T / (2 * Real.pi)) ^ 2 * M₁ ^ 2 := hsob.trans (by gcongr)
      _ ≤ 2 * C ^ 2 * M₀ ^ 2 + 2 * C ^ 2 * M₁ ^ 2 := by nlinarith [sq_nonneg M₀, sq_nonneg M₁]
      _ ≤ 2 * C ^ 2 * (M₀ + M₁) ^ 2 := by nlinarith [mul_nonneg hM₀ hM₁, sq_nonneg C]
      _ = (Real.sqrt 2 * C * (M₀ + M₁)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have ha_le : ‖a‖ ≤ Real.sqrt 2 * C * (M₀ + M₁) :=
    (sq_le_sq₀ (norm_nonneg a) (by positivity)).1 ha_sq
  have hbern := wienerNorm_toContinuousMap_le (T := T) (by norm_num : (1 / 2 : ℝ) < 1) a
  rw [haF, show (-2 * (1 : ℝ)) = (-2 : ℝ) by norm_num] at hbern
  exact hbern.trans ((mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg _)).trans_eq
    (by rw [katznelsonConst_def]; ring))

private theorem exists_periodic_mem_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) T, ∀ {g : ℝ → ℂ}, Function.Periodic g T → g x = g y := by
  let k : ℤ := ⌊x / T⌋; let y : ℝ := x - k * T
  refine ⟨y, ⟨?_, ?_⟩, fun {g} hg ↦ ?_⟩
  · have := (le_div_iff₀ hT).1 (Int.floor_le (x / T)); linarith
  · have := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (x / T)); linarith
  · rw [show x = y + k * T by simp [y], hg.int_mul k y]

private theorem deriv_uncurry_eq {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (t x : ℝ) : deriv (f t) x = fderiv ℝ (Function.uncurry f) (t, x) (0, 1) := by
  have h2 : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hf.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h2).deriv

/-- Continuity of the Fourier-coefficient map `t ↦ (fourierSynthesisStarAlgEquiv T).symm (f t)`
into `AddLpOneAlgebra ℤ` for any jointly $C^1$ family `f : ℝ → ℝ → ℂ` that is `T`-periodic in the
second variable. -/
theorem continuous_fourierAnalysis_of_contDiff {T : ℝ} [hT : Fact (0 < T)] {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hper : ∀ t : ℝ, Function.Periodic (f t) T) :
    Continuous fun t : ℝ ↦
      (fourierSynthesisStarAlgEquiv T).symm
        ⟨periodicToContinuousMap (hper t) (hf.comp (contDiff_const.prodMk contDiff_id)).continuous,
          katznelson_mem_wienerSubalgebra (hper t)
            (hf.comp (contDiff_const.prodMk contDiff_id))⟩ := by
  have hft (t : ℝ) : ContDiff ℝ 1 (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hcont_deriv : Continuous fun p : ℝ × ℝ ↦ deriv (f p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) from
      funext fun ⟨t, x⟩ ↦ deriv_uncurry_eq hf t x]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  rw [Metric.continuous_iff]; intro t₀ ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let η : ℝ := ε / (4 * katznelsonConst T)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) (katznelsonConst_pos T))
  obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf.continuous.continuousOn) η hη
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hcont_deriv.continuousOn) η hη
  refine ⟨min 1 (min δ₀ δ₁), lt_min zero_lt_one (lt_min hδ₀ hδ₁), fun t ht ↦ ?_⟩
  have ht1 : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ₀ : dist t t₀ < δ₀ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have htδ₁ : dist t t₀ < δ₁ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  have htIcc : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
    rw [Real.dist_eq, abs_sub_lt_iff] at ht1; exact ⟨by linarith, by linarith⟩
  have ht₀Icc : t₀ ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
  have hdiff_per : Function.Periodic (fun x : ℝ ↦ f t x - f t₀ x) T := (hper t).sub (hper t₀)
  have hdiff_cd : ContDiff ℝ 1 (fun x : ℝ ↦ f t x - f t₀ x) := (hft t).sub (hft t₀)
  have hbd_val (x : ℝ) : ‖f t x - f t₀ x‖ ≤ η := by
    obtain ⟨y, hy, hxy⟩ := exists_periodic_mem_Icc hT.out x
    rw [hxy hdiff_per, ← dist_eq_norm]
    exact (hbd₀ (t, y) ⟨htIcc, hy⟩ (t₀, y) ⟨ht₀Icc, hy⟩
      (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using htδ₀)).le
  have hbd_der (x : ℝ) : ‖deriv (fun y : ℝ ↦ f t y - f t₀ y) x‖ ≤ η := by
    rw [deriv_fun_sub ((hft t).differentiable one_ne_zero x)
      ((hft t₀).differentiable one_ne_zero x)]
    obtain ⟨y, hy, hxy⟩ := exists_periodic_mem_Icc hT.out x
    have hper_der : Function.Periodic (fun z : ℝ ↦ deriv (f t) z - deriv (f t₀) z) T :=
      (periodic_deriv (hper t)).sub (periodic_deriv (hper t₀))
    rw [hxy hper_der, ← dist_eq_norm]
    exact (hbd₁ (t, y) ⟨htIcc, hy⟩ (t₀, y) ⟨ht₀Icc, hy⟩
      (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using htδ₁)).le
  have hsub_map : periodicToContinuousMap (hper t) (hft t).continuous -
        periodicToContinuousMap (hper t₀) (hft t₀).continuous =
      periodicToContinuousMap hdiff_per hdiff_cd.continuous := by
    ext z; exact QuotientAddGroup.induction_on z fun x ↦ by simp
  rw [dist_eq_norm, ← map_sub, norm_fourierSynthesisStarAlgEquiv_symm,
    show ((((⟨periodicToContinuousMap (hper t) (hft t).continuous,
          katznelson_mem_wienerSubalgebra (hper t) (hft t)⟩ -
        ⟨periodicToContinuousMap (hper t₀) (hft t₀).continuous,
          katznelson_mem_wienerSubalgebra (hper t₀) (hft t₀)⟩ : wienerSubalgebra T) :
          C(AddCircle T, ℂ)) : AddCircle T → ℂ)) =
        (periodicToContinuousMap hdiff_per hdiff_cd.continuous : AddCircle T → ℂ) from
      congrArg DFunLike.coe hsub_map]
  calc wienerNorm (periodicToContinuousMap hdiff_per hdiff_cd.continuous : AddCircle T → ℂ)
      ≤ katznelsonConst T * (η + η) :=
        katznelson_wienerNorm_le hdiff_per hdiff_cd hη.le hη.le hbd_val hbd_der
    _ = ε / 2 := by
        have hKpos : katznelsonConst T ≠ 0 := (katznelsonConst_pos T).ne'
        simp only [η]; field_simp; ring
    _ < ε := half_lt_self hε

/-- Continuity of the Wiener norm `t ↦ wienerNorm (f t)` for any jointly $C^1$ family
`f : ℝ → ℝ → ℂ` that is `T`-periodic in the second variable. -/
theorem continuous_wienerNorm_of_contDiff {T : ℝ} [Fact (0 < T)] {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hper : ∀ t : ℝ, Function.Periodic (f t) T) :
    Continuous fun t : ℝ ↦
      wienerNorm (periodicToContinuousMap (hper t)
        (hf.comp (contDiff_const.prodMk contDiff_id)).continuous : AddCircle T → ℂ) := by
  simpa only [Function.comp_def, norm_fourierSynthesisStarAlgEquiv_symm] using
    continuous_norm.comp (continuous_fourierAnalysis_of_contDiff hf hper)

end Katznelson

/-! ### Explicit nontrivial witnesses -/

section Witnesses

/-- Nontrivial witness for `schrodingerMultiplier`: at `ε = 2`, `t = π`, it negates `single 1 1`.
-/
theorem schrodingerMultiplier_two_pi_single_one :
    AddLpOneAlgebra.schrodingerMultiplier 2 Real.pi (AddLpOneAlgebra.single (1 : ℤ) 1) =
      -(AddLpOneAlgebra.single (1 : ℤ) 1) := by
  ext k; by_cases hk : k = 1
  · subst hk
    simp only [AddLpOneAlgebra.ofConv_schrodingerMultiplier_apply,
      AddLpOneAlgebra.ofConv_single_self, AddLpOneAlgebra.ofConv_neg_apply, mul_one]
    rw [show -Complex.I * (((2 : ℝ) / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) ^ 2 * (Real.pi : ℂ) =
        -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · rw [AddLpOneAlgebra.ofConv_schrodingerMultiplier_apply, AddLpOneAlgebra.ofConv_neg_apply,
      AddLpOneAlgebra.ofConv_single_of_ne 1 hk, mul_zero, neg_zero]

/-- Nontrivial $C^1$ witness for Katznelson's embedding on `UnitAddCircle`: `x ↦ exp(2πi x)` lifts
to `fourier 1 ∈ wienerSubalgebra 1` with Wiener norm `1`. -/
example :
    ∃ (hper : Function.Periodic (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x)) 1)
      (hf : ContDiff ℝ 1 (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x))),
      periodicToContinuousMap hper hf.continuous = fourier (T := (1 : ℝ)) 1 ∧
        wienerNorm (periodicToContinuousMap hper hf.continuous : UnitAddCircle → ℂ) = 1 := by
  have hper : Function.Periodic (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x)) 1 :=
    fun x ↦ by
      dsimp only
      rw [show 2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hf : ContDiff ℝ 1 (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have heq : periodicToContinuousMap hper hf.continuous = fourier (T := (1 : ℝ)) 1 := by
    ext z; exact QuotientAddGroup.induction_on z fun x ↦ by
      rw [periodicToContinuousMap_coe, fourier_coe_apply]; simp
  refine ⟨hper, hf, heq, ?_⟩
  rw [heq, show fourier (T := (1 : ℝ)) 1 = fourierSynthesis 1 (AddLpOneAlgebra.single 1 1) by simp,
    wienerNorm_fourierSynthesis, AddLpOneAlgebra.norm_single, norm_one]

end Witnesses

end AddCircle
