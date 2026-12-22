module

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion

/-!
# Euclidean Positive Definiteness Criterion and Wendland Radial Profiles

This module establishes a Fourier-analytic criterion for strict positive definiteness and positive
semidefiniteness of continuous, integrable translation-invariant kernels on Euclidean spaces,
defines the compactly supported degree-11 radial profile `(1 - t)_+^8 (35 t^3 + 25 t^2 + 8 t + 1)`
and the Wendland `C^6` radial profile `ψ_{5,3}(t) = (1 - t)_+^8 (32 t^3 + 25 t^2 + 8 t + 1)`
together with continuity, support, and `[0, 1]` bounds, relates `ψ_{5,3}` to threefold iterated
Wendland dimension-walk integration, and proves `C^∞` smoothness of the exponential radial bump
function on arbitrary real inner product spaces.

All results are proved under standard Lean axioms.

## References

* Marcus M. Noack, Mark D. Risser, Hengrui Luo, Vardaan Tekriwal, Ronald J. Pandolfi, *gp2Scale:
  A Class of Compactly Supported Non-Stationary Kernels and Distributed Computing for Exact
  Gaussian Processes on 10 Million Data Points*, arXiv:2512.06143 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.RadialBasis

open scoped RealInnerProductSpace FourierTransform ComplexOrder ContDiff
open MeasureTheory Set

/-! ### Fourier-Analytic Strict Positive Definiteness Criterion -/

/-- If a continuous integrable real-valued function on `ℝ^d` has integrable, real-valued,
nonnegative Fourier transform and strictly positive integral, then the induced
translation-invariant kernel `(x, y) ↦ F (x - y)` is strictly positive definite. -/
theorem isStrictlyPosDef_of_fourier_nonneg_pos_at_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous F) (hf : Integrable F)
    (hft_int : Integrable (𝓕 (fun x ↦ (F x : ℂ))))
    (hft_real : ∀ ξ, (𝓕 (fun x ↦ (F x : ℂ)) ξ).im = 0)
    (hft_nonneg : ∀ ξ, 0 ≤ (𝓕 (fun x ↦ (F x : ℂ)) ξ).re)
    (hpos : 0 < ∫ x, F x) :
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin d) ↦ F (x - y)) := by
  let fC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (F x : ℂ)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (𝓕 fC ξ).re
  let w₀ : EuclideanSpace ℝ (Fin d) → NNReal := fun ξ ↦ ⟨w ξ, hft_nonneg ξ⟩
  have hw_cont : Continuous w := Complex.continuous_re.comp hf.ofReal.continuous_fourier
  have hw₀_cont : Continuous w₀ := hw_cont.nonnegMk hft_nonneg
  have hw₀_meas : Measurable w₀ := hw₀_cont.measurable
  have hw_int : Integrable w := hft_int.re
  have hft_eq : 𝓕 fC = fun ξ ↦ (w ξ : ℂ) :=
    funext fun ξ ↦ Complex.ext rfl (hft_real ξ)
  have hfin : IsFiniteMeasure (volume.withDensity fun ξ ↦ (w₀ ξ : ENNReal)) := by
    have heq : (fun ξ ↦ (w₀ ξ : ENNReal)) = fun ξ ↦ ENNReal.ofReal (w ξ) :=
      funext fun ξ ↦ (ENNReal.ofReal_eq_coe_nnreal (hft_nonneg ξ)).symm
    rw [heq]
    exact isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun ξ ↦ (w₀ ξ : ENNReal)
  have hinv : ∀ v : EuclideanSpace ℝ (Fin d),
      (F v : ℂ) = ∫ ξ, TauCeti.fourierAtom (-v) ξ ∂μ := by
    intro v
    have h1 : fC v = 𝓕⁻ (𝓕 fC) v :=
      (congrFun ((Complex.continuous_ofReal.comp hcont).fourierInv_fourier_eq
        hf.ofReal hft_int) v).symm
    change fC v = _
    rw [h1, hft_eq, Real.fourierInv_eq',
      integral_withDensity_eq_integral_smul hw₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [TauCeti.fourierAtom_apply, NNReal.smul_def, smul_eq_mul, Complex.real_smul, mul_comm]
    congr 2
    rw [inner_neg_right]
    push_cast
    ring
  have hw0_pos : 0 < w 0 := by
    have h0 : 𝓕 fC 0 = ((∫ x, F x : ℝ) : ℂ) := by
      rw [Real.fourier_eq']
      have hsimp : (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (↑(-2 * Real.pi * ⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫) * Complex.I) •
            fC x) = fC := by
        ext x
        simp [fC]
      rw [hsimp]
      exact integral_ofReal
    have h0re : w 0 = ∫ x, F x := by
      change (𝓕 fC 0).re = ∫ x, F x
      rw [h0, Complex.ofReal_re]
    linarith
  have hopen_pos : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0 := by
    refine ⟨{ξ | 0 < w ξ}, isOpen_lt continuous_const hw_cont, ⟨0, hw0_pos⟩, ?_⟩
    intro W hW_open hW_ne hWU
    have hmeas : Measurable fun a : EuclideanSpace ℝ (Fin d) ↦ (w₀ a : ENNReal) :=
      ENNReal.continuous_coe.measurable.comp hw₀_meas
    rw [withDensity_apply _ hW_open.measurableSet, ← pos_iff_ne_zero,
      setLIntegral_pos_iff hmeas]
    have hsub : W ⊆ Function.support (fun ξ ↦ (w₀ ξ : ENNReal)) ∩ W := by
      intro ξ hξ
      refine ⟨?_, hξ⟩
      rw [Function.mem_support, ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
      exact ne_of_gt (hWU hξ)
    exact lt_of_lt_of_le (hW_open.measure_pos volume hW_ne) (measure_mono hsub)
  have hspd_sub : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, TauCeti.fourierAtom u ξ ∂μ) :=
    TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ hopen_pos
  have hspd_mat : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, TauCeti.fourierAtom (x - y) ξ ∂μ) :=
    TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspd_sub
  have hspd_neg : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, TauCeti.fourierAtom (-x - -y) ξ ∂μ) :=
    hspd_mat.comp_injective neg_injective
  have hspd_complex : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ (F (x - y) : ℂ)) := by
    have heq : (fun x y : EuclideanSpace ℝ (Fin d) ↦ (F (x - y) : ℂ)) =
        fun x y : EuclideanSpace ℝ (Fin d) ↦ ∫ ξ, TauCeti.fourierAtom (-x - -y) ξ ∂μ := by
      ext x y
      have harg : -(x - y) = -x - -y := by abel
      rw [hinv (x - y), harg]
    rw [heq]
    exact hspd_neg
  exact Matrix.isStrictlyPosDef_ofReal_iff.mp hspd_complex

/-- Corollary of `isStrictlyPosDef_of_fourier_nonneg_pos_at_zero`: the induced
translation-invariant kernel is positive semidefinite. -/
theorem posSemidef_of_fourier_nonneg_pos_at_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous F) (hf : Integrable F)
    (hft_int : Integrable (𝓕 (fun x ↦ (F x : ℂ))))
    (hft_real : ∀ ξ, (𝓕 (fun x ↦ (F x : ℂ)) ξ).im = 0)
    (hft_nonneg : ∀ ξ, 0 ≤ (𝓕 (fun x ↦ (F x : ℂ)) ξ).re)
    (hpos : 0 < ∫ x, F x) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ F (x - y)) :=
  (isStrictlyPosDef_of_fourier_nonneg_pos_at_zero
    hcont hf hft_int hft_real hft_nonneg hpos).posSemidef

/-! ### Degree-11 and Wendland `C^6` Radial Profiles -/

/-- Polynomial core `(1 - t)^8 (35 t^3 + 25 t^2 + 8 t + 1)` of the degree-11 radial profile. -/
@[expose] def wendlandDegree11Poly (t : ℝ) : ℝ :=
  (1 - t) ^ 8 * (35 * t ^ 3 + 25 * t ^ 2 + 8 * t + 1)

/-- Unapplied definitional equality for `wendlandDegree11Poly`. -/
theorem wendlandDegree11Poly_def :
    wendlandDegree11Poly = fun t : ℝ ↦ (1 - t) ^ 8 * (35 * t ^ 3 + 25 * t ^ 2 + 8 * t + 1) :=
  rfl

/-- Compactly supported degree-11 radial profile supported on `(-∞, 1)`. -/
@[expose] noncomputable def wendlandDegree11Profile (t : ℝ) : ℝ :=
  if t < 1 then wendlandDegree11Poly t else 0

/-- Unapplied definitional equality for `wendlandDegree11Profile`. -/
theorem wendlandDegree11Profile_def :
    wendlandDegree11Profile = fun t : ℝ ↦ if t < 1 then wendlandDegree11Poly t else 0 :=
  rfl

/-- Evaluation of `wendlandDegree11Profile` for `t < 1`. -/
@[simp] theorem wendlandDegree11Profile_of_lt_one {t : ℝ} (ht : t < 1) :
    wendlandDegree11Profile t = wendlandDegree11Poly t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Vanishing of `wendlandDegree11Profile` for `1 ≤ t`. -/
@[simp] theorem wendlandDegree11Profile_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    wendlandDegree11Profile t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Continuity of `wendlandDegree11Profile` on `ℝ`. -/
theorem continuous_wendlandDegree11Profile : Continuous wendlandDegree11Profile := by
  have heq : wendlandDegree11Profile = fun t ↦ if t ≤ 1 then wendlandDegree11Poly t else 0 := by
    ext t
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · simp [ht, le_of_lt ht]
    · simp [wendlandDegree11Poly]
    · simp [le_of_lt ht, not_le.mpr ht]
  rw [heq]
  exact Continuous.if_le (by unfold wendlandDegree11Poly; fun_prop) continuous_const
    continuous_id continuous_const (fun _ ht ↦ by simp [wendlandDegree11Poly, ht])

/-- Nonnegativity of `wendlandDegree11Profile` for `0 ≤ t`. -/
theorem wendlandDegree11Profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ wendlandDegree11Profile t := by
  by_cases hlt : t < 1
  · rw [wendlandDegree11Profile_of_lt_one hlt]
    unfold wendlandDegree11Poly
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt hlt)
    positivity
  · rw [wendlandDegree11Profile_of_one_le (not_lt.mp hlt)]

private lemma hasDerivAt_cubic (a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)
      (a₃ * (3 * x ^ 2) + a₂ * (2 * x) + a₁ * 1 + 0) x := by
  have hp3 := ((hasDerivAt_id x).pow 3).const_mul a₃
  have hp2 := ((hasDerivAt_id x).pow 2).const_mul a₂
  have hp1 := (hasDerivAt_id x).const_mul a₁
  convert ((hp3.add hp2).add hp1).add (hasDerivAt_const x a₀) using 1
  · ext z
    simp
  · simp

/-- Upper bound `wendlandDegree11Profile t ≤ 1` for `0 ≤ t`. -/
theorem wendlandDegree11Profile_le_one {t : ℝ} (ht : 0 ≤ t) : wendlandDegree11Profile t ≤ 1 := by
  by_cases hlt : t < 1
  · rw [wendlandDegree11Profile_of_lt_one hlt]
    have hderiv : ∀ x : ℝ, HasDerivAt wendlandDegree11Poly
        (-x * (1 - x) ^ 7 * (385 * x ^ 2 + 145 * x + 22)) x := by
      intro x
      unfold wendlandDegree11Poly
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 8) (8 * (1 - x) ^ 7 * (0 - 1)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 8
      have hmul := h1.mul (hasDerivAt_cubic 35 25 8 1 x)
      convert hmul using 1
      ring
    have hanti : AntitoneOn wendlandDegree11Poly (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (le_of_lt hx.2)
      have hprod : 0 ≤ x * (1 - x) ^ 7 := mul_nonneg hx0 (pow_nonneg hx1 7)
      have hq : 0 ≤ 385 * x ^ 2 + 145 * x + 22 := by positivity
      nlinarith
    have hle := hanti (left_mem_Icc.mpr zero_le_one) ⟨ht, le_of_lt hlt⟩ ht
    simpa [wendlandDegree11Poly] using hle
  · rw [wendlandDegree11Profile_of_one_le (not_lt.mp hlt)]
    exact zero_le_one

/-- Polynomial core `(1 - t)^8 (32 t^3 + 25 t^2 + 8 t + 1)` of the Wendland `C^6` profile. -/
@[expose] def wendlandC6Poly (t : ℝ) : ℝ :=
  (1 - t) ^ 8 * (32 * t ^ 3 + 25 * t ^ 2 + 8 * t + 1)

/-- Unapplied definitional equality for `wendlandC6Poly`. -/
theorem wendlandC6Poly_def :
    wendlandC6Poly = fun t : ℝ ↦ (1 - t) ^ 8 * (32 * t ^ 3 + 25 * t ^ 2 + 8 * t + 1) :=
  rfl

/-- Compactly supported Wendland `C^6` radial profile `ψ_{5,3}` supported on `(-∞, 1)`. -/
@[expose] noncomputable def wendlandC6Profile (t : ℝ) : ℝ :=
  if t < 1 then wendlandC6Poly t else 0

/-- Unapplied definitional equality for `wendlandC6Profile`. -/
theorem wendlandC6Profile_def :
    wendlandC6Profile = fun t : ℝ ↦ if t < 1 then wendlandC6Poly t else 0 :=
  rfl

/-- Evaluation of `wendlandC6Profile` for `t < 1`. -/
@[simp] theorem wendlandC6Profile_of_lt_one {t : ℝ} (ht : t < 1) :
    wendlandC6Profile t = wendlandC6Poly t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Vanishing of `wendlandC6Profile` for `1 ≤ t`. -/
@[simp] theorem wendlandC6Profile_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    wendlandC6Profile t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Continuity of `wendlandC6Profile` on `ℝ`. -/
theorem continuous_wendlandC6Profile : Continuous wendlandC6Profile := by
  have heq : wendlandC6Profile = fun t ↦ if t ≤ 1 then wendlandC6Poly t else 0 := by
    ext t
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · simp [ht, le_of_lt ht]
    · simp [wendlandC6Poly]
    · simp [le_of_lt ht, not_le.mpr ht]
  rw [heq]
  exact Continuous.if_le (by unfold wendlandC6Poly; fun_prop) continuous_const
    continuous_id continuous_const (fun _ ht ↦ by simp [wendlandC6Poly, ht])

/-- Nonnegativity of `wendlandC6Profile` for `0 ≤ t`. -/
theorem wendlandC6Profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ wendlandC6Profile t := by
  by_cases hlt : t < 1
  · rw [wendlandC6Profile_of_lt_one hlt]
    unfold wendlandC6Poly
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt hlt)
    positivity
  · rw [wendlandC6Profile_of_one_le (not_lt.mp hlt)]

/-- Upper bound `wendlandC6Profile t ≤ 1` for `0 ≤ t`. -/
theorem wendlandC6Profile_le_one {t : ℝ} (ht : 0 ≤ t) : wendlandC6Profile t ≤ 1 := by
  by_cases hlt : t < 1
  · rw [wendlandC6Profile_of_lt_one hlt]
    have hderiv : ∀ x : ℝ, HasDerivAt wendlandC6Poly
        (-x * (1 - x) ^ 7 * (352 * x ^ 2 + 154 * x + 22)) x := by
      intro x
      unfold wendlandC6Poly
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 8) (8 * (1 - x) ^ 7 * (0 - 1)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 8
      have hmul := h1.mul (hasDerivAt_cubic 32 25 8 1 x)
      convert hmul using 1
      ring
    have hanti : AntitoneOn wendlandC6Poly (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (le_of_lt hx.2)
      have hprod : 0 ≤ x * (1 - x) ^ 7 := mul_nonneg hx0 (pow_nonneg hx1 7)
      have hq : 0 ≤ 352 * x ^ 2 + 154 * x + 22 := by positivity
      nlinarith
    have hle := hanti (left_mem_Icc.mpr zero_le_one) ⟨ht, le_of_lt hlt⟩ ht
    simpa [wendlandC6Poly] using hle
  · rw [wendlandC6Profile_of_one_le (not_lt.mp hlt)]
    exact zero_le_one

private lemma wendlandWalk_truncPow_five {r : ℝ} (hr : r ≤ 1) :
    Wendland.wendlandWalk (Wendland.wendlandTruncPow 5) r =
      (1 / 42 : ℝ) * (1 - r) ^ 6 * (6 * r + 1) := by
  rw [Wendland.wendlandWalk_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  have hcongr : EqOn (fun t : ℝ ↦ t * Wendland.wendlandTruncPow 5 t)
      (fun t : ℝ ↦ t * (1 - t) ^ 5) (uIcc r 1) := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    dsimp only
    rw [Wendland.wendlandTruncPow_def, max_eq_left (sub_nonneg.mpr ht.2)]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc r 1,
      HasDerivAt (fun t : ℝ ↦ -(1 / 42 : ℝ) * (1 - t) ^ 6 * (6 * t + 1)) (x * (1 - x) ^ 5) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 42 : ℝ) * (1 - t) ^ 6)
        (-(1 / 42 : ℝ) * (6 * (1 - x) ^ 5 * (0 - 1))) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 6).const_mul (-(1 / 42 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ 6 * t + 1) (6 * 1 + 0) x :=
      ((hasDerivAt_id x).const_mul (6 : ℝ)).add (hasDerivAt_const x (1 : ℝ))
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ x * (1 - x) ^ 5).intervalIntegrable _ _)]
  ring

private lemma wendlandWalk_twice_truncPow_five {r : ℝ} (hr : r ≤ 1) :
    Wendland.wendlandWalk (Wendland.wendlandWalk (Wendland.wendlandTruncPow 5)) r =
      (1 / 1008 : ℝ) * (1 - r) ^ 7 * (16 * r ^ 2 + 7 * r + 1) := by
  rw [Wendland.wendlandWalk_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  have hcongr : EqOn (fun t : ℝ ↦ t * Wendland.wendlandWalk (Wendland.wendlandTruncPow 5) t)
      (fun t : ℝ ↦ t * ((1 / 42 : ℝ) * (1 - t) ^ 6 * (6 * t + 1))) (uIcc r 1) := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    dsimp only
    rw [wendlandWalk_truncPow_five ht.2]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc r 1,
      HasDerivAt (fun t : ℝ ↦ -(1 / 1008 : ℝ) * (1 - t) ^ 7 * (16 * t ^ 2 + 7 * t + 1))
        (x * ((1 / 42 : ℝ) * (1 - x) ^ 6 * (6 * x + 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 1008 : ℝ) * (1 - t) ^ 7)
        (-(1 / 1008 : ℝ) * (7 * (1 - x) ^ 6 * (0 - 1))) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 7).const_mul (-(1 / 1008 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ 16 * t ^ 2 + 7 * t + 1)
        (16 * (2 * x) + 7 * 1 + 0) x := by
      have hp2 := ((hasDerivAt_id x).pow 2).const_mul (16 : ℝ)
      have hp1 := (hasDerivAt_id x).const_mul (7 : ℝ)
      convert (hp2.add hp1).add (hasDerivAt_const x (1 : ℝ)) using 1
      · ext t
        simp
      · simp
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      x * ((1 / 42 : ℝ) * (1 - x) ^ 6 * (6 * x + 1))).intervalIntegrable _ _)]
  ring

/-- Identity relating the Wendland `C^6` profile `ψ_{5,3}` to three iterated applications
of the Wendland dimension-walk operator on `r ↦ (1 - r)_+^5`. -/
theorem wendlandC6Profile_eq_wendlandWalk (t : ℝ) :
    wendlandC6Profile t =
      22176 * Wendland.wendlandWalk
        (Wendland.wendlandWalk (Wendland.wendlandWalk (Wendland.wendlandTruncPow 5))) t := by
  by_cases hlt : t < 1
  · have hle : t ≤ 1 := le_of_lt hlt
    rw [wendlandC6Profile_of_lt_one hlt, Wendland.wendlandWalk_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hcongr : EqOn (fun s : ℝ ↦ s *
        Wendland.wendlandWalk (Wendland.wendlandWalk (Wendland.wendlandTruncPow 5)) s)
        (fun s : ℝ ↦ s * ((1 / 1008 : ℝ) * (1 - s) ^ 7 * (16 * s ^ 2 + 7 * s + 1))) (uIcc t 1) := by
      intro s hs
      rw [uIcc_of_le hle] at hs
      dsimp only
      rw [wendlandWalk_twice_truncPow_five hs.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ uIcc t 1,
        HasDerivAt (fun s : ℝ ↦ -(1 / 22176 : ℝ) * wendlandC6Poly s)
          (x * ((1 / 1008 : ℝ) * (1 - x) ^ 7 * (16 * x ^ 2 + 7 * x + 1))) x := by
      intro x _
      unfold wendlandC6Poly
      have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 22176 : ℝ) * (1 - s) ^ 8)
          (-(1 / 22176 : ℝ) * (8 * (1 - x) ^ 7 * (0 - 1))) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 8).const_mul (-(1 / 22176 : ℝ))
      have hmul := h1.mul (hasDerivAt_cubic 32 25 8 1 x)
      convert hmul using 1
      · ext s
        simp only [Pi.mul_apply]
        ring
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        x * ((1 / 1008 : ℝ) * (1 - x) ^ 7 * (16 * x ^ 2 + 7 * x + 1))).intervalIntegrable _ _)]
    simp only [wendlandC6Poly, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  · have hle : 1 ≤ t := not_lt.mp hlt
    rw [wendlandC6Profile_of_one_le hle, Wendland.wendlandWalk_of_one_le _ hle, mul_zero]

/-! ### Smoothness of the Exponential Radial Bump Function -/

/-- Smoothness (`ContDiff ℝ ∞`) of the compactly supported exponential radial bump function
`x ↦ exp(β (1 - (1 - ‖x - x₀‖^2 / r^2)⁻¹))` on `‖x - x₀‖ < r` (extended by `0` outside)
on any real inner product space. -/
theorem contDiff_expBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x : E ↦
      if ‖x - x₀‖ < r then Real.exp (β * (1 - (1 - ‖x - x₀‖ ^ 2 / r ^ 2)⁻¹)) else 0) := by
  have heq : (fun x : E ↦
      if ‖x - x₀‖ < r then Real.exp (β * (1 - (1 - ‖x - x₀‖ ^ 2 / r ^ 2)⁻¹)) else 0) =
      fun x : E ↦ Real.exp β * expNegInvGlue ((1 - ‖x - x₀‖ ^ 2 / r ^ 2) / β) := by
    ext x
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hiff : (1 - ‖x - x₀‖ ^ 2 / r ^ 2) / β ≤ 0 ↔ ¬ ‖x - x₀‖ < r := by
      rw [div_nonpos_iff, not_lt]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · have hsq : r ^ 2 ≤ ‖x - x₀‖ ^ 2 := (one_le_div hr2).mp (sub_nonpos.mp h1)
          nlinarith [norm_nonneg (x - x₀)]
      · intro hrx
        right
        refine ⟨sub_nonpos.mpr ((one_le_div hr2).mpr ?_), le_of_lt hβ⟩
        nlinarith [norm_nonneg (x - x₀)]
    by_cases hlt : ‖x - x₀‖ < r
    · have hnot : ¬ (1 - ‖x - x₀‖ ^ 2 / r ^ 2) / β ≤ 0 := fun h ↦ hiff.mp h hlt
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, expNegInvGlue,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ← Real.exp_add]
      congr 1
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp [hβne]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, expNegInvGlue,
        ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hlt) h, mul_zero]
  rw [heq]
  have hu : ContDiff ℝ ∞ (fun x : E ↦ (1 - ‖x - x₀‖ ^ 2 / r ^ 2) / β) := by
    have hnorm : ContDiff ℝ ∞ (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
      (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact (contDiff_const.sub (hnorm.div_const (r ^ 2))).div_const β
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact contDiff_const.mul (hg.comp hu)

end PaperLib.RadialBasis
