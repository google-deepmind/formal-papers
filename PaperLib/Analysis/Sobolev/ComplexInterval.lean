module

public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Sobolev.IntervalComplex
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Complex One-Dimensional Sobolev Spaces on Bounded Intervals

One-dimensional Hilbert Sobolev calculus for `TauCeti.W12Complex` on open sets `Ω ⊆ ℝ` and bounded
open intervals `intervalOpen a b = (a, b)`: weak derivative `W12Complex.derivL`, Hilbert norm and
inner-product identities, continuous representative `W12Complex.intervalOpenRepresentativeL`,
endpoint trace `W12Complex.intervalOpenTraceL`, Poincaré on `H₀¹`, zero-mean subspaces
`zeroMeanL2Submodule` and `zeroMeanW12Submodule` with Poincaré–Wirtinger, sesquilinear integration
by parts, compactness and `H²` / Neumann / Dirichlet density, weak-to-strong `H²` regularity, and
`(0, 1)` witnesses.

## Main declarations

* `MeasureTheory.intervalOpen`, `TauCeti.W12Complex.const`, `TauCeti.W12Complex.derivL`,
  `TauCeti.W12Complex.deriv`, `TauCeti.W12Complex.norm_deriv_sq_eq`,
  `TauCeti.W12Complex.norm_sq_eq_value_add_deriv`, `TauCeti.W12Complex.inner_eq_value_add_deriv`,
  `TauCeti.W12Complex.ofWeak`, `TauCeti.W12Complex.exists_of_contDiffOn`,
  `TauCeti.W12Complex.ofContDiffOn`, `TauCeti.W12Complex.exists_primitive`,
  `TauCeti.W12Complex.primitive`, `TauCeti.W12Complex.intervalOpenRepresentativeL`,
  `TauCeti.W12Complex.value_ae_eq_intervalRepresentativeL`,
  `TauCeti.W12Complex.integral_deriv_eq_intervalRepresentativeL_sub`,
  `TauCeti.W12Complex.norm_intervalRepresentativeL_le`, `TauCeti.W12Complex.intervalOpenTraceL`,
  `TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero`,
  `TauCeti.W12Complex.norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule`,
  `MeasureTheory.zeroMeanL2Submodule`, `MeasureTheory.zeroMeanW12Submodule`,
  `TauCeti.W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule`,
  `TauCeti.W12Complex.norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule`,
  `TauCeti.W12Complex.inner_deriv_value_add_inner_value_deriv`,
  `TauCeti.W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right`,
  `TauCeti.W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left`,
  `TauCeti.W12Complex.isCompactOperator_valueL_intervalOpen`,
  `MeasureTheory.zeroMeanW12Submodule_dense_in_zeroMeanL2`,
  `TauCeti.W12Complex.exists_mem_zeroMeanW12Submodule_deriv_near`,
  `TauCeti.W12Complex.exists_mem_w12ZeroSubmodule_deriv_near`,
  `TauCeti.W12Complex.exists_value_deriv_eq_of_forall_w12Zero_inner`,
  `TauCeti.W12Complex.exists_mem_w12Zero_value_deriv_eq_of_weak_neumann`,
  `TauCeti.W12Complex.exists_mem_w12Zero_value_deriv_eq_of_weak_zeroMean`,
  `TauCeti.W12Complex.exists_value_deriv_eq_of_weak_dirichlet`,
  `TauCeti.W12Complex.sinPiUnit`, `TauCeti.W12Complex.cosPiUnit`,
  `TauCeti.W12Complex.const_one_not_mem_w12ZeroSubmodule`,
  `TauCeti.W12Complex.const_one_not_mem_zeroMeanW12Submodule`.

## References

* Jun Zhou, Jiamin He, *Well-posedness and Stability of Thermoelastic Suspension Bridges with
  Cattaneo Heat Conduction: The Role of Viscoelastic Memory*, arXiv:2606.12786 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

/-! ### Bounded open intervals and private helpers -/
namespace MeasureTheory
section BoundedInterval
/-- The bounded open interval `(a, b)` as an element of `TopologicalSpace.Opens ℝ`. -/
abbrev intervalOpen (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
theorem intervalOpen_def (a b : ℝ) : intervalOpen a b = ⟨Ioo a b, isOpen_Ioo⟩ := rfl
theorem coe_intervalOpen (a b : ℝ) : (intervalOpen a b : Set ℝ) = Ioo a b := rfl
theorem mem_intervalOpen_iff {a b x : ℝ} : x ∈ intervalOpen a b ↔ x ∈ Ioo a b := Iff.rfl
end BoundedInterval
end MeasureTheory

local instance instIsFiniteMeasureIooComplexInterval (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
local instance instIsFiniteMeasureIntervalOpenComplexInterval (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) := ⟨by simp⟩

private lemma complex_smul_expand (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by apply Complex.ext <;> simp; ring
private lemma coeFn_ofRealLpCLM {mu : Measure ℝ} {Omega : Opens ℝ}
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ⇑(W12Complex.ofRealLpCLM mu Omega f) =ᵐ[mu.restrict Omega] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f
private lemma coeFn_iMulOfRealLpCLM {mu : Measure ℝ} {Omega : Opens ℝ}
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ⇑(W12Complex.iMulOfRealLpCLM mu Omega f) =ᵐ[mu.restrict Omega]
      fun x ↦ Complex.I * (f x : ℂ) := by
  change ⇑(((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 (mu.restrict Omega) f)
    =ᵐ[mu.restrict Omega] _
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2)
    (μ := mu.restrict Omega) f).mono fun _ hx ↦ by rw [hx]; simp [Complex.real_smul, mul_comm]
private lemma lp_complex_inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ⟪f, g⟫_ℂ = ∫ x, starRingEnd ℂ (f x) * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, mul_comm])
private lemma sqrt_sub_eq_toReal_rpow {a b : ℝ} (hab : a < b) :
    (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (b - a) := by
  rw [show (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_pos.2 hab).le, ← Real.sqrt_eq_rpow]
private lemma integral_norm_le_sqrt_mul_norm {a b : ℝ} (hab : a < b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, ‖f x‖ ≤ Real.sqrt (b - a) * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo] at h
  rwa [sqrt_sub_eq_toReal_rpow hab] at h
/-! ### Complex constants -/
namespace TauCeti.W12Complex
section Const
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))]
/-- Constant complex function `c` in `W^{1,2}(Ω, μ; ℂ)` on a finite-measure open domain. -/
def const (c : ℂ) : W12Complex mu Omega := W12Complex.mk (W1p.const c.re) (W1p.const c.im)
theorem const_def (c : ℂ) :
    (const c : W12Complex mu Omega) = W12Complex.mk (W1p.const c.re) (W1p.const c.im) := rfl
@[simp, grind =] theorem re_const (c : ℂ) :
    (const c : W12Complex mu Omega).re = W1p.const c.re := rfl
@[simp, grind =] theorem im_const (c : ℂ) :
    (const c : W12Complex mu Omega).im = W1p.const c.im := rfl
@[simp, grind =] theorem value_const (c : ℂ) :
    value (const c : W12Complex mu Omega) = Lp.const 2 (mu.restrict Omega) c := by
  apply Lp.ext
  filter_upwards [value_apply_ae (const c : W12Complex mu Omega),
    Lp.coeFn_const 2 (mu.restrict Omega) c, Lp.coeFn_const 2 (mu.restrict Omega) c.re,
    Lp.coeFn_const 2 (mu.restrict Omega) c.im] with x hval hc hre him
  rw [hval, re_const, im_const, W1p.value_const, W1p.value_const, hre, him, hc]
  simp only [Function.const_apply]; rw [mul_comm Complex.I]; exact Complex.re_add_im c
@[simp, grind =] theorem gradRe_const (c : ℂ) : gradRe (const c : W12Complex mu Omega) = 0 := by
  rw [gradRe_def, re_const, W1p.gradient_const]
@[simp, grind =] theorem gradIm_const (c : ℂ) : gradIm (const c : W12Complex mu Omega) = 0 := by
  rw [gradIm_def, im_const, W1p.gradient_const]
end Const
/-! ### 1D complex weak derivative `W12Complex.derivL` and `W12Complex.deriv` -/
section WeakDeriv1D
variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}

private def derivRealL : W12Complex mu Omega →L[ℝ] Lp ℂ 2 (mu.restrict Omega) :=
  ((ofRealLpCLM mu Omega).comp gradReL) + ((iMulOfRealLpCLM mu Omega).comp gradImL)
private lemma derivRealL_apply_eq (u : W12Complex mu Omega) :
    derivRealL u = ofRealLpCLM mu Omega (gradRe u) + iMulOfRealLpCLM mu Omega (gradIm u) := by
  change ofRealLpCLM mu Omega (gradReL u) + iMulOfRealLpCLM mu Omega (gradImL u) = _
  rw [gradReL_apply, gradImL_apply]
private lemma derivRealL_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      derivRealL u x = (W1p.gradient u.re x : ℂ) + Complex.I * (W1p.gradient u.im x : ℂ) := by
  rw [derivRealL_apply_eq, gradRe_def, gradIm_def]
  filter_upwards [Lp.coeFn_add (ofRealLpCLM mu Omega (W1p.gradient u.re))
      (iMulOfRealLpCLM mu Omega (W1p.gradient u.im)),
    coeFn_ofRealLpCLM (W1p.gradient u.re), coeFn_iMulOfRealLpCLM (W1p.gradient u.im)]
    with x hadd hre him; rw [hadd, Pi.add_apply, hre, him]

/-- Continuous `ℂ`-linear 1D weak derivative `W^{1,2}(Ω, μ; ℂ) →L[ℂ] L²(Ω, μ; ℂ)`. -/
def derivL : W12Complex mu Omega →L[ℂ] Lp ℂ 2 (mu.restrict Omega) where
  toFun u := ofRealLpCLM mu Omega (gradRe u) + iMulOfRealLpCLM mu Omega (gradIm u)
  map_add' u v := by
    rw [← derivRealL_apply_eq (u + v), ← derivRealL_apply_eq u, ← derivRealL_apply_eq v]
    exact derivRealL.map_add u v
  map_smul' c u := by
    rw [← derivRealL_apply_eq (c • u), RingHom.id_apply, ← derivRealL_apply_eq u]; apply Lp.ext
    have hre1 : W1p.gradient (c • u).re =ᵐ[mu.restrict Omega]
        fun x ↦ c.re * W1p.gradient u.re x - c.im * W1p.gradient u.im x := by
      rw [re_smul, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • W1p.gradient u.re) (c.im • W1p.gradient u.im),
        Lp.coeFn_smul c.re (W1p.gradient u.re), Lp.coeFn_smul c.im (W1p.gradient u.im)]
        with x hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him1 : W1p.gradient (c • u).im =ᵐ[mu.restrict Omega]
        fun x ↦ c.im * W1p.gradient u.re x + c.re * W1p.gradient u.im x := by
      rw [im_smul, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • W1p.gradient u.re) (c.re • W1p.gradient u.im),
        Lp.coeFn_smul c.im (W1p.gradient u.re), Lp.coeFn_smul c.re (W1p.gradient u.im)]
        with x hadd hs3 hs4
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [derivRealL_apply_ae (c • u), Lp.coeFn_smul c (derivRealL u),
      derivRealL_apply_ae u, hre1, him1] with x hcu hsm hu hr hi
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_expand c (W1p.gradient u.re x) (W1p.gradient u.im x)
  cont := by
    have heq : (fun u : W12Complex mu Omega ↦
        ofRealLpCLM mu Omega (gradRe u) + iMulOfRealLpCLM mu Omega (gradIm u)) = derivRealL :=
      funext fun u ↦ (derivRealL_apply_eq u).symm
    rw [heq]; exact derivRealL.continuous
/-- The 1D complex weak derivative of `u ∈ W^{1,2}(Ω, μ; ℂ)`. -/
def deriv (u : W12Complex mu Omega) : Lp ℂ 2 (mu.restrict Omega) := derivL u
theorem derivL_def (u : W12Complex mu Omega) :
    derivL u = ofRealLpCLM mu Omega (gradRe u) + iMulOfRealLpCLM mu Omega (gradIm u) := rfl
theorem deriv_def (u : W12Complex mu Omega) :
    deriv u = ofRealLpCLM mu Omega (gradRe u) + iMulOfRealLpCLM mu Omega (gradIm u) := rfl
@[simp, grind =] theorem derivL_apply (u : W12Complex mu Omega) : derivL u = deriv u := rfl
/-- Pointwise almost-everywhere formula for `W12Complex.deriv u`. -/
theorem deriv_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      deriv u x = (W1p.gradient u.re x : ℂ) + Complex.I * (W1p.gradient u.im x : ℂ) := by
  rw [← derivL_apply, derivL_def, ← derivRealL_apply_eq]; exact derivRealL_apply_ae u
/-- Real part of `W12Complex.deriv u` agrees almost everywhere with `W1p.gradient u.re`. -/
theorem re_deriv_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega, (deriv u x).re = W1p.gradient u.re x :=
  (deriv_apply_ae u).mono fun _ hx ↦ by rw [hx]; simp
/-- Imaginary part of `W12Complex.deriv u` agrees almost everywhere with `W1p.gradient u.im`. -/
theorem im_deriv_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega, (deriv u x).im = W1p.gradient u.im x :=
  (deriv_apply_ae u).mono fun _ hx ↦ by rw [hx]; simp
@[simp] theorem deriv_zero : deriv (0 : W12Complex mu Omega) = 0 := by rw [← derivL_apply, map_zero]
@[simp] theorem deriv_add (u v : W12Complex mu Omega) : deriv (u + v) = deriv u + deriv v := by
  simp only [← derivL_apply, map_add]
@[simp] theorem deriv_neg (u : W12Complex mu Omega) : deriv (-u) = -deriv u := by
  simp only [← derivL_apply, map_neg]
@[simp] theorem deriv_sub (u v : W12Complex mu Omega) : deriv (u - v) = deriv u - deriv v := by
  simp only [← derivL_apply, map_sub]
@[simp] theorem deriv_smul (c : ℂ) (u : W12Complex mu Omega) : deriv (c • u) = c • deriv u := by
  simp only [← derivL_apply, map_smul]
@[simp, grind =] theorem deriv_const [IsFiniteMeasure (mu.restrict (Omega : Set ℝ))] (c : ℂ) :
    deriv (const c : W12Complex mu Omega) = 0 := by
  rw [deriv_def, gradRe_const, gradIm_const]; simp only [map_zero, add_zero]

/-- Squared `L²` norm decomposition: `‖deriv u‖² = ‖gradRe u‖² + ‖gradIm u‖²`. -/
theorem norm_deriv_sq_eq (u : W12Complex mu Omega) :
    ‖deriv u‖ ^ 2 = ‖gradRe u‖ ^ 2 + ‖gradIm u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (deriv u),
    ← Lp.integral_norm_sq_eq_norm_sq (gradRe u), ← Lp.integral_norm_sq_eq_norm_sq (gradIm u),
    ← integral_add (Lp.memLp (gradRe u)).norm.integrable_sq
      (Lp.memLp (gradIm u)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [deriv_apply_ae u] with x hx
  rw [hx, gradRe_def, gradIm_def, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]; ring

/-- Squared Hilbert Sobolev norm decomposition in 1D: `‖u‖² = ‖value u‖² + ‖deriv u‖²`. -/
theorem norm_sq_eq_value_add_deriv (u : W12Complex mu Omega) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖deriv u‖ ^ 2 := by
  rw [norm_sq_eq_value_grad, norm_deriv_sq_eq]; ring

/-- Inner product decomposition in 1D: `⟪u, v⟫_ℂ = ⟪value u, value v⟫_ℂ + ⟪deriv u, deriv v⟫_ℂ`. -/
theorem inner_eq_value_add_deriv (u v : W12Complex mu Omega) :
    ⟪u, v⟫_ℂ = ⟪value u, value v⟫_ℂ + ⟪deriv u, deriv v⟫_ℂ := by
  have hre_eq : ∀ x y : W12Complex mu Omega,
      RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪value x, value y⟫_ℂ + RCLike.re ⟪deriv x, deriv y⟫_ℂ :=
    fun x y ↦ by
      have hsum : ‖x + y‖ ^ 2 = ‖value x + value y‖ ^ 2 + ‖deriv x + deriv y‖ ^ 2 := by
        simpa only [← valueL_apply, ← derivL_apply, map_add] using
          norm_sq_eq_value_add_deriv (x + y)
      have hdiff : ‖x - y‖ ^ 2 = ‖value x - value y‖ ^ 2 + ‖deriv x - deriv y‖ ^ 2 := by
        simpa only [← valueL_apply, ← derivL_apply, map_sub] using
          norm_sq_eq_value_add_deriv (x - y)
      linarith [norm_add_sq (𝕜 := ℂ) x y, norm_sub_sq (𝕜 := ℂ) x y,
        norm_add_sq (𝕜 := ℂ) (value x) (value y), norm_sub_sq (𝕜 := ℂ) (value x) (value y),
        norm_add_sq (𝕜 := ℂ) (deriv x) (deriv y), norm_sub_sq (𝕜 := ℂ) (deriv x) (deriv y)]
  have hI_re : ∀ z : ℂ, RCLike.re (starRingEnd ℂ Complex.I * z) = z.im := fun z ↦ by
    simp [RCLike.re_to_complex, Complex.conj_I]
  have him_eq : (⟪u, v⟫_ℂ).im = (⟪value u, value v⟫_ℂ).im + (⟪deriv u, deriv v⟫_ℂ).im := by
    have hi := hre_eq (Complex.I • u) v
    have hL : RCLike.re ⟪Complex.I • u, v⟫_ℂ = (⟪u, v⟫_ℂ).im := by
      rw [RCLike.re_to_complex, WithLp.complexification_re_inner,
        WithLp.complexification_im_inner]
      change ⟪(Complex.I • u).re, v.re⟫_ℝ + ⟪(Complex.I • u).im, v.im⟫_ℝ =
        ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ
      rw [re_smul, im_smul]; simp; ring
    rw [hL, ← valueL_apply, ← derivL_apply, map_smul, map_smul, valueL_apply, derivL_apply,
      inner_smul_left, inner_smul_left, hI_re, hI_re] at hi
    exact hi
  exact Complex.ext (by simpa [RCLike.re_to_complex] using hre_eq u v) him_eq

/-- Control of the `L²` value norm by the `W^{1,2}` norm in 1D. -/
theorem norm_value_le_oneDim (u : W12Complex mu Omega) : ‖value u‖ ≤ ‖u‖ := by
  have : ‖value u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_value_add_deriv]; linarith [sq_nonneg ‖deriv u‖]
  nlinarith [norm_nonneg (value u), norm_nonneg u]
/-- Control of the `L²` derivative norm by the `W^{1,2}` norm in 1D. -/
theorem norm_deriv_le (u : W12Complex mu Omega) : ‖deriv u‖ ≤ ‖u‖ := by
  have : ‖deriv u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_value_add_deriv]; linarith [sq_nonneg ‖value u‖]
  nlinarith [norm_nonneg (deriv u), norm_nonneg u]

/-- Construct an element of `W^{1,2}(Ω, μ; ℂ)` from `w, g ∈ L²(Ω, μ; ℂ)` whose real and imaginary
parts satisfy `TauCeti.HasWeakLineDerivOn` on `Ω`. -/
def ofWeak (w g : Lp ℂ 2 (mu.restrict Omega))
    (hre : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).re) (fun x ↦ (g x).re) 1)
    (him : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).im) (fun x ↦ (g x).im) 1) :
    W12Complex mu Omega :=
  W12Complex.mk
    (W1p.mk (Complex.reCLM.compLpL 2 (mu.restrict Omega) w)
      (Complex.reCLM.compLpL 2 (mu.restrict Omega) g)
      (hasWeakFDerivOn_iff.2 fun v ↦ by
        have hsm := hre.smul_direction v; simp only [smul_eq_mul, mul_one] at hsm
        refine (hsm.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) w]
            with x hx; rw [hx]; rfl
        · filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) g]
            with x hx; rw [hx, innerSL_apply_apply, real_inner_eq_re_inner, RCLike.re_to_real]
          simp [smul_eq_mul]))
    (W1p.mk (Complex.imCLM.compLpL 2 (mu.restrict Omega) w)
      (Complex.imCLM.compLpL 2 (mu.restrict Omega) g)
      (hasWeakFDerivOn_iff.2 fun v ↦ by
        have hsm := him.smul_direction v; simp only [smul_eq_mul, mul_one] at hsm
        refine (hsm.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) w]
            with x hx; rw [hx]; rfl
        · filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) g]
            with x hx; rw [hx, innerSL_apply_apply, real_inner_eq_re_inner, RCLike.re_to_real]
          simp [smul_eq_mul]))

@[simp, grind =] theorem value_ofWeak (w g : Lp ℂ 2 (mu.restrict Omega))
    (hre : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).re) (fun x ↦ (g x).re) 1)
    (him : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).im) (fun x ↦ (g x).im) 1) :
    value (ofWeak w g hre him) = w := by
  apply Lp.ext
  filter_upwards [value_apply_ae (ofWeak w g hre him),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) w,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) w] with x hval hr hi
  rw [hval]
  change (W1p.value (W1p.mk (Complex.reCLM.compLpL 2 (mu.restrict Omega) w) _ _) x : ℂ) +
      Complex.I * (W1p.value (W1p.mk (Complex.imCLM.compLpL 2 (mu.restrict Omega) w) _ _) x : ℂ) =
    w x
  rw [W1p.value_mk, W1p.value_mk, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_comm Complex.I]; exact Complex.re_add_im (w x)
@[simp, grind =] theorem deriv_ofWeak (w g : Lp ℂ 2 (mu.restrict Omega))
    (hre : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).re) (fun x ↦ (g x).re) 1)
    (him : HasWeakLineDerivOn mu Omega (fun x ↦ (w x).im) (fun x ↦ (g x).im) 1) :
    deriv (ofWeak w g hre him) = g := by
  apply Lp.ext
  filter_upwards [deriv_apply_ae (ofWeak w g hre him),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) g,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) g] with x hd hr hi
  rw [hd]
  change (W1p.gradient (W1p.mk _ (Complex.reCLM.compLpL 2 (mu.restrict Omega) g) _) x : ℂ) +
      Complex.I *
        (W1p.gradient (W1p.mk _ (Complex.imCLM.compLpL 2 (mu.restrict Omega) g) _) x : ℂ) = g x
  rw [W1p.gradient_mk, W1p.gradient_mk, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_comm Complex.I]; exact Complex.re_add_im (g x)
end WeakDeriv1D

/-! ### Constructors on `intervalOpen a b` (`C¹` functions and primitives) -/

section IntervalConstructors

/-- Existence of a `W^{1,2}(intervalOpen a b; ℂ)` element for a `C¹` function on `[a, b]`. -/
theorem exists_of_contDiffOn {a b : ℝ} {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ∃ w : W12Complex volume (intervalOpen a b),
      value w =ᵐ[volume.restrict (Ioo a b)] u ∧
      deriv w =ᵐ[volume.restrict (Ioo a b)] _root_.deriv u := by
  have hh1 : IsInH1Interval a b u := isInH1Interval_of_contDiffOn hu
  have huL : MemLp u 2 (volume.restrict (Ioo a b)) := isInL2Interval_iff.1 hh1.isInL2Interval
  have hweak : HasWeakLineDerivOn volume (intervalOpen a b)
      ((huL.toLp u : Lp ℂ 2 (volume.restrict (Ioo a b))) : ℝ → ℂ)
      ((hh1.memLp_deriv.toLp (_root_.deriv u) : Lp ℂ 2 (volume.restrict (Ioo a b))) : ℝ → ℂ) 1 :=
    (hh1.hasWeakLineDerivOn_deriv.congr_ae huL.coeFn_toLp.symm).congr_ae_deriv
      hh1.memLp_deriv.coeFn_toLp.symm
  refine ⟨ofWeak (huL.toLp u) (hh1.memLp_deriv.toLp (_root_.deriv u))
    (hweak.clm_comp Complex.reCLM) (hweak.clm_comp Complex.imCLM),
    (Lp.ext_iff.1 (value_ofWeak _ _ _ _)).trans huL.coeFn_toLp,
    (Lp.ext_iff.1 (deriv_ofWeak _ _ _ _)).trans hh1.memLp_deriv.coeFn_toLp⟩

/-- Construct an element of `W^{1,2}(intervalOpen a b; ℂ)` from a `C¹` function on `Icc a b`. -/
def ofContDiffOn {a b : ℝ} {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    W12Complex volume (intervalOpen a b) := (exists_of_contDiffOn hu).choose
/-- Almost-everywhere value identification for `ofContDiffOn`. -/
theorem value_ofContDiffOn_ae {a b : ℝ} {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    value (ofContDiffOn hu) =ᵐ[volume.restrict (Ioo a b)] u :=
  (exists_of_contDiffOn hu).choose_spec.1
/-- Almost-everywhere weak-derivative identification for `ofContDiffOn`. -/
theorem deriv_ofContDiffOn_ae {a b : ℝ} {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    deriv (ofContDiffOn hu) =ᵐ[volume.restrict (Ioo a b)] _root_.deriv u :=
  (exists_of_contDiffOn hu).choose_spec.2
/-- Existence of an antiderivative in `W^{1,2}(intervalOpen a b; ℂ)` for any `g ∈ L²(a, b; ℂ)`. -/
theorem exists_primitive (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    ∃ w : W12Complex volume (intervalOpen a b),
      value w =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ ∫ s in a..t, (g : ℝ → ℂ) s) ∧
      deriv w = g := by
  have hg : IntegrableOn (g : ℝ → ℂ) (Ioo a b) volume := (Lp.memLp g).integrable one_le_two
  have hmem : MemLp (fun t ↦ ∫ s in a..t, (g : ℝ → ℂ) s) 2 (volume.restrict (Ioo a b)) := by
    rcases le_or_gt b a with hba | hab
    · have h0 : volume.restrict (Ioo a b) = 0 := by
        rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
      exact (MemLp.zero (p := 2) (μ := volume.restrict (Ioo a b))).ae_eq (by
        simp [h0, EventuallyEq])
    exact (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hg (left_mem_Icc.2 hab.le)).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hweak : HasWeakLineDerivOn volume (intervalOpen a b)
      ((hmem.toLp (fun t ↦ ∫ s in a..t, (g : ℝ → ℂ) s) :
        Lp ℂ 2 (volume.restrict (Ioo a b))) : ℝ → ℂ) (g : ℝ → ℂ) 1 :=
    (hasWeakLineDerivOn_intervalIntegral_left hg).congr_ae hmem.coeFn_toLp.symm
  let g' : Lp ℂ 2 (volume.restrict (intervalOpen a b : Set ℝ)) := g
  let w := ofWeak (Omega := intervalOpen a b)
    (hmem.toLp (fun t ↦ ∫ s in a..t, (g : ℝ → ℂ) s)) g'
    (hweak.clm_comp Complex.reCLM) (hweak.clm_comp Complex.imCLM)
  exact ⟨w, (Lp.ext_iff.1 (value_ofWeak (Omega := intervalOpen a b) _ g' _ _)).trans
    hmem.coeFn_toLp, deriv_ofWeak (Omega := intervalOpen a b) _ g' _ _⟩
/-- Antiderivative `t ↦ ∫ s in a..t, g s` as an element of `W^{1,2}(intervalOpen a b; ℂ)` for
any `g ∈ L²(a, b; ℂ)`, with weak derivative `g`. -/
def primitive (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    W12Complex volume (intervalOpen a b) := (exists_primitive a b g).choose
/-- Almost-everywhere value formula for `W12Complex.primitive`. -/
theorem value_primitive_ae (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    value (primitive a b g) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ∫ s in a..t, (g : ℝ → ℂ) s :=
  (exists_primitive a b g).choose_spec.1
@[simp, grind =] theorem deriv_primitive (a b : ℝ) (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    deriv (primitive a b g) = g := (exists_primitive a b g).choose_spec.2
end IntervalConstructors
/-! ### Continuous representative, endpoint trace, and `H₀¹` Poincaré inequality -/
section RepresentativeAndTrace
variable {a b : ℝ}

/-- The continuous `ℂ`-linear map sending `u ∈ W^{1,2}(intervalOpen a b; ℂ)` to its unique
continuous representative on `[a, b]`. -/
def intervalOpenRepresentativeL (hab : a < b) :
    W12Complex volume (intervalOpen a b) →L[ℂ] C(Icc a b, ℂ) :=
  let C₀ : ℝ := ((b - a)⁻¹ + 1) * Real.sqrt (b - a)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ↦ (W1p.intervalRepresentativeL hab u.re t : ℂ) +
        Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ), by fun_prop⟩
      map_add' := fun u v ↦ by ext t; simp [map_add]; ring
      map_smul' := fun c u ↦ by
        ext t; simp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply,
          smul_eq_mul, re_smul, im_smul, map_sub, map_add, map_smul, sub_apply,
          add_apply]
        exact complex_smul_expand c (W1p.intervalRepresentativeL hab u.re t)
          (W1p.intervalRepresentativeL hab u.im t) }
    C₀ fun u ↦ (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg u))).2 fun t ↦ by
      have hre := ((W1p.intervalRepresentativeL hab u.re).norm_coe_le_norm t).trans (by
        simpa only [sqrt_sub_eq_toReal_rpow hab] using W1p.norm_intervalRepresentativeL_le hab u.re)
      have him := ((W1p.intervalRepresentativeL hab u.im).norm_coe_le_norm t).trans (by
        simpa only [sqrt_sub_eq_toReal_rpow hab] using W1p.norm_intervalRepresentativeL_le hab u.im)
      rw [Real.norm_eq_abs] at hre him
      have hr2 : (W1p.intervalRepresentativeL hab u.re t) ^ 2 ≤ C₀ ^ 2 * ‖u.re‖ ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (W1p.intervalRepresentativeL hab u.re t)]
      have hi2 : (W1p.intervalRepresentativeL hab u.im t) ^ 2 ≤ C₀ ^ 2 * ‖u.im‖ ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (W1p.intervalRepresentativeL hab u.im t)]
      have hsq : ‖(W1p.intervalRepresentativeL hab u.re t : ℂ) +
            Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)‖ ^ 2 ≤ (C₀ * ‖u‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, one_mul, zero_add]
        rw [mul_pow, norm_sq_eq u]; nlinarith
      change ‖(W1p.intervalRepresentativeL hab u.re t : ℂ) +
          Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)‖ ≤ C₀ * ‖u‖
      nlinarith [norm_nonneg ((W1p.intervalRepresentativeL hab u.re t : ℂ) +
        Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)),
        mul_nonneg (by positivity : 0 ≤ C₀) (norm_nonneg u)]
theorem intervalRepresentativeL_def (hab : a < b) (u : W12Complex volume (intervalOpen a b))
    (t : Icc a b) :
    intervalOpenRepresentativeL hab u t = (W1p.intervalRepresentativeL hab u.re t : ℂ) +
      Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ) := rfl
@[simp, grind =] theorem re_intervalRepresentativeL_apply (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) (t : Icc a b) :
    (intervalOpenRepresentativeL hab u t).re = W1p.intervalRepresentativeL hab u.re t := by
  rw [intervalRepresentativeL_def]; simp
@[simp, grind =] theorem im_intervalRepresentativeL_apply (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) (t : Icc a b) :
    (intervalOpenRepresentativeL hab u t).im = W1p.intervalRepresentativeL hab u.im t := by
  rw [intervalRepresentativeL_def]; simp
/-- The continuous representative agrees almost everywhere on `(a, b)` with `W12Complex.value u`. -/
theorem value_ae_eq_intervalRepresentativeL (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    value u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalOpenRepresentativeL hab u (projIcc a b hab.le t) := by
  filter_upwards [value_apply_ae u, W1p.value_ae_eq_intervalRepresentativeL hab u.re,
    W1p.value_ae_eq_intervalRepresentativeL hab u.im] with t hv hre him
  rw [hv, hre, him, intervalRepresentativeL_def]
/-- Uniqueness characterization of `W12Complex.intervalOpenRepresentativeL`. -/
theorem intervalRepresentativeL_eq_iff (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) (w : C(Icc a b, ℂ)) :
    intervalOpenRepresentativeL hab u = w ↔
      value u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t) := by
  refine ⟨fun h ↦ h ▸ value_ae_eq_intervalRepresentativeL hab u, fun h ↦ ?_⟩
  have hae := (value_ae_eq_intervalRepresentativeL hab u).symm.trans h
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((intervalOpenRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
    (w.continuous.comp continuous_projIcc).continuousOn
  ext t; simpa only [projIcc_of_mem hab.le t.property] using heq t.property
/-- Injectivity of the continuous representative map `intervalOpenRepresentativeL`. -/
theorem intervalRepresentativeL_injective (hab : a < b) :
    Function.Injective (intervalOpenRepresentativeL hab) := fun u v h ↦
  ext_value (Lp.ext ((value_ae_eq_intervalRepresentativeL hab u).trans
    (h ▸ (value_ae_eq_intervalRepresentativeL hab v).symm)))
@[simp, grind =] theorem intervalRepresentativeL_const (hab : a < b) (c : ℂ) :
    intervalOpenRepresentativeL hab (const c) = ContinuousMap.const (Icc a b) c := by
  apply (intervalRepresentativeL_eq_iff hab _ _).2; rw [value_const]
  exact (Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c).mono fun _ h ↦ h
private lemma intervalRepresentativeL_eq_of_ae_on (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) {u : W12Complex volume (intervalOpen a b)}
    (hu : value u =ᵐ[volume.restrict (Ioo a b)] f) (t : Icc a b) :
    intervalOpenRepresentativeL hab u t = f t := by
  let w : C(Icc a b, ℂ) := ⟨fun s ↦ f s.val, hf.domRestrict⟩
  have hw : intervalOpenRepresentativeL hab u = w := (intervalRepresentativeL_eq_iff hab u w).2 (by
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; rfl)
  exact congrArg (fun g : C(Icc a b, ℂ) ↦ g t) hw
/-- Continuous representative of `ofContDiffOn hu` evaluates pointwise to `u`. -/
theorem intervalRepresentativeL_ofContDiffOn (hab : a < b) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (t : Icc a b) :
    intervalOpenRepresentativeL hab (ofContDiffOn hu) t = u t :=
  intervalRepresentativeL_eq_of_ae_on hab hu.continuousOn (value_ofContDiffOn_ae hu) t
/-- Continuous representative of `primitive a b g` evaluates pointwise to `∫ s in a..t, g s`. -/
theorem intervalRepresentativeL_primitive (hab : a < b)
    (g : Lp ℂ 2 (volume.restrict (Ioo a b))) (t : Icc a b) :
    intervalOpenRepresentativeL hab (primitive a b g) t = ∫ s in a..t.val, (g : ℝ → ℂ) s :=
  intervalRepresentativeL_eq_of_ae_on hab
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((Lp.memLp g).integrable one_le_two) (left_mem_Icc.2 hab.le))
    (value_primitive_ae a b g) t
private lemma intervalIntegrable_gradient_component (hab : a < b)
    (w : W1p volume (intervalOpen a b) 2) (s₀ t₀ : Icc a b) :
    IntervalIntegrable (W1p.gradient w : ℝ → ℝ) volume s₀.val t₀.val :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    ((Lp.memLp (W1p.gradient w)).integrable one_le_two)).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc s₀.property) (Icc_subset_uIcc t₀.property))
/-- Fundamental theorem of calculus for `W12Complex.deriv` and
`W12Complex.intervalOpenRepresentativeL` on `[a, b]`. -/
theorem integral_deriv_eq_intervalRepresentativeL_sub (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) (s₀ t₀ : Icc a b) :
    ∫ s in s₀.val..t₀.val, (deriv u : ℝ → ℂ) s =
      intervalOpenRepresentativeL hab u t₀ - intervalOpenRepresentativeL hab u s₀ := by
  have hae_uIoc : ∀ᵐ s ∂volume, s ∈ Ι s₀.val t₀.val → (deriv u : ℝ → ℂ) s =
      (W1p.gradient u.re s : ℂ) + Complex.I * (W1p.gradient u.im s : ℂ) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (deriv_apply_ae u),
      volume.ae_ne a, volume.ae_ne b] with s hs hsa hsb hmem
    have hsI := (uIoc_subset_uIcc.trans (uIcc_subset_Icc s₀.property t₀.property)) hmem
    exact hs ⟨lt_of_le_of_ne hsI.1 hsa.symm, lt_of_le_of_ne hsI.2 hsb⟩
  have hsub := uIcc_subset_uIcc (Icc_subset_uIcc s₀.property) (Icc_subset_uIcc t₀.property)
  have hiR := intervalIntegrable_gradient_component hab u.re s₀ t₀
  have hiI := intervalIntegrable_gradient_component hab u.im s₀ t₀
  have hiRC : IntervalIntegrable (fun s ↦ (W1p.gradient u.re s : ℂ)) volume s₀.val t₀.val :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (Complex.ofRealCLM.integrable_comp
      ((Lp.memLp (W1p.gradient u.re)).integrable one_le_two))).mono_set hsub
  have hiIC : IntervalIntegrable (fun s ↦ (W1p.gradient u.im s : ℂ)) volume s₀.val t₀.val :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (Complex.ofRealCLM.integrable_comp
      ((Lp.memLp (W1p.gradient u.im)).integrable one_le_two))).mono_set hsub
  rw [intervalIntegral.integral_congr_ae hae_uIoc,
    intervalIntegral.integral_add hiRC (hiIC.const_mul _), intervalIntegral.integral_const_mul,
    show ∫ s in s₀.val..t₀.val, (W1p.gradient u.re s : ℂ) =
      ((∫ s in s₀.val..t₀.val, W1p.gradient u.re s : ℝ) : ℂ) by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hiR,
    show ∫ s in s₀.val..t₀.val, (W1p.gradient u.im s : ℂ) =
      ((∫ s in s₀.val..t₀.val, W1p.gradient u.im s : ℝ) : ℂ) by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hiI,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u.re s₀ t₀,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u.im s₀ t₀,
    intervalRepresentativeL_def, intervalRepresentativeL_def]
  push_cast; ring
/-- Explicit supremum-norm bound on `W12Complex.intervalOpenRepresentativeL`:
`‖intervalOpenRepresentativeL hab u‖ ≤ ((b - a)⁻¹ + 1) * √(b - a) * ‖u‖`. -/
theorem norm_intervalRepresentativeL_le (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    ‖intervalOpenRepresentativeL hab u‖ ≤ (((b - a)⁻¹ + 1) * Real.sqrt (b - a)) * ‖u‖ := by
  let C₀ : ℝ := ((b - a)⁻¹ + 1) * Real.sqrt (b - a)
  refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg u))).2 fun t ↦ ?_
  have hre := ((W1p.intervalRepresentativeL hab u.re).norm_coe_le_norm t).trans
    (by simpa only [sqrt_sub_eq_toReal_rpow hab] using W1p.norm_intervalRepresentativeL_le hab u.re)
  have him := ((W1p.intervalRepresentativeL hab u.im).norm_coe_le_norm t).trans
    (by simpa only [sqrt_sub_eq_toReal_rpow hab] using W1p.norm_intervalRepresentativeL_le hab u.im)
  rw [Real.norm_eq_abs] at hre him
  have hr2 : (W1p.intervalRepresentativeL hab u.re t) ^ 2 ≤ C₀ ^ 2 * ‖u.re‖ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (W1p.intervalRepresentativeL hab u.re t)]
  have hi2 : (W1p.intervalRepresentativeL hab u.im t) ^ 2 ≤ C₀ ^ 2 * ‖u.im‖ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (W1p.intervalRepresentativeL hab u.im t)]
  have hsq : ‖intervalOpenRepresentativeL hab u t‖ ^ 2 ≤ (C₀ * ‖u‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_intervalRepresentativeL_apply,
      im_intervalRepresentativeL_apply, mul_pow, norm_sq_eq u]; nlinarith
  nlinarith [norm_nonneg (intervalOpenRepresentativeL hab u t),
    mul_nonneg (by positivity : 0 ≤ C₀) (norm_nonneg u)]
/-- Bounded `ℂ`-linear endpoint trace `u ↦ (rep u a, rep u b)` on `W^{1,2}(intervalOpen a b; ℂ)`. -/
def intervalOpenTraceL (hab : a < b) : W12Complex volume (intervalOpen a b) →L[ℂ] ℂ × ℂ :=
  ((ContinuousMap.evalCLM ℂ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
    (intervalOpenRepresentativeL hab)).prod
    ((ContinuousMap.evalCLM ℂ (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b)).comp
      (intervalOpenRepresentativeL hab))
@[simp, grind =] theorem intervalOpenTraceL_apply (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    intervalOpenTraceL hab u =
      (intervalOpenRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩,
        intervalOpenRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) := rfl
@[grind =] theorem re_intervalTraceL_apply (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    ((intervalOpenTraceL hab u).1.re, (intervalOpenTraceL hab u).2.re) =
      W1p.intervalTraceL hab u.re := by simp [intervalOpenTraceL_apply]
@[grind =] theorem im_intervalTraceL_apply (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    ((intervalOpenTraceL hab u).1.im, (intervalOpenTraceL hab u).2.im) =
      W1p.intervalTraceL hab u.im := by simp [intervalOpenTraceL_apply]
@[grind =] theorem intervalTraceL_const (hab : a < b) (c : ℂ) :
    intervalOpenTraceL hab (const c) = (c, c) := by simp [intervalOpenTraceL_apply]
/-- Endpoint trace of the antiderivative `primitive a b g` equals `(0, ∫ s in a..b, g s)`. -/
theorem intervalTraceL_primitive (hab : a < b) (g : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    intervalOpenTraceL hab (primitive a b g) = (0, ∫ s in a..b, (g : ℝ → ℂ) s) := by
  rw [intervalOpenTraceL_apply, intervalRepresentativeL_primitive,
    intervalRepresentativeL_primitive, intervalIntegral.integral_same]
/-- Characterization of `W^{1,2}_0(intervalOpen a b; ℂ)` by vanishing endpoint trace. -/
theorem mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    u ∈ w12ZeroSubmodule volume (intervalOpen a b) ↔ intervalOpenTraceL hab u = 0 := by
  rw [mem_w12ZeroSubmodule_iff,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤) hab,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤) hab,
    ← re_intervalTraceL_apply hab u, ← im_intervalTraceL_apply hab u]
  refine ⟨fun ⟨hr, hi⟩ ↦ Prod.ext (Complex.ext (congrArg Prod.fst hr) (congrArg Prod.fst hi))
      (Complex.ext (congrArg Prod.snd hr) (congrArg Prod.snd hi)), fun h ↦
    ⟨Prod.ext (congrArg (fun p : ℂ × ℂ ↦ p.1.re) h) (congrArg (fun p : ℂ × ℂ ↦ p.2.re) h),
      Prod.ext (congrArg (fun p : ℂ × ℂ ↦ p.1.im) h) (congrArg (fun p : ℂ × ℂ ↦ p.2.im) h)⟩⟩
/-- **1D Poincaré inequality on `H₀¹(a, b; ℂ)`**: for `a < b` and
`u ∈ w12ZeroSubmodule volume (intervalOpen a b)`, `‖value u‖ ≤ (b - a) * ‖deriv u‖`. -/
theorem norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule (hab : a < b)
    {u : W12Complex volume (intervalOpen a b)}
    (hu : u ∈ w12ZeroSubmodule volume (intervalOpen a b)) :
    ‖value u‖ ≤ (b - a) * ‖deriv u‖ := by
  have ha : intervalOpenRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
    congrArg Prod.fst ((mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab u).1 hu)
  have hae : value u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ∫ s in a..t, (deriv u : ℝ → ℂ) s := by
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
    have hftc := integral_deriv_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self htI⟩
    rw [ha, sub_zero] at hftc; exact hftc.symm
  have heLp' := (eLpNorm_congr_ae (p := 2) hae).trans_le
    (TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) one_le_two
      ((Lp.memLp (deriv u)).integrable one_le_two) (left_mem_Icc.2 hab.le))
  have hn : ‖value u‖ₑ = eLpNorm (value u : ℝ → ℂ) 2 (volume.restrict (Ioo a b)) := by
    rw [Lp.eNorm_def]; rfl
  have hd : ‖deriv u‖ₑ = eLpNorm (deriv u : ℝ → ℂ) 2 (volume.restrict (Ioo a b)) := by
    rw [Lp.eNorm_def]; rfl
  rw [← hn, ← hd, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (sub_nonneg.2 hab.le)]
    at heLp'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 heLp'
end RepresentativeAndTrace
end TauCeti.W12Complex
/-! ### Zero-mean subspaces `L_*²(a, b; ℂ)` and `H_*¹(a, b; ℂ)` and Poincaré–Wirtinger -/
section ZeroMeanSubspaces
private def meanIntegralL (a b : ℝ) : Lp ℂ 2 (volume.restrict (Ioo a b)) →L[ℂ] ℂ :=
  innerSL ℂ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ))
private lemma meanIntegralL_apply (a b : ℝ) (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    meanIntegralL a b f = ∫ x in Ioo a b, f x := by
  simpa [meanIntegralL, innerSL_apply_apply] using
    L2.inner_indicatorConstLp_one (𝕜 := ℂ) MeasurableSet.univ (measure_ne_top _ _) f
namespace MeasureTheory
/-- Zero-mean complex Lebesgue subspace `L_*²(a, b; ℂ) = {f ∈ L²(a, b; ℂ) | ∫_{Ioo a b} f = 0}`. -/
def zeroMeanL2Submodule (a b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))) where
  carrier := {f | ∫ x in Ioo a b, f x = 0}
  zero_mem' := (integral_congr_ae (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b)))).trans (by simp)
  add_mem' := fun {f g} hf hg ↦ by
    have hae : (fun x ↦ (f + g) x) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ f x + g x :=
      Lp.coeFn_add f g
    change ∫ x in Ioo a b, (f + g) x = 0
    rw [integral_congr_ae hae,
      integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two),
      hf, hg, add_zero]
  smul_mem' := fun c {f} hf ↦ by
    have hae : (fun x ↦ (c • f) x) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ c • f x :=
      Lp.coeFn_smul c f
    change ∫ x in Ioo a b, (c • f) x = 0
    rw [integral_congr_ae hae, MeasureTheory.integral_smul, hf, smul_zero]
theorem zeroMeanL2Submodule_def (a b : ℝ) :
    (zeroMeanL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      {f | ∫ x in Ioo a b, f x = 0} := rfl
@[simp, grind =] theorem mem_zeroMeanL2Submodule_iff {a b : ℝ}
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    f ∈ zeroMeanL2Submodule a b ↔ ∫ x in Ioo a b, f x = 0 := Iff.rfl
/-- `zeroMeanL2Submodule a b` is closed in `L²(Ioo a b; ℂ)`. -/
theorem zeroMeanL2Submodule_isClosed (a b : ℝ) :
    IsClosed (zeroMeanL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) := by
  have heq : (zeroMeanL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) =
      ((meanIntegralL a b).ker : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) := by
    ext f; simp [meanIntegralL_apply]
  rw [heq]; exact (meanIntegralL a b).isClosed_ker
/-- Completeness of the zero-mean subspace `zeroMeanL2Submodule a b`. -/
instance instCompleteSpaceZeroMeanL2Submodule (a b : ℝ) : CompleteSpace (zeroMeanL2Submodule a b) :=
  (zeroMeanL2Submodule_isClosed a b).completeSpace_coe
/-- Zero-mean complex Sobolev subspace `H_*¹(a, b; ℂ) = {u ∈ W^{1,2}(a, b; ℂ) | ∫ u = 0}`. -/
def zeroMeanW12Submodule (a b : ℝ) : Submodule ℂ (W12Complex volume (intervalOpen a b)) :=
  (zeroMeanL2Submodule a b).comap
    ((W12Complex.valueL (mu := volume) (Omega := intervalOpen a b)).toLinearMap :
      W12Complex volume (intervalOpen a b) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)))
theorem zeroMeanW12Submodule_def (a b : ℝ) :
    zeroMeanW12Submodule a b = (zeroMeanL2Submodule a b).comap
      ((W12Complex.valueL (mu := volume) (Omega := intervalOpen a b)).toLinearMap :
        W12Complex volume (intervalOpen a b) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b))) := rfl
@[simp, grind =] theorem mem_zeroMeanW12Submodule_iff {a b : ℝ}
    (u : W12Complex volume (intervalOpen a b)) :
    u ∈ zeroMeanW12Submodule a b ↔ ∫ x in Ioo a b, W12Complex.value u x = 0 := Iff.rfl
/-- `zeroMeanW12Submodule a b` is closed in `W^{1,2}(intervalOpen a b; ℂ)`. -/
theorem zeroMeanW12Submodule_isClosed (a b : ℝ) :
    IsClosed (zeroMeanW12Submodule a b : Set (W12Complex volume (intervalOpen a b))) := by
  have heq : (zeroMeanW12Submodule a b : Set (W12Complex volume (intervalOpen a b))) =
      (W12Complex.valueL (mu := volume) (Omega := intervalOpen a b) :
        W12Complex volume (intervalOpen a b) → Lp ℂ 2 (volume.restrict (Ioo a b))) ⁻¹'
        (zeroMeanL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) := rfl
  rw [heq]; exact (zeroMeanL2Submodule_isClosed a b).preimage
    (W12Complex.valueL (mu := volume) (Omega := intervalOpen a b)).continuous
/-- Completeness of the zero-mean Sobolev subspace `zeroMeanW12Submodule a b`. -/
instance instCompleteSpaceZeroMeanW12Submodule (a b : ℝ) :
    CompleteSpace (zeroMeanW12Submodule a b) :=
  (zeroMeanW12Submodule_isClosed a b).completeSpace_coe
end MeasureTheory
private lemma sub_mean_mem_zeroMeanW12Submodule {a b : ℝ} (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) :
    u - W12Complex.const (((b - a)⁻¹ : ℂ) * ∫ x in Ioo a b, W12Complex.value u x) ∈
      zeroMeanW12Submodule a b := by
  let c : ℂ := ((b - a)⁻¹ : ℂ) * ∫ x in Ioo a b, W12Complex.value u x
  rw [mem_zeroMeanW12Submodule_iff]
  have hval : W12Complex.value (u - W12Complex.const c) =
      W12Complex.value u - Lp.const 2 (volume.restrict (Ioo a b)) c := by
    rw [← W12Complex.valueL_apply, map_sub, W12Complex.valueL_apply, W12Complex.valueL_apply,
      W12Complex.value_const]; rfl
  have hsub_ae : (fun x ↦ W12Complex.value (u - W12Complex.const c) x) =ᵐ[
      volume.restrict (Ioo a b)] fun x ↦ W12Complex.value u x - c := by
    rw [hval]; filter_upwards [Lp.coeFn_sub (W12Complex.value u)
        (Lp.const 2 (volume.restrict (Ioo a b)) c),
      Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c] with x hsub hc
    rw [hsub, Pi.sub_apply, hc, Function.const_apply]
  have hi_u : Integrable (fun x ↦ W12Complex.value u x) (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W12Complex.value u)).integrable one_le_two
  rw [integral_congr_ae hsub_ae, integral_sub hi_u (integrableOn_const measure_Ioo_lt_top.ne),
    setIntegral_const, Real.volume_real_Ioo_of_le hab.le, Complex.real_smul]
  have hne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.2 hab).ne'
  simp only [c]; rw [← Complex.ofReal_sub, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
namespace TauCeti.W12Complex
/-- The weak derivative of any `u ∈ W^{1,2}_0(intervalOpen a b; ℂ)` has mean zero on `(a, b)`. -/
theorem deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule {a b : ℝ}
    {u : W12Complex volume (intervalOpen a b)}
    (hu : u ∈ w12ZeroSubmodule volume (intervalOpen a b)) : deriv u ∈ zeroMeanL2Submodule a b := by
  rw [mem_zeroMeanL2Submodule_iff]
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have htr := (mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab u).1 hu
  rw [intervalOpenTraceL_apply] at htr
  have ha : intervalOpenRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
    congrArg Prod.fst htr
  have hb : intervalOpenRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 :=
    congrArg Prod.snd htr
  have hftc := integral_deriv_eq_intervalRepresentativeL_sub hab u
    ⟨a, left_mem_Icc.2 hab.le⟩ ⟨b, right_mem_Icc.2 hab.le⟩
  rw [ha, hb, sub_self] at hftc
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
/-- If `g ∈ zeroMeanL2Submodule a b` and `a < b`, then `primitive a b g` lies in
`w12ZeroSubmodule volume (intervalOpen a b)`. -/
theorem primitive_mem_w12ZeroSubmodule {a b : ℝ} (hab : a < b)
    {g : Lp ℂ 2 (volume.restrict (Ioo a b))} (hg : g ∈ zeroMeanL2Submodule a b) :
    primitive a b g ∈ w12ZeroSubmodule volume (intervalOpen a b) := by
  rw [mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab, intervalTraceL_primitive,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    (mem_zeroMeanL2Submodule_iff g).1 hg]; rfl
/-- **1D Poincaré–Wirtinger inequality on `H_*¹(a, b; ℂ)`**: for `a < b` and
`u ∈ zeroMeanW12Submodule a b`, `‖value u‖ ≤ (b - a) * ‖deriv u‖`. -/
theorem norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule {a b : ℝ} (hab : a < b)
    {u : W12Complex volume (intervalOpen a b)} (hu : u ∈ zeroMeanW12Submodule a b) :
    ‖value u‖ ≤ (b - a) * ‖deriv u‖ := by
  have hL : 0 < b - a := sub_pos.2 hab
  let rep := intervalOpenRepresentativeL hab u
  have hint_norm : IntegrableOn (fun r ↦ ‖deriv u r‖) (Ioo a b) volume :=
    ((Lp.memLp (deriv u)).integrable one_le_two).norm
  have hrep_mean : ∫ s in Ioo a b, rep (projIcc a b hab.le s) = 0 :=
    (integral_congr_ae (value_ae_eq_intervalRepresentativeL hab u).symm).trans
      ((mem_zeroMeanW12Submodule_iff u).1 hu)
  have hrep_int : IntegrableOn (fun s ↦ rep (projIcc a b hab.le s)) (Ioo a b) volume :=
    ((rep.continuous.comp continuous_projIcc).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hrep_pt : ∀ t : Icc a b, ‖rep t‖ ≤ ∫ r in Ioo a b, ‖deriv u r‖ := fun t ↦ by
    have hdiff_le : ∀ s ∈ Ioo a b,
        ‖rep t - rep (projIcc a b hab.le s)‖ ≤ ∫ r in Ioo a b, ‖deriv u r‖ := fun s hs ↦ by
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hs),
        ← integral_deriv_eq_intervalRepresentativeL_sub hab u ⟨s, Ioo_subset_Icc_self hs⟩ t]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
        (setIntegral_mono_set ((integrableOn_Icc_iff_integrableOn_Ioo).2 hint_norm)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (uIoc_subset_uIcc.trans
            (uIcc_subset_Icc (Ioo_subset_Icc_self hs) t.property)))).trans_eq
          integral_Icc_eq_integral_Ioo
    have heq_int : ∫ s in Ioo a b, (rep t - rep (projIcc a b hab.le s)) = (b - a) • rep t := by
      rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hrep_int, setIntegral_const,
        Real.volume_real_Ioo_of_le hab.le, hrep_mean, sub_zero]
    have hbound : (b - a) * ‖rep t‖ ≤ (b - a) * ∫ r in Ioo a b, ‖deriv u r‖ := by
      calc (b - a) * ‖rep t‖
          = ‖∫ s in Ioo a b, (rep t - rep (projIcc a b hab.le s))‖ := by
              rw [heq_int, norm_smul, Real.norm_of_nonneg hL.le]
        _ ≤ ∫ s in Ioo a b, ‖rep t - rep (projIcc a b hab.le s)‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo a b, ∫ r in Ioo a b, ‖deriv u r‖ :=
              setIntegral_mono_on ((integrableOn_const measure_Ioo_lt_top.ne).sub hrep_int).norm
                (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hdiff_le
        _ = (b - a) * ∫ r in Ioo a b, ‖deriv u r‖ := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
    exact le_of_mul_le_mul_left hbound hL
  have hsq : ‖value u‖ ^ 2 ≤ ((b - a) * ‖deriv u‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (value u)]
    have hpt_sq : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖value u t‖ ^ 2 ≤ (b - a) * ‖deriv u‖ ^ 2 := by
      filter_upwards [value_ae_eq_intervalRepresentativeL hab u,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
      have h1 := (hrep_pt ⟨t, Ioo_subset_Icc_self htI⟩).trans
        (integral_norm_le_sqrt_mul_norm hab (deriv u))
      have h2 : ‖rep ⟨t, Ioo_subset_Icc_self htI⟩‖ ^ 2 ≤ (Real.sqrt (b - a) * ‖deriv u‖) ^ 2 := by
        nlinarith [norm_nonneg (rep ⟨t, Ioo_subset_Icc_self htI⟩), Real.sqrt_nonneg (b - a),
          norm_nonneg (deriv u)]
      rwa [mul_pow, Real.sq_sqrt hL.le] at h2
    calc ∫ t in Ioo a b, ‖value u t‖ ^ 2
        ≤ ∫ _ in Ioo a b, (b - a) * ‖deriv u‖ ^ 2 := integral_mono_ae
            (Lp.memLp (value u)).norm.integrable_sq
            (integrableOn_const measure_Ioo_lt_top.ne) hpt_sq
      _ = ((b - a) * ‖deriv u‖) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]; ring
  nlinarith [norm_nonneg (value u), mul_nonneg hL.le (norm_nonneg (deriv u))]
end TauCeti.W12Complex
end ZeroMeanSubspaces
/-! ### Sesquilinear integration by parts on `W12Complex` -/
namespace TauCeti.W12Complex
section IntegrationByParts
private lemma real_inner_gradient_value_eq {a b : ℝ} (hab : a < b)
    (x y : W1p volume (intervalOpen a b) 2) :
    ⟪W1p.gradient x, W1p.value y⟫_ℝ =
      ∫ t in a..b, W1p.gradient x t * W1p.intervalRepresentativeL hab y (projIcc a b hab.le t) := by
  rw [L2.inner_def]; simp only [Opens.coe_mk]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
    (W1p.value_ae_eq_intervalRepresentativeL hab y), volume.ae_ne b] with t ht htb htI
  rw [uIoc_of_le hab.le] at htI
  rw [ht ⟨htI.1, lt_of_le_of_ne htI.2 htb⟩, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]
  rfl
private lemma real_inner_gradient_value_add_value_gradient {a b : ℝ} (hab : a < b)
    (x y : W1p volume (intervalOpen a b) 2) :
    ⟪W1p.gradient x, W1p.value y⟫_ℝ + ⟪W1p.value x, W1p.gradient y⟫_ℝ =
      (W1p.intervalTraceL hab x).2 * (W1p.intervalTraceL hab y).2 -
        (W1p.intervalTraceL hab x).1 * (W1p.intervalTraceL hab y).1 := by
  have h2 : ⟪W1p.value x, W1p.gradient y⟫_ℝ =
      ∫ t in a..b, W1p.intervalRepresentativeL hab x (projIcc a b hab.le t) * W1p.gradient y t := by
    rw [real_inner_comm, real_inner_gradient_value_eq hab y x]
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [real_inner_gradient_value_eq hab x y, h2,
    W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab x y]; ring
private lemma real_inner_lp_eq_integral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (intervalOpen a b : Set ℝ))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]; simp only [Opens.coe_mk]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; simp [mul_comm])
private lemma re_inner_deriv_value {a b : ℝ} (u v : W12Complex volume (intervalOpen a b)) :
    (⟪deriv u, value v⟫_ℂ).re =
      ⟪W1p.gradient u.re, W1p.value v.re⟫_ℝ + ⟪W1p.gradient u.im, W1p.value v.im⟫_ℝ := by
  have hint := Complex.reCLM.integral_comp_comm (L2.integrable_inner (deriv u) (value v))
  rw [← L2.inner_def] at hint; simp only [Opens.coe_mk, Complex.reCLM_apply] at hint
  have hae : (fun x ↦ (⟪deriv u x, value v x⟫_ℂ).re) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
      W1p.gradient u.re x * W1p.value v.re x + W1p.gradient u.im x * W1p.value v.im x := by
    filter_upwards [re_deriv_apply_ae u, im_deriv_apply_ae u, re_value_apply_ae v,
      im_value_apply_ae v] with x hdr hdi hvr hvi
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hdr, hdi, hvr, hvi]; ring
  have hi1 : Integrable (fun x ↦ W1p.gradient u.re x * W1p.value v.re x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient u.re)).integrable_mul (Lp.memLp (W1p.value v.re))
  have hi2 : Integrable (fun x ↦ W1p.gradient u.im x * W1p.value v.im x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient u.im)).integrable_mul (Lp.memLp (W1p.value v.im))
  rw [← hint, integral_congr_ae hae, integral_add hi1 hi2,
    real_inner_lp_eq_integral, real_inner_lp_eq_integral]
private lemma im_inner_deriv_value {a b : ℝ} (u v : W12Complex volume (intervalOpen a b)) :
    (⟪deriv u, value v⟫_ℂ).im =
      ⟪W1p.gradient u.re, W1p.value v.im⟫_ℝ - ⟪W1p.gradient u.im, W1p.value v.re⟫_ℝ := by
  have hint := Complex.imCLM.integral_comp_comm (L2.integrable_inner (deriv u) (value v))
  rw [← L2.inner_def] at hint; simp only [Opens.coe_mk, Complex.imCLM_apply] at hint
  have hae : (fun x ↦ (⟪deriv u x, value v x⟫_ℂ).im) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
      W1p.gradient u.re x * W1p.value v.im x - W1p.gradient u.im x * W1p.value v.re x := by
    filter_upwards [re_deriv_apply_ae u, im_deriv_apply_ae u, re_value_apply_ae v,
      im_value_apply_ae v] with x hdr hdi hvr hvi
    simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hdr, hdi, hvr, hvi]; ring
  have hi1 : Integrable (fun x ↦ W1p.gradient u.re x * W1p.value v.im x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient u.re)).integrable_mul (Lp.memLp (W1p.value v.im))
  have hi2 : Integrable (fun x ↦ W1p.gradient u.im x * W1p.value v.re x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient u.im)).integrable_mul (Lp.memLp (W1p.value v.re))
  rw [← hint, integral_congr_ae hae, integral_sub hi1 hi2,
    real_inner_lp_eq_integral, real_inner_lp_eq_integral]
/-- **Sesquilinear integration by parts** on `W^{1,2}(intervalOpen a b; ℂ)`:
`⟪deriv u, value v⟫_ℂ + ⟪value u, deriv v⟫_ℂ = conj(u(b)) * v(b) - conj(u(a)) * v(a)`. -/
theorem inner_deriv_value_add_inner_value_deriv {a b : ℝ} (hab : a < b)
    (u v : W12Complex volume (intervalOpen a b)) :
    ⟪deriv u, value v⟫_ℂ + ⟪value u, deriv v⟫_ℂ =
      starRingEnd ℂ (intervalOpenRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) *
          intervalOpenRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        starRingEnd ℂ (intervalOpenRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩) *
          intervalOpenRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩ := by
  have hre_vd : (⟪value u, deriv v⟫_ℂ).re =
      ⟪W1p.value u.re, W1p.gradient v.re⟫_ℝ + ⟪W1p.value u.im, W1p.gradient v.im⟫_ℝ := by
    rw [← inner_conj_symm (value u) (deriv v), Complex.conj_re, re_inner_deriv_value v u,
      real_inner_comm (W1p.gradient v.re), real_inner_comm (W1p.gradient v.im)]
  have him_vd : (⟪value u, deriv v⟫_ℂ).im =
      ⟪W1p.value u.re, W1p.gradient v.im⟫_ℝ - ⟪W1p.value u.im, W1p.gradient v.re⟫_ℝ := by
    rw [← inner_conj_symm (value u) (deriv v), Complex.conj_im, im_inner_deriv_value v u,
      real_inner_comm (W1p.gradient v.im), real_inner_comm (W1p.gradient v.re)]
    ring
  apply Complex.ext
  · rw [Complex.add_re, re_inner_deriv_value, hre_vd]
    have h1 := real_inner_gradient_value_add_value_gradient hab u.re v.re
    have h2 := real_inner_gradient_value_add_value_gradient hab u.im v.im
    simp only [W1p.intervalTraceL_apply, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, re_intervalRepresentativeL_apply, im_intervalRepresentativeL_apply] at *
    linarith
  · rw [Complex.add_im, im_inner_deriv_value, him_vd]
    have h1 := real_inner_gradient_value_add_value_gradient hab u.re v.im
    have h2 := real_inner_gradient_value_add_value_gradient hab u.im v.re
    simp only [W1p.intervalTraceL_apply, Complex.sub_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, re_intervalRepresentativeL_apply, im_intervalRepresentativeL_apply] at *
    linarith

/-- Sesquilinear integration by parts with homogeneous Dirichlet boundary condition on the right. -/
theorem inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right {a b : ℝ}
    (u : W12Complex volume (intervalOpen a b)) {v : W12Complex volume (intervalOpen a b)}
    (hv : v ∈ w12ZeroSubmodule volume (intervalOpen a b)) :
    ⟪deriv u, value v⟫_ℂ = -⟪value u, deriv v⟫_ℂ := by
  rcases le_or_gt b a with hba | hab
  · have hbot : volume.restrict (Ioo a b) = 0 := by
      rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
    have : Subsingleton (Lp ℂ 2 (volume.restrict (intervalOpen a b : Set ℝ))) :=
      ⟨fun f g ↦ Lp.ext (ae_iff.2 (by simp [Opens.coe_mk, hbot]))⟩
    simp [Subsingleton.elim (deriv u) 0, Subsingleton.elim (value u) 0]
  have htr := (mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab v).1 hv
  have hibp := inner_deriv_value_add_inner_value_deriv hab u v
  rw [show intervalOpenRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩ = 0 from
      congrArg Prod.fst htr,
    show intervalOpenRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ = 0 from
      congrArg Prod.snd htr,
    mul_zero, mul_zero, sub_zero] at hibp
  exact eq_neg_of_add_eq_zero_left hibp
/-- Sesquilinear integration by parts with homogeneous Dirichlet boundary condition on the left. -/
theorem inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left {a b : ℝ}
    {u : W12Complex volume (intervalOpen a b)}
    (hu : u ∈ w12ZeroSubmodule volume (intervalOpen a b))
    (v : W12Complex volume (intervalOpen a b)) :
    ⟪deriv u, value v⟫_ℂ = -⟪value u, deriv v⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right v hu)
  rw [inner_conj_symm, map_neg, inner_conj_symm] at h; exact neg_eq_iff_eq_neg.mp h.symm
end IntegrationByParts
end TauCeti.W12Complex
/-! ### Rellich–Kondrachov compactness and `H²` / Neumann / Dirichlet density -/
section CompactnessAndDensity

private lemma norm_const_interval {a b : ℝ} (hab : a < b) (c : ℂ) :
    ‖W12Complex.value (W12Complex.const c : W12Complex volume (intervalOpen a b))‖ =
      Real.sqrt (b - a) * ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Lp.integral_norm_sq_eq_norm_sq,
    W12Complex.value_const]
  simp only [Opens.coe_mk]
  have hae : (fun x ↦ ‖Lp.const 2 (volume.restrict (Ioo a b)) c x‖ ^ 2) =ᵐ[
      volume.restrict (Ioo a b)] fun _ ↦ ‖c‖ ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c] with x hx
    rw [hx, Function.const_apply]
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le hab.le,
    smul_eq_mul, mul_pow, Real.sq_sqrt (sub_pos.2 hab).le]
private lemma norm_le_add_one_mul_norm_deriv {a b : ℝ} (hab : a < b)
    {w : W12Complex volume (intervalOpen a b)}
    (hpoinc : ‖W12Complex.value w‖ ≤ (b - a) * ‖W12Complex.deriv w‖) :
    ‖w‖ ≤ (b - a + 1) * ‖W12Complex.deriv w‖ := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hsq : ‖w‖ ^ 2 ≤ ((b - a + 1) * ‖W12Complex.deriv w‖) ^ 2 := by
    rw [W12Complex.norm_sq_eq_value_add_deriv]
    have h1 : ‖W12Complex.value w‖ ^ 2 ≤ ((b - a) * ‖W12Complex.deriv w‖) ^ 2 := by
      nlinarith [norm_nonneg (W12Complex.value w),
        mul_nonneg hL.le (norm_nonneg (W12Complex.deriv w))]
    nlinarith [sq_nonneg ‖W12Complex.deriv w‖, mul_nonneg hL.le (sq_nonneg ‖W12Complex.deriv w‖)]
  nlinarith [norm_nonneg w,
    mul_nonneg (by linarith : 0 ≤ b - a + 1) (norm_nonneg (W12Complex.deriv w))]
/-- **Rellich–Kondrachov compactness on `(a, b)` for `W^{1,2}(intervalOpen a b; ℂ)`**:
the value embedding `W12Complex.valueL : W^{1,2}(a, b; ℂ) → L²(a, b; ℂ)` is a compact operator. -/
theorem TauCeti.W12Complex.isCompactOperator_valueL_intervalOpen {a b : ℝ} (_hab : a < b) :
    IsCompactOperator (W12Complex.valueL (mu := volume) (Omega := intervalOpen a b)) := by
  have h1d : IsCompactOperator (W1p.value (mu := volume) (Omega := intervalOpen a b) (p := 2)) := by
    have hball : intervalOpen a b =
        ⟨Metric.ball ((a + b) / 2) ((b - a) / 2), Metric.isOpen_ball⟩ :=
      Opens.ext (show Ioo a b = Metric.ball ((a + b) / 2) ((b - a) / 2) by
        rw [Real.ball_eq_Ioo]; ring_nf)
    exact hball ▸ W1p.isCompactOperator_value_ball ((a + b) / 2) ((b - a) / 2)
  have hre := (h1d.clm_comp (W12Complex.ofRealLpCLM volume (intervalOpen a b))).comp_clm
    (W12Complex.reL (mu := volume) (Omega := intervalOpen a b))
  have him := (h1d.clm_comp (W12Complex.iMulOfRealLpCLM volume (intervalOpen a b))).comp_clm
    (W12Complex.imL (mu := volume) (Omega := intervalOpen a b))
  have hsplit : (W12Complex.valueL (mu := volume) (Omega := intervalOpen a b) :
      W12Complex volume (intervalOpen a b) → Lp ℂ 2 (volume.restrict (Ioo a b))) =
      ((W12Complex.ofRealLpCLM volume (intervalOpen a b)).comp
        (W1p.value (mu := volume) (Omega := intervalOpen a b) (p := 2))).comp
          (W12Complex.reL (mu := volume) (Omega := intervalOpen a b)) +
      ((W12Complex.iMulOfRealLpCLM volume (intervalOpen a b)).comp
        (W1p.value (mu := volume) (Omega := intervalOpen a b) (p := 2))).comp
          (W12Complex.imL (mu := volume) (Omega := intervalOpen a b)) := by
    funext u; apply Lp.ext
    filter_upwards [W12Complex.value_apply_ae u,
      Lp.coeFn_add (W12Complex.ofRealLpCLM volume (intervalOpen a b) (W1p.value u.re))
        (W12Complex.iMulOfRealLpCLM volume (intervalOpen a b) (W1p.value u.im)),
      coeFn_ofRealLpCLM (W1p.value u.re), coeFn_iMulOfRealLpCLM (W1p.value u.im)]
      with x hv hadd hr hi
    simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, W12Complex.reL_apply,
      W12Complex.imL_apply, W12Complex.valueL_apply] at *
    rw [hv, hadd, hr, hi]
  rw [hsplit]; exact hre.add him
/-- Density of `zeroMeanW12Submodule a b` inside `zeroMeanL2Submodule a b`. -/
theorem MeasureTheory.zeroMeanW12Submodule_dense_in_zeroMeanL2 {a b : ℝ} (hab : a < b) :
    (zeroMeanL2Submodule a b : Set (Lp ℂ 2 (volume.restrict (Ioo a b)))) ⊆
      closure ((W12Complex.valueL (mu := volume) (Omega := intervalOpen a b) :
        W12Complex volume (intervalOpen a b) → Lp ℂ 2 (volume.restrict (Ioo a b))) ''
        (zeroMeanW12Submodule a b : Set (W12Complex volume (intervalOpen a b)))) := by
  intro f hf; rw [Metric.mem_closure_iff]; intro ε hε
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨_, hv_ball, ⟨v, _, rfl⟩⟩ := (Metric.dense_iff.mp (w12ZeroSubmodule_dense_in_L2
    (mu := volume) (Omega := intervalOpen a b))) f (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm, W12Complex.valueL_apply] at hv_ball
  let c : ℂ := ((b - a)⁻¹ : ℂ) * ∫ x in Ioo a b, W12Complex.value v x
  let u := v - W12Complex.const c
  refine ⟨W12Complex.value u, ⟨u, sub_mean_mem_zeroMeanW12Submodule hab v, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, show W12Complex.value u - f =
      (W12Complex.value v - f) - W12Complex.value (W12Complex.const c) by
    simp only [u, ← W12Complex.valueL_apply, map_sub]; abel]
  have hint_diff : ∫ x in Ioo a b, W12Complex.value v x =
      ∫ x in Ioo a b, (W12Complex.value v - f) x := by
    have hsub := integral_sub ((Lp.memLp (W12Complex.value v)).integrable one_le_two)
      ((Lp.memLp f).integrable one_le_two)
    simp only [Opens.coe_mk] at hsub; rw [(mem_zeroMeanL2Submodule_iff f).1 hf, sub_zero] at hsub
    exact hsub.symm.trans (integral_congr_ae (Lp.coeFn_sub (W12Complex.value v) f)).symm
  have hc_norm : ‖W12Complex.value (W12Complex.const c : W12Complex volume (intervalOpen a b))‖ ≤
      ‖W12Complex.value v - f‖ := by
    have hc_le : ‖c‖ ≤ (b - a)⁻¹ * (Real.sqrt (b - a) * ‖W12Complex.value v - f‖) := by
      rw [show c = (((b - a)⁻¹ : ℝ) : ℂ) * ∫ x in Ioo a b, (W12Complex.value v - f) x by
          simp only [c, hint_diff, Complex.ofReal_inv, Complex.ofReal_sub],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
      exact mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans
        (integral_norm_le_sqrt_mul_norm hab _)) (inv_nonneg.2 hL.le)
    rw [norm_const_interval hab c]
    have hsq : Real.sqrt (b - a) * ((b - a)⁻¹ * Real.sqrt (b - a)) = 1 := by
      rw [← mul_assoc, mul_comm (Real.sqrt (b - a)) (b - a)⁻¹, mul_assoc,
        Real.mul_self_sqrt hL.le, inv_mul_cancel₀ hL.ne']
    nlinarith [Real.sqrt_nonneg (b - a), norm_nonneg (W12Complex.value v - f)]
  linarith [norm_sub_le (W12Complex.value v - f)
    (W12Complex.value (W12Complex.const c : W12Complex volume (intervalOpen a b)))]

namespace TauCeti.W12Complex

/-- **Neumann `H²` density inside `H_*¹(a, b; ℂ)`**: every `u ∈ zeroMeanW12Submodule a b` can be
approximated arbitrarily closely in `W^{1,2}` by elements `ũ ∈ zeroMeanW12Submodule a b` whose weak
derivative lies in `W^{1,2}_0(intervalOpen a b; ℂ)`. -/
theorem exists_mem_zeroMeanW12Submodule_deriv_near {a b : ℝ} (hab : a < b)
    {u : W12Complex volume (intervalOpen a b)} (hu : u ∈ zeroMeanW12Submodule a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ uTilde ∈ zeroMeanW12Submodule a b,
      (∃ w ∈ w12ZeroSubmodule volume (intervalOpen a b), value w = deriv uTilde) ∧
        ‖uTilde - u‖ < ε := by
  have hL : 0 < b - a := sub_pos.2 hab
  let δ : ℝ := ε / (b - a + 1)
  obtain ⟨_, hw_ball, ⟨w, hw, rfl⟩⟩ := (Metric.dense_iff.mp (w12ZeroSubmodule_dense_in_L2
    (mu := volume) (Omega := intervalOpen a b))) (deriv u) δ (div_pos hε (by positivity))
  rw [Metric.mem_ball, dist_eq_norm, valueL_apply] at hw_ball
  let v := primitive a b (value w)
  let uTilde := v - const (((b - a)⁻¹ : ℂ) * ∫ x in Ioo a b, value v x)
  have huTilde_mem := sub_mean_mem_zeroMeanW12Submodule hab v
  have hderiv_uTilde : deriv uTilde = value w := by simp only [uTilde, deriv_sub, v]; simp
  have hle := norm_le_add_one_mul_norm_deriv hab
    (norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule hab
      ((zeroMeanW12Submodule a b).sub_mem huTilde_mem hu))
  rw [deriv_sub, hderiv_uTilde] at hle
  have hpos : 0 < b - a + 1 := by linarith
  exact ⟨uTilde, huTilde_mem, ⟨w, hw, hderiv_uTilde.symm⟩, hle.trans_lt (by
    calc (b - a + 1) * ‖value w - deriv u‖ < (b - a + 1) * δ := mul_lt_mul_of_pos_left hw_ball hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne')⟩

/-- **Dirichlet `H²` density inside `H₀¹(a, b; ℂ)`**: every
`ψ ∈ w12ZeroSubmodule volume (intervalOpen a b)` can be approximated arbitrarily closely in
`W^{1,2}` by elements `ψ̃ ∈ w12ZeroSubmodule volume (intervalOpen a b)` whose weak derivative also
lies in `w12ZeroSubmodule volume (intervalOpen a b)`. -/
theorem exists_mem_w12ZeroSubmodule_deriv_near {a b : ℝ} (hab : a < b)
    {ψ : W12Complex volume (intervalOpen a b)}
    (hψ : ψ ∈ w12ZeroSubmodule volume (intervalOpen a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψTilde ∈ w12ZeroSubmodule volume (intervalOpen a b),
      (∃ w ∈ w12ZeroSubmodule volume (intervalOpen a b), value w = deriv ψTilde) ∧
        ‖ψTilde - ψ‖ < ε := by
  have hL : 0 < b - a := sub_pos.2 hab
  have harch_cd : ContDiff ℝ 1 (fun t : ℝ ↦ (((t - a) * (b - t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 1 fun t : ℝ ↦ (t - a) * (b - t) by fun_prop)
  let uArch := ofContDiffOn (a := a) (b := b) harch_cd.contDiffOn
  have huArch_mem : uArch ∈ w12ZeroSubmodule volume (intervalOpen a b) := by
    rw [mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab]
    apply Prod.ext <;> simp [intervalOpenTraceL_apply, uArch, intervalRepresentativeL_ofContDiffOn]
  have hint_pos : 0 < (∫ x in Ioo a b, value uArch x).re := by
    have hcomp := Complex.reCLM.integral_comp_comm ((Lp.memLp (value uArch)).integrable one_le_two)
    simp only [Opens.coe_mk, Complex.reCLM_apply] at hcomp
    rw [← hcomp, MeasureTheory.integral_congr_ae ((value_ofContDiffOn_ae harch_cd.contDiffOn).mono
      fun _ hx ↦ by rw [hx, Complex.ofReal_re]), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab (Continuous.continuousOn (by fun_prop))
      (fun _ hx ↦ mul_nonneg (sub_nonneg.2 hx.1.le) (sub_nonneg.2 hx.2))
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        positivity [show 0 < (a + b) / 2 - a by linarith, show 0 < b - (a + b) / 2 by linarith]⟩
  let mArch : ℂ := ∫ x in Ioo a b, value uArch x
  have hmArch_ne : mArch ≠ 0 := fun h0 ↦ by
    have := hint_pos
    rw [show ∫ x in Ioo a b, value uArch x = mArch from rfl, h0] at this; simp at this
  let φ₀ := mArch⁻¹ • uArch
  have hφ₀_mem := (w12ZeroSubmodule volume (intervalOpen a b)).smul_mem mArch⁻¹ huArch_mem
  have hφ₀_int : ∫ x in Ioo a b, value φ₀ x = 1 := by
    have hs := Lp.coeFn_smul mArch⁻¹ (value uArch); simp only [Opens.coe_mk] at hs
    have hsm : (fun x ↦ value φ₀ x) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ mArch⁻¹ * value uArch x := by
      filter_upwards [hs] with x hx
      simpa only [φ₀, ← valueL_apply, map_smul, Pi.smul_apply, smul_eq_mul] using hx
    rw [integral_congr_ae hsm, MeasureTheory.integral_const_mul,
      show ∫ x in Ioo a b, value uArch x = mArch from rfl, inv_mul_cancel₀ hmArch_ne]
  let Cφ : ℝ := 1 + Real.sqrt (b - a) * ‖value φ₀‖
  have hCφ : 0 < Cφ := by positivity
  let δ : ℝ := ε / ((b - a + 1) * Cφ)
  obtain ⟨_, hw₀_ball, ⟨w₀, hw₀, rfl⟩⟩ := (Metric.dense_iff.mp (w12ZeroSubmodule_dense_in_L2
    (mu := volume) (Omega := intervalOpen a b))) (deriv ψ) δ (div_pos hε (by positivity))
  rw [Metric.mem_ball, dist_eq_norm, valueL_apply] at hw₀_ball
  let c : ℂ := ∫ x in Ioo a b, value w₀ x; let w := w₀ - c • φ₀
  have hw_mem := (w12ZeroSubmodule volume (intervalOpen a b)).sub_mem hw₀
    ((w12ZeroSubmodule volume (intervalOpen a b)).smul_mem c hφ₀_mem)
  have hw_zeroMean : value w ∈ zeroMeanL2Submodule a b := by
    rw [mem_zeroMeanL2Submodule_iff]
    have hval : value w = value w₀ - c • value φ₀ := by
      simp only [w, ← valueL_apply, map_sub, map_smul]
    have hae : (fun x ↦ value w x) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ value w₀ x - c * value φ₀ x := by
      rw [hval]
      filter_upwards [Lp.coeFn_sub (value w₀) (c • value φ₀), Lp.coeFn_smul c (value φ₀)]
        with x hsub hsm; rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
    have hi1 : Integrable (fun x ↦ value w₀ x) (volume.restrict (Ioo a b)) :=
      (Lp.memLp (value w₀)).integrable one_le_two
    have hi2 : Integrable (fun x ↦ value φ₀ x) (volume.restrict (Ioo a b)) :=
      (Lp.memLp (value φ₀)).integrable one_le_two
    rw [integral_congr_ae hae, integral_sub hi1 (hi2.const_mul c), MeasureTheory.integral_const_mul,
      hφ₀_int, mul_one, show ∫ x in Ioo a b, value w₀ x = c from rfl, sub_self]
  let ψTilde := primitive a b (value w)
  have hψTilde_mem := primitive_mem_w12ZeroSubmodule hab hw_zeroMean
  have hc_norm : ‖c‖ ≤ Real.sqrt (b - a) * ‖value w₀ - deriv ψ‖ := by
    have hsub := integral_sub ((Lp.memLp (value w₀)).integrable one_le_two)
      ((Lp.memLp (deriv ψ)).integrable one_le_two)
    simp only [Opens.coe_mk] at hsub
    rw [(mem_zeroMeanL2Submodule_iff (deriv ψ)).1
      (deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule hψ), sub_zero] at hsub
    rw [show c = ∫ x in Ioo a b, (value w₀ - deriv ψ) x from
      hsub.symm.trans (integral_congr_ae (Lp.coeFn_sub (value w₀) (deriv ψ))).symm]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_norm_le_sqrt_mul_norm hab _)
  have hw_err : ‖value w - deriv ψ‖ < Cφ * δ := by
    rw [show value w - deriv ψ = (value w₀ - deriv ψ) - c • value φ₀ by
      simp only [w, ← valueL_apply, map_sub, map_smul]; abel]
    have h1 := (norm_sub_le (value w₀ - deriv ψ) (c • value φ₀)).trans (by rw [norm_smul])
    have h2 : Cφ * ‖value w₀ - deriv ψ‖ < Cφ * δ := mul_lt_mul_of_pos_left hw₀_ball hCφ
    have h3 : ‖value w₀ - deriv ψ‖ + ‖c‖ * ‖value φ₀‖ ≤ Cφ * ‖value w₀ - deriv ψ‖ := by
      simp only [Cφ]; nlinarith [norm_nonneg (value φ₀), Real.sqrt_nonneg (b - a)]
    linarith
  have hle := norm_le_add_one_mul_norm_deriv hab
    (norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule hab
      ((w12ZeroSubmodule volume (intervalOpen a b)).sub_mem hψTilde_mem hψ))
  rw [deriv_sub, deriv_primitive] at hle
  refine ⟨ψTilde, hψTilde_mem, ⟨w, hw_mem, (deriv_primitive a b (value w)).symm⟩, ?_⟩
  calc ‖ψTilde - ψ‖ ≤ (b - a + 1) * ‖value w - deriv ψ‖ := hle
    _ < (b - a + 1) * (Cφ * δ) := mul_lt_mul_of_pos_left hw_err (by positivity)
    _ = ε := by simp only [δ]; field_simp [(show b - a + 1 ≠ 0 by positivity), hCφ.ne']
end TauCeti.W12Complex
end CompactnessAndDensity
/-! ### 1D weak-to-strong `H²` regularity and Neumann boundary recovery -/
namespace TauCeti.W12Complex
section WeakToStrongH2
private lemma value_ofTestFunction_ae {a b : ℝ} (ψ : 𝓓(intervalOpen a b, ℝ)) :
    (value (W12Complex.mk (W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 ψ) 0) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] fun x ↦ (ψ x : ℂ) := by
  have h0 : W1p.value (0 : W1p volume (intervalOpen a b) 2) = 0 := map_zero _
  filter_upwards [value_apply_ae
      (W12Complex.mk (W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 ψ) 0),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := intervalOpen a b) (p := 2) ψ,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hv hψ hz
  rw [hv, re_mk, im_mk, hψ, h0, hz, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
private lemma deriv_ofTestFunction_ae {a b : ℝ} (ψ : 𝓓(intervalOpen a b, ℝ)) :
    (deriv (W12Complex.mk (W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 ψ) 0) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo a b)] fun x ↦ ((_root_.deriv (ψ : ℝ → ℝ) x : ℝ) : ℂ) := by
  have h0 : W1p.gradient (0 : W1p volume (intervalOpen a b) 2) = 0 := map_zero _
  filter_upwards [deriv_apply_ae
      (W12Complex.mk (W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 ψ) 0),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := intervalOpen a b) 2 ψ,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hd hψ hz
  rw [hd, re_mk, im_mk, W1p.gradient_ofTestFunctionₗ, hψ, gradient_eq_deriv',
    h0, hz, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
private lemma hasWeakLineDerivOn_clm_of_test {a b : ℝ} {w g : Lp ℂ 2 (volume.restrict (Ioo a b))}
    (T : ℂ →L[ℝ] ℝ) (hw : IntegrableOn (w : ℝ → ℂ) (Ioo a b) volume)
    (hg : IntegrableOn (g : ℝ → ℂ) (Ioo a b) volume)
    (hcomplex : ∀ ψ : 𝓓(intervalOpen a b, ℝ),
      ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • w x = -∫ x, (ψ : ℝ → ℝ) x • g x) :
    HasWeakLineDerivOn volume (intervalOpen a b) (fun x ↦ T (w x)) (fun x ↦ T (g x)) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    IntegrableOn.locallyIntegrableOn (T.integrable_comp hw),
    IntegrableOn.locallyIntegrableOn (T.integrable_comp hg), fun ψ ↦ ?_⟩
  have hψ := congrArg T (hcomplex ψ)
  have hL :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn (IntegrableOn.locallyIntegrableOn hw) ψ 1
  have hR := TestFunction.integrable_smul ψ (IntegrableOn.locallyIntegrableOn hg)
  rw [← T.integral_comp_comm hL, map_neg, ← T.integral_comp_comm hR] at hψ
  simpa only [Function.comp_def, map_smul] using hψ
/-- **1D weak-to-strong Sobolev regularity**: if `w, g ∈ L²(a, b; ℂ)` satisfy
`⟪w, deriv φ⟫_ℂ = -⟪g, value φ⟫_ℂ` for all `φ ∈ w12ZeroSubmodule volume (intervalOpen a b)`,
then `w` lies in `W^{1,2}(intervalOpen a b; ℂ)` with weak derivative `g`. -/
theorem exists_value_deriv_eq_of_forall_w12Zero_inner {a b : ℝ}
    {w g : Lp ℂ 2 (volume.restrict (Ioo a b))}
    (hweak : ∀ φ ∈ w12ZeroSubmodule volume (intervalOpen a b), ⟪w, deriv φ⟫_ℂ = -⟪g, value φ⟫_ℂ) :
    ∃ u : W12Complex volume (intervalOpen a b), value u = w ∧ deriv u = g := by
  have hw_int : IntegrableOn (w : ℝ → ℂ) (Ioo a b) volume := (Lp.memLp w).integrable one_le_two
  have hg_int : IntegrableOn (g : ℝ → ℂ) (Ioo a b) volume := (Lp.memLp g).integrable one_le_two
  have hcomplex : ∀ ψ : 𝓓(intervalOpen a b, ℝ),
      ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • w x = -∫ x, (ψ : ℝ → ℝ) x • g x := fun ψ ↦ by
    let φ : W12Complex volume (intervalOpen a b) :=
      W12Complex.mk (W1p.ofTestFunctionₗ volume (intervalOpen a b) 2 ψ) 0
    have hφ : φ ∈ w12ZeroSubmodule volume (intervalOpen a b) := (mem_w12ZeroSubmodule_iff _).mpr ⟨
      W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ, (w1p0Submodule volume (intervalOpen a b) 2).zero_mem⟩
    have hid := congrArg (starRingEnd ℂ) (hweak φ hφ)
    rw [map_neg, lp_complex_inner_eq, lp_complex_inner_eq, ← integral_conj, ← integral_conj] at hid
    have hL_ae : (fun x ↦ starRingEnd ℂ (starRingEnd ℂ (w x) * deriv φ x)) =ᵐ[
        volume.restrict (Ioo a b)] fun x ↦ lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • w x := by
      filter_upwards [deriv_ofTestFunction_ae ψ] with x hx
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hx, Complex.conj_ofReal,
        ((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
      simp [fderiv_eq_smul_deriv, Complex.real_smul, mul_comm]
    have hR_ae : (fun x ↦ starRingEnd ℂ (starRingEnd ℂ (g x) * value φ x)) =ᵐ[
        volume.restrict (Ioo a b)] fun x ↦ (ψ : ℝ → ℝ) x • g x := by
      filter_upwards [value_ofTestFunction_ae ψ] with x hx
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hx, Complex.conj_ofReal]
      simp [Complex.real_smul, mul_comm]
    have hsL := setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := intervalOpen a b) (w := (w : ℝ → ℂ)) ψ 1
    have hsR := setIntegral_smul_eq_integral_smul
      (μ := volume) (Ω := intervalOpen a b) (w := (g : ℝ → ℂ)) ψ
    simp only [Opens.coe_mk] at hsL hsR
    rwa [integral_congr_ae hL_ae, integral_congr_ae hR_ae, hsL, hsR] at hid
  let w' : Lp ℂ 2 (volume.restrict (intervalOpen a b : Set ℝ)) := w
  let g' : Lp ℂ 2 (volume.restrict (intervalOpen a b : Set ℝ)) := g
  exact ⟨ofWeak (Omega := intervalOpen a b) w' g'
    (hasWeakLineDerivOn_clm_of_test Complex.reCLM hw_int hg_int hcomplex)
    (hasWeakLineDerivOn_clm_of_test Complex.imCLM hw_int hg_int hcomplex),
    value_ofWeak _ _ _ _, deriv_ofWeak _ _ _ _⟩
/-- **1D weak-to-strong Neumann `H²` regularity and boundary recovery**:
if `u ∈ W^{1,2}(intervalOpen a b; ℂ)` and `f ∈ L²(a, b; ℂ)` satisfy
`⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ` for all `φ ∈ W^{1,2}(intervalOpen a b; ℂ)`,
then `deriv u` lies in `W^{1,2}_0(intervalOpen a b; ℂ)` with `deriv w = -f`. -/
theorem exists_mem_w12Zero_value_deriv_eq_of_weak_neumann {a b : ℝ} (hab : a < b)
    (u : W12Complex volume (intervalOpen a b)) (f : Lp ℂ 2 (volume.restrict (Ioo a b)))
    (hweak : ∀ φ : W12Complex volume (intervalOpen a b), ⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen a b), value w = deriv u ∧ deriv w = -f := by
  obtain ⟨w, hw_val, hw_der⟩ := exists_value_deriv_eq_of_forall_w12Zero_inner
    (w := deriv u) (g := -f) fun φ _ ↦ by rw [inner_neg_left, neg_neg, hweak φ]
  refine ⟨w, ?_, hw_val, hw_der⟩
  rw [mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero hab]
  have hbdry : ∀ φ : W12Complex volume (intervalOpen a b),
      starRingEnd ℂ (intervalOpenRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩) *
          intervalOpenRepresentativeL hab φ ⟨b, right_mem_Icc.2 hab.le⟩ -
        starRingEnd ℂ (intervalOpenRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩) *
          intervalOpenRepresentativeL hab φ ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := fun φ ↦ by
    rw [← inner_deriv_value_add_inner_value_deriv hab w φ, hw_der, hw_val, inner_neg_left,
      hweak φ, neg_add_cancel]
  have hL := hbdry (ofContDiffOn (a := a) (b := b) (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ 1 fun s : ℝ ↦ (b - s) / (b - a) by fun_prop)).contDiffOn)
  have hR := hbdry (ofContDiffOn (a := a) (b := b) (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ 1 fun s : ℝ ↦ (s - a) / (b - a) by fun_prop)).contDiffOn)
  rw [intervalRepresentativeL_ofContDiffOn hab _ ⟨a, left_mem_Icc.2 hab.le⟩,
    intervalRepresentativeL_ofContDiffOn hab _ ⟨b, right_mem_Icc.2 hab.le⟩] at hL hR
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, sub_self, zero_div, Complex.ofReal_zero,
    mul_zero, zero_sub, sub_zero, div_self (sub_ne_zero.2 hab.ne'), Complex.ofReal_one,
    mul_one, neg_eq_zero] at hL hR
  rw [intervalOpenTraceL_apply,
    show intervalOpenRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩ = 0 by
      simpa using congrArg (starRingEnd ℂ) hL,
    show intervalOpenRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩ = 0 by
      simpa using congrArg (starRingEnd ℂ) hR]; rfl
/-- **Zero-mean Neumann `H²` regularity and boundary recovery**: if `f ∈ zeroMeanL2Submodule a b`
and `⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ` for all `φ ∈ zeroMeanW12Submodule a b`, then
`deriv u` lies in `w12ZeroSubmodule volume (intervalOpen a b)` with `deriv w = -f`. -/
theorem exists_mem_w12Zero_value_deriv_eq_of_weak_zeroMean {a b : ℝ} (hab : a < b)
    (u : W12Complex volume (intervalOpen a b))
    {f : Lp ℂ 2 (volume.restrict (Ioo a b))} (hf : f ∈ zeroMeanL2Submodule a b)
    (hweak : ∀ φ ∈ zeroMeanW12Submodule a b, ⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ) :
    ∃ w ∈ w12ZeroSubmodule volume (intervalOpen a b), value w = deriv u ∧ deriv w = -f := by
  refine exists_mem_w12Zero_value_deriv_eq_of_weak_neumann hab u f fun φ ↦ ?_
  let m : ℂ := ((b - a)⁻¹ : ℂ) * ∫ x in Ioo a b, value φ x; let φ₀ := φ - const m
  have hd : deriv φ₀ = deriv φ := by simp [φ₀]
  have hm_orth : ⟪f, value (const m : W12Complex volume (intervalOpen a b))⟫_ℂ = 0 := by
    rw [lp_complex_inner_eq]
    have hvc : value (const m : W12Complex volume (intervalOpen a b)) =
        Lp.const 2 (volume.restrict (Ioo a b)) m := by rw [value_const]; rfl
    have hae : (fun x ↦ starRingEnd ℂ (f x) *
        value (const m : W12Complex volume (intervalOpen a b)) x) =ᵐ[
        volume.restrict (Ioo a b)] fun x ↦ m * starRingEnd ℂ (f x) := by
      rw [hvc]; filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) m] with x hx
      rw [hx, Function.const_apply, mul_comm]
    have hconj := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).integral_comp_comm
      (μ := volume.restrict (Ioo a b)) (f : ℝ → ℂ)
    simp only [Complex.conjCLE_apply] at hconj
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, hconj,
      (mem_zeroMeanL2Submodule_iff f).1 hf, map_zero, mul_zero]
  have hfv : ⟪f, value φ₀⟫_ℂ = ⟪f, value φ⟫_ℂ := by
    rw [show value φ₀ = value φ - value (const m : W12Complex volume (intervalOpen a b)) by
        simp only [φ₀, ← valueL_apply, map_sub], inner_sub_right, hm_orth, sub_zero]
  rw [← hd, hweak φ₀ (sub_mean_mem_zeroMeanW12Submodule hab φ), hfv]
/-- **1D weak-to-strong Dirichlet `H²` regularity**: if `u ∈ W^{1,2}(intervalOpen a b; ℂ)` and
`f ∈ L²(a, b; ℂ)` satisfy `⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ` for all
`φ ∈ w12ZeroSubmodule volume (intervalOpen a b)`, then `deriv u` lies in
`W^{1,2}(intervalOpen a b; ℂ)` with `deriv w = -f`. -/
theorem exists_value_deriv_eq_of_weak_dirichlet {a b : ℝ}
    (u : W12Complex volume (intervalOpen a b)) (f : Lp ℂ 2 (volume.restrict (Ioo a b)))
    (hweak : ∀ φ ∈ w12ZeroSubmodule volume (intervalOpen a b),
      ⟪deriv u, deriv φ⟫_ℂ = ⟪f, value φ⟫_ℂ) :
    ∃ w : W12Complex volume (intervalOpen a b), value w = deriv u ∧ deriv w = -f :=
  exists_value_deriv_eq_of_forall_w12Zero_inner fun φ hφ ↦ by
    rw [inner_neg_left, neg_neg, hweak φ hφ]
end WeakToStrongH2
/-! ### Nontrivial positive and sharpness witnesses on `(0, 1)` -/
section Witnesses
private lemma sinPi_hasDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (Real.pi * t) : ℂ))
      ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) x := by
  have hR : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.pi * Real.cos (Real.pi * x)) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hR
/-- Existence of the first Dirichlet mode `x ↦ sin (π x)` in `W^{1,2}(intervalOpen 0 1; ℂ)`. -/
theorem exists_sinPiUnit :
    ∃ u : W12Complex volume (intervalOpen 0 1),
      value u =ᵐ[volume.restrict (Ioo 0 1)] (fun x ↦ (Real.sin (Real.pi * x) : ℂ)) ∧
      deriv u =ᵐ[volume.restrict (Ioo 0 1)]
        (fun x ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ)) := by
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (Real.sin (Real.pi * x) : ℂ)) (Icc 0 1) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (by fun_prop))).contDiffOn
  exact ⟨ofContDiffOn hcd, value_ofContDiffOn_ae hcd,
    (deriv_ofContDiffOn_ae hcd).mono fun x hx ↦ by rw [hx, (sinPi_hasDeriv x).deriv]⟩
/-- Existence of the first zero-mean Neumann mode `x ↦ cos (π x)` in
`W^{1,2}(intervalOpen 0 1; ℂ)`. -/
theorem exists_cosPiUnit :
    ∃ u : W12Complex volume (intervalOpen 0 1),
      value u =ᵐ[volume.restrict (Ioo 0 1)] (fun x ↦ (Real.cos (Real.pi * x) : ℂ)) ∧
      deriv u =ᵐ[volume.restrict (Ioo 0 1)]
        (fun x ↦ ((-(Real.pi * Real.sin (Real.pi * x)) : ℝ) : ℂ)) := by
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)) (Icc 0 1) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (by fun_prop))).contDiffOn
  refine ⟨ofContDiffOn hcd, value_ofContDiffOn_ae hcd,
    (deriv_ofContDiffOn_ae hcd).mono fun x hx ↦ ?_⟩
  have hR : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
      (-(Real.pi * Real.sin (Real.pi * x))) x :=
    ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring)
  have hC : HasDerivAt (fun t : ℝ ↦ (Real.cos (Real.pi * t) : ℂ))
      ((-(Real.pi * Real.sin (Real.pi * x)) : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hR
  rw [hx, hC.deriv]
/-- First Dirichlet mode `x ↦ sin (π x)` on `(0, 1)` in `W^{1,2}(intervalOpen 0 1; ℂ)`. -/
def sinPiUnit : W12Complex volume (intervalOpen 0 1) := exists_sinPiUnit.choose
/-- First nontrivial zero-mean Neumann mode `x ↦ cos (π x)` on `(0, 1)` in
`W^{1,2}(intervalOpen 0 1; ℂ)`. -/
def cosPiUnit : W12Complex volume (intervalOpen 0 1) := exists_cosPiUnit.choose
/-- Almost-everywhere value formula for `sinPiUnit`. -/
theorem value_sinPiUnit_ae :
    value sinPiUnit =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ (Real.sin (Real.pi * x) : ℂ) :=
  exists_sinPiUnit.choose_spec.1
/-- Almost-everywhere derivative formula for `sinPiUnit`. -/
theorem deriv_sinPiUnit_ae :
    deriv sinPiUnit =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) := exists_sinPiUnit.choose_spec.2
/-- Almost-everywhere value formula for `cosPiUnit`. -/
theorem value_cosPiUnit_ae :
    value cosPiUnit =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ (Real.cos (Real.pi * x) : ℂ) :=
  exists_cosPiUnit.choose_spec.1
/-- Almost-everywhere derivative formula for `cosPiUnit`. -/
theorem deriv_cosPiUnit_ae :
    deriv cosPiUnit =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ ((-(Real.pi * Real.sin (Real.pi * x)) : ℝ) : ℂ) := exists_cosPiUnit.choose_spec.2
private lemma value_ne_zero_of_ae_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Ioo 0 1))
    {u : W12Complex volume (intervalOpen 0 1)}
    (hu : value u =ᵐ[volume.restrict (Ioo 0 1)] f) {x : ℝ} (hx : x ∈ Ioo 0 1) (hfx : f x ≠ 0) :
    value u ≠ 0 := fun h0 ↦ hfx <|
  Measure.eqOn_open_of_ae_eq (hu.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 1))))
    isOpen_Ioo hf continuousOn_const hx
/-- `sinPiUnit` vanishes on `{0, 1}` and hence belongs to `w12ZeroSubmodule`. -/
theorem sinPiUnit_mem_w12ZeroSubmodule :
    sinPiUnit ∈ w12ZeroSubmodule volume (intervalOpen 0 1) := by
  rw [mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero zero_lt_one, intervalOpenTraceL_apply]
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.sin (Real.pi * x) : ℂ)) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.sin (Real.pi * x) : ℂ)).continuousOn
  rw [intervalRepresentativeL_eq_of_ae_on zero_lt_one hcont value_sinPiUnit_ae _,
    intervalRepresentativeL_eq_of_ae_on zero_lt_one hcont value_sinPiUnit_ae _]; simp
/-- `sinPiUnit` is nonzero in `L²(0, 1; ℂ)`. -/
theorem value_sinPiUnit_ne_zero : value sinPiUnit ≠ 0 :=
  value_ne_zero_of_ae_continuousOn
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.sin (Real.pi * x) : ℂ)).continuousOn
    value_sinPiUnit_ae (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by
      intro h; have h1 := congrArg Complex.re h
      rw [Complex.ofReal_re, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
        Real.sin_pi_div_two] at h1; norm_num at h1)
/-- `sinPiUnit` does not have zero mean on `(0, 1)`. -/
theorem sinPiUnit_not_mem_zeroMeanW12Submodule : sinPiUnit ∉ zeroMeanW12Submodule 0 1 := by
  intro hmem; rw [mem_zeroMeanW12Submodule_iff] at hmem
  have hae : (fun x ↦ (value sinPiUnit x).re) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ Real.sin (Real.pi * x) := by
    filter_upwards [value_sinPiUnit_ae] with x hx; rw [hx, Complex.ofReal_re]
  have hcomp :=
    Complex.reCLM.integral_comp_comm ((Lp.memLp (value sinPiUnit)).integrable one_le_two)
  simp only [Opens.coe_mk, Complex.reCLM_apply] at hcomp; rw [hmem, Complex.zero_re] at hcomp
  have hre_zero : ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (MeasureTheory.integral_congr_ae hae).symm.trans hcomp
  have hpos : 0 < ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) :=
    intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
      (fun x hx ↦ Real.sin_nonneg_of_mem_Icc
        ⟨mul_nonneg Real.pi_pos.le hx.1.le, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num⟩
  linarith
/-- `cosPiUnit` has zero mean on `(0, 1)` and hence belongs to `zeroMeanW12Submodule`. -/
theorem cosPiUnit_mem_zeroMeanW12Submodule : cosPiUnit ∈ zeroMeanW12Submodule 0 1 := by
  rw [mem_zeroMeanW12Submodule_iff, MeasureTheory.integral_congr_ae value_cosPiUnit_ae,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ((Real.sin (Real.pi * t) / Real.pi : ℝ) : ℂ))
        (Real.cos (Real.pi * x) : ℂ) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi)
        (Real.cos (Real.pi * x)) x :=
      (((Real.hasDerivAt_sin (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul Real.pi)).div_const Real.pi).congr_deriv
        (by field_simp [Real.pi_ne_zero])
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)) (uIcc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; simp
/-- `cosPiUnit` is nonzero in `L²(0, 1; ℂ)`. -/
theorem value_cosPiUnit_ne_zero : value cosPiUnit ≠ 0 :=
  value_ne_zero_of_ae_continuousOn
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)).continuousOn
    value_cosPiUnit_ae (show (1 / 3 : ℝ) ∈ Ioo 0 1 by norm_num) (by
      intro h; have h1 := congrArg Complex.re h
      rw [Complex.ofReal_re, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
        Real.cos_pi_div_three] at h1; norm_num at h1)
/-- `cosPiUnit` does not vanish at the endpoints `{0, 1}` and hence leaves `w12ZeroSubmodule`. -/
theorem cosPiUnit_not_mem_w12ZeroSubmodule :
    cosPiUnit ∉ w12ZeroSubmodule volume (intervalOpen 0 1) := by
  intro hmem
  have h1 := congrArg Prod.fst
    ((mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero zero_lt_one _).1 hmem)
  rw [intervalOpenTraceL_apply] at h1
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos (Real.pi * x) : ℂ)).continuousOn
  rw [intervalRepresentativeL_eq_of_ae_on zero_lt_one hcont value_cosPiUnit_ae _] at h1; simp at h1
/-- Sharpness witness: constant `1` does not belong to `w12ZeroSubmodule`, showing boundary
vanishing is required in `norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule`. -/
theorem const_one_not_mem_w12ZeroSubmodule :
    (const (1 : ℂ) : W12Complex volume (intervalOpen 0 1)) ∉
      w12ZeroSubmodule volume (intervalOpen 0 1) := by
  intro hmem
  rw [mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero zero_lt_one, intervalTraceL_const] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)
/-- Sharpness witness: constant `1` does not belong to `zeroMeanW12Submodule`, showing the
zero-mean condition is required in `norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule`. -/
theorem const_one_not_mem_zeroMeanW12Submodule :
    (const (1 : ℂ) : W12Complex volume (intervalOpen 0 1)) ∉ zeroMeanW12Submodule 0 1 := by
  intro hmem; rw [mem_zeroMeanW12Submodule_iff, value_const] at hmem
  simp only [Opens.coe_mk] at hmem
  rw [integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℂ))] at hmem
  simp only [Function.const_apply, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    at hmem
  simp at hmem
end Witnesses
end TauCeti.W12Complex
end
