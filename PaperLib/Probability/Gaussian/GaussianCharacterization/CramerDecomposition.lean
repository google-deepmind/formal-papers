module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Analysis.Complex.HadamardOrderTwo
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Moments.Basic

/-!
# The Lévy–Cramér Gaussian Decomposition Theorem

This module proves **Lévy–Cramér's Gaussian decomposition theorem** under standard Lean axioms
across the real line `ℝ`, general topological and separable Banach/Hilbert spaces,
finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`, and finite product coordinate spaces
`ι → ℝ` (`Fin n → ℝ`), together with complex moment-generating function rigidity, multivariate
characteristic-function equivalences, and non-vacuity and sharpness witnesses.

## Mathematical overview

1. **Exponential moments and centered sub-Gaussianity of convolution factors**:
   Whenever a convolution `μ₁ ∗ μ₂` of nonzero `SFinite` Borel measures on `ℝ` integrates
   `z ↦ exp (t * z)`, both `μ₁` and `μ₂` integrate `x ↦ exp (t * x)`. For probability measures
   with `μ₁ ∗ μ₂ = gaussianReal m v`, both factors have `integrableExpSet id μᵢ = Set.univ`,
   satisfy `μ₁[id] + μ₂[id] = m`, and have centered `v`-sub-Gaussian moment-generating functions
   `HasSubgaussianMGF (fun x ↦ x - μᵢ[id]) v μᵢ`.
2. **Entire complex moment-generating function and order-two exponential rigidity**:
   Under `μ₁ ∗ μ₂ = gaussianReal m v`, `complexMGF id μ₁` and `complexMGF id μ₂` are zero-free
   entire functions of growth order at most `2` (`TauCeti.OrderLE · 2`) multiplying to
   `z ↦ cexp (z * m + v * z ^ 2 / 2)`. Any probability measure `μ` on `ℝ` whose `complexMGF id μ`
   is entire, zero-free, and of order at most `2` has quadratic log-MGF with nonnegative leading
   coefficient (by symmetric product integration of `exp (x - y) + exp (y - x) ≥ 2`) and hence
   equals `gaussianReal m₀ v₀`.
3. **One-dimensional, Banach-space, Euclidean, and product-space Lévy–Cramér theorems**:
   On `ℝ`, `μ₁ ∗ μ₂ = gaussianReal m v` implies `μ₁ = gaussianReal m₁ v₁` and
   `μ₂ = gaussianReal m₂ v₂` with `m₁ + m₂ = m` and `v₁ + v₂ = v`. Pushing forward along continuous
   linear functionals `L : StrongDual ℝ E` lifts Lévy–Cramér to any topological real vector space
   with `[OpensMeasurableSpace E] [MeasurableAdd₂ E]`, yielding bidirectional equivalences for
   convolutions and independent sums (`HasGaussianLaw`) on second-countable Borel real normed
   spaces, `EuclideanSpace ℝ ι`, and `ι → ℝ`.
4. **Sharpness theorems**:
   Failure of summand Gaussianity without independence (`X = id · 1_{[-1,1]}` and
   `Y = id · 1_{[-1,1]ᶜ}` under `gaussianReal 0 1`), and failure without Gaussianity of the sum
   (symmetric Rademacher convolution).

## Main definitions

No new typeclasses or data structures are introduced; this module establishes Gaussian
decomposition and characterization theorems on `Mathlib` probability measures.

## Main results

* **Exponential moments & sub-Gaussianity of convolution factors**:
  `PaperLib.ProbabilityTheory.integrable_exp_mul_of_conv`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_of_conv_left`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_of_conv_right`,
  `PaperLib.ProbabilityTheory.integrableExpSet_id_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_id_add_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_integral_ge_le_of_conv_eq_gaussianReal`.
* **Entire complex MGF & order-two Gaussian rigidity**:
  `PaperLib.ProbabilityTheory.differentiable_complexMGF_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.orderLE_complexMGF_two_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.complexMGF_mul_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.complexMGF_ne_zero_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero`,
  `PaperLib.ProbabilityTheory.isGaussian_of_complexMGF_orderLE_two_ne_zero`.
* **One-dimensional Lévy–Cramér theorem**:
  `PaperLib.ProbabilityTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal`,
  `PaperLib.ProbabilityTheory.isGaussian_and_isGaussian_of_conv_real`,
  `PaperLib.ProbabilityTheory.isGaussian_conv_iff_real`.
* **Topological, Banach, Hilbert, Euclidean, and `ι → ℝ` Lévy–Cramér theorems**:
  `PaperLib.ProbabilityTheory.isGaussian_and_isGaussian_of_conv`,
  `PaperLib.ProbabilityTheory.IsGaussian.of_conv_left`,
  `PaperLib.ProbabilityTheory.IsGaussian.of_conv_right`,
  `PaperLib.ProbabilityTheory.isGaussian_conv_iff`,
  `PaperLib.ProbabilityTheory.IndepFun.hasGaussianLaw_of_add`,
  `PaperLib.ProbabilityTheory.IndepFun.hasGaussianLaw_of_fun_add`,
  `PaperLib.ProbabilityTheory.IndepFun.hasGaussianLaw_left_of_add`,
  `PaperLib.ProbabilityTheory.IndepFun.hasGaussianLaw_right_of_add`,
  `PaperLib.ProbabilityTheory.IndepFun.hasGaussianLaw_add_iff`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasGaussianLaw_of_finset_sum`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasGaussianLaw_of_sum`,
  `PaperLib.ProbabilityTheory.IsGaussian.eq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.isGaussian_iff_exists_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.exists_eq_multivariateGaussian_of_conv_eq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.isGaussian_pi_iff_map_toLp`,
  `PaperLib.ProbabilityTheory.isGaussian_pi_iff_dotProduct_charFun`,
  `PaperLib.ProbabilityTheory.isGaussian_pi_iff_fourier_dotProduct`.
* **Sharpness theorems**:
  `PaperLib.ProbabilityTheory.exists_add_hasGaussianLaw_not_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.exists_nonGaussian_conv_not_isGaussian`.

## References

* H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*,
  Math. Z. 41 (1936), 405–414 (`DOI:10.1007/bf01180430`).
* N. G. Ushakov, *Selected Topics in Characteristic Functions*, De Gruyter (1999),
  `DOI:10.1515/9783110935981`.
* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Springer (1995),
  `DOI:10.1007/978-1-4612-2560-7`.
* Gennadiy Feldman, *On a characterization of shifts of Haar distributions on compact open
  subgroups of a compact Abelian group*, arXiv:2304.00417 (2023) (source licensed under CC0
  1.0).
-/

public section

open Complex Filter MeasureTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Exponential Moments and Centered Sub-Gaussianity of Convolution Factors -/

section ConvolutionExpMoments

private lemma conv_ne_zero {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {μ₁ μ₂ : Measure M} [SFinite μ₂] [NeZero μ₁] [NeZero μ₂] :
    μ₁ ∗ μ₂ ≠ 0 := by
  rw [ne_eq, ← Measure.measure_univ_eq_zero, Measure.conv,
    Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ,
    Measure.prod_prod]
  exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ₁))
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ₂))

/-- If the convolution `μ₁ ∗ μ₂` of two nonzero `SFinite` Borel measures on `ℝ` integrates
`z ↦ Real.exp (t * z)` at rate `t : ℝ`, then both `μ₁` and `μ₂` integrate `x ↦ Real.exp (t * x)`. -/
theorem integrable_exp_mul_of_conv {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [NeZero μ₁] [NeZero μ₂] {t : ℝ}
    (h : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (μ₁ ∗ μ₂)) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ₁ ∧
      Integrable (fun y : ℝ ↦ Real.exp (t * y)) μ₂ := by
  have hpos : 0 < mgf id (μ₁ ∗ μ₂) t := mgf_pos' conv_ne_zero h
  rw [TauCeti.mgf_id_conv, Pi.mul_apply] at hpos
  have hpos₁ : 0 < mgf id μ₁ t := by
    by_contra hle
    have h0 : mgf id μ₁ t = 0 := le_antisymm (not_lt.mp hle) mgf_nonneg
    simp [h0] at hpos
  have hpos₂ : 0 < mgf id μ₂ t := by
    by_contra hle
    have h0 : mgf id μ₂ t = 0 := le_antisymm (not_lt.mp hle) mgf_nonneg
    simp [h0] at hpos
  exact ⟨mgf_pos_iff.mp hpos₁, mgf_pos_iff.mp hpos₂⟩

/-- Left-factor projection of `integrable_exp_mul_of_conv`. -/
theorem integrable_exp_mul_of_conv_left {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [NeZero μ₁] [NeZero μ₂] {t : ℝ}
    (h : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (μ₁ ∗ μ₂)) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ₁ :=
  (integrable_exp_mul_of_conv h).1

/-- Right-factor projection of `integrable_exp_mul_of_conv`. -/
theorem integrable_exp_mul_of_conv_right {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [NeZero μ₁] [NeZero μ₂] {t : ℝ}
    (h : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (μ₁ ∗ μ₂)) :
    Integrable (fun y : ℝ ↦ Real.exp (t * y)) μ₂ :=
  (integrable_exp_mul_of_conv h).2

/-- Every probability convolution factor of `gaussianReal m v` has exponential-integrability domain
equal to `Set.univ`. -/
theorem integrableExpSet_id_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    integrableExpSet id μ₁ = Set.univ ∧ integrableExpSet id μ₂ = Set.univ := by
  have hall (t : ℝ) :
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ₁ ∧
        Integrable (fun y : ℝ ↦ Real.exp (t * y)) μ₂ :=
    integrable_exp_mul_of_conv (hconv ▸ integrable_exp_mul_gaussianReal (μ := m) (v := v) t)
  exact ⟨Set.eq_univ_iff_forall.mpr fun t ↦ (hall t).1,
    Set.eq_univ_iff_forall.mpr fun t ↦ (hall t).2⟩

private lemma integrable_id_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    Integrable (id : ℝ → ℝ) μ₁ ∧ Integrable (id : ℝ → ℝ) μ₂ := by
  obtain ⟨hset₁, hset₂⟩ := integrableExpSet_id_of_conv_eq_gaussianReal hconv
  exact ⟨memLp_one_iff_integrable.mp
      (memLp_of_mem_interior_integrableExpSet (by simp [hset₁]) 1),
    memLp_one_iff_integrable.mp
      (memLp_of_mem_interior_integrableExpSet (by simp [hset₂]) 1)⟩

/-- If `μ₁` and `μ₂` are probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then their
expectations sum to `m`. -/
theorem integral_id_add_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    ∫ x, x ∂μ₁ + ∫ y, y ∂μ₂ = m := by
  obtain ⟨hset₁, hset₂⟩ := integrableExpSet_id_of_conv_eq_gaussianReal hconv
  have h0₁ : (0 : ℝ) ∈ interior (integrableExpSet id μ₁) := by simp [hset₁]
  have h0₂ : (0 : ℝ) ∈ interior (integrableExpSet id μ₂) := by simp [hset₂]
  have hd₁ : HasDerivAt (mgf id μ₁) (∫ x, x ∂μ₁) 0 := by simpa using hasDerivAt_mgf h0₁
  have hd₂ : HasDerivAt (mgf id μ₂) (∫ y, y ∂μ₂) 0 := by simpa using hasDerivAt_mgf h0₂
  have hd_mul : HasDerivAt (fun t : ℝ ↦ mgf id μ₁ t * mgf id μ₂ t)
      ((∫ x, x ∂μ₁) * mgf id μ₂ 0 + mgf id μ₁ 0 * ∫ y, y ∂μ₂) 0 := hd₁.mul hd₂
  have hfun : (fun t : ℝ ↦ mgf id μ₁ t * mgf id μ₂ t) = mgf id (gaussianReal m v) := by
    rw [← hconv, TauCeti.mgf_id_conv]; rfl
  have hd_gauss : deriv (mgf id (gaussianReal m v)) 0 = m := by
    rw [deriv_mgf_zero (by simp)]
    simpa only [id_eq] using integral_id_gaussianReal (μ := m) (v := v)
  have heq := hd_mul.deriv
  rw [hfun, hd_gauss, mgf_zero, mgf_zero, mul_one, one_mul] at heq
  exact heq.symm

/-- **Centered sub-Gaussianity of Gaussian convolution factors**: if `μ₁` and `μ₂` are probability
measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then `x ↦ x - μ₁[id]` has a `v`-sub-Gaussian
moment-generating function under `μ₁`. -/
theorem hasSubgaussianMGF_sub_integral_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ u, u ∂μ₁) v μ₁ := by
  obtain ⟨hset₁, hset₂⟩ := integrableExpSet_id_of_conv_eq_gaussianReal hconv
  obtain ⟨_, hint₂⟩ := integrable_id_of_conv_eq_gaussianReal hconv
  have hmean := integral_id_add_of_conv_eq_gaussianReal hconv
  set m₁ : ℝ := ∫ u, u ∂μ₁
  set m₂ : ℝ := ∫ y, y ∂μ₂
  have hexp₁ (t : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ₁ := by
    have : t ∈ integrableExpSet id μ₁ := by simp [hset₁]
    exact this
  have hexp₂ (t : ℝ) : Integrable (fun y : ℝ ↦ Real.exp (t * y)) μ₂ := by
    have : t ∈ integrableExpSet id μ₂ := by simp [hset₂]
    exact this
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have heq : (fun x : ℝ ↦ Real.exp (t * (x - m₁))) =
        fun x : ℝ ↦ Real.exp (-t * m₁) * Real.exp (t * x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hexp₁ t).const_mul _
  · have hjensen : Real.exp (t * m₂) ≤ mgf id μ₂ t := by
      have hlin : ∫ y, t * y ∂μ₂ = t * m₂ := integral_const_mul t _
      rw [← hlin, mgf]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (by simp) (hint₂.const_mul t) (hexp₂ t)
    have hprod : mgf id μ₁ t * mgf id μ₂ t = Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := by
      calc mgf id μ₁ t * mgf id μ₂ t = mgf id (μ₁ ∗ μ₂) t := by rw [TauCeti.mgf_id_conv]; rfl
        _ = mgf id (gaussianReal m v) t := by rw [hconv]
        _ = Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := by rw [mgf_id_gaussianReal]
    have hmgf_le : mgf id μ₁ t ≤ Real.exp (m₁ * t + (v : ℝ) * t ^ 2 / 2) := by
      have hmul_le : mgf id μ₁ t * Real.exp (t * m₂) ≤
          Real.exp (m₁ * t + (v : ℝ) * t ^ 2 / 2) * Real.exp (t * m₂) := by
        calc mgf id μ₁ t * Real.exp (t * m₂)
            ≤ mgf id μ₁ t * mgf id μ₂ t := mul_le_mul_of_nonneg_left hjensen mgf_nonneg
          _ = Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := hprod
          _ = Real.exp (m₁ * t + (v : ℝ) * t ^ 2 / 2) * Real.exp (t * m₂) := by
              rw [← Real.exp_add, ← hmean]; congr 1; ring
      exact le_of_mul_le_mul_right hmul_le (Real.exp_pos _)
    have hshift : mgf (fun x : ℝ ↦ x - m₁) μ₁ t = mgf id μ₁ t * Real.exp (-(m₁ * t)) := by
      simpa [sub_eq_add_neg, mul_comm] using mgf_add_const (X := id) (μ := μ₁) (t := t) (-m₁)
    rw [hshift]
    calc mgf id μ₁ t * Real.exp (-(m₁ * t))
        ≤ Real.exp (m₁ * t + (v : ℝ) * t ^ 2 / 2) * Real.exp (-(m₁ * t)) :=
          mul_le_mul_of_nonneg_right hmgf_le (Real.exp_pos _).le
      _ = Real.exp ((v : ℝ) * t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **Two-sided Chernoff tail bound for Gaussian convolution factors**: when `0 < v` and `0 ≤ r`,
any probability convolution factor `μ₁` of `gaussianReal m v` satisfies
`μ₁.real {x | r ≤ |x - μ₁[id]|} ≤ 2 * exp (-r ^ 2 / (2 * v))`. -/
theorem measureReal_abs_sub_integral_ge_le_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) (hv : 0 < v) {r : ℝ} (hr : 0 ≤ r) :
    μ₁.real {x : ℝ | r ≤ |x - ∫ u, u ∂μ₁|} ≤ 2 * Real.exp (-r ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := hv
  have hsub := hasSubgaussianMGF_sub_integral_of_conv_eq_gaussianReal hconv
  set Y : ℝ → ℝ := fun x ↦ x - ∫ u, u ∂μ₁
  have hchernoff : ∀ {Z : ℝ → ℝ}, HasSubgaussianMGF Z v μ₁ →
      μ₁.real {x : ℝ | r ≤ Z x} ≤ Real.exp (-r ^ 2 / (2 * (v : ℝ))) := by
    intro Z hZ
    let lam : ℝ := r / (v : ℝ)
    have hlam : 0 ≤ lam := div_nonneg hr hv_pos.le
    have hmarkov : Real.exp (lam * r) * μ₁.real {x | r ≤ Z x} ≤ mgf Z μ₁ lam := by
      have hle : Real.exp (lam * r) * μ₁.real {x | Real.exp (lam * r) ≤ Real.exp (lam * Z x)} ≤
          ∫ x, Real.exp (lam * Z x) ∂μ₁ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
          (hZ.integrable_exp_mul lam) (Real.exp (lam * r))
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le) hle
      intro x hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam)
    have h1 : Real.exp (lam * r) * μ₁.real {x | r ≤ Z x} ≤
        Real.exp ((v : ℝ) * lam ^ 2 / 2) :=
      hmarkov.trans (hZ.mgf_le lam)
    have h2 : μ₁.real {x | r ≤ Z x} ≤
        Real.exp ((v : ℝ) * lam ^ 2 / 2) * Real.exp (-(lam * r)) := by
      calc μ₁.real {x | r ≤ Z x}
          = Real.exp (lam * r) * μ₁.real {x | r ≤ Z x} * Real.exp (-(lam * r)) := by
              rw [mul_assoc, mul_comm (μ₁.real _), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, one_mul]
        _ ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2) * Real.exp (-(lam * r)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    refine h2.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp only [lam]
    field_simp [hv_pos.ne']
    ring
  have hunion : {x : ℝ | r ≤ |Y x|} = {x : ℝ | r ≤ Y x} ∪ {x : ℝ | r ≤ (-Y) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, le_abs, le_neg]
  rw [hunion]
  calc μ₁.real ({x : ℝ | r ≤ Y x} ∪ {x : ℝ | r ≤ (-Y) x})
      ≤ μ₁.real {x : ℝ | r ≤ Y x} + μ₁.real {x : ℝ | r ≤ (-Y) x} := measureReal_union_le _ _
    _ ≤ Real.exp (-r ^ 2 / (2 * (v : ℝ))) + Real.exp (-r ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hchernoff hsub) (hchernoff hsub.neg)
    _ = 2 * Real.exp (-r ^ 2 / (2 * (v : ℝ))) := by ring

end ConvolutionExpMoments

/-! ### 2. Entire Complex MGF and Order-Two Exponential Rigidity -/

section ComplexMGFRigidity

/-- If `μ₁` and `μ₂` are probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then
`complexMGF id μ₁` is an entire function on `ℂ`. -/
theorem differentiable_complexMGF_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    Differentiable ℂ (complexMGF id μ₁) := by
  obtain ⟨hset₁, _⟩ := integrableExpSet_id_of_conv_eq_gaussianReal hconv
  have hdom : {z : ℂ | z.re ∈ interior (integrableExpSet id μ₁)} = Set.univ := by simp [hset₁]
  exact differentiableOn_univ.mp (hdom ▸ differentiableOn_complexMGF)

/-- If `μ₁` and `μ₂` are probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then
`complexMGF id μ₁` has growth order at most `2` (`TauCeti.OrderLE (complexMGF id μ₁) 2`). -/
theorem orderLE_complexMGF_two_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    TauCeti.OrderLE (complexMGF id μ₁) 2 := by
  have hsub := hasSubgaussianMGF_sub_integral_of_conv_eq_gaussianReal hconv
  set m₁ : ℝ := ∫ u, u ∂μ₁
  set K : ℝ := |m₁| + (v : ℝ) / 2
  have hbound (z : ℂ) : ‖complexMGF id μ₁ z‖ ≤ Real.exp |m₁| * Real.exp (K * ‖z‖ ^ 2) := by
    have hshift : mgf id μ₁ z.re = mgf (fun x : ℝ ↦ x - m₁) μ₁ z.re * Real.exp (z.re * m₁) := by
      have h := mgf_add_const (X := fun x : ℝ ↦ x - m₁) (μ := μ₁) (t := z.re) m₁
      have hid : (fun x : ℝ ↦ x - m₁ + m₁) = id := by ext x; exact sub_add_cancel x m₁
      rwa [hid] at h
    have hm_le : z.re * m₁ ≤ |m₁| * (‖z‖ ^ 2 + 1) := by
      have h1 : z.re * m₁ ≤ |m₁| * ‖z‖ := by
        calc z.re * m₁ ≤ |z.re * m₁| := le_abs_self _
          _ = |m₁| * |z.re| := by rw [abs_mul, mul_comm]
          _ ≤ |m₁| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)
      have h2 : ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have hv_le : (v : ℝ) * z.re ^ 2 / 2 ≤ ((v : ℝ) / 2) * ‖z‖ ^ 2 := by
      have hre_sq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs z.re, ← sq_abs ‖z‖]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_re_le_norm z).trans_eq (abs_of_nonneg (norm_nonneg z)).symm) 2
      have hmul := mul_le_mul_of_nonneg_left hre_sq (div_nonneg (NNReal.coe_nonneg v) zero_le_two)
      linarith
    calc ‖complexMGF id μ₁ z‖
        ≤ mgf id μ₁ z.re := norm_complexMGF_le_mgf
      _ = mgf (fun x : ℝ ↦ x - m₁) μ₁ z.re * Real.exp (z.re * m₁) := hshift
      _ ≤ Real.exp ((v : ℝ) * z.re ^ 2 / 2) * Real.exp (z.re * m₁) :=
          mul_le_mul_of_nonneg_right (hsub.mgf_le z.re) (Real.exp_pos _).le
      _ = Real.exp ((v : ℝ) * z.re ^ 2 / 2 + z.re * m₁) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (|m₁| + K * ‖z‖ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp [K]
          linarith
      _ = Real.exp |m₁| * Real.exp (K * ‖z‖ ^ 2) := Real.exp_add _ _
  rw [TauCeti.orderLE_def]
  intro A' hA'
  refine (Asymptotics.IsBigO.of_bound (Real.exp |m₁|) (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow K hA')
  simpa only [Real.norm_eq_abs, Real.abs_exp, Real.rpow_two] using hbound z

/-- Analytic continuation of the convolution identity `M₁(z) * M₂(z) = cexp (z * m + v * z ^ 2 / 2)`
across the entire complex plane `ℂ`. -/
theorem complexMGF_mul_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) (z : ℂ) :
    complexMGF id μ₁ z * complexMGF id μ₂ z =
      Complex.exp (z * (m : ℂ) + (v : ℂ) * z ^ 2 / 2) := by
  have hd₁ : Differentiable ℂ (complexMGF id μ₁) :=
    differentiable_complexMGF_of_conv_eq_gaussianReal hconv
  have hd₂ : Differentiable ℂ (complexMGF id μ₂) :=
    differentiable_complexMGF_of_conv_eq_gaussianReal ((Measure.conv_comm μ₂ μ₁).trans hconv)
  have hd_lhs : Differentiable ℂ (fun w : ℂ ↦ complexMGF id μ₁ w * complexMGF id μ₂ w) :=
    hd₁.mul hd₂
  have hd_rhs : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (w * (m : ℂ) + (v : ℂ) * w ^ 2 / 2)) :=
    by fun_prop
  refine congrFun (hd_lhs.eq_of_ofReal_eq hd_rhs fun t : ℝ ↦ ?_) z
  calc complexMGF id μ₁ t * complexMGF id μ₂ t
      = (mgf id μ₁ t : ℂ) * (mgf id μ₂ t : ℂ) := by rw [complexMGF_ofReal, complexMGF_ofReal]
    _ = ((mgf id μ₁ t * mgf id μ₂ t : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    _ = (mgf id (gaussianReal m v) t : ℂ) := by
        rw [← hconv, TauCeti.mgf_id_conv, Pi.mul_apply]
    _ = complexMGF id (gaussianReal m v) t := (complexMGF_ofReal t).symm
    _ = Complex.exp ((t : ℂ) * (m : ℂ) + (v : ℂ) * (t : ℂ) ^ 2 / 2) :=
        complexMGF_id_gaussianReal t

/-- If `μ₁` and `μ₂` are probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then
`complexMGF id μ₁` never vanishes on `ℂ`. -/
theorem complexMGF_ne_zero_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) (z : ℂ) :
    complexMGF id μ₁ z ≠ 0 := by
  intro hz
  have hmul := complexMGF_mul_of_conv_eq_gaussianReal hconv z
  rw [hz, zero_mul] at hmul
  exact Complex.exp_ne_zero _ hmul.symm

private lemma two_le_exp_add_exp_neg (u : ℝ) : 2 ≤ Real.exp u + Real.exp (-u) := by
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have _hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ hpos.ne']
  nlinarith

/-- **Zero-free order-two complex MGF rigidity**: if a probability measure `μ` on `ℝ` has an
entire, nowhere-vanishing complex moment-generating function `complexMGF id μ` of growth order at
most `2`, then `μ = gaussianReal m v` for some `m : ℝ` and `v : ℝ≥0`. -/
theorem exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hdiff : Differentiable ℂ (complexMGF id μ))
    (hord : TauCeti.OrderLE (complexMGF id μ) 2)
    (hne : ∀ z : ℂ, complexMGF id μ z ≠ 0) :
    ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v := by
  obtain ⟨q₀, q₁, q₂, hquad⟩ :=
    Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero hdiff hord hne
  have hint (t : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
    have hne_t : (mgf id μ t : ℂ) ≠ 0 := by rw [← complexMGF_ofReal]; exact hne t
    have hne_real : mgf id μ t ≠ 0 := Complex.ofReal_ne_zero.mp hne_t
    exact mgf_pos_iff.mp (lt_of_le_of_ne mgf_nonneg hne_real.symm)
  set a₀ : ℝ := q₀.re
  set a₁ : ℝ := q₁.re
  set a₂ : ℝ := q₂.re
  have hmgf_eq (t : ℝ) : mgf id μ t = Real.exp (a₀ + a₁ * t + a₂ * t ^ 2) := by
    have hnorm := congrArg norm (hquad (t : ℂ))
    rw [complexMGF_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg mgf_nonneg,
      Complex.norm_exp] at hnorm
    have hre : (q₀ + q₁ * (t : ℂ) + q₂ * (t : ℂ) ^ 2).re = a₀ + a₁ * t + a₂ * t ^ 2 := by
      simp [a₀, a₁, a₂, ← Complex.ofReal_pow]
    rwa [hre] at hnorm
  have ha₀ : a₀ = 0 := by
    have h0 := hmgf_eq 0
    simp only [mgf_zero, mul_zero, zero_pow two_ne_zero, add_zero] at h0
    have hlog := congrArg Real.log h0
    simpa using hlog.symm
  have ha₂_nn : 0 ≤ a₂ := by
    have hexp1 : Integrable (fun x : ℝ ↦ Real.exp x) μ := by simpa using hint 1
    have hexp_neg1 : Integrable (fun y : ℝ ↦ Real.exp (-y)) μ := by simpa using hint (-1)
    have hinner_eq (x : ℝ) :
        ∫ y, (Real.exp (x - y) + Real.exp (y - x)) ∂μ =
          Real.exp x * mgf id μ (-1) + Real.exp (-x) * mgf id μ 1 := by
      have h1 : (fun y : ℝ ↦ Real.exp (x - y)) =
          fun y ↦ Real.exp x * Real.exp ((-1 : ℝ) * y) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have h2 : (fun y : ℝ ↦ Real.exp (y - x)) =
          fun y ↦ Real.exp (-x) * Real.exp ((1 : ℝ) * y) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have hi1 : Integrable (fun y : ℝ ↦ Real.exp (x - y)) μ := by
        rw [h1]; exact (hint (-1)).const_mul _
      have hi2 : Integrable (fun y : ℝ ↦ Real.exp (y - x)) μ := by
        rw [h2]; exact (hint 1).const_mul _
      rw [integral_add hi1 hi2, h1, h2, integral_const_mul, integral_const_mul]
      rfl
    have hinner_ge (x : ℝ) : 2 ≤ ∫ y, (Real.exp (x - y) + Real.exp (y - x)) ∂μ := by
      have hi1 : Integrable (fun y : ℝ ↦ Real.exp (x - y)) μ := by
        have h1 : (fun y : ℝ ↦ Real.exp (x - y)) =
            fun y ↦ Real.exp x * Real.exp ((-1 : ℝ) * y) := by
          ext y; rw [← Real.exp_add]; congr 1; ring
        rw [h1]; exact (hint (-1)).const_mul _
      have hi2 : Integrable (fun y : ℝ ↦ Real.exp (y - x)) μ := by
        have h2 : (fun y : ℝ ↦ Real.exp (y - x)) =
            fun y ↦ Real.exp (-x) * Real.exp ((1 : ℝ) * y) := by
          ext y; rw [← Real.exp_add]; congr 1; ring
        rw [h2]; exact (hint 1).const_mul _
      calc (2 : ℝ) = ∫ _y : ℝ, (2 : ℝ) ∂μ := by simp
        _ ≤ ∫ y, (Real.exp (x - y) + Real.exp (y - x)) ∂μ :=
            integral_mono (integrable_const 2) (hi1.add hi2) fun y ↦
              two_le_exp_add_exp_neg (x - y) |>.trans_eq (by rw [neg_sub])
    have houter_int :
        Integrable (fun x : ℝ ↦ Real.exp x * mgf id μ (-1) + Real.exp (-x) * mgf id μ 1) μ :=
      (hexp1.mul_const _).add (hexp_neg1.mul_const _)
    have htwo_le : 2 ≤ 2 * (mgf id μ 1 * mgf id μ (-1)) := by
      calc (2 : ℝ) = ∫ _x : ℝ, (2 : ℝ) ∂μ := by simp
        _ ≤ ∫ x, (Real.exp x * mgf id μ (-1) + Real.exp (-x) * mgf id μ 1) ∂μ :=
            integral_mono (integrable_const 2) houter_int fun x ↦
              (hinner_ge x).trans_eq (hinner_eq x)
        _ = (∫ x, Real.exp ((1 : ℝ) * x) ∂μ) * mgf id μ (-1) +
              (∫ x, Real.exp ((-1 : ℝ) * x) ∂μ) * mgf id μ 1 := by
            rw [integral_add (hexp1.mul_const _) (hexp_neg1.mul_const _),
              integral_mul_const, integral_mul_const]
            simp
        _ = 2 * (mgf id μ 1 * mgf id μ (-1)) := by
            change mgf id μ 1 * mgf id μ (-1) + mgf id μ (-1) * mgf id μ 1 = _
            ring
    rw [hmgf_eq 1, hmgf_eq (-1), ha₀, ← Real.exp_add] at htwo_le
    have hexp_ge_one : 1 ≤ Real.exp (2 * a₂) := by
      have hrew : (0 + a₁ * 1 + a₂ * 1 ^ 2) + (0 + a₁ * (-1) + a₂ * (-1) ^ 2) = 2 * a₂ := by ring
      rw [hrew] at htwo_le
      linarith
    have h2a₂ : 0 ≤ 2 * a₂ := Real.one_le_exp_iff.mp hexp_ge_one
    linarith
  set v : ℝ≥0 := ⟨2 * a₂, by positivity⟩
  refine ⟨a₁, v, ?_⟩
  have hmgf_fun : mgf id μ = mgf id (gaussianReal a₁ v) := by
    ext t
    rw [hmgf_eq t, ha₀, zero_add, mgf_id_gaussianReal]
    congr 1
    change a₁ * t + a₂ * t ^ 2 = a₁ * t + (2 * a₂) * t ^ 2 / 2
    ring
  have hset_univ : integrableExpSet id μ = Set.univ := Set.eq_univ_iff_forall.mpr hint
  have hcmgf_eq : complexMGF id μ = complexMGF id (gaussianReal a₁ v) := by
    ext z
    exact eqOn_complexMGF_of_mgf hmgf_fun (by simp [hset_univ])
  exact Measure.ext_of_complexMGF_id_eq hcmgf_eq

/-- `IsGaussian` corollary of `exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero`. -/
theorem isGaussian_of_complexMGF_orderLE_two_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hdiff : Differentiable ℂ (complexMGF id μ))
    (hord : TauCeti.OrderLE (complexMGF id μ) 2)
    (hne : ∀ z : ℂ, complexMGF id μ z ≠ 0) :
    IsGaussian μ := by
  obtain ⟨m, v, rfl⟩ := exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero hdiff hord hne
  infer_instance

end ComplexMGFRigidity

/-! ### 3. One-Dimensional Lévy–Cramér Decomposition Theorem -/

section RealLevyCramer

/-- **One-dimensional Lévy–Cramér decomposition theorem** (explicit `gaussianReal` parameters):
if `μ₁` and `μ₂` are probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then there
exist `m₁ m₂ : ℝ` and `v₁ v₂ : ℝ≥0` such that `μ₁ = gaussianReal m₁ v₁`, `μ₂ = gaussianReal m₂ v₂`,
`m₁ + m₂ = m`, and `v₁ + v₂ = v`. -/
theorem exists_eq_gaussianReal_of_conv_eq_gaussianReal {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℝ} {v : ℝ≥0}
    (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    ∃ (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0),
      μ₁ = gaussianReal m₁ v₁ ∧ μ₂ = gaussianReal m₂ v₂ ∧ m₁ + m₂ = m ∧ v₁ + v₂ = v := by
  have hconv' : μ₂ ∗ μ₁ = gaussianReal m v := (Measure.conv_comm μ₂ μ₁).trans hconv
  obtain ⟨m₁, v₁, hμ₁⟩ := exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero
    (differentiable_complexMGF_of_conv_eq_gaussianReal hconv)
    (orderLE_complexMGF_two_of_conv_eq_gaussianReal hconv)
    (complexMGF_ne_zero_of_conv_eq_gaussianReal hconv)
  obtain ⟨m₂, v₂, hμ₂⟩ := exists_eq_gaussianReal_of_complexMGF_orderLE_two_ne_zero
    (differentiable_complexMGF_of_conv_eq_gaussianReal hconv')
    (orderLE_complexMGF_two_of_conv_eq_gaussianReal hconv')
    (complexMGF_ne_zero_of_conv_eq_gaussianReal hconv')
  have hsum : gaussianReal (m₁ + m₂) (v₁ + v₂) = gaussianReal m v := by
    rw [← gaussianReal_conv_gaussianReal, ← hμ₁, ← hμ₂, hconv]
  obtain ⟨hm, hv⟩ := gaussianReal_ext_iff.mp hsum
  exact ⟨m₁, m₂, v₁, v₂, hμ₁, hμ₂, hm, hv⟩

/-- **One-dimensional Lévy–Cramér theorem**: if `μ₁` and `μ₂` are probability measures on `ℝ`
whose convolution `μ₁ ∗ μ₂` is Gaussian, then both `μ₁` and `μ₂` are Gaussian. -/
theorem isGaussian_and_isGaussian_of_conv_real {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h : IsGaussian (μ₁ ∗ μ₂)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  obtain ⟨m₁, m₂, v₁, v₂, rfl, rfl, -, -⟩ :=
    exists_eq_gaussianReal_of_conv_eq_gaussianReal (h.eq_gaussianReal (μ₁ ∗ μ₂))
  exact ⟨inferInstance, inferInstance⟩

/-- Bidirectional Lévy–Cramér equivalence on `ℝ`: for probability measures `μ₁, μ₂ : Measure ℝ`,
`IsGaussian (μ₁ ∗ μ₂) ↔ IsGaussian μ₁ ∧ IsGaussian μ₂`. -/
theorem isGaussian_conv_iff_real {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsGaussian (μ₁ ∗ μ₂) ↔ IsGaussian μ₁ ∧ IsGaussian μ₂ :=
  ⟨isGaussian_and_isGaussian_of_conv_real, fun ⟨_, _⟩ ↦ inferInstance⟩

end RealLevyCramer

/-! ### 4. Topological, Banach, Hilbert, Euclidean, and Product-Space Lévy–Cramér Theorems -/

section VectorSpaceLevyCramer

/-- **Lévy–Cramér Gaussian decomposition theorem on topological real vector spaces**:
let `E` be a topological real vector space with `[OpensMeasurableSpace E]` and
`[MeasurableAdd₂ E]`. If `μ₁, μ₂ : Measure E` are probability measures whose convolution
`μ₁ ∗ μ₂` satisfies `IsGaussian (μ₁ ∗ μ₂)`, then both `μ₁` and `μ₂` satisfy `IsGaussian`. -/
theorem isGaussian_and_isGaussian_of_conv {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : MeasurableSpace E} [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : IsGaussian (μ₁ ∗ μ₂)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  have hproj (L : E →L[ℝ] ℝ) : IsGaussian (μ₁.map L) ∧ IsGaussian (μ₂.map L) := by
    have hL : Measurable L := L.continuous.measurable
    have hmap : IsGaussian ((μ₁.map L) ∗ (μ₂.map L)) := by
      rw [← Measure.map_conv_continuousLinearMap L]
      exact isGaussian_map_of_measurable hL
    exact isGaussian_and_isGaussian_of_conv_real hmap
  exact ⟨isGaussian_of_isGaussian_map fun L ↦ (hproj L).1,
    isGaussian_of_isGaussian_map fun L ↦ (hproj L).2⟩

/-- Left factor of a Gaussian probability convolution on a topological real vector space is
Gaussian. -/
theorem IsGaussian.of_conv_left {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {_mE : MeasurableSpace E} [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : IsGaussian (μ₁ ∗ μ₂)) :
    IsGaussian μ₁ :=
  (isGaussian_and_isGaussian_of_conv h).1

/-- Right factor of a Gaussian probability convolution on a topological real vector space is
Gaussian. -/
theorem IsGaussian.of_conv_right {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {_mE : MeasurableSpace E} [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : IsGaussian (μ₁ ∗ μ₂)) :
    IsGaussian μ₂ :=
  (isGaussian_and_isGaussian_of_conv h).2

/-- **Bidirectional Lévy–Cramér equivalence on second-countable Borel real normed spaces**
(including all finite-dimensional real normed spaces and separable Banach/Hilbert spaces):
for probability measures `μ₁, μ₂ : Measure E`,
`IsGaussian (μ₁ ∗ μ₂) ↔ IsGaussian μ₁ ∧ IsGaussian μ₂`. -/
theorem isGaussian_conv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsGaussian (μ₁ ∗ μ₂) ↔ IsGaussian μ₁ ∧ IsGaussian μ₂ :=
  ⟨isGaussian_and_isGaussian_of_conv, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- **Lévy–Cramér theorem for independent random variables**: if `X, Y : Ω → E` are independent
`P`-a.e. measurable random variables taking values in a second-countable Borel real normed space `E`
and `HasGaussianLaw (X + Y) P`, then both `X` and `Y` satisfy `HasGaussianLaw · P`. -/
theorem IndepFun.hasGaussianLaw_of_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hsum : HasGaussianLaw (X + Y) P) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P := by
  have : IsProbabilityMeasure P := hsum.isProbabilityMeasure
  have hconv : IsGaussian ((P.map X) ∗ (P.map Y)) := by
    rw [← hXY.map_add_eq_map_conv_map₀ hX hY]
    exact hsum.isGaussian_map
  obtain ⟨hGX, hGY⟩ := isGaussian_and_isGaussian_of_conv hconv
  exact ⟨⟨hX, hGX⟩, ⟨hY, hGY⟩⟩

/-- Pointwise-lambda variant of `IndepFun.hasGaussianLaw_of_add`. -/
theorem IndepFun.hasGaussianLaw_of_fun_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hsum : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P :=
  IndepFun.hasGaussianLaw_of_add hXY hX hY hsum

/-- Left-summand projection of `IndepFun.hasGaussianLaw_of_add`. -/
theorem IndepFun.hasGaussianLaw_left_of_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hsum : HasGaussianLaw (X + Y) P) :
    HasGaussianLaw X P :=
  (IndepFun.hasGaussianLaw_of_add hXY hX hY hsum).1

/-- Right-summand projection of `IndepFun.hasGaussianLaw_of_add`. -/
theorem IndepFun.hasGaussianLaw_right_of_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hsum : HasGaussianLaw (X + Y) P) :
    HasGaussianLaw Y P :=
  (IndepFun.hasGaussianLaw_of_add hXY hX hY hsum).2

/-- Bidirectional Lévy–Cramér equivalence for independent random variables in a separable Banach
space: `HasGaussianLaw (X + Y) P ↔ HasGaussianLaw X P ∧ HasGaussianLaw Y P`. -/
theorem IndepFun.hasGaussianLaw_add_iff {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    HasGaussianLaw (X + Y) P ↔ HasGaussianLaw X P ∧ HasGaussianLaw Y P :=
  ⟨IndepFun.hasGaussianLaw_of_add hXY hX hY, fun ⟨hGX, hGY⟩ ↦ (hXY.hasGaussianLaw hGX hGY).add⟩

/-- **Multi-summand Lévy–Cramér theorem (`Finset` form)**: if `X : ι → Ω → E` is a mutually
independent family of `P`-a.e. measurable random variables in a second-countable Borel real normed
space `E` and `HasGaussianLaw (∑ j ∈ s, X j) P`, then `HasGaussianLaw (X i) P` for every `i ∈ s`. -/
theorem iIndepFun.hasGaussianLaw_of_finset_sum {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} (hindep : iIndepFun X P) {s : Finset ι}
    (hmeas : ∀ j ∈ s, AEMeasurable (X j) P)
    (hsum : HasGaussianLaw (∑ j ∈ s, X j) P) {i : ι} (hi : i ∈ s) :
    HasGaussianLaw (X i) P := by
  classical
  let subX : s → Ω → E := fun j ↦ X j.val
  have hsub_indep : iIndepFun subX P := hindep.precomp Subtype.val_injective
  have hsub_meas (j : s) : AEMeasurable (subX j) P := hmeas j.val j.property
  let i₀ : s := ⟨i, hi⟩
  have hind_pair : subX i₀ ⟂ᵢ[P] ∑ j ∈ (Finset.univ : Finset s).erase i₀, subX j :=
    (hsub_indep.indepFun_finsetSum_of_notMem₀ hsub_meas (Finset.notMem_erase i₀ _)).symm
  have hsplit : subX i₀ + (∑ j ∈ (Finset.univ : Finset s).erase i₀, subX j) = ∑ j ∈ s, X j := by
    ext ω
    simp only [Pi.add_apply, Finset.sum_apply, subX]
    rw [Finset.add_sum_erase Finset.univ (fun j : s ↦ X j.val ω) (Finset.mem_univ i₀)]
    exact Finset.sum_coe_sort s (fun j ↦ X j ω)
  have hrest_meas : AEMeasurable (∑ j ∈ (Finset.univ : Finset s).erase i₀, subX j) P :=
    Finset.aemeasurable_sum _ fun j _ ↦ hsub_meas j
  exact IndepFun.hasGaussianLaw_left_of_add hind_pair (hsub_meas i₀) hrest_meas
    (hsplit.symm ▸ hsum)

/-- **Multi-summand Lévy–Cramér theorem (`Fintype` form)**: if `X : ι → Ω → E` (`[Fintype ι]`) is
mutually independent, each `X j` is `P`-a.e. measurable, and `HasGaussianLaw (∑ j, X j) P`, then
every summand `X i` satisfies `HasGaussianLaw (X i) P`. -/
theorem iIndepFun.hasGaussianLaw_of_sum {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} (hindep : iIndepFun X P) (hmeas : ∀ j, AEMeasurable (X j) P)
    (hsum : HasGaussianLaw (∑ j, X j) P) (i : ι) :
    HasGaussianLaw (X i) P :=
  iIndepFun.hasGaussianLaw_of_finset_sum hindep (fun j _ ↦ hmeas j) hsum (Finset.mem_univ i)

end VectorSpaceLevyCramer

/-! ### 5. Multivariate Euclidean and Coordinate-Space (`ι → ℝ`) Characterizations -/

section MultivariateEuclideanAndPi

/-- Every Gaussian measure `μ` on `EuclideanSpace ℝ ι` equals
`multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ)`. -/
theorem IsGaussian.eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] :
    μ = multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ) := by
  have hS : (TauCeti.covMatrix μ).PosSemidef :=
    TauCeti.posSemidef_covMatrix μ IsGaussian.memLp_two_id
  refine IsGaussian.ext (by simp) ?_
  ext x y
  rw [TauCeti.covarianceBilin_eq_covMatrix μ IsGaussian.memLp_two_id x y,
    covarianceBilin_multivariateGaussian hS x y]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A Borel measure on `EuclideanSpace ℝ ι` satisfies `IsGaussian` if and only if it equals
`multivariateGaussian m S` for some mean `m` and positive-semidefinite matrix `S`. -/
theorem isGaussian_iff_exists_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    IsGaussian μ ↔
      ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
        S.PosSemidef ∧ μ = multivariateGaussian m S := by
  refine ⟨fun h ↦ ⟨∫ x, x ∂μ, TauCeti.covMatrix μ,
    TauCeti.posSemidef_covMatrix μ IsGaussian.memLp_two_id,
    IsGaussian.eq_multivariateGaussian μ⟩, ?_⟩
  rintro ⟨m, S, _, rfl⟩
  infer_instance

/-- **Multivariate Euclidean Lévy–Cramér decomposition**: if probability measures `μ₁, μ₂` on
`EuclideanSpace ℝ ι` satisfy `μ₁ ∗ μ₂ = multivariateGaussian m S` for a positive-semidefinite
matrix `S`, then `μ₁ = multivariateGaussian m₁ S₁` and `μ₂ = multivariateGaussian m₂ S₂` for
positive-semidefinite matrices `S₁, S₂` satisfying `m₁ + m₂ = m` and `S₁ + S₂ = S`. -/
theorem exists_eq_multivariateGaussian_of_conv_eq_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hconv : μ₁ ∗ μ₂ = multivariateGaussian m S) :
    ∃ (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
        μ₁ = multivariateGaussian m₁ S₁ ∧ μ₂ = multivariateGaussian m₂ S₂ ∧
        m₁ + m₂ = m ∧ S₁ + S₂ = S := by
  have hGconv : IsGaussian (μ₁ ∗ μ₂) := by rw [hconv]; infer_instance
  obtain ⟨hG₁, hG₂⟩ := isGaussian_and_isGaussian_of_conv hGconv
  obtain ⟨m₁, S₁, hS₁, hμ₁⟩ := (isGaussian_iff_exists_multivariateGaussian μ₁).mp hG₁
  obtain ⟨m₂, S₂, hS₂, hμ₂⟩ := (isGaussian_iff_exists_multivariateGaussian μ₂).mp hG₂
  have hsum : multivariateGaussian (m₁ + m₂) (S₁ + S₂) = multivariateGaussian m S := by
    rw [← TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian m₁ m₂ hS₁ hS₂,
      ← hμ₁, ← hμ₂, hconv]
  have hm : m₁ + m₂ = m := by
    have := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂ν) hsum
    simpa only [integral_id_multivariateGaussian] using this
  have hS_eq : S₁ + S₂ = S := by
    have := congrArg TauCeti.covMatrix hsum
    rwa [TauCeti.Probability.covMatrix_multivariateGaussian (m₁ + m₂) (hS₁.add hS₂),
      TauCeti.Probability.covMatrix_multivariateGaussian m hS] at this
  exact ⟨m₁, m₂, S₁, S₂, hS₁, hS₂, hμ₁, hμ₂, hm, hS_eq⟩

/-- Equivalence of `IsGaussian` between the coordinate product space `ι → ℝ` (`[Finite ι]`) and
`EuclideanSpace ℝ ι` under `WithLp.toLp 2`. -/
theorem isGaussian_pi_iff_map_toLp {ι : Type*} [Finite ι] (μ : Measure (ι → ℝ)) :
    IsGaussian μ ↔ IsGaussian (μ.map (WithLp.toLp 2)) := by
  have := Fintype.ofFinite ι
  exact (isGaussian_map_equiv_iff (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm).symm

/-- **Dot-product characteristic-function characterization of Gaussian measures on `ι → ℝ`**:
a finite Borel measure `μ` on `ι → ℝ` satisfies `IsGaussian μ` if and only if there exist a mean
vector `x₀ : ι → ℝ` and a positive-semidefinite matrix `S : Matrix ι ι ℝ` such that
`∫ x, cexp (dotProduct x s * I) ∂μ = cexp (dotProduct x₀ s * I - dotProduct s (S.mulVec s) / 2)`
for all `s : ι → ℝ`. -/
theorem isGaussian_pi_iff_dotProduct_charFun {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    IsGaussian μ ↔
      ∃ (x₀ : ι → ℝ) (S : Matrix ι ι ℝ), S.PosSemidef ∧
        ∀ s : ι → ℝ,
          ∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ =
            Complex.exp (((x₀ ⬝ᵥ s : ℝ) : ℂ) * Complex.I -
              ((s ⬝ᵥ S.mulVec s : ℝ) : ℂ) / 2) := by
  classical
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  have hchar (s : ι → ℝ) :
      charFun (μ.map e) (toLp 2 s) =
        ∫ x : ι → ℝ, Complex.exp (((x ⬝ᵥ s : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : ⟪e x, toLp 2 s⟫ = x ⬝ᵥ s := by
      simp only [e, PiLp.continuousLinearEquiv_symm_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    dsimp only
    rw [hinner]
  rw [isGaussian_pi_iff_map_toLp]
  change IsGaussian (μ.map e) ↔ _
  refine ⟨fun hG ↦ ?_, fun ⟨x₀, S, hS, hcf⟩ ↦ ?_⟩
  · obtain ⟨m, S, hS, hmS⟩ := (isGaussian_iff_exists_multivariateGaussian (μ.map e)).mp hG
    refine ⟨m.ofLp, S, hS, fun s ↦ ?_⟩
    rw [← hchar s, hmS, charFun_multivariateGaussian hS (toLp 2 s)]
    have hinner : ⟪toLp 2 s, m⟫ = m.ofLp ⬝ᵥ s := by
      simp [PiLp.inner_apply, dotProduct]
    rw [hinner]
  · suffices μ.map e = multivariateGaussian (toLp 2 x₀) S by
      rw [this]; infer_instance
    apply Measure.ext_of_charFun
    ext t
    have ht : t = toLp 2 t.ofLp := (toLp_ofLp 2 t).symm
    rw [ht, hchar t.ofLp, hcf t.ofLp, charFun_multivariateGaussian hS (toLp 2 t.ofLp)]
    have hinner : ⟪toLp 2 t.ofLp, toLp 2 x₀⟫ = x₀ ⬝ᵥ t.ofLp := by
      simp [PiLp.inner_apply, dotProduct]
    rw [hinner]

/-- **`2π`-normalized Fourier characterization of Gaussian measures on `ι → ℝ`**:
a finite Borel measure `μ` on `ι → ℝ` satisfies `IsGaussian μ` if and only if there exist
`x₀ : ι → ℝ` and a positive-semidefinite matrix `Q : Matrix ι ι ℝ` such that
`∫ x, cexp (2 * π * I * (x ⬝ᵥ s)) ∂μ = cexp (2 * π * I * (x₀ ⬝ᵥ s) - s ⬝ᵥ Q.mulVec s)`
for every `s : ι → ℝ`. -/
theorem isGaussian_pi_iff_fourier_dotProduct {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    IsGaussian μ ↔
      ∃ (x₀ : ι → ℝ) (Q : Matrix ι ι ℝ), Q.PosSemidef ∧
        ∀ s : ι → ℝ,
          ∫ x : ι → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ)) ∂μ =
            Complex.exp (2 * ↑Real.pi * Complex.I * ((x₀ ⬝ᵥ s : ℝ) : ℂ) -
              ((s ⬝ᵥ Q.mulVec s : ℝ) : ℂ)) := by
  rw [isGaussian_pi_iff_dotProduct_charFun]
  have hpi_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun ⟨x₀, S, hS, hcf⟩ ↦ ⟨x₀, (2 * Real.pi ^ 2) • S, hS.smul hpi_pos.le, fun s ↦ ?_⟩,
    fun ⟨x₀, Q, hQ, hcf⟩ ↦ ⟨x₀, (2 * Real.pi ^ 2)⁻¹ • Q,
      hQ.smul (inv_nonneg.mpr hpi_pos.le), fun t ↦ ?_⟩⟩
  · have h := hcf ((2 * Real.pi) • s)
    have h1 (x : ι → ℝ) :
        (((x ⬝ᵥ ((2 * Real.pi) • s) : ℝ) : ℂ) * Complex.I) =
          2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ s : ℝ) : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul]; push_cast; ring
    have h2 : (((((2 * Real.pi) • s) ⬝ᵥ S.mulVec ((2 * Real.pi) • s) : ℝ) : ℂ) / 2) =
        ((s ⬝ᵥ ((2 * Real.pi ^ 2) • S).mulVec s : ℝ) : ℂ) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    simp_rw [h1] at h
    rwa [h2] at h
  · have h := hcf ((2 * Real.pi)⁻¹ • t)
    have h1 (x : ι → ℝ) :
        2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ ((2 * Real.pi)⁻¹ • t) : ℝ) : ℂ) =
          (((x ⬝ᵥ t : ℝ) : ℂ) * Complex.I) := by
      rw [dotProduct_smul, smul_eq_mul]
      have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi_ne
      push_cast
      field_simp [h2pi_c]
    have h2 : ((((2 * Real.pi)⁻¹ • t) ⬝ᵥ Q.mulVec ((2 * Real.pi)⁻¹ • t) : ℝ) : ℂ) =
        (((t ⬝ᵥ ((2 * Real.pi ^ 2)⁻¹ • Q).mulVec t : ℝ) : ℂ) / 2) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi_c]
    simp_rw [h1] at h
    rwa [h2] at h

end MultivariateEuclideanAndPi

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-degenerate one-dimensional Gaussian witness**: `gaussianReal 1 2` and
`gaussianReal (-3) 5` have strictly positive variances, convolve to `gaussianReal (-2) 7`, and
both satisfy `IsGaussian`. -/
private theorem exists_nondegenerate_gaussianReal_conv_witness :
    ∃ (μ₁ μ₂ : Measure ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      0 < Var[id; μ₁] ∧ 0 < Var[id; μ₂] ∧
      μ₁ ∗ μ₂ = gaussianReal (-2) 7 ∧ IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  refine ⟨gaussianReal 1 2, gaussianReal (-3) 5, inferInstance, inferInstance, ?_, ?_, ?_,
    inferInstance, inferInstance⟩
  · simp
  · simp
  · rw [gaussianReal_conv_gaussianReal]
    norm_num

/-- **Correlated two-dimensional Gaussian decomposition witness**: on
`EuclideanSpace ℝ (Fin 2)`, two non-diagonal positive-semidefinite multivariate Gaussians convolve
to a non-degenerate multivariate Gaussian and satisfy `IsGaussian`. -/
private theorem exists_correlated_multivariateGaussian_conv_witness :
    ∃ (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ S₁ 0 1 ≠ 0 ∧ S₂ 0 1 ≠ 0 ∧
      (multivariateGaussian 0 S₁) ∗ (multivariateGaussian 0 S₂) =
        multivariateGaussian 0 (S₁ + S₂) ∧
      IsGaussian (multivariateGaussian 0 S₁) ∧ IsGaussian (multivariateGaussian 0 S₂) := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else -1
  have hS₁ : S₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S₁]
    · simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, S₁, Matrix.of_apply, star_trivial,
        Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hS₂ : S₂.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
    · simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, S₂, Matrix.of_apply, star_trivial,
        Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  refine ⟨S₁, S₂, hS₁, hS₂, by simp [S₁], by simp [S₂], ?_, inferInstance, inferInstance⟩
  simpa using TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂

private lemma not_isGaussian_of_atom_and_disjoint_pos {ν : Measure ℝ} {a : ℝ} {s : Set ℝ}
    (ha_notMem : a ∉ s) (hatom : ν {a} ≠ 0) (hs_pos : ν s ≠ 0) :
    ¬ IsGaussian ν := by
  intro hG
  have h_eq := hG.eq_gaussianReal ν
  set m : ℝ := ν[id]
  set v : ℝ≥0 := Var[id; ν].toNNReal
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv, gaussianReal_zero_var] at h_eq
    have hma : a = m := by
      by_contra hne
      have hnot : m ∉ ({a} : Set ℝ) := fun hm ↦ hne (Set.mem_singleton_iff.mp hm).symm
      rw [h_eq, Measure.dirac_apply' m (measurableSet_singleton a),
        Set.indicator_of_notMem hnot] at hatom
      exact hatom rfl
    have h0 : (Measure.dirac m) s = 0 := by
      rw [← hma]
      simp [Measure.dirac_apply, ha_notMem]
    exact hs_pos (h_eq ▸ h0)
  · have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
    have h0 : (gaussianReal m v) {a} = 0 := measure_singleton a
    exact hatom (h_eq ▸ h0)

/-- **Sharpness of independence in Lévy–Cramér**: on `(ℝ, gaussianReal 0 1)`, the measurable
random variables `X = Set.indicator (Set.Icc (-1) 1) id` and
`Y = Set.indicator (Set.Icc (-1) 1)ᶜ id` satisfy `HasGaussianLaw (X + Y) (gaussianReal 0 1)`,
yet neither `X` nor `Y` satisfies `HasGaussianLaw · (gaussianReal 0 1)`. -/
theorem exists_add_hasGaussianLaw_not_hasGaussianLaw :
    ∃ (X Y : ℝ → ℝ), Measurable X ∧ Measurable Y ∧
      HasGaussianLaw (X + Y) (gaussianReal 0 1) ∧
      ¬ HasGaussianLaw X (gaussianReal 0 1) ∧
      ¬ HasGaussianLaw Y (gaussianReal 0 1) := by
  let A : Set ℝ := Set.Icc (-1) 1
  let X : ℝ → ℝ := A.indicator id
  let Y : ℝ → ℝ := Aᶜ.indicator id
  have hA : MeasurableSet A := measurableSet_Icc
  have hX_meas : Measurable X := measurable_id.indicator hA
  have hY_meas : Measurable Y := measurable_id.indicator hA.compl
  have hsum_eq : X + Y = id := Set.indicator_self_add_compl A id
  have hsum_gauss : HasGaussianLaw (X + Y) (gaussianReal 0 1) := by
    rw [hsum_eq]
    exact IsGaussian.hasGaussianLaw_id
  have hac : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hIoo_pos : (gaussianReal 0 1) (Set.Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have hv := hac h0
    rw [Real.volume_Ioo] at hv
    norm_num at hv
  have hIoi_pos : (gaussianReal 0 1) (Set.Ioi (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hv := hac h0
    simp [Real.volume_Ioi] at hv
  have hX_not : ¬ HasGaussianLaw X (gaussianReal 0 1) := fun hGX ↦ by
    refine not_isGaussian_of_atom_and_disjoint_pos (a := (0 : ℝ)) (s := Set.Ioo (0 : ℝ) 1)
      (by simp) ?_ ?_ hGX.isGaussian_map
    · rw [Measure.map_apply hX_meas (measurableSet_singleton 0)]
      refine ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hIoi_pos) (measure_mono ?_))
      intro x hx
      have hx_notA : x ∉ A := fun hmem ↦ not_le_of_gt hx hmem.2
      simp [X, hx_notA]
    · rw [Measure.map_apply hX_meas measurableSet_Ioo]
      refine ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hIoo_pos) (measure_mono ?_))
      intro x hx
      have hxA : x ∈ A := ⟨by linarith [hx.1], hx.2.le⟩
      simp [X, hxA, hx.1, hx.2]
  have hY_not : ¬ HasGaussianLaw Y (gaussianReal 0 1) := fun hGY ↦ by
    refine not_isGaussian_of_atom_and_disjoint_pos (a := (0 : ℝ)) (s := Set.Ioi (1 : ℝ))
      (by simp) ?_ ?_ hGY.isGaussian_map
    · rw [Measure.map_apply hY_meas (measurableSet_singleton 0)]
      refine ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hIoo_pos) (measure_mono ?_))
      intro x hx
      have hxA : x ∈ A := ⟨by linarith [hx.1], hx.2.le⟩
      simp [Y, hxA]
    · rw [Measure.map_apply hY_meas measurableSet_Ioi]
      refine ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hIoi_pos) (measure_mono ?_))
      intro x hx
      have hx_notA : x ∉ A := fun hmem ↦ not_le_of_gt hx hmem.2
      simp [Y, hx_notA, hx]
  exact ⟨X, Y, hX_meas, hY_meas, hsum_gauss, hX_not, hY_not⟩

/-- **Sharpness of convolution Gaussianity**: there exists a symmetric probability measure `ρ` on
`ℝ` (the Rademacher distribution `(1/2) δ_{-1} + (1/2) δ_1`) such that neither `ρ` nor its
convolution square `ρ ∗ ρ` is Gaussian. -/
theorem exists_nonGaussian_conv_not_isGaussian :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ.IsNegInvariant ∧
      ¬ IsGaussian ρ ∧ ¬ IsGaussian (ρ ∗ ρ) := by
  let ρ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    simp only [ρ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hsym : ρ.IsNegInvariant := by
    refine ⟨?_⟩
    rw [Measure.neg_def]
    simp only [ρ, Measure.map_add _ _ measurable_neg]
    rw [Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_neg.aemeasurable,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg]
    exact add_comm _ _
  have hρ_not : ¬ IsGaussian ρ := by
    refine not_isGaussian_of_atom_and_disjoint_pos (a := (-1 : ℝ)) (s := {(1 : ℝ)})
      (by norm_num) ?_ ?_
    · simp [ρ]
    · simp [ρ]
  have hconv_eq : ρ ∗ ρ =
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
    have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    have hterm (x y : ℝ) :
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) ∗ ((2⁻¹ : ℝ≥0∞) • Measure.dirac y) =
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (x + y) := by
      rw [Measure.conv_smul_left, Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm,
        Measure.dirac_conv_dirac, smul_smul, h4]
    dsimp only [ρ]
    rw [Measure.add_conv, Measure.conv_add, Measure.conv_add,
      hterm (-1) (-1), hterm (-1) 1, hterm 1 (-1), hterm 1 1]
    norm_num
    ext s _hs
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h44 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [← h44]
    ring
  have hconv_not : ¬ IsGaussian (ρ ∗ ρ) := by
    rw [hconv_eq]
    refine not_isGaussian_of_atom_and_disjoint_pos (a := (0 : ℝ)) (s := {(2 : ℝ)})
      (by norm_num) ?_ ?_
    · simp
    · simp
  exact ⟨ρ, hprob, hsym, hρ_not, hconv_not⟩

end Witnesses

end PaperLib.ProbabilityTheory
