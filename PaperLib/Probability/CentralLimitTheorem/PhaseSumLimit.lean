module

public import PaperLib.Probability.Distributions.CircularGaussian
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Two-Dimensional Central Limit Theorem and Circle-Addition Invariance for Uniform Phases

This module develops trigonometric and complex-exponential moments for uniform phase variables
on `[0, 2π]`, the two-dimensional central limit theorem for normalized i.i.d. unit-circle phase
sums `((Real.sqrt n)⁻¹ : ℂ) * ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)`,
and modulo-`2π` wrapping invariance for sums of independent random angles.

## Main declarations

* `ProbabilityTheory.isProbabilityMeasure_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_comp_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_cexp_nat_mul_of_isUniform_two_pi`: probability-measure reduction,
  interval-integral reduction, and vanishing nonzero Fourier moments on `Set.Icc 0 (2 * Real.pi)`.
* `ProbabilityTheory.integral_cos_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_sin_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_cos_sq_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_sin_sq_of_isUniform_two_pi`,
  `ProbabilityTheory.integral_cos_mul_sin_of_isUniform_two_pi`: trigonometric first and second
  moments of a uniform phase on `Set.Icc 0 (2 * Real.pi)`.
* `ProbabilityTheory.tendstoInDistribution_unitCirclePhase_clt`: two-dimensional central limit
  theorem converging in distribution to `circularComplexGaussianMeasure 1`.
* `ProbabilityTheory.wrapTwoPi`, `ProbabilityTheory.wrapTwoPi_def`,
  `ProbabilityTheory.measurable_wrapTwoPi`, `ProbabilityTheory.wrapTwoPi_mem_Ico`,
  `ProbabilityTheory.wrapTwoPi_mem_Icc`, `ProbabilityTheory.cexp_wrapTwoPi_mul_I`: modulo-`2π`
  phase reduction to `[0, 2π)` and exponential invariance.
* `ProbabilityTheory.isUniform_wrapTwoPi_add`, `ProbabilityTheory.isUniform_wrapTwoPi_add_right`,
  `ProbabilityTheory.iIndepFun.prodMk_of_disjoint`, `ProbabilityTheory.iIndepFun_wrapTwoPi_add`,
  `ProbabilityTheory.iIndepFun_wrapTwoPi_add_of_disjoint`: uniform-phase invariance under
  independent modulo-`2π` phase addition and disjoint-pair independence preservation.

## References

* Matteo Nerini, Gabriele Gradoni, Bruno Clerckx, *Physics-Compliant Modeling and Scaling Laws
  of Multi-RIS Aided Systems*, arXiv:2410.13089 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

/-! ### 1. Trigonometric and Complex-Exponential Moments on `Set.Icc 0 (2 * Real.pi)` -/

section UniformPhaseMoments

/-- Any measure `P` carrying a random variable uniformly distributed on `[0, 2π]` is a
probability measure. -/
theorem isProbabilityMeasure_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    IsProbabilityMeasure P := by
  refine hφ.isProbabilityMeasure ?_ ?_
  · rw [Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- Reduction of `∫ ω, g (φ ω) ∂P` for `φ ∼ Uniform[0, 2π]` and continuous `g : ℝ → E` to the
normalized interval integral `(2 * Real.pi)⁻¹ • ∫ x in 0..(2 * Real.pi), g x`. -/
theorem integral_comp_of_isUniform_two_pi
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) {g : ℝ → E}
    (hg : Continuous g) :
    ∫ ω, g (φ ω) ∂P = (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  have hmap_eq : P.map φ =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi)) := by
    rw [hφ.map_eq, ProbabilityTheory.cond, Real.volume_Icc, sub_zero]
  rw [← integral_map hφ.aemeasurable hg.aestronglyMeasurable, hmap_eq, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Every nonzero integer Fourier mode `Complex.exp ((m : ℂ) * (φ ω : ℂ) * Complex.I)` of a
uniform phase on `[0, 2π]` has expectation `0`. -/
theorem integral_cexp_nat_mul_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) {m : ℕ} (hm : m ≠ 0) :
    ∫ ω, Complex.exp ((m : ℂ) * (φ ω : ℂ) * Complex.I) ∂P = 0 := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  rw [integral_comp_of_isUniform_two_pi hφ hcont]
  have hrew : (fun x : ℝ ↦ Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (((m : ℂ) * Complex.I) * (x : ℂ)) := by
    ext x; ring_nf
  have hz : (m : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm) Complex.I_ne_zero
  rw [hrew, integral_exp_mul_complex hz]
  have hexp_top :
      Complex.exp (((m : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show ((m : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp_top]
  simp

private lemma integrable_cexp_nat_mul_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) (m : ℕ) :
    Integrable (fun ω ↦ Complex.exp ((m : ℂ) * (φ ω : ℂ) * Complex.I)) P := by
  have := isProbabilityMeasure_of_isUniform_two_pi hφ
  refine Integrable.of_bound
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)).measurable.comp_aemeasurable
      hφ.aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [show (m : ℂ) * (φ ω : ℂ) * Complex.I = (((m : ℝ) * φ ω : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The cosine of a uniform phase on `[0, 2π]` has expectation `0`. -/
theorem integral_cos_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    ∫ ω, Real.cos (φ ω) ∂P = 0 := by
  have hint : Integrable (fun ω ↦ Complex.exp ((φ ω : ℂ) * Complex.I)) P := by
    simpa using integrable_cexp_nat_mul_of_isUniform_two_pi hφ 1
  have hre : Complex.reCLM (∫ ω, Complex.exp ((φ ω : ℂ) * Complex.I) ∂P) = 0 := by
    simpa [Complex.reCLM_apply] using
      congrArg Complex.re (integral_cexp_nat_mul_of_isUniform_two_pi hφ one_ne_zero)
  rw [← Complex.reCLM.integral_comp_comm hint] at hre
  simpa [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using hre

/-- The sine of a uniform phase on `[0, 2π]` has expectation `0`. -/
theorem integral_sin_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    ∫ ω, Real.sin (φ ω) ∂P = 0 := by
  have hint : Integrable (fun ω ↦ Complex.exp ((φ ω : ℂ) * Complex.I)) P := by
    simpa using integrable_cexp_nat_mul_of_isUniform_two_pi hφ 1
  have him : Complex.imCLM (∫ ω, Complex.exp ((φ ω : ℂ) * Complex.I) ∂P) = 0 := by
    simpa [Complex.imCLM_apply] using
      congrArg Complex.im (integral_cexp_nat_mul_of_isUniform_two_pi hφ one_ne_zero)
  rw [← Complex.imCLM.integral_comp_comm hint] at him
  simpa [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im] using him

/-- The squared cosine of a uniform phase on `[0, 2π]` has expectation `1 / 2`. -/
theorem integral_cos_sq_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    ∫ ω, Real.cos (φ ω) ^ 2 ∂P = 1 / 2 := by
  have := isProbabilityMeasure_of_isUniform_two_pi hφ
  have hint2 : Integrable (fun ω ↦ Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I)) P := by
    simpa using integrable_cexp_nat_mul_of_isUniform_two_pi hφ 2
  have hre : Complex.reCLM (∫ ω, Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I) ∂P) = 0 := by
    simpa [Complex.reCLM_apply] using
      congrArg Complex.re (integral_cexp_nat_mul_of_isUniform_two_pi hφ two_ne_zero)
  rw [← Complex.reCLM.integral_comp_comm hint2] at hre
  have hcos_two :
      (fun ω ↦ Complex.reCLM (Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I))) =
        fun ω ↦ 2 * Real.cos (φ ω) ^ 2 - 1 := by
    ext ω
    rw [Complex.reCLM_apply,
      show (2 : ℂ) * (φ ω : ℂ) * Complex.I = ((2 * φ ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  have hint_cos_sq : Integrable (fun ω ↦ Real.cos (φ ω) ^ 2) P := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x ^ 2).measurable.comp_aemeasurable
        hφ.aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Real.cos_sq_le_one (φ ω)
  rw [hcos_two, integral_sub (hint_cos_sq.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hre
  linarith

/-- The squared sine of a uniform phase on `[0, 2π]` has expectation `1 / 2`. -/
theorem integral_sin_sq_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    ∫ ω, Real.sin (φ ω) ^ 2 ∂P = 1 / 2 := by
  have := isProbabilityMeasure_of_isUniform_two_pi hφ
  have hint_cos_sq : Integrable (fun ω ↦ Real.cos (φ ω) ^ 2) P := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x ^ 2).measurable.comp_aemeasurable
        hφ.aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Real.cos_sq_le_one (φ ω)
  have hsin : (fun ω ↦ Real.sin (φ ω) ^ 2) = fun ω ↦ 1 - Real.cos (φ ω) ^ 2 := by
    ext ω; exact Real.sin_sq (φ ω)
  rw [hsin, integral_sub (integrable_const 1) hint_cos_sq, integral_const, probReal_univ,
    one_smul, integral_cos_sq_of_isUniform_two_pi hφ]
  norm_num

/-- The product `cos (φ ω) * sin (φ ω)` of a uniform phase on `[0, 2π]` has expectation `0`. -/
theorem integral_cos_mul_sin_of_isUniform_two_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → ℝ}
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) :
    ∫ ω, Real.cos (φ ω) * Real.sin (φ ω) ∂P = 0 := by
  have hint2 : Integrable (fun ω ↦ Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I)) P := by
    simpa using integrable_cexp_nat_mul_of_isUniform_two_pi hφ 2
  have him : Complex.imCLM (∫ ω, Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I) ∂P) = 0 := by
    simpa [Complex.imCLM_apply] using
      congrArg Complex.im (integral_cexp_nat_mul_of_isUniform_two_pi hφ two_ne_zero)
  rw [← Complex.imCLM.integral_comp_comm hint2] at him
  have hsin_two :
      (fun ω ↦ Complex.imCLM (Complex.exp ((2 : ℂ) * (φ ω : ℂ) * Complex.I))) =
        fun ω ↦ 2 * (Real.cos (φ ω) * Real.sin (φ ω)) := by
    ext ω
    rw [Complex.imCLM_apply,
      show (2 : ℂ) * (φ ω : ℂ) * Complex.I = ((2 * φ ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]
    ring
  rw [hsin_two, integral_const_mul] at him
  linarith

end UniformPhaseMoments

/-! ### 2. Two-Dimensional Central Limit Theorem for Uniform-Phase Unit Sums -/

section UnitCirclePhaseCLT

private noncomputable def complexToRealUnitEquiv :
    ℂ ≃L[ℝ] EuclideanSpace ℝ (Unit ⊕ Unit) :=
  (ContinuousLinearEquiv.funUnique Unit ℝ ℂ).symm.trans (complexToRealEuclidean Unit)

private lemma norm_complexToRealUnitEquiv (z : ℂ) :
    ‖complexToRealUnitEquiv z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hinl : complexToRealUnitEquiv z (Sum.inl ()) = z.re := by
    simp [complexToRealUnitEquiv]
  have hinr : complexToRealUnitEquiv z (Sum.inr ()) = z.im := by
    simp [complexToRealUnitEquiv]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, hinl, hinr]
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- **Two-dimensional central limit theorem for i.i.d. unit-modulus uniform-phase variables**:
if `φ : ℕ → Ω → ℝ` are mutually independent and each `φ k` is uniformly distributed on
`Set.Icc 0 (2 * Real.pi)` under a probability measure `P`, then
`((Real.sqrt n)⁻¹ : ℂ) * ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)` converges in
distribution as `n → ∞` to `id : ℂ → ℂ` under `circularComplexGaussianMeasure 1`. -/
theorem tendstoInDistribution_unitCirclePhase_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) (circularComplexGaussianMeasure 1) := by
  let e := complexToRealUnitEquiv
  let X : ℕ → Ω → EuclideanSpace ℝ (Unit ⊕ Unit) :=
    fun k ω ↦ e (Complex.exp ((φ k ω : ℂ) * Complex.I))
  have hmap_meas : Measurable (fun θ : ℝ ↦ e (Complex.exp ((θ : ℂ) * Complex.I))) :=
    e.continuous.measurable.comp
      (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)).measurable
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ θ ↦ e (Complex.exp ((θ : ℂ) * Complex.I))) (fun _ ↦ hmap_meas)
  have hidentX (k : ℕ) : IdentDistrib (X k) (X 0) P P := by
    have hid : IdentDistrib (φ k) (φ 0) P P :=
      ⟨(hφ k).aemeasurable, (hφ 0).aemeasurable, (hφ k).map_eq.trans (hφ 0).map_eq.symm⟩
    exact hid.comp hmap_meas
  have hLpX : MemLp (X 0) 2 P := by
    refine MemLp.of_bound
      (hmap_meas.comp_aemeasurable (hφ 0).aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_complexToRealUnitEquiv, Complex.norm_exp_ofReal_mul_I]
  have hmeanX : ∫ ω', X 0 ω' ∂P = 0 := by
    ext a
    change (EuclideanSpace.proj (𝕜 := ℝ) a) (∫ ω', X 0 ω' ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hLpX.integrable one_le_two)]
    rcases a with _ | _
    · simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_re] using
        integral_cos_of_isUniform_two_pi (hφ 0)
    · simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_im] using
        integral_sin_of_isUniform_two_pi (hφ 0)
  let C₁ : Matrix Unit Unit ℂ := Matrix.diagonal fun _ ↦ (1 : ℂ)
  have hcovX : covMatrix (P.map (X 0)) = complexGaussianRealCovariance C₁ := by
    ext a b
    rw [covMatrix_map_apply hLpX a b]
    have ha_mem : MemLp (fun ω ↦ X 0 ω a) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hLpX
    have hb_mem : MemLp (fun ω ↦ X 0 ω b) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hLpX
    have ha0 : ∫ ω, X 0 ω a ∂P = 0 := by
      change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) a) (X 0 ω) ∂P = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hLpX.integrable one_le_two),
        hmeanX, map_zero]
    have hb0 : ∫ ω, X 0 ω b ∂P = 0 := by
      change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) b) (X 0 ω) ∂P = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm (hLpX.integrable one_le_two),
        hmeanX, map_zero]
    rw [covariance_eq_sub ha_mem hb_mem, ha0, hb0, mul_zero, sub_zero]
    rcases a with _ | _ <;> rcases b with _ | _
    · simp only [complexGaussianRealCovariance_inl_inl, C₁, Matrix.diagonal_apply_eq,
        Complex.one_re]
      simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_re, sq] using
        integral_cos_sq_of_isUniform_two_pi (hφ 0)
    · simp only [complexGaussianRealCovariance_inl_inr, C₁, Matrix.diagonal_apply_eq,
        Complex.one_im, neg_zero, zero_div]
      simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] using integral_cos_mul_sin_of_isUniform_two_pi (hφ 0)
    · simp only [complexGaussianRealCovariance_inr_inl, C₁, Matrix.diagonal_apply_eq,
        Complex.one_im, zero_div]
      have hcs : ∫ ω, Real.sin (φ 0 ω) * Real.cos (φ 0 ω) ∂P = 0 := by
        simpa [mul_comm] using integral_cos_mul_sin_of_isUniform_two_pi (hφ 0)
      simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] using hcs
    · simp only [complexGaussianRealCovariance_inr_inr, C₁, Matrix.diagonal_apply_eq,
        Complex.one_re]
      simpa [X, e, complexToRealUnitEquiv, Complex.exp_ofReal_mul_I_im, sq] using
        integral_sin_sq_of_isUniform_two_pi (hφ 0)
  have hLaw_e :
      HasLaw e (multivariateGaussian 0 (covMatrix (P.map (X 0))))
        (circularComplexGaussianMeasure 1) := by
    refine ⟨e.continuous.measurable.aemeasurable, ?_⟩
    have hproj : Measurable (fun z : Unit → ℂ ↦ z ()) := (continuous_apply ()).measurable
    rw [hcovX, circularComplexGaussianMeasure_def,
      Measure.map_map e.continuous.measurable hproj]
    have hcomp : (e ∘ fun z : Unit → ℂ ↦ z ()) = complexToRealEuclidean Unit := by
      ext z a; rcases a with _ | _ <;> rfl
    rw [hcomp]
    simp [C₁]
  have hclt :=
    (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hindepX hidentX hLpX hLaw_e).continuous_comp e.symm.continuous
  have hY_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable
        (hφ k).aemeasurable).const_mul _
  refine hclt.congr' hY_aem (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun z ↦ ?_)
  · simp [X, hmeanX]
  · simp

end UnitCirclePhaseCLT

/-! ### 3. Circle Wrapping, Addition Invariance, and Disjoint-Pair Independence -/

section CircleWrapAndAddition

/-- Wrap an angle `x : ℝ` modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. -/
def wrapTwoPi (x : ℝ) : ℝ :=
  Int.fract (x / (2 * Real.pi)) * (2 * Real.pi)

/-- Definitional unfolding of `wrapTwoPi`. -/
theorem wrapTwoPi_def (x : ℝ) :
    wrapTwoPi x = Int.fract (x / (2 * Real.pi)) * (2 * Real.pi) := by
  rfl

/-- `wrapTwoPi` is Borel measurable. -/
theorem measurable_wrapTwoPi : Measurable wrapTwoPi := by
  unfold wrapTwoPi
  exact (measurable_fract.comp (measurable_id.div_const _)).mul_const _

/-- `wrapTwoPi x` always lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem wrapTwoPi_mem_Ico (x : ℝ) : wrapTwoPi x ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [wrapTwoPi_def]
  exact ⟨mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le,
    (mul_lt_iff_lt_one_left Real.two_pi_pos).mpr (Int.fract_lt_one _)⟩

/-- `wrapTwoPi x` always lies in `Set.Icc 0 (2 * Real.pi)`. -/
theorem wrapTwoPi_mem_Icc (x : ℝ) : wrapTwoPi x ∈ Set.Icc 0 (2 * Real.pi) :=
  Ico_subset_Icc_self (wrapTwoPi_mem_Ico x)

/-- Wrapping modulo `2 * Real.pi` leaves `Complex.exp ((x : ℂ) * Complex.I)` invariant. -/
@[simp]
theorem cexp_wrapTwoPi_mul_I (x : ℝ) :
    Complex.exp ((wrapTwoPi x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hsub : wrapTwoPi x = x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    rw [wrapTwoPi_def, Int.fract, sub_mul, div_mul_cancel₀ _ h2pi]
  rw [hsub]
  push_cast
  rw [sub_mul, Complex.exp_sub,
    show ((⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I =
      (⌊x / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Modulo-`2π` addition invariance for a uniform phase plus an independent angle:
if `φ` and `ψ` are independent under `P`, `φ ∼ Uniform[0, 2π]`, and `ψ` is `AEMeasurable`,
then `wrapTwoPi (φ + ψ)` is also uniformly distributed on `[0, 2π]`. -/
theorem isUniform_wrapTwoPi_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ ψ : Ω → ℝ}
    (hindep : IndepFun φ ψ P)
    (hφ : pdf.IsUniform φ (Set.Icc 0 (2 * Real.pi)) P) (hψ : AEMeasurable ψ P) :
    pdf.IsUniform (fun ω ↦ wrapTwoPi (φ ω + ψ ω)) (Set.Icc 0 (2 * Real.pi)) P := by
  have := isProbabilityMeasure_of_isUniform_two_pi hφ
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let T : ℝ := 2 * Real.pi
  let mkC : ℝ → AddCircle T := ((↑) : ℝ → AddCircle T)
  let μ₀ : Measure (AddCircle T) := (ENNReal.ofReal T)⁻¹ • volume
  have hmk_meas : Measurable mkC := AddCircle.measurable_mk'
  have hφ_circ : (P.map φ).map mkC = μ₀ := by
    have hmap_eq : P.map φ = (ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Icc 0 T) := by
      rw [hφ.map_eq, ProbabilityTheory.cond, Real.volume_Icc, sub_zero]
    have hmp := (AddCircle.measurePreserving_mk T 0).map_eq
    rw [zero_add] at hmp
    rw [hmap_eq, Measure.map_smul _ hmk_meas.aemeasurable,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, hmp]
  have hsum_circ : P.map (fun ω ↦ mkC (φ ω + ψ ω)) = μ₀ := by
    let g : ℝ × ℝ → AddCircle T := fun p ↦ mkC (p.1 + p.2)
    have hg_meas : Measurable g :=
      (AddCircle.continuous_mk' T).measurable.comp continuous_add.measurable
    have hprod_eq : P.map (fun ω ↦ mkC (φ ω + ψ ω)) =
        ((P.map φ).prod (P.map ψ)).map g := by
      have hcomp : (fun ω ↦ mkC (φ ω + ψ ω)) = g ∘ fun ω ↦ (φ ω, ψ ω) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        (hφ.aemeasurable.prodMk hψ), hindep.map_prod_eq_prod_map_map hφ.aemeasurable hψ]
    rw [hprod_eq]
    have : IsProbabilityMeasure (P.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map ψ) :=
      (Measure.isProbabilityMeasure_map_iff hψ).mpr inferInstance
    ext S hS
    rw [Measure.map_apply hg_meas hS, Measure.prod_apply_symm (measurableSet_preimage hg_meas hS)]
    have hinner (y : ℝ) : (P.map φ) ((fun x : ℝ ↦ (x, y)) ⁻¹' (g ⁻¹' S)) = μ₀ S := by
      let S_y : Set (AddCircle T) := (fun z : AddCircle T ↦ mkC y + z) ⁻¹' S
      have hS_y : MeasurableSet S_y := measurableSet_preimage (measurable_const_add (mkC y)) hS
      have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹' (g ⁻¹' S)) = mkC ⁻¹' S_y := by
        ext x
        simp only [Set.mem_preimage, g, S_y]
        rw [show mkC (x + y) = mkC y + mkC x by
          dsimp only [mkC]; rw [AddCircle.coe_add, add_comm]]
      rw [hpre, ← Measure.map_apply hmk_meas hS_y, hφ_circ]
      simp only [μ₀, S_y, smul_apply, smul_eq_mul, measure_preimage_add]
    rw [lintegral_congr hinner, lintegral_const, measure_univ, mul_one]
  let unwrapIco : AddCircle T → ℝ := fun z ↦ (AddCircle.equivIco T 0 z : ℝ)
  let unwrapIoc : AddCircle T → ℝ := fun z ↦ (AddCircle.equivIoc T 0 z : ℝ)
  have hunwrap_ico_meas : Measurable unwrapIco :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco T 0).measurable
  have hunwrap_ioc_meas : Measurable unwrapIoc :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc T 0).measurable
  have hcomp_wrap : (fun ω ↦ wrapTwoPi (φ ω + ψ ω)) = unwrapIco ∘ fun ω ↦ mkC (φ ω + ψ ω) := by
    ext ω
    dsimp only [Function.comp_apply, unwrapIco, mkC, T]
    change wrapTwoPi (φ ω + ψ ω) =
      (AddCircle.equivIco (2 * Real.pi) 0 (QuotientAddGroup.mk (φ ω + ψ ω)) : ℝ)
    rw [AddCircle.coe_equivIco_mk_apply, wrapTwoPi_def]
  have hzero_vol : (volume : Measure (AddCircle T)) {0} = 0 := by
    rw [AddCircle.add_projection_respects_measure T 0 (measurableSet_singleton 0), zero_add]
    refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := T))
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hT_mem : T ∈ Set.Ioc 0 (0 + T) := ⟨by simpa only [zero_add] using hT.out, by linarith⟩
    have hx_mem : x ∈ Set.Ioc 0 (0 + T) := by simpa only [zero_add] using hx.2
    have hmk_T : mkC T = 0 := AddCircle.coe_period T
    have heq : mkC x = mkC T := hx.1.trans hmk_T.symm
    exact Set.mem_singleton_iff.mpr ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hx_mem hT_mem).mp heq)
  have hae_eq : unwrapIco =ᵐ[μ₀] unwrapIoc := by
    have hμ₀_zero : μ₀ {0} = 0 := by simp [μ₀, hzero_vol]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hμ₀_zero
    rw [Set.mem_ofPred_eq] at hz
    rw [Set.mem_singleton_iff]
    by_contra hz_ne
    apply hz
    let y : ℝ := unwrapIco z
    have hy_coe : y ∈ Set.Ico 0 (0 + T) := by
      simpa only [zero_add] using (AddCircle.equivIco T 0 z).property
    have hy_mk : mkC y = z := AddCircle.coe_equivIco
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hz_ne
      rw [← hy_mk, hy0]
      dsimp only [mkC]
      exact AddCircle.coe_zero T
    have hy_pos : 0 < y := lt_of_le_of_ne hy_coe.1 hy_ne.symm
    have hy_ioc : y ∈ Set.Ioc 0 (0 + T) := ⟨hy_pos, hy_coe.2.le⟩
    change unwrapIco z = unwrapIoc z
    dsimp only [unwrapIco, unwrapIoc]
    rw [← hy_mk]
    dsimp only [mkC]
    rw [AddCircle.equivIco_coe_eq hy_coe, AddCircle.equivIoc_coe_eq hy_ioc]
  have hmap_ioc :
      (volume : Measure (AddCircle T)).map unwrapIoc = volume.restrict (Set.Ioc 0 T) := by
    have hcomp_eq : unwrapIoc = Subtype.val ∘ AddCircle.measurableEquivIoc T 0 := rfl
    have hmp := (AddCircle.measurePreserving_equivIoc T (a := 0)).map_eq
    rw [hcomp_eq, ← Measure.map_map measurable_subtypeVal
      (AddCircle.measurableEquivIoc T 0).measurable]
    change ((volume : Measure (AddCircle T)).map (AddCircle.equivIoc T 0)).map Subtype.val = _
    rw [hmp, map_comap_subtypeVal (by simpa only [zero_add] using measurableSet_Ioc),
      zero_add]
  have hsum_meas : AEMeasurable (fun ω ↦ mkC (φ ω + ψ ω)) P :=
    hmk_meas.comp_aemeasurable (hφ.aemeasurable.add hψ)
  refine ⟨measurable_wrapTwoPi.comp_aemeasurable (hφ.aemeasurable.add hψ), ?_⟩
  rw [hcomp_wrap, ← AEMeasurable.map_map_of_aemeasurable hunwrap_ico_meas.aemeasurable hsum_meas,
    hsum_circ, Measure.map_congr hae_eq,
    show μ₀.map unwrapIoc =
        (ENNReal.ofReal T)⁻¹ • (volume : Measure (AddCircle T)).map unwrapIoc from
      Measure.map_smul _ hunwrap_ioc_meas.aemeasurable,
    hmap_ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ProbabilityTheory.cond, Real.volume_Icc, sub_zero]

/-- Right-symmetric version of `isUniform_wrapTwoPi_add`: if `φ` and `ψ` are independent under
`P`, `φ` is `AEMeasurable`, and `ψ ∼ Uniform[0, 2π]`, then `wrapTwoPi (φ + ψ)` is uniformly
distributed on `[0, 2π]`. -/
theorem isUniform_wrapTwoPi_add_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ ψ : Ω → ℝ}
    (hindep : IndepFun φ ψ P) (hφ : AEMeasurable φ P)
    (hψ : pdf.IsUniform ψ (Set.Icc 0 (2 * Real.pi)) P) :
    pdf.IsUniform (fun ω ↦ wrapTwoPi (φ ω + ψ ω)) (Set.Icc 0 (2 * Real.pi)) P := by
  simpa [add_comm] using isUniform_wrapTwoPi_add hindep.symm hψ hφ

/-- Selecting disjoint pairs `(X (idx₁ i), X (idx₂ i))` from an `iIndepFun` family yields an
`iIndepFun` family of pairs. -/
theorem iIndepFun.prodMk_of_disjoint
    {κ ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {X : κ → Ω → β} (hindep : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) (idx₁ idx₂ : ι → κ)
    (h₁ : Function.Injective idx₁) (h₂ : Function.Injective idx₂)
    (hdisj : ∀ i j, idx₁ i ≠ idx₂ j) :
    iIndepFun (fun i ω ↦ (X (idx₁ i) ω, X (idx₂ i) ω)) P := by
  classical
  let Y : κ → Ω → β := fun k ↦ (hXm k).mk (X k)
  have hYm : ∀ k, Measurable (Y k) := fun k ↦ (hXm k).measurable_mk
  have hYae : ∀ k, X k =ᵐ[P] Y k := fun k ↦ (hXm k).ae_eq_mk
  have hY_indep : iIndepFun Y P := hindep.congr hYae
  let rect : Set (Set (β × β)) :=
    Set.image2 (· ×ˢ ·) {A : Set β | MeasurableSet A} {B : Set β | MeasurableSet B}
  let pair : ι → Ω → β × β := fun i ω ↦ (Y (idx₁ i) ω, Y (idx₂ i) ω)
  let piSets : ι → Set (Set Ω) := fun i ↦ Set.preimage (pair i) '' rect
  have h_pi (i : ι) : IsPiSystem (piSets i) := isPiSystem_prod.comap (pair i)
  have h_gen (i : ι) :
      MeasurableSpace.comap (pair i) inferInstance = MeasurableSpace.generateFrom (piSets i) := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have h_le (i : ι) : MeasurableSpace.comap (pair i) inferInstance ≤ ‹_› :=
    ((hYm (idx₁ i)).prodMk (hYm (idx₂ i))).comap_le
  have h_ind_sets : iIndepSets piSets P := by
    rw [iIndepSets_iff]
    intro s f hf
    have hmem (i : ι) (hi : i ∈ s) :
        ∃ A B : Set β, MeasurableSet A ∧ MeasurableSet B ∧
          f i = (Y (idx₁ i) ⁻¹' A) ∩ (Y (idx₂ i) ⁻¹' B) := by
      rcases hf i hi with ⟨R, ⟨A, hA, B, hB, rfl⟩, hfi⟩
      exact ⟨A, B, hA, hB, hfi.symm⟩
    let A : ι → Set β := fun i ↦
      if hi : i ∈ s then (hmem i hi).choose else Set.univ
    let B : ι → Set β := fun i ↦
      if hi : i ∈ s then (hmem i hi).choose_spec.choose else Set.univ
    have hA_meas (i : ι) : MeasurableSet (A i) := by
      by_cases hi : i ∈ s
      · simpa [A, hi] using (hmem i hi).choose_spec.choose_spec.1
      · simp [A, hi]
    have hB_meas (i : ι) : MeasurableSet (B i) := by
      by_cases hi : i ∈ s
      · simpa [B, hi] using (hmem i hi).choose_spec.choose_spec.2.1
      · simp [B, hi]
    have hf_eq (i : ι) (hi : i ∈ s) :
        f i = (Y (idx₁ i) ⁻¹' A i) ∩ (Y (idx₂ i) ⁻¹' B i) := by
      simpa [A, B, hi] using (hmem i hi).choose_spec.choose_spec.2.2
    have h_f_meas (i : ι) (hi : i ∈ s) :
        P (f i) = P (Y (idx₁ i) ⁻¹' A i) * P (Y (idx₂ i) ⁻¹' B i) := by
      rw [hf_eq i hi]
      exact (hY_indep.indepFun (hdisj i i)).measure_inter_preimage_eq_mul (A i) (B i)
        (hA_meas i) (hB_meas i)
    let e : s × Bool → κ := fun p ↦ if p.2 then idx₂ p.1.val else idx₁ p.1.val
    have he_inj : Function.Injective e := by
      rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ heq
      cases b₁ <;> cases b₂
      · simp only [e, Bool.false_eq_true, ↓reduceIte] at heq
        exact Prod.ext (Subtype.ext (h₁ heq)) rfl
      · simp only [e, Bool.false_eq_true, ↓reduceIte] at heq
        exact False.elim (hdisj i₁ i₂ heq)
      · simp only [e, Bool.false_eq_true, ↓reduceIte] at heq
        exact False.elim (hdisj i₂ i₁ heq.symm)
      · simp only [e, ↓reduceIte] at heq
        exact Prod.ext (Subtype.ext (h₂ heq)) rfl
    let S : s × Bool → Set Ω := fun p ↦
      if p.2 then Y (idx₂ p.1.val) ⁻¹' B p.1.val else Y (idx₁ p.1.val) ⁻¹' A p.1.val
    have hS_meas (p : s × Bool) :
        MeasurableSet[MeasurableSpace.comap (Y (e p)) inferInstance] (S p) := by
      cases hp : p.2
      · refine ⟨A p.1.val, hA_meas p.1.val, ?_⟩
        simp [e, S, hp]
      · refine ⟨B p.1.val, hB_meas p.1.val, ?_⟩
        simp [e, S, hp]
    have hinter_eq : (⋂ i ∈ s, f i) = ⋂ p : s × Bool, S p := by
      ext ω
      simp only [Set.mem_iInter, Prod.forall]
      constructor
      · intro h i b
        have hfi : ω ∈ f i.val := h i.val i.property
        rw [hf_eq i.val i.property] at hfi
        cases b
        · simpa [S] using hfi.1
        · simpa [S] using hfi.2
      · intro h i hi
        rw [hf_eq i hi]
        exact ⟨by simpa [S] using h ⟨i, hi⟩ false, by simpa [S] using h ⟨i, hi⟩ true⟩
    have hpair_prod :
        (∏ p : s × Bool, P (S p)) = ∏ i ∈ s, P (f i) := by
      rw [Fintype.prod_prod_type, ← Finset.prod_coe_sort s fun i ↦ P (f i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.prod_bool, h_f_meas i.val i.property, mul_comm]
      simp [S]
    rw [hinter_eq, (hY_indep.precomp he_inj).meas_iInter hS_meas, hpair_prod]
  have hpair_indep : iIndepFun pair P :=
    (iIndepFun_iff_iIndep _ pair P).mpr (iIndepSets.iIndep h_le piSets h_pi h_gen h_ind_sets)
  refine hpair_indep.congr fun i ↦ ?_
  exact (hYae (idx₁ i)).symm.prodMk (hYae (idx₂ i)).symm

/-- Wrapping sums of independent paired angles preserves mutual independence (`iIndepFun`). -/
theorem iIndepFun_wrapTwoPi_add
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ ψ : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (φ i ω, ψ i ω)) P) :
    iIndepFun (fun i ω ↦ wrapTwoPi (φ i ω + ψ i ω)) P :=
  hindep.comp (fun _ p ↦ wrapTwoPi (p.1 + p.2))
    (fun _ ↦ measurable_wrapTwoPi.comp (measurable_fst.add measurable_snd))

/-- Modulo-`2π` wrapped sums of disjointly indexed entries of an `iIndepFun` angle family remain
mutually independent (`iIndepFun`). -/
theorem iIndepFun_wrapTwoPi_add_of_disjoint
    {κ ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → ℝ}
    (hindep : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P)
    (idx₁ idx₂ : ι → κ) (h₁ : Function.Injective idx₁) (h₂ : Function.Injective idx₂)
    (hdisj : ∀ i j, idx₁ i ≠ idx₂ j) :
    iIndepFun (fun i ω ↦ wrapTwoPi (X (idx₁ i) ω + X (idx₂ i) ω)) P :=
  iIndepFun_wrapTwoPi_add (hindep.prodMk_of_disjoint hXm idx₁ idx₂ h₁ h₂ hdisj)

end CircleWrapAndAddition

end ProbabilityTheory
