module

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Mercer Hermitian Contraction Kernels and `L^2` Integral Operators

This module develops bounded real multiplication operators on `Lp ℂ 2 μ`, the predicate
`ProbabilityTheory.IsMercerContractionKernel` characterizing locally continuous Hermitian
positive-semidefinite contraction kernels on proper metric Borel spaces, pointwise diagonal and
Cauchy–Schwarz estimates, diagonal domination from factorized almost-everywhere `L^2` bounds, the
canonical positive contraction operator `ProbabilityTheory.mercerKernelOp` on `Lp ℂ 2 μ`, and the
unconditional zero-kernel and rank-one Hermite ground-state kernel instances under standard Lean
axioms.

## Main declarations

* `ProbabilityTheory.l2BoundedRealMul`, `ProbabilityTheory.isSelfAdjoint_l2BoundedRealMul`,
  `ProbabilityTheory.norm_l2BoundedRealMul_le`, `ProbabilityTheory.l2BoundedRealMul_comp`,
  `ProbabilityTheory.eq_zero_of_l2BoundedRealMul_comp_eq_self`,
  `ProbabilityTheory.isUnit_one_sub_l2BoundedRealMul_comp`.
* `ProbabilityTheory.IsMercerContractionKernel`,
  `ProbabilityTheory.isMercerContractionKernel_iff`,
  `ProbabilityTheory.IsMercerContractionKernel.im_diag_eq_zero`,
  `ProbabilityTheory.IsMercerContractionKernel.re_diag_nonneg`,
  `ProbabilityTheory.IsMercerContractionKernel.norm_sq_le_re_diag_mul`,
  `ProbabilityTheory.IsMercerContractionKernel.ae_diag_le_of_ae_prod_le`.
* `ProbabilityTheory.mercerKernelOp`, `ProbabilityTheory.isPositive_mercerKernelOp`,
  `ProbabilityTheory.norm_mercerKernelOp_le_one`,
  `ProbabilityTheory.coeFn_mercerKernelOp_of_isBounded_support`.
* `ProbabilityTheory.isMercerContractionKernel_zero`,
  `ProbabilityTheory.hermiteGroundState`, `ProbabilityTheory.hermiteGroundKernel`,
  `ProbabilityTheory.isMercerContractionKernel_hermiteGroundKernel`.

## References

* Tom Claeys, Guilherme L. F. Silva, *Deformations of biorthogonal ensembles and universality*,
  arXiv:2411.15830 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexInnerProductSpace ENNReal NNReal Topology

universe u

namespace ProbabilityTheory

/-! ### 1. Bounded real multiplication operators on `Lp ℂ 2 μ` -/

section BoundedRealMul

variable {X : Type u} [MeasurableSpace X]

/-- Canonical bounded multiplication operator on `Lp ℂ 2 μ` associated with a real-valued function
`φ : X → ℝ`, equal to `Lp.mulOp` when `x ↦ (φ x : ℂ)` belongs to `L^∞(μ)` and `0` otherwise. -/
def l2BoundedRealMul (μ : Measure X) (φ : X → ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun x ↦ (φ x : ℂ)) ∞ μ then
    Lp.mulOp (E := ℂ) (p := 2) (MemLp.toLp (fun x ↦ (φ x : ℂ)) h)
  else 0

/-- Defining equation for `ProbabilityTheory.l2BoundedRealMul`. -/
theorem l2BoundedRealMul_def (μ : Measure X) (φ : X → ℝ) :
    l2BoundedRealMul μ φ = by
      classical
      exact if h : MemLp (fun x ↦ (φ x : ℂ)) ∞ μ then
        Lp.mulOp (E := ℂ) (p := 2) (MemLp.toLp (fun x ↦ (φ x : ℂ)) h)
      else 0 := by
  unfold l2BoundedRealMul; rfl

private lemma memLp_top_of_bdd {μ : Measure X} {φ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    MemLp (fun x ↦ (φ x : ℂ)) ∞ μ :=
  memLp_top_of_bound (μ := μ)
    (Complex.continuous_ofReal.measurable.comp hφ_meas).aestronglyMeasurable
    hφ_bdd.choose (Eventually.of_forall fun x ↦ by
      simpa [Complex.norm_real] using hφ_bdd.choose_spec x)

/-- Pointwise a.e. action of `l2BoundedRealMul μ φ` for a bounded Borel multiplier `φ`. -/
theorem coeFn_l2BoundedRealMul {μ : Measure X} {φ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) (f : Lp ℂ 2 μ) :
    (l2BoundedRealMul μ φ f : X → ℂ) =ᵐ[μ] fun x ↦ (φ x : ℂ) * f x := by
  have hmem := memLp_top_of_bdd (μ := μ) hφ_meas hφ_bdd
  rw [l2BoundedRealMul_def, dite_eq_left_of_eq_true (eq_true hmem)]
  filter_upwards [Lp.coeFn_mulOp (E := ℂ) (p := 2) (MemLp.toLp _ hmem) f,
    MemLp.coeFn_toLp hmem] with x hx hsym
  rw [hx, hsym, smul_eq_mul]

@[simp]
theorem l2BoundedRealMul_zero (μ : Measure X) : l2BoundedRealMul μ 0 = 0 := by
  ext f; simp only [zero_apply]
  filter_upwards [coeFn_l2BoundedRealMul (μ := μ) (φ := 0) measurable_const
    ⟨0, fun _ ↦ by simp⟩ f, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
  rw [h1, h2]; simp

@[simp]
theorem l2BoundedRealMul_one (μ : Measure X) : l2BoundedRealMul μ 1 = 1 := by
  ext f
  filter_upwards [coeFn_l2BoundedRealMul (μ := μ) (φ := 1) measurable_const
    ⟨1, fun _ ↦ by simp⟩ f] with x h1
  simp [h1]

/-- Multiplicativity `l2BoundedRealMul μ φ ∘L l2BoundedRealMul μ ψ = l2BoundedRealMul μ (φ * ψ)`
for bounded Borel multipliers. -/
theorem l2BoundedRealMul_comp {μ : Measure X} {φ ψ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C : ℝ, ∀ x, |ψ x| ≤ C) :
    l2BoundedRealMul μ φ ∘L l2BoundedRealMul μ ψ = l2BoundedRealMul μ (φ * ψ) := by
  have hmul : ∃ C : ℝ, ∀ x, |(φ * ψ) x| ≤ C :=
    ⟨max hφ_bdd.choose 0 * max hψ_bdd.choose 0, fun x ↦ by
      simp only [Pi.mul_apply, abs_mul]
      exact mul_le_mul ((hφ_bdd.choose_spec x).trans (le_max_left _ _))
        ((hψ_bdd.choose_spec x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩
  ext f
  filter_upwards [coeFn_l2BoundedRealMul hφ_meas hφ_bdd (l2BoundedRealMul μ ψ f),
    coeFn_l2BoundedRealMul hψ_meas hψ_bdd f,
    coeFn_l2BoundedRealMul (hφ_meas.mul hψ_meas) hmul f] with x h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, Pi.mul_apply, Complex.ofReal_mul] at h1 h3 ⊢
  rw [h1, h2, h3, mul_assoc]

/-- Additivity `l2BoundedRealMul μ (φ + ψ) = l2BoundedRealMul μ φ + l2BoundedRealMul μ ψ`
for bounded Borel multipliers. -/
theorem l2BoundedRealMul_add {μ : Measure X} {φ ψ : X → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C : ℝ, ∀ x, |ψ x| ≤ C) :
    l2BoundedRealMul μ (φ + ψ) = l2BoundedRealMul μ φ + l2BoundedRealMul μ ψ := by
  have hadd : ∃ C : ℝ, ∀ x, |(φ + ψ) x| ≤ C :=
    ⟨hφ_bdd.choose + hψ_bdd.choose, fun x ↦
      (abs_add_le _ _).trans (add_le_add (hφ_bdd.choose_spec x) (hψ_bdd.choose_spec x))⟩
  ext f
  filter_upwards [coeFn_l2BoundedRealMul (hφ_meas.add hψ_meas) hadd f,
    Lp.coeFn_add (l2BoundedRealMul μ φ f) (l2BoundedRealMul μ ψ f),
    coeFn_l2BoundedRealMul hφ_meas hφ_bdd f,
    coeFn_l2BoundedRealMul hψ_meas hψ_bdd f] with x h1 h2 h3 h4
  simp only [add_apply, Pi.add_apply, Complex.ofReal_add] at h1 h2 ⊢
  rw [h1, h2, h3, h4, add_mul]

/-- Every real multiplication operator `l2BoundedRealMul μ φ` on `Lp ℂ 2 μ` is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_l2BoundedRealMul (μ : Measure X) (φ : X → ℝ) :
    IsSelfAdjoint (l2BoundedRealMul μ φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g; rw [l2BoundedRealMul_def]
  by_cases hmem : MemLp (fun x ↦ (φ x : ℂ)) ∞ μ
  · rw [dite_eq_left_of_eq_true (eq_true hmem), L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_mulOp (E := ℂ) (p := 2) (MemLp.toLp _ hmem) f,
      Lp.coeFn_mulOp (E := ℂ) (p := 2) (MemLp.toLp _ hmem) g,
      MemLp.coeFn_toLp hmem] with x hxf hxg hφx
    simp only [ContinuousLinearMap.coe_coe]
    rw [hxf, hxg, hφx, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, map_mul]; ring
  · rw [dite_eq_right_of_eq_false (eq_false hmem)]; simp

/-- Operator-norm bound `‖l2BoundedRealMul μ φ‖ ≤ C` when `0 ≤ C` and `∀ x, |φ x| ≤ C`. -/
theorem norm_l2BoundedRealMul_le (μ : Measure X) {φ : X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ x, |φ x| ≤ C) :
    ‖l2BoundedRealMul μ φ‖ ≤ C := by
  rw [l2BoundedRealMul_def]
  by_cases hmem : MemLp (fun x ↦ (φ x : ℂ)) ∞ μ
  · rw [dite_eq_left_of_eq_true (eq_true hmem)]
    refine (Lp.norm_mulOp_le (E := ℂ) (p := 2) (MemLp.toLp _ hmem)).trans ?_
    rw [Lp.norm_toLp (fun x ↦ (φ x : ℂ)) hmem, eLpNorm_exponent_top]
    · exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound
        (Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hφ x))
    · exact hmem.aestronglyMeasurable
  · rw [dite_eq_right_of_eq_false (eq_false hmem)]; simpa using hC

private lemma integral_norm_sq_eq_lp_norm_sq {μ : Measure X} (g : Lp ℂ 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ‖g‖ ^ 2 := by
  have h1 : (inner ℂ g g).re = ‖g‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (inner ℂ g g).re = ∫ x, (starRingEnd ℂ (g x) * g x).re ∂μ := by
    rw [L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [RCLike.inner_apply, mul_comm]))
  rw [← h1, h2]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.conj_mul]; norm_cast

private lemma integral_norm_sq_eq_toLp_norm_sq {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_eq_lp_norm_sq (hf.toLp f)]
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx using by rw [hx])

/-- If `‖T‖ ≤ 1` on `Lp ℂ 2 μ` and a Borel multiplier `s : X → ℝ` takes values in `[0, 1]` with
`s x < 1` for `μ`-a.e. `x`, then `S (T (S f)) = f` implies `f = 0`. -/
theorem eq_zero_of_l2BoundedRealMul_comp_eq_self {μ : Measure X}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : ‖T‖ ≤ 1)
    {s : X → ℝ} (hs_meas : Measurable s) (hs_mem : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (hs_lt : ∀ᵐ x ∂μ, s x < 1) {f : Lp ℂ 2 μ}
    (hf : l2BoundedRealMul μ s (T (l2BoundedRealMul μ s f)) = f) :
    f = 0 := by
  let S := l2BoundedRealMul μ s
  have hs_bdd (x : X) : |s x| ≤ 1 := by rw [abs_of_nonneg (hs_mem x).1]; exact (hs_mem x).2
  have hS_norm : ‖S‖ ≤ 1 := norm_l2BoundedRealMul_le μ zero_le_one hs_bdd
  have hSf_le : ‖S f‖ ≤ ‖f‖ := (S.le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hS_norm (norm_nonneg f)).trans (one_mul _).le)
  have hf_le : ‖f‖ ≤ ‖S f‖ := by
    calc ‖f‖ = ‖S (T (S f))‖ := by rw [hf]
      _ ≤ ‖S‖ * ‖T (S f)‖ := S.le_opNorm _
      _ ≤ 1 * (1 * ‖S f‖) := mul_le_mul hS_norm ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = ‖S f‖ := by ring
  have hint_f : Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ := by
    simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hint_Sf : Integrable (fun x : X ↦ ‖(S f : X → ℂ) x‖ ^ 2) μ := by
    simpa using (Lp.memLp (S f)).integrable_norm_pow two_ne_zero
  have hdiff_int : Integrable (fun x ↦ (1 - s x ^ 2) * ‖f x‖ ^ 2) μ :=
    hint_f.mono' (((measurable_const.sub (hs_meas.pow_const 2)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable f).norm.pow 2)) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr
        (by nlinarith [(hs_mem x).1, (hs_mem x).2])) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))
  have hint0 : ∫ x, (1 - s x ^ 2) * ‖f x‖ ^ 2 ∂μ = 0 := by
    rw [← integral_congr_ae (show (fun x ↦ ‖f x‖ ^ 2 - ‖(S f : X → ℂ) x‖ ^ 2) =ᵐ[μ] _ from by
      filter_upwards [coeFn_l2BoundedRealMul hs_meas ⟨1, hs_bdd⟩ f] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring),
      integral_sub hint_f hint_Sf, integral_norm_sq_eq_lp_norm_sq f,
      integral_norm_sq_eq_lp_norm_sq (S f), le_antisymm hSf_le hf_le, sub_self]
  ext1; filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
    mul_nonneg (sub_nonneg.mpr (by nlinarith [(hs_mem x).1, (hs_mem x).2])) (sq_nonneg _))
    hdiff_int).mp hint0, hs_lt, Lp.coeFn_zero ℂ 2 μ] with x hx0 hlt h0
  rw [h0, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hx0)).resolve_left
    (sub_pos.mpr (by nlinarith [(hs_mem x).1])).ne'))

private lemma isUnit_one_sub_mul_comm {R : Type*} [Ring R] {a b : R}
    (h : IsUnit (1 - a * b)) : IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨1 - b * a, 1 + b * u.inv * a, ?_, ?_⟩, rfl⟩
  · calc (1 - b * a) * (1 + b * u.inv * a)
        = 1 + b * ((1 - a * b) * u.inv - 1) * a := by noncomm_ring
      _ = 1 + b * (1 - 1) * a := by rw [show (1 - a * b) * u.inv = 1 from hu ▸ u.val_inv]
      _ = 1 := by noncomm_ring
  · calc (1 + b * u.inv * a) * (1 - b * a)
        = 1 + b * (u.inv * (1 - a * b) - 1) * a := by noncomm_ring
      _ = 1 + b * (1 - 1) * a := by rw [show u.inv * (1 - a * b) = 1 from hu ▸ u.inv_val]
      _ = 1 := by noncomm_ring

/-- Woodbury symmetrization identity: `1 - √φ T √φ` is invertible if and only if `1 - φ T` is
invertible. -/
theorem isUnit_one_sub_l2BoundedRealMul_comp {μ : Measure X} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_bdd : ∃ C : ℝ, ∀ x, φ x ≤ C) :
    IsUnit (1 - l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L T ∘L
      l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))) ↔
      IsUnit (1 - l2BoundedRealMul μ φ ∘L T) := by
  let S := l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))
  have hs_bdd : ∃ C : ℝ, ∀ x, |Real.sqrt (φ x)| ≤ C :=
    ⟨Real.sqrt (max hφ_bdd.choose 0), fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((hφ_bdd.choose_spec x).trans (le_max_left _ _))⟩
  have hSS : S * S = l2BoundedRealMul μ φ := by
    change S ∘L S = _; rw [l2BoundedRealMul_comp hφ_meas.sqrt hs_bdd hφ_meas.sqrt hs_bdd]
    congr 1; ext x; exact Real.mul_self_sqrt (hφ_nn x)
  change IsUnit (1 - (S * T) * S) ↔ IsUnit (1 - l2BoundedRealMul μ φ * T); rw [← hSS]
  exact ⟨fun h ↦ mul_assoc S S T ▸ isUnit_one_sub_mul_comm (a := S * T) (b := S) h,
    fun h ↦ isUnit_one_sub_mul_comm (a := S) (b := S * T) (mul_assoc S S T ▸ h)⟩

end BoundedRealMul

/-! ### 2. Mercer Hermitian contraction kernels and pointwise / diagonal bounds -/

section MercerKernel

/-- Locally continuous Hermitian positive-semidefinite contraction kernel `K : X → X → ℂ` on
`(X, μ)`. -/
def IsMercerContractionKernel {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) : Prop :=
  Measurable (Function.uncurry K) ∧
  ContinuousOn (Function.uncurry K) (μ.support ×ˢ μ.support) ∧
  (∀ x ∈ μ.support, ∀ y ∈ μ.support, K y x = starRingEnd ℂ (K x y)) ∧
  (∀ f : X → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → IsBounded (Function.support f) →
    0 ≤ (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ∧
      (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ≤ ∫ x, ‖f x‖ ^ 2 ∂μ)

/-- Defining equation for `ProbabilityTheory.IsMercerContractionKernel`. -/
theorem isMercerContractionKernel_def {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) :
    IsMercerContractionKernel μ K =
      (Measurable (Function.uncurry K) ∧
      ContinuousOn (Function.uncurry K) (μ.support ×ˢ μ.support) ∧
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, K y x = starRingEnd ℂ (K x y)) ∧
      (∀ f : X → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → IsBounded (Function.support f) →
        0 ≤ (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ∧
          (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ≤ ∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  unfold IsMercerContractionKernel; rfl

/-- Unfolding characterization of `ProbabilityTheory.IsMercerContractionKernel`. -/
@[grind =]
theorem isMercerContractionKernel_iff {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : X → X → ℂ} :
    IsMercerContractionKernel μ K ↔
      Measurable (Function.uncurry K) ∧
      ContinuousOn (Function.uncurry K) (μ.support ×ˢ μ.support) ∧
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, K y x = starRingEnd ℂ (K x y)) ∧
      (∀ f : X → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → IsBounded (Function.support f) →
        0 ≤ (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ∧
          (∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * f y ∂μ ∂μ).re ≤ ∫ x, ‖f x‖ ^ 2 ∂μ) := by
  unfold IsMercerContractionKernel; rfl

/-- The diagonal `K x x` of a Mercer contraction kernel has zero imaginary part on `μ.support`. -/
theorem IsMercerContractionKernel.im_diag_eq_zero {X : Type u} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {x : X} (hx : x ∈ μ.support) : (K x x).im = 0 := by
  have hsym := congrArg Complex.im (hK.2.2.1 x hx x hx)
  simp only [Complex.conj_im] at hsym; linarith

private structure IsBddSuppBorel {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X → ℂ) : Prop where
  measurable : Measurable f
  bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  supp_bdd : IsBounded (Function.support f)

private lemma IsBddSuppBorel.add {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) : IsBddSuppBorel (f + g) :=
  ⟨hf.measurable.add hg.measurable, ⟨hf.bdd.choose + hg.bdd.choose, fun x ↦
    (norm_add_le _ _).trans (add_le_add (hf.bdd.choose_spec x) (hg.bdd.choose_spec x))⟩,
    (hf.supp_bdd.union hg.supp_bdd).subset (Function.support_add f g)⟩

private lemma IsBddSuppBorel.smul {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (c : ℂ) {f : X → ℂ} (hf : IsBddSuppBorel f) : IsBddSuppBorel (c • f) :=
  ⟨hf.measurable.const_smul c, ⟨‖c‖ * max hf.bdd.choose 0, fun x ↦ by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hf.bdd.choose_spec x).trans (le_max_left _ _))
      (norm_nonneg c)⟩, hf.supp_bdd.subset fun x hx ↦ by
    by_contra h0; exact hx (by rw [Pi.smul_apply, Function.notMem_support.mp h0, smul_zero])⟩

section ProperMercer

variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}

omit [BorelSpace X] in
private lemma ae_mem_support (μ : Measure X) : ∀ᵐ z ∂μ, z ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private lemma ae_prod_mem_support :
    ∀ᵐ p : X × X ∂(μ.prod μ), p.1 ∈ μ.support ∧ p.2 ∈ μ.support := by
  have hsm := Measure.isClosed_support (μ := μ).measurableSet
  have hpm : MeasurableSet {p : X × X | p.1 ∈ μ.support ∧ p.2 ∈ μ.support} :=
    (hsm.preimage measurable_fst).inter (hsm.preimage measurable_snd)
  rw [Measure.ae_prod_iff_ae_ae hpm]
  filter_upwards [ae_mem_support μ] with u hu
  filter_upwards [ae_mem_support μ] with v hv using ⟨hu, hv⟩

private def sesqForm (μ : Measure X) (K : X → X → ℂ) (f g : X → ℂ) : ℂ :=
  ∫ x, ∫ y, starRingEnd ℂ (f x) * K x y * g y ∂μ ∂μ

private lemma integrable_sesq_prod (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    Integrable (fun p : X × X ↦ starRingEnd ℂ (f p.1) * K p.1 p.2 * g p.2) (μ.prod μ) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    obtain ⟨R₁, hR₁⟩ := hf.supp_bdd.subset_closedBall x₀
    obtain ⟨R₂, hR₂⟩ := hg.supp_bdd.subset_closedBall x₀
    have hc1 := isCompact_closedBall x₀ R₁; have hc2 := isCompact_closedBall x₀ R₂
    obtain ⟨M_K, hM_K⟩ := ((hc1.inter_right Measure.isClosed_support).prod
      (hc2.inter_right Measure.isClosed_support)).exists_bound_of_continuousOn
      (hK.2.1.mono fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)
    let C_tot : ℝ := max hf.bdd.choose 0 * max M_K 0 * max hg.bdd.choose 0
    have hdom : Integrable
        ((closedBall x₀ R₁ ×ˢ closedBall x₀ R₂).indicator fun _ : X × X ↦ C_tot) (μ.prod μ) :=
      (integrableOn_const (by
        rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top hc1.measure_lt_top hc2.measure_lt_top).ne)).integrable_indicator
        (measurableSet_closedBall.prod measurableSet_closedBall)
    refine hdom.mono' ((((Complex.conjCLE.continuous.measurable.comp hf.measurable).comp
      measurable_fst).mul hK.1).mul (hg.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [ae_prod_mem_support (μ := μ)] with p hp
    by_cases hp1 : p.1 ∈ Function.support f
    · by_cases hp2 : p.2 ∈ Function.support g
      · have hmem : p ∈ closedBall x₀ R₁ ×ˢ closedBall x₀ R₂ := ⟨hR₁ hp1, hR₂ hp2⟩
        simp only [hmem, indicator_of_mem, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (mul_le_mul ((hf.bdd.choose_spec p.1).trans (le_max_left _ _))
            ((hM_K p ⟨⟨hR₁ hp1, hp.1⟩, ⟨hR₂ hp2, hp.2⟩⟩).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))
          ((hg.bdd.choose_spec p.2).trans (le_max_left _ _))
          (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      · rw [Function.notMem_support.mp hp2, mul_zero, norm_zero]
        by_cases hm : p ∈ closedBall x₀ R₁ ×ˢ closedBall x₀ R₂ <;> simp [hm, C_tot, mul_nonneg]
    · rw [Function.notMem_support.mp hp1, map_zero, zero_mul, zero_mul, norm_zero]
      by_cases hm : p ∈ closedBall x₀ R₁ ×ˢ closedBall x₀ R₂ <;> simp [hm, C_tot, mul_nonneg]
  · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun p ↦ (hX ⟨p.1⟩).elim)

private lemma sesqForm_eq_prod (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    sesqForm μ K f g = ∫ p : X × X, starRingEnd ℂ (f p.1) * K p.1 p.2 * g p.2 ∂(μ.prod μ) :=
  (integral_prod _ (integrable_sesq_prod hK hf hg)).symm

private lemma sesqForm_conj_symm (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    sesqForm μ K g f = starRingEnd ℂ (sesqForm μ K f g) := by
  have hint := integrable_sesq_prod hK hg hf
  have hswap : Integrable (fun p : X × X ↦ starRingEnd ℂ (g p.2) * K p.2 p.1 * f p.1)
      (μ.prod μ) := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hint
  rw [sesqForm_eq_prod hK hg hf, sesqForm_eq_prod hK hf hg, ← integral_conj,
    integral_prod_symm _ hint, ← integral_prod _ hswap]
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_mem_support (μ := μ)] with p hp
  simp only [hK.2.2.1 p.1 hp.1 p.2 hp.2, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma sesqForm_add_left (hK : IsMercerContractionKernel μ K)
    {f₁ f₂ g : X → ℂ} (hf₁ : IsBddSuppBorel f₁) (hf₂ : IsBddSuppBorel f₂)
    (hg : IsBddSuppBorel g) :
    sesqForm μ K (f₁ + f₂) g = sesqForm μ K f₁ g + sesqForm μ K f₂ g := by
  rw [sesqForm_eq_prod hK (hf₁.add hf₂) hg, sesqForm_eq_prod hK hf₁ hg,
    sesqForm_eq_prod hK hf₂ hg, ← integral_add (integrable_sesq_prod hK hf₁ hg)
      (integrable_sesq_prod hK hf₂ hg)]
  congr 1; ext p; simp [Pi.add_apply, map_add, add_mul]

private lemma sesqForm_add_right (hK : IsMercerContractionKernel μ K)
    {f g₁ g₂ : X → ℂ} (hf : IsBddSuppBorel f) (hg₁ : IsBddSuppBorel g₁)
    (hg₂ : IsBddSuppBorel g₂) :
    sesqForm μ K f (g₁ + g₂) = sesqForm μ K f g₁ + sesqForm μ K f g₂ := by
  rw [sesqForm_eq_prod hK hf (hg₁.add hg₂), sesqForm_eq_prod hK hf hg₁,
    sesqForm_eq_prod hK hf hg₂, ← integral_add (integrable_sesq_prod hK hf hg₁)
      (integrable_sesq_prod hK hf hg₂)]
  congr 1; ext p; simp [Pi.add_apply, mul_add]

private lemma sesqForm_smul_left (hK : IsMercerContractionKernel μ K) (c : ℂ)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    sesqForm μ K (c • f) g = starRingEnd ℂ c * sesqForm μ K f g := by
  rw [sesqForm_eq_prod hK (hf.smul c) hg, sesqForm_eq_prod hK hf hg, ← integral_const_mul]
  congr 1; ext p; simp [Pi.smul_apply, map_mul, mul_assoc]

private lemma sesqForm_smul_right (hK : IsMercerContractionKernel μ K) (c : ℂ)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    sesqForm μ K f (c • g) = c * sesqForm μ K f g := by
  rw [sesqForm_eq_prod hK hf (hg.smul c), sesqForm_eq_prod hK hf hg, ← integral_const_mul]
  congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

private def ballAvg (μ : Measure X) (z : X) (n : ℕ) : X → ℂ :=
  (ball z (1 / ((n : ℝ) + 1))).indicator fun _ ↦ ((μ.real (ball z (1 / ((n : ℝ) + 1))))⁻¹ : ℂ)

omit [ProperSpace X] [IsLocallyFiniteMeasure μ] in
private lemma isBddSuppBorel_ballAvg (z : X) (n : ℕ) : IsBddSuppBorel (ballAvg μ z n) :=
  ⟨measurable_const.indicator measurableSet_ball,
    ⟨‖((μ.real (ball z (1 / ((n : ℝ) + 1))))⁻¹ : ℂ)‖, fun x ↦ by
      dsimp [ballAvg]; by_cases hx : x ∈ ball z (1 / ((n : ℝ) + 1))
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _⟩,
    (isBounded_ball (x := z) (r := 1 / ((n : ℝ) + 1))).subset fun x hx ↦ by
      by_contra hnot; exact hx (by dsimp [ballAvg]; exact indicator_of_notMem hnot _)⟩

private lemma tendsto_sesqForm_ballAvg (hK : IsMercerContractionKernel μ K)
    {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    Tendsto (fun n : ℕ ↦ sesqForm μ K (ballAvg μ x n) (ballAvg μ y n)) atTop (𝓝 (K x y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := (Metric.tendsto_nhdsWithin_nhds.mp (hK.2.1 (x, y) ⟨hx, hy⟩))
    (ε / 2) (half_pos hε)
  obtain ⟨U₁, hxU₁, hU₁_o, hμU₁⟩ := μ.exists_isOpen_measure_lt_top x
  obtain ⟨U₂, hyU₂, hU₂_o, hμU₂⟩ := μ.exists_isOpen_measure_lt_top y
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hU₁_o x hxU₁
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hU₂_o y hyU₂
  let r₀ := min δ (min r₁ r₂); have hr₀ : 0 < r₀ := lt_min hδ (lt_min hr₁ hr₂)
  refine ⟨Nat.ceil (r₀⁻¹), fun n hn ↦ ?_⟩
  let r := 1 / ((n : ℝ) + 1); have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < r₀ := by
    dsimp [r]; rw [div_lt_iff₀ (by positivity)]
    have h2 := (inv_le_iff_one_le_mul₀' hr₀).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    nlinarith
  have hμB₁ : μ (ball x r) < ∞ := (measure_mono ((ball_subset_ball
    (hr_lt.le.trans (min_le_right _ _))).trans ((ball_subset_ball (min_le_left _ _)).trans
      hsub₁))).trans_lt hμU₁
  have hμB₂ : μ (ball y r) < ∞ := (measure_mono ((ball_subset_ball
    (hr_lt.le.trans (min_le_right _ _))).trans ((ball_subset_ball (min_le_right _ _)).trans
      hsub₂))).trans_lt hμU₂
  have hpos₁ : 0 < μ.real (ball x r) := ENNReal.toReal_pos (pos_iff_ne_zero.mpr fun h0 ↦
    Measure.subset_compl_support_of_isOpen isOpen_ball h0 (mem_ball_self hr_pos) hx).ne' hμB₁.ne
  have hpos₂ : 0 < μ.real (ball y r) := ENNReal.toReal_pos (pos_iff_ne_zero.mpr fun h0 ↦
    Measure.subset_compl_support_of_isOpen isOpen_ball h0 (mem_ball_self hr_pos) hy).ne' hμB₂.ne
  let F_c : X × X → ℂ := (ball x r ×ˢ ball y r).indicator
    fun _ ↦ ((μ.real (ball x r))⁻¹ : ℂ) * K x y * ((μ.real (ball y r))⁻¹ : ℂ)
  have hprod_fin : (μ.prod μ) (ball x r ×ˢ ball y r) ≠ ∞ := by
    rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hμB₁ hμB₂).ne
  have hint_c : Integrable F_c (μ.prod μ) :=
    (integrableOn_const hprod_fin).integrable_indicator
      (measurableSet_ball.prod measurableSet_ball)
  have hint_K := integrable_sesq_prod hK (isBddSuppBorel_ballAvg (μ := μ) x n)
    (isBddSuppBorel_ballAvg (μ := μ) y n)
  have hval_c : ∫ p, F_c p ∂(μ.prod μ) = K x y := by
    rw [integral_indicator (measurableSet_ball.prod measurableSet_ball), setIntegral_const,
      Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, Complex.real_smul]
    simp only [← Measure.real_def, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hpos₁.ne', Complex.ofReal_ne_zero.mpr hpos₂.ne']
  rw [dist_eq_norm, sesqForm_eq_prod hK (isBddSuppBorel_ballAvg (μ := μ) x n)
    (isBddSuppBorel_ballAvg (μ := μ) y n), ← hval_c, ← integral_sub hint_K hint_c]
  have hdom : Integrable ((ball x r ×ˢ ball y r).indicator
      fun _ : X × X ↦ (ε / 2) * (μ.real (ball x r))⁻¹ * (μ.real (ball y r))⁻¹) (μ.prod μ) :=
    (integrableOn_const hprod_fin).integrable_indicator
      (measurableSet_ball.prod measurableSet_ball)
  have hle : ‖∫ p, (starRingEnd ℂ (ballAvg μ x n p.1) * K p.1 p.2 * ballAvg μ y n p.2 - F_c p)
      ∂(μ.prod μ)‖ ≤ ε / 2 := by
    calc _ ≤ ∫ p, ‖starRingEnd ℂ (ballAvg μ x n p.1) * K p.1 p.2 * ballAvg μ y n p.2 - F_c p‖
            ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ p, (ball x r ×ˢ ball y r).indicator
            (fun _ ↦ (ε / 2) * (μ.real (ball x r))⁻¹ * (μ.real (ball y r))⁻¹) p ∂(μ.prod μ) := by
          refine integral_mono_ae (hint_K.sub hint_c).norm hdom ?_
          filter_upwards [ae_prod_mem_support (μ := μ)] with p hp
          by_cases hpB : p ∈ ball x r ×ˢ ball y r
          · dsimp only [ballAvg, F_c]
            rw [indicator_of_mem hpB, indicator_of_mem hpB, indicator_of_mem hpB.1,
              indicator_of_mem hpB.2, map_inv₀, Complex.conj_ofReal,
              show ((μ.real (ball x r))⁻¹ : ℂ) * K p.1 p.2 * ((μ.real (ball y r))⁻¹ : ℂ) -
                ((μ.real (ball x r))⁻¹ : ℂ) * K x y * ((μ.real (ball y r))⁻¹ : ℂ) =
                ((μ.real (ball x r))⁻¹ : ℂ) * (K p.1 p.2 - K x y) *
                  ((μ.real (ball y r))⁻¹ : ℂ) by ring,
              norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hpos₁.le, Real.norm_of_nonneg hpos₂.le, mul_comm (ε / 2)]
            have hc : ‖K p.1 p.2 - K x y‖ < ε / 2 := by
              simpa [Function.uncurry, dist_eq_norm] using @hclose p ⟨hp.1, hp.2⟩ (by
                rw [Prod.dist_eq]
                exact max_lt (hpB.1.trans (hr_lt.trans_le (min_le_left _ _)))
                  (hpB.2.trans (hr_lt.trans_le (min_le_left _ _))))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc.le (inv_nonneg.mpr hpos₁.le))
              (inv_nonneg.mpr hpos₂.le)
          · dsimp only [ballAvg, F_c]
            rw [indicator_of_notMem hpB, indicator_of_notMem hpB, sub_zero]
            by_cases hp1 : p.1 ∈ ball x r
            · rw [indicator_of_notMem (fun h ↦ hpB ⟨hp1, h⟩), mul_zero, norm_zero]
            · rw [indicator_of_notMem hp1, map_zero, zero_mul, zero_mul, norm_zero]
      _ = ε / 2 := by
          rw [integral_indicator (measurableSet_ball.prod measurableSet_ball), setIntegral_const,
            Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
          simp only [← Measure.real_def]; field_simp [hpos₁.ne', hpos₂.ne']
  linarith [half_lt_self hε]

private lemma sesqForm_linear_comb (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) (c₁ c₂ : ℂ) :
    sesqForm μ K (c₁ • f + c₂ • g) (c₁ • f + c₂ • g) =
      starRingEnd ℂ c₁ * (c₁ * sesqForm μ K f f) + starRingEnd ℂ c₁ * (c₂ * sesqForm μ K f g) +
        (starRingEnd ℂ c₂ * (c₁ * sesqForm μ K g f) +
          starRingEnd ℂ c₂ * (c₂ * sesqForm μ K g g)) := by
  rw [sesqForm_add_left hK (hf.smul c₁) (hg.smul c₂) ((hf.smul c₁).add (hg.smul c₂)),
    sesqForm_add_right hK (hf.smul c₁) (hf.smul c₁) (hg.smul c₂),
    sesqForm_add_right hK (hg.smul c₂) (hf.smul c₁) (hg.smul c₂),
    sesqForm_smul_left hK c₁ hf (hf.smul c₁), sesqForm_smul_right hK c₁ hf hf,
    sesqForm_smul_left hK c₁ hf (hg.smul c₂), sesqForm_smul_right hK c₂ hf hg,
    sesqForm_smul_left hK c₂ hg (hf.smul c₁), sesqForm_smul_right hK c₁ hg hf,
    sesqForm_smul_left hK c₂ hg (hg.smul c₂), sesqForm_smul_right hK c₂ hg hg]

private lemma two_point_quadratic_nonneg (hK : IsMercerContractionKernel μ K)
    {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) (c₁ c₂ : ℂ) :
    0 ≤ ‖c₁‖ ^ 2 * (K x x).re + ‖c₂‖ ^ 2 * (K y y).re +
      2 * (starRingEnd ℂ c₁ * K x y * c₂).re := by
  have htot :=
    (((tendsto_sesqForm_ballAvg hK hx hx |>.const_mul c₁).const_mul (starRingEnd ℂ c₁)).add
      ((tendsto_sesqForm_ballAvg hK hx hy |>.const_mul c₂).const_mul (starRingEnd ℂ c₁))).add
    (((tendsto_sesqForm_ballAvg hK hy hx |>.const_mul c₁).const_mul (starRingEnd ℂ c₂)).add
      ((tendsto_sesqForm_ballAvg hK hy hy |>.const_mul c₂).const_mul (starRingEnd ℂ c₂)))
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp htot).congr fun n ↦
    congrArg Complex.re (sesqForm_linear_comb hK (isBddSuppBorel_ballAvg (μ := μ) x n)
      (isBddSuppBorel_ballAvg (μ := μ) y n) c₁ c₂).symm
  have htarget : (starRingEnd ℂ c₁ * (c₁ * K x x) + starRingEnd ℂ c₁ * (c₂ * K x y) +
      (starRingEnd ℂ c₂ * (c₁ * K y x) + starRingEnd ℂ c₂ * (c₂ * K y y))).re =
      ‖c₁‖ ^ 2 * (K x x).re + ‖c₂‖ ^ 2 * (K y y).re + 2 * (starRingEnd ℂ c₁ * K x y * c₂).re := by
    rw [hK.2.2.1 x hx y hy]
    have h1 : starRingEnd ℂ c₁ * (c₁ * K x x) = ((‖c₁‖ ^ 2 : ℝ) : ℂ) * K x x := by
      rw [← mul_assoc, RCLike.conj_mul]; norm_cast
    have h2 : starRingEnd ℂ c₂ * (c₂ * K y y) = ((‖c₂‖ ^ 2 : ℝ) : ℂ) * K y y := by
      rw [← mul_assoc, RCLike.conj_mul]; norm_cast
    rw [h1, h2, show starRingEnd ℂ c₂ * (c₁ * starRingEnd ℂ (K x y)) =
        starRingEnd ℂ (starRingEnd ℂ c₁ * K x y * c₂) by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring,
      show starRingEnd ℂ c₁ * (c₂ * K x y) = starRingEnd ℂ c₁ * K x y * c₂ by ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.conj_re]; ring
  rw [htarget] at hre; refine ge_of_tendsto' hre fun n ↦ ?_
  have hw := ((isBddSuppBorel_ballAvg (μ := μ) x n).smul c₁).add
    ((isBddSuppBorel_ballAvg (μ := μ) y n).smul c₂)
  exact (hK.2.2.2 _ hw.measurable hw.bdd hw.supp_bdd).1

/-- For any Mercer contraction kernel `K` on a proper metric Borel space, `(K x x).re ≥ 0` on
`μ.support`. -/
theorem IsMercerContractionKernel.re_diag_nonneg (hK : IsMercerContractionKernel μ K)
    {x : X} (hx : x ∈ μ.support) : 0 ≤ (K x x).re := by
  simpa using two_point_quadratic_nonneg hK hx hx 1 0

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hq : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b - 2 * t * c) : c ^ 2 ≤ a * b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h := hq ((b + 1) / (2 * c))
    have hm : 2 * ((b + 1) / (2 * c)) * c = b + 1 := by field_simp [hc.ne']
    linarith
  · have h := hq (c / a)
    have hm : (c / a) ^ 2 * a - 2 * (c / a) * c = -(c ^ 2 / a) := by field_simp [ha_pos.ne']; ring
    have hle : 0 ≤ b - c ^ 2 / a := by linarith
    rw [sub_nonneg, div_le_iff₀ ha_pos] at hle; linarith

/-- Pointwise Cauchy–Schwarz inequality `‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re` on `μ.support`. -/
theorem IsMercerContractionKernel.norm_sq_le_re_diag_mul (hK : IsMercerContractionKernel μ K)
    {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    ‖K x y‖ ^ 2 ≤ (K x x).re * (K y y).re := by
  by_cases hzero : K x y = 0
  · rw [hzero, norm_zero, sq, mul_zero]
    exact mul_nonneg (hK.re_diag_nonneg hx) (hK.re_diag_nonneg hy)
  · have hpos : 0 < ‖K x y‖ := norm_pos_iff.mpr hzero
    refine sq_le_mul_of_quad_nonneg (hK.re_diag_nonneg hx) hpos fun t ↦ ?_
    have hq := two_point_quadratic_nonneg hK hx hy (((t : ℂ) / (‖K x y‖ : ℂ)) * K x y) (-1)
    have hc1 : ‖((t : ℂ) / (‖K x y‖ : ℂ)) * K x y‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hpos.ne', sq_abs]
    have hm : starRingEnd ℂ (((t : ℂ) / (‖K x y‖ : ℂ)) * K x y) * K x y * (-1 : ℂ) =
        -(((t * ‖K x y‖ : ℝ) : ℂ)) := by
      rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
        show (t : ℂ) / (‖K x y‖ : ℂ) * starRingEnd ℂ (K x y) * K x y * (-1 : ℂ) =
          -((t : ℂ) / (‖K x y‖ : ℂ)) * (starRingEnd ℂ (K x y) * K x y) by ring, RCLike.conj_mul]
      have hne : (‖K x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp [hne]; rfl
    rw [hc1, norm_neg, norm_one, one_pow, one_mul, hm, Complex.neg_re, Complex.ofReal_re] at hq
    linarith

/-- Diagonal domination from `(μ.prod μ)`-a.e. factorized domination: if `h, w₁, w₂ : X → ℝ` are
nonnegative Borel functions and `√(h u) * ‖K u v‖ * √(h v) ≤ w₁ u * w₂ v` for `μ`-a.e. `u, v`,
then `h u * (K u u).re ≤ w₁ u * w₂ u` for `μ`-a.e. `u`. -/
theorem IsMercerContractionKernel.ae_diag_le_of_ae_prod_le (hK : IsMercerContractionKernel μ K)
    {h w₁ w₂ : X → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ u, 0 ≤ h u)
    (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hw₁_nn : ∀ u, 0 ≤ w₁ u) (hw₂_nn : ∀ v, 0 ≤ w₂ v)
    (hdom : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Real.sqrt (h u) * ‖K u v‖ * Real.sqrt (h v) ≤ w₁ u * w₂ v) :
    ∀ᵐ u ∂μ, h u * (K u u).re ≤ w₁ u * w₂ u := by
  let S_bad : Set (X × X) :=
    {p : X × X | ¬ (Real.sqrt (h p.1) * ‖K p.1 p.2‖ * Real.sqrt (h p.2) ≤ w₁ p.1 * w₂ p.2)}
  have hprod_null : (μ.prod μ) S_bad = 0 := ae_iff.mp ((Measure.ae_prod_iff_ae_ae
    (measurableSet_le (((hh_meas.sqrt.comp measurable_fst).mul hK.1.norm).mul
      (hh_meas.sqrt.comp measurable_snd))
      ((hw₁_meas.comp measurable_fst).mul (hw₂_meas.comp measurable_snd)))).mpr hdom)
  let D_bad : Set X := {u ∈ μ.support | w₁ u * w₂ u < h u * (K u u).re}
  suffices hD_null : μ D_bad = 0 by
    have hnotD : ∀ᵐ u ∂μ, u ∉ D_bad := ae_iff.mpr (by simpa [compl_compl] using hD_null)
    filter_upwards [ae_mem_support μ, hnotD] with u hu hnot
    by_contra hlt; push Not at hlt; exact hnot ⟨hu, hlt⟩
  let QIdx := {q : ℚ × ℚ × ℚ × ℚ //
    0 < (q.1 : ℝ) ∧ 0 < (q.2.1 : ℝ) ∧ (q.2.2.1 : ℝ) * (q.2.2.2 : ℝ) < (q.1 : ℝ) ^ 2 * (q.2.1 : ℝ)}
  let E (q : QIdx) : Set X := μ.support ∩ ({u | (q.val.1 : ℝ) ≤ Real.sqrt (h u)} ∩
    ({u | (q.val.2.1 : ℝ) < (K u u).re} ∩
      ({u | w₁ u ≤ (q.val.2.2.1 : ℝ)} ∩ {u | w₂ u ≤ (q.val.2.2.2 : ℝ)})))
  have hcover : D_bad ⊆ ⋃ q : QIdx, E q := fun u ⟨hu_supp, hu_lt⟩ ↦ by
    have hprod_nn : 0 ≤ w₁ u * w₂ u := mul_nonneg (hw₁_nn u) (hw₂_nn u)
    have hK_pos : 0 < (K u u).re := lt_of_le_of_ne (hK.re_diag_nonneg hu_supp)
      (fun h0 ↦ ne_of_gt (hprod_nn.trans_lt hu_lt) (by rw [← h0, mul_zero]))
    have hrt_lt : Real.sqrt ((w₁ u * w₂ u) / (K u u).re) < Real.sqrt (h u) := by
      have hsq : (w₁ u * w₂ u) / (K u u).re < Real.sqrt (h u) ^ 2 := by
        rw [Real.sq_sqrt (hh_nn u), div_lt_iff₀ hK_pos]; exact hu_lt
      simpa [Real.sqrt_sq (Real.sqrt_nonneg _)] using
        Real.sqrt_lt_sqrt (div_nonneg hprod_nn hK_pos.le) hsq
    obtain ⟨c, hc_lo, hc_hi⟩ := exists_rat_btwn hrt_lt
    have hc_pos : 0 < (c : ℝ) := (Real.sqrt_nonneg _).trans_lt hc_lo
    have hc_sq : w₁ u * w₂ u < (K u u).re * (c : ℝ) ^ 2 := by
      have h1 : Real.sqrt ((w₁ u * w₂ u) / (K u u).re) ^ 2 < (c : ℝ) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hc_pos]; exact hc_lo)
      rw [Real.sq_sqrt (div_nonneg hprod_nn hK_pos.le), div_lt_iff₀ hK_pos] at h1; linarith
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn ((div_lt_iff₀ (sq_pos_of_pos hc_pos)).mpr hc_sq)
    have hr_pos : 0 < (r : ℝ) := (div_nonneg hprod_nn (sq_pos_of_pos hc_pos).le).trans_lt hr_lo
    have hM : w₁ u * w₂ u < (c : ℝ) ^ 2 * (r : ℝ) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hc_pos)] at hr_lo; linarith
    obtain ⟨p, hp_lo, hp_hi⟩ : ∃ p : ℚ, w₁ u < p ∧ (p : ℝ) * w₂ u < (c : ℝ) ^ 2 * (r : ℝ) := by
      rcases eq_or_lt_of_le (hw₂_nn u) with hw0 | hw_pos
      · obtain ⟨p, hp1, _⟩ := exists_rat_btwn (lt_add_one (w₁ u))
        exact ⟨p, hp1, by rw [← hw0, mul_zero]; positivity⟩
      · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn ((lt_div_iff₀ hw_pos).mpr hM)
        exact ⟨p, hp1, (lt_div_iff₀ hw_pos).mp hp2⟩
    have hp_pos : 0 < (p : ℝ) := (hw₁_nn u).trans_lt hp_lo
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn ((lt_div_iff₀' hp_pos).mpr hp_hi)
    exact mem_iUnion.mpr ⟨⟨(c, r, p, q), hc_pos, hr_pos, (lt_div_iff₀' hp_pos).mp hq_hi⟩,
      hu_supp, hc_hi.le, hr_hi, hp_lo.le, hq_lo.le⟩
  refine measure_mono_null hcover (measure_iUnion_null_iff.mpr fun ⟨⟨c, r, p, q_r⟩, hqp⟩ ↦ ?_)
  have hc_pos : 0 < (c : ℝ) := hqp.1
  let r' : ℝ := ((p : ℝ) * (q_r : ℝ) / (c : ℝ) ^ 2 + (r : ℝ)) / 2
  have hcr_div : (p : ℝ) * (q_r : ℝ) / (c : ℝ) ^ 2 < (r : ℝ) :=
    (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mpr (by linarith [hqp.2.2])
  have hpq_lt_r' : (p : ℝ) * (q_r : ℝ) < (c : ℝ) ^ 2 * r' := by
    have h1 : (p : ℝ) * (q_r : ℝ) / (c : ℝ) ^ 2 < r' := by dsimp [r']; linarith
    rw [div_lt_iff₀ (sq_pos_of_pos hc_pos)] at h1; linarith
  let ℬ : Set (Set X) :=
    {U ∈ countableBasis X | ∀ x ∈ U ∩ μ.support, ∀ y ∈ U ∩ μ.support, r' < ‖K x y‖}
  have hℬ_cnt : ℬ.Countable := (countable_countableBasis X).mono fun _ hU ↦ hU.1
  let Eq_set : Set X := E ⟨(c, r, p, q_r), hqp⟩
  have hinter_sub : Eq_set ⊆ ⋃ U ∈ ℬ, (Eq_set ∩ U) := fun u hu ↦ by
    have hnorm_gt : r' < ‖K u u‖ := (by dsimp [r']; linarith : r' < (r : ℝ)).trans
      (hu.2.2.1.trans_le (Complex.re_le_norm _))
    obtain ⟨δ, hδ, hcl⟩ := (Metric.tendsto_nhdsWithin_nhds.mp (hK.2.1 (u, u) ⟨hu.1, hu.1⟩))
      (‖K u u‖ - r') (sub_pos.mpr hnorm_gt)
    obtain ⟨U, hU_b, huU, hU_sub⟩ :=
      (isBasis_countableBasis (α := X)).mem_nhds_iff.mp (Metric.ball_mem_nhds u hδ)
    refine mem_iUnion₂.mpr ⟨U, ⟨hU_b, fun x hx y hy ↦ ?_⟩, hu, huU⟩
    have hc : ‖K x y - K u u‖ < ‖K u u‖ - r' := by
      simpa [Function.uncurry, dist_eq_norm] using @hcl (x, y) ⟨hx.2, hy.2⟩
        (by rw [Prod.dist_eq]; exact max_lt (hU_sub hx.1) (hU_sub hy.1))
    have htri := norm_sub_norm_le (K u u) (K x y); rw [norm_sub_rev] at htri; linarith
  refine measure_mono_null hinter_sub ((measure_biUnion_null_iff hℬ_cnt).mpr fun U hU ↦ ?_)
  by_contra hpos_F
  have hsub_bad : (Eq_set ∩ U) ×ˢ (Eq_set ∩ U) ⊆ S_bad := by
    rintro ⟨x, y⟩ ⟨⟨hxE, hxU⟩, ⟨hyE, hyU⟩⟩; dsimp [S_bad]; push Not
    have hK_xy : r' < ‖K x y‖ := hU.2 x ⟨hxU, hxE.1⟩ y ⟨hyU, hyE.1⟩
    have h1 : w₁ x * w₂ y ≤ (p : ℝ) * (q_r : ℝ) :=
      mul_le_mul hxE.2.2.2.1 hyE.2.2.2.2 (hw₂_nn y) ((hw₁_nn x).trans hxE.2.2.2.1)
    have hr'_pos : 0 < r' := by
      have h3 := ((mul_nonneg (hw₁_nn x) (hw₂_nn y)).trans h1).trans_lt hpq_lt_r'
      nlinarith [sq_pos_of_pos hc_pos]
    have hleft : (c : ℝ) * r' < Real.sqrt (h x) * ‖K x y‖ :=
      mul_lt_mul' hxE.2.1 hK_xy hr'_pos.le (hc_pos.trans_le hxE.2.1)
    have h2 : ((c : ℝ) * r') * (c : ℝ) < (Real.sqrt (h x) * ‖K x y‖) * Real.sqrt (h y) :=
      (mul_le_mul_of_nonneg_left hyE.2.1 (mul_nonneg hc_pos.le hr'_pos.le)).trans_lt
        (mul_lt_mul_of_pos_right hleft (hc_pos.trans_le hyE.2.1))
    nlinarith
  exact ne_of_gt (by rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos_F hpos_F)
    (le_antisymm (hprod_null ▸ measure_mono hsub_bad) bot_le)

/-! ### 3. Canonical `L^2(μ; ℂ)` operator of a Mercer kernel -/

private lemma IsBddSuppBorel.memLp {f : X → ℂ} (hf : IsBddSuppBorel f) : MemLp f 2 μ := by
  by_cases hne : (Function.support f).Nonempty
  · obtain ⟨x₀, _⟩ := hne; obtain ⟨R, hsub⟩ := hf.supp_bdd.subset_closedBall x₀
    refine (memLp_indicator_const (μ := μ) 2
      (measurableSet_closedBall (x := x₀) (ε := R)).nullMeasurableSet (max hf.bdd.choose 0 : ℝ)
      (Or.inr (isCompact_closedBall x₀ R).measure_lt_top.ne)).mono
      hf.measurable.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Function.support f
    · rw [indicator_of_mem (hsub hx), Real.norm_of_nonneg (le_max_right _ _)]
      exact (hf.bdd.choose_spec x).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp hx, norm_zero]; exact norm_nonneg _
  · rw [show f = 0 by ext x; by_contra hx; exact hne ⟨x, hx⟩]; exact MemLp.zero

private lemma norm_sesqForm_le (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    ‖sesqForm μ K f g‖ ≤ ‖(hf.memLp (μ := μ)).toLp f‖ * ‖(hg.memLp (μ := μ)).toLp g‖ := by
  set z : ℂ := sesqForm μ K f g
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le, div_self hnz.ne']
    have huz : starRingEnd ℂ u * z = (‖z‖ : ℂ) := by
      dsimp [u]; rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hnz.ne']; rfl
    have hsq : ‖z‖ ^ 2 ≤ ‖(hf.memLp (μ := μ)).toLp f‖ ^ 2 * ‖(hg.memLp (μ := μ)).toLp g‖ ^ 2 :=
      sq_le_mul_of_quad_nonneg (sq_nonneg _) hnz fun t ↦ by
        let c : ℂ := (t : ℂ) * u
        have hw : IsBddSuppBorel (c • f + (-1 : ℂ) • g) := (hf.smul c).add (hg.smul (-1))
        have hnn : 0 ≤ (sesqForm μ K (c • f + (-1 : ℂ) • g) (c • f + (-1 : ℂ) • g)).re :=
          (hK.2.2.2 _ hw.measurable hw.bdd hw.supp_bdd).1
        rw [sesqForm_linear_comb hK hf hg c (-1), sesqForm_conj_symm hK hf hg] at hnn
        have hc : starRingEnd ℂ c * c = ((t ^ 2 : ℝ) : ℂ) := by
          dsimp [c]; rw [map_mul, Complex.conj_ofReal, show (t : ℂ) * starRingEnd ℂ u *
            ((t : ℂ) * u) = (t : ℂ) ^ 2 * (starRingEnd ℂ u * u) by ring, RCLike.conj_mul, hu_norm]
          push_cast; ring
        have h3 : starRingEnd ℂ c * ((-1 : ℂ) * z) = -(((t * ‖z‖ : ℝ) : ℂ)) := by
          dsimp [c]; rw [map_mul, Complex.conj_ofReal, show (t : ℂ) * starRingEnd ℂ u *
            ((-1 : ℂ) * z) = -(t : ℂ) * (starRingEnd ℂ u * z) by ring, huz]; push_cast; ring
        have h4 : starRingEnd ℂ (-1 : ℂ) * (c * starRingEnd ℂ z) = -(((t * ‖z‖ : ℝ) : ℂ)) := by
          rw [show starRingEnd ℂ (-1 : ℂ) * (c * starRingEnd ℂ z) =
            starRingEnd ℂ (starRingEnd ℂ c * ((-1 : ℂ) * z)) by
              simp only [map_mul, map_neg, map_one, RingHomCompTriple.comp_apply,
                RingHom.id_apply]; ring, h3, map_neg, Complex.conj_ofReal]
        rw [← mul_assoc (starRingEnd ℂ c) c, hc, ← mul_assoc (starRingEnd ℂ (-1 : ℂ)) (-1 : ℂ),
          show starRingEnd ℂ (-1 : ℂ) * (-1 : ℂ) = 1 by simp, one_mul] at hnn
        change 0 ≤ (((t ^ 2 : ℝ) : ℂ) * sesqForm μ K f f + starRingEnd ℂ c * ((-1 : ℂ) * z) +
          (starRingEnd ℂ (-1 : ℂ) * (c * starRingEnd ℂ z) + sesqForm μ K g g)).re at hnn
        rw [h3, h4] at hnn
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.neg_re] at hnn
        have hAf : (sesqForm μ K f f).re ≤ ‖(hf.memLp (μ := μ)).toLp f‖ ^ 2 :=
          integral_norm_sq_eq_toLp_norm_sq (hf.memLp (μ := μ)) ▸
            (hK.2.2.2 f hf.measurable hf.bdd hf.supp_bdd).2
        have hBg : (sesqForm μ K g g).re ≤ ‖(hg.memLp (μ := μ)).toLp g‖ ^ 2 :=
          integral_norm_sq_eq_toLp_norm_sq (hg.memLp (μ := μ)) ▸
            (hK.2.2.2 g hg.measurable hg.bdd hg.supp_bdd).2
        nlinarith [sq_nonneg t]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

private def bddSuppSubmodule (μ : Measure X) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g : Lp ℂ 2 μ | ∃ f : X → ℂ, IsBddSuppBorel f ∧ (g : X → ℂ) =ᵐ[μ] f}
  zero_mem' := ⟨0, ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩, by simp⟩, Lp.coeFn_zero ℂ 2 μ⟩
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, h1⟩ ⟨f₂, hf₂, h2⟩; refine ⟨f₁ + f₂, hf₁.add hf₂, ?_⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, h1, h2] with x ha hb hc
    rw [ha, Pi.add_apply, Pi.add_apply, hb, hc]
  smul_mem' := by
    rintro c g ⟨f, hf, h1⟩; refine ⟨c • f, hf.smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c g, h1] with x ha hb
    rw [ha, Pi.smul_apply, Pi.smul_apply, hb]

omit [ProperSpace X] [BorelSpace X] in
private lemma isUniformInducing_bddSuppSubtype (μ : Measure X) :
    IsUniformInducing (bddSuppSubmodule μ).subtypeL :=
  (Isometry.of_dist_eq (f := (bddSuppSubmodule μ).subtypeL) fun _ _ ↦ rfl).isUniformInducing

private lemma denseRange_bddSuppSubmodule :
    DenseRange (bddSuppSubmodule μ).subtypeL := by
  rw [Metric.denseRange_iff]; intro g ε hε
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let grep : X → ℂ := (Lp.aestronglyMeasurable g).mk g
    have hgm : Measurable grep := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hae : (g : X → ℂ) =ᵐ[μ] grep := (Lp.aestronglyMeasurable g).ae_eq_mk
    let trunc (n : ℕ) : X → ℂ :=
      {x : X | x ∈ closedBall x₀ (n : ℝ) ∧ ‖grep x‖ ≤ (n : ℝ)}.indicator grep
    have htr_bs (n : ℕ) : IsBddSuppBorel (trunc n) :=
      ⟨hgm.indicator (measurableSet_closedBall.inter
          (measurableSet_le hgm.norm measurable_const)),
        ⟨(n : ℝ), fun x ↦ by
          dsimp only [trunc]
          by_cases hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖grep x‖ ≤ (n : ℝ)
          · rw [indicator_of_mem hm]; exact hm.2
          · rw [indicator_of_notMem hm, norm_zero]; exact Nat.cast_nonneg n⟩,
        (isBounded_closedBall (x := x₀) (r := (n : ℝ))).subset fun x hx ↦ by
          by_contra hnot
          exact hx (indicator_of_notMem
            (fun h : x ∈ closedBall x₀ (n : ℝ) ∧ ‖grep x‖ ≤ (n : ℝ) ↦ hnot h.1) _)⟩
    have hsq : Tendsto (fun n : ℕ ↦ ‖((htr_bs n).memLp (μ := μ)).toLp (trunc n) - g‖ ^ 2)
        atTop (𝓝 0) := by
      have heq (n : ℕ) : ‖((htr_bs n).memLp (μ := μ)).toLp (trunc n) - g‖ ^ 2 =
          ∫ x, ‖trunc n x - g x‖ ^ 2 ∂μ := by
        rw [← integral_norm_sq_eq_lp_norm_sq (((htr_bs n).memLp (μ := μ)).toLp (trunc n) - g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (((htr_bs n).memLp (μ := μ)).toLp (trunc n)) g,
          ((htr_bs n).memLp (μ := μ)).coeFn_toLp] with x h1 h2; rw [h1, Pi.sub_apply, h2]
      simp_rw [heq]; rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
        (fun n ↦ ((((htr_bs n).memLp (μ := μ)).sub (Lp.memLp g)).aestronglyMeasurable.norm).pow 2)
        (by simpa using (Lp.memLp g).integrable_norm_pow two_ne_zero) (fun n ↦ ?_) ?_
      · filter_upwards [hae] with x hx; rw [hx]; dsimp only [trunc]
        by_cases hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖grep x‖ ≤ (n : ℝ)
        · rw [indicator_of_mem hm]; simp
        · rw [indicator_of_notMem hm, zero_sub, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
      · filter_upwards [hae] with x hx; rw [hx]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (max (dist x x₀) ‖grep x‖))] with n hn
        have hle := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have hm : x ∈ closedBall x₀ (n : ℝ) ∧ ‖grep x‖ ≤ (n : ℝ) :=
          ⟨mem_closedBall.mpr ((le_max_left _ _).trans hle), (le_max_right _ _).trans hle⟩
        dsimp only [trunc]; rw [indicator_of_mem hm]; simp
    have hlim : Tendsto (fun n : ℕ ↦ ‖((htr_bs n).memLp (μ := μ)).toLp (trunc n) - g‖)
        atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
        fun n ↦ Real.sqrt_sq (norm_nonneg _)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact ⟨⟨((htr_bs n).memLp (μ := μ)).toLp (trunc n),
      ⟨trunc n, htr_bs n, ((htr_bs n).memLp (μ := μ)).coeFn_toLp⟩⟩,
      by simpa [dist_eq_norm, norm_sub_rev] using hn n le_rfl⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have hg0 : g = 0 := by ext1; exact Eventually.of_forall fun x ↦ isEmptyElim x
    exact ⟨0, by simpa [hg0] using hε⟩

private lemma sesqForm_congr_ae (hK : IsMercerContractionKernel μ K)
    {f₁ f₂ g₁ g₂ : X → ℂ} (hf₁ : IsBddSuppBorel f₁) (hf₂ : IsBddSuppBorel f₂)
    (hg₁ : IsBddSuppBorel g₁) (hg₂ : IsBddSuppBorel g₂)
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    sesqForm μ K f₁ g₁ = sesqForm μ K f₂ g₂ := by
  rw [sesqForm_eq_prod hK hf₁ hg₁, sesqForm_eq_prod hK hf₂ hg₂]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hf,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hg] with p hp1 hp2
  rw [hp1, hp2]

private noncomputable def bddRep (u : bddSuppSubmodule μ) : X → ℂ := u.property.choose

omit [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma bddRep_spec (u : bddSuppSubmodule μ) : IsBddSuppBorel (bddRep u) :=
  u.property.choose_spec.1

omit [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma bddRep_ae (u : bddSuppSubmodule μ) : ((u : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] bddRep u :=
  u.property.choose_spec.2

omit [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma bddRep_add_ae (u₁ u₂ : bddSuppSubmodule μ) :
    bddRep (u₁ + u₂) =ᵐ[μ] bddRep u₁ + bddRep u₂ := by
  filter_upwards [bddRep_ae (u₁ + u₂), Lp.coeFn_add (u₁ : Lp ℂ 2 μ) (u₂ : Lp ℂ 2 μ),
    bddRep_ae u₁, bddRep_ae u₂] with x a b c d
  change ((u₁ : Lp ℂ 2 μ) + (u₂ : Lp ℂ 2 μ) : Lp ℂ 2 μ) x = bddRep (u₁ + u₂) x at a
  rw [← a, b, Pi.add_apply, Pi.add_apply, c, d]

omit [ProperSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ] in
private lemma bddRep_smul_ae (c : ℂ) (u : bddSuppSubmodule μ) :
    bddRep (c • u) =ᵐ[μ] c • bddRep u := by
  filter_upwards [bddRep_ae (c • u), Lp.coeFn_smul c (u : Lp ℂ 2 μ), bddRep_ae u] with x a b d
  change (c • (u : Lp ℂ 2 μ) : Lp ℂ 2 μ) x = bddRep (c • u) x at a
  rw [← a, b, Pi.smul_apply, Pi.smul_apply, d]

private def mercerDualSub (hK : IsMercerContractionKernel μ K) (u : bddSuppSubmodule μ) :
    bddSuppSubmodule μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ sesqForm μ K (bddRep u) (bddRep v)
      map_add' := fun v₁ v₂ ↦ by
        rw [sesqForm_congr_ae hK (bddRep_spec u) (bddRep_spec u) (bddRep_spec (v₁ + v₂))
          ((bddRep_spec v₁).add (bddRep_spec v₂)) EventuallyEq.rfl (bddRep_add_ae v₁ v₂),
          sesqForm_add_right hK (bddRep_spec u) (bddRep_spec v₁) (bddRep_spec v₂)]
      map_smul' := fun c v ↦ by
        rw [sesqForm_congr_ae hK (bddRep_spec u) (bddRep_spec u) (bddRep_spec (c • v))
          ((bddRep_spec v).smul c) EventuallyEq.rfl (bddRep_smul_ae c v),
          sesqForm_smul_right hK c (bddRep_spec u) (bddRep_spec v)]; rfl }
    ‖u‖ fun v ↦ by
      have hfu : ((bddRep_spec u).memLp (μ := μ)).toLp (bddRep u) = (u : Lp ℂ 2 μ) := by
        ext1; filter_upwards [((bddRep_spec u).memLp (μ := μ)).coeFn_toLp, bddRep_ae u] with x a b
        rw [a, b]
      have hfv : ((bddRep_spec v).memLp (μ := μ)).toLp (bddRep v) = (v : Lp ℂ 2 μ) := by
        ext1; filter_upwards [((bddRep_spec v).memLp (μ := μ)).coeFn_toLp, bddRep_ae v] with x a b
        rw [a, b]
      simpa [hfu, hfv] using norm_sesqForm_le hK (bddRep_spec u) (bddRep_spec v)

private def mercerSubOp (hK : IsMercerContractionKernel μ K) :
    bddSuppSubmodule μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
        (ContinuousLinearMap.extend (mercerDualSub hK u) (bddSuppSubmodule μ).subtypeL)
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).injective
        simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
        refine ContinuousLinearMap.extend_unique _ (denseRange_bddSuppSubmodule (μ := μ))
          (isUniformInducing_bddSuppSubtype μ) _ ?_
        ext v; simp only [ContinuousLinearMap.comp_apply, add_apply]
        rw [ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
            (isUniformInducing_bddSuppSubtype μ),
          ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
            (isUniformInducing_bddSuppSubtype μ)]
        change sesqForm μ K (bddRep u₁) (bddRep v) + sesqForm μ K (bddRep u₂) (bddRep v) =
          sesqForm μ K (bddRep (u₁ + u₂)) (bddRep v)
        rw [sesqForm_congr_ae hK (bddRep_spec (u₁ + u₂)) ((bddRep_spec u₁).add (bddRep_spec u₂))
          (bddRep_spec v) (bddRep_spec v) (bddRep_add_ae u₁ u₂) EventuallyEq.rfl,
          sesqForm_add_left hK (bddRep_spec u₁) (bddRep_spec u₂) (bddRep_spec v)]
      map_smul' := fun c u ↦ by
        apply (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).injective
        simp only [map_smulₛₗ, LinearIsometryEquiv.apply_symm_apply]
        refine ContinuousLinearMap.extend_unique _ (denseRange_bddSuppSubmodule (μ := μ))
          (isUniformInducing_bddSuppSubtype μ) _ ?_
        ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
        rw [ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
          (isUniformInducing_bddSuppSubtype μ)]
        change starRingEnd ℂ c * sesqForm μ K (bddRep u) (bddRep v) =
          sesqForm μ K (bddRep (c • u)) (bddRep v)
        rw [sesqForm_congr_ae hK (bddRep_spec (c • u)) ((bddRep_spec u).smul c)
          (bddRep_spec v) (bddRep_spec v) (bddRep_smul_ae c u) EventuallyEq.rfl,
          sesqForm_smul_left hK c (bddRep_spec u) (bddRep_spec v)] }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w ↦
        (denseRange_bddSuppSubmodule (μ := μ)).induction_on w
          (isClosed_le (continuous_norm.comp (ContinuousLinearMap.continuous _))
            (continuous_const.mul continuous_norm)) fun v ↦ ?_
      rw [ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
        (isUniformInducing_bddSuppSubtype μ)]
      exact ((mercerDualSub hK u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _)
          (norm_nonneg v))

/-- Canonical positive contraction operator on `Lp ℂ 2 μ` associated with a Mercer contraction
kernel `K : X → X → ℂ`. -/
def mercerKernelOp (hK : IsMercerContractionKernel μ K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.extend (mercerSubOp hK) (bddSuppSubmodule μ).subtypeL

private lemma inner_mercerKernelOp_bddSupp (hK : IsMercerContractionKernel μ K)
    {f g : X → ℂ} (hf : IsBddSuppBorel f) (hg : IsBddSuppBorel g) :
    inner ℂ ((hf.memLp (μ := μ)).toLp f) (mercerKernelOp hK ((hg.memLp (μ := μ)).toLp g)) =
      sesqForm μ K f g := by
  let u : bddSuppSubmodule μ :=
    ⟨(hg.memLp (μ := μ)).toLp g, ⟨g, hg, (hg.memLp (μ := μ)).coeFn_toLp⟩⟩
  let v : bddSuppSubmodule μ :=
    ⟨(hf.memLp (μ := μ)).toLp f, ⟨f, hf, (hf.memLp (μ := μ)).coeFn_toLp⟩⟩
  change inner ℂ ((bddSuppSubmodule μ).subtypeL v)
    (mercerKernelOp hK ((bddSuppSubmodule μ).subtypeL u)) = _
  unfold mercerKernelOp
  rw [ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
    (isUniformInducing_bddSuppSubtype μ), ← inner_conj_symm]
  have h1 : inner ℂ (mercerSubOp hK u) ((bddSuppSubmodule μ).subtypeL v) =
      sesqForm μ K (bddRep u) (bddRep v) := by
    dsimp [mercerSubOp]; rw [InnerProductSpace.toDual_symm_apply]
    exact ContinuousLinearMap.extend_eq (mercerDualSub hK u)
      (denseRange_bddSuppSubmodule (μ := μ)) (isUniformInducing_bddSuppSubtype μ) v
  rw [h1, ← sesqForm_conj_symm hK (bddRep_spec u) (bddRep_spec v)]
  exact sesqForm_congr_ae hK (bddRep_spec v) hf (bddRep_spec u) hg
    ((bddRep_ae v).symm.trans (hf.memLp (μ := μ)).coeFn_toLp)
    ((bddRep_ae u).symm.trans (hg.memLp (μ := μ)).coeFn_toLp)

/-- The integral operator `mercerKernelOp hK` of a Mercer contraction kernel is positive. -/
theorem isPositive_mercerKernelOp (hK : IsMercerContractionKernel μ K) :
    (mercerKernelOp hK).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro w
  refine (denseRange_bddSuppSubmodule (μ := μ)).induction_on w
    ((isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        ((mercerKernelOp hK).continuous.inner continuous_id)))
      ((mercerKernelOp hK).continuous.inner continuous_id)).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp
        ((mercerKernelOp hK).continuous.inner continuous_id)))) fun u ↦ ?_
  have hf := bddRep_spec u
  have hu : (bddSuppSubmodule μ).subtypeL u = (hf.memLp (μ := μ)).toLp (bddRep u) := by
    ext1; filter_upwards [bddRep_ae u, (hf.memLp (μ := μ)).coeFn_toLp] with x a b
    exact a.trans b.symm
  rw [hu, ← inner_conj_symm, inner_mercerKernelOp_bddSupp hK hf hf]
  have hre : sesqForm μ K (bddRep u) (bddRep u) =
      ((sesqForm μ K (bddRep u) (bddRep u)).re : ℂ) := by
    have him := congrArg Complex.im (sesqForm_conj_symm hK hf hf)
    simp only [Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  rw [hre, Complex.conj_ofReal]
  exact ⟨by simp, by simpa [sesqForm] using (hK.2.2.2 _ hf.measurable hf.bdd hf.supp_bdd).1⟩

/-- The integral operator `mercerKernelOp hK` is a contraction (`‖mercerKernelOp hK‖ ≤ 1`). -/
theorem norm_mercerKernelOp_le_one (hK : IsMercerContractionKernel μ K) :
    ‖mercerKernelOp hK‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]; refine (denseRange_bddSuppSubmodule (μ := μ)).induction_on w
    (isClosed_le (continuous_norm.comp (mercerKernelOp hK).continuous) continuous_norm) fun u ↦ ?_
  unfold mercerKernelOp
  rw [ContinuousLinearMap.extend_eq _ (denseRange_bddSuppSubmodule (μ := μ))
    (isUniformInducing_bddSuppSubtype μ)]
  exact ((mercerSubOp hK).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg u)).trans (one_mul _).le)

/-- Pointwise a.e. integral action of `mercerKernelOp hK` on bounded Borel functions of bounded
support. -/
theorem coeFn_mercerKernelOp_of_isBounded_support (hK : IsMercerContractionKernel μ K)
    {f : X → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hf_supp : IsBounded (Function.support f)) (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, mercerKernelOp hK (hf.toLp f) x = ∫ y, K x y * f y ∂μ := by
  by_cases hX : Nonempty X
  · let x₀ := Classical.choice hX
    have hf_bs : IsBddSuppBorel f := ⟨hf_meas, hf_bdd, hf_supp⟩
    have htoLp_eq : (hf_bs.memLp (μ := μ)).toLp f = hf.toLp f := by
      ext1; filter_upwards [(hf_bs.memLp (μ := μ)).coeFn_toLp, hf.coeFn_toLp] with x a b
      exact a.trans b.symm
    set u : Lp ℂ 2 μ := mercerKernelOp hK (hf.toLp f)
    let Kf (x : X) : ℂ := ∫ y, K x y * f y ∂μ
    have hset_eq {S : Set X} (hSm : MeasurableSet S) (hSb : IsBounded S) :
        ∫ x in S, u x ∂μ = ∫ x in S, Kf x ∂μ := by
      let ψ : X → ℂ := S.indicator fun _ ↦ 1
      have hψ : IsBddSuppBorel ψ := ⟨measurable_const.indicator hSm,
        ⟨1, fun x ↦ by by_cases hx : x ∈ S <;> simp [ψ, hx]⟩,
        hSb.subset fun x hx ↦ by by_contra hnot; exact hx (indicator_of_notMem hnot _)⟩
      have hin1 : inner ℂ ((hψ.memLp (μ := μ)).toLp ψ) u = ∫ x in S, u x ∂μ := by
        rw [L2.inner_def, ← integral_indicator hSm]; refine integral_congr_ae ?_
        filter_upwards [(hψ.memLp (μ := μ)).coeFn_toLp] with x h1
        rw [h1, RCLike.inner_apply]; by_cases hx : x ∈ S <;> simp [ψ, hx]
      rw [← hin1, show inner ℂ ((hψ.memLp (μ := μ)).toLp ψ) u = sesqForm μ K ψ f from by
        dsimp [u]; rw [← htoLp_eq]; exact inner_mercerKernelOp_bddSupp hK hψ hf_bs]
      dsimp [sesqForm, Kf]; rw [← integral_indicator hSm]
      exact integral_congr_ae
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [ψ, hx])
    have hball_ae (R : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall x₀ (R : ℝ) → u x = Kf x := by
      let B : Set X := closedBall x₀ (R : ℝ)
      have hB_bs : IsBddSuppBorel (B.indicator fun _ ↦ (1 : ℂ)) :=
        ⟨measurable_const.indicator measurableSet_closedBall,
          ⟨1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩,
          (isBounded_closedBall (x := x₀) (r := (R : ℝ))).subset fun x hx ↦ by
            by_contra hnot; exact hx (indicator_of_notMem hnot _)⟩
      have hint_Kf : Integrable (B.indicator Kf) μ :=
        (integrable_sesq_prod hK hB_bs hf_bs).integral_prod_left.congr
          (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B <;> simp [hx, Kf])
      have : IsFiniteMeasure (μ.restrict B) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall x₀ (R : ℝ)).measure_lt_top⟩
      have hu_on : IntegrableOn (u : X → ℂ) B μ :=
        ((Lp.memLp u).restrict B).integrable (by norm_num)
      have hint_u : Integrable (B.indicator (u : X → ℂ)) μ :=
        hu_on.integrable_indicator measurableSet_closedBall
      have hae := Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint_u hint_Kf fun s hsm _ ↦ by
        rw [setIntegral_indicator measurableSet_closedBall,
          setIntegral_indicator measurableSet_closedBall]
        exact hset_eq (hsm.inter measurableSet_closedBall)
          ((isBounded_closedBall (x := x₀) (r := (R : ℝ))).subset inter_subset_right)
      filter_upwards [hae] with x hx hxB
      rw [← indicator_of_mem hxB (u : X → ℂ), ← indicator_of_mem hxB Kf]; exact hx
    filter_upwards [ae_all_iff.mpr hball_ae] with x hall
    exact hall (Nat.ceil (dist x x₀)) (mem_closedBall.mpr (Nat.le_ceil _))
  · exact Eventually.of_forall fun x ↦ (hX ⟨x⟩).elim

end ProperMercer

/-! ### 4. Zero kernel and rank-one Hermite ground-state kernel -/

/-- The identically zero kernel is a Mercer contraction kernel on any pseudometric measure
space. -/
theorem isMercerContractionKernel_zero {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsMercerContractionKernel μ (fun _ _ : X ↦ (0 : ℂ)) := by
  rw [isMercerContractionKernel_iff]
  refine ⟨measurable_const, continuousOn_const, fun _ _ _ _ ↦ by simp, fun f _ _ _ ↦ ?_⟩
  simp only [mul_zero, zero_mul, integral_zero, Complex.zero_re]
  exact ⟨le_rfl, integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Normalized `L^2(ℝ, volume)` Hermite ground-state wave function
`x ↦ π^(-1/4) exp(-x^2 / 2)`. -/
def hermiteGroundState (x : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2))

/-- Defining equation for `ProbabilityTheory.hermiteGroundState`. -/
theorem hermiteGroundState_def :
    hermiteGroundState = fun x : ℝ ↦ Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) := by
  unfold hermiteGroundState; rfl

@[simp]
theorem hermiteGroundState_apply (x : ℝ) :
    hermiteGroundState x = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) :=
  congrFun hermiteGroundState_def x

/-- Rank-one Hermite ground-state projection kernel `(x, y) ↦ φ₀(x) φ₀(y)` on `ℝ`. -/
def hermiteGroundKernel (x y : ℝ) : ℂ :=
  ((hermiteGroundState x * hermiteGroundState y : ℝ) : ℂ)

/-- Defining equation for `ProbabilityTheory.hermiteGroundKernel`. -/
theorem hermiteGroundKernel_def :
    hermiteGroundKernel =
      fun x y : ℝ ↦ ((hermiteGroundState x * hermiteGroundState y : ℝ) : ℂ) := by
  unfold hermiteGroundKernel; rfl

@[simp]
theorem hermiteGroundKernel_apply (x y : ℝ) :
    hermiteGroundKernel x y = ((hermiteGroundState x * hermiteGroundState y : ℝ) : ℂ) :=
  congrFun (congrFun hermiteGroundKernel_def x) y

/-- Continuity of `hermiteGroundState`. -/
theorem continuous_hermiteGroundState : Continuous hermiteGroundState := by
  rw [hermiteGroundState_def]
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)

private lemma hermiteGroundState_sq_eq (x : ℝ) :
    hermiteGroundState x ^ 2 = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  rw [hermiteGroundState_apply, mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le, show (-(1 / 4 : ℝ)) * (2 : ℕ) = -((1 / 2 : ℝ)) by norm_num,
    show (2 : ℕ) * -(x ^ 2 / 2) = -x ^ 2 by push_cast; ring,
    Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow]

/-- Square-integrability of `hermiteGroundState` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_hermiteGroundState_sq :
    Integrable (fun x : ℝ ↦ hermiteGroundState x ^ 2) volume := by
  simp_rw [hermiteGroundState_sq_eq]
  exact ((integrable_exp_neg_mul_sq zero_lt_one).congr
    (Eventually.of_forall fun x ↦ by simp)).const_mul _

/-- Unit `L^2(ℝ, volume)` norm squared `∫ x, hermiteGroundState x ^ 2 = 1`. -/
theorem integral_hermiteGroundState_sq : ∫ x : ℝ, hermiteGroundState x ^ 2 = 1 := by
  simp_rw [hermiteGroundState_sq_eq]
  rw [integral_const_mul, show ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi by
    simpa using integral_gaussian (1 : ℝ), inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The rank-one Hermite ground-state kernel is a Mercer contraction kernel on `(ℝ, volume)`. -/
theorem isMercerContractionKernel_hermiteGroundKernel :
    IsMercerContractionKernel (volume : Measure ℝ) hermiteGroundKernel := by
  have hcont_K : Continuous (Function.uncurry hermiteGroundKernel) :=
    Complex.continuous_ofReal.comp ((continuous_hermiteGroundState.comp continuous_fst).mul
      (continuous_hermiteGroundState.comp continuous_snd))
  rw [isMercerContractionKernel_iff]
  refine ⟨hcont_K.measurable, hcont_K.continuousOn, fun x _ y _ ↦ ?_,
    fun f hf_meas hf_bdd hf_supp ↦ ?_⟩
  · rw [hermiteGroundKernel_apply, hermiteGroundKernel_apply, Complex.conj_ofReal, mul_comm]
  · have hf_L2 : MemLp f 2 (volume : Measure ℝ) :=
      (IsBddSuppBorel.mk hf_meas hf_bdd hf_supp).memLp
    have hφ_L2 : MemLp (fun x ↦ (hermiteGroundState x : ℂ)) 2 (volume : Measure ℝ) :=
      (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp
        continuous_hermiteGroundState.measurable).aestronglyMeasurable).mpr
        (integrable_hermiteGroundState_sq.congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]))
    have hinner : ∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * hermiteGroundKernel x y * f y =
        ((‖∫ y : ℝ, (hermiteGroundState y : ℂ) * f y‖ ^ 2 : ℝ) : ℂ) := by
      set c : ℂ := ∫ y : ℝ, (hermiteGroundState y : ℂ) * f y
      have hy (x : ℝ) : ∫ y : ℝ, starRingEnd ℂ (f x) * hermiteGroundKernel x y * f y =
          (starRingEnd ℂ (f x) * (hermiteGroundState x : ℂ)) * c := by
        simp_rw [hermiteGroundKernel_apply, Complex.ofReal_mul,
          show ∀ y : ℝ, starRingEnd ℂ (f x) * ((hermiteGroundState x : ℂ) *
            (hermiteGroundState y : ℂ)) * f y =
            (starRingEnd ℂ (f x) * (hermiteGroundState x : ℂ)) *
              ((hermiteGroundState y : ℂ) * f y) by intro y; ring]
        exact integral_const_mul _ _
      simp_rw [hy]; rw [integral_mul_const]
      have hconj : ∫ x : ℝ, starRingEnd ℂ (f x) * (hermiteGroundState x : ℂ) =
          starRingEnd ℂ c := by
        dsimp [c]; rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [map_mul, Complex.conj_ofReal, mul_comm]
      rw [hconj, RCLike.conj_mul]; norm_cast
    rw [hinner, Complex.ofReal_re]; refine ⟨sq_nonneg _, ?_⟩
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (hφ_L2.toLp (fun x ↦ (hermiteGroundState x : ℂ)))
      (hf_L2.toLp f)
    have hin_eq : inner ℂ (hφ_L2.toLp (fun x ↦ (hermiteGroundState x : ℂ))) (hf_L2.toLp f) =
        ∫ y : ℝ, (hermiteGroundState y : ℂ) * f y := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hφ_L2.coeFn_toLp, hf_L2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    have hφ_norm : ‖hφ_L2.toLp (fun x ↦ (hermiteGroundState x : ℂ))‖ ^ 2 = 1 := by
      rw [← integral_norm_sq_eq_toLp_norm_sq hφ_L2]
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
        integral_hermiteGroundState_sq
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hin_eq] at hcs
    have hsq : ‖∫ y : ℝ, (hermiteGroundState y : ℂ) * f y‖ ^ 2 ≤
        (‖hφ_L2.toLp (fun x ↦ (hermiteGroundState x : ℂ))‖ * ‖hf_L2.toLp f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rwa [mul_pow, hφ_norm, one_mul, ← integral_norm_sq_eq_toLp_norm_sq hf_L2] at hsq

end MercerKernel

end ProbabilityTheory
