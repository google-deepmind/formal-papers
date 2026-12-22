module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Carleman's Uniqueness Theorem, Exponential Completeness, and Nyquist Sub-Interval Approximation

This module develops Carleman's uniqueness theorem for entire functions of exponential type, the
resulting completeness criteria for nonharmonic complex exponential systems on symmetric compact
intervals `[-σ, σ]`, the bilateral Nyquist orthonormal Hilbert basis of `L²([-σ, σ], ℂ)`, and
elementary Runge pole-pushing polynomial approximation of conjugate Nyquist modes on proper compact
sub-intervals `[-(σ - δ), σ - δ]`, following R. M. Young, *An Introduction to Nonharmonic Fourier
Series*, p. 97.

## Main declarations

* `ContinuousMap.expIcc`: `t ↦ exp (i c t)` in `C(Set.Icc (-σ) σ, ℂ)`, with `expIcc_def`,
  `expIcc_apply`, `expIcc_zero`, `expIcc_add`, and `norm_expIcc_le`.
* `MeasureTheory.Lp.expIccLp`, `MeasureTheory.Lp.expMulCLM`, `MeasureTheory.Lp.expMulCLE`:
  `t ↦ exp (i c t)` in `L²([-σ, σ], ℂ)` and bounded multiplication by `exp (i c t)`, with
  `memLp_expIcc`, `expIccLp_def`, `coeFn_expIccLp`, `inner_expIccLp_eq_integral`,
  `norm_expIccLp_ofReal_sq`, `expIccLp_ne_zero`, `coeFn_expMulCLM`, `expMulCLM_zero`,
  `expMulCLM_add`, `expMulCLM_pow`, `expMulCLM_expIccLp`, `adjoint_expMulCLM`,
  `isStarNormal_expMulCLM`, `injective_expMulCLM`, `surjective_expMulCLM`, and
  `denseRange_expMulCLM`.
* `Complex.eq_zero_of_differentiable_norm_le_exp_of_eventually_le` and
  `Complex.eq_zero_of_differentiable_norm_le_exp_of_liminf_gt`: Carleman's uniqueness theorem.
* `ContinuousMap.dense_span_expIcc_of_liminf_gt`,
  `MeasureTheory.Lp.dense_span_expIccLp_of_liminf_gt`, and
  `MeasureTheory.Lp.dense_span_expIccLp_nat_mul`: Carleman exponential completeness in
  `C([-σ, σ], ℂ)` and `L²([-σ, σ], ℂ)`.
* `MeasureTheory.Lp.nyquistHilbertBasis`: bilateral Nyquist orthonormal Hilbert basis of
  `L²([-σ, σ], ℂ)`, with `nyquistHilbertBasis_apply`, `orthonormal_nyquistHilbertBasis`,
  `eq_zero_of_forall_inner_expIccLp_nyquist_eq_zero`, and
  `eq_zero_of_forall_inner_expIccLp_of_abs_eq`.
* `ContinuousMap.exists_poly_approx_inv_expIcc_subinterval`: Runge pole-pushing polynomial
  approximation of `exp (-i b t)` in `exp (i b t)` on `[-(σ - δ), σ - δ]` at `|b| = π / σ`.
* `ContinuousMap.dense_span_expIcc_nat_succ_one`,
  `MeasureTheory.Lp.dense_span_expIccLp_nat_succ_one`,
  `MeasureTheory.Lp.not_dense_span_expIccLp_pi_nat_succ`,
  `ContinuousMap.not_dense_span_expIcc_pi_nat_succ`, and
  `Complex.exists_ne_zero_differentiable_norm_le_exp_pi_zero_nat_succ`: base-case and sharpness
  witnesses.

## References

* Pham Viet Hai, Waleed Noor, Osmar Reis Severiano, *Cyclicity of composition operators on the
  Paley-Wiener spaces*, arXiv:2411.01339 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### 1. Exponential elements and bounded exponential multiplication on `[-σ, σ]` -/

namespace ContinuousMap

/-- The complex exponential `t ↦ exp (i c t)` as a continuous map on `Set.Icc (-σ) σ`. -/
def expIcc (σ : ℝ) (c : ℂ) : C(Set.Icc (-σ) σ, ℂ) :=
  ⟨fun t ↦ Complex.exp (Complex.I * c * (t.val : ℂ)), by fun_prop⟩

/-- Definitional equation for `ContinuousMap.expIcc`. -/
theorem expIcc_def (σ : ℝ) (c : ℂ) :
    expIcc σ c = ⟨fun t ↦ Complex.exp (Complex.I * c * (t.val : ℂ)), by fun_prop⟩ := by rfl

@[simp, grind =]
theorem expIcc_apply (σ : ℝ) (c : ℂ) (t : Set.Icc (-σ) σ) :
    expIcc σ c t = Complex.exp (Complex.I * c * (t.val : ℂ)) := by rfl

@[simp, grind =]
theorem expIcc_zero (σ : ℝ) : expIcc σ 0 = 1 := by ext t; simp

/-- Pointwise multiplication law `expIcc σ (c + d) = expIcc σ c * expIcc σ d`. -/
theorem expIcc_add (σ : ℝ) (c d : ℂ) : expIcc σ (c + d) = expIcc σ c * expIcc σ d := by
  ext t; simp only [expIcc_apply, mul_apply, ← Complex.exp_add]; congr 1; ring

/-- Uniform norm bound `‖expIcc σ c‖ ≤ exp (σ * |c.im|)` on `[-σ, σ]`. -/
theorem norm_expIcc_le (σ : ℝ) (c : ℂ) :
    ‖expIcc σ c‖ ≤ Real.exp (σ * |c.im|) := by
  refine (norm_le _ (Real.exp_nonneg _)).mpr fun t ↦ ?_
  rw [expIcc_apply, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have ht : |t.val| ≤ σ := abs_le.mpr t.property
  rw [show (Complex.I * c * (t.val : ℂ)).re = -c.im * t.val by simp]
  calc -c.im * t.val ≤ |-c.im * t.val| := le_abs_self _
    _ = |t.val| * |c.im| := by rw [abs_mul, abs_neg, mul_comm]
    _ ≤ σ * |c.im| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)

end ContinuousMap

namespace MeasureTheory.Lp

private lemma isFiniteMeasure_restrict_Icc (σ : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc (-σ) σ)) := ⟨by simp⟩

private lemma norm_exp_I_mul_le_of_mem_Icc {σ : ℝ} {c : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (-σ) σ) :
    ‖Complex.exp (Complex.I * c * (t : ℂ))‖ ≤ Real.exp (|σ| * |c.im|) := by
  have hσ : 0 ≤ σ := by linarith [ht.1, ht.2]
  have htabs : |t| ≤ |σ| := by rw [abs_of_nonneg hσ]; exact abs_le.mpr ht
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [show (Complex.I * c * (t : ℂ)).re = -c.im * t by simp]
  calc -c.im * t ≤ |-c.im * t| := le_abs_self _
    _ = |t| * |c.im| := by rw [abs_mul, abs_neg, mul_comm]
    _ ≤ |σ| * |c.im| := mul_le_mul_of_nonneg_right htabs (abs_nonneg _)

/-- Square-integrability of `t ↦ exp (i c t)` on `Set.Icc (-σ) σ`. -/
theorem memLp_expIcc (σ : ℝ) (c : ℂ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ))) 2
      (volume.restrict (Set.Icc (-σ) σ)) := by
  have := isFiniteMeasure_restrict_Icc σ
  exact MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (|σ| * |c.im|))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦ norm_exp_I_mul_le_of_mem_Icc ht)

/-- The complex exponential `t ↦ exp (i c t)` in `Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))`. -/
def expIccLp (σ : ℝ) (c : ℂ) : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) :=
  (memLp_expIcc σ c).toLp _

/-- Definitional equation for `MeasureTheory.Lp.expIccLp`. -/
theorem expIccLp_def (σ : ℝ) (c : ℂ) :
    expIccLp σ c =
      (memLp_expIcc σ c).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `MeasureTheory.Lp.expIccLp` on `[-σ, σ]`. -/
theorem coeFn_expIccLp (σ : ℝ) (c : ℂ) :
    (expIccLp σ c : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)) :=
  (memLp_expIcc σ c).coeFn_toLp

/-- Inner product representation `⟪expIccLp σ c, F⟫ = ∫ t in [-σ, σ], exp (-i (star c) t) * F t`. -/
theorem inner_expIccLp_eq_integral (σ : ℝ) (c : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    ⟪expIccLp σ c, F⟫_ℂ =
      ∫ t in Set.Icc (-σ) σ, Complex.exp (-Complex.I * star c * (t : ℂ)) * F t := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccLp σ c] with t ht
  rw [ht, RCLike.inner_apply, Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- Squared `L²([-σ, σ])` norm `‖expIccLp σ x‖ ^ 2 = 2 * σ` for real frequencies `x : ℝ`. -/
@[simp, grind =]
theorem norm_expIccLp_ofReal_sq {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    ‖expIccLp σ (x : ℂ)‖ ^ 2 = 2 * σ := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) (expIccLp σ (x : ℂ))).symm, inner_expIccLp_eq_integral]
  have hint : (∫ t in Set.Icc (-σ) σ,
        Complex.exp (-Complex.I * star (x : ℂ) * (t : ℂ)) * (expIccLp σ (x : ℂ)) t) =
      ∫ _ in Set.Icc (-σ) σ, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expIccLp σ (x : ℂ)] with t ht
    rw [ht, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_add,
      show -Complex.I * (x : ℂ) * (t : ℂ) + Complex.I * (x : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one,
    Real.volume_real_Icc_of_le (by linarith)]
  simp [two_mul]

/-- Every complex exponential `expIccLp σ c` is nonzero in `L²([-σ, σ], ℂ)` when `0 < σ`. -/
theorem expIccLp_ne_zero {σ : ℝ} (hσ : 0 < σ) (c : ℂ) : expIccLp σ c ≠ 0 := fun h0 ↦ by
  have hzero : (expIccLp σ c : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-σ) σ)] 0 :=
    h0 ▸ Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (-σ) σ))
  have hempty : ∀ᵐ _ ∂volume.restrict (Set.Icc (-σ) σ), False := by
    filter_upwards [coeFn_expIccLp σ c, hzero] with t ht1 ht2
    exact Complex.exp_ne_zero _ (ht1.symm.trans ht2)
  simp only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Icc] at hempty
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < σ - -σ)).ne' hempty

private lemma memLp_exp_mul (σ : ℝ) (c : ℂ) (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)) * F t) 2
      (volume.restrict (Set.Icc (-σ) σ)) :=
  (memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (|σ| * |c.im|))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦
      norm_exp_I_mul_le_of_mem_Icc ht)).fun_mul (Lp.memLp F)

private def expMulLinear (σ : ℝ) (c : ℂ) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) where
  toFun F := (memLp_exp_mul σ c F).toLp _
  map_add' F₁ F₂ := Lp.ext_iff.mpr <| by
    filter_upwards [(memLp_exp_mul σ c (F₁ + F₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_exp_mul σ c F₁).toLp _) ((memLp_exp_mul σ c F₂).toLp _),
      (memLp_exp_mul σ c F₁).coeFn_toLp, (memLp_exp_mul σ c F₂).coeFn_toLp,
      Lp.coeFn_add F₁ F₂] with t h12 hadd h1 h2 hF
    rw [h12, hadd, Pi.add_apply, h1, h2, hF, Pi.add_apply, mul_add]
  map_smul' α F := Lp.ext_iff.mpr <| by
    filter_upwards [(memLp_exp_mul σ c (α • F)).coeFn_toLp,
      Lp.coeFn_smul α ((memLp_exp_mul σ c F).toLp _),
      (memLp_exp_mul σ c F).coeFn_toLp, Lp.coeFn_smul α F] with t h1 h2 h3 hF
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hF, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

/-- Bounded pointwise multiplication `F ↦ (t ↦ exp (i c t) * F t)` on `L²([-σ, σ], ℂ)`. -/
def expMulCLM (σ : ℝ) (c : ℂ) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) :=
  LinearMap.mkContinuous (expMulLinear σ c) (Real.exp (|σ| * |c.im|)) fun F ↦ by
    let B : ℝ := Real.exp (|σ| * |c.im|)
    change ‖(memLp_exp_mul σ c F).toLp _‖ ≤ B * ‖F‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hmono : eLpNorm (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)) * F t) 2
        (volume.restrict (Set.Icc (-σ) σ)) ≤
        eLpNorm (B • (F : ℝ → ℂ)) 2 (volume.restrict (Set.Icc (-σ) σ)) := by
      refine eLpNorm_mono_ae (memLp_exp_mul σ c F).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right (norm_exp_I_mul_le_of_mem_Icc ht) (norm_nonneg _)
    rw [eLpNorm_const_smul B (F : ℝ → ℂ), Real.eNorm_eq_ofReal (Real.exp_nonneg _)] at hmono
    have hfin : ENNReal.ofReal B * eLpNorm F 2 (volume.restrict (Set.Icc (-σ) σ)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top F).ne
    calc (eLpNorm _ 2 _).toReal ≤ (ENNReal.ofReal B * eLpNorm F 2 _).toReal :=
          ENNReal.toReal_mono hfin hmono
      _ = B * (eLpNorm F 2 _).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Almost-everywhere evaluation of `MeasureTheory.Lp.expMulCLM` on `[-σ, σ]`. -/
theorem coeFn_expMulCLM (σ : ℝ) (c : ℂ) (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    (expMulCLM σ c F : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)) * F t :=
  (memLp_exp_mul σ c F).coeFn_toLp

@[simp, grind =]
theorem expMulCLM_zero (σ : ℝ) :
    expMulCLM σ 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) := by
  ext1 F; apply Lp.ext_iff.mpr; filter_upwards [coeFn_expMulCLM σ 0 F] with t ht; simp [ht]

/-- Semigroup law `expMulCLM σ (c + d) = (expMulCLM σ c).comp (expMulCLM σ d)`. -/
theorem expMulCLM_add (σ : ℝ) (c d : ℂ) :
    expMulCLM σ (c + d) = (expMulCLM σ c).comp (expMulCLM σ d) := by
  ext1 F; apply Lp.ext_iff.mpr
  filter_upwards [coeFn_expMulCLM σ (c + d) F,
    coeFn_expMulCLM σ c (expMulCLM σ d F), coeFn_expMulCLM σ d F] with t hcd hc hd
  rw [ContinuousLinearMap.comp_apply, hcd, hc, hd, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Iterate power law `(expMulCLM σ c) ^ n = expMulCLM σ (n * c)`. -/
theorem expMulCLM_pow (σ : ℝ) (c : ℂ) (n : ℕ) :
    (expMulCLM σ c) ^ n = expMulCLM σ ((n : ℂ) * c) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ, ih, ContinuousLinearMap.mul_def, ← expMulCLM_add, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]

@[simp, grind =]
theorem expMulCLM_expIccLp (σ : ℝ) (c d : ℂ) :
    expMulCLM σ c (expIccLp σ d) = expIccLp σ (c + d) := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_expMulCLM σ c (expIccLp σ d), coeFn_expIccLp σ d,
    coeFn_expIccLp σ (c + d)] with t hmul hd hcd
  rw [hmul, hd, hcd, ← Complex.exp_add]; congr 1; ring

/-- Hilbert-space adjoint formula `(expMulCLM σ c).adjoint = expMulCLM σ (-star c)`. -/
@[simp, grind =]
theorem adjoint_expMulCLM (σ : ℝ) (c : ℂ) :
    ContinuousLinearMap.adjoint (expMulCLM σ c) = expMulCLM σ (-star c) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_expMulCLM σ (-star c) x, coeFn_expMulCLM σ c y] with t hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply, map_mul, Complex.star_def, ← Complex.exp_conj,
    Complex.conj_I, map_neg, Complex.conj_conj, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
  ring

/-- Every bounded exponential multiplication operator `expMulCLM σ c` is normal. -/
theorem isStarNormal_expMulCLM (σ : ℝ) (c : ℂ) : IsStarNormal (expMulCLM σ c) :=
  ⟨by rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, adjoint_expMulCLM,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← expMulCLM_add,
      ← expMulCLM_add, add_comm]⟩

/-- Bounded pointwise multiplication by `t ↦ exp (i c t)` as a continuous linear equivalence on
`L²([-σ, σ], ℂ)` with inverse `expMulCLM σ (-c)`. -/
def expMulCLE (σ : ℝ) (c : ℂ) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) ≃L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (expMulCLM σ c) (expMulCLM σ (-c))
    (by rw [← expMulCLM_add, add_neg_cancel, expMulCLM_zero])
    (by rw [← expMulCLM_add, neg_add_cancel, expMulCLM_zero])

@[simp, grind =]
theorem toContinuousLinearMap_expMulCLE (σ : ℝ) (c : ℂ) :
    (expMulCLE σ c : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) = expMulCLM σ c :=
  ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _

@[simp, grind =]
theorem coe_expMulCLE (σ : ℝ) (c : ℂ) (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    expMulCLE σ c F = expMulCLM σ c F := by rfl

@[simp, grind =]
theorem symm_expMulCLE (σ : ℝ) (c : ℂ) : (expMulCLE σ c).symm = expMulCLE σ (-c) := by
  refine ContinuousLinearEquiv.ext (funext fun F ↦ (expMulCLE σ c).injective ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply, coe_expMulCLE, coe_expMulCLE,
    ← ContinuousLinearMap.comp_apply, ← expMulCLM_add, add_neg_cancel, expMulCLM_zero,
    ContinuousLinearMap.id_apply]

/-- `expMulCLM σ c` is injective for every `c : ℂ`. -/
theorem injective_expMulCLM (σ : ℝ) (c : ℂ) : Function.Injective (expMulCLM σ c) :=
  (expMulCLE σ c).injective

/-- `expMulCLM σ c` is surjective for every `c : ℂ`. -/
theorem surjective_expMulCLM (σ : ℝ) (c : ℂ) : Function.Surjective (expMulCLM σ c) :=
  (expMulCLE σ c).surjective

/-- `expMulCLM σ c` has dense range in `L²([-σ, σ], ℂ)` for every `c : ℂ`. -/
theorem denseRange_expMulCLM (σ : ℝ) (c : ℂ) : DenseRange (expMulCLM σ c) :=
  (surjective_expMulCLM σ c).denseRange

end MeasureTheory.Lp

/-! ### 2. Carleman's uniqueness and exponential completeness theorems -/

namespace Complex

private lemma cayley_im_circleMap {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr0 : 0 < r) (hr1 : r < 1)
    (θ : ℝ) :
    |((x₀ : ℂ) * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).im| =
      x₀ * (2 * r * |Real.sin θ|) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    nlinarith [Real.cos_le_one θ, sq_nonneg (1 - r)]
  have hzeta : circleMap 0 r θ = ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * I := by
    rw [circleMap_zero, exp_mul_I]; push_cast; ring
  have hnsq : normSq (1 - circleMap 0 r θ) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [hzeta, normSq_apply]
    simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, sub_im, one_im, add_im, mul_im, zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdiv : (x₀ : ℂ) * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ) =
      ((x₀ : ℂ) * (1 + circleMap 0 r θ) * conj (1 - circleMap 0 r θ)) /
        (normSq (1 - circleMap 0 r θ) : ℂ) := by
    have hmul : (1 - circleMap 0 r θ) * conj (1 - circleMap 0 r θ) =
        (normSq (1 - circleMap 0 r θ) : ℂ) := mul_conj _
    have hne : 1 - circleMap 0 r θ ≠ 0 := normSq_pos.mp (hnsq ▸ hden_pos)
    have hnsq_ne : (normSq (1 - circleMap 0 r θ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (hnsq ▸ hden_pos.ne')
    rw [div_eq_div_iff hne hnsq_ne, mul_assoc, ← hmul]; ring
  have hnum : ((x₀ : ℂ) * (1 + circleMap 0 r θ) * conj (1 - circleMap 0 r θ)).im =
      x₀ * (2 * r * Real.sin θ) := by
    rw [hzeta]
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, one_im, mul_im, zero_add, sub_re, sub_im, zero_sub,
      conj_re, conj_im, neg_neg]
    ring
  rw [hdiv, div_ofReal_im, hnum, hnsq, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
    abs_of_pos hx₀, abs_of_pos (by positivity : 0 < 2 * r)]

private lemma circleAverage_abs_cayley_im {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ : ℂ ↦ |((x₀ : ℂ) * (1 + ζ) / (1 - ζ)).im|) 0 r =
      (2 * x₀ / Real.pi) * Real.log ((1 + r) / (1 - r)) := by
  have hden : ∀ θ : ℝ, 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := fun θ ↦ by
    nlinarith [Real.cos_le_one θ, sq_nonneg (1 - r)]
  set F : ℝ → ℝ := fun θ ↦ Real.log (1 - 2 * r * Real.cos θ + r ^ 2)
  have hF_deriv : ∀ θ : ℝ,
      HasDerivAt F (2 * r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * r * Real.cos t + r ^ 2)
        (2 * r * Real.sin θ) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul (2 * r))
        |>.add (hasDerivAt_const θ (r ^ 2)) using 1; ring
    exact h1.log (hden θ).ne'
  have hint1 : ∫ θ in (0 : ℝ)..Real.pi,
      2 * r * |Real.sin θ| / (1 - 2 * r * Real.cos θ + r ^ 2) = F Real.pi - F 0 := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦
        2 * r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2)) fun θ hθ ↦ by
      dsimp only
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ)
      (ContinuousOn.intervalIntegrable
        (by fun_prop (disch := intro x _; exact (hden x).ne')))
  have hint2 : ∫ θ in Real.pi..(2 * Real.pi),
      2 * r * |Real.sin θ| / (1 - 2 * r * Real.cos θ + r ^ 2) = F Real.pi - F (2 * Real.pi) := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦
        -(2 * r * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2))) fun θ hθ ↦ by
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsin : Real.sin θ ≤ 0 := by
        have hs := Real.sin_nonneg_of_mem_Icc
          (show θ - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        rw [Real.sin_sub_pi] at hs; linarith
      rw [abs_of_nonpos hsin]; ring]
    have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.pi) (b := 2 * Real.pi)
      (fun θ _ ↦ (hF_deriv θ).neg)
      (ContinuousOn.intervalIntegrable
        (by fun_prop (disch := intro x _; exact (hden x).ne')))
    dsimp only [Pi.neg_apply] at hneg; linarith
  have hF0 : F 0 = 2 * Real.log (1 - r) := by
    dsimp only [F]; rw [Real.cos_zero, show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring,
      Real.log_pow, Nat.cast_ofNat]
  have hF2pi : F (2 * Real.pi) = F 0 := by dsimp only [F]; rw [Real.cos_two_pi, Real.cos_zero]
  have hFpi : F Real.pi = 2 * Real.log (1 + r) := by
    dsimp only [F]; rw [Real.cos_pi, show 1 - 2 * r * (-1) + r ^ 2 = (1 + r) ^ 2 by ring,
      Real.log_pow, Nat.cast_ofNat]
  rw [Real.circleAverage_def, smul_eq_mul]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      |((x₀ : ℂ) * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).im|) =
      x₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * r * |Real.sin θ| / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [cayley_im_circleMap hx₀ hr0 hr1 θ, mul_div_assoc]
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (ContinuousOn.intervalIntegrable (by fun_prop (disch := intro x _; exact (hden x).ne')))
    (ContinuousOn.intervalIntegrable (by fun_prop (disch := intro x _; exact (hden x).ne'))),
    hint1, hint2, hF2pi, hFpi, hF0, Real.log_div (by linarith) (by linarith)]
  field_simp [Real.pi_ne_zero]; ring

private lemma sum_inv_nat_shift_ge_log (K₀ N M₀ : ℕ) (hK : K₀ ≤ N) (hM : 1 ≤ M₀) :
    Real.log ((N + 1 + M₀ : ℕ) : ℝ) - Real.log ((K₀ + M₀ : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc K₀ N, (1 / ((k + M₀ : ℕ) : ℝ)) := by
  have hstep : ∀ k : ℕ, Real.log ((k + 1 + M₀ : ℕ) : ℝ) - Real.log ((k + M₀ : ℕ) : ℝ) ≤
      1 / ((k + M₀ : ℕ) : ℝ) := fun k ↦ by
    have hpos : (0 : ℝ) < ((k + M₀ : ℕ) : ℝ) := by positivity
    have hdiv : ((k + 1 + M₀ : ℕ) : ℝ) / ((k + M₀ : ℕ) : ℝ) =
        1 + 1 / ((k + M₀ : ℕ) : ℝ) := by push_cast; field_simp [hpos.ne']; ring
    rw [← Real.log_div (by positivity) hpos.ne', hdiv]
    exact Real.log_le_iff_le_exp (by positivity) |>.mpr
      (by linarith [Real.add_one_le_exp (1 / ((k + M₀ : ℕ) : ℝ))])
  refine Nat.le_induction ?_ ?_ N hK
  · rw [Finset.Icc_self, Finset.sum_singleton]; exact hstep K₀
  · intro n hkn ih
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hkn)]
    linarith [hstep (n + 1)]

private lemma jensen_zero_sum_le_circleAverage {H : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 1)) (hH0 : H 0 ≠ 0)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ k, 0 < ζ k) (hζ_inj : Function.Injective ζ)
    (hH_zero : ∀ k, H (ζ k : ℂ) = 0) (s : Finset ℕ) (hs_le : ∀ k ∈ s, ζ k ≤ r) :
    ∑ k ∈ s, Real.log (r / ζ k) + Real.log ‖H 0‖ ≤
      Real.circleAverage (fun w : ℂ ↦ Real.log ‖H w‖) 0 r := by
  have hH_cb : AnalyticOnNhd ℂ H (closedBall 0 r) := hH_an.mono (closedBall_subset_ball hr1)
  have hH_cb' : AnalyticOnNhd ℂ H (closedBall 0 |r|) := by rwa [abs_of_pos hr0]
  have hjensen := hH_cb'.circleAverage_log_norm hH0
  rw [abs_of_pos hr0] at hjensen; rw [hjensen]
  let u : ℕ → ℂ := fun k ↦ (ζ k : ℂ)
  have hu_inj : Function.Injective u := fun a b hab ↦ hζ_inj (ofReal_injective hab)
  have hu_norm : ∀ k, ‖u k‖ = ζ k := fun k ↦ by
    dsimp only [u]; rw [norm_real, Real.norm_of_nonneg (hζ_pos k).le]
  have hu_cb : ∀ k ∈ s, u k ∈ closedBall (0 : ℂ) r := fun k hk ↦ by
    rw [mem_closedBall, dist_zero_right, hu_norm]; exact hs_le k hk
  have hdiv_ge : ∀ k ∈ s, (1 : ℝ) ≤ MeromorphicOn.divisor H (closedBall 0 r) (u k) :=
    fun k hk ↦ by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hH_cb (hu_cb k hk)]
      have hntop : analyticOrderAt H (u k) ≠ ⊤ := fun htop ↦
        hH0 (hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
          ((closedBall_subset_ball hr1) (hu_cb k hk)) (analyticOrderAt_eq_top.mp htop)
          (mem_ball_self zero_lt_one))
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
        have hne0 : analyticOrderAt H (u k) ≠ 0 := by
          rw [ne_eq, (hH_cb (u k) (hu_cb k hk)).analyticOrderAt_eq_zero]
          exact not_not.mpr (hH_zero k)
        exact hne0 (by rw [← hm, hm0]; rfl)
      rw [← hm, ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]; exact_mod_cast hm1
  let term : ℂ → ℝ := fun w ↦
    (MeromorphicOn.divisor H (closedBall 0 r) w : ℝ) * Real.log (r * ‖0 - w‖⁻¹)
  have hterm_nn : ∀ w : ℂ, 0 ≤ term w := fun w ↦ by
    dsimp only [term]
    by_cases hw : w ∈ closedBall (0 : ℂ) r
    · by_cases hw0 : w = 0
      · subst hw0; rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hH_cb hw,
          (hH_cb 0 hw).analyticOrderAt_eq_zero.mpr hH0]; simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH_cb w)
          (Real.log_nonneg ?_)
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hw0)]
        simpa [mem_closedBall, dist_zero_right] using hw
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw, Int.cast_zero, zero_mul]
  have hsupp : term.support.Finite :=
    ((MeromorphicOn.divisor H (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset
      fun w hw h0 ↦ hw (by dsimp only [term]; rw [h0, Int.cast_zero, zero_mul])
  have hle : ∑ k ∈ s, Real.log (r / ζ k) ≤ ∑ᶠ w, term w := by
    let S : Finset ℂ := hsupp.toFinset ∪ s.image u
    rw [finsum_eq_sum_of_support_subset _ (fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hw)))]
    calc ∑ k ∈ s, Real.log (r / ζ k) ≤ ∑ w ∈ s.image u, term w := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hu_inj hab)]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hlog_nn : 0 ≤ Real.log (r / ζ k) :=
            Real.log_nonneg ((one_le_div (hζ_pos k)).mpr (hs_le k hk))
          dsimp only [term]; rw [zero_sub, norm_neg, hu_norm, ← div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right (hdiv_ge k hk) hlog_nn
      _ ≤ ∑ w ∈ S, term w :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ ↦ hterm_nn w
  linarith [hle]

/-- **Carleman's Uniqueness Theorem** (eventual lower-density form): an entire function `G`
satisfying `‖G z‖ ≤ M * exp (σ * |z.im|)` (`0 ≤ σ`) that vanishes along a strictly increasing
positive sequence `lam : ℕ → ℝ` satisfying `D * lam n ≤ n` eventually for some `D > σ / π`
vanishes identically on `ℂ`. -/
theorem eq_zero_of_differentiable_norm_le_exp_of_eventually_le {σ M D : ℝ} (hσ : 0 ≤ σ)
    (hD : σ / Real.pi < D) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hbd : ∀ z : ℂ, ‖G z‖ ≤ M * Real.exp (σ * |z.im|))
    {lam : ℕ → ℝ} (hmono : StrictMono lam) (hpos : ∀ n : ℕ, 0 < lam n)
    (hdens : ∀ᶠ n : ℕ in Filter.atTop, D * lam n ≤ (n : ℝ))
    (hzero : ∀ n : ℕ, G (lam n) = 0) (z : ℂ) : G z = 0 := by
  by_contra hGne
  have hD_pos : 0 < D := lt_of_le_of_lt (div_nonneg hσ Real.pi_pos.le) hD
  have hG_an : AnalyticOnNhd ℂ G Set.univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_lt⟩, hGx₀⟩ : ∃ x₀ ∈ Set.Ioo (0 : ℝ) (lam 0), G (x₀ : ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    set x₁ : ℝ := lam 0 / 2
    have hx₁_pos : 0 < x₁ := half_pos (hpos 0)
    have hfreq : ∃ᶠ w in 𝓝[≠] (x₁ : ℂ), G w = 0 := by
      rw [Filter.frequently_iff]; intro U hU
      obtain ⟨V, hVo, hx₁V, hVU⟩ := mem_nhdsWithin.mp hU
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo (x₁ : ℂ) hx₁V
      set ε : ℝ := min (δ / 2) (lam 0 / 4)
      have hε : 0 < ε := lt_min (half_pos hδ) (by linarith [hpos 0])
      refine ⟨((x₁ + ε : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hall (x₁ + ε) ⟨by linarith, ?_⟩⟩
      · rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          add_sub_cancel_left, abs_of_pos hε]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · exact fun heq ↦ by linarith [ofReal_injective heq]
      · linarith [min_le_right (δ / 2) (lam 0 / 4), show x₁ = lam 0 / 2 from rfl]
    exact hGne (hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (x₁ : ℂ)) hfreq (Set.mem_univ z))
  set M' : ℝ := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'_ge
  have hbd' : ∀ w : ℂ, ‖G w‖ ≤ M' * Real.exp (σ * |w.im|) := fun w ↦
    (hbd w).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_nonneg _))
  let Φ : ℂ → ℂ := fun ζ ↦ (x₀ : ℂ) * (1 + ζ) / (1 - ζ)
  let H : ℂ → ℂ := fun ζ ↦ G (Φ ζ)
  have hone_sub_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := fun ζ hζ h0 ↦ by
    rw [mem_ball, dist_zero_right, (sub_eq_zero.mp h0).symm, norm_one] at hζ
    exact lt_irrefl _ hζ
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 1) :=
    (hG.comp_differentiableOn (((differentiableOn_const (x₀ : ℂ)).mul
      ((differentiableOn_const (1 : ℂ)).add differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) hone_sub_ne)).analyticOnNhd
      Metric.isOpen_ball
  have hH0 : H 0 ≠ 0 := by simpa [H, Φ] using hGx₀
  let ζ : ℕ → ℝ := fun n ↦ 1 - 2 * x₀ / (lam n + x₀)
  have hlam_gt : ∀ n : ℕ, x₀ < lam n := fun n ↦ hx₀_lt.trans_le (hmono.monotone n.zero_le)
  have hζ_pos : ∀ n : ℕ, 0 < ζ n := fun n ↦ by
    dsimp only [ζ]
    have hdiv : 2 * x₀ / (lam n + x₀) < 1 :=
      (div_lt_one (by linarith [hlam_gt n])).mpr (by linarith [hlam_gt n])
    linarith
  have hζ_mono : StrictMono ζ := fun m n hmn ↦ by
    dsimp only [ζ]
    linarith [div_lt_div_of_pos_left (by positivity : 0 < 2 * x₀)
      (by linarith [hlam_gt m]) (by linarith [hmono hmn] : lam m + x₀ < lam n + x₀)]
  have hH_zero : ∀ n : ℕ, H (ζ n : ℂ) = 0 := fun n ↦ by
    have hden : (lam n + x₀ : ℂ) ≠ 0 := mod_cast (by linarith [hlam_gt n] : lam n + x₀ ≠ 0)
    have hΦ : Φ (ζ n : ℂ) = (lam n : ℂ) := by
      dsimp only [Φ, ζ]; push_cast
      field_simp [hden, ofReal_ne_zero.mpr hx₀_pos.ne']; ring
    dsimp only [H]; rw [hΦ, hzero n]
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hdens
  set K₀ : ℕ := max K₁ 1
  have hK₀_pos : 1 ≤ K₀ := le_max_right K₁ 1
  have hK₀ : ∀ k : ℕ, K₀ ≤ k → lam k ≤ (k : ℝ) / D := fun k hk ↦
    (le_div_iff₀' hD_pos).mpr (hK₁ k ((le_max_left K₁ 1).trans hk))
  set M₀ : ℕ := Nat.ceil (D * x₀) + 1
  have hM₀_pos : 1 ≤ M₀ := Nat.le_add_left 1 _
  have hDx₀_le : D * x₀ ≤ (M₀ : ℝ) := by
    rw [show M₀ = Nat.ceil (D * x₀) + 1 from rfl]; push_cast; linarith [Nat.le_ceil (D * x₀)]
  have hineq : ∀ R : ℝ, max (4 * x₀) (((K₀ : ℝ) + 1) / D + x₀) < R →
      2 * x₀ * (D - σ / Real.pi) * Real.log R ≤
        Real.log M' - Real.log ‖H 0‖ - (2 * x₀ * σ / Real.pi) * Real.log x₀ + 4 * x₀ * D +
          2 * x₀ * D * Real.log ((K₀ + M₀ : ℕ) : ℝ) - 2 * x₀ * D * Real.log D := by
    intro R hR
    have hR4 : 4 * x₀ < R := (le_max_left _ _).trans_lt hR
    have hRK : ((K₀ : ℝ) + 1) / D + x₀ < R := (le_max_right _ _).trans_lt hR
    have hR_pos : 0 < R := by linarith
    set r : ℝ := 1 - 2 * x₀ / R
    have hr_half : 1 / 2 < r := by
      linarith [(div_lt_iff₀ hR_pos).mpr (by linarith : 2 * x₀ < 1 / 2 * R)]
    have hr_pos : 0 < r := by linarith
    have hr_lt_one : r < 1 := by linarith [div_pos (by positivity : 0 < 2 * x₀) hR_pos]
    have hH_cb' : AnalyticOnNhd ℂ H (closedBall 0 |r|) := by
      rw [abs_of_pos hr_pos]; exact hH_an.mono (closedBall_subset_ball hr_lt_one)
    have hcont_im : ContinuousOn (fun θ : ℝ ↦ |(Φ (circleMap 0 r θ)).im|)
        (Set.uIcc 0 (2 * Real.pi)) :=
      continuous_abs.comp_continuousOn <| Complex.continuous_im.comp_continuousOn <|
        (continuousOn_const.mul
          (continuousOn_const.add (continuous_circleMap 0 r).continuousOn)).div
          (continuousOn_const.sub (continuous_circleMap 0 r).continuousOn) fun _ _ ↦
            hone_sub_ne _ (by simp [abs_of_pos hr_pos, hr_lt_one])
    have havg_le : Real.circleAverage (fun w : ℂ ↦ Real.log ‖H w‖) 0 r ≤
        Real.log M' + (2 * x₀ * σ / Real.pi) * (Real.log R - Real.log x₀) := by
      have hmono_avg : Real.circleAverage (fun w : ℂ ↦ Real.log ‖H w‖) 0 r ≤
          Real.circleAverage (fun w : ℂ ↦ Real.log M' + σ * |(Φ w).im|) 0 r := by
        refine Real.circleAverage_mono
          (hH_cb'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
          (ContinuousOn.intervalIntegrable
            (continuousOn_const.add (continuousOn_const.mul hcont_im))) fun w _ ↦ ?_
        rcases eq_or_ne (H w) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]
          exact add_nonneg (Real.log_nonneg hM'_ge) (mul_nonneg hσ (abs_nonneg _))
        · calc Real.log ‖H w‖ ≤ Real.log (M' * Real.exp (σ * |(Φ w).im|)) :=
                Real.log_le_log (norm_pos_iff.mpr h0) (hbd' (Φ w))
            _ = Real.log M' + σ * |(Φ w).im| := by
                rw [Real.log_mul hM'_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hc_smul : CircleIntegrable (fun w : ℂ ↦ σ • |(Φ w).im|) 0 r :=
        ContinuousOn.intervalIntegrable (continuousOn_const.mul hcont_im)
      have hadd := Real.circleAverage_add (c := (0 : ℂ)) (R := r)
        (f₁ := fun _ : ℂ ↦ Real.log M') (f₂ := fun w : ℂ ↦ σ • |(Φ w).im|)
        (circleIntegrable_const _ _ _) hc_smul
      change Real.circleAverage (fun w : ℂ ↦ Real.log M' + σ * |(Φ w).im|) 0 r = _ at hadd
      rw [Real.circleAverage_const,
        Real.circleAverage_fun_smul (a := σ) (f := fun w : ℂ ↦ |(Φ w).im|),
        smul_eq_mul, circleAverage_abs_cayley_im hx₀_pos hr_pos hr_lt_one] at hadd
      have hlog_le : Real.log ((1 + r) / (1 - r)) ≤ Real.log R - Real.log x₀ := by
        have hquot : (1 + r) / (1 - r) ≤ R / x₀ := by
          rw [show 1 - r = 2 * x₀ / R by ring, div_le_iff₀ (div_pos (by positivity) hR_pos)]
          have : (R / x₀) * (2 * x₀ / R) = 2 := by field_simp [hx₀_pos.ne', hR_pos.ne']
          linarith
        rw [← Real.log_div hR_pos.ne' hx₀_pos.ne']
        exact Real.log_le_log (div_pos (by linarith) (by linarith)) hquot
      have hrw : σ * (2 * x₀ / Real.pi * Real.log ((1 + r) / (1 - r))) =
          (2 * x₀ * σ / Real.pi) * Real.log ((1 + r) / (1 - r)) := by ring
      have hmul_le := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * x₀ * σ / Real.pi)
      linarith [hmono_avg, hadd, hrw, hmul_le]
    set N : ℕ := Nat.floor (D * (R - x₀))
    have hRx_nn : 0 ≤ D * (R - x₀) := mul_nonneg hD_pos.le (by linarith)
    have hDR_gt : (K₀ : ℝ) + 1 < D * (R - x₀) :=
      (div_lt_iff₀' hD_pos).mp (lt_sub_iff_add_lt.mpr hRK)
    have hK₀N : K₀ ≤ N := by
      have : K₀ + 1 ≤ N := Nat.le_floor (by exact_mod_cast hDR_gt.le)
      omega
    have hN_le_DR : (N : ℝ) ≤ D * R := (Nat.floor_le hRx_nn).trans (by nlinarith)
    have hs_le : ∀ k ∈ Finset.Icc K₀ N, ζ k ≤ r := fun k hk ↦ by
      have hk1 : K₀ ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : (k : ℝ) ≤ N := mod_cast (Finset.mem_Icc.mp hk).2
      have hlam_le : lam k + x₀ ≤ R := by
        calc lam k + x₀ ≤ (k : ℝ) / D + x₀ := by linarith [hK₀ k hk1]
          _ ≤ (N : ℝ) / D + x₀ := by gcongr
          _ ≤ (D * (R - x₀)) / D + x₀ := by gcongr; exact Nat.floor_le hRx_nn
          _ = R := by field_simp [hD_pos.ne']; ring
      dsimp only [ζ]
      have : 2 * x₀ / R ≤ 2 * x₀ / (lam k + x₀) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith [hlam_gt k]) hlam_le
      linarith [show r = 1 - 2 * x₀ / R from rfl]
    have hsum_jensen := jensen_zero_sum_le_circleAverage hr_pos hr_lt_one hH_an hH0 hζ_pos
      hζ_mono.injective hH_zero (Finset.Icc K₀ N) hs_le
    have hlog_r_ge : -(4 * x₀ / R) ≤ Real.log r := by
      have hrinv : r⁻¹ - 1 ≤ 4 * x₀ / R := by
        rw [sub_le_iff_le_add, add_comm, inv_le_iff_one_le_mul₀ hr_pos]
        have hprod : (1 + 4 * x₀ / R) * r = 1 + (2 * x₀ / R) * (1 - 4 * x₀ / R) := by
          rw [show r = 1 - 2 * x₀ / R from rfl]; ring
        have h1m4 : 0 ≤ 1 - 4 * x₀ / R := by linarith [(div_lt_one hR_pos).mpr hR4]
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * x₀ / R) h1m4]
      have hlog_inv : Real.log (r⁻¹) ≤ r⁻¹ - 1 :=
        Real.log_le_iff_le_exp (inv_pos.mpr hr_pos) |>.mpr
          (by linarith [Real.add_one_le_exp (r⁻¹ - 1)])
      rw [Real.log_inv] at hlog_inv; linarith
    have hterm_low : ∀ k ∈ Finset.Icc K₀ N,
        -(4 * x₀ / R) + 2 * x₀ * D * (1 / ((k + M₀ : ℕ) : ℝ)) ≤ Real.log (r / ζ k) :=
      fun k hk ↦ by
        rw [Real.log_div hr_pos.ne' (hζ_pos k).ne']
        have hlog_ζ : Real.log (ζ k) ≤ -(2 * x₀ / (lam k + x₀)) :=
          Real.log_le_iff_le_exp (hζ_pos k) |>.mpr
            (by dsimp only [ζ]; linarith [Real.add_one_le_exp (-(2 * x₀ / (lam k + x₀)))])
        have hlam_ub : lam k + x₀ ≤ ((k + M₀ : ℕ) : ℝ) / D := by
          have h1 := hK₀ k (Finset.mem_Icc.mp hk).1
          have h2 : (k : ℝ) + D * x₀ ≤ ((k + M₀ : ℕ) : ℝ) := by push_cast; linarith
          calc lam k + x₀ ≤ (k : ℝ) / D + x₀ := by linarith
            _ = ((k : ℝ) + D * x₀) / D := by field_simp [hD_pos.ne']
            _ ≤ ((k + M₀ : ℕ) : ℝ) / D := by gcongr
        have hpos_km : (0 : ℝ) < ((k + M₀ : ℕ) : ℝ) := by positivity
        have hfrac : 2 * x₀ * D * (1 / ((k + M₀ : ℕ) : ℝ)) ≤ 2 * x₀ / (lam k + x₀) := by
          calc 2 * x₀ * D * (1 / ((k + M₀ : ℕ) : ℝ))
              = 2 * x₀ / (((k + M₀ : ℕ) : ℝ) / D) := by field_simp [hD_pos.ne', hpos_km.ne']
            _ ≤ 2 * x₀ / (lam k + x₀) :=
                div_le_div_of_nonneg_left (by positivity) (by linarith [hlam_gt k]) hlam_ub
        linarith
    have hcard_le : ((Finset.Icc K₀ N).card : ℝ) ≤ D * R := by
      rw [Nat.card_Icc]; exact (Nat.cast_le.mpr (by omega : N + 1 - K₀ ≤ N)).trans hN_le_DR
    have h1 := Finset.sum_le_sum hterm_low
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have h2 : -(4 * x₀ * D) ≤ ((Finset.Icc K₀ N).card : ℝ) * -(4 * x₀ / R) := by
      rw [mul_neg, neg_le_neg_iff]
      calc ((Finset.Icc K₀ N).card : ℝ) * (4 * x₀ / R) ≤ D * R * (4 * x₀ / R) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * x₀ * D := by field_simp [hR_pos.ne']
    have h3 := sum_inv_nat_shift_ge_log K₀ N M₀ hK₀N hM₀_pos
    have hNM_gt : D * R < ((N + 1 + M₀ : ℕ) : ℝ) := by
      have hlt1 : D * (R - x₀) < (N : ℝ) + 1 := Nat.lt_floor_add_one _; push_cast; nlinarith
    have hlog_NM : Real.log D + Real.log R ≤ Real.log ((N + 1 + M₀ : ℕ) : ℝ) := by
      rw [← Real.log_mul hD_pos.ne' hR_pos.ne']; exact Real.log_le_log (by positivity) hNM_gt.le
    have h4 : 2 * x₀ * D * (Real.log D + Real.log R - Real.log ((K₀ + M₀ : ℕ) : ℝ)) ≤
        2 * x₀ * D * ∑ k ∈ Finset.Icc K₀ N, (1 / ((k + M₀ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [h3, hlog_NM]) (by positivity)
    have h5 : 2 * x₀ * (D - σ / Real.pi) * Real.log R =
        2 * x₀ * D * (Real.log D + Real.log R - Real.log ((K₀ + M₀ : ℕ) : ℝ)) -
          (2 * x₀ * σ / Real.pi) * (Real.log R - Real.log x₀) -
          2 * x₀ * D * Real.log D + 2 * x₀ * D * Real.log ((K₀ + M₀ : ℕ) : ℝ) -
          (2 * x₀ * σ / Real.pi) * Real.log x₀ := by ring
    linarith [havg_le, hsum_jensen, h1, h2, h4, h5]
  set C_rhs : ℝ := Real.log M' - Real.log ‖H 0‖ - (2 * x₀ * σ / Real.pi) * Real.log x₀ +
    4 * x₀ * D + 2 * x₀ * D * Real.log ((K₀ + M₀ : ℕ) : ℝ) - 2 * x₀ * D * Real.log D
  have hgap : 0 < 2 * x₀ * (D - σ / Real.pi) := mul_pos (by positivity) (sub_pos.mpr hD)
  set B₀ : ℝ := max (4 * x₀) (((K₀ : ℝ) + 1) / D + x₀)
  set E₀ : ℝ := Real.exp ((|C_rhs| + 1) / (2 * x₀ * (D - σ / Real.pi)))
  set R₀ : ℝ := max B₀ E₀ + 1
  have hR₀_gt : B₀ < R₀ := by linarith [le_max_left B₀ E₀]
  have hR₀_exp : E₀ < R₀ := by linarith [le_max_right B₀ E₀]
  have hlog_gt : (|C_rhs| + 1) / (2 * x₀ * (D - σ / Real.pi)) < Real.log R₀ := by
    rw [← Real.log_exp ((|C_rhs| + 1) / (2 * x₀ * (D - σ / Real.pi)))]
    exact Real.log_lt_log (Real.exp_pos _) hR₀_exp
  have hprod_gt : |C_rhs| + 1 < 2 * x₀ * (D - σ / Real.pi) * Real.log R₀ := by
    linarith [(div_lt_iff₀' hgap).mp hlog_gt]
  linarith [hineq R₀ hR₀_gt, le_abs_self C_rhs]

/-- **Carleman's Uniqueness Theorem**: an entire function `G` satisfying
`‖G z‖ ≤ M * exp (σ * |z.im|)` (`0 ≤ σ`) that vanishes along a strictly increasing positive
sequence `lam : ℕ → ℝ` with `liminf_{n → ∞} (n / lam n) > σ / π` vanishes identically on `ℂ`. -/
theorem eq_zero_of_differentiable_norm_le_exp_of_liminf_gt {σ M : ℝ} (hσ : 0 ≤ σ)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hbd : ∀ z : ℂ, ‖G z‖ ≤ M * Real.exp (σ * |z.im|))
    {lam : ℕ → ℝ} (hmono : StrictMono lam) (hpos : ∀ n : ℕ, 0 < lam n)
    (hdens : ((σ / Real.pi : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop)
    (hzero : ∀ n : ℕ, G (lam n) = 0) (z : ℂ) : G z = 0 := by
  generalize hL :
    Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop = L at hdens
  obtain ⟨D, hD, hDL⟩ : ∃ D : ℝ, σ / Real.pi < D ∧ (D : EReal) < L := by
    induction L using EReal.rec with
    | bot => exact absurd hdens not_lt_bot
    | coe l =>
      have hl : σ / Real.pi < l := EReal.coe_lt_coe_iff.mp hdens
      exact ⟨(σ / Real.pi + l) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨σ / Real.pi + 1, by linarith, EReal.coe_lt_top _⟩
  rw [← hL] at hDL
  have hev' : ∀ᶠ n : ℕ in Filter.atTop, D * lam n ≤ (n : ℝ) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hDL] with n hn
    exact ((lt_div_iff₀ (hpos n)).mp (EReal.coe_lt_coe_iff.mp hn)).le
  exact eq_zero_of_differentiable_norm_le_exp_of_eventually_le hσ hD hG hbd hmono hpos hev' hzero z

end Complex

namespace ContinuousMap

private def iCoordIcc (σ : ℝ) : C(Set.Icc (-σ) σ, ℂ) :=
  ⟨fun t ↦ Complex.I * (t.val : ℂ), by fun_prop⟩

private lemma expIcc_eq_normedSpace_exp (σ : ℝ) (z : ℂ) :
    expIcc σ z = NormedSpace.exp (z • iCoordIcc σ) := by
  ext t
  have hmap := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ t)
    (ContinuousMap.evalCLM ℂ t).continuous (z • iCoordIcc σ)
  rw [ContinuousMap.evalAlgHom_apply] at hmap
  rw [hmap, ← Complex.exp_eq_exp_ℂ, expIcc_apply]
  congr 1; simp [iCoordIcc, mul_left_comm, mul_comm]

private lemma hasDerivAt_expIcc (σ : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ expIcc σ w) (expIcc σ z * iCoordIcc σ) z := by
  simp_rw [expIcc_eq_normedSpace_exp]
  exact hasDerivAt_exp_smul_const (iCoordIcc σ) z

/-- **Carleman's Exponential Completeness Theorem** in `C([-σ, σ], ℂ)`: for `0 ≤ σ` and a
strictly increasing positive frequency sequence `lam : ℕ → ℝ` with
`liminf_{n → ∞} (n / lam n) > σ / π`, the complex linear span of `{expIcc σ (lam n) | n : ℕ}`
is dense in `C(Set.Icc (-σ) σ, ℂ)`. -/
theorem dense_span_expIcc_of_liminf_gt {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℕ → ℝ}
    (hmono : StrictMono lam) (hpos : ∀ n : ℕ, 0 < lam n)
    (hdens : ((σ / Real.pi : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop) :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIcc σ (lam n)) :
      Set C(Set.Icc (-σ) σ, ℂ)) := by
  let S : Submodule ℂ C(Set.Icc (-σ) σ, ℂ) :=
    Submodule.span ℂ (Set.range fun n : ℕ ↦ expIcc σ (lam n))
  rw [dense_iff_closure_eq, ← S.topologicalClosure_coe]
  by_contra hnot_univ
  have hne_top : S.topologicalClosure ≠ ⊤ := fun htop ↦ hnot_univ (by rw [htop]; rfl)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : C(Set.Icc (-σ) σ, ℂ), f₀ ∉ S.topologicalClosure := by
    by_contra hall; push Not at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨Λ, u, ha, hx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.topologicalClosure.restrictScalars ℝ).convex S.isClosed_topologicalClosure hf₀
  have hu_pos : 0 < u := by simpa using ha 0 S.topologicalClosure.zero_mem
  have hΛ_ker : ∀ g ∈ S.topologicalClosure, Λ g = 0 := fun g hg ↦ by
    by_contra hg0
    have hlt := ha _ (S.topologicalClosure.smul_mem ((u : ℂ) / Λ g) hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0, RCLike.re_eq_complex_re,
      Complex.ofReal_re] at hlt
    exact lt_irrefl u hlt
  have hΛ_f₀ : Λ f₀ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; linarith
  let G : ℂ → ℂ := fun z ↦ Λ (expIcc σ z)
  have hG_diff : Differentiable ℂ G := fun z ↦
    (Λ.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_expIcc σ z)).differentiableAt
  have hG_bd : ∀ z : ℂ, ‖G z‖ ≤ ‖Λ‖ * Real.exp (σ * |z.im|) := fun z ↦
    (Λ.le_opNorm (expIcc σ z)).trans
      (mul_le_mul_of_nonneg_left (norm_expIcc_le σ z) (norm_nonneg Λ))
  have hG_eq_zero : ∀ z : ℂ, G z = 0 :=
    Complex.eq_zero_of_differentiable_norm_le_exp_of_liminf_gt hσ hG_diff hG_bd hmono hpos hdens
      fun n ↦ hΛ_ker _ (S.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩))
  have hpow_zero : ∀ k : ℕ, ∀ z : ℂ, Λ (expIcc σ z * iCoordIcc σ ^ k) = 0 := by
    intro k; induction k with
    | zero => intro z; simpa using hG_eq_zero z
    | succ k ih =>
      intro z
      have hm := (hasDerivAt_expIcc σ z).mul_const (iCoordIcc σ ^ k)
      rw [mul_assoc, ← pow_succ'] at hm
      have hconst : (Λ ∘ fun w : ℂ ↦ expIcc σ w * iCoordIcc σ ^ k) = fun _ ↦ 0 := funext ih
      exact (Λ.hasFDerivAt.comp_hasDerivAt z hm).unique (hconst ▸ hasDerivAt_const z (0 : ℂ))
  let coordIcc : C(Set.Icc (-σ) σ, ℂ) := ⟨fun t ↦ (t.val : ℂ), by fun_prop⟩
  have hΛ_coord_pow : ∀ k : ℕ, Λ (coordIcc ^ k) = 0 := fun k ↦ by
    have h0 := hpow_zero k 0
    rw [expIcc_zero, one_mul, show iCoordIcc σ ^ k = (Complex.I ^ k) • (coordIcc ^ k) by
      ext t; simp [iCoordIcc, coordIcc, mul_pow], map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k Complex.I_ne_zero)
  let ofRealMap : C(Set.Icc (-σ) σ, ℝ) →L[ℝ] C(Set.Icc (-σ) σ, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun t ↦ (g t : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
        map_add' := fun _ _ ↦ by ext t; simp
        map_smul' := fun _ _ ↦ by ext t; simp }
      1 fun g ↦ by
        rw [one_mul]
        exact (norm_le _ (norm_nonneg g)).mpr fun t ↦ by simpa using norm_coe_le_norm g t
  have hΛ_ofReal_poly : (polynomialFunctions (Set.Icc (-σ) σ) : Set C(Set.Icc (-σ) σ, ℝ)) ⊆
      {g | Λ (ofRealMap g) = 0} := by
    rintro _ ⟨p, -, rfl⟩
    change Λ (ofRealMap (p.toContinuousMapOn (Set.Icc (-σ) σ))) = 0
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [show (p + q).toContinuousMapOn (Set.Icc (-σ) σ) =
        p.toContinuousMapOn _ + q.toContinuousMapOn _ by ext t; simp,
        map_add, map_add, hp, hq, add_zero]
    | monomial k a =>
      rw [show (Polynomial.monomial k a).toContinuousMapOn (Set.Icc (-σ) σ) =
        a • (Polynomial.X ^ k : Polynomial ℝ).toContinuousMapOn _ by ext t; simp,
        ofRealMap.map_smul,
        show ofRealMap ((Polynomial.X ^ k : Polynomial ℝ).toContinuousMapOn _) = coordIcc ^ k by
          ext t; simp [ofRealMap, coordIcc],
        show (a : ℝ) • (coordIcc ^ k) = (a : ℂ) • (coordIcc ^ k) by ext t; simp,
        map_smul, hΛ_coord_pow k, smul_zero]
  have hΛ_ofReal : ∀ g : C(Set.Icc (-σ) σ, ℝ), Λ (ofRealMap g) = 0 := fun g ↦
    closure_minimal hΛ_ofReal_poly
      (isClosed_eq (Λ.continuous.comp ofRealMap.continuous) continuous_const)
      (continuousMap_mem_polynomialFunctions_closure (-σ) σ g)
  let rePart : C(Set.Icc (-σ) σ, ℝ) := ⟨fun t ↦ (f₀ t).re, Complex.continuous_re.comp f₀.continuous⟩
  let imPart : C(Set.Icc (-σ) σ, ℝ) := ⟨fun t ↦ (f₀ t).im, Complex.continuous_im.comp f₀.continuous⟩
  apply hΛ_f₀
  rw [show f₀ = ofRealMap rePart + Complex.I • ofRealMap imPart by
    ext t; simp [ofRealMap, rePart, imPart, mul_comm Complex.I, Complex.re_add_im],
    map_add, map_smul, hΛ_ofReal rePart, hΛ_ofReal imPart, smul_zero, add_zero]

end ContinuousMap

namespace MeasureTheory.Lp

private def extendIccFun (σ : ℝ) (g : C(Set.Icc (-σ) σ, ℂ)) (t : ℝ) : ℂ :=
  if ht : t ∈ Set.Icc (-σ) σ then g ⟨t, ht⟩ else 0

private lemma aestronglyMeasurable_extendIccFun (σ : ℝ) (g : C(Set.Icc (-σ) σ, ℂ)) :
    AEStronglyMeasurable (extendIccFun σ g) (volume.restrict (Set.Icc (-σ) σ)) :=
  (Measurable.dite g.continuous.measurable measurable_const measurableSet_Icc).aestronglyMeasurable

private lemma memLp_extend_Icc (σ : ℝ) (g : C(Set.Icc (-σ) σ, ℂ)) :
    MemLp (extendIccFun σ g) 2 (volume.restrict (Set.Icc (-σ) σ)) := by
  have := isFiniteMeasure_restrict_Icc σ
  refine MemLp.of_bound (aestronglyMeasurable_extendIccFun σ g) ‖g‖ (.of_forall fun t ↦ ?_)
  dsimp only [extendIccFun]; split_ifs with ht
  · exact ContinuousMap.norm_coe_le_norm g ⟨t, ht⟩
  · simp

private def iccContToLpCLM (σ : ℝ) :
    C(Set.Icc (-σ) σ, ℂ) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_extend_Icc σ g).toLp _
      map_add' := fun g₁ g₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_extend_Icc σ (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extend_Icc σ g₁).toLp _) ((memLp_extend_Icc σ g₂).toLp _),
          (memLp_extend_Icc σ g₁).coeFn_toLp, (memLp_extend_Icc σ g₂).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t h12 hadd h1 h2 ht
        rw [h12, hadd, Pi.add_apply, h1, h2]; simp [extendIccFun, ht]
      map_smul' := fun c g ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_extend_Icc σ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extend_Icc σ g).toLp _),
          (memLp_extend_Icc σ g).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 ht
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; simp [extendIccFun, ht] }
    ((volume.real (Set.Icc (-σ) σ)) ^ (1 / 2 : ℝ)) fun g ↦ by
      have := isFiniteMeasure_restrict_Icc σ
      change ‖(memLp_extend_Icc σ g).toLp _‖ ≤
        (volume.real (Set.Icc (-σ) σ)) ^ (1 / 2 : ℝ) * ‖g‖
      rw [Lp.norm_toLp]
      have hle := eLpNorm_le_of_ae_bound (p := 2) (aestronglyMeasurable_extendIccFun σ g)
        (C := ‖g‖) (.of_forall fun t ↦ by
          dsimp only [extendIccFun]; split_ifs with ht
          · exact ContinuousMap.norm_coe_le_norm g ⟨t, ht⟩
          · simp)
      have hfin : (volume.restrict (Set.Icc (-σ) σ) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal ‖g‖ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
          ENNReal.ofReal_ne_top
      calc (eLpNorm _ 2 _).toReal ≤ _ := ENNReal.toReal_mono hfin hle
        _ = (volume.real (Set.Icc (-σ) σ)) ^ (1 / 2 : ℝ) * ‖g‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg g),
              Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, Measure.real_def]
            norm_num

private lemma iccContToLpCLM_expIcc (σ : ℝ) (c : ℂ) :
    iccContToLpCLM σ (ContinuousMap.expIcc σ c) = expIccLp σ c := by
  apply Lp.ext_iff.mpr
  filter_upwards [(memLp_extend_Icc σ (ContinuousMap.expIcc σ c)).coeFn_toLp,
    coeFn_expIccLp σ c, ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
  change ((memLp_extend_Icc σ (ContinuousMap.expIcc σ c)).toLp _ : ℝ → ℂ) t = _
  rw [h1, h2]; simp [extendIccFun, ht]

private lemma denseRange_iccContToLpCLM (σ : ℝ) : DenseRange (iccContToLpCLM σ) := by
  have := isFiniteMeasure_restrict_Icc σ
  refine (BoundedContinuousFunction.toLp_denseRange (α := ℝ) (p := 2) ℂ
    (volume.restrict (Set.Icc (-σ) σ)) ℂ (by simp)).mono ?_
  rintro _ ⟨F, rfl⟩
  refine ⟨⟨fun t ↦ F t.val, F.continuous.comp continuous_subtypeVal⟩, Lp.ext_iff.mpr ?_⟩
  filter_upwards [(memLp_extend_Icc σ _).coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := volume.restrict (Set.Icc (-σ) σ))
      (𝕜 := ℂ) F,
    ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
  change ((memLp_extend_Icc σ _).toLp _ : ℝ → ℂ) t = _
  rw [h1, h2]; simp [extendIccFun, ht]

/-- **Carleman's Exponential Completeness Theorem** in `L²([-σ, σ], ℂ)`: for `0 ≤ σ` and a
strictly increasing positive frequency sequence `lam : ℕ → ℝ` with
`liminf_{n → ∞} (n / lam n) > σ / π`, the complex linear span of `{expIccLp σ (lam n) | n : ℕ}`
is dense in `Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))`. -/
theorem dense_span_expIccLp_of_liminf_gt {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℕ → ℝ}
    (hmono : StrictMono lam) (hpos : ∀ n : ℕ, 0 < lam n)
    (hdens : ((σ / Real.pi : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop) :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp σ (lam n)) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)))) := by
  refine ((denseRange_iccContToLpCLM σ).dense_image (iccContToLpCLM σ).continuous
    (ContinuousMap.dense_span_expIcc_of_liminf_gt hσ hmono hpos hdens)).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
  rintro _ ⟨n, rfl⟩; rw [iccContToLpCLM_expIcc]; exact Submodule.subset_span ⟨n, rfl⟩

private def lpConjCLM (σ : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) →L[ℝ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) :=
  (Complex.conjCLE.toContinuousLinearMap).compLpL 2 (volume.restrict (Set.Icc (-σ) σ))

private lemma coeFn_lpConjCLM (σ : ℝ) (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    (lpConjCLM σ F : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-σ) σ)]
      fun t : ℝ ↦ star (F t) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := volume.restrict (Set.Icc (-σ) σ)) F

private lemma lpConjCLM_involutive (σ : ℝ) : Function.Involutive (lpConjCLM σ) := fun F ↦ by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_lpConjCLM σ (lpConjCLM σ F), coeFn_lpConjCLM σ F] with t h1 h2
  rw [h1, h2, star_star]

/-- Unilateral oversampled exponential completeness: for `0 < σ` and `b : ℝ` with `b ≠ 0` and
`|b| < π / σ`, the span of `{expIccLp σ (n * b) | n : ℕ}` is dense in `L²([-σ, σ], ℂ)`. -/
theorem dense_span_expIccLp_nat_mul {σ b : ℝ} (hσ : 0 < σ) (hb0 : b ≠ 0)
    (hb : |b| < Real.pi / σ) :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp σ ((n : ℝ) * b)) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)))) := by
  have hpos_case : ∀ c : ℝ, 0 < c → c < Real.pi / σ →
      Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp σ ((n : ℝ) * c)) :
        Set (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)))) := by
    intro c hc0 hc
    let lam : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * c
    have hmono : StrictMono lam := fun m n hmn ↦
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hmn 1) hc0
    have hpos : ∀ n : ℕ, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
    have hgap : σ / Real.pi < 1 / c := by
      rw [div_lt_div_iff₀ Real.pi_pos hc0]; linarith [(lt_div_iff₀ hσ).mp hc]
    let D : ℝ := (σ / Real.pi + 1 / c) / 2
    have hD1 : σ / Real.pi < D := by dsimp only [D]; linarith
    have h1mc : 0 < 1 - D * c := by
      have hD2 : D < 1 / c := by dsimp only [D]; linarith
      linarith [(lt_div_iff₀ hc0).mp hD2]
    let N₀ : ℕ := Nat.ceil (D * c / (1 - D * c)) + 1
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (D : EReal) ≤ (((n : ℝ) / lam n : ℝ) : EReal) := by
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun n hn ↦ EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (hpos n)).mpr ?_)⟩
      have hN₀ : D * c / (1 - D * c) ≤ (N₀ : ℝ) := by
        dsimp only [N₀]; push_cast; linarith [Nat.le_ceil (D * c / (1 - D * c))]
      have hn_ge : D * c / (1 - D * c) ≤ (n : ℝ) := hN₀.trans (mod_cast hn)
      have hmul := (div_le_iff₀ h1mc).mp hn_ge
      dsimp only [lam]; push_cast; nlinarith
    have hliminf : ((σ / Real.pi : ℝ) : EReal) <
        Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop :=
      (EReal.coe_lt_coe_iff.mpr hD1).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
    refine (dense_span_expIccLp_of_liminf_gt hσ.le hmono hpos hliminf).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, by dsimp only [lam]; push_cast; rfl⟩
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
  · have hd := (lpConjCLM_involutive σ).surjective.denseRange.dense_image (lpConjCLM σ).continuous
      (hpos_case (-b) (neg_pos.mpr hb_neg) (by rwa [abs_of_neg hb_neg] at hb))
    refine hd.mono ?_
    rintro _ ⟨F, hF, rfl⟩
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) ?_ hF
    · rintro _ ⟨n, rfl⟩
      have heq : lpConjCLM σ (expIccLp σ ((n : ℝ) * (-b : ℝ))) = expIccLp σ ((n : ℝ) * b) := by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_lpConjCLM σ (expIccLp σ ((n : ℝ) * (-b : ℝ))),
          coeFn_expIccLp σ ((n : ℝ) * (-b : ℝ)),
          coeFn_expIccLp σ ((n : ℝ) * b)] with t h1 h2 h3
        rw [h1, h2, h3, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      rw [heq]; exact Submodule.subset_span ⟨n, rfl⟩
    · intro c x _ hx
      have hsmul : lpConjCLM σ (c • x) = star c • lpConjCLM σ x := by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_lpConjCLM σ (c • x), Lp.coeFn_smul (star c) (lpConjCLM σ x),
          coeFn_lpConjCLM σ x, Lp.coeFn_smul c x] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
      rw [hsmul]; exact Submodule.smul_mem _ (star c) hx
  · exact hpos_case b hb_pos (by rwa [abs_of_pos hb_pos] at hb)

/-! ### 3. Bilateral Nyquist Hilbert basis and Runge pole-pushing on compact sub-intervals -/

/-- The normalized Nyquist exponential family
`n ↦ (√(2σ))⁻¹ • expIccLp σ (n * (π / σ))` (`n : ℤ`) is orthonormal in `L²([-σ, σ], ℂ)`. -/
theorem orthonormal_nyquistHilbertBasis {σ : ℝ} (hσ : 0 < σ) :
    Orthonormal ℂ (fun n : ℤ ↦
      (((Real.sqrt (2 * σ) : ℝ) : ℂ)⁻¹ •
        expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ))) := by
  have h2σ : 0 < 2 * σ := by positivity
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      norm_expIccLp_ofReal_sq hσ.le]
    have hne : (Real.sqrt (2 * σ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2σ).ne'
    have hsq : (Real.sqrt (2 * σ) : ℂ) ^ 2 = ((2 * σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h2σ.le]
    field_simp [hne]; rw [hsq]; push_cast; rfl
  · simp only [hmn, ↓reduceIte]
    suffices h0 : ⟪expIccLp σ (((m : ℝ) * (Real.pi / σ) : ℝ) : ℂ),
        expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)⟫_ℂ = 0 by rw [h0, mul_zero, mul_zero]
    rw [inner_expIccLp_eq_integral]
    have hae : (fun t : ℝ ↦
        Complex.exp (-Complex.I * star (((m : ℝ) * (Real.pi / σ) : ℝ) : ℂ) * (t : ℂ)) *
          (expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)) t) =ᵐ[
        volume.restrict (Set.Icc (-σ) σ)]
        fun t : ℝ ↦ Complex.exp
          (Complex.I * ((n - m : ℤ) : ℂ) * ((Real.pi / σ : ℝ) : ℂ) * (t : ℂ)) := by
      filter_upwards [coeFn_expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)] with t ht
      rw [ht, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    set k : ℤ := n - m
    set ω : ℂ := Complex.I * (k : ℂ) * ((Real.pi / σ : ℝ) : ℂ)
    have hω0 : ω ≠ 0 := mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hmn))))
      (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hσ.ne'))
    have hderiv : ∀ t ∈ Set.uIcc (-σ) σ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)) / ω) (Complex.exp (ω * (t : ℂ))) t :=
      fun t _ ↦ (((hasDerivAt_id' t).ofReal_comp.const_mul ω).cexp.div_const ω).congr_deriv
        (by push_cast; field_simp [hω0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Complex.exp (ω * (σ : ℂ)) = Complex.exp (ω * ((-σ : ℝ) : ℂ)) := by
      rw [show ω * (σ : ℂ) = ω * ((-σ : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp only [ω]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hper]

/-- Completeness of the bilateral Nyquist system: if `F ∈ L²([-σ, σ], ℂ)` (`0 < σ`) is orthogonal
to `expIccLp σ (n * (π / σ))` for every `n : ℤ`, then `F = 0`. -/
theorem eq_zero_of_forall_inner_expIccLp_nyquist_eq_zero {σ : ℝ} (hσ : 0 < σ)
    {F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))}
    (hF : ∀ n : ℤ, ⟪expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ), F⟫_ℂ = 0) :
    F = 0 := by
  have hab : -σ < σ := by linarith
  have h2σ : 0 < 2 * σ := by positivity
  have hFL2 : MemLp (F : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (-σ) σ)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact Lp.memLp F
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hab hFL2
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeffOn hab (F : ℝ → ℂ) n = 0 := fun n ↦ by
    have heq : AddCircle.fourierCoeffOn hab (F : ℝ → ℂ) n =
        (((2 * σ)⁻¹ : ℝ) : ℂ) * ⟪expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ), F⟫_ℂ := by
      rw [AddCircle.fourierCoeffOn_eq_integral, inner_expIccLp_eq_integral,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le, show σ - -σ = 2 * σ by ring, one_div,
        Complex.real_smul]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [AddCircle.fourier_coe_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
    rw [heq, hF n, mul_zero]
  have hnorm_sq : ∫ t in -σ..σ, ‖(F : ℝ → ℂ) t‖ ^ 2 = ‖F‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def F F)
    rw [← integral_re (MeasureTheory.L2.integrable_inner F F), inner_self_eq_norm_sq] at hre
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc, hre]
    exact integral_congr_ae (.of_forall fun t ↦ (inner_self_eq_norm_sq (F t)).symm)
  have hfn : (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hab (F : ℝ → ℂ) n‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext n; simp [hcoeff n]
  rw [hfn, smul_eq_mul, hnorm_sq, show σ - -σ = 2 * σ by ring] at hparseval
  have hsq0 : ‖F‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (hparseval.unique hasSum_zero)).resolve_left (inv_ne_zero h2σ.ne')
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Completeness of `{expIccLp σ (n * b) | n : ℤ}` at either Nyquist sign `|b| = π / σ`. -/
theorem eq_zero_of_forall_inner_expIccLp_of_abs_eq {σ b : ℝ} (hσ : 0 < σ)
    (hb : |b| = Real.pi / σ) {F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))}
    (hF : ∀ n : ℤ, ⟪expIccLp σ (((n : ℝ) * b : ℝ) : ℂ), F⟫_ℂ = 0) : F = 0 := by
  refine eq_zero_of_forall_inner_expIccLp_nyquist_eq_zero hσ fun n ↦ ?_
  rcases eq_or_eq_neg_of_abs_eq hb with rfl | rfl
  · exact hF n
  · have harg : (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ) =
        ((((-n : ℤ) : ℝ) * -(Real.pi / σ) : ℝ) : ℂ) := by push_cast; ring
    rw [harg]; exact hF (-n)

/-- The bilateral Nyquist orthonormal `HilbertBasis` of `L²([-σ, σ], ℂ)` (`0 < σ`), indexed by
`ℤ` with `n`-th basis vector `(√(2σ))⁻¹ • expIccLp σ (n * (π / σ))`. -/
def nyquistHilbertBasis {σ : ℝ} (hσ : 0 < σ) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_nyquistHilbertBasis hσ) <| by
    rw [Submodule.eq_bot_iff]; intro F hF
    refine eq_zero_of_forall_inner_expIccLp_nyquist_eq_zero hσ fun n ↦ ?_
    have hne : (((Real.sqrt (2 * σ) : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    let v : ℤ → Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)) := fun m ↦
      ((Real.sqrt (2 * σ) : ℝ) : ℂ)⁻¹ • expIccLp σ (((m : ℝ) * (Real.pi / σ) : ℝ) : ℂ)
    have hmem : v n ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨n, rfl⟩
    have horth := Submodule.inner_right_of_mem_orthogonal hmem hF
    dsimp only [v] at horth
    rw [inner_smul_left] at horth
    exact (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hne)

@[simp, grind =]
theorem nyquistHilbertBasis_apply {σ : ℝ} (hσ : 0 < σ) (n : ℤ) :
    nyquistHilbertBasis hσ n =
      ((Real.sqrt (2 * σ) : ℝ) : ℂ)⁻¹ • expIccLp σ (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ) := by
  rw [nyquistHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end MeasureTheory.Lp

namespace ContinuousMap

private def shiftedExpInv (σ' b r : ℝ)
    (hne : ∀ t : Set.Icc (-σ') σ', expIcc σ' (b : ℂ) t + r ≠ 0) :
    C(Set.Icc (-σ') σ', ℂ) :=
  ⟨fun t ↦ (expIcc σ' (b : ℂ) t + (r : ℂ))⁻¹,
    Continuous.inv₀ ((expIcc σ' (b : ℂ)).continuous.add continuous_const) hne⟩

private lemma shiftedExpInv_congr {σ' b r₁ r₂ : ℝ} (h : r₁ = r₂)
    (h₁ : ∀ t : Set.Icc (-σ') σ', expIcc σ' (b : ℂ) t + r₁ ≠ 0)
    (h₂ : ∀ t : Set.Icc (-σ') σ', expIcc σ' (b : ℂ) t + r₂ ≠ 0) :
    shiftedExpInv σ' b r₁ h₁ = shiftedExpInv σ' b r₂ h₂ := by
  subst h; rfl

/-- **Runge Pole-Pushing on Proper Sub-Intervals**: at the critical Nyquist spacing `|b| = π / σ`
(`0 < σ`), on every proper compact sub-interval `[-(σ - δ), σ - δ]` (`0 < δ < σ`), the conjugate
exponential `t ↦ exp (-i b t)` can be approximated uniformly within any `ε > 0` by a complex
polynomial evaluated at `exp (i b t)`. -/
theorem exists_poly_approx_inv_expIcc_subinterval {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ)
    (hδσ : δ < σ) {b : ℝ} (hb : |b| = Real.pi / σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ t ∈ Set.Icc (-(σ - δ)) (σ - δ),
      ‖Polynomial.aeval (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))) p -
        Complex.exp (-Complex.I * (b : ℂ) * (t : ℂ))‖ ≤ ε := by
  set σ' : ℝ := σ - δ
  let u : C(Set.Icc (-σ') σ', ℂ) := expIcc σ' (b : ℂ)
  let A : Subalgebra ℂ C(Set.Icc (-σ') σ', ℂ) := (Polynomial.aeval u).range.topologicalClosure
  have hA_closed : IsClosed (A : Set C(Set.Icc (-σ') σ', ℂ)) :=
    (Polynomial.aeval u).range.isClosed_topologicalClosure
  set α : ℝ := Real.pi * δ / σ
  have hα_pos : 0 < α := by positivity
  have hα_lt_pi : α < Real.pi := (div_lt_iff₀ hσ).mpr (by nlinarith [Real.pi_pos])
  set γ : ℝ := max (Real.cos α) 0
  have hγ_lt_one : γ < 1 := max_lt
    (Real.cos_zero ▸ Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hα_pos.le, hα_lt_pi.le⟩ hα_pos) zero_lt_one
  have h1mγ : 0 < 1 - γ ^ 2 := by nlinarith [le_max_right (Real.cos α) 0]
  set η : ℝ := Real.sqrt (1 - γ ^ 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr h1mγ
  have hu_add_ge : ∀ (r : ℝ), 0 ≤ r → ∀ t : Set.Icc (-σ') σ', η ≤ ‖u t + (r : ℂ)‖ := by
    intro r hr t
    have hbt_abs : |b * t.val| ≤ Real.pi - α := by
      rw [abs_mul, hb]
      calc (Real.pi / σ) * |t.val| ≤ (Real.pi / σ) * (σ - δ) :=
            mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by positivity)
        _ = Real.pi - α := by dsimp only [α]; field_simp [hσ.ne']
    have hcos_ge : -γ ≤ Real.cos (b * t.val) := by
      rw [← Real.cos_abs]
      have h1 : Real.cos (Real.pi - α) ≤ Real.cos |b * t.val| :=
        Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩
          hbt_abs
      rw [Real.cos_pi_sub] at h1; linarith [le_max_left (Real.cos α) 0]
    have hut : u t = ((Real.cos (b * t.val) : ℝ) : ℂ) +
        ((Real.sin (b * t.val) : ℝ) : ℂ) * Complex.I := by
      dsimp only [u]; rw [expIcc_apply, show Complex.I * (b : ℂ) * (t.val : ℂ) =
        ((b * t.val : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; push_cast; rfl
    have hsq : 1 - γ ^ 2 ≤ ‖u t + (r : ℂ)‖ ^ 2 := by
      rw [hut, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq (b * t.val), sq_nonneg (r - γ)]
    simpa only [η, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hne : ∀ (r : ℝ), 0 ≤ r → ∀ t : Set.Icc (-σ') σ', u t + (r : ℂ) ≠ 0 :=
    fun r hr t ↦ norm_pos_iff.mp (hη_pos.trans_le (hu_add_ge r hr t))
  let g : (r : ℝ) → 0 ≤ r → C(Set.Icc (-σ') σ', ℂ) := fun r hr ↦ shiftedExpInv σ' b r (hne r hr)
  have hg_norm : ∀ (r : ℝ) (hr : 0 ≤ r), ‖g r hr‖ ≤ η⁻¹ := fun r hr ↦
    (norm_le _ (inv_nonneg.mpr hη_pos.le)).mpr fun t ↦ by
      change ‖(u t + (r : ℂ))⁻¹‖ ≤ η⁻¹; rw [norm_inv]; exact inv_anti₀ hη_pos (hu_add_ge r hr t)
  have hu_mem : u ∈ A := (Polynomial.aeval u).range.le_topologicalClosure ⟨Polynomial.X, by simp⟩
  have hg2_mem : g 2 (by norm_num) ∈ A := by
    let w : C(Set.Icc (-σ') σ', ℂ) := (-(2⁻¹ : ℂ)) • u
    have hw_mem : w ∈ A := Subalgebra.smul_mem A hu_mem _
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
      linarith [show ‖u‖ ≤ 1 by simpa [u] using norm_expIcc_le σ' (b : ℂ)]
    have hsum := ((summable_geometric_of_norm_lt_one hw_lt).hasSum).const_smul (2⁻¹ : ℂ)
    have hlim_eq : (2⁻¹ : ℂ) • (∑' k : ℕ, w ^ k) = g 2 (by norm_num) := by
      ext t
      have hev := (ContinuousMap.evalCLM ℂ t).hasSum hsum
      have hw_t : ‖w t‖ < 1 := (norm_coe_le_norm w t).trans_lt hw_lt
      have hev2 := (hasSum_geometric_of_norm_lt_one hw_t).const_smul (2⁻¹ : ℂ)
      have hval := hev.unique (by simpa using hev2)
      change (ContinuousMap.evalCLM ℂ t) ((2⁻¹ : ℂ) • ∑' k : ℕ, w ^ k) = (u t + (2 : ℂ))⁻¹
      rw [hval]
      have hw_eq : w t = -(2⁻¹ : ℂ) * u t := rfl
      have hprod : u t + (2 : ℂ) = 2 * (1 - w t) := by rw [hw_eq]; ring
      have hden : u t + (2 : ℂ) ≠ 0 := by simpa using hne 2 (by norm_num) t
      have hden2 : (1 : ℂ) - w t ≠ 0 := fun h0 ↦ hden (by rw [hprod, h0, mul_zero])
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hprod]; field_simp [hden2]
    rw [← hlim_eq]
    exact hA_closed.mem_of_tendsto hsum.tendsto_sum_nat (.of_forall fun _ ↦
      Subalgebra.sum_mem A fun k _ ↦ Subalgebra.smul_mem A (Subalgebra.pow_mem A hw_mem k) _)
  have hstep : ∀ (r₀ r₁ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁),
      |r₁ - r₀| ≤ η / 2 → g r₀ hr₀ ∈ A → g r₁ hr₁ ∈ A := by
    intro r₀ r₁ hr₀ hr₁ hdist hmem₀
    let w : C(Set.Icc (-σ') σ', ℂ) := ((r₀ - r₁ : ℝ) : ℂ) • g r₀ hr₀
    have hw_mem : w ∈ A := Subalgebra.smul_mem A hmem₀ _
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc |r₁ - r₀| * ‖g r₀ hr₀‖ ≤ (η / 2) * η⁻¹ :=
            mul_le_mul hdist (hg_norm r₀ hr₀) (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hη_pos.ne']
        _ < 1 := by norm_num
    have hsum := ((summable_geometric_of_norm_lt_one hw_lt).hasSum).mul_left (g r₀ hr₀)
    have hlim_eq : g r₀ hr₀ * (∑' k : ℕ, w ^ k) = g r₁ hr₁ := by
      ext t
      have hev := (ContinuousMap.evalCLM ℂ t).hasSum hsum
      have hw_t : ‖w t‖ < 1 := (norm_coe_le_norm w t).trans_lt hw_lt
      have hev2 := (hasSum_geometric_of_norm_lt_one hw_t).mul_left (g r₀ hr₀ t)
      have hval := hev.unique (by simpa using hev2)
      change (ContinuousMap.evalCLM ℂ t) (g r₀ hr₀ * ∑' k : ℕ, w ^ k) = (u t + (r₁ : ℂ))⁻¹
      rw [hval]
      have hden₀ := hne r₀ hr₀ t; have hden₁ := hne r₁ hr₁ t
      have hg₀_eq : g r₀ hr₀ t = (u t + (r₀ : ℂ))⁻¹ := rfl
      have hw_eq : w t = ((r₀ - r₁ : ℝ) : ℂ) * (u t + (r₀ : ℂ))⁻¹ := rfl
      have h1mw : (1 : ℂ) - w t = (u t + (r₁ : ℂ)) * (u t + (r₀ : ℂ))⁻¹ := by
        rw [hw_eq]
        calc (1 : ℂ) - ((r₀ - r₁ : ℝ) : ℂ) * (u t + (r₀ : ℂ))⁻¹
            = (u t + (r₀ : ℂ)) * (u t + (r₀ : ℂ))⁻¹ -
                ((r₀ - r₁ : ℝ) : ℂ) * (u t + (r₀ : ℂ))⁻¹ := by rw [mul_inv_cancel₀ hden₀]
          _ = (u t + (r₁ : ℂ)) * (u t + (r₀ : ℂ))⁻¹ := by push_cast; ring
      rw [hg₀_eq, h1mw]; field_simp [hden₀, hden₁]
    rw [← hlim_eq]
    exact hA_closed.mem_of_tendsto hsum.tendsto_sum_nat (.of_forall fun _ ↦
      Subalgebra.sum_mem A fun k _ ↦ Subalgebra.mul_mem A hmem₀ (Subalgebra.pow_mem A hw_mem k))
  let M : ℕ := Nat.ceil (4 / η) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let s : ℝ := 2 / (M : ℝ)
  have hs_pos : 0 < s := div_pos zero_lt_two hM_pos
  have hs_le : s ≤ η / 2 := by
    dsimp only [s]; rw [div_le_div_iff₀ hM_pos zero_lt_two]
    have hceil : 4 / η ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (4 / η)]
    linarith [(div_le_iff₀ hη_pos).mp hceil]
  have hind : ∀ j : ℕ, j ≤ M → g (((M - j : ℕ) : ℝ) * s) (by positivity) ∈ A := by
    intro j; induction j with
    | zero =>
      intro _
      have hMs : ((M - 0 : ℕ) : ℝ) * s = 2 := by
        simp only [Nat.sub_zero]; dsimp only [s]; field_simp [hM_pos.ne']
      dsimp only [g] at hg2_mem ⊢
      rwa [shiftedExpInv_congr hMs]
    | succ j ih =>
      intro hj
      refine hstep _ _ (by positivity) (by positivity) ?_ (ih (Nat.le_of_succ_le hj))
      have hsub : ((M - (j + 1) : ℕ) : ℝ) = ((M - j : ℕ) : ℝ) - 1 := by
        rw [show M - j = (M - (j + 1)) + 1 by omega]; push_cast; ring
      rw [hsub, show (((M - j : ℕ) : ℝ) - 1) * s - ((M - j : ℕ) : ℝ) * s = -s by ring,
        abs_neg, abs_of_pos hs_pos]
      exact hs_le
  have hM0 : ((M - M : ℕ) : ℝ) * s = 0 := by simp
  have hg0_mem : g 0 le_rfl ∈ (A : Set C(Set.Icc (-σ') σ', ℂ)) := by
    have hM := hind M le_rfl
    dsimp only [g] at hM ⊢
    rwa [shiftedExpInv_congr hM0] at hM
  rw [(Polynomial.aeval u).range.topologicalClosure_coe] at hg0_mem
  obtain ⟨_, ⟨p, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hg0_mem ε hε
  refine ⟨p, fun t ht ↦ ?_⟩
  let t' : Set.Icc (-σ') σ' := ⟨t, ht⟩
  have hpt : ‖((Polynomial.aeval u p : C(Set.Icc (-σ') σ', ℂ)) - g 0 le_rfl) t'‖ ≤ ε :=
    (norm_coe_le_norm _ t').trans (by rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le)
  have haeval : (Polynomial.aeval u p : C(Set.Icc (-σ') σ', ℂ)) t' =
      Polynomial.aeval (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))) p :=
    (Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ t') u p).symm
  have hg0_t : g 0 le_rfl t' = Complex.exp (-Complex.I * (b : ℂ) * (t : ℂ)) := by
    change (u t' + (0 : ℝ))⁻¹ = _; rw [Complex.ofReal_zero, add_zero]
    dsimp only [u]; rw [expIcc_apply, ← Complex.exp_neg]; congr 1; ring
  simpa [haeval, hg0_t] using hpt

/-! ### 4. Base-case and threshold-sharpness witnesses -/

/-- Base-case witness: the positive integer frequencies `lam n = n + 1` have Carleman density
`1 > 1 / π`, so `{expIcc 1 (n + 1) | n : ℕ}` has dense span in `C([-1, 1], ℂ)`. -/
theorem dense_span_expIcc_nat_succ_one :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIcc 1 ((n + 1 : ℕ) : ℂ)) :
      Set C(Set.Icc (-1 : ℝ) 1, ℂ)) := by
  let lam : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have hmono : StrictMono lam := fun m n hmn ↦ Nat.cast_lt.mpr (Nat.add_lt_add_right hmn 1)
  have hpos : ∀ n : ℕ, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have h1pi : (1 : ℝ) / Real.pi < 1 / 2 := by
    rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]; linarith [Real.pi_gt_three]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((1 / 2 : ℝ) : EReal) ≤ (((n : ℝ) / lam n : ℝ) : EReal) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (hpos n)).mpr ?_)⟩
    dsimp only [lam]; push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    linarith
  have hdens : ((1 / Real.pi : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) / lam n : ℝ) : EReal)) Filter.atTop :=
    (EReal.coe_lt_coe_iff.mpr h1pi).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
  have h := dense_span_expIcc_of_liminf_gt (σ := 1) zero_le_one hmono hpos hdens
  convert h using 4

end ContinuousMap

namespace MeasureTheory.Lp

/-- Base-case witness in `L²([-1, 1], ℂ)`: `{expIccLp 1 (n + 1) | n : ℕ}` has dense span. -/
theorem dense_span_expIccLp_nat_succ_one :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp 1 ((n + 1 : ℕ) : ℂ)) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))) := by
  refine ((denseRange_iccContToLpCLM 1).dense_image (iccContToLpCLM 1).continuous
    ContinuousMap.dense_span_expIcc_nat_succ_one).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
  rintro _ ⟨n, rfl⟩; rw [iccContToLpCLM_expIcc]; exact Submodule.subset_span ⟨n, rfl⟩

/-- Sharpness witness for `>` in Carleman's completeness theorem: at `σ = π` and `lam n = n + 1`
(where `liminf (n / lam n) = 1 = σ / π`), `{expIccLp π (n + 1) | n : ℕ}` is NOT dense in
`L²([-π, π], ℂ)` because every mode is orthogonal to `expIccLp π 0 ≠ 0`. -/
theorem not_dense_span_expIccLp_pi_nat_succ :
    ¬ Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp Real.pi ((n + 1 : ℕ) : ℂ)) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)))) := by
  intro hd
  have horth_mode : ∀ n : ℕ, ⟪expIccLp Real.pi 0, expIccLp Real.pi ((n + 1 : ℕ) : ℂ)⟫_ℂ = 0 := by
    intro n
    have h01 := orthonormal_iff_ite.mp (orthonormal_nyquistHilbertBasis Real.pi_pos) 0 (n + 1 : ℤ)
    have hne : (0 : ℤ) ≠ (n + 1 : ℤ) := by omega
    simp only [hne, ↓reduceIte, div_self Real.pi_ne_zero, mul_one, Int.cast_zero,
      Complex.ofReal_zero, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal] at h01
    have hsc : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have h1 := (mul_eq_zero.mp h01).resolve_left hsc
    have h2 := (mul_eq_zero.mp h1).resolve_left hsc
    simpa using h2
  have hclosed : IsClosed
      {F : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) |
        ⟪expIccLp Real.pi 0, F⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIccLp Real.pi ((n + 1 : ℕ) : ℂ)) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)))) ⊆
      {F | ⟪expIccLp Real.pi 0, F⟫_ℂ = 0} := fun F hF ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        change ⟪expIccLp Real.pi 0, x + y⟫_ℂ = 0
        change ⟪expIccLp Real.pi 0, x⟫_ℂ = 0 at hx
        change ⟪expIccLp Real.pi 0, y⟫_ℂ = 0 at hy
        rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by
        change ⟪expIccLp Real.pi 0, c • x⟫_ℂ = 0
        change ⟪expIccLp Real.pi 0, x⟫_ℂ = 0 at hx
        rw [inner_smul_right, hx, mul_zero]) hF
    rintro _ ⟨n, rfl⟩; exact horth_mode n
  have hself : ⟪expIccLp Real.pi 0, expIccLp Real.pi 0⟫_ℂ = 0 :=
    closure_minimal hsub hclosed (hd (expIccLp Real.pi 0))
  exact expIccLp_ne_zero Real.pi_pos 0 (inner_self_eq_zero.mp hself)

end MeasureTheory.Lp

namespace ContinuousMap

/-- Sharpness witness in `C([-π, π], ℂ)`: `{expIcc π (n + 1) | n : ℕ}` is NOT dense in
`C(Set.Icc (-Real.pi) Real.pi, ℂ)` at the critical Carleman density `1 = π / π`. -/
theorem not_dense_span_expIcc_pi_nat_succ :
    ¬ Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIcc Real.pi ((n + 1 : ℕ) : ℂ)) :
      Set C(Set.Icc (-Real.pi) Real.pi, ℂ)) := by
  intro hd
  apply MeasureTheory.Lp.not_dense_span_expIccLp_pi_nat_succ
  refine ((MeasureTheory.Lp.denseRange_iccContToLpCLM Real.pi).dense_image
    (MeasureTheory.Lp.iccContToLpCLM Real.pi).continuous hd).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
  rintro _ ⟨n, rfl⟩
  rw [MeasureTheory.Lp.iccContToLpCLM_expIcc]; exact Submodule.subset_span ⟨n, rfl⟩

end ContinuousMap

namespace Complex

/-- Sharpness witness for `>` in Carleman's uniqueness theorem: `G(z) = sin (π z)` is entire,
nonzero (`G (1 / 2) = 1`), satisfies `‖G z‖ ≤ exp (π * |z.im|)` for all `z : ℂ`, and vanishes at
`n + 1` for every `n : ℕ` (where `liminf (n / (n + 1)) = 1 = π / π`). -/
theorem exists_ne_zero_differentiable_norm_le_exp_pi_zero_nat_succ :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G (1 / 2 : ℂ) ≠ 0 ∧
      (∀ z : ℂ, ‖G z‖ ≤ Real.exp (Real.pi * |z.im|)) ∧
      (∀ n : ℕ, G ((n + 1 : ℕ) : ℂ) = 0) := by
  refine ⟨fun z ↦ Complex.sin ((Real.pi : ℂ) * z),
    Complex.differentiable_sin.comp (differentiable_id.const_mul _), ?_, ?_, ?_⟩
  · dsimp only
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two]
    exact one_ne_zero
  · intro z; dsimp only
    set w : ℂ := (Real.pi : ℂ) * z
    have hw_im : w.im = Real.pi * z.im := by simp [w]
    have hsq : ‖Complex.sin w‖ ^ 2 ≤ Real.cosh w.im ^ 2 := by
      rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
        ← Complex.ofReal_sinh, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, mul_one,
        add_zero, add_im, mul_im, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq w.re, Real.cosh_sq_sub_sinh_sq w.im,
        sq_nonneg (Real.cos w.re)]
    have hcosh : Real.cosh w.im ≤ Real.exp (Real.pi * |z.im|) := by
      rw [Real.cosh_eq, hw_im]
      have h1 : Real.exp (Real.pi * z.im) ≤ Real.exp (Real.pi * |z.im|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
      have h2 : Real.exp (-(Real.pi * z.im)) ≤ Real.exp (Real.pi * |z.im|) := by
        rw [← mul_neg]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
      linarith
    calc ‖Complex.sin w‖ = Real.sqrt (‖Complex.sin w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Real.cosh w.im ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.cosh w.im := Real.sqrt_sq (Real.cosh_pos w.im).le
      _ ≤ Real.exp (Real.pi * |z.im|) := hcosh
  · intro n; dsimp only
    rw [show (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) * Real.pi : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]

end Complex
