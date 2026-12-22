/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Semigroup Logarithmic Norms, Spectral Abscissae, and Splitting Kernels

This module bridges the Lozinskii--Dahlquist operator logarithmic norm
`ContinuousLinearMap.logNorm` with strongly continuous semigroups, complex-Hilbert spectral
abscissae, unbounded quasi-contractive generation, and the scalar exponential-weight kernels
governing splitting error bounds:

1. **Bounded-generator exponential optimality**: on any real Banach space `E`, `ofBounded A`
   satisfies `HasGrowthBound A.logNorm 1`, and when `Nontrivial E`, `A.logNorm` is the least
   exponent `ω` satisfying `‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * ω)` for all `t ≥ 0`.
2. **Complex-Hilbert Hermitian part and spectral abscissa**: for `T : H →L[ℂ] H` on a complex
   Hilbert space `H`, `T.hermitianPart = (1 / 2 : ℂ) • (T + T.adjoint)` is self-adjoint, satisfies
   `(T.restrictScalars ℝ).logNorm = sSup (Complex.re '' T.numericalRange)`, and on nontrivial
   `H` obeys `(T.restrictScalars ℝ).logNorm = sSup (spectrum ℝ T.hermitianPart)`.
3. **Unbounded Hilbert quasi-contractivity and similarity sharpness**: on a real Hilbert space
   `X`, `S.HasGrowthBound ω 1 ↔ ∀ x : S.generator.domain, ⟪(x : X), S.generator x⟫_ℝ ≤
   ω * ‖(x : X)‖ ^ 2` (with complex-linear `Re ⟪x, complexGenerator hS x⟫_ℂ` counterpart), while
   a shear-conjugate of a multiplication contraction semigroup on `ℓ²(ℕ × Fin 2, ℝ)` has
   `HasGrowthBound 0 16` yet unbounded generator Rayleigh quotients and no `HasGrowthBound μ 1`.
4. **Scalar splitting error kernels**: closed forms, integral identities, nonnegativity for `t ≥ 0`,
   and `ω → 0` limits for `lieTrotterKernel`, `pltKernelLinear`, `pltKernelQuad`, and
   `strangKernel`.

## Main declarations

* `ContinuousLinearMap.norm_exp_smul_le_exp_logNorm`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm`,
  `ContinuousLinearMap.logNorm_le_of_forall_norm_exp_le`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound_one_iff_logNorm_le`,
  `ContinuousLinearMap.logNorm_eq_sInf_hasGrowthBound_one`.
* `ContinuousLinearMap.hermitianPart`, `ContinuousLinearMap.isSelfAdjoint_hermitianPart`,
  `ContinuousLinearMap.inner_hermitianPart_eq_re`,
  `ContinuousLinearMap.logNorm_restrictScalars_eq_sSup_re_numericalRange`,
  `ContinuousLinearMap.logNorm_restrictScalars_eq_sSup_spectrum_hermitianPart`.
* `StronglyContinuousSemigroup.hasGrowthBound_one_iff_forall_inner_le`,
  `StronglyContinuousSemigroup.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le`
  (in `TauCeti.Semigroups`),
  `Semigroups.exists_contraction_similar_not_exists_hasGrowthBound_one`.
* `Semigroups.lieTrotterKernel`, `Semigroups.pltKernelLinear`,
  `Semigroups.pltKernelQuad`, `Semigroups.strangKernel`, their `_eq_integral`,
  `_nonneg`, and `tendsto_*_zero` theorems.

## References

* Arieh Iserles, Karolina Kropielnicka, *An elementary approach to splittings of unbounded
  operators*, arXiv:2401.06635 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### 1. Bounded-Generator Exponential Optimality -/

section BoundedOptimality

open TauCeti.Semigroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exponential growth bound controlled by the logarithmic norm:
`‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * A.logNorm)` for `t ≥ 0`. -/
theorem ContinuousLinearMap.norm_exp_smul_le_exp_logNorm (A : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * A.logNorm) := by
  have hprop := ODE.norm_l1LinearPropagator_le_exp_logNorm (A := fun _ : ℝ ↦ A) (s := 0) (t := t) ht
    aestronglyMeasurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne))
  rw [ODE.l1LinearPropagator_const, sub_zero] at hprop
  refine hprop.trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- The uniformly continuous semigroup `ofBounded A` has growth bound `(A.logNorm, 1)`. -/
theorem TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm
    (A : E →L[ℝ] E) : (StronglyContinuousSemigroup.ofBounded A).HasGrowthBound A.logNorm 1 := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [one_mul, StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht, mul_comm]
  exact ContinuousLinearMap.norm_exp_smul_le_exp_logNorm A ht

/-- Optimality of `A.logNorm`: any exponent `ω` satisfying `‖exp (t • A)‖ ≤ exp (t * ω)` for all
`t ≥ 0` bounds `A.logNorm ≤ ω`. -/
theorem ContinuousLinearMap.logNorm_le_of_forall_norm_exp_le [Nontrivial E] (A : E →L[ℝ] E)
    {ω : ℝ} (hω : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * ω)) :
    A.logNorm ≤ ω := by
  have hexp_d : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • (NormedSpace.exp (t • A) - 1)) (𝓝[>] 0) (𝓝 A) :=
      hexp_d.tendsto_slope_zero_right.congr fun t ↦ by
        rw [zero_add, zero_smul, NormedSpace.exp_zero]
    exact tendsto_iff_norm_sub_tendsto_zero.mp h0
  have hrhs_d : HasDerivAt (fun t : ℝ ↦ Real.exp (t * ω)) ω 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ω).exp
  have hrhs : Tendsto (fun h : ℝ ↦ (Real.exp (h * ω) - 1) / h +
      ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖) (𝓝[>] 0) (𝓝 (ω + 0)) := by
    have h0 : Tendsto (fun h : ℝ ↦ (Real.exp (h * ω) - 1) / h) (𝓝[>] 0) (𝓝 ω) :=
      hrhs_d.tendsto_slope_zero_right.congr fun h ↦ by
        rw [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, ← div_eq_inv_mul]
    exact h0.add hslope
  have hle : (fun h : ℝ ↦ (‖(1 : E →L[ℝ] E) + h • A‖ - 1) / h) ≤ᶠ[𝓝[>] 0]
      fun h : ℝ ↦ (Real.exp (h * ω) - 1) / h +
        ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hident : (1 : E →L[ℝ] E) + h • A =
        NormedSpace.exp (h • A) - h • (h⁻¹ • (NormedSpace.exp (h • A) - 1) - A) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
    have hn : ‖(1 : E →L[ℝ] E) + h • A‖ ≤
        ‖NormedSpace.exp (h • A)‖ + h * ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖ := by
      rw [hident]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hnum : (‖(1 : E →L[ℝ] E) + h • A‖ - 1) / h ≤
        ((Real.exp (h * ω) - 1) + h * ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖) / h :=
      div_le_div_of_nonneg_right (by linarith [hω h hh.le]) hh.le
    refine hnum.trans_eq ?_
    field_simp [hh.ne']
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto A.tendsto_div_norm_one_add_smul_sub_one_nhdsGT hrhs hle

/-- Exact equivalence for quasi-contractive growth of `ofBounded A` on nontrivial Banach spaces:
`(ofBounded A).HasGrowthBound ω 1 ↔ A.logNorm ≤ ω`. -/
theorem TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound_one_iff_logNorm_le
    [Nontrivial E] (A : E →L[ℝ] E) (ω : ℝ) :
    (StronglyContinuousSemigroup.ofBounded A).HasGrowthBound ω 1 ↔ A.logNorm ≤ ω := by
  refine ⟨fun h ↦ A.logNorm_le_of_forall_norm_exp_le fun t ht ↦ ?_,
    fun h ↦ (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm A).mono_omega h⟩
  simpa only [one_mul, StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht,
    mul_comm ω t] using h.bound t ht

/-- On a nontrivial real Banach space, `A.logNorm` equals the infimum of all `ω : ℝ` for which
`(ofBounded A).HasGrowthBound ω 1`. -/
theorem ContinuousLinearMap.logNorm_eq_sInf_hasGrowthBound_one [Nontrivial E] (A : E →L[ℝ] E) :
    A.logNorm = sInf {ω : ℝ | (StronglyContinuousSemigroup.ofBounded A).HasGrowthBound ω 1} := by
  refine le_antisymm ?_ (csInf_le ⟨A.logNorm, fun _ h ↦
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_one_iff_logNorm_le A _).mp h⟩
    ((StronglyContinuousSemigroup.ofBounded_hasGrowthBound_one_iff_logNorm_le A _).mpr le_rfl))
  exact le_csInf ⟨‖A‖, StronglyContinuousSemigroup.ofBounded_hasGrowthBound A⟩ fun ω hω ↦
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_one_iff_logNorm_le A ω).mp hω

end BoundedOptimality

/-! ### 2. Complex-Hilbert Hermitian Part and Spectral Formula -/

namespace ContinuousLinearMap

section ComplexHermitianPart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hermitian part `1 / 2 • (T + T.adjoint)` of a bounded complex-linear operator
`T : H →L[ℂ] H`. -/
@[expose] def hermitianPart (T : H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℂ) • (T + T.adjoint)

/-- Definitional unfolding of `ContinuousLinearMap.hermitianPart`. -/
theorem hermitianPart_def (T : H →L[ℂ] H) :
    T.hermitianPart = (1 / 2 : ℂ) • (T + T.adjoint) := rfl

/-- Pointwise action of `ContinuousLinearMap.hermitianPart`. -/
@[simp, grind =]
theorem hermitianPart_apply (T : H →L[ℂ] H) (x : H) :
    T.hermitianPart x = (1 / 2 : ℂ) • (T x + T.adjoint x) := rfl

/-- The Hermitian part of `0` is `0`. -/
@[simp, grind =]
theorem hermitianPart_zero : (0 : H →L[ℂ] H).hermitianPart = 0 := by
  simp [hermitianPart_def]

/-- The Hermitian part of `1` is `1`. -/
@[simp, grind =]
theorem hermitianPart_one : (1 : H →L[ℂ] H).hermitianPart = 1 := by
  ext x
  rw [hermitianPart_apply, adjoint_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    ← two_smul ℂ x, smul_smul]
  norm_num

/-- Additivity of `ContinuousLinearMap.hermitianPart`. -/
@[simp, grind =]
theorem hermitianPart_add (S T : H →L[ℂ] H) :
    (S + T).hermitianPart = S.hermitianPart + T.hermitianPart := by
  ext x; simp only [hermitianPart_apply, add_apply, map_add]; module

/-- The Hermitian part is invariant under taking the adjoint. -/
@[simp, grind =]
theorem hermitianPart_adjoint (T : H →L[ℂ] H) : T.adjoint.hermitianPart = T.hermitianPart := by
  ext x; simp [hermitianPart_apply, add_comm]

/-- `T.hermitianPart` is always self-adjoint. -/
theorem isSelfAdjoint_hermitianPart (T : H →L[ℂ] H) : IsSelfAdjoint T.hermitianPart := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [hermitianPart_apply, coe_coe, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp only [map_div₀, map_one, map_ofNat]
  rw [hhalf]; ring

/-- Quadratic form identity: `⟪x, T.hermitianPart x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ)`. -/
theorem inner_hermitianPart_eq_re (T : H →L[ℂ] H) (x : H) :
    ⟪x, T.hermitianPart x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) := by
  rw [hermitianPart_apply, inner_smul_right, inner_add_right, adjoint_inner_right]
  have hre : (⟪T x, x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
    rw [← inner_conj_symm (T x) x, Complex.conj_re]
  have him : (⟪T x, x⟫_ℂ).im = -(⟪x, T x⟫_ℂ).im := by
    rw [← inner_conj_symm (T x) x, Complex.conj_im]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_re, hre, him]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
      Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_im, hre, him]
    ring

/-- Real-part inner product identity: `(⟪x, T.hermitianPart x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re`. -/
theorem re_inner_hermitianPart (T : H →L[ℂ] H) (x : H) :
    (⟪x, T.hermitianPart x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
  rw [inner_hermitianPart_eq_re, Complex.ofReal_re]

omit [CompleteSpace H] in
/-- Numerical-range characterization of the logarithmic norm of a complex-linear operator:
`(T.restrictScalars ℝ).logNorm = sSup (Complex.re '' T.numericalRange)`. -/
theorem logNorm_restrictScalars_eq_sSup_re_numericalRange [Nontrivial H] (T : H →L[ℂ] H) :
    (T.restrictScalars ℝ).logNorm = sSup (Complex.re '' T.numericalRange) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hre : (fun x : H ↦ ⟪x, (T.restrictScalars ℝ) x⟫_ℝ) = fun x : H ↦ (⟪x, T x⟫_ℂ).re := by
    ext x; rfl
  rw [logNorm_eq_sSup_inner_sphere (T.restrictScalars ℝ), hre, ← Set.image_image Complex.re
    (fun x : H ↦ ⟪x, T x⟫_ℂ) (Metric.sphere (0 : H) 1)]
  rfl

/-- **Hilbert-space spectral formula for the logarithmic norm**: on a nontrivial complex Hilbert
space `H`, the logarithmic norm of `T : H →L[ℂ] H` equals the supremum of the real spectrum of
its Hermitian part `1 / 2 • (T + T.adjoint)`. -/
theorem logNorm_restrictScalars_eq_sSup_spectrum_hermitianPart [Nontrivial H] (T : H →L[ℂ] H) :
    (T.restrictScalars ℝ).logNorm = sSup (spectrum ℝ T.hermitianPart) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  set S : H →L[ℂ] H := T.hermitianPart
  have hS_sa : IsSelfAdjoint S := T.isSelfAdjoint_hermitianPart
  have hne : (spectrum ℝ S).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty S hS_sa
  have hbdd : BddAbove (spectrum ℝ S) := by
    obtain ⟨r, hr⟩ := (spectrum.isBounded (𝕜 := ℝ) S).subset_ball 0
    refine ⟨r, fun l hl ↦ ?_⟩
    exact (Real.le_norm_self l).trans ((mem_ball_zero_iff.mp (hr hl)).le)
  refine le_antisymm ?_ (csSup_le hne fun r hr ↦ ?_)
  · set c : ℝ := ‖S‖
    set S' : H →L[ℂ] H := S + algebraMap ℝ (H →L[ℂ] H) c
    have hS'_nonneg : 0 ≤ S' := by
      have h := add_le_add_right hS_sa.neg_algebraMap_norm_le_self (algebraMap ℝ (H →L[ℂ] H) c)
      rwa [add_neg_cancel, add_comm] at h
    have hnorm_mem : ‖S'‖ ∈ spectrum ℝ S' := CStarAlgebra.norm_mem_spectrum_of_nonneg S'
    have hmem_S : ‖S'‖ - c ∈ spectrum ℝ S := by
      rw [spectrum.mem_iff] at hnorm_mem ⊢
      rwa [map_sub, sub_sub, add_comm (algebraMap ℝ _ c) S]
    have hunit_le : ∀ z ∈ T.numericalRange, z.re ≤ ‖S'‖ - c := by
      rintro z hz
      obtain ⟨x, hx, rfl⟩ := T.mem_numericalRange_iff.mp hz
      have hx1 : ‖x‖ = 1 := by simpa using hx
      have hre_S' : (⟪x, T x⟫_ℂ).re + c = (⟪x, S' x⟫_ℂ).re := by
        rw [← T.re_inner_hermitianPart x]
        have halg : algebraMap ℝ (H →L[ℂ] H) c = ((c : ℂ) • (1 : H →L[ℂ] H)) := by
          ext y; simp [Algebra.algebraMap_eq_smul_one]
        simp only [S', S, add_apply, halg, smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx1, Complex.coe_algebraMap, Complex.ofReal_one, one_pow,
          mul_one, Complex.add_re, Complex.ofReal_re]
      have hle_norm : (⟪x, S' x⟫_ℂ).re ≤ ‖S'‖ := by
        calc (⟪x, S' x⟫_ℂ).re ≤ ‖⟪x, S' x⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖x‖ * ‖S' x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖S'‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S'.le_opNorm x) (norm_nonneg x)
          _ = ‖S'‖ := by rw [hx1]; ring
      linarith
    rw [T.logNorm_restrictScalars_eq_sSup_re_numericalRange]
    refine csSup_le ⟨_, ⟨_, T.numericalRange_nonempty.some_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hunit_le z hz).trans (le_csSup hbdd hmem_S)
  · have hrc : (r : ℂ) ∈ spectrum ℂ S := by
      have halg : algebraMap ℂ (H →L[ℂ] H) (r : ℂ) = algebraMap ℝ (H →L[ℂ] H) r := by
        ext y; simp [Algebra.algebraMap_eq_smul_one]
      simpa only [spectrum.mem_iff, halg] using hr
    have hcl := S.spectrum_subset_closure_numericalRange hrc
    have him : (r : ℂ).re ∈ closure (Complex.re '' S.numericalRange) :=
      image_closure_subset_closure_image Complex.reCLM.continuous (mem_image_of_mem _ hcl)
    have hclosed_le : IsClosed (Set.Iic (T.restrictScalars ℝ).logNorm) := isClosed_Iic
    have hsub : Complex.re '' S.numericalRange ⊆ Set.Iic (T.restrictScalars ℝ).logNorm := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := S.mem_numericalRange_iff.mp hz
      have hx1 : ‖x‖ = 1 := by simpa using hx
      change (⟪x, T.hermitianPart x⟫_ℂ).re ≤ _
      rw [T.re_inner_hermitianPart]
      change ⟪x, (T.restrictScalars ℝ) x⟫_ℝ ≤ (T.restrictScalars ℝ).logNorm
      simpa [hx1] using (T.restrictScalars ℝ).inner_le_logNorm_mul_norm_sq x
    exact (Complex.ofReal_re r) ▸ (closure_minimal hsub hclosed_le him)

end ComplexHermitianPart

end ContinuousLinearMap

/-! ### 3. Unbounded Hilbert Quasi-Contractivity and Similarity Sharpness -/

namespace TauCeti.Semigroups

section HilbertQuasiContractive

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Quasi-contractive Hilbert characterization**: on a real Hilbert space `X`, a
`C₀`-semigroup `S` satisfies `‖S(t)‖ ≤ exp (ω * t)` for all `t ≥ 0` (`S.HasGrowthBound ω 1`)
if and only if `⟪x, A x⟫_ℝ ≤ ω * ‖x‖ ^ 2` for every `x` in the generator domain. -/
theorem StronglyContinuousSemigroup.hasGrowthBound_one_iff_forall_inner_le [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (ω : ℝ) :
    S.HasGrowthBound ω 1 ↔
      ∀ x : S.generator.domain, ⟪(x : X), S.generator x⟫_ℝ ≤ ω * ‖(x : X)‖ ^ 2 := by
  constructor
  · intro hb x
    let C : ContractionSemigroup X := S.expShiftContraction ω hb
    have hgen : C.toStronglyContinuousSemigroup.generator =
        LinearPMap.subScalar S.generator ω := by
      simp only [C, S.expShiftContraction_toStronglyContinuousSemigroup, S.generator_expShift]
    have hxC : (x : X) ∈ C.toStronglyContinuousSemigroup.generator.domain := by
      rw [hgen, LinearPMap.subScalar_domain]
      exact x.property
    have hdis := ContractionSemigroup.real_inner_generator_nonpos C ⟨(x : X), hxC⟩
    have hsub : LinearPMap.subScalar S.generator ω
        ⟨(x : X), by rw [LinearPMap.subScalar_domain]; exact x.property⟩ =
        S.generator x - ω • (x : X) := by
      rw [LinearPMap.subScalar_apply]
    have hgen_eq := LinearPMap.congr_fun hgen hxC
      (by rw [LinearPMap.subScalar_domain]; exact x.property)
    rw [hgen_eq, hsub, real_inner_comm, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hdis
    linarith
  · intro hinner
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun y ↦ ?_
    have hdom_le : ∀ u ∈ S.domain, ‖S.realOperator t u‖ ≤ Real.exp (ω * t) * ‖u‖ := by
      intro u hu
      let g : ℝ → X := fun s ↦ S.realOperator s u
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * ω * s) * ‖g s‖ ^ 2
      have hderiv_φ : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivWithinAt φ
            (Real.exp (-2 * ω * s) * (2 * ⟪g s, S.generator
              ⟨g s, by rw [S.generator_domain]; exact S.realOperator_mem_domain hu⟩⟫_ℝ -
              2 * ω * ‖g s‖ ^ 2)) (Icc (0 : ℝ) t) s := by
        intro s hs
        have hg_d : HasDerivWithinAt g (S.generator
            ⟨g s, by rw [S.generator_domain]; exact S.realOperator_mem_domain hu⟩)
            (Icc (0 : ℝ) t) s :=
          (S.realOperator_hasDerivWithinAt_Ici ⟨u, hu⟩ hs.1).mono Icc_subset_Ici_self
        have hnsq : HasDerivWithinAt (fun r ↦ ‖g r‖ ^ 2) (2 * ⟪g s, S.generator
            ⟨g s, by rw [S.generator_domain]; exact S.realOperator_mem_domain hu⟩⟫_ℝ)
            (Icc (0 : ℝ) t) s :=
          hg_d.norm_sq
        have hexp_d : HasDerivWithinAt (fun r ↦ Real.exp (-2 * ω * r))
            (Real.exp (-2 * ω * s) * (-2 * ω)) (Icc (0 : ℝ) t) s := by
          simpa using ((hasDerivAt_id s).const_mul (-2 * ω)).exp.hasDerivWithinAt
        convert hexp_d.mul hnsq using 1
        ring
      have hanti : AntitoneOn φ (Icc (0 : ℝ) t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs ↦ (hderiv_φ s hs).continuousWithinAt)
          (fun s hs ↦ (hderiv_φ s (interior_subset hs)).mono interior_subset) ?_
        intro s hs
        have hstep := hinner ⟨g s, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hu⟩
        have hf : 2 * ⟪g s, S.generator ⟨g s, by
              rw [S.generator_domain]; exact S.realOperator_mem_domain hu⟩⟫_ℝ -
            2 * ω * ‖g s‖ ^ 2 ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hf
      have hle_sq : Real.exp (-2 * ω * t) * ‖g t‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have h0 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
        simpa [φ, g, S.realOperator_zero_apply] using h0
      have hsq : ‖g t‖ ^ 2 ≤ (Real.exp (ω * t) * ‖u‖) ^ 2 := by
        calc ‖g t‖ ^ 2 = Real.exp (2 * ω * t) * (Real.exp (-2 * ω * t) * ‖g t‖ ^ 2) := by
              rw [← mul_assoc, ← Real.exp_add, show 2 * ω * t + -2 * ω * t = 0 by ring,
                Real.exp_zero, one_mul]
          _ ≤ Real.exp (2 * ω * t) * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hle_sq (Real.exp_nonneg _)
          _ = (Real.exp (ω * t) * ‖u‖) ^ 2 := by
              rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_nonneg _) (norm_nonneg u)) hsq
    have hclosed : IsClosed {u : X | ‖S.realOperator t u‖ ≤ Real.exp (ω * t) * ‖u‖} :=
      isClosed_le (S.realOperator t).continuous.norm (continuous_const.mul continuous_norm)
    have hcl : (Set.univ : Set X) ⊆ {u : X | ‖S.realOperator t u‖ ≤ Real.exp (ω * t) * ‖u‖} := by
      rw [← S.dense_domain.closure_eq]
      exact closure_minimal hdom_le hclosed
    exact hcl (Set.mem_univ y)

/-- Complex-linear Hilbert characterization of `S.HasGrowthBound ω 1` in terms of
`(⟪x, complexGenerator hS x⟫_ℂ).re ≤ ω * ‖x‖ ^ 2`. -/
theorem StronglyContinuousSemigroup.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) (ω : ℝ) :
    S.HasGrowthBound ω 1 ↔
      ∀ x : (S.complexGenerator hS).domain,
        (⟪(x : H), S.complexGenerator hS x⟫_ℂ).re ≤ ω * ‖(x : H)‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [S.hasGrowthBound_one_iff_forall_inner_le ω]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx : (x : H) ∈ S.generator.domain := by
      rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact x.property
    have h1 := h ⟨(x : H), hx⟩
    change (⟪(x : H), S.generator ⟨(x : H), hx⟩⟫_ℂ).re ≤ ω * ‖(x : H)‖ ^ 2 at h1
    simpa only [S.complexGenerator_apply hS x] using h1
  · have hx : (x : H) ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
      exact x.property
    have h1 := h ⟨(x : H), hx⟩
    change ⟪(x : H), S.complexGenerator hS ⟨(x : H), hx⟩⟫_ℝ ≤ ω * ‖(x : H)‖ ^ 2 at h1
    simpa only [S.complexGenerator_apply hS ⟨(x : H), hx⟩] using h1

end HilbertQuasiContractive

end TauCeti.Semigroups

namespace Semigroups

open TauCeti.Semigroups

section ShearSimilaritySharpness

private abbrev ShearHilbert := lp (fun _ : ℕ × Fin 2 ↦ ℝ) 2

private def pairSwapEquiv : (ℕ × Fin 2) ≃ (ℕ × Fin 2) :=
  Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap (0 : Fin 2) 1)

private def pairShiftShearFun (x : ShearHilbert) : ℕ × Fin 2 → ℝ :=
  fun p ↦ if p.2 = 0 then x (p.1, 1) else 0

private lemma pairShiftShearFun_mem (x : ShearHilbert) : Memℓp (pairShiftShearFun x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hx : Summable (fun q : ℕ × Fin 2 ↦ ‖x q‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using ((lp.memℓp x).summable (by norm_num))
  have hswap : Summable (fun p : ℕ × Fin 2 ↦ ‖x (pairSwapEquiv p)‖ ^ (2 : ℝ)) :=
    (pairSwapEquiv.summable_iff).mpr hx
  refine hswap.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rcases p with ⟨i, j⟩
  by_cases hj : j = 0
  · subst hj; simp [pairShiftShearFun, pairSwapEquiv]
  · suffices (0 : ℝ) ≤ ‖x (pairSwapEquiv (i, j))‖ ^ (2 : ℝ) by
      simpa [pairShiftShearFun, hj, ENNReal.toReal_ofNat] using this
    positivity

private def pairShiftShearCLM : ShearHilbert →L[ℝ] ShearHilbert :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨pairShiftShearFun x, pairShiftShearFun_mem x⟩
      map_add' := fun x y ↦ by
        ext p
        simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, pairShiftShearFun]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext p
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_mk,
          pairShiftShearFun]
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul]
      let y : ShearHilbert := ⟨pairShiftShearFun x, pairShiftShearFun_mem x⟩
      change ‖y‖ ≤ ‖x‖
      have hx2 : Summable (fun q : ℕ × Fin 2 ↦ ‖x q‖ ^ (2 : ℝ)) := by
        simpa [Real.rpow_two] using ((lp.memℓp x).summable (by norm_num))
      have hy2 : Summable (fun p : ℕ × Fin 2 ↦ ‖y p‖ ^ (2 : ℝ)) := by
        simpa [Real.rpow_two] using ((lp.memℓp y).summable (by norm_num))
      have hswap : Summable (fun p : ℕ × Fin 2 ↦ ‖x (pairSwapEquiv p)‖ ^ (2 : ℝ)) :=
        (pairSwapEquiv.summable_iff).mpr hx2
      have hy_eval : ∀ p, y p = pairShiftShearFun x p := fun _ ↦ rfl
      have hsum_le : ∑' p, ‖y p‖ ^ (2 : ℝ) ≤ ∑' q, ‖x q‖ ^ (2 : ℝ) := by
        calc ∑' p, ‖y p‖ ^ (2 : ℝ) ≤ ∑' p, ‖x (pairSwapEquiv p)‖ ^ (2 : ℝ) :=
              hy2.tsum_le_tsum (fun p ↦ by
                rw [hy_eval]
                rcases p with ⟨i, j⟩
                by_cases hj : j = 0
                · subst hj; simp [pairShiftShearFun, pairSwapEquiv]
                · suffices (0 : ℝ) ≤ ‖x (pairSwapEquiv (i, j))‖ ^ (2 : ℝ) by
                    simpa [pairShiftShearFun, hj] using this
                  positivity) hswap
          _ = ∑' q, ‖x q‖ ^ (2 : ℝ) := Equiv.tsum_eq pairSwapEquiv fun q ↦ ‖x q‖ ^ (2 : ℝ)
      have hn : ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
        have hy_norm := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) y
        have hx_norm := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x
        simp only [ENNReal.toReal_ofNat] at hy_norm hx_norm
        rw [hy_norm, hx_norm]
        exact hsum_le
      exact (Real.rpow_le_rpow_iff (norm_nonneg y) (norm_nonneg x) (by norm_num)).mp hn

private lemma pairShiftShearCLM_sq : pairShiftShearCLM.comp pairShiftShearCLM = 0 := by
  ext x ⟨i, j⟩
  fin_cases j <;> simp [pairShiftShearCLM, pairShiftShearFun]

private def shearFwdCLM : ShearHilbert →L[ℝ] ShearHilbert :=
  (1 : ShearHilbert →L[ℝ] ShearHilbert) + (3 : ℝ) • pairShiftShearCLM

private def shearInvCLM : ShearHilbert →L[ℝ] ShearHilbert :=
  (1 : ShearHilbert →L[ℝ] ShearHilbert) - (3 : ℝ) • pairShiftShearCLM

private lemma shearInv_shearFwd (x : ShearHilbert) : shearInvCLM (shearFwdCLM x) = x := by
  have hsq : pairShiftShearCLM (pairShiftShearCLM x) = 0 :=
    DFunLike.congr_fun pairShiftShearCLM_sq x
  simp only [shearInvCLM, shearFwdCLM, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_add, map_smul, hsq, smul_zero]
  module

private lemma shearFwd_shearInv (x : ShearHilbert) : shearFwdCLM (shearInvCLM x) = x := by
  have hsq : pairShiftShearCLM (pairShiftShearCLM x) = 0 :=
    DFunLike.congr_fun pairShiftShearCLM_sq x
  simp only [shearInvCLM, shearFwdCLM, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_sub, map_smul, hsq, smul_zero]
  module

private def shearEquiv : ShearHilbert ≃L[ℝ] ShearHilbert where
  __ := shearFwdCLM.toLinearMap
  invFun := shearInvCLM
  left_inv := shearInv_shearFwd
  right_inv := shearFwd_shearInv
  continuous_toFun := shearFwdCLM.continuous
  continuous_invFun := shearInvCLM.continuous

private lemma coe_shearEquiv :
    (shearEquiv : ShearHilbert →L[ℝ] ShearHilbert) = shearFwdCLM := by
  ext x; rfl

private lemma coe_shearEquiv_symm :
    (shearEquiv.symm : ShearHilbert →L[ℝ] ShearHilbert) = shearInvCLM := by
  ext x; rfl

private lemma opNorm_pairShiftShearCLM_le : ‖pairShiftShearCLM‖ ≤ 1 := by
  refine LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Sharpness against uniform boundedness without quasi-contractivity**: there exists a
`C₀`-semigroup `S` on the separable Hilbert space `H := lp (fun _ : ℕ × Fin 2 ↦ ℝ) 2`
satisfying `S.HasGrowthBound 0 16` (similarity of a multiplication contraction semigroup) whose
generator Rayleigh quotients `⟪x, S.generator x⟫_ℝ / ‖x‖ ^ 2` are unbounded above, so `S` admits
no `μ : ℝ` with `S.HasGrowthBound μ 1`. -/
theorem exists_contraction_similar_not_exists_hasGrowthBound_one :
    ∃ S : StronglyContinuousSemigroup (lp (fun _ : ℕ × Fin 2 ↦ ℝ) 2),
      S.HasGrowthBound 0 16 ∧
      (∀ B : ℝ, ∃ x : S.generator.domain,
        B * ‖(x : lp (fun _ : ℕ × Fin 2 ↦ ℝ) 2)‖ ^ 2 <
          ⟪(x : lp (fun _ : ℕ × Fin 2 ↦ ℝ) 2), S.generator x⟫_ℝ) ∧
      (¬ ∃ μ : ℝ, S.HasGrowthBound μ 1) := by
  let m : ℕ × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then (p.1 : ℝ) + 1 else 0
  have hm : ∀ p, 0 ≤ m p := fun p ↦ by
    dsimp only [m]; split_ifs <;> positivity
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let S₀ : StronglyContinuousSemigroup ShearHilbert :=
    StronglyContinuousSemigroup.ofLpMultiplication hp2 m 0 hm
  have hS₀_hb : S₀.HasGrowthBound 0 1 := by
    simpa only [neg_zero] using
      StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound hp2 m 0 hm
  let S : StronglyContinuousSemigroup ShearHilbert := S₀.similar shearEquiv
  have he_norm : ‖(shearEquiv : ShearHilbert →L[ℝ] ShearHilbert)‖ ≤ 4 := by
    rw [coe_shearEquiv, shearFwdCLM]
    calc ‖(1 : ShearHilbert →L[ℝ] ShearHilbert) + (3 : ℝ) • pairShiftShearCLM‖
        ≤ ‖(1 : ShearHilbert →L[ℝ] ShearHilbert)‖ + ‖(3 : ℝ) • pairShiftShearCLM‖ :=
          norm_add_le _ _
      _ ≤ 1 + 3 * 1 := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            exact mul_le_mul_of_nonneg_left opNorm_pairShiftShearCLM_le (by norm_num)
      _ = 4 := by norm_num
  have he_symm_norm : ‖(shearEquiv.symm : ShearHilbert →L[ℝ] ShearHilbert)‖ ≤ 4 := by
    rw [coe_shearEquiv_symm, shearInvCLM]
    calc ‖(1 : ShearHilbert →L[ℝ] ShearHilbert) - (3 : ℝ) • pairShiftShearCLM‖
        ≤ ‖(1 : ShearHilbert →L[ℝ] ShearHilbert)‖ + ‖(3 : ℝ) • pairShiftShearCLM‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 3 * 1 := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            exact mul_le_mul_of_nonneg_left opNorm_pairShiftShearCLM_le (by norm_num)
      _ = 4 := by norm_num
  have hS_hb : S.HasGrowthBound 0 16 := by
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (by norm_num) fun t ht ↦ ?_
    rw [zero_mul, Real.exp_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    rw [StronglyContinuousSemigroup.similar_realOperator_apply]
    have h1 := (shearEquiv : ShearHilbert →L[ℝ] ShearHilbert).le_opNorm
      (S₀.realOperator t (shearEquiv.symm y))
    have h2 : ‖S₀.realOperator t (shearEquiv.symm y)‖ ≤ ‖shearEquiv.symm y‖ := by
      have hb := hS₀_hb.bound t ht
      rw [one_mul, zero_mul, Real.exp_zero] at hb
      exact (S₀.realOperator t).le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) hb)
    have h3 := (shearEquiv.symm : ShearHilbert →L[ℝ] ShearHilbert).le_opNorm y
    calc ‖shearEquiv (S₀.realOperator t (shearEquiv.symm y))‖
        ≤ ‖(shearEquiv : ShearHilbert →L[ℝ] ShearHilbert)‖ *
            ‖S₀.realOperator t (shearEquiv.symm y)‖ := h1
      _ ≤ 4 * (4 * ‖y‖) := by
          gcongr
          exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right he_symm_norm (norm_nonneg y)))
      _ = 16 * ‖y‖ := by ring
  have hray : ∀ B : ℝ, ∃ x : S.generator.domain, B * ‖(x : ShearHilbert)‖ ^ 2 <
      ⟪(x : ShearHilbert), S.generator x⟫_ℝ := by
    intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let x₀ : ShearHilbert := (-5 : ℝ) • lp.single 2 (n, (0 : Fin 2)) 1 +
      lp.single 2 (n, (1 : Fin 2)) 1
    let y : ShearHilbert := shearEquiv x₀
    have hx₀_eval (p : ℕ × Fin 2) :
        x₀ p = (-5 : ℝ) * (if p = (n, (0 : Fin 2)) then 1 else 0) +
          (if p = (n, (1 : Fin 2)) then 1 else 0) := by
      dsimp only [x₀]
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single, lp.coeFn_single, Pi.single_apply, Pi.single_apply]
    have hx₀_dom : x₀ ∈ S₀.domain := by
      rw [StronglyContinuousSemigroup.ofLpMultiplication_mem_domain_iff,
        memℓp_gen_iff (by norm_num)]
      refine summable_of_ne_finset_zero (s := {(n, (1 : Fin 2))}) fun ⟨k, j⟩ hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      have heval : m (k, j) * x₀ (k, j) = 0 := by
        rw [hx₀_eval]
        by_cases hj : j = 0
        · subst hj; simp [m]
        · have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1
          have hk_ne : k ≠ n := fun h ↦ hk (congrArg (·, (1 : Fin 2)) h)
          simp [m, hk_ne]
      rw [heval, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow (by norm_num)]
    have hy_dom : y ∈ S.domain := by
      rw [StronglyContinuousSemigroup.mem_similar_domain_iff]
      dsimp only [y]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hx₀_dom
    have hgen_y : S.generator ⟨y, by rw [S.generator_domain]; exact hy_dom⟩ =
        shearEquiv (S₀.generator ⟨x₀, by rw [S₀.generator_domain]; exact hx₀_dom⟩) := by
      simpa [y] using S₀.similar_generator_apply shearEquiv hy_dom
    have hx₀_gen : S₀.generator ⟨x₀, by rw [S₀.generator_domain]; exact hx₀_dom⟩ =
        -((n : ℝ) + 1) • lp.single 2 (n, (1 : Fin 2)) 1 := by
      ext ⟨k, j⟩
      rw [StronglyContinuousSemigroup.ofLpMultiplication_generator_apply_apply,
        hx₀_eval, FunLike.coe_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases j
      · simp [m]
      · by_cases hk : k = n
        · subst hk; simp [m]
        · simp [m, hk]
    have hpair0 : pairShiftShearCLM (lp.single 2 (n, (0 : Fin 2)) 1) = 0 := by
      ext ⟨i, j⟩
      fin_cases j <;> simp [pairShiftShearCLM, pairShiftShearFun]
    have hpair1 : pairShiftShearCLM (lp.single 2 (n, (1 : Fin 2)) 1) =
        lp.single 2 (n, (0 : Fin 2)) 1 := by
      ext ⟨i, j⟩
      fin_cases j
      · simp [pairShiftShearCLM, pairShiftShearFun, Pi.single_apply]
      · simp [pairShiftShearCLM, pairShiftShearFun]
    have hpair_x₀ : pairShiftShearCLM x₀ = lp.single 2 (n, (0 : Fin 2)) 1 := by
      dsimp only [x₀]
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, hpair0, hpair1,
        smul_zero, zero_add]
    have hy_eq : y = (-2 : ℝ) • lp.single 2 (n, (0 : Fin 2)) 1 +
        lp.single 2 (n, (1 : Fin 2)) 1 := by
      have hy1 : y = shearFwdCLM x₀ := by simp only [y, ← coe_shearEquiv]; rfl
      rw [hy1, shearFwdCLM, add_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, smul_apply, hpair_x₀]
      dsimp only [x₀]
      module
    have hAy_eq : S.generator ⟨y, by rw [S.generator_domain]; exact hy_dom⟩ =
        -((n : ℝ) + 1) • (lp.single 2 (n, (1 : Fin 2)) 1 +
          (3 : ℝ) • lp.single 2 (n, (0 : Fin 2)) 1) := by
      rw [hgen_y, hx₀_gen]
      have hs1 : (shearEquiv : ShearHilbert →L[ℝ] ShearHilbert)
          (-((n : ℝ) + 1) • lp.single 2 (n, (1 : Fin 2)) 1) =
          shearFwdCLM (-((n : ℝ) + 1) • lp.single 2 (n, (1 : Fin 2)) 1) := by
        rw [← coe_shearEquiv]
      rw [show shearEquiv (-((n : ℝ) + 1) • lp.single 2 (n, (1 : Fin 2)) 1) =
          shearFwdCLM (-((n : ℝ) + 1) • lp.single 2 (n, (1 : Fin 2)) 1) from hs1,
        shearFwdCLM, add_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.map_smul, hpair1]
      module
    let e₀ : ShearHilbert := lp.single 2 (n, (0 : Fin 2)) 1
    let e₁ : ShearHilbert := lp.single 2 (n, (1 : Fin 2)) 1
    have hne01 : ((n, (0 : Fin 2)) : ℕ × Fin 2) ≠ (n, (1 : Fin 2)) := by simp
    have hne10 : ((n, (1 : Fin 2)) : ℕ × Fin 2) ≠ (n, (0 : Fin 2)) := by simp
    have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
    have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
      dsimp only [e₀, e₁]
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne01, inner_zero_right]
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by
      dsimp only [e₀, e₁]
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne10, inner_zero_right]
    have hinner_val : ⟪y, S.generator ⟨y, by rw [S.generator_domain]; exact hy_dom⟩⟫_ℝ =
        5 * ((n : ℝ) + 1) := by
      rw [hAy_eq, hy_eq]
      change ⟪(-2 : ℝ) • e₀ + e₁, -((n : ℝ) + 1) • (e₁ + (3 : ℝ) • e₀)⟫_ℝ = _
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        h00, h11, h01, h10]
      ring
    have hnorm_sq : ‖y‖ ^ 2 = 5 := by
      rw [← real_inner_self_eq_norm_sq, hy_eq]
      change ⟪(-2 : ℝ) • e₀ + e₁, (-2 : ℝ) • e₀ + e₁⟫_ℝ = 5
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        h00, h11, h01, h10]
      norm_num
    refine ⟨⟨y, by rw [S.generator_domain]; exact hy_dom⟩, ?_⟩
    rw [hnorm_sq, hinner_val]
    nlinarith
  refine ⟨S, hS_hb, hray, ?_⟩
  rintro ⟨μ, hμ⟩
  have hle := (S.hasGrowthBound_one_iff_forall_inner_le μ).mp hμ
  obtain ⟨x, hx⟩ := hray μ
  exact absurd (hle x) (not_le.mpr hx)

end ShearSimilaritySharpness

/-! ### 4. Scalar Exponential-Weight Kernels for Splitting Bounds -/

section ScalarSplittingKernels

/-- Scalar Lie--Trotter exponential kernel `∫₀ᵗ τ exp (ω τ) dτ`. -/
@[expose] def lieTrotterKernel (ω t : ℝ) : ℝ :=
  if ω = 0 then t ^ 2 / 2 else (1 - (1 - ω * t) * Real.exp (ω * t)) / ω ^ 2

/-- Scalar linear-commutator kernel for palindromic Lie--Trotter:
`(1 / 4) ∫₀ᵗ (t² - ξ²) exp (ω ξ) dξ + (1 / 2) ∫₀ᵗ (τ² / 2) exp (ω τ) dτ
= (t² / 4) ∫₀ᵗ exp (ω ξ) dξ`. -/
@[expose] def pltKernelLinear (ω t : ℝ) : ℝ :=
  if ω = 0 then t ^ 3 / 4 else t ^ 2 * (Real.exp (ω * t) - 1) / (4 * ω)

/-- Scalar quadratic-commutator kernel for palindromic Lie--Trotter:
`(1 / 2) ∫₀ᵗ (t² - ξ²) ξ exp (ω ξ) dξ`. -/
@[expose] def pltKernelQuad (ω t : ℝ) : ℝ :=
  if ω = 0 then t ^ 4 / 8 else
    ((2 * ω ^ 2 * t ^ 2 - 6 * ω * t + 6) * Real.exp (ω * t) + ω ^ 2 * t ^ 2 - 6) / (2 * ω ^ 4)

/-- Scalar Strang exponential kernel `(1 / 8) ∫₀ᵗ τ² exp (ω τ) dτ`. -/
@[expose] def strangKernel (ω t : ℝ) : ℝ :=
  if ω = 0 then t ^ 3 / 24 else
    ((1 - ω * t + ω ^ 2 * t ^ 2 / 2) * Real.exp (ω * t) - 1) / (4 * ω ^ 3)

theorem lieTrotterKernel_def (ω t : ℝ) :
    lieTrotterKernel ω t =
      if ω = 0 then t ^ 2 / 2 else (1 - (1 - ω * t) * Real.exp (ω * t)) / ω ^ 2 := rfl

theorem pltKernelLinear_def (ω t : ℝ) :
    pltKernelLinear ω t =
      if ω = 0 then t ^ 3 / 4 else t ^ 2 * (Real.exp (ω * t) - 1) / (4 * ω) := rfl

theorem pltKernelQuad_def (ω t : ℝ) :
    pltKernelQuad ω t = if ω = 0 then t ^ 4 / 8 else
      ((2 * ω ^ 2 * t ^ 2 - 6 * ω * t + 6) * Real.exp (ω * t) + ω ^ 2 * t ^ 2 - 6) /
        (2 * ω ^ 4) := rfl

theorem strangKernel_def (ω t : ℝ) :
    strangKernel ω t = if ω = 0 then t ^ 3 / 24 else
      ((1 - ω * t + ω ^ 2 * t ^ 2 / 2) * Real.exp (ω * t) - 1) / (4 * ω ^ 3) := rfl

@[simp, grind =]
theorem lieTrotterKernel_zero (t : ℝ) : lieTrotterKernel 0 t = t ^ 2 / 2 := by
  simp [lieTrotterKernel]

@[simp, grind =]
theorem pltKernelLinear_zero (t : ℝ) : pltKernelLinear 0 t = t ^ 3 / 4 := by
  simp [pltKernelLinear]

@[simp, grind =]
theorem pltKernelQuad_zero (t : ℝ) : pltKernelQuad 0 t = t ^ 4 / 8 := by
  simp [pltKernelQuad]

@[simp, grind =]
theorem strangKernel_zero (t : ℝ) : strangKernel 0 t = t ^ 3 / 24 := by
  simp [strangKernel]

@[simp, grind =]
theorem lieTrotterKernel_right_zero (ω : ℝ) : lieTrotterKernel ω 0 = 0 := by
  by_cases h : ω = 0 <;> simp [lieTrotterKernel, h]

@[simp, grind =]
theorem pltKernelLinear_right_zero (ω : ℝ) : pltKernelLinear ω 0 = 0 := by
  by_cases h : ω = 0 <;> simp [pltKernelLinear, h]

@[simp, grind =]
theorem pltKernelQuad_right_zero (ω : ℝ) : pltKernelQuad ω 0 = 0 := by
  by_cases h : ω = 0 <;> simp [pltKernelQuad, h]

@[simp, grind =]
theorem strangKernel_right_zero (ω : ℝ) : strangKernel ω 0 = 0 := by
  by_cases h : ω = 0 <;> simp [strangKernel, h]

/-- Integral representation `∫₀ᵗ τ exp (ω τ) dτ = lieTrotterKernel ω t`. -/
theorem lieTrotterKernel_eq_integral (ω t : ℝ) :
    ∫ τ in (0 : ℝ)..t, τ * Real.exp (ω * τ) = lieTrotterKernel ω t := by
  by_cases hω : ω = 0
  · subst hω; simp [lieTrotterKernel]
  · let F : ℝ → ℝ := fun τ ↦ ((ω * τ - 1) * Real.exp (ω * τ)) / ω ^ 2
    have hF : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (τ * Real.exp (ω * τ)) τ := fun τ _ ↦ by
      have hd1 : HasDerivAt (fun x ↦ ω * x - 1) ω τ := by
        simpa using ((hasDerivAt_id τ).const_mul ω).sub_const 1
      have hd2 : HasDerivAt (fun x ↦ Real.exp (ω * x)) (Real.exp (ω * τ) * ω) τ := by
        simpa using ((hasDerivAt_id τ).const_mul ω).exp
      convert ((hd1.mul hd2).div_const (ω ^ 2)) using 1
      field_simp [hω]; ring
    have hint : IntervalIntegrable (fun τ ↦ τ * Real.exp (ω * τ)) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, mul_zero, zero_sub, Real.exp_zero, mul_one, lieTrotterKernel, hω, ↓reduceIte]
    field_simp [hω]; ring

/-- Closed integral evaluation `(t² / 4) ∫₀ᵗ exp (ω ξ) dξ = pltKernelLinear ω t`. -/
theorem pltKernelLinear_eq_single_integral (ω t : ℝ) :
    (t ^ 2 / 4) * ∫ ξ in (0 : ℝ)..t, Real.exp (ω * ξ) = pltKernelLinear ω t := by
  by_cases hω : ω = 0
  · subst hω; simp [pltKernelLinear]; ring
  · let F : ℝ → ℝ := fun ξ ↦ Real.exp (ω * ξ) / ω
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (ω * ξ)) ξ := fun ξ _ ↦ by
      have hd : HasDerivAt F (Real.exp (ω * ξ) * ω / ω) ξ := by
        simpa [F] using ((hasDerivAt_id ξ).const_mul ω).exp.div_const ω
      convert hd using 1
      field_simp [hω]
    have hint : IntervalIntegrable (fun ξ ↦ Real.exp (ω * ξ)) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, mul_zero, Real.exp_zero, pltKernelLinear, hω, ↓reduceIte]
    field_simp [hω]

/-- Two-term PLT linear integral representation:
`(1 / 4) ∫₀ᵗ (t² - ξ²) exp (ω ξ) dξ + (1 / 2) ∫₀ᵗ (τ² / 2) exp (ω τ) dτ = pltKernelLinear ω t`. -/
theorem pltKernelLinear_eq_integral (ω t : ℝ) :
    (1 / 4 : ℝ) * (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * Real.exp (ω * ξ)) +
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) =
        pltKernelLinear ω t := by
  have hi1 : IntervalIntegrable (fun ξ ↦ (1 / 4 : ℝ) * ((t ^ 2 - ξ ^ 2) * Real.exp (ω * ξ)))
      volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hi2 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) * ((τ ^ 2 / 2) * Real.exp (ω * τ)))
      volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [← intervalIntegral.integral_const_mul (1 / 4 : ℝ),
    ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    ← intervalIntegral.integral_add hi1 hi2]
  have hfn : (fun x ↦ (1 / 4 : ℝ) * ((t ^ 2 - x ^ 2) * Real.exp (ω * x)) +
      (1 / 2 : ℝ) * ((x ^ 2 / 2) * Real.exp (ω * x))) =
      fun x ↦ (t ^ 2 / 4) * Real.exp (ω * x) := by
    ext x; ring
  rw [hfn, intervalIntegral.integral_const_mul, pltKernelLinear_eq_single_integral]

/-- Integral representation `(1 / 2) ∫₀ᵗ (t² - ξ²) ξ exp (ω ξ) dξ = pltKernelQuad ω t`. -/
theorem pltKernelQuad_eq_integral (ω t : ℝ) :
    (1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * ξ * Real.exp (ω * ξ)) =
      pltKernelQuad ω t := by
  by_cases hω : ω = 0
  · subst hω
    have hint : IntervalIntegrable (fun ξ ↦ (t ^ 2 - ξ ^ 2) * ξ) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ t ^ 2 * x ^ 2 / 2 - x ^ 4 / 4) ((t ^ 2 - ξ ^ 2) * ξ) ξ :=
      fun ξ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ t ^ 2 * x ^ 2 / 2) (t ^ 2 * (2 * ξ) / 2) ξ := by
          simpa using (((hasDerivAt_pow 2 ξ).const_mul (t ^ 2)).div_const 2)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) ((4 * ξ ^ 3) / 4) ξ :=
          (hasDerivAt_pow 4 ξ).div_const 4
        convert h1.sub h2 using 1
        ring
    simp only [zero_mul, Real.exp_zero, mul_one, pltKernelQuad, ↓reduceIte]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    ring
  · let P : ℝ → ℝ := fun ξ ↦
      t ^ 2 * ω ^ 2 * (ω * ξ - 1) - (ω ^ 3 * ξ ^ 3 - 3 * ω ^ 2 * ξ ^ 2 + 6 * ω * ξ - 6)
    let F : ℝ → ℝ := fun ξ ↦ (P ξ * Real.exp (ω * ξ)) / (2 * ω ^ 4)
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) t,
        HasDerivAt F ((1 / 2 : ℝ) * ((t ^ 2 - ξ ^ 2) * ξ * Real.exp (ω * ξ))) ξ :=
      fun ξ _ ↦ by
        have hP : HasDerivAt P
            (t ^ 2 * ω ^ 3 - (3 * ω ^ 3 * ξ ^ 2 - 6 * ω ^ 2 * ξ + 6 * ω)) ξ := by
          have hA : HasDerivAt (fun x : ℝ ↦ t ^ 2 * ω ^ 2 * (ω * x - 1))
              (t ^ 2 * ω ^ 2 * ω) ξ := by
            simpa using (((hasDerivAt_id ξ).const_mul ω).sub_const 1).const_mul (t ^ 2 * ω ^ 2)
          have hB : HasDerivAt (fun x : ℝ ↦
                ω ^ 3 * x ^ 3 - 3 * ω ^ 2 * x ^ 2 + 6 * ω * x - 6)
              (ω ^ 3 * (3 * ξ ^ 2) - 3 * ω ^ 2 * (2 * ξ) + 6 * ω) ξ := by
            have hd3 : HasDerivAt (fun x : ℝ ↦ ω ^ 3 * x ^ 3) (ω ^ 3 * (3 * ξ ^ 2)) ξ := by
              simpa using (hasDerivAt_pow 3 ξ).const_mul (ω ^ 3)
            have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * ω ^ 2 * x ^ 2)
                (3 * ω ^ 2 * (2 * ξ)) ξ := by
              simpa using (hasDerivAt_pow 2 ξ).const_mul (3 * ω ^ 2)
            have hd1 : HasDerivAt (fun x : ℝ ↦ 6 * ω * x) (6 * ω) ξ := by
              simpa using (hasDerivAt_id ξ).const_mul (6 * ω)
            exact ((hd3.sub hd2).add hd1).sub_const 6
          convert hA.sub hB using 1; ring
        have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x)) (Real.exp (ω * ξ) * ω) ξ := by
          simpa using ((hasDerivAt_id ξ).const_mul ω).exp
        convert ((hP.mul hE).div_const (2 * ω ^ 4)) using 1
        dsimp only [P]; field_simp [hω]; ring
    have hint : IntervalIntegrable
        (fun ξ ↦ (1 / 2 : ℝ) * ((t ^ 2 - ξ ^ 2) * ξ * Real.exp (ω * ξ))) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, P, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      sub_zero, zero_sub, mul_neg, mul_one, Real.exp_zero, pltKernelQuad, hω, ↓reduceIte]
    field_simp [hω]; ring

/-- Integral representation `(1 / 8) ∫₀ᵗ τ² exp (ω τ) dτ = strangKernel ω t`. -/
theorem strangKernel_eq_integral (ω t : ℝ) :
    (1 / 8 : ℝ) * (∫ τ in (0 : ℝ)..t, τ ^ 2 * Real.exp (ω * τ)) = strangKernel ω t := by
  by_cases hω : ω = 0
  · subst hω; simp [strangKernel]; ring
  · let P : ℝ → ℝ := fun τ ↦ ω ^ 2 * τ ^ 2 - 2 * ω * τ + 2
    let F : ℝ → ℝ := fun τ ↦ (P τ * Real.exp (ω * τ)) / (8 * ω ^ 3)
    have hF : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt F ((1 / 8 : ℝ) * (τ ^ 2 * Real.exp (ω * τ))) τ := fun τ _ ↦ by
      have hP : HasDerivAt P (2 * ω ^ 2 * τ - 2 * ω) τ := by
        have hd2 : HasDerivAt (fun x : ℝ ↦ ω ^ 2 * x ^ 2) (ω ^ 2 * (2 * τ)) τ := by
          simpa using (hasDerivAt_pow 2 τ).const_mul (ω ^ 2)
        have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) τ := by
          simpa using (hasDerivAt_id τ).const_mul (2 * ω)
        convert (hd2.sub hd1).add_const 2 using 1; ring
      have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x)) (Real.exp (ω * τ) * ω) τ := by
        simpa using ((hasDerivAt_id τ).const_mul ω).exp
      convert ((hP.mul hE).div_const (8 * ω ^ 3)) using 1
      dsimp only [P]; field_simp [hω]; ring
    have hint : IntervalIntegrable (fun τ ↦ (1 / 8 : ℝ) * (τ ^ 2 * Real.exp (ω * τ)))
        volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, P, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add,
      Real.exp_zero, mul_one, strangKernel, hω, ↓reduceIte]
    field_simp [hω]; ring

/-- Nonnegativity of `lieTrotterKernel ω t` for `0 ≤ t`. -/
theorem lieTrotterKernel_nonneg (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lieTrotterKernel ω t := by
  rw [← lieTrotterKernel_eq_integral]
  refine intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_
  exact mul_nonneg hτ.1 (Real.exp_nonneg _)

/-- Nonnegativity of `pltKernelLinear ω t` for `0 ≤ t`. -/
theorem pltKernelLinear_nonneg (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pltKernelLinear ω t := by
  rw [← pltKernelLinear_eq_single_integral]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.exp_nonneg _)

/-- Nonnegativity of `pltKernelQuad ω t` for `0 ≤ t`. -/
theorem pltKernelQuad_nonneg (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pltKernelQuad ω t := by
  rw [← pltKernelQuad_eq_integral]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg ht fun ξ hξ ↦ ?_)
  have hsq : ξ ^ 2 ≤ t ^ 2 := by nlinarith [hξ.1, hξ.2]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hsq) hξ.1) (Real.exp_nonneg _)

/-- Nonnegativity of `strangKernel ω t` for `0 ≤ t`. -/
theorem strangKernel_nonneg (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ strangKernel ω t := by
  rw [← strangKernel_eq_integral]
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg ht fun τ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))

private lemma tendsto_intervalIntegral_exp_mul (f : ℝ → ℝ) (hf : Continuous f) (t ω₀ : ℝ) :
    Tendsto (fun ω ↦ ∫ x in (0 : ℝ)..t, f x * Real.exp (ω * x)) (𝓝 ω₀)
      (𝓝 (∫ x in (0 : ℝ)..t, f x * Real.exp (ω₀ * x))) := by
  let bound : ℝ → ℝ := fun x ↦ ‖f x‖ * Real.exp ((|ω₀| + 1) * |t|)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun ω ↦
      (hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ?_ (Continuous.intervalIntegrable (by fun_prop) 0 t)
    (Eventually.of_forall fun x _ ↦
      (Continuous.continuousAt
        (by fun_prop : Continuous fun ω : ℝ ↦ f x * Real.exp (ω * x))).tendsto)
  filter_upwards [Metric.ball_mem_nhds ω₀ zero_lt_one] with ω hω
  filter_upwards with x hx
  have hω_abs : |ω| ≤ |ω₀| + 1 := by
    have hdist : |ω - ω₀| < 1 := by simpa [Real.dist_eq] using hω
    linarith [abs_sub_abs_le_abs_sub ω ω₀]
  have hx_mem : x ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hx
  have hx_abs : |x| ≤ |t| := by
    rw [mem_uIcc] at hx_mem
    refine abs_le.mpr ⟨?_, ?_⟩
    · rcases hx_mem with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith [abs_nonneg t]
      · linarith [neg_abs_le t]
    · rcases hx_mem with ⟨_, h2⟩ | ⟨_, h2⟩
      · linarith [le_abs_self t]
      · linarith [abs_nonneg t]
  have hexp_le : ω * x ≤ (|ω₀| + 1) * |t| :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul hω_abs hx_abs (abs_nonneg x) (by positivity)
  dsimp only [bound]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (abs_nonneg _)

/-- Continuity of `lieTrotterKernel · t` in `ω` (in particular, `ω → 0` limit `t ^ 2 / 2`). -/
theorem continuous_lieTrotterKernel (t : ℝ) : Continuous (fun ω ↦ lieTrotterKernel ω t) := by
  rw [show (fun ω ↦ lieTrotterKernel ω t) = fun ω ↦ ∫ τ in (0 : ℝ)..t, τ * Real.exp (ω * τ) by
    ext ω; exact (lieTrotterKernel_eq_integral ω t).symm]
  exact continuous_iff_continuousAt.mpr fun ω₀ ↦
    tendsto_intervalIntegral_exp_mul (fun τ ↦ τ) continuous_id t ω₀

/-- Limit `lim_{ω → 0} lieTrotterKernel ω t = t ^ 2 / 2`. -/
theorem tendsto_lieTrotterKernel_zero (t : ℝ) :
    Tendsto (fun ω ↦ lieTrotterKernel ω t) (𝓝 0) (𝓝 (t ^ 2 / 2)) := by
  simpa using (continuous_lieTrotterKernel t).tendsto 0

/-- Continuity of `pltKernelLinear · t` in `ω` (in particular, `ω → 0` limit `t ^ 3 / 4`). -/
theorem continuous_pltKernelLinear (t : ℝ) : Continuous (fun ω ↦ pltKernelLinear ω t) := by
  rw [show (fun ω ↦ pltKernelLinear ω t) =
      fun ω ↦ (t ^ 2 / 4) * ∫ ξ in (0 : ℝ)..t, 1 * Real.exp (ω * ξ) by
    ext ω; simpa using (pltKernelLinear_eq_single_integral ω t).symm]
  exact continuous_const.mul (continuous_iff_continuousAt.mpr fun ω₀ ↦
    tendsto_intervalIntegral_exp_mul (fun _ ↦ 1) continuous_const t ω₀)

/-- Limit `lim_{ω → 0} pltKernelLinear ω t = t ^ 3 / 4`. -/
theorem tendsto_pltKernelLinear_zero (t : ℝ) :
    Tendsto (fun ω ↦ pltKernelLinear ω t) (𝓝 0) (𝓝 (t ^ 3 / 4)) := by
  simpa using (continuous_pltKernelLinear t).tendsto 0

/-- Continuity of `pltKernelQuad · t` in `ω` (in particular, `ω → 0` limit `t ^ 4 / 8`). -/
theorem continuous_pltKernelQuad (t : ℝ) : Continuous (fun ω ↦ pltKernelQuad ω t) := by
  rw [show (fun ω ↦ pltKernelQuad ω t) =
      fun ω ↦ (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..t, ((t ^ 2 - ξ ^ 2) * ξ) * Real.exp (ω * ξ) by
    ext ω; exact (pltKernelQuad_eq_integral ω t).symm]
  exact continuous_const.mul (continuous_iff_continuousAt.mpr fun ω₀ ↦
    tendsto_intervalIntegral_exp_mul (fun ξ ↦ (t ^ 2 - ξ ^ 2) * ξ) (by fun_prop) t ω₀)

/-- Limit `lim_{ω → 0} pltKernelQuad ω t = t ^ 4 / 8`. -/
theorem tendsto_pltKernelQuad_zero (t : ℝ) :
    Tendsto (fun ω ↦ pltKernelQuad ω t) (𝓝 0) (𝓝 (t ^ 4 / 8)) := by
  simpa using (continuous_pltKernelQuad t).tendsto 0

/-- Continuity of `strangKernel · t` in `ω` (in particular, `ω → 0` limit `t ^ 3 / 24`). -/
theorem continuous_strangKernel (t : ℝ) : Continuous (fun ω ↦ strangKernel ω t) := by
  rw [show (fun ω ↦ strangKernel ω t) =
      fun ω ↦ (1 / 8 : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ 2 * Real.exp (ω * τ) by
    ext ω; exact (strangKernel_eq_integral ω t).symm]
  exact continuous_const.mul (continuous_iff_continuousAt.mpr fun ω₀ ↦
    tendsto_intervalIntegral_exp_mul (fun τ ↦ τ ^ 2) (by fun_prop) t ω₀)

/-- Limit `lim_{ω → 0} strangKernel ω t = t ^ 3 / 24`. -/
theorem tendsto_strangKernel_zero (t : ℝ) :
    Tendsto (fun ω ↦ strangKernel ω t) (𝓝 0) (𝓝 (t ^ 3 / 24)) := by
  simpa using (continuous_strangKernel t).tendsto 0

end ScalarSplittingKernels

end Semigroups

