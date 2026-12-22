/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Multidimensional Quadratic Chirps and Upper-Shear Metaplectic Generators

This module develops multidimensional quadratic chirp multipliers
`γ_C(t) = exp(π i ∑_{i, j} t_i C_{i j} t_j) = exp(π i ⟪t, C t⟫)` on finite-dimensional real
Euclidean spaces `EuclideanSpace ℝ ι` indexed by any finite type `ι`, together with their
compatible actions on Schwartz space `𝓢(EuclideanSpace ℝ ι, ℂ)`, `L²(EuclideanSpace ℝ ι, ℂ)`,
and the tempered dual `𝓢'(EuclideanSpace ℝ ι, ℂ)`.

Combining quadratic chirps with Mathlib's polymorphic Fourier equivalences
`FourierTransform.fourierCLE ℂ 𝓢(E, ℂ)`, `MeasureTheory.Lp.fourierTransformₗᵢ E ℂ`, and
`FourierTransform.fourierCLE ℂ 𝓢'(E, ℂ)`, we also construct the Fourier-conjugated upper-shear
metaplectic generators `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` on all three spaces and establish their group
homomorphism laws and multi-space embedding compatibilities.

## Main declarations

* `Metaplectic.quadraticChirpFun`, `Metaplectic.quadraticChirpFun_def`,
  `Metaplectic.quadraticChirpFun_apply`, `Metaplectic.quadraticChirpFun_eq_inner`:
  the quadratic chirp multiplier `t ↦ exp(π i ∑_{i, j} t_i C_{i j} t_j)` and its Euclidean inner
  product form.
* `Metaplectic.norm_quadraticChirpFun`, `Metaplectic.quadraticChirpFun_zero`,
  `Metaplectic.quadraticChirpFun_add`, `Metaplectic.quadraticChirpFun_neg`,
  `Metaplectic.star_quadraticChirpFun`, `Metaplectic.quadraticChirpFun_eval_neg`,
  `Metaplectic.hasTemperateGrowth_quadraticChirpFun`,
  `Metaplectic.quadraticChirpFun_mul_neg_sub`: algebraic, temperate-growth, and symmetric
  quadratic difference identities for `quadraticChirpFun`.
* `Metaplectic.chirpSchwartz`, `Metaplectic.chirpLp`, `Metaplectic.chirpTempered`:
  quadratic chirp automorphisms on `𝓢(EuclideanSpace ℝ ι, ℂ)`,
  `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`, and `𝓢'(EuclideanSpace ℝ ι, ℂ)`, with
  compatibility theorems `Metaplectic.toLp_chirpSchwartz`,
  `Metaplectic.toTemperedDistribution_chirpSchwartz`, and
  `Metaplectic.toTemperedDistribution_chirpLp`.
* `Metaplectic.upperChirpSchwartz`, `Metaplectic.upperChirpLp`,
  `Metaplectic.upperChirpTempered`: upper-shear generators `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` on `𝓢`,
  `L²`, and `𝓢'`, together with group laws and compatibility theorems
  `Metaplectic.toLp_upperChirpSchwartz`,
  `Metaplectic.toTemperedDistribution_upperChirpSchwartz`, and
  `Metaplectic.toTemperedDistribution_upperChirpLp`.
* `Metaplectic.chirpSchwartz_one_ne_refl`, `Metaplectic.chirpSchwartz_fin_one_nonvacuity`:
  non-vacuity witnesses showing `chirpSchwartz 1 ≠ ContinuousLinearEquiv.refl ℂ _` and
  `chirpSchwartz 0 = ContinuousLinearEquiv.refl ℂ _`.

## References

* Karlheinz Gröchenig, Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
  Representations*, arXiv:2505.03218 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace

namespace Metaplectic

section QuadraticChirpFun

variable {ι : Type*} [Fintype ι]

/-- The multidimensional quadratic chirp multiplier
`t ↦ exp(π i ∑_{i, j} t_i C_{i j} t_j)` associated to any real matrix `C : Matrix ι ι ℝ` on
`EuclideanSpace ℝ ι`. -/
def quadraticChirpFun (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((∑ i : ι, ∑ j : ι, t i * C i j * t j : ℝ) : ℂ))

theorem quadraticChirpFun_def (C : Matrix ι ι ℝ) :
    quadraticChirpFun C =
      fun t ↦ Complex.exp
        (Real.pi * Complex.I * ((∑ i : ι, ∑ j : ι, t i * C i j * t j : ℝ) : ℂ)) := by
  rfl

theorem quadraticChirpFun_apply (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun C t =
      Complex.exp (Real.pi * Complex.I * ((∑ i : ι, ∑ j : ι, t i * C i j * t j : ℝ) : ℂ)) := by
  rfl

private lemma inner_mulVec_eq_sum (C : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, WithLp.toLp 2 (C.mulVec (WithLp.ofLp v))⟫_ℝ =
      ∑ i : ι, ∑ j : ι, u i * C i j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change C i j * v j * u i = u i * C i j * v j
  ring

/-- Inner-product representation of the quadratic chirp multiplier:
`quadraticChirpFun C t = exp(π i ⟪t, C t⟫)`. -/
theorem quadraticChirpFun_eq_inner (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun C t =
      Complex.exp
        (Real.pi * Complex.I * (⟪t, WithLp.toLp 2 (C.mulVec (WithLp.ofLp t))⟫_ℝ : ℂ)) := by
  rw [quadraticChirpFun_apply, inner_mulVec_eq_sum]

/-- Every quadratic chirp multiplier has modulus `1` everywhere. -/
@[simp]
theorem norm_quadraticChirpFun (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    ‖quadraticChirpFun C t‖ = 1 := by
  rw [quadraticChirpFun_apply]
  have hrew :
      (Real.pi : ℂ) * Complex.I * ((∑ i : ι, ∑ j : ι, t i * C i j * t j : ℝ) : ℂ) =
        ((Real.pi * ∑ i : ι, ∑ j : ι, t i * C i j * t j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem quadraticChirpFun_ne_zero (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun C t ≠ 0 := by
  rw [quadraticChirpFun_apply]
  exact Complex.exp_ne_zero _

@[simp]
theorem quadraticChirpFun_zero (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun (0 : Matrix ι ι ℝ) t = 1 := by
  simp [quadraticChirpFun_apply]

/-- Additivity of the quadratic chirp multiplier in the matrix parameter. -/
theorem quadraticChirpFun_add (C₁ C₂ : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun (C₁ + C₂) t = quadraticChirpFun C₁ t * quadraticChirpFun C₂ t := by
  rw [quadraticChirpFun_apply, quadraticChirpFun_apply, quadraticChirpFun_apply,
    ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  simp only [← Finset.sum_add_distrib, Matrix.add_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem quadraticChirpFun_neg (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun (-C) t = (quadraticChirpFun C t)⁻¹ := by
  rw [quadraticChirpFun_apply, quadraticChirpFun_apply, ← Complex.exp_neg]
  congr 1
  have hsum : (∑ i : ι, ∑ j : ι, t i * (-C) i j * t j : ℝ) =
      -(∑ i : ι, ∑ j : ι, t i * C i j * t j) := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hsum, Complex.ofReal_neg, mul_neg]

@[simp]
theorem star_quadraticChirpFun (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    starRingEnd ℂ (quadraticChirpFun C t) = quadraticChirpFun (-C) t := by
  rw [quadraticChirpFun_apply, quadraticChirpFun_apply, ← Complex.exp_conj]
  congr 1
  have hsum : (∑ i : ι, ∑ j : ι, t i * (-C) i j * t j : ℝ) =
      -(∑ i : ι, ∑ j : ι, t i * C i j * t j) := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hsum]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

@[simp]
theorem quadraticChirpFun_eval_neg (C : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    quadraticChirpFun C (-t) = quadraticChirpFun C t := by
  rw [quadraticChirpFun_apply, quadraticChirpFun_apply]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.neg_apply]
  ring

/-- The quadratic chirp multiplier `quadraticChirpFun C` is smooth with polynomially bounded
iterated derivatives for every real matrix `C`. -/
theorem hasTemperateGrowth_quadraticChirpFun (C : Matrix ι ι ℝ) :
    (quadraticChirpFun C).HasTemperateGrowth := by
  have hcoord (i : ι) : (fun t : EuclideanSpace ℝ ι ↦ t i).HasTemperateGrowth :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : ι ↦ ℝ) i).hasTemperateGrowth
  have hquad :
      (fun t : EuclideanSpace ℝ ι ↦
        Real.pi * ∑ i : ι, ∑ j : ι, t i * C i j * t j).HasTemperateGrowth := by
    refine (Function.HasTemperateGrowth.const Real.pi).mul
      (Function.HasTemperateGrowth.sum fun i _ ↦ Function.HasTemperateGrowth.sum fun j _ ↦ ?_)
    exact ((hcoord i).mul (Function.HasTemperateGrowth.const (C i j))).mul (hcoord j)
  have hcomp : quadraticChirpFun C =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ∘
        (fun t : EuclideanSpace ℝ ι ↦ Real.pi * ∑ i : ι, ∑ j : ι, t i * C i j * t j) := by
    funext t
    simp only [Function.comp_apply, quadraticChirpFun_apply, Complex.ofReal_mul]
    congr 1; ring
  rw [hcomp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hquad

/-- Continuity of the quadratic chirp multiplier `quadraticChirpFun C`. -/
theorem continuous_quadraticChirpFun (C : Matrix ι ι ℝ) :
    Continuous (quadraticChirpFun C) :=
  (hasTemperateGrowth_quadraticChirpFun C).1.continuous

/-- Essential boundedness (`MemLp · ∞ volume`) of `quadraticChirpFun C`. -/
theorem memLp_top_quadraticChirpFun (C : Matrix ι ι ℝ) :
    MemLp (quadraticChirpFun C) ∞ (volume : Measure (EuclideanSpace ℝ ι)) :=
  memLp_top_of_bound (continuous_quadraticChirpFun C).aestronglyMeasurable 1
    (.of_forall fun t ↦ (norm_quadraticChirpFun C t).le)

/-- Quadratic difference identity for a symmetric real matrix `C`:
`γ_C(t) γ_{-C}(t - x) = exp(-π i ⟪C x, x⟫) exp(2π i ⟪C x, t⟫)`. -/
theorem quadraticChirpFun_mul_neg_sub {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    (t x : EuclideanSpace ℝ ι) :
    quadraticChirpFun C t * quadraticChirpFun (-C) (t - x) =
      Complex.exp
          (-Real.pi * Complex.I *
            (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ : ℂ)) *
        Complex.exp
          (2 * Real.pi * Complex.I *
            (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), t⟫_ℝ : ℂ)) := by
  have hsymm : ∑ i : ι, ∑ j : ι, x i * C i j * t j =
      ∑ i : ι, ∑ j : ι, t i * C i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC.apply j i]
    ring
  have hquad :
      (∑ i : ι, ∑ j : ι, t i * C i j * t j) +
        (∑ i : ι, ∑ j : ι, (t - x) i * (-C) i j * (t - x) j) =
      2 * ⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), t⟫_ℝ -
        ⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ := by
    rw [real_inner_comm t, real_inner_comm x,
      inner_mulVec_eq_sum C t x, inner_mulVec_eq_sum C x x]
    have hexp :
        (∑ i : ι, ∑ j : ι, t i * C i j * t j) +
          (∑ i : ι, ∑ j : ι, (t - x) i * (-C) i j * (t - x) j) =
        (∑ i : ι, ∑ j : ι, t i * C i j * x j) +
          (∑ i : ι, ∑ j : ι, x i * C i j * t j) -
          (∑ i : ι, ∑ j : ι, x i * C i j * x j) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, PiLp.sub_apply,
        Matrix.neg_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp, hsymm]
    ring
  rw [quadraticChirpFun_apply, quadraticChirpFun_apply, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← mul_add, ← Complex.ofReal_add, hquad]
  push_cast
  ring

end QuadraticChirpFun

/-! ### Quadratic chirp automorphisms on `𝓢`, `L²`, and `𝓢'` -/

section ChirpOperators

variable {ι : Type*} [Fintype ι]

/-- Pointwise multiplication by `quadraticChirpFun C` as a continuous `ℂ`-linear automorphism of
`𝓢(EuclideanSpace ℝ ι, ℂ)`, with inverse `chirpSchwartz (-C)`. -/
def chirpSchwartz (C : Matrix ι ι ℝ) :
    𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.smulLeftCLM ℂ (quadraticChirpFun C))
    (SchwartzMap.smulLeftCLM ℂ (quadraticChirpFun (-C)))
    (by
      ext f t
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadraticChirpFun _),
        smul_eq_mul, ← mul_assoc, quadraticChirpFun_neg,
        mul_inv_cancel₀ (quadraticChirpFun_ne_zero C t), one_mul])
    (by
      ext f t
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadraticChirpFun _),
        smul_eq_mul, ← mul_assoc, quadraticChirpFun_neg,
        inv_mul_cancel₀ (quadraticChirpFun_ne_zero C t), one_mul])

theorem chirpSchwartz_def (C : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    chirpSchwartz C f = SchwartzMap.smulLeftCLM ℂ (quadraticChirpFun C) f := by
  rfl

@[simp, grind =]
theorem chirpSchwartz_apply (C : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (t : EuclideanSpace ℝ ι) :
    chirpSchwartz C f t = quadraticChirpFun C t * f t := by
  change SchwartzMap.smulLeftCLM ℂ (quadraticChirpFun C) f t = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadraticChirpFun C), smul_eq_mul]

@[simp]
theorem chirpSchwartz_zero :
    chirpSchwartz (0 : Matrix ι ι ℝ) = ContinuousLinearEquiv.refl ℂ _ := by
  ext f t
  simp

@[simp]
theorem chirpSchwartz_symm (C : Matrix ι ι ℝ) :
    (chirpSchwartz C).symm = chirpSchwartz (-C) := by
  ext f t
  rfl

/-- Additivity of the quadratic chirp automorphism on `𝓢(EuclideanSpace ℝ ι, ℂ)`. -/
theorem chirpSchwartz_add (C₁ C₂ : Matrix ι ι ℝ) :
    chirpSchwartz (C₁ + C₂) = (chirpSchwartz C₁).trans (chirpSchwartz C₂) := by
  ext f t
  simp only [ContinuousLinearEquiv.trans_apply, chirpSchwartz_apply, quadraticChirpFun_add]
  ring

private def quadraticChirpLinfty (C : Matrix ι ι ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ ι)) :=
  (memLp_top_quadraticChirpFun C).toLp (quadraticChirpFun C)

private lemma coeFn_quadraticChirpLinfty (C : Matrix ι ι ℝ) :
    ⇑(quadraticChirpLinfty C) =ᵐ[volume] quadraticChirpFun C :=
  (memLp_top_quadraticChirpFun C).coeFn_toLp

/-- Pointwise multiplication by `quadraticChirpFun C` as a `ℂ`-linear isometric automorphism of
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`, built from
`MeasureTheory.Lp.multiplicationOperator`. -/
def chirpLp (C : Matrix ι ι ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) where
  toFun := Lp.multiplicationOperator (quadraticChirpLinfty C)
  invFun := Lp.multiplicationOperator (quadraticChirpLinfty (-C))
  map_add' := (Lp.multiplicationOperator (quadraticChirpLinfty C)).map_add
  map_smul' := (Lp.multiplicationOperator (quadraticChirpLinfty C)).map_smul
  left_inv f := by
    apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (quadraticChirpLinfty (-C))
        (Lp.multiplicationOperator (quadraticChirpLinfty C) f),
      Lp.multiplicationOperator_ae (quadraticChirpLinfty C) f,
      coeFn_quadraticChirpLinfty (-C), coeFn_quadraticChirpLinfty C] with t h1 h2 hq1 hq2
    simp only [h1, h2, hq1, hq2, smul_eq_mul, ← mul_assoc, quadraticChirpFun_neg,
      inv_mul_cancel₀ (quadraticChirpFun_ne_zero C t), one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (quadraticChirpLinfty C)
        (Lp.multiplicationOperator (quadraticChirpLinfty (-C)) f),
      Lp.multiplicationOperator_ae (quadraticChirpLinfty (-C)) f,
      coeFn_quadraticChirpLinfty C, coeFn_quadraticChirpLinfty (-C)] with t h1 h2 hq1 hq2
    simp only [h1, h2, hq1, hq2, smul_eq_mul, ← mul_assoc, quadraticChirpFun_neg,
      mul_inv_cancel₀ (quadraticChirpFun_ne_zero C t), one_mul]
  norm_map' f :=
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      ((coeFn_quadraticChirpLinfty C).mono fun t ht ↦ by rw [ht, norm_quadraticChirpFun]) f

theorem chirpLp_def (C : Matrix ι ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    chirpLp C f =
      Lp.multiplicationOperator
        ((memLp_top_quadraticChirpFun C).toLp (quadraticChirpFun C)) f := by
  rfl

/-- Almost-everywhere formula for `chirpLp C` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`. -/
theorem coeFn_chirpLp (C : Matrix ι ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⇑(chirpLp C f) =ᵐ[volume] fun t ↦ quadraticChirpFun C t * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (quadraticChirpLinfty C) f,
    coeFn_quadraticChirpLinfty C] with t ht hq
  change (Lp.multiplicationOperator (quadraticChirpLinfty C) f) t = _
  rw [ht, hq, smul_eq_mul]

@[simp]
theorem chirpLp_zero :
    chirpLp (0 : Matrix ι ι ℝ) = LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_chirpLp 0 f] with t ht
  simpa using ht

@[simp]
theorem chirpLp_symm (C : Matrix ι ι ℝ) :
    (chirpLp C).symm = chirpLp (-C) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Additivity of the quadratic chirp isometry on `L²`. -/
theorem chirpLp_add (C₁ C₂ : Matrix ι ι ℝ) :
    chirpLp (C₁ + C₂) = (chirpLp C₁).trans (chirpLp C₂) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_chirpLp (C₁ + C₂) f, coeFn_chirpLp C₂ (chirpLp C₁ f),
    coeFn_chirpLp C₁ f] with t h12 h2 h1
  rw [h12, LinearIsometryEquiv.trans_apply, h2, h1, quadraticChirpFun_add]
  ring

/-- Compatibility of `chirpSchwartz` and `chirpLp` under the canonical embedding `𝓢 ↪ L²`. -/
theorem toLp_chirpSchwartz (C : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (chirpSchwartz C f).toLp 2 = chirpLp C (f.toLp 2) := by
  apply Lp.ext
  filter_upwards [(chirpSchwartz C f).coeFn_toLp (p := 2) two_ne_zero volume,
    coeFn_chirpLp C (f.toLp 2), f.coeFn_toLp (p := 2) two_ne_zero volume] with t h1 h2 h3
  rw [h1, h2, h3, chirpSchwartz_apply]

/-- Transpose-dual multiplication by `quadraticChirpFun C` as a continuous `ℂ`-linear automorphism
of `𝓢'(EuclideanSpace ℝ ι, ℂ)`, with inverse `chirpTempered (-C)`. -/
def chirpTempered (C : Matrix ι ι ℝ) :
    𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (TemperedDistribution.smulLeftCLM ℂ (quadraticChirpFun C))
    (TemperedDistribution.smulLeftCLM ℂ (quadraticChirpFun (-C)))
    (by
      ext u f
      change u (chirpSchwartz (-C) (chirpSchwartz C f)) = u f
      rw [← chirpSchwartz_symm, ContinuousLinearEquiv.symm_apply_apply])
    (by
      ext u f
      change u (chirpSchwartz C (chirpSchwartz (-C) f)) = u f
      rw [← chirpSchwartz_symm, ContinuousLinearEquiv.apply_symm_apply])

theorem chirpTempered_def (C : Matrix ι ι ℝ) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    chirpTempered C u = TemperedDistribution.smulLeftCLM ℂ (quadraticChirpFun C) u := by
  rfl

@[simp, grind =]
theorem chirpTempered_apply (C : Matrix ι ι ℝ) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ))
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    chirpTempered C u f = u (chirpSchwartz C f) := by
  rfl

@[simp]
theorem chirpTempered_zero :
    chirpTempered (0 : Matrix ι ι ℝ) = ContinuousLinearEquiv.refl ℂ _ := by
  ext u f
  simp

@[simp]
theorem chirpTempered_symm (C : Matrix ι ι ℝ) :
    (chirpTempered C).symm = chirpTempered (-C) := by
  ext u f
  rfl

/-- Additivity of the quadratic chirp automorphism on `𝓢'(EuclideanSpace ℝ ι, ℂ)`. -/
theorem chirpTempered_add (C₁ C₂ : Matrix ι ι ℝ) :
    chirpTempered (C₁ + C₂) = (chirpTempered C₁).trans (chirpTempered C₂) := by
  ext u f
  simp only [ContinuousLinearEquiv.trans_apply, chirpTempered_apply]
  congr 1
  ext t
  simp only [chirpSchwartz_apply, quadraticChirpFun_add]
  ring

/-- Compatibility of `chirpSchwartz` and `chirpTempered` under the canonical embedding
`𝓢 ↪ 𝓢'`. -/
theorem toTemperedDistribution_chirpSchwartz (C : Matrix ι ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (chirpSchwartz C f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      chirpTempered C (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  ext φ
  simp only [chirpTempered_apply, SchwartzMap.coe_apply, chirpSchwartz_apply, smul_eq_mul]
  congr 1
  funext t
  ring

/-- Compatibility of `chirpLp` and `chirpTempered` under the canonical embedding `L² ↪ 𝓢'`. -/
theorem toTemperedDistribution_chirpLp (C : Matrix ι ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ((chirpLp C f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
        𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      chirpTempered C (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  ext φ
  simp only [chirpTempered_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
    chirpSchwartz_apply, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_chirpLp C f] with t ht
  rw [ht]
  ring

end ChirpOperators

/-! ### Upper-shear metaplectic generators `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` -/

section UpperChirp

variable {ι : Type*} [Fintype ι]

/-- Upper-shear metaplectic generator `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` as a continuous `ℂ`-linear
automorphism of `𝓢(EuclideanSpace ℝ ι, ℂ)`, built directly from Mathlib's
`FourierTransform.fourierCLE`. -/
def upperChirpSchwartz (B : Matrix ι ι ℝ) :
    𝓢(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ ι, ℂ)).symm.trans
    ((chirpSchwartz (-B)).trans (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ ι, ℂ)))

theorem upperChirpSchwartz_def (B : Matrix ι ι ℝ) :
    upperChirpSchwartz B =
      (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ ι, ℂ)).symm.trans
        ((chirpSchwartz (-B)).trans
          (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))) := by
  rfl

@[simp, grind =]
theorem upperChirpSchwartz_apply (B : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpSchwartz B f = 𝓕 (chirpSchwartz (-B) (𝓕⁻ f)) := by
  rfl

@[simp]
theorem upperChirpSchwartz_zero :
    upperChirpSchwartz (0 : Matrix ι ι ℝ) = ContinuousLinearEquiv.refl ℂ _ := by
  ext f t
  simp

@[simp]
theorem upperChirpSchwartz_symm (B : Matrix ι ι ℝ) :
    (upperChirpSchwartz B).symm = upperChirpSchwartz (-B) := by
  refine ContinuousLinearEquiv.ext <| funext fun f ↦ (upperChirpSchwartz B).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply, upperChirpSchwartz_apply, upperChirpSchwartz_apply,
    FourierTransform.fourierInv_fourier_eq, neg_neg, ← chirpSchwartz_symm,
    ContinuousLinearEquiv.symm_apply_apply, FourierTransform.fourier_fourierInv_eq]

/-- Additivity of the upper-shear generator on `𝓢(EuclideanSpace ℝ ι, ℂ)`. -/
theorem upperChirpSchwartz_add (B₁ B₂ : Matrix ι ι ℝ) :
    upperChirpSchwartz (B₁ + B₂) = (upperChirpSchwartz B₁).trans (upperChirpSchwartz B₂) := by
  refine ContinuousLinearEquiv.ext <| funext fun f ↦ ?_
  simp only [ContinuousLinearEquiv.trans_apply, upperChirpSchwartz_apply,
    FourierTransform.fourierInv_fourier_eq, neg_add, chirpSchwartz_add]

/-- Because `quadraticChirpFun (-B)` is even, the upper-shear generator also admits the
Fourier-multiplier form `upperChirpSchwartz B f = 𝓕⁻ (chirpSchwartz (-B) (𝓕 f))`. -/
theorem upperChirpSchwartz_eq_fourierInv (B : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpSchwartz B f = 𝓕⁻ (chirpSchwartz (-B) (𝓕 f)) := by
  rw [upperChirpSchwartz_apply]
  have hsmul :
      chirpSchwartz (-B) (𝓕⁻ f) =
        SchwartzMap.smulLeftCLM ℂ (quadraticChirpFun (-B)) (𝓕⁻ f) := by
    ext t
    rw [chirpSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadraticChirpFun (-B)),
      smul_eq_mul]
  rw [hsmul, SchwartzMap.fourier_smulLeftCLM_fourierInv_eq
    (hasTemperateGrowth_quadraticChirpFun (-B)), SchwartzMap.fourierMultiplierCLM_apply]
  congr 1
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (g := fun ξ ↦ quadraticChirpFun (-B) (-ξ))
      ((hasTemperateGrowth_quadraticChirpFun (-B)).comp (by fun_prop)),
    chirpSchwartz_apply, quadraticChirpFun_eval_neg, smul_eq_mul]

/-- Upper-shear metaplectic generator `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` as a `ℂ`-linear isometric
automorphism of `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))`. -/
def upperChirpLp (B : Matrix ι ι ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ).symm.trans
    ((chirpLp (-B)).trans (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ))

theorem upperChirpLp_def (B : Matrix ι ι ℝ) :
    upperChirpLp B =
      (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ).symm.trans
        ((chirpLp (-B)).trans
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ ι) ℂ)) := by
  rfl

@[simp, grind =]
theorem upperChirpLp_apply (B : Matrix ι ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    upperChirpLp B f = 𝓕 (chirpLp (-B) (𝓕⁻ f)) := by
  rfl

@[simp]
theorem upperChirpLp_zero :
    upperChirpLp (0 : Matrix ι ι ℝ) = LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  simp

@[simp]
theorem upperChirpLp_symm (B : Matrix ι ι ℝ) :
    (upperChirpLp B).symm = upperChirpLp (-B) := by
  refine LinearIsometryEquiv.ext fun f ↦ (upperChirpLp B).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, upperChirpLp_apply, upperChirpLp_apply,
    FourierTransform.fourierInv_fourier_eq, neg_neg, ← chirpLp_symm,
    LinearIsometryEquiv.symm_apply_apply, FourierTransform.fourier_fourierInv_eq]

/-- Additivity of the upper-shear isometry on `L²`. -/
theorem upperChirpLp_add (B₁ B₂ : Matrix ι ι ℝ) :
    upperChirpLp (B₁ + B₂) = (upperChirpLp B₁).trans (upperChirpLp B₂) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply, upperChirpLp_apply,
    FourierTransform.fourierInv_fourier_eq, neg_add, chirpLp_add]

/-- Upper-shear metaplectic generator `𝔘_B = 𝓕 ∘ ℭ_{-B} ∘ 𝓕⁻¹` as a continuous `ℂ`-linear
automorphism of `𝓢'(EuclideanSpace ℝ ι, ℂ)`, built directly from Mathlib's
`FourierTransform.fourierCLE`. -/
def upperChirpTempered (B : Matrix ι ι ℝ) :
    𝓢'(EuclideanSpace ℝ ι, ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ ι, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢'(EuclideanSpace ℝ ι, ℂ)).symm.trans
    ((chirpTempered (-B)).trans (FourierTransform.fourierCLE ℂ 𝓢'(EuclideanSpace ℝ ι, ℂ)))

theorem upperChirpTempered_def (B : Matrix ι ι ℝ) :
    upperChirpTempered B =
      (FourierTransform.fourierCLE ℂ 𝓢'(EuclideanSpace ℝ ι, ℂ)).symm.trans
        ((chirpTempered (-B)).trans
          (FourierTransform.fourierCLE ℂ 𝓢'(EuclideanSpace ℝ ι, ℂ))) := by
  rfl

@[simp, grind =]
theorem upperChirpTempered_apply (B : Matrix ι ι ℝ) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpTempered B u = 𝓕 (chirpTempered (-B) (𝓕⁻ u)) := by
  rfl

/-- Evaluation of `upperChirpTempered B` on a test function: `upperChirpTempered B` is
self-transpose under the bilinear distributional pairing. -/
theorem upperChirpTempered_apply_apply (B : Matrix ι ι ℝ) (u : 𝓢'(EuclideanSpace ℝ ι, ℂ))
    (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    upperChirpTempered B u φ = u (upperChirpSchwartz B φ) := by
  rw [upperChirpTempered_apply, TemperedDistribution.fourier_apply, chirpTempered_apply,
    TemperedDistribution.fourierInv_apply, upperChirpSchwartz_eq_fourierInv]

@[simp]
theorem upperChirpTempered_zero :
    upperChirpTempered (0 : Matrix ι ι ℝ) = ContinuousLinearEquiv.refl ℂ _ := by
  ext u f
  simp

@[simp]
theorem upperChirpTempered_symm (B : Matrix ι ι ℝ) :
    (upperChirpTempered B).symm = upperChirpTempered (-B) := by
  refine ContinuousLinearEquiv.ext <| funext fun u ↦ (upperChirpTempered B).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply, upperChirpTempered_apply, upperChirpTempered_apply,
    FourierTransform.fourierInv_fourier_eq, neg_neg, ← chirpTempered_symm,
    ContinuousLinearEquiv.symm_apply_apply, FourierTransform.fourier_fourierInv_eq]

/-- Additivity of the upper-shear automorphism on `𝓢'(EuclideanSpace ℝ ι, ℂ)`. -/
theorem upperChirpTempered_add (B₁ B₂ : Matrix ι ι ℝ) :
    upperChirpTempered (B₁ + B₂) = (upperChirpTempered B₁).trans (upperChirpTempered B₂) := by
  refine ContinuousLinearEquiv.ext <| funext fun u ↦ ?_
  simp only [ContinuousLinearEquiv.trans_apply, upperChirpTempered_apply,
    FourierTransform.fourierInv_fourier_eq, neg_add, chirpTempered_add]

/-- Compatibility of `upperChirpSchwartz` and `upperChirpLp` under `𝓢 ↪ L²`. -/
theorem toLp_upperChirpSchwartz (B : Matrix ι ι ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (upperChirpSchwartz B f).toLp 2 = upperChirpLp B (f.toLp 2) := by
  rw [upperChirpSchwartz_apply, upperChirpLp_apply, ← SchwartzMap.toLp_fourier_eq,
    toLp_chirpSchwartz, ← SchwartzMap.toLp_fourierInv_eq]

/-- Compatibility of `upperChirpSchwartz` and `upperChirpTempered` under `𝓢 ↪ 𝓢'`. -/
theorem toTemperedDistribution_upperChirpSchwartz (B : Matrix ι ι ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (upperChirpSchwartz B f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      upperChirpTempered B (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  rw [upperChirpSchwartz_apply, upperChirpTempered_apply,
    ← TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
    toTemperedDistribution_chirpSchwartz,
    ← TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq]

/-- Compatibility of `upperChirpLp` and `upperChirpTempered` under `L² ↪ 𝓢'`. -/
theorem toTemperedDistribution_upperChirpLp (B : Matrix ι ι ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ((upperChirpLp B f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
        𝓢'(EuclideanSpace ℝ ι, ℂ)) =
      upperChirpTempered B (f : 𝓢'(EuclideanSpace ℝ ι, ℂ)) := by
  rw [upperChirpLp_apply, upperChirpTempered_apply,
    ← MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
    toTemperedDistribution_chirpLp,
    ← MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq]

end UpperChirp

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- On any nontrivial Euclidean space `EuclideanSpace ℝ ι`, the identity-matrix quadratic chirp
`chirpSchwartz 1` is nontrivial (distinct from the identity automorphism). -/
theorem chirpSchwartz_one_ne_refl {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    chirpSchwartz (1 : Matrix ι ι ℝ) ≠ ContinuousLinearEquiv.refl ℂ _ := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let g : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (1 : ℂ)) (by norm_num)
  let t₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have hev : chirpSchwartz (1 : Matrix ι ι ℝ) g t₀ = g t₀ := by
    have hg : chirpSchwartz (1 : Matrix ι ι ℝ) g = g := by
      simpa using congrArg (fun e ↦ e g) h
    exact congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ t₀) hg
  have hq : quadraticChirpFun (1 : Matrix ι ι ℝ) t₀ = -1 := by
    rw [quadraticChirpFun_apply]
    have hsum : (∑ i : ι, ∑ j : ι, t₀ i * (1 : Matrix ι ι ℝ) i j * t₀ j : ℝ) = 1 := by
      simp [t₀, Pi.single_apply, Matrix.one_apply]
    rw [hsum, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
  rw [chirpSchwartz_apply, hq, neg_one_mul] at hev
  have hg_ne : g t₀ ≠ 0 := by
    simp [g]
  have htwo : (2 : ℂ) * g t₀ = 0 := by
    linear_combination -hev
  rcases mul_eq_zero.mp htwo with h2 | hg0
  · norm_num at h2
  · exact hg_ne hg0

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: `chirpSchwartz 1` is nontrivial
while `chirpSchwartz 0` is the identity automorphism. -/
theorem chirpSchwartz_fin_one_nonvacuity :
    chirpSchwartz (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ ContinuousLinearEquiv.refl ℂ _ ∧
      chirpSchwartz (0 : Matrix (Fin 1) (Fin 1) ℝ) = ContinuousLinearEquiv.refl ℂ _ :=
  ⟨chirpSchwartz_one_ne_refl, chirpSchwartz_zero⟩

end NonVacuity

end Metaplectic
