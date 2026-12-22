/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.WholeSpaceKorn
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Spaces of Functions of Bounded Deformation (`LD` and `BD`)

Let `E` be a finite-dimensional real inner product space, `Ω : Opens E` an open subset, and
`μ : Measure E` a measure on `E`. This module develops the linear-algebraic and distributional
foundations of Temam–Strang–Suquet spaces of functions of bounded deformation:

1. **Hilbert–Schmidt geometry and symmetric tensors**: the Hilbert–Schmidt inner product
   `TauCeti.hsInner`, Hilbert–Schmidt norm `TauCeti.hsNorm`, symmetric tensor product
   `TauCeti.symmTensorProd`, and deviatoric (trace-free symmetric) strain
   `TauCeti.traceFreeSymmPartOp`, built directly on `TauCeti.PDE.symmPartOp` and
   `TauCeti.PDE.hsNormSq`.
2. **Test-tensor divergence, weak symmetric gradients, and `LD(Ω)` / `LD₀(Ω)`**: the row-wise
   divergence `TauCeti.tensorDiv` of smooth compactly supported operator-valued test fields, the
   distributional symmetric gradient predicate `TauCeti.HasWeakSymmGradOn` (with almost-everywhere
   uniqueness and consistency with weak and classical Fréchet derivatives), the space
   `TauCeti.MemLD` with its graph seminorm `TauCeti.ldNorm`, and the compactly-supported closure
   predicate `TauCeti.MemLD0`.
3. **Total symmetric deformation and `BD(Ω)`**: the variational total symmetric deformation
   `TauCeti.totalDeformationOn`, the space `TauCeti.MemBD`, lower semicontinuity under strong
   `L¹(Ω)` convergence, and bridges from `HasWeakSymmGradOn`, `LD(Ω)`, and componentwise `BV(Ω)`.
4. **Planar non-vacuity and sharpness witnesses**: on the open unit ball in `ℝ²`, the rigid
   infinitesimal rotation has zero weak symmetric gradient and zero total deformation despite a
   nowhere-vanishing classical derivative, the identity dilation has strictly positive finite
   total deformation, and a nonzero constant on `ℝ²` fails `MemBD` and `MemLD`.

## Main declarations

* `TauCeti.hsInner`, `TauCeti.hsNorm`, `TauCeti.symmTensorProd`, `TauCeti.traceFreeSymmPartOp`.
* `TauCeti.tensorDiv`, `TauCeti.HasWeakSymmGradOn`, `TauCeti.HasWeakSymmGradOn.ae_eq`,
  `TauCeti.HasWeakFDerivOn.hasWeakSymmGradOn`, `TauCeti.hasWeakSymmGradOn_of_contDiffOn`.
* `TauCeti.MemLD`, `TauCeti.ldNorm`, `TauCeti.MemLD0`.
* `TauCeti.totalDeformationOn`, `TauCeti.totalDeformationOn_le_liminf_of_tendsto_L1`,
  `TauCeti.totalDeformationOn_le_of_tendsto_L1`,
  `TauCeti.HasWeakSymmGradOn.totalDeformationOn_le_setLIntegral`, `TauCeti.MemLD.memBD`,
  `TauCeti.totalDeformationOn_le_sum_totalVariationOn`, `TauCeti.memBD_of_forall_memBV`,
  `TauCeti.MemBD`.
* `TauCeti.planarRotationCLM`, `TauCeti.hasWeakSymmGradOn_planarRotationCLM`,
  `TauCeti.totalDeformationOn_planarRotationCLM_eq_zero`, `TauCeti.memBD_id_unitBall`,
  `TauCeti.totalDeformationOn_id_unitBall_pos`, `TauCeti.not_memBD_const_top`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Hilbert–Schmidt Geometry, Symmetric Tensor Product, and Deviatoric Strain -/

section HsInner

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The Hilbert–Schmidt (Frobenius) inner product of two continuous linear operators on a real
inner product space with respect to a finite orthonormal basis `b`. -/
def hsInner (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) : ℝ :=
  ∑ i : ι, ⟪A (b i), B (b i)⟫_ℝ

theorem hsInner_def (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    hsInner b A B = ∑ i : ι, ⟪A (b i), B (b i)⟫_ℝ := (rfl)

theorem hsInner_comm (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    hsInner b A B = hsInner b B A := Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

theorem hsInner_add_left (b : OrthonormalBasis ι ℝ E) (A₁ A₂ B : E →L[ℝ] E) :
    hsInner b (A₁ + A₂) B = hsInner b A₁ B + hsInner b A₂ B := by
  simp only [hsInner_def, add_apply, inner_add_left, Finset.sum_add_distrib]

theorem hsInner_add_right (b : OrthonormalBasis ι ℝ E) (A B₁ B₂ : E →L[ℝ] E) :
    hsInner b A (B₁ + B₂) = hsInner b A B₁ + hsInner b A B₂ := by
  simp only [hsInner_def, add_apply, inner_add_right, Finset.sum_add_distrib]

theorem hsInner_smul_left (b : OrthonormalBasis ι ℝ E) (c : ℝ) (A B : E →L[ℝ] E) :
    hsInner b (c • A) B = c * hsInner b A B := by
  simp only [hsInner_def, smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem hsInner_smul_right (b : OrthonormalBasis ι ℝ E) (c : ℝ) (A B : E →L[ℝ] E) :
    hsInner b A (c • B) = c * hsInner b A B := by
  simp only [hsInner_def, smul_apply, real_inner_smul_right, Finset.mul_sum]

@[simp]
theorem hsInner_zero_left (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E) :
    hsInner b 0 B = 0 := by simp [hsInner_def]

@[simp]
theorem hsInner_zero_right (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) :
    hsInner b A 0 = 0 := by simp [hsInner_def]

theorem hsInner_neg_left (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    hsInner b (-A) B = -hsInner b A B := by simpa using hsInner_smul_left b (-1) A B

theorem hsInner_neg_right (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    hsInner b A (-B) = -hsInner b A B := by simpa using hsInner_smul_right b (-1) A B

theorem hsInner_sub_left (b : OrthonormalBasis ι ℝ E) (A₁ A₂ B : E →L[ℝ] E) :
    hsInner b (A₁ - A₂) B = hsInner b A₁ B - hsInner b A₂ B := by
  rw [sub_eq_add_neg, hsInner_add_left, hsInner_neg_left, ← sub_eq_add_neg]

theorem hsInner_sub_right (b : OrthonormalBasis ι ℝ E) (A B₁ B₂ : E →L[ℝ] E) :
    hsInner b A (B₁ - B₂) = hsInner b A B₁ - hsInner b A B₂ := by
  rw [sub_eq_add_neg, hsInner_add_right, hsInner_neg_right, ← sub_eq_add_neg]

/-- Matrix-entry expansion of `hsInner` in an orthonormal basis `b`. -/
theorem hsInner_eq_sum_inner_mul_inner (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    hsInner b A B = ∑ i : ι, ∑ j : ι, ⟪A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ := by
  rw [hsInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_inner_mul_inner (A (b i)) (B (b i))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j) (B (b i))]

/-- `hsInner b A A` equals `TauCeti.PDE.hsNormSq b A`. -/
theorem hsInner_self_eq_hsNormSq (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) :
    hsInner b A A = TauCeti.PDE.hsNormSq b A := by
  rw [hsInner_eq_sum_inner_mul_inner, TauCeti.PDE.hsNormSq_eq_sum_inner_sq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem four_mul_hsInner (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    4 * hsInner b A B = TauCeti.PDE.hsNormSq b (A + B) - TauCeti.PDE.hsNormSq b (A - B) := by
  rw [← hsInner_self_eq_hsNormSq, ← hsInner_self_eq_hsNormSq, hsInner_add_left,
    hsInner_add_right, hsInner_add_right, hsInner_sub_left, hsInner_sub_right,
    hsInner_sub_right, hsInner_comm b B A]; ring

/-- Cauchy–Schwarz inequality for `hsInner` in terms of `TauCeti.PDE.hsNormSq`. -/
theorem abs_hsInner_le_sqrt_hsNormSq (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    |hsInner b A B| ≤ √(TauCeti.PDE.hsNormSq b A) * √(TauCeti.PDE.hsNormSq b B) := by
  have hnorm (T : E →L[ℝ] E) : ∑ i : ι, ‖T (b i)‖ ^ 2 = TauCeti.PDE.hsNormSq b T := by
    rw [← hsInner_self_eq_hsNormSq, hsInner_def]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
  have htri : |hsInner b A B| ≤ ∑ i : ι, ‖A (b i)‖ * ‖B (b i)‖ := by
    rw [hsInner_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (A (b i)) (B (b i)))
  have hsq : |hsInner b A B| ^ 2 ≤
      (√(TauCeti.PDE.hsNormSq b A) * √(TauCeti.PDE.hsNormSq b B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (TauCeti.PDE.hsNormSq_nonneg b A),
      Real.sq_sqrt (TauCeti.PDE.hsNormSq_nonneg b B), ← hnorm A, ← hnorm B]
    exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖A (b i)‖) (fun i ↦ ‖B (b i)‖))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end HsInner

section HsGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `hsInner` is independent of the choice of orthonormal basis. -/
theorem hsInner_eq_hsInner {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (A B : E →L[ℝ] E) :
    hsInner b₁ A B = hsInner b₂ A B := by
  have h1 := four_mul_hsInner b₁ A B
  have h2 := four_mul_hsInner b₂ A B
  rw [TauCeti.PDE.hsNormSq_eq_hsNormSq b₁ b₂ (A + B),
    TauCeti.PDE.hsNormSq_eq_hsNormSq b₁ b₂ (A - B)] at h1
  linarith

/-- `hsInner` is invariant under taking adjoints of both arguments. -/
theorem hsInner_adjoint_adjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A B : E →L[ℝ] E) :
    hsInner b (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) = hsInner b A B := by
  rw [hsInner_eq_sum_inner_mul_inner, hsInner_eq_sum_inner_mul_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm (b j), real_inner_comm (b j)]

/-- The symmetric part `TauCeti.PDE.symmPartOp A` is self-adjoint. -/
theorem adjoint_symmPartOp (A : E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (TauCeti.PDE.symmPartOp A) = TauCeti.PDE.symmPartOp A := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm _ u, TauCeti.PDE.inner_symmPartOp,
    TauCeti.PDE.inner_symmPartOp, real_inner_comm _ v, real_inner_comm (A v)]
  ring

/-- A self-adjoint operator equals its symmetric part. -/
theorem symmPartOp_of_adjoint_eq {A : E →L[ℝ] E} (hA : ContinuousLinearMap.adjoint A = A) :
    TauCeti.PDE.symmPartOp A = A := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [TauCeti.PDE.inner_symmPartOp, ← ContinuousLinearMap.adjoint_inner_left, hA]
  ring

/-- Pairing with a self-adjoint operator `B` projects `A` onto its symmetric part. -/
theorem hsInner_symmPartOp_of_adjoint_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) {B : E →L[ℝ] E} (hB : ContinuousLinearMap.adjoint B = B) :
    hsInner b (TauCeti.PDE.symmPartOp A) B = hsInner b A B := by
  rw [hsInner_eq_sum_inner_mul_inner, hsInner_eq_sum_inner_mul_inner]
  have h1 : ∑ i : ι, ∑ j : ι, ⟪TauCeti.PDE.symmPartOp A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ⟪A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ⟪b i, A (b j)⟫_ℝ * ⟪B (b i), b j⟫_ℝ := by
    have hpt (i j : ι) : ⟪TauCeti.PDE.symmPartOp A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ =
        (1 / 2 : ℝ) * (⟪A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ) +
        (1 / 2 : ℝ) * (⟪b i, A (b j)⟫_ℝ * ⟪B (b i), b j⟫_ℝ) := by
      rw [TauCeti.PDE.inner_symmPartOp]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ i : ι, ∑ j : ι, ⟪b i, A (b j)⟫_ℝ * ⟪B (b i), b j⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ⟪A (b i), b j⟫_ℝ * ⟪B (b i), b j⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hBij : ⟪B (b j), b i⟫_ℝ = ⟪B (b i), b j⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hB, real_inner_comm]
    rw [real_inner_comm (b j) (A (b i)), hBij]
  rw [h1, h2]; ring

/-- The Hilbert–Schmidt (Frobenius) norm of a continuous linear operator on a finite-dimensional
real inner product space. -/
def hsNorm (A : E →L[ℝ] E) : ℝ :=
  √(TauCeti.PDE.hsNormSq (stdOrthonormalBasis ℝ E) A)

theorem hsNorm_def (A : E →L[ℝ] E) :
    hsNorm A = √(TauCeti.PDE.hsNormSq (stdOrthonormalBasis ℝ E) A) := (rfl)

theorem hsNorm_nonneg (A : E →L[ℝ] E) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

@[simp]
theorem hsNorm_zero : hsNorm (0 : E →L[ℝ] E) = 0 := by simp [hsNorm_def]

/-- `hsNorm A` equals the square root of `TauCeti.PDE.hsNormSq b A` in any orthonormal basis `b`. -/
theorem hsNorm_eq_sqrt_hsNormSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) : hsNorm A = √(TauCeti.PDE.hsNormSq b A) := by
  rw [hsNorm_def, TauCeti.PDE.hsNormSq_eq_hsNormSq (stdOrthonormalBasis ℝ E) b A]

/-- Cauchy–Schwarz inequality for `hsInner` in terms of `hsNorm`. -/
theorem abs_hsInner_le_hsNorm_mul_hsNorm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A B : E →L[ℝ] E) : |hsInner b A B| ≤ hsNorm A * hsNorm B := by
  rw [hsNorm_eq_sqrt_hsNormSq b A, hsNorm_eq_sqrt_hsNormSq b B]
  exact abs_hsInner_le_sqrt_hsNormSq b A B

theorem hsNorm_neg (A : E →L[ℝ] E) : hsNorm (-A) = hsNorm A := by
  rw [hsNorm_def, hsNorm_def, ← hsInner_self_eq_hsNormSq, ← hsInner_self_eq_hsNormSq,
    hsInner_neg_left, hsInner_neg_right, neg_neg]

theorem hsNorm_smul (c : ℝ) (A : E →L[ℝ] E) : hsNorm (c • A) = |c| * hsNorm A := by
  rw [hsNorm_def, hsNorm_def, ← hsInner_self_eq_hsNormSq, hsInner_smul_left, hsInner_smul_right,
    hsInner_self_eq_hsNormSq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `hsNorm`. -/
theorem hsNorm_add_le (A B : E →L[ℝ] E) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  set b := stdOrthonormalBasis ℝ E
  have hsq : hsNorm (A + B) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    have hsq_eq (T : E →L[ℝ] E) : hsNorm T ^ 2 = TauCeti.PDE.hsNormSq b T :=
      Real.sq_sqrt (TauCeti.PDE.hsNormSq_nonneg b T)
    have hexp : TauCeti.PDE.hsNormSq b (A + B) =
        TauCeti.PDE.hsNormSq b A + 2 * hsInner b A B + TauCeti.PDE.hsNormSq b B := by
      rw [← hsInner_self_eq_hsNormSq, ← hsInner_self_eq_hsNormSq, ← hsInner_self_eq_hsNormSq,
        hsInner_add_left, hsInner_add_right, hsInner_add_right, hsInner_comm b B A]; ring
    have hcs := (le_abs_self (hsInner b A B)).trans (abs_hsInner_le_hsNorm_mul_hsNorm b A B)
    rw [hsq_eq (A + B), hexp, ← hsq_eq A, ← hsq_eq B]; nlinarith
  exact le_of_sq_le_sq hsq (add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B))

/-- Operator norm is bounded by the Hilbert–Schmidt norm. -/
theorem opNorm_le_hsNorm (A : E →L[ℝ] E) : ‖A‖ ≤ hsNorm A := by
  refine le_of_sq_le_sq ?_ (hsNorm_nonneg A)
  rw [hsNorm_def, Real.sq_sqrt (TauCeti.PDE.hsNormSq_nonneg _ A)]
  exact TauCeti.PDE.opNorm_sq_le_hsNormSq (stdOrthonormalBasis ℝ E) A

/-- Hilbert–Schmidt norm is bounded by `√(dim E)` times the operator norm. -/
theorem hsNorm_le_sqrt_finrank_mul_opNorm (A : E →L[ℝ] E) :
    hsNorm A ≤ √(Module.finrank ℝ E : ℝ) * ‖A‖ := by
  rw [hsNorm_def]
  have h := TauCeti.PDE.hsNormSq_le_card_mul_opNorm_sq (stdOrthonormalBasis ℝ E) A
  rw [Fintype.card_fin] at h
  calc √(TauCeti.PDE.hsNormSq (stdOrthonormalBasis ℝ E) A)
      ≤ √((Module.finrank ℝ E : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = √(Module.finrank ℝ E : ℝ) * ‖A‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)]

theorem continuous_hsNorm : Continuous (hsNorm (E := E)) :=
  Real.continuous_sqrt.comp (TauCeti.PDE.continuous_hsNormSq (stdOrthonormalBasis ℝ E))

/-- Taking the symmetric part does not increase the Hilbert–Schmidt norm. -/
theorem hsNorm_symmPartOp_le (A : E →L[ℝ] E) : hsNorm (TauCeti.PDE.symmPartOp A) ≤ hsNorm A :=
  Real.sqrt_le_sqrt (TauCeti.PDE.hsNormSq_symmPartOp_le (stdOrthonormalBasis ℝ E) A)

/-- The symmetric tensor product `a ⊙ b = ½ (a ⊗ b + b ⊗ a)` as a continuous linear operator on
`E`. -/
def symmTensorProd (a b : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • ((InnerProductSpace.toDual ℝ E b).smulRight a +
    (InnerProductSpace.toDual ℝ E a).smulRight b)

theorem symmTensorProd_def (a b : E) :
    symmTensorProd a b =
      (1 / 2 : ℝ) • ((InnerProductSpace.toDual ℝ E b).smulRight a +
        (InnerProductSpace.toDual ℝ E a).smulRight b) := (rfl)

@[simp, grind =]
theorem symmTensorProd_apply (a b v : E) :
    symmTensorProd a b v = (1 / 2 : ℝ) • (⟪b, v⟫_ℝ • a + ⟪a, v⟫_ℝ • b) := by
  simp [symmTensorProd_def, InnerProductSpace.toDual_apply_apply]

theorem symmTensorProd_comm (a b : E) : symmTensorProd a b = symmTensorProd b a := by
  ext v; simp only [symmTensorProd_apply, add_comm]

/-- Every symmetric tensor product `a ⊙ b` is self-adjoint. -/
theorem adjoint_symmTensorProd (a b : E) :
    ContinuousLinearMap.adjoint (symmTensorProd a b) = symmTensorProd a b := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [symmTensorProd_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, conj_trivial]
  rw [real_inner_comm v b, real_inner_comm v a, real_inner_comm a u, real_inner_comm b u]; ring

/-- Hilbert–Schmidt pairing of `A` with `a ⊙ b`: `⟨A, a ⊙ b⟩_HS = ½ (⟨A a, b⟩ + ⟨A b, a⟩)`. -/
theorem hsInner_symmTensorProd {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (a b : E) :
    hsInner e A (symmTensorProd a b) = (1 / 2 : ℝ) * (⟪A a, b⟫_ℝ + ⟪A b, a⟫_ℝ) := by
  rw [hsInner_def]
  have hterm (i : ι) : ⟪A (e i), symmTensorProd a b (e i)⟫_ℝ =
      (1 / 2 : ℝ) * (⟪b, e i⟫_ℝ * ⟪A (e i), a⟫_ℝ + ⟪a, e i⟫_ℝ * ⟪A (e i), b⟫_ℝ) := by
    simp only [symmTensorProd_apply, real_inner_smul_right, inner_add_right]
  have hsum (u v : E) : ∑ i : ι, ⟪u, e i⟫_ℝ * ⟪A (e i), v⟫_ℝ = ⟪A u, v⟫_ℝ := by
    conv_rhs => rw [← e.sum_repr' u]
    rw [map_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, real_inner_smul_left, real_inner_comm (e i)]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsum b a, hsum a b, add_comm]

/-- Squared Hilbert–Schmidt norm of `a ⊙ b`: `‖a ⊙ b‖_HS² = ½ (‖a‖² ‖b‖² + ⟨a, b⟩²)`. -/
theorem hsNormSq_symmTensorProd {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (a b : E) :
    TauCeti.PDE.hsNormSq e (symmTensorProd a b) =
      (1 / 2 : ℝ) * (‖a‖ ^ 2 * ‖b‖ ^ 2 + ⟪a, b⟫_ℝ ^ 2) := by
  rw [← hsInner_self_eq_hsNormSq, hsInner_symmTensorProd]
  simp only [symmTensorProd_apply, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

/-- The trace-free symmetric (deviatoric) part `ε^D(A) = symmPartOp A - (tr A / dim E) I`. -/
def traceFreeSymmPartOp (A : E →L[ℝ] E) : E →L[ℝ] E :=
  TauCeti.PDE.symmPartOp A -
    (LinearMap.trace ℝ E A.toLinearMap / (Module.finrank ℝ E : ℝ)) •
      ContinuousLinearMap.id ℝ E

theorem traceFreeSymmPartOp_def (A : E →L[ℝ] E) :
    traceFreeSymmPartOp A =
      TauCeti.PDE.symmPartOp A -
        (LinearMap.trace ℝ E A.toLinearMap / (Module.finrank ℝ E : ℝ)) •
          ContinuousLinearMap.id ℝ E := (rfl)

@[simp]
theorem traceFreeSymmPartOp_zero : traceFreeSymmPartOp (0 : E →L[ℝ] E) = 0 := by
  simp [traceFreeSymmPartOp_def]

theorem traceFreeSymmPartOp_add (A B : E →L[ℝ] E) :
    traceFreeSymmPartOp (A + B) = traceFreeSymmPartOp A + traceFreeSymmPartOp B := by
  simp only [traceFreeSymmPartOp_def, TauCeti.PDE.symmPartOp_add,
    ContinuousLinearMap.toLinearMap_add, map_add, add_div, add_smul]
  abel

theorem traceFreeSymmPartOp_smul (c : ℝ) (A : E →L[ℝ] E) :
    traceFreeSymmPartOp (c • A) = c • traceFreeSymmPartOp A := by
  simp only [traceFreeSymmPartOp_def, TauCeti.PDE.symmPartOp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mul_div_assoc, smul_sub,
    smul_smul]

/-- `traceFreeSymmPartOp A` is self-adjoint. -/
theorem adjoint_traceFreeSymmPartOp (A : E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (traceFreeSymmPartOp A) = traceFreeSymmPartOp A := by
  simp only [traceFreeSymmPartOp_def, map_sub, map_smul, adjoint_symmPartOp,
    ContinuousLinearMap.adjoint_id]

/-- The trace of `traceFreeSymmPartOp A` vanishes whenever `0 < dim E`. -/
theorem trace_traceFreeSymmPartOp (hdim : 0 < Module.finrank ℝ E) (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E (traceFreeSymmPartOp A).toLinearMap = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have htr_symm : LinearMap.trace ℝ E (TauCeti.PDE.symmPartOp A).toLinearMap =
      LinearMap.trace ℝ E A.toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪b i, TauCeti.PDE.symmPartOp A (b i)⟫_ℝ = ⟪b i, A (b i)⟫_ℝ
    rw [real_inner_comm _ (b i), TauCeti.PDE.inner_symmPartOp, real_inner_comm (b i)]
    ring
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [traceFreeSymmPartOp_def, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_smul, smul_eq_mul, htr_symm]
  have hid : LinearMap.trace ℝ E (ContinuousLinearMap.id ℝ E).toLinearMap =
      (Module.finrank ℝ E : ℝ) := by simp
  rw [hid, div_mul_cancel₀ _ hdim_ne, sub_self]

end HsGeometry

/-! ### Section 2: Test-Tensor Divergence, Weak Symmetric Gradients, `LD(Ω)`, and `LD₀(Ω)` -/

section TensorDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω Ω' : Opens E}

/-- The vector-valued divergence `div Φ (x) = ∑ i, (DΦ(x) eᵢ) eᵢ` of a smooth compactly supported
operator-valued test field `Φ ∈ 𝓓(Ω, E →L[ℝ] E)`. -/
def tensorDiv (Φ : 𝓓(Ω, E →L[ℝ] E)) (x : E) : E :=
  ∑ i, fderiv ℝ (Φ : E → E →L[ℝ] E) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

theorem tensorDiv_def (Φ : 𝓓(Ω, E →L[ℝ] E)) (x : E) :
    tensorDiv Φ x =
      ∑ i, fderiv ℝ (Φ : E → E →L[ℝ] E) x (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) := (rfl)

private def tensorDivAdjComp (w : E) (Φ : 𝓓(Ω, E →L[ℝ] E)) : 𝓓(Ω, E) :=
  TestFunction.postcompCLM
    ((ContinuousLinearMap.apply ℝ E w).comp
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap) Φ

private theorem inner_sum_fderiv_eq_divergenceCLM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Φ : 𝓓(Ω, E →L[ℝ] E)) (w x : E) :
    ⟪w, ∑ i : ι, fderiv ℝ (Φ : E → E →L[ℝ] E) x (b i) (b i)⟫_ℝ =
      TestFunction.divergenceCLM (tensorDivAdjComp w Φ) x := by
  let L : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E w).comp
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoe : (tensorDivAdjComp w Φ : E → E) = fun y ↦ L (Φ y) := by
    ext y; simp [tensorDivAdjComp, L]
  have hfderiv : fderiv ℝ (tensorDivAdjComp w Φ : E → E) x =
      L.comp (fderiv ℝ (Φ : E → E →L[ℝ] E) x) := by
    rw [hcoe]
    exact (L.hasFDerivAt.comp x (Φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [TestFunction.divergenceCLM_apply, hfderiv, LinearMap.trace_eq_sum_inner _ b, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪w, fderiv ℝ (Φ : E → E →L[ℝ] E) x (b i) (b i)⟫_ℝ =
    ⟪b i, ContinuousLinearMap.adjoint (fderiv ℝ (Φ : E → E →L[ℝ] E) x (b i)) w⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private theorem inner_tensorDiv_eq_divergenceCLM (Φ : 𝓓(Ω, E →L[ℝ] E)) (w x : E) :
    ⟪w, tensorDiv Φ x⟫_ℝ = TestFunction.divergenceCLM (tensorDivAdjComp w Φ) x :=
  inner_sum_fderiv_eq_divergenceCLM (stdOrthonormalBasis ℝ E) Φ w x

/-- `tensorDiv Φ x` is independent of the choice of orthonormal basis. -/
theorem tensorDiv_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (Φ : 𝓓(Ω, E →L[ℝ] E)) (x : E) :
    tensorDiv Φ x = ∑ i : ι, fderiv ℝ (Φ : E → E →L[ℝ] E) x (b i) (b i) := by
  apply ext_inner_left ℝ; intro w
  rw [inner_tensorDiv_eq_divergenceCLM, inner_sum_fderiv_eq_divergenceCLM b]

@[simp]
theorem tensorDiv_zero (x : E) : tensorDiv (0 : 𝓓(Ω, E →L[ℝ] E)) x = 0 := by simp [tensorDiv_def]

@[simp]
theorem tensorDiv_neg (Φ : 𝓓(Ω, E →L[ℝ] E)) (x : E) : tensorDiv (-Φ) x = -tensorDiv Φ x := by
  simp only [tensorDiv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : ((-Φ : 𝓓(Ω, E →L[ℝ] E)) : E → E →L[ℝ] E) = fun y ↦ -(Φ y) := rfl
  rw [hcoe, fderiv_fun_neg]; simp

@[simp]
theorem tensorDiv_add (Φ Ψ : 𝓓(Ω, E →L[ℝ] E)) (x : E) :
    tensorDiv (Φ + Ψ) x = tensorDiv Φ x + tensorDiv Ψ x := by
  simp only [tensorDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : ((Φ + Ψ : 𝓓(Ω, E →L[ℝ] E)) : E → E →L[ℝ] E) = fun y ↦ Φ y + Ψ y := rfl
  rw [hcoe, fderiv_fun_add (Φ.contDiff.differentiable (by simp) x)
    (Ψ.contDiff.differentiable (by simp) x)]; simp

@[simp]
theorem tensorDiv_smul (c : ℝ) (Φ : 𝓓(Ω, E →L[ℝ] E)) (x : E) :
    tensorDiv (c • Φ) x = c • tensorDiv Φ x := by
  simp only [tensorDiv_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : ((c • Φ : 𝓓(Ω, E →L[ℝ] E)) : E → E →L[ℝ] E) = c • (Φ : E → E →L[ℝ] E) := rfl
  rw [hcoe, ((Φ.contDiff.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv]; simp

/-- `tensorDiv Φ` is continuous on `E`. -/
theorem continuous_tensorDiv (Φ : 𝓓(Ω, E →L[ℝ] E)) : Continuous (tensorDiv Φ) := by
  have hfd : Continuous (fderiv ℝ (Φ : E → E →L[ℝ] E)) := Φ.contDiff.continuous_fderiv (by simp)
  unfold tensorDiv
  fun_prop

/-- The support of `tensorDiv Φ` is contained in the support of `Φ`. -/
theorem tsupport_tensorDiv_subset (Φ : 𝓓(Ω, E →L[ℝ] E)) :
    tsupport (tensorDiv Φ) ⊆ tsupport (Φ : E → E →L[ℝ] E) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  apply hx
  rw [tensorDiv_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [fderiv_of_notMem_tsupport ℝ hnot]; simp

/-- `tensorDiv Φ` has compact support. -/
theorem hasCompactSupport_tensorDiv (Φ : 𝓓(Ω, E →L[ℝ] E)) : HasCompactSupport (tensorDiv Φ) :=
  Φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_tensorDiv_subset Φ)

@[simp]
theorem tensorDiv_monoCLM (h : Ω' ≤ Ω) (Φ : 𝓓(Ω', E →L[ℝ] E)) (x : E) :
    tensorDiv (TestFunction.monoCLM ℝ Φ : 𝓓(Ω, E →L[ℝ] E)) x = tensorDiv Φ x := by
  have hcoe : ((TestFunction.monoCLM ℝ Φ : 𝓓(Ω, E →L[ℝ] E)) : E → E →L[ℝ] E) = Φ := by
    ext y; simp [TestFunction.monoCLM_apply, h]
  simp [tensorDiv_def, hcoe]

private theorem inner_tensorDiv_eq_sum_divergenceCLM (Φ : 𝓓(Ω, E →L[ℝ] E)) (u : E → E) (x : E) :
    ⟪u x, tensorDiv Φ x⟫_ℝ =
      ∑ i, TestFunction.divergenceCLM (tensorDivAdjComp (stdOrthonormalBasis ℝ E i) Φ) x *
        ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ E
  rw [← b.sum_inner_mul_inner (u x) (tensorDiv Φ x)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_tensorDiv_eq_divergenceCLM, mul_comm]

private theorem integrable_inner_tensorDiv [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {u : E → E} (hu : LocallyIntegrableOn u Ω μ) (Φ : 𝓓(Ω, E →L[ℝ] E)) :
    Integrable (fun x ↦ ⟪u x, tensorDiv Φ x⟫_ℝ) μ := by
  have hfun : (fun x ↦ ⟪u x, tensorDiv Φ x⟫_ℝ) =
      fun x ↦ ∑ i, TestFunction.divergenceCLM (tensorDivAdjComp (stdOrthonormalBasis ℝ E i) Φ) x *
        ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ := funext (inner_tensorDiv_eq_sum_divergenceCLM Φ u)
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hcomp : LocallyIntegrableOn (fun x ↦ ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ) Ω μ := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ (stdOrthonormalBasis ℝ E i)).locallyIntegrableOn_comp hu
  simpa only [smul_eq_mul] using
    TestFunction.integrable_smul
      (TestFunction.divergenceCLM (tensorDivAdjComp (stdOrthonormalBasis ℝ E i) Φ)) hcomp

private theorem integrable_hsInner [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {G : E → E →L[ℝ] E} (hG : LocallyIntegrableOn G Ω μ)
    (Φ : 𝓓(Ω, E →L[ℝ] E)) :
    Integrable (fun x ↦ hsInner (stdOrthonormalBasis ℝ E) (G x) (Φ x)) μ := by
  set b := stdOrthonormalBasis ℝ E
  have hfun : (fun x ↦ hsInner b (G x) (Φ x)) =
      fun x ↦ ∑ i, ∑ j, ⟪Φ x (b i), b j⟫_ℝ * ⟪G x (b i), b j⟫_ℝ := by
    funext x; rw [hsInner_eq_sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ E (b i))
  have hGij : LocallyIntegrableOn (fun x ↦ ⟪G x (b i), b j⟫_ℝ) Ω μ := by
    simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.apply_apply, real_inner_comm] using L.locallyIntegrableOn_comp hG
  have hΦij : (TestFunction.postcompCLM L Φ : E → ℝ) = fun x ↦ ⟪Φ x (b i), b j⟫_ℝ := by
    ext x; simp [L, real_inner_comm]
  simpa only [hΦij, smul_eq_mul] using
    TestFunction.integrable_smul (TestFunction.postcompCLM L Φ) hGij

private theorem integral_inner_tensorDiv_congr_ae [MeasurableSpace E] {μ : Measure E}
    {u v : E → E} (h : u =ᵐ[μ.restrict Ω] v) (Φ : 𝓓(Ω, E →L[ℝ] E)) :
    ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ = ∫ x, ⟪v x, tensorDiv Φ x⟫_ℝ ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict h] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
      hxΩ (Φ.tsupport_subset (tsupport_tensorDiv_subset Φ hmem))]

private theorem integral_hsInner_congr_ae [MeasurableSpace E] {μ : Measure E}
    {G₁ G₂ : E → E →L[ℝ] E} (h : G₁ =ᵐ[μ.restrict Ω] G₂) (Φ : 𝓓(Ω, E →L[ℝ] E)) :
    ∫ x, hsInner (stdOrthonormalBasis ℝ E) (G₁ x) (Φ x) ∂μ =
      ∫ x, hsInner (stdOrthonormalBasis ℝ E) (G₂ x) (Φ x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict h] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (Φ.tsupport_subset hmem)]

private theorem integrableOn_hsNorm_of_integrableOn [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {G : E → E →L[ℝ] E} (hG : IntegrableOn G s μ) :
    IntegrableOn (fun x ↦ hsNorm (G x)) s μ :=
  (hG.norm.const_mul √(Module.finrank ℝ E : ℝ)).mono'
    (continuous_hsNorm.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsNorm_nonneg _)]
      exact hsNorm_le_sqrt_finrank_mul_opNorm (G x))

private theorem integrableOn_symmPartOp_of_integrableOn [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {U : E → E →L[ℝ] E} (hU : IntegrableOn U s μ) :
    IntegrableOn (fun x ↦ TauCeti.PDE.symmPartOp (U x)) s μ :=
  (hU.norm.const_mul √(Module.finrank ℝ E : ℝ)).mono'
    (TauCeti.PDE.continuous_symmPartOp.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦
      (opNorm_le_hsNorm _).trans
        ((hsNorm_symmPartOp_le _).trans (hsNorm_le_sqrt_finrank_mul_opNorm _)))

end TensorDiv

section WeakSymmGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E}

/-- `HasWeakSymmGradOn μ Ω u G` states that `G : E → E →L[ℝ] E` is a **weak symmetric gradient**
(distributional strain `ε(u)`) of `u : E → E` on `Ω` relative to `μ`: both `u` and `G` are locally
integrable on `Ω`, `G` is symmetric almost everywhere on `Ω`, and
`∫ ⟨u, div Φ⟩ ∂μ = -∫ ⟨G, Φ⟩_HS ∂μ` for every symmetric test tensor field `Φ ∈ 𝓓(Ω, E →L[ℝ] E)`. -/
def HasWeakSymmGradOn (μ : Measure E) (Ω : Opens E) (u : E → E) (G : E → E →L[ℝ] E) : Prop :=
  LocallyIntegrableOn u Ω μ ∧
    LocallyIntegrableOn G Ω μ ∧
    (∀ᵐ x ∂μ.restrict Ω, ContinuousLinearMap.adjoint (G x) = G x) ∧
    ∀ Φ : 𝓓(Ω, E →L[ℝ] E), (∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) →
      ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ =
        -∫ x, hsInner (stdOrthonormalBasis ℝ E) (G x) (Φ x) ∂μ

theorem hasWeakSymmGradOn_def {u : E → E} {G : E → E →L[ℝ] E} :
    HasWeakSymmGradOn μ Ω u G =
      (LocallyIntegrableOn u Ω μ ∧
        LocallyIntegrableOn G Ω μ ∧
        (∀ᵐ x ∂μ.restrict Ω, ContinuousLinearMap.adjoint (G x) = G x) ∧
        ∀ Φ : 𝓓(Ω, E →L[ℝ] E), (∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) →
          ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ =
            -∫ x, hsInner (stdOrthonormalBasis ℝ E) (G x) (Φ x) ∂μ) := (rfl)

@[simp, grind =]
theorem hasWeakSymmGradOn_iff {u : E → E} {G : E → E →L[ℝ] E} :
    HasWeakSymmGradOn μ Ω u G ↔
      LocallyIntegrableOn u Ω μ ∧
        LocallyIntegrableOn G Ω μ ∧
        (∀ᵐ x ∂μ.restrict Ω, ContinuousLinearMap.adjoint (G x) = G x) ∧
        ∀ Φ : 𝓓(Ω, E →L[ℝ] E), (∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) →
          ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ =
            -∫ x, hsInner (stdOrthonormalBasis ℝ E) (G x) (Φ x) ∂μ := (Iff.rfl)

theorem HasWeakSymmGradOn.locallyIntegrableOn {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) : LocallyIntegrableOn u Ω μ := h.1

theorem HasWeakSymmGradOn.locallyIntegrableOn_grad {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) : LocallyIntegrableOn G Ω μ := h.2.1

theorem HasWeakSymmGradOn.ae_symmetric {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) :
    ∀ᵐ x ∂μ.restrict Ω, ContinuousLinearMap.adjoint (G x) = G x := h.2.2.1

theorem HasWeakSymmGradOn.zero : HasWeakSymmGradOn μ Ω 0 0 :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero,
    Eventually.of_forall fun _ ↦ map_zero _, fun _ _ ↦ by simp⟩

theorem HasWeakSymmGradOn.neg {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) : HasWeakSymmGradOn μ Ω (-u) (-G) := by
  refine ⟨h.1.neg, h.2.1.neg, h.2.2.1.mono fun x hx ↦ by simp [hx], fun Φ hΦ ↦ ?_⟩
  simp only [Pi.neg_apply, inner_neg_left, integral_neg, hsInner_neg_left, h.2.2.2 Φ hΦ]

theorem HasWeakSymmGradOn.add [OpensMeasurableSpace E] {u₁ u₂ : E → E}
    {G₁ G₂ : E → E →L[ℝ] E} (h₁ : HasWeakSymmGradOn μ Ω u₁ G₁)
    (h₂ : HasWeakSymmGradOn μ Ω u₂ G₂) : HasWeakSymmGradOn μ Ω (u₁ + u₂) (G₁ + G₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_, fun Φ hΦ ↦ ?_⟩
  · filter_upwards [h₁.2.2.1, h₂.2.2.1] with x hx₁ hx₂; simp [hx₁, hx₂]
  · have hl : ∫ x, ⟪(u₁ + u₂) x, tensorDiv Φ x⟫_ℝ ∂μ =
        ∫ x, ⟪u₁ x, tensorDiv Φ x⟫_ℝ ∂μ + ∫ x, ⟪u₂ x, tensorDiv Φ x⟫_ℝ ∂μ := by
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add (integrable_inner_tensorDiv h₁.1 Φ) (integrable_inner_tensorDiv h₂.1 Φ)
    have hr : ∫ x, hsInner (stdOrthonormalBasis ℝ E) ((G₁ + G₂) x) (Φ x) ∂μ =
        ∫ x, hsInner (stdOrthonormalBasis ℝ E) (G₁ x) (Φ x) ∂μ +
          ∫ x, hsInner (stdOrthonormalBasis ℝ E) (G₂ x) (Φ x) ∂μ := by
      simp only [Pi.add_apply, hsInner_add_left]
      exact integral_add (integrable_hsInner h₁.2.1 Φ) (integrable_hsInner h₂.2.1 Φ)
    rw [hl, hr, h₁.2.2.2 Φ hΦ, h₂.2.2.2 Φ hΦ, neg_add]

theorem HasWeakSymmGradOn.sub [OpensMeasurableSpace E] {u₁ u₂ : E → E}
    {G₁ G₂ : E → E →L[ℝ] E} (h₁ : HasWeakSymmGradOn μ Ω u₁ G₁)
    (h₂ : HasWeakSymmGradOn μ Ω u₂ G₂) : HasWeakSymmGradOn μ Ω (u₁ - u₂) (G₁ - G₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasWeakSymmGradOn.smul {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) (c : ℝ) : HasWeakSymmGradOn μ Ω (c • u) (c • G) := by
  refine ⟨h.1.smul c, h.2.1.smul c, h.2.2.1.mono fun x hx ↦ by simp [hx], fun Φ hΦ ↦ ?_⟩
  simp only [Pi.smul_apply, real_inner_smul_left, hsInner_smul_left, integral_const_mul,
    h.2.2.2 Φ hΦ, mul_neg]

theorem HasWeakSymmGradOn.congr_ae {u v : E → E} {G₁ G₂ : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G₁) (huv : u =ᵐ[μ.restrict Ω] v)
    (hG : G₁ =ᵐ[μ.restrict Ω] G₂) : HasWeakSymmGradOn μ Ω v G₂ := by
  refine ⟨h.1.congr huv, h.2.1.congr hG, ?_, fun Φ hΦ ↦ ?_⟩
  · filter_upwards [h.2.2.1, hG] with x hx hEq; rw [← hEq, hx]
  · rw [← integral_inner_tensorDiv_congr_ae huv Φ, ← integral_hsInner_congr_ae hG Φ]
    exact h.2.2.2 Φ hΦ

theorem HasWeakSymmGradOn.mono {u : E → E} {G : E → E →L[ℝ] E}
    (h : HasWeakSymmGradOn μ Ω u G) (hΩ : Ω' ≤ Ω) : HasWeakSymmGradOn μ Ω' u G := by
  refine ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, ae_restrict_of_ae_restrict_of_subset hΩ h.2.2.1,
    fun Φ hΦ ↦ ?_⟩
  let Φ' : 𝓓(Ω, E →L[ℝ] E) := TestFunction.monoCLM ℝ Φ
  have h1 : ∀ x, tensorDiv Φ' x = tensorDiv Φ x := tensorDiv_monoCLM hΩ Φ
  have h2 : ∀ x, Φ' x = Φ x := fun x ↦ by simp [Φ', TestFunction.monoCLM_apply, hΩ]
  simpa only [h1, h2] using h.2.2.2 Φ' fun x ↦ by rw [h2]; exact hΦ x

/-- **Almost-everywhere uniqueness of weak symmetric gradients.** Two weak symmetric gradients of
the same function on `Ω` agree almost everywhere on `Ω`. -/
theorem HasWeakSymmGradOn.ae_eq [BorelSpace E] {u : E → E} {G₁ G₂ : E → E →L[ℝ] E}
    (h₁ : HasWeakSymmGradOn μ Ω u G₁) (h₂ : HasWeakSymmGradOn μ Ω u G₂) :
    G₁ =ᵐ[μ.restrict Ω] G₂ := by
  set b := stdOrthonormalBasis ℝ E
  let D : E → E →L[ℝ] E := G₁ - G₂
  have hD_symm : ∀ᵐ x ∂μ.restrict Ω, ContinuousLinearMap.adjoint (D x) = D x := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with x hx₁ hx₂; simp [D, hx₁, hx₂]
  have hD_zero : ∀ Φ : 𝓓(Ω, E →L[ℝ] E), (∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) →
      ∫ x, hsInner b (D x) (Φ x) ∂μ = 0 := fun Φ hΦ ↦ by
    have hEq := neg_injective ((h₁.2.2.2 Φ hΦ).symm.trans (h₂.2.2.2 Φ hΦ))
    simp only [D, Pi.sub_apply, hsInner_sub_left]
    rw [integral_sub (integrable_hsInner h₁.2.1 Φ) (integrable_hsInner h₂.2.1 Φ), hEq, sub_self]
  have hentry : ∀ i j,
      (fun x ↦ hsInner b (D x) (symmTensorProd (b i) (b j))) =ᵐ[μ.restrict Ω] 0 := by
    intro i j
    let S := symmTensorProd (b i) (b j)
    let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • ((innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ E (b i)) +
        (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j)))
    have hf_loc : LocallyIntegrableOn (fun x ↦ hsInner b (D x) S) Ω μ := by
      have hf_eq : (fun x ↦ hsInner b (D x) S) = fun x ↦ L (D x) := by
        funext x; rw [hsInner_symmTensorProd]; simp [L, real_inner_comm]; ring
      rw [hf_eq]; exact L.locallyIntegrableOn_comp (h₁.2.1.sub h₂.2.1)
    have hint : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set E) → ∫ x, φ x • hsInner b (D x) S ∂μ = 0 := by
      intro φ hφ hφc hφs
      let Φ : 𝓓(Ω, E →L[ℝ] E) :=
        TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ S) ⟨φ, hφ, hφc, hφs⟩
      have hΦx : ∀ x, Φ x = φ x • S := fun x ↦ by simp [Φ]
      simpa only [hΦx, hsInner_smul_right, smul_eq_mul] using
        hD_zero Φ fun x ↦ by rw [hΦx, map_smul, adjoint_symmTensorProd]
    have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc hint
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxΩ using hx hxΩ
  have hall : ∀ᵐ x ∂μ.restrict Ω,
      ∀ i j, hsInner b (D x) (symmTensorProd (b i) (b j)) = 0 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact fun j ↦ hentry i j
  filter_upwards [hD_symm, hall] with x hxs hxe
  refine sub_eq_zero.mp (ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_))
  apply ext_inner_right ℝ; intro v
  rw [← b.sum_repr' v, inner_sum]
  simp only [ContinuousLinearMap.coe_coe, zero_apply, inner_zero_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hsym : ⟪D x (b i), b j⟫_ℝ = ⟪D x (b j), b i⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hxs, real_inner_comm]
  have h0 := hxe i j; rw [hsInner_symmTensorProd, hsym] at h0
  have hzero_ij : ⟪D x (b i), b j⟫_ℝ = 0 := by linarith
  rw [OrthonormalBasis.coe_toBasis, real_inner_smul_right]
  change ⟪b j, v⟫_ℝ * ⟪D x (b i), b j⟫_ℝ = 0
  rw [hzero_ij, mul_zero]

/-- **Consistency with weak Fréchet derivatives.** If `U` is a weak Fréchet derivative of `u` on
`Ω`, then `x ↦ symmPartOp (U x)` is a weak symmetric gradient of `u` on `Ω`. -/
theorem HasWeakFDerivOn.hasWeakSymmGradOn [OpensMeasurableSpace E] {u : E → E}
    {U : E → E →L[ℝ] E} (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakSymmGradOn μ Ω u (fun x ↦ TauCeti.PDE.symmPartOp (U x)) := by
  set b := stdOrthonormalBasis ℝ E
  have hsymm_loc : LocallyIntegrableOn (fun x ↦ TauCeti.PDE.symmPartOp (U x)) Ω μ := by
    intro x hx
    obtain ⟨t, ht, hint⟩ := h.locallyIntegrableOn_deriv x hx
    exact ⟨t, ht, integrableOn_symmPartOp_of_integrableOn hint⟩
  refine ⟨h.locallyIntegrableOn, hsymm_loc,
    Eventually.of_forall fun x ↦ adjoint_symmPartOp (U x), fun Φ hΦ ↦ ?_⟩
  have hcomp (i) : HasWeakFDerivOn μ Ω (fun x ↦ ⟪u x, b i⟫_ℝ)
      (fun x ↦ (innerSL ℝ (b i)).comp (U x)) := by
    simpa only [innerSL_apply_apply, real_inner_comm (b i)] using h.clm_comp (innerSL ℝ (b i))
  have hint1 (i) : Integrable
      (fun x ↦ TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ) x * ⟪u x, b i⟫_ℝ) μ := by
    simpa only [smul_eq_mul] using TestFunction.integrable_smul
      (TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ)) (hcomp i).locallyIntegrableOn
  have hint2 (i) : Integrable (fun x ↦ ⟪b i, U x ((Φ x).adjoint (b i))⟫_ℝ) μ := by
    have hbi := (hcomp i).locallyIntegrableOn_deriv
    have hsum : (fun x ↦ ⟪b i, U x ((Φ x).adjoint (b i))⟫_ℝ) =
        fun x ↦ ∑ j, ⟪(tensorDivAdjComp (b i) Φ) x, b j⟫_ℝ *
          ((innerSL ℝ (b i)).comp (U x)) (b j) := by
      funext x
      have hv : (tensorDivAdjComp (b i) Φ) x = (Φ x).adjoint (b i) := by simp [tensorDivAdjComp]
      rw [← hv]; conv_lhs => rw [← b.sum_repr' ((tensorDivAdjComp (b i) Φ) x)]
      rw [map_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, real_inner_smul_right, real_inner_comm (b j)]; simp
    rw [hsum]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hloc_j : LocallyIntegrableOn (fun x ↦ ((innerSL ℝ (b i)).comp (U x)) (b j)) Ω μ := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (b j)).locallyIntegrableOn_comp hbi
    have htest_j : (TestFunction.postcompCLM (innerSL ℝ (b j))
        (tensorDivAdjComp (b i) Φ) : E → ℝ) = fun x ↦ ⟪(tensorDivAdjComp (b i) Φ) x, b j⟫_ℝ := by
      ext x; simp [real_inner_comm]
    simpa only [htest_j, smul_eq_mul] using TestFunction.integrable_smul
      (TestFunction.postcompCLM (innerSL ℝ (b j)) (tensorDivAdjComp (b i) Φ)) hloc_j
  calc ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ
      = ∫ x, ∑ i, TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ) x * ⟪u x, b i⟫_ℝ ∂μ := by
          congr 1 with x; exact inner_tensorDiv_eq_sum_divergenceCLM Φ u x
    _ = ∑ i, ∫ x, TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ) x * ⟪u x, b i⟫_ℝ ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦ hint1 i
    _ = ∑ i, -∫ x, ⟪b i, U x ((Φ x).adjoint (b i))⟫_ℝ ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            simpa [smul_eq_mul, tensorDivAdjComp] using
              (hcomp i).integral_divergenceCLM_smul_eq_neg_integral (tensorDivAdjComp (b i) Φ)
    _ = -∫ x, ∑ i, ⟪b i, U x ((Φ x).adjoint (b i))⟫_ℝ ∂μ := by
          rw [Finset.sum_neg_distrib, integral_finsetSum Finset.univ fun i _ ↦ hint2 i]
    _ = -∫ x, hsInner b (TauCeti.PDE.symmPartOp (U x)) (Φ x) ∂μ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
          rw [hsInner_symmPartOp_of_adjoint_eq b (U x) (hΦ x),
            ← hsInner_adjoint_adjoint b (U x) (Φ x), hsInner_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.adjoint_inner_left]

/-- **Consistency with classical `C¹` derivatives.** Against an additive Haar measure, every `C¹`
vector field on `Ω` has weak symmetric gradient `x ↦ symmPartOp (fderiv ℝ u x)`. -/
theorem hasWeakSymmGradOn_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    {u : E → E} (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakSymmGradOn μ Ω u (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ u x)) :=
  (hasWeakFDerivOn_of_differentiableOn
    ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
      Ω.isOpen.measurableSet)
    fun _ hx ↦ (hu.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasWeakSymmGradOn

/-! ### `LD(Ω)` and `LD₀(Ω)` -/

/-- `MemLD μ Ω u` means that `u` belongs to the Temam–Strang space `LD(Ω)` of integrable vector
fields whose distributional symmetric gradient is represented by an `L¹(Ω)` symmetric operator
field. -/
def MemLD (μ : Measure E) (Ω : Opens E) (u : E → E) : Prop :=
  IntegrableOn u Ω μ ∧ ∃ G : E → E →L[ℝ] E, IntegrableOn G Ω μ ∧ HasWeakSymmGradOn μ Ω u G

theorem memLD_def {u : E → E} :
    MemLD μ Ω u =
      (IntegrableOn u Ω μ ∧
        ∃ G : E → E →L[ℝ] E, IntegrableOn G Ω μ ∧ HasWeakSymmGradOn μ Ω u G) := (rfl)

@[simp, grind =]
theorem memLD_iff {u : E → E} :
    MemLD μ Ω u ↔
      IntegrableOn u Ω μ ∧
        ∃ G : E → E →L[ℝ] E, IntegrableOn G Ω μ ∧ HasWeakSymmGradOn μ Ω u G := (Iff.rfl)

theorem MemLD.integrableOn {u : E → E} (hu : MemLD μ Ω u) : IntegrableOn u Ω μ := hu.1

theorem MemLD.zero : MemLD μ Ω 0 :=
  ⟨integrableOn_zero, 0, integrableOn_zero, HasWeakSymmGradOn.zero⟩

theorem MemLD.neg {u : E → E} (hu : MemLD μ Ω u) : MemLD μ Ω (-u) :=
  let ⟨hu_int, G, hG_int, hG⟩ := hu; ⟨hu_int.neg, -G, hG_int.neg, hG.neg⟩

theorem MemLD.add [OpensMeasurableSpace E] {u v : E → E} (hu : MemLD μ Ω u) (hv : MemLD μ Ω v) :
    MemLD μ Ω (u + v) :=
  let ⟨hu_int, G₁, hG₁_int, hG₁⟩ := hu
  let ⟨hv_int, G₂, hG₂_int, hG₂⟩ := hv
  ⟨hu_int.add hv_int, G₁ + G₂, hG₁_int.add hG₂_int, hG₁.add hG₂⟩

theorem MemLD.sub [OpensMeasurableSpace E] {u v : E → E} (hu : MemLD μ Ω u) (hv : MemLD μ Ω v) :
    MemLD μ Ω (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem MemLD.smul {u : E → E} (hu : MemLD μ Ω u) (c : ℝ) : MemLD μ Ω (c • u) :=
  let ⟨hu_int, G, hG_int, hG⟩ := hu; ⟨hu_int.smul c, c • G, hG_int.smul c, hG.smul c⟩

theorem MemLD.mono {u : E → E} (hu : MemLD μ Ω u) (hΩ : Ω' ≤ Ω) : MemLD μ Ω' u :=
  let ⟨hu_int, G, hG_int, hG⟩ := hu; ⟨hu_int.mono_set hΩ, G, hG_int.mono_set hΩ, hG.mono hΩ⟩

theorem MemLD.congr_ae {u v : E → E} (hu : MemLD μ Ω u) (huv : u =ᵐ[μ.restrict Ω] v) :
    MemLD μ Ω v :=
  let ⟨hu_int, G, hG_int, hG⟩ := hu; ⟨hu_int.congr huv, G, hG_int, hG.congr_ae huv EventuallyEq.rfl⟩

/-- Every `W^{1,1}(Ω; E)` vector field belongs to `LD(Ω)`. -/
theorem MemLD.of_hasWeakFDerivOn [OpensMeasurableSpace E] {u : E → E} {U : E → E →L[ℝ] E}
    (hu : IntegrableOn u Ω μ) (hU : IntegrableOn U Ω μ) (h : HasWeakFDerivOn μ Ω u U) :
    MemLD μ Ω u :=
  ⟨hu, fun x ↦ TauCeti.PDE.symmPartOp (U x), integrableOn_symmPartOp_of_integrableOn hU,
    h.hasWeakSymmGradOn⟩

/-- The `LD(Ω)` norm `∫_Ω ‖u‖ + ∫_Ω ‖G‖_HS` of a pair `(u, G)`. -/
def ldNorm (μ : Measure E) (Ω : Opens E) (u : E → E) (G : E → E →L[ℝ] E) : ℝ :=
  ∫ x in Ω, ‖u x‖ ∂μ + ∫ x in Ω, hsNorm (G x) ∂μ

theorem ldNorm_def (u : E → E) (G : E → E →L[ℝ] E) :
    ldNorm μ Ω u G = ∫ x in Ω, ‖u x‖ ∂μ + ∫ x in Ω, hsNorm (G x) ∂μ := (rfl)

theorem ldNorm_nonneg (u : E → E) (G : E → E →L[ℝ] E) : 0 ≤ ldNorm μ Ω u G :=
  add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ hsNorm_nonneg _)

@[simp]
theorem ldNorm_zero : ldNorm μ Ω (0 : E → E) (0 : E → E →L[ℝ] E) = 0 := by simp [ldNorm_def]

/-- Subadditivity of `ldNorm` on integrable pairs. -/
theorem ldNorm_add_le {u₁ u₂ : E → E} {G₁ G₂ : E → E →L[ℝ] E}
    (hu₁ : IntegrableOn u₁ Ω μ) (hu₂ : IntegrableOn u₂ Ω μ)
    (hG₁ : IntegrableOn G₁ Ω μ) (hG₂ : IntegrableOn G₂ Ω μ) :
    ldNorm μ Ω (u₁ + u₂) (G₁ + G₂) ≤ ldNorm μ Ω u₁ G₁ + ldNorm μ Ω u₂ G₂ := by
  have h1 : ∫ x in Ω, ‖(u₁ + u₂) x‖ ∂μ ≤ ∫ x in Ω, ‖u₁ x‖ ∂μ + ∫ x in Ω, ‖u₂ x‖ ∂μ := by
    rw [← integral_add hu₁.norm hu₂.norm]
    exact integral_mono (hu₁.add hu₂).norm (hu₁.norm.add hu₂.norm) fun _ ↦ norm_add_le _ _
  have h2 : ∫ x in Ω, hsNorm ((G₁ + G₂) x) ∂μ ≤
      ∫ x in Ω, hsNorm (G₁ x) ∂μ + ∫ x in Ω, hsNorm (G₂ x) ∂μ := by
    have hi₁ := integrableOn_hsNorm_of_integrableOn hG₁
    have hi₂ := integrableOn_hsNorm_of_integrableOn hG₂
    rw [← integral_add hi₁ hi₂]
    exact integral_mono (integrableOn_hsNorm_of_integrableOn (hG₁.add hG₂)) (hi₁.add hi₂)
      fun _ ↦ hsNorm_add_le _ _
  rw [ldNorm_def, ldNorm_def, ldNorm_def]; linarith

/-- `MemLD0 μ Ω u` states that `u` belongs to `LD₀(Ω)`, the closure of `C_c¹(Ω; E)` in the
`LD(Ω)` norm. -/
def MemLD0 (μ : Measure E) (Ω : Opens E) (u : E → E) : Prop :=
  ∃ G : E → E →L[ℝ] E, HasWeakSymmGradOn μ Ω u G ∧ IntegrableOn u Ω μ ∧ IntegrableOn G Ω μ ∧
    ∀ ε > 0, ∃ φ : E → E, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      ∫ x in Ω, ‖u x - φ x‖ ∂μ +
        ∫ x in Ω, hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) ∂μ < ε

theorem memLD0_def {u : E → E} :
    MemLD0 μ Ω u =
      (∃ G : E → E →L[ℝ] E, HasWeakSymmGradOn μ Ω u G ∧ IntegrableOn u Ω μ ∧ IntegrableOn G Ω μ ∧
        ∀ ε > 0, ∃ φ : E → E, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          ∫ x in Ω, ‖u x - φ x‖ ∂μ +
            ∫ x in Ω, hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) ∂μ < ε) := (rfl)

@[simp, grind =]
theorem memLD0_iff {u : E → E} :
    MemLD0 μ Ω u ↔
      ∃ G : E → E →L[ℝ] E, HasWeakSymmGradOn μ Ω u G ∧ IntegrableOn u Ω μ ∧ IntegrableOn G Ω μ ∧
        ∀ ε > 0, ∃ φ : E → E, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          ∫ x in Ω, ‖u x - φ x‖ ∂μ +
            ∫ x in Ω, hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) ∂μ < ε := (Iff.rfl)

/-- Every function in `LD₀(Ω)` belongs to `LD(Ω)`. -/
theorem MemLD0.memLD {u : E → E} (hu : MemLD0 μ Ω u) : MemLD μ Ω u := by
  obtain ⟨G, hG, hu_int, hG_int, _⟩ := hu
  exact ⟨hu_int, G, hG_int, hG⟩

theorem MemLD0.zero : MemLD0 μ Ω 0 :=
  ⟨0, HasWeakSymmGradOn.zero, integrableOn_zero, integrableOn_zero, fun _ hε ↦
    ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simpa using hε⟩⟩

theorem MemLD0.neg {u : E → E} (hu : MemLD0 μ Ω u) : MemLD0 μ Ω (-u) := by
  obtain ⟨G, hG, hu_int, hG_int, happrox⟩ := hu
  refine ⟨-G, hG.neg, hu_int.neg, hG_int.neg, fun ε hε ↦ ?_⟩
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hlt⟩ := happrox ε hε
  refine ⟨-φ, hφ_cd.neg, hφ_cpt.neg, by simpa [tsupport_neg] using hφ_supp, ?_⟩
  have h1 : ∀ x, ‖(-u) x - (-φ) x‖ = ‖u x - φ x‖ := fun x ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, ← norm_neg]; congr 1; abel
  have h2 : ∀ x, hsNorm ((-G) x - TauCeti.PDE.symmPartOp (fderiv ℝ (-φ) x)) =
      hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) := fun x ↦ by
    have hfd : fderiv ℝ (-φ) x = -fderiv ℝ φ x := by
      simp
    have hsym : TauCeti.PDE.symmPartOp (-fderiv ℝ φ x) =
        -TauCeti.PDE.symmPartOp (fderiv ℝ φ x) := by
      simpa using TauCeti.PDE.symmPartOp_smul (-1 : ℝ) (fderiv ℝ φ x)
    rw [Pi.neg_apply, hfd, hsym, ← hsNorm_neg]; congr 1; abel
  simpa only [h1, h2] using hlt

/-- Addition preserves `LD₀(Ω)` for any locally finite measure. -/
theorem MemLD0.add [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] {u₁ u₂ : E → E}
    (hu₁ : MemLD0 μ Ω u₁) (hu₂ : MemLD0 μ Ω u₂) : MemLD0 μ Ω (u₁ + u₂) := by
  obtain ⟨G₁, hG₁, hu₁_int, hG₁_int, happrox₁⟩ := hu₁
  obtain ⟨G₂, hG₂, hu₂_int, hG₂_int, happrox₂⟩ := hu₂
  refine ⟨G₁ + G₂, hG₁.add hG₂, hu₁_int.add hu₂_int, hG₁_int.add hG₂_int, fun ε hε ↦ ?_⟩
  obtain ⟨φ₁, hφ₁_cd, hφ₁_cpt, hφ₁_supp, hlt₁⟩ := happrox₁ (ε / 2) (half_pos hε)
  obtain ⟨φ₂, hφ₂_cd, hφ₂_cpt, hφ₂_supp, hlt₂⟩ := happrox₂ (ε / 2) (half_pos hε)
  refine ⟨φ₁ + φ₂, hφ₁_cd.add hφ₂_cd, hφ₁_cpt.add hφ₂_cpt,
    (tsupport_add (f := φ₁) (g := φ₂)).trans (Set.union_subset hφ₁_supp hφ₂_supp), ?_⟩
  have hφ₁_int : IntegrableOn φ₁ Ω μ :=
    (hφ₁_cd.continuous.integrable_of_hasCompactSupport hφ₁_cpt).integrableOn
  have hφ₂_int : IntegrableOn φ₂ Ω μ :=
    (hφ₂_cd.continuous.integrable_of_hasCompactSupport hφ₂_cpt).integrableOn
  have hDφ₁_int : IntegrableOn (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ φ₁ x)) Ω μ :=
    integrableOn_symmPartOp_of_integrableOn
      (((hφ₁_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
        (hφ₁_cpt.fderiv ℝ)).integrableOn)
  have hDφ₂_int : IntegrableOn (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ φ₂ x)) Ω μ :=
    integrableOn_symmPartOp_of_integrableOn
      (((hφ₂_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
        (hφ₂_cpt.fderiv ℝ)).integrableOn)
  have h1 : ∫ x in Ω, ‖(u₁ + u₂) x - (φ₁ + φ₂) x‖ ∂μ ≤
      ∫ x in Ω, ‖u₁ x - φ₁ x‖ ∂μ + ∫ x in Ω, ‖u₂ x - φ₂ x‖ ∂μ := by
    have hn₁ : IntegrableOn (fun x ↦ ‖u₁ x - φ₁ x‖) Ω μ := (hu₁_int.sub hφ₁_int).norm
    have hn₂ : IntegrableOn (fun x ↦ ‖u₂ x - φ₂ x‖) Ω μ := (hu₂_int.sub hφ₂_int).norm
    have hn12 : IntegrableOn (fun x ↦ ‖(u₁ + u₂) x - (φ₁ + φ₂) x‖) Ω μ :=
      ((hu₁_int.add hu₂_int).sub (hφ₁_int.add hφ₂_int)).norm
    rw [← integral_add hn₁ hn₂]
    refine integral_mono hn12 (hn₁.add hn₂) fun x ↦ ?_
    have hsplit : (u₁ + u₂) x - (φ₁ + φ₂) x = (u₁ x - φ₁ x) + (u₂ x - φ₂ x) := by
      simp only [Pi.add_apply]; abel
    rw [hsplit]; exact norm_add_le _ _
  have h2 : ∫ x in Ω, hsNorm ((G₁ + G₂) x - TauCeti.PDE.symmPartOp (fderiv ℝ (φ₁ + φ₂) x)) ∂μ ≤
      ∫ x in Ω, hsNorm (G₁ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₁ x)) ∂μ +
        ∫ x in Ω, hsNorm (G₂ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₂ x)) ∂μ := by
    have hi₁ : IntegrableOn (fun x ↦ hsNorm (G₁ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₁ x))) Ω μ :=
      integrableOn_hsNorm_of_integrableOn (hG₁_int.sub hDφ₁_int)
    have hi₂ : IntegrableOn (fun x ↦ hsNorm (G₂ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₂ x))) Ω μ :=
      integrableOn_hsNorm_of_integrableOn (hG₂_int.sub hDφ₂_int)
    have hi12 : IntegrableOn
        (fun x ↦ hsNorm ((G₁ + G₂) x - TauCeti.PDE.symmPartOp (fderiv ℝ (φ₁ + φ₂) x))) Ω μ :=
      integrableOn_hsNorm_of_integrableOn
        ((hG₁_int.add hG₂_int).sub
          (integrableOn_symmPartOp_of_integrableOn
            ((((hφ₁_cd.add hφ₂_cd).continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
              ((hφ₁_cpt.add hφ₂_cpt).fderiv ℝ)).integrableOn)))
    rw [← integral_add hi₁ hi₂]
    refine integral_mono hi12 (hi₁.add hi₂) fun x ↦ ?_
    have hfd : TauCeti.PDE.symmPartOp (fderiv ℝ (φ₁ + φ₂) x) =
        TauCeti.PDE.symmPartOp (fderiv ℝ φ₁ x) + TauCeti.PDE.symmPartOp (fderiv ℝ φ₂ x) := by
      rw [fderiv_add (hφ₁_cd.differentiable one_ne_zero x) (hφ₂_cd.differentiable one_ne_zero x),
        TauCeti.PDE.symmPartOp_add]
    have hsplit : (G₁ + G₂) x - TauCeti.PDE.symmPartOp (fderiv ℝ (φ₁ + φ₂) x) =
        (G₁ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₁ x)) +
          (G₂ x - TauCeti.PDE.symmPartOp (fderiv ℝ φ₂ x)) := by
      rw [hfd, Pi.add_apply]; abel
    rw [hsplit]; exact hsNorm_add_le _ _
  linarith

theorem MemLD0.sub [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] {u₁ u₂ : E → E}
    (hu₁ : MemLD0 μ Ω u₁) (hu₂ : MemLD0 μ Ω u₂) : MemLD0 μ Ω (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using hu₁.add hu₂.neg

theorem MemLD0.smul {u : E → E} (hu : MemLD0 μ Ω u) (c : ℝ) : MemLD0 μ Ω (c • u) := by
  by_cases hc : c = 0
  · subst hc; simpa using (MemLD0.zero (μ := μ) (Ω := Ω))
  obtain ⟨G, hG, hu_int, hG_int, happrox⟩ := hu
  refine ⟨c • G, hG.smul c, hu_int.smul c, hG_int.smul c, fun ε hε ↦ ?_⟩
  have habs : 0 < |c| := abs_pos.mpr hc
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hlt⟩ := happrox (ε / |c|) (div_pos hε habs)
  refine ⟨c • φ, contDiff_const.smul hφ_cd, hφ_cpt.smul_left,
    (tsupport_smul_subset_right (fun _ : E ↦ c) φ).trans hφ_supp, ?_⟩
  have h1 : ∀ x, ‖(c • u) x - (c • φ) x‖ = |c| * ‖u x - φ x‖ := fun x ↦ by
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h2 : ∀ x, hsNorm ((c • G) x - TauCeti.PDE.symmPartOp (fderiv ℝ (c • φ) x)) =
      |c| * hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) := fun x ↦ by
    have hfd : fderiv ℝ (c • φ) x = c • fderiv ℝ φ x :=
      fderiv_const_smul (hφ_cd.differentiable one_ne_zero x) c
    rw [Pi.smul_apply, hfd, TauCeti.PDE.symmPartOp_smul, ← smul_sub, hsNorm_smul]
  simp only [h1, h2, integral_const_mul, ← mul_add]
  exact (mul_lt_mul_of_pos_left hlt habs).trans_eq (mul_div_cancel₀ ε habs.ne')

/-- Against an additive Haar measure, every compactly supported `C¹` vector field on `Ω` belongs
to `LD₀(Ω)`. -/
theorem MemLD0.of_contDiff_one [BorelSpace E] [μ.IsAddHaarMeasure] {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (hcpt : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    MemLD0 μ Ω φ :=
  ⟨fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ φ x), hasWeakSymmGradOn_of_contDiffOn hφ.contDiffOn,
    (hφ.continuous.integrable_of_hasCompactSupport hcpt).integrableOn,
    integrableOn_symmPartOp_of_integrableOn
      (((hφ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
        (hcpt.fderiv ℝ)).integrableOn),
    fun _ hε ↦ ⟨φ, hφ, hcpt, hsupp, by simpa using hε⟩⟩

end WeakSymmGrad

/-! ### Section 3: Total Symmetric Deformation `totalDeformationOn` and `BD(Ω)` -/

section TotalDeformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω Ω' : Opens E} {u v : E → E}

/-- The **total symmetric deformation** `|Eu|(Ω)` of `u : E → E` on `Ω` relative to `μ`: the
extended supremum of `∫ ⟨u, div Φ⟩ ∂μ` over symmetric test tensor fields `Φ ∈ 𝓓(Ω, E →L[ℝ] E)`
with pointwise Hilbert–Schmidt norm `‖Φ x‖_HS ≤ 1`. -/
def totalDeformationOn (μ : Measure E) (Ω : Opens E) (u : E → E) : ℝ≥0∞ :=
  ⨆ (Φ : 𝓓(Ω, E →L[ℝ] E)) (_ : ∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x)
    (_ : ∀ x, hsNorm (Φ x) ≤ 1), ENNReal.ofReal (∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ)

theorem totalDeformationOn_def :
    totalDeformationOn μ Ω u =
      ⨆ (Φ : 𝓓(Ω, E →L[ℝ] E)) (_ : ∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x)
        (_ : ∀ x, hsNorm (Φ x) ≤ 1), ENNReal.ofReal (∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ) := (rfl)

theorem ofReal_integral_le_totalDeformationOn (Φ : 𝓓(Ω, E →L[ℝ] E))
    (hΦs : ∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) (hΦn : ∀ x, hsNorm (Φ x) ≤ 1) :
    ENNReal.ofReal (∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ) ≤ totalDeformationOn μ Ω u :=
  le_iSup_of_le Φ (le_iSup_of_le hΦs (le_iSup_of_le hΦn le_rfl))

theorem totalDeformationOn_le_iff {c : ℝ≥0∞} :
    totalDeformationOn μ Ω u ≤ c ↔
      ∀ Φ : 𝓓(Ω, E →L[ℝ] E), (∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) →
        (∀ x, hsNorm (Φ x) ≤ 1) → ENNReal.ofReal (∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ) ≤ c := by
  simp [totalDeformationOn_def]

/-- Every admissible pairing is bounded in absolute value by `totalDeformationOn`. -/
theorem ofReal_abs_integral_le_totalDeformationOn (Φ : 𝓓(Ω, E →L[ℝ] E))
    (hΦs : ∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x) (hΦn : ∀ x, hsNorm (Φ x) ≤ 1) :
    ENNReal.ofReal |∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ| ≤ totalDeformationOn μ Ω u := by
  rcases le_total 0 (∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ) with h | h
  · rw [abs_of_nonneg h]; exact ofReal_integral_le_totalDeformationOn Φ hΦs hΦn
  · have hneg : -∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ = ∫ x, ⟪u x, tensorDiv (-Φ) x⟫_ℝ ∂μ := by
      simp [← integral_neg]
    rw [abs_of_nonpos h, hneg]
    exact ofReal_integral_le_totalDeformationOn (-Φ)
      (fun x ↦ by simpa [map_neg] using congrArg Neg.neg (hΦs x))
      (fun x ↦ by simpa [hsNorm_neg] using hΦn x)

@[simp]
theorem totalDeformationOn_zero : totalDeformationOn μ Ω 0 = 0 := by simp [totalDeformationOn_def]

theorem totalDeformationOn_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    totalDeformationOn μ Ω u = totalDeformationOn μ Ω v := by
  simp_rw [totalDeformationOn_def, integral_inner_tensorDiv_congr_ae h]

theorem totalDeformationOn_mono (h : Ω' ≤ Ω) :
    totalDeformationOn μ Ω' u ≤ totalDeformationOn μ Ω u := by
  refine totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ ?_
  let Φ' : 𝓓(Ω, E →L[ℝ] E) := TestFunction.monoCLM ℝ Φ
  have h1 : ∀ x, tensorDiv Φ' x = tensorDiv Φ x := tensorDiv_monoCLM h Φ
  have h2 : ∀ x, Φ' x = Φ x := fun x ↦ by simp [Φ', TestFunction.monoCLM_apply, h]
  simpa only [h1] using ofReal_integral_le_totalDeformationOn (μ := μ) (u := u)
    Φ' (fun x ↦ by rw [h2]; exact hΦs x) (fun x ↦ by rw [h2]; exact hΦn x)

@[simp]
theorem totalDeformationOn_neg : totalDeformationOn μ Ω (-u) = totalDeformationOn μ Ω u := by
  have key : ∀ w : E → E, totalDeformationOn μ Ω (-w) ≤ totalDeformationOn μ Ω w := fun w ↦
    totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ by
      have h : ∫ x, ⟪(-w) x, tensorDiv Φ x⟫_ℝ ∂μ = ∫ x, ⟪w x, tensorDiv (-Φ) x⟫_ℝ ∂μ := by simp
      rw [h]
      exact ofReal_integral_le_totalDeformationOn (-Φ)
        (fun x ↦ by simpa [map_neg] using congrArg Neg.neg (hΦs x))
        (fun x ↦ by simpa [hsNorm_neg] using hΦn x)
  exact le_antisymm (key u) (by simpa using key (-u))

private theorem totalDeformationOn_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    totalDeformationOn μ Ω (c • u) = ENNReal.ofReal c * totalDeformationOn μ Ω u := by
  simp_rw [totalDeformationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun Φ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x; simp [real_inner_smul_left]

theorem totalDeformationOn_smul (c : ℝ) :
    totalDeformationOn μ Ω (c • u) = ‖c‖ₑ * totalDeformationOn μ Ω u := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, totalDeformationOn_smul_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← totalDeformationOn_smul_of_nonneg (neg_nonneg.mpr hc), neg_smul,
      totalDeformationOn_neg]

/-- Subadditivity of `totalDeformationOn` when `u` is locally integrable on `Ω`. -/
theorem totalDeformationOn_add_le [OpensMeasurableSpace E] (hu : LocallyIntegrableOn u Ω μ) :
    totalDeformationOn μ Ω (u + v) ≤ totalDeformationOn μ Ω u + totalDeformationOn μ Ω v := by
  refine totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ ?_
  have hiu := integrable_inner_tensorDiv hu Φ
  by_cases hiv : Integrable (fun x ↦ ⟪v x, tensorDiv Φ x⟫_ℝ) μ
  · have hsplit : ∫ x, ⟪(u + v) x, tensorDiv Φ x⟫_ℝ ∂μ =
        ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ + ∫ x, ⟪v x, tensorDiv Φ x⟫_ℝ ∂μ := by
      simp_rw [Pi.add_apply, inner_add_left]; exact integral_add hiu hiv
    rw [hsplit]
    exact ENNReal.ofReal_add_le.trans
      (add_le_add (ofReal_integral_le_totalDeformationOn Φ hΦs hΦn)
        (ofReal_integral_le_totalDeformationOn Φ hΦs hΦn))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr (.of_forall fun x ↦ by
      simp [inner_add_left]))]; simp

/-- Against an additive Haar measure, every constant vector field has zero total symmetric
deformation. -/
@[simp]
theorem totalDeformationOn_const [BorelSpace E] [μ.IsAddHaarMeasure] (c : E) :
    totalDeformationOn μ Ω (fun _ ↦ c) = 0 := by
  rw [← nonpos_iff_eq_zero, totalDeformationOn_le_iff]
  intro Φ _ _
  have h0 : ∫ x, ⟪c, tensorDiv Φ x⟫_ℝ ∂μ = 0 := by
    simp_rw [inner_tensorDiv_eq_divergenceCLM]
    exact TestFunction.integral_divergenceCLM_eq_zero (tensorDivAdjComp c Φ)
  simp [h0]

/-- **Lower semicontinuity under strong `L¹(Ω)` convergence.** If `u k → v` in `L¹(Ω)`, then
`|Ev|(Ω) ≤ liminf |E(u k)|(Ω)`. -/
theorem totalDeformationOn_le_liminf_of_tendsto_L1 [OpensMeasurableSpace E] {ι : Type*}
    {l : Filter ι} {u : ι → E → E} {v : E → E}
    (hu : ∀ k, IntegrableOn (u k) Ω μ) (hv : IntegrableOn v Ω μ)
    (htend : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - v x‖ₑ ∂μ) l (𝓝 0)) :
    totalDeformationOn μ Ω v ≤ liminf (fun k ↦ totalDeformationOn μ Ω (u k)) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ ?_
  have hpair : Tendsto (fun k ↦ ∫ x, ⟪u k x, tensorDiv Φ x⟫_ℝ ∂μ) l
      (𝓝 (∫ x, ⟪v x, tensorDiv Φ x⟫_ℝ ∂μ)) := by
    obtain ⟨C, hC⟩ := (continuous_tensorDiv Φ).norm.bddAbove_range_of_hasCompactSupport
      (hasCompactSupport_tensorDiv Φ).norm
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
    rw [tendsto_iff_edist_tendsto_0]
    have hlim :=
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) htend (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [eDist_eq_eNorm_sub,
      ← integral_sub (integrable_inner_tensorDiv (hu k).locallyIntegrableOn Φ)
        (integrable_inner_tensorDiv hv.locallyIntegrableOn Φ),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator Ω.isOpen.measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    rw [← inner_sub_left]
    by_cases hx : x ∈ (Ω : Set E)
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      calc ENNReal.ofReal |⟪u k x - v x, tensorDiv Φ x⟫_ℝ|
          ≤ ENNReal.ofReal (C * ‖u k x - v x‖) := ENNReal.ofReal_le_ofReal <|
            (abs_real_inner_le_norm _ _).trans (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC ⟨x, rfl⟩) (norm_nonneg _))
        _ = ENNReal.ofReal C * ‖u k x - v x‖ₑ := by rw [ENNReal.ofReal_mul hC0, ← ofReal_norm]
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (Φ.tsupport_subset (tsupport_tensorDiv_subset Φ hmem))]
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hpair).liminf_eq]
  exact liminf_le_liminf (.of_forall fun k ↦ ofReal_integral_le_totalDeformationOn Φ hΦs hΦn)

/-- A uniform upper bound on `totalDeformationOn` is preserved under strong `L¹(Ω)` convergence. -/
theorem totalDeformationOn_le_of_tendsto_L1 [OpensMeasurableSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → E → E} {v : E → E} {M : ℝ≥0∞}
    (hu : ∀ k, IntegrableOn (u k) Ω μ) (hv : IntegrableOn v Ω μ)
    (htend : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - v x‖ₑ ∂μ) l (𝓝 0))
    (hM : ∀ k, totalDeformationOn μ Ω (u k) ≤ M) : totalDeformationOn μ Ω v ≤ M :=
  (totalDeformationOn_le_liminf_of_tendsto_L1 hu hv htend).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hM).frequently)

/-- A field with weak symmetric gradient `G` on `Ω` has total symmetric deformation bounded by
`∫⁻_Ω ‖G‖_HS ∂μ`. -/
theorem HasWeakSymmGradOn.totalDeformationOn_le_setLIntegral [OpensMeasurableSpace E]
    {G : E → E →L[ℝ] E} (h : HasWeakSymmGradOn μ Ω u G) :
    totalDeformationOn μ Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal (hsNorm (G x)) ∂μ := by
  refine totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ ?_
  rw [h.2.2.2 Φ hΦs]
  refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs, ← lintegral_indicator Ω.isOpen.measurableSet]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  by_cases hx : x ∈ (Ω : Set E)
  · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal <| (abs_hsInner_le_hsNorm_mul_hsNorm _ _ _).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hΦn x) (hsNorm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (Φ.tsupport_subset hmem)]

/-- `MemBD μ Ω u` means that `u` belongs to the space `BD(Ω)` of integrable vector fields with
finite total symmetric deformation. -/
def MemBD (μ : Measure E) (Ω : Opens E) (u : E → E) : Prop :=
  IntegrableOn u Ω μ ∧ totalDeformationOn μ Ω u < ∞

theorem memBD_def : MemBD μ Ω u = (IntegrableOn u Ω μ ∧ totalDeformationOn μ Ω u < ∞) := (rfl)

@[simp, grind =]
theorem memBD_iff : MemBD μ Ω u ↔ IntegrableOn u Ω μ ∧ totalDeformationOn μ Ω u < ∞ := (Iff.rfl)

theorem MemBD.integrableOn (hu : MemBD μ Ω u) : IntegrableOn u Ω μ := hu.1

theorem MemBD.totalDeformationOn_lt_top (hu : MemBD μ Ω u) : totalDeformationOn μ Ω u < ∞ := hu.2

theorem MemBD.zero : MemBD μ Ω 0 := ⟨integrableOn_zero, by simp⟩

theorem MemBD.neg (hu : MemBD μ Ω u) : MemBD μ Ω (-u) := ⟨hu.1.neg, by simpa using hu.2⟩

theorem MemBD.add [OpensMeasurableSpace E] (hu : MemBD μ Ω u) (hv : MemBD μ Ω v) :
    MemBD μ Ω (u + v) :=
  ⟨hu.1.add hv.1, (totalDeformationOn_add_le hu.1.locallyIntegrableOn).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

theorem MemBD.sub [OpensMeasurableSpace E] (hu : MemBD μ Ω u) (hv : MemBD μ Ω v) :
    MemBD μ Ω (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem MemBD.smul (hu : MemBD μ Ω u) (c : ℝ) : MemBD μ Ω (c • u) :=
  ⟨hu.1.smul c, by rw [totalDeformationOn_smul]; exact ENNReal.mul_lt_top (by finiteness) hu.2⟩

theorem MemBD.mono (hu : MemBD μ Ω u) (hΩ : Ω' ≤ Ω) : MemBD μ Ω' u :=
  ⟨hu.1.mono_set hΩ, (totalDeformationOn_mono hΩ).trans_lt hu.2⟩

theorem MemBD.congr_ae (hu : MemBD μ Ω u) (huv : u =ᵐ[μ.restrict Ω] v) : MemBD μ Ω v :=
  ⟨hu.1.congr huv, by rw [← totalDeformationOn_congr_ae huv]; exact hu.2⟩

/-- **Embedding `LD(Ω) ⊆ BD(Ω)`.** Every `LD(Ω)` vector field belongs to `BD(Ω)`. -/
theorem MemLD.memBD [OpensMeasurableSpace E] (hu : MemLD μ Ω u) : MemBD μ Ω u := by
  obtain ⟨hu_int, G, hG_int, hG⟩ := hu
  refine ⟨hu_int, hG.totalDeformationOn_le_setLIntegral.trans_lt ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (integrableOn_hsNorm_of_integrableOn hG_int).2
  rw [Real.eNorm_eq_ofReal (hsNorm_nonneg _)]

/-- **Control by componentwise total variation.** For a locally integrable field `u`, the total
symmetric deformation is bounded by the sum of the scalar total variations of its components in the
standard orthonormal basis. -/
theorem totalDeformationOn_le_sum_totalVariationOn [OpensMeasurableSpace E]
    (hu : LocallyIntegrableOn u Ω μ) :
    totalDeformationOn μ Ω u ≤
      ∑ i, totalVariationOn μ Ω (fun x ↦ ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ) := by
  set b := stdOrthonormalBasis ℝ E
  refine totalDeformationOn_le_iff.mpr fun Φ hΦs hΦn ↦ ?_
  have hint (i) : Integrable
      (fun x ↦ TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ) x * ⟪u x, b i⟫_ℝ) μ := by
    have hcomp : LocallyIntegrableOn (fun x ↦ ⟪u x, b i⟫_ℝ) Ω μ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (b i)).locallyIntegrableOn_comp hu
    simpa only [smul_eq_mul] using
      TestFunction.integrable_smul (TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ)) hcomp
  have hsplit : ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ ∂μ =
      ∑ i, ∫ x, TestFunction.divergenceCLM (tensorDivAdjComp (b i) Φ) x * ⟪u x, b i⟫_ℝ ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    congr 1 with x; exact inner_tensorDiv_eq_sum_divergenceCLM Φ u x
  rw [hsplit]
  refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine ofReal_integral_le_totalVariationOn (tensorDivAdjComp (b i) Φ) fun x ↦ ?_
  have hval : (tensorDivAdjComp (b i) Φ) x = (Φ x).adjoint (b i) := by simp [tensorDivAdjComp]
  rw [hval, hΦs x]
  calc ‖Φ x (b i)‖ ≤ ‖Φ x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Φ x‖ := by rw [b.orthonormal.1 i, mul_one]
    _ ≤ hsNorm (Φ x) := opNorm_le_hsNorm _
    _ ≤ 1 := hΦn x

/-- **Embedding `BV(Ω; E) ⊆ BD(Ω)`.** If every coordinate of `u` in the standard orthonormal basis
belongs to `BV(Ω)`, then `u` belongs to `BD(Ω)` and its total symmetric deformation is bounded by
the sum of its componentwise total variations. -/
theorem memBD_of_forall_memBV [OpensMeasurableSpace E]
    (h : ∀ i, MemBV μ Ω (fun x ↦ ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ)) :
    MemBD μ Ω u ∧
      totalDeformationOn μ Ω u ≤
        ∑ i, totalVariationOn μ Ω (fun x ↦ ⟪u x, stdOrthonormalBasis ℝ E i⟫_ℝ) := by
  set b := stdOrthonormalBasis ℝ E
  have hu_int : IntegrableOn u Ω μ := by
    have hrepr : u = fun x ↦ ∑ i, ⟪u x, b i⟫_ℝ • b i := funext fun x ↦ by
      simpa only [real_inner_comm (b _)] using (b.sum_repr' (u x)).symm
    rw [hrepr]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (h i).integrableOn.smul_const (b i)
  have hle := totalDeformationOn_le_sum_totalVariationOn hu_int.locallyIntegrableOn
  exact ⟨⟨hu_int, hle.trans_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ (h i).totalVariationOn_lt_top)⟩,
    hle⟩

end TotalDeformation

/-! ### Section 4: Planar Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The open unit ball in `ℝ²` as an element of `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def planarUnitBall : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The planar infinitesimal rigid rotation `x ↦ (-x₁, x₀)` as a continuous linear map on `ℝ²`. -/
def planarRotationCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-(x 1), x 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =]
theorem planarRotationCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationCLM x = WithLp.toLp 2 ![-(x 1), x 0] := (rfl)

/-- `planarRotationCLM` has vanishing symmetric part. -/
theorem symmPartOp_planarRotationCLM : TauCeti.PDE.symmPartOp planarRotationCLM = 0 := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [TauCeti.PDE.inner_symmPartOp]
  simp only [zero_apply, inner_zero_left, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, planarRotationCLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `planarRotationCLM` has zero weak symmetric gradient on the planar unit ball while its
classical Fréchet derivative is everywhere nonzero. -/
theorem hasWeakSymmGradOn_planarRotationCLM :
    HasWeakSymmGradOn volume planarUnitBall planarRotationCLM 0 ∧
      MemLD volume planarUnitBall planarRotationCLM ∧
      MemBD volume planarUnitBall planarRotationCLM ∧
      ∀ x, fderiv ℝ (planarRotationCLM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x ≠
        0 := by
  have hweak : HasWeakSymmGradOn volume planarUnitBall planarRotationCLM 0 := by
    have h1 := hasWeakSymmGradOn_of_contDiffOn (μ := volume) (Ω := planarUnitBall)
      (planarRotationCLM.contDiff.contDiffOn (n := 1))
    have hsym : (fun x ↦ TauCeti.PDE.symmPartOp
        (fderiv ℝ (planarRotationCLM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)) =
        0 := funext fun x ↦ by rw [planarRotationCLM.fderiv, symmPartOp_planarRotationCLM]; rfl
    rwa [hsym] at h1
  have hint : IntegrableOn planarRotationCLM planarUnitBall volume :=
    (planarRotationCLM.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : _) 1)).mono_set Metric.ball_subset_closedBall
  have hLD : MemLD volume planarUnitBall planarRotationCLM := ⟨hint, 0, integrableOn_zero, hweak⟩
  refine ⟨hweak, hLD, hLD.memBD, fun x h0 ↦ ?_⟩
  rw [planarRotationCLM.fderiv] at h0
  have heval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (T (EuclideanSpace.single 0 1)) 1) h0
  simp [planarRotationCLM_apply] at heval

/-- The planar rigid rotation has zero total symmetric deformation on the unit ball. -/
theorem totalDeformationOn_planarRotationCLM_eq_zero :
    totalDeformationOn volume planarUnitBall planarRotationCLM = 0 := by
  have hle := hasWeakSymmGradOn_planarRotationCLM.1.totalDeformationOn_le_setLIntegral
  simp only [Pi.zero_apply, hsNorm_zero, ENNReal.ofReal_zero, lintegral_zero] at hle
  exact le_antisymm hle zero_le

/-- The identity dilation `x ↦ x` on the planar unit ball has weak symmetric gradient `I` and
belongs to `LD` and `BD`. -/
theorem memBD_id_unitBall :
    HasWeakSymmGradOn volume planarUnitBall id (fun _ ↦ ContinuousLinearMap.id ℝ _) ∧
      MemLD volume planarUnitBall id ∧ MemBD volume planarUnitBall id := by
  have hsym_id : TauCeti.PDE.symmPartOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      ContinuousLinearMap.id ℝ _ := symmPartOp_of_adjoint_eq ContinuousLinearMap.adjoint_id
  have hweak : HasWeakSymmGradOn volume planarUnitBall id (fun _ ↦ ContinuousLinearMap.id ℝ _) := by
    have h1 := hasWeakSymmGradOn_of_contDiffOn (μ := volume) (Ω := planarUnitBall)
      (contDiff_id.contDiffOn (n := 1))
    have hfd : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.PDE.symmPartOp (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → _) x)) =
        fun _ ↦ ContinuousLinearMap.id ℝ _ := funext fun _ ↦ by rw [fderiv_id, hsym_id]
    rwa [hfd] at h1
  have hint_id : IntegrableOn (id : EuclideanSpace ℝ (Fin 2) → _) planarUnitBall volume :=
    (continuous_id.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : _) 1)).mono_set Metric.ball_subset_closedBall
  have hint_G : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      planarUnitBall volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : _) 1)).mono_set Metric.ball_subset_closedBall
  have hLD : MemLD volume planarUnitBall id := ⟨hint_id, _, hint_G, hweak⟩
  exact ⟨hweak, hLD, hLD.memBD⟩

/-- The identity dilation `x ↦ x` has strictly positive total symmetric deformation on the planar
unit ball. -/
theorem totalDeformationOn_id_unitBall_pos : 0 < totalDeformationOn volume planarUnitBall id := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  set I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hhsI : TauCeti.PDE.hsNormSq b I = 2 := by
    rw [← hsInner_self_eq_hsNormSq, hsInner_def]
    have hcard : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = 2 := by simp
    simp only [I, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, b.orthonormal.1,
      one_pow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]; norm_num
  have hhsNormI : hsNorm I = √2 := by rw [hsNorm_def, hhsI]
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / √2 : ℝ) • I
  have hS_adj : ContinuousLinearMap.adjoint S = S := by simp [S, I, ContinuousLinearMap.adjoint_id]
  have hS_norm : hsNorm S = 1 := by
    have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hsNorm_smul, hhsNormI, abs_of_pos (one_div_pos.mpr hsqrt2), one_div_mul_cancel hsqrt2.ne']
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : tsupport (bump : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ (planarUnitBall : Set _) := by
    rw [bump.tsupport_eq]; intro x hx
    have h1 : dist x 0 ≤ 1 / 2 := by simpa [Metric.mem_closedBall, bump] using hx
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [Metric.mem_ball]; linarith
  let ψ : 𝓓(planarUnitBall, ℝ) := ⟨bump, bump.contDiff, bump.hasCompactSupport, hsupp⟩
  let Φ : 𝓓(planarUnitBall, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ S) (-ψ)
  have hΦx (x) : Φ x = (-bump x) • S := by simp [Φ, ψ]
  have hΦs (x) : ContinuousLinearMap.adjoint (Φ x) = Φ x := by rw [hΦx, map_smul, hS_adj]
  have hΦn (x) : hsNorm (Φ x) ≤ 1 := by
    rw [hΦx, hsNorm_smul, hS_norm, mul_one, abs_neg, abs_of_nonneg bump.nonneg]; exact bump.le_one
  have hpair : ∫ x, ⟪x, tensorDiv Φ x⟫_ℝ ∂volume = √2 * ∫ x, bump x ∂volume := by
    have h1 := memBD_id_unitBall.1.2.2.2 Φ hΦs
    simp only [id_eq] at h1
    rw [h1, ← integral_neg, ← integral_const_mul]
    congr 1 with x
    rw [hΦx, hsInner_smul_right, hsInner_smul_right, hsInner_self_eq_hsNormSq, hhsI]
    have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt2]; rw [hsq2]
  have hpos_bump : 0 < ∫ x, bump x ∂volume := by
    have hint : Integrable (bump : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
      bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport
    have hsub := setIntegral_le_integral (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
      hint (Eventually.of_forall fun _ ↦ bump.nonneg)
    have heq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4), (1 : ℝ) ∂volume =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4), bump x ∂volume :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦
        (bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)).symm
    have hball_pos : 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  have hpos : 0 < ∫ x, ⟪x, tensorDiv Φ x⟫_ℝ ∂volume := by
    rw [hpair]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpos_bump
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    (ofReal_integral_le_totalDeformationOn (μ := volume) (Ω := planarUnitBall) (u := id) Φ hΦs hΦn)

/-- Non-membership witness: a nonzero constant vector field on `ℝ²` fails `MemBD` and `MemLD`
because it is not integrable on the whole space. -/
theorem not_memBD_const_top :
    ¬ MemBD volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
      ¬ MemLD volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have hnot : ¬ IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _) volume := by
    rw [Opens.coe_top, integrableOn_const_iff]
    push Not
    refine ⟨fun h0 ↦ ?_, by simp [measure_univ_of_isAddLeftInvariant]⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (eNorm_eq_zero.mp h0)
    simp at h1
  exact ⟨fun h ↦ hnot h.integrableOn, fun h ↦ hnot h.integrableOn⟩

end Witnesses

end TauCeti
