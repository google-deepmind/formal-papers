/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Asymmetric Lyapunov Operators, Kraus Maps, and Hurwitz Resolvent Integrals

This foundational module defines the operators and establishes the Hurwitz spectral theory
underlying the Damm–Benner generalized Lyapunov stability theorem:

1. **Asymmetric continuous Lyapunov and Kraus operators** (`lyapunovLeftRightMap`,
   `symMatrixSubmodule`, `lyapunovSymMap`, `IsPositiveSymOp`, `IsPositiveMatrixOp`, `krausMap`,
   `krausSymMap`, and their continuous linear map versions).
2. **Hurwitz operators, complexification exponential decay, and intertwining spectral transfer**
   (`IsHurwitzOp`, `IsHurwitzOp.isUnit`, `IsHurwitzOp.exists_exp_decay`,
   `isHurwitzOp_of_exp_decay`).
3. **Matrix-to-Lyapunov Hurwitz equivalence and resolvent integral**
   (`isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable`,
   `isHurwitzOp_lyapunovLeftRightCLM_iff_isHurwitzStable`,
   `isUnit_lyapunovLeftRightCLM_of_isHurwitzStable`, `isUnit_lyapunovSymCLM_of_isHurwitzStable`,
   `ringInverse_lyapunovLeftRightCLM_eq_neg_integral`, `coe_ringInverse_lyapunovSymCLM_eq`,
   `isPositiveSymOp_neg_ringInverse_lyapunovSymCLM`).

## Main declarations

- `Matrix.lyapunovLeftRightMap`, `Matrix.lyapunovLeftRightCLM`, `Matrix.symMatrixSubmodule`,
  `Matrix.lyapunovSymMap`, `Matrix.lyapunovSymCLM`, `Matrix.IsPositiveSymOp`,
  `Matrix.IsPositiveMatrixOp`, `Matrix.krausMap`, `Matrix.krausSymMap`, `Matrix.krausCLM`,
  `Matrix.krausSymCLM`.
- `Matrix.IsHurwitzOp`, `Matrix.IsHurwitzOp.isUnit`, `Matrix.IsHurwitzOp.exists_exp_decay`,
  `Matrix.isHurwitzOp_of_exp_decay`.
- `Matrix.isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable`,
  `Matrix.isHurwitzOp_lyapunovLeftRightCLM_iff_isHurwitzStable`,
  `Matrix.isUnit_lyapunovLeftRightCLM_of_isHurwitzStable`,
  `Matrix.isUnit_lyapunovSymCLM_of_isHurwitzStable`,
  `Matrix.ringInverse_lyapunovLeftRightCLM_eq_neg_integral`,
  `Matrix.coe_ringInverse_lyapunovSymCLM_eq`,
  `Matrix.isPositiveSymOp_neg_ringInverse_lyapunovSymCLM`.

## References

* Heike Faßbender, Serkan Gugercin, Till Peters, *Bilinear Quadratic Output Systems and Balanced
  Truncation*, arXiv:2507.03684 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Asymmetric Continuous Lyapunov Operators, Symmetric Subspace, and Kraus Maps -/

section BasicOperators

/-- The asymmetric continuous-time Lyapunov linear operator `X ↦ A * X + X * Aᵀ`. -/
def lyapunovLeftRightMap {n R : Type*} [Fintype n] [CommSemiring R] (A : Matrix n n R) :
    Matrix n n R →ₗ[R] Matrix n n R where
  toFun X := A * X + X * Aᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; exact add_add_add_comm _ _ _ _
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

theorem lyapunovLeftRightMap_def {n R : Type*} [Fintype n] [CommSemiring R] (A : Matrix n n R) :
    (lyapunovLeftRightMap A : Matrix n n R → Matrix n n R) = fun X ↦ A * X + X * Aᵀ := rfl

@[simp, grind =]
theorem lyapunovLeftRightMap_apply {n R : Type*} [Fintype n] [CommSemiring R]
    (A X : Matrix n n R) : lyapunovLeftRightMap A X = A * X + X * Aᵀ := rfl

/-- Transposition commutes with `Matrix.lyapunovLeftRightMap A`. -/
theorem transpose_lyapunovLeftRightMap {n R : Type*} [Fintype n] [CommSemiring R]
    (A X : Matrix n n R) : (lyapunovLeftRightMap A X)ᵀ = lyapunovLeftRightMap A Xᵀ := by
  simp only [lyapunovLeftRightMap_apply, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, add_comm]

/-- `Matrix.lyapunovLeftRightMap A` preserves matrix symmetry for every `A`. -/
theorem lyapunovLeftRightMap_isSymm {n R : Type*} [Fintype n] [CommSemiring R]
    {A X : Matrix n n R} (hX : X.IsSymm) : (lyapunovLeftRightMap A X).IsSymm := by
  rw [IsSymm, transpose_lyapunovLeftRightMap, hX.eq]

/-- The `R`-submodule of symmetric square matrices `{X : Matrix n n R | X.IsSymm}`. -/
def symMatrixSubmodule (n : Type*) (R : Type*) [Semiring R] : Submodule R (Matrix n n R) where
  carrier := {X | X.IsSymm}
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, IsSymm, Matrix.transpose_add, ha.eq, hb.eq]
  zero_mem' := by simp [IsSymm]
  smul_mem' _ _ ha := by rw [Set.mem_ofPred_eq, IsSymm, Matrix.transpose_smul, ha.eq]

theorem symMatrixSubmodule_def (n : Type*) (R : Type*) [Semiring R] :
    (symMatrixSubmodule n R : Set (Matrix n n R)) = {X | X.IsSymm} := rfl

@[simp, grind =]
theorem mem_symMatrixSubmodule_iff {n R : Type*} [Semiring R] {X : Matrix n n R} :
    X ∈ symMatrixSubmodule n R ↔ X.IsSymm := Iff.rfl

/-- Over a Hausdorff topological semiring, `symMatrixSubmodule n R` is topologically closed. -/
theorem isClosed_symMatrixSubmodule (n R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    IsClosed (symMatrixSubmodule n R : Set (Matrix n n R)) :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

/-- The asymmetric continuous-time Lyapunov operator as a continuous linear map. -/
def lyapunovLeftRightCLM {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toLinearMap := lyapunovLeftRightMap A
  cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)

theorem lyapunovLeftRightCLM_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (lyapunovLeftRightCLM A).toLinearMap = lyapunovLeftRightMap A := rfl

@[simp, grind =]
theorem lyapunovLeftRightCLM_apply {n : Type*} [Fintype n] (A X : Matrix n n ℝ) :
    lyapunovLeftRightCLM A X = A * X + X * Aᵀ := rfl

/-- The restriction of `Matrix.lyapunovLeftRightMap A` to `symMatrixSubmodule n R`. -/
def lyapunovSymMap {n R : Type*} [Fintype n] [CommSemiring R] (A : Matrix n n R) :
    symMatrixSubmodule n R →ₗ[R] symMatrixSubmodule n R :=
  (lyapunovLeftRightMap A).restrict fun _ hX ↦ lyapunovLeftRightMap_isSymm hX

theorem lyapunovSymMap_def {n R : Type*} [Fintype n] [CommSemiring R] (A : Matrix n n R) :
    lyapunovSymMap A =
      (lyapunovLeftRightMap A).restrict fun _ hX ↦ lyapunovLeftRightMap_isSymm hX := rfl

@[simp, grind =]
theorem coe_lyapunovSymMap_apply {n R : Type*} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (X : symMatrixSubmodule n R) :
    ((lyapunovSymMap A X : symMatrixSubmodule n R) : Matrix n n R) = A * X.val + X.val * Aᵀ := rfl

/-- The continuous restriction of `Matrix.lyapunovLeftRightCLM A` to `symMatrixSubmodule n ℝ`. -/
def lyapunovSymCLM {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ where
  toLinearMap := lyapunovSymMap A
  cont := Continuous.subtype_mk ((lyapunovLeftRightCLM A).continuous.comp continuous_subtypeVal) _

theorem lyapunovSymCLM_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (lyapunovSymCLM A).toLinearMap = lyapunovSymMap A := rfl

@[simp, grind =]
theorem coe_lyapunovSymCLM_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (X : symMatrixSubmodule n ℝ) :
    ((lyapunovSymCLM A X : symMatrixSubmodule n ℝ) : Matrix n n ℝ) = A * X.val + X.val * Aᵀ := rfl

/-- A linear operator `Φ` on symmetric matrices is **positive** if it preserves `PosSemidef`. -/
def IsPositiveSymOp {n : Type*} (Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ) : Prop :=
  ∀ X : symMatrixSubmodule n ℝ, X.val.PosSemidef → (Φ X).val.PosSemidef

theorem isPositiveSymOp_def {n : Type*}
    (Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ) :
    IsPositiveSymOp Φ = (∀ X : symMatrixSubmodule n ℝ, X.val.PosSemidef →
        (Φ X).val.PosSemidef) := rfl

@[simp, grind =]
theorem isPositiveSymOp_iff {n : Type*}
    {Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ} :
    IsPositiveSymOp Φ ↔ ∀ X : symMatrixSubmodule n ℝ, X.val.PosSemidef → (Φ X).val.PosSemidef :=
  Iff.rfl

/-- Composition of positive operators on symmetric matrices is positive. -/
theorem IsPositiveSymOp.comp {n : Type*}
    {Φ₁ Φ₂ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ}
    (h₁ : IsPositiveSymOp Φ₁) (h₂ : IsPositiveSymOp Φ₂) : IsPositiveSymOp (Φ₁.comp Φ₂) :=
  fun _ hX ↦ h₁ _ (h₂ _ hX)

/-- A linear operator `Φ` on `Matrix n n ℝ` is **positive** if it preserves `PosSemidef`. -/
def IsPositiveMatrixOp {n : Type*} (Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) : Prop :=
  ∀ X : Matrix n n ℝ, X.PosSemidef → (Φ X).PosSemidef

theorem isPositiveMatrixOp_def {n : Type*} (Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) :
    IsPositiveMatrixOp Φ = (∀ X : Matrix n n ℝ, X.PosSemidef → (Φ X).PosSemidef) := rfl

@[simp, grind =]
theorem isPositiveMatrixOp_iff {n : Type*} {Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} :
    IsPositiveMatrixOp Φ ↔ ∀ X : Matrix n n ℝ, X.PosSemidef → (Φ X).PosSemidef := Iff.rfl

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The completely positive Kraus operator `X ↦ ∑ k, N k * X * (N k)ᵀ` on `Matrix n n ℝ`. -/
def krausMap (N : m → Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun X := ∑ k : m, N k * X * (N k)ᵀ
  map_add' X Y := by simp_rw [Matrix.mul_add, Matrix.add_mul]; exact Finset.sum_add_distrib
  map_smul' c X := by
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

theorem krausMap_def (N : m → Matrix n n ℝ) :
    (krausMap N : Matrix n n ℝ → Matrix n n ℝ) = fun X ↦ ∑ k : m, N k * X * (N k)ᵀ := rfl

@[simp, grind =]
theorem krausMap_apply (N : m → Matrix n n ℝ) (X : Matrix n n ℝ) :
    krausMap N X = ∑ k : m, N k * X * (N k)ᵀ := rfl

/-- Transposition commutes with `Matrix.krausMap N`. -/
theorem transpose_krausMap (N : m → Matrix n n ℝ) (X : Matrix n n ℝ) :
    (krausMap N X)ᵀ = krausMap N Xᵀ := by
  simp only [krausMap_apply, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `Matrix.krausMap N` preserves matrix symmetry. -/
theorem krausMap_isSymm (N : m → Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (krausMap N X).IsSymm := by rw [IsSymm, transpose_krausMap, hX.eq]

/-- Every Kraus operator `Matrix.krausMap N` is positive on `Matrix n n ℝ`. -/
theorem isPositiveMatrixOp_krausMap (N : m → Matrix n n ℝ) : IsPositiveMatrixOp (krausMap N) :=
  fun X hX ↦ posSemidef_sum Finset.univ fun k _ ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same (N k)

/-- The restriction of `Matrix.krausMap N` to `symMatrixSubmodule n ℝ`. -/
def krausSymMap (N : m → Matrix n n ℝ) : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ :=
  (krausMap N).restrict fun _ hX ↦ krausMap_isSymm N hX

theorem krausSymMap_def (N : m → Matrix n n ℝ) :
    krausSymMap N = (krausMap N).restrict fun _ hX ↦ krausMap_isSymm N hX := rfl

@[simp, grind =]
theorem coe_krausSymMap_apply (N : m → Matrix n n ℝ) (X : symMatrixSubmodule n ℝ) :
    ((krausSymMap N X : symMatrixSubmodule n ℝ) : Matrix n n ℝ) =
      ∑ k : m, N k * X.val * (N k)ᵀ := rfl

/-- Every Kraus operator restricted to `symMatrixSubmodule n ℝ` is positive. -/
theorem isPositiveSymOp_krausSymMap (N : m → Matrix n n ℝ) : IsPositiveSymOp (krausSymMap N) :=
  fun X hX ↦ isPositiveMatrixOp_krausMap N X.val hX

/-- The continuous Kraus operator `X ↦ ∑ k, N k * X * (N k)ᵀ` on `Matrix n n ℝ`. -/
def krausCLM (N : m → Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap (krausMap N)

theorem krausCLM_def (N : m → Matrix n n ℝ) :
    krausCLM N = LinearMap.toContinuousLinearMap (krausMap N) := rfl

@[simp, grind =]
theorem krausCLM_apply (N : m → Matrix n n ℝ) (X : Matrix n n ℝ) :
    krausCLM N X = ∑ k : m, N k * X * (N k)ᵀ := rfl

/-- The continuous restriction of `Matrix.krausCLM N` to `symMatrixSubmodule n ℝ`. -/
def krausSymCLM (N : m → Matrix n n ℝ) : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ :=
  LinearMap.toContinuousLinearMap (krausSymMap N)

theorem krausSymCLM_def (N : m → Matrix n n ℝ) :
    krausSymCLM N = LinearMap.toContinuousLinearMap (krausSymMap N) := rfl

@[simp, grind =]
theorem coe_krausSymCLM_apply (N : m → Matrix n n ℝ) (X : symMatrixSubmodule n ℝ) :
    ((krausSymCLM N X : symMatrixSubmodule n ℝ) : Matrix n n ℝ) =
      ∑ k : m, N k * X.val * (N k)ᵀ := rfl

end BasicOperators

/-! ### 2. Hurwitz Operators, Complexification Decay, and Intertwining Transfer -/

section HurwitzOpGeneral

/-- A bounded real operator `T : E →L[ℝ] E` is a **Hurwitz operator** if every spectral value
`z ∈ spectrum ℂ T.complexify` satisfies `z.re < 0`. -/
def IsHurwitzOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) : Prop :=
  ∀ z ∈ spectrum ℂ T.complexify, z.re < 0

theorem isHurwitzOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    IsHurwitzOp T = (∀ z ∈ spectrum ℂ T.complexify, z.re < 0) := rfl

@[simp, grind =]
theorem isHurwitzOp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] E} :
    IsHurwitzOp T ↔ ∀ z ∈ spectrum ℂ T.complexify, z.re < 0 := Iff.rfl

private lemma complexify_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (t : ℝ) :
    (NormedSpace.exp (t • T)).complexify = NormedSpace.exp ((t : ℂ) • T.complexify) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
    .restrictScalars ℚ ℂ _
  rw [← ContinuousLinearMap.complexifyAlgHom_apply,
    NormedSpace.map_exp (ContinuousLinearMap.complexifyAlgHom E)
      ContinuousLinearMap.continuous_complexifyAlgHom,
    ContinuousLinearMap.complexifyAlgHom_apply]
  congr 1; ext z <;> simp

/-- Every Hurwitz operator is invertible in `E →L[ℝ] E`. -/
theorem IsHurwitzOp.isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : IsHurwitzOp T) : IsUnit T := by
  rw [← ContinuousLinearMap.isUnit_complexify_iff]
  by_contra hnot
  exact absurd (hT 0 (by
    rw [spectrum.mem_iff, map_zero, zero_sub]
    exact fun hu ↦ hnot (by simpa using hu.neg))) (by simp)

/-- Every Hurwitz operator on a finite-dimensional real normed space has uniform exponential
decay. -/
theorem IsHurwitzOp.exists_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (hT : IsHurwitzOp T) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • T)‖ ≤ K * Real.exp (-α * t) := by
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φ : (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) →ₐ[ℂ]
      Module.End ℂ (TauCeti.Complexification E) :=
    { toRingHom := ContinuousLinearMap.toLinearMapRingHom, commutes' := fun _ ↦ rfl }
  let q : Polynomial ℂ := minpoly ℂ (φ T.complexify)
  have hq : Polynomial.aeval T.complexify q = 0 := ContinuousLinearMap.coe_injective <| by
    have hmap : (Polynomial.aeval T.complexify q : Module.End ℂ (TauCeti.Complexification E)) =
        Polynomial.aeval (φ T.complexify) q := (Polynomial.aeval_algHom_apply φ T.complexify q).symm
    change (Polynomial.aeval T.complexify q : Module.End ℂ (TauCeti.Complexification E)) = 0
    rw [hmap]; exact minpoly.aeval ℂ _
  obtain ⟨K, α, hK, hα, hdecay⟩ := T.complexify.exists_norm_exp_smul_le_of_aeval_eq_zero' hq
    fun z hz ↦ hT z (by
      rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_isRoot hz)
  exact ⟨K, α, hK, hα, fun t ht ↦ by
    rw [← ContinuousLinearMap.norm_complexify, complexify_exp_smul]; exact hdecay t ht⟩

/-- Exponential decay `‖NormedSpace.exp (t • T)‖ ≤ K * Real.exp (-α * t)` (`α > 0`) on a
finite-dimensional real normed space implies `Matrix.IsHurwitzOp T`. -/
theorem isHurwitzOp_of_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} {K α : ℝ} (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • T)‖ ≤ K * Real.exp (-α * t)) :
    IsHurwitzOp T := by
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro z hz
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have hve : T.complexify v = z • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hpow_le : ∀ t : ℝ, 0 ≤ t → Real.exp (t * (z.re + α)) ≤ K := fun t ht ↦ by
    have heig : NormedSpace.exp ((t : ℂ) • T.complexify) v = NormedSpace.exp ((t : ℂ) * z) • v :=
      ((t : ℂ) • T.complexify).exp_apply_of_apply_eq_smul (by rw [smul_apply, hve, smul_smul])
    have hsc : ‖NormedSpace.exp ((t : ℂ) * z)‖ ≤ K * Real.exp (-α * t) :=
      le_of_mul_le_mul_right (calc
        ‖NormedSpace.exp ((t : ℂ) * z)‖ * ‖v‖ = ‖(NormedSpace.exp (t • T)).complexify v‖ := by
          rw [← norm_smul, ← heig, complexify_exp_smul]
        _ ≤ ‖(NormedSpace.exp (t • T)).complexify‖ * ‖v‖ :=
            (NormedSpace.exp (t • T)).complexify.le_opNorm v
        _ ≤ (K * Real.exp (-α * t)) * ‖v‖ := by
            rw [ContinuousLinearMap.norm_complexify]
            exact mul_le_mul_of_nonneg_right (hdecay t ht) hv_norm.le) hv_norm
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, show ((t : ℂ) * z).re = t * z.re by simp] at hsc
    calc Real.exp (t * (z.re + α)) = Real.exp (t * z.re) * Real.exp (α * t) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (K * Real.exp (-α * t)) * Real.exp (α * t) :=
          mul_le_mul_of_nonneg_right hsc (Real.exp_nonneg _)
      _ = K := by rw [mul_assoc, ← Real.exp_add]; simp
  by_contra hge; push Not at hge
  obtain ⟨t, htK, ht0⟩ := ((Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (by linarith : 0 < z.re + α))).eventually_gt_atTop K).and
    (eventually_ge_atTop (0 : ℝ)) |>.exists
  exact (not_le_of_gt htK) (hpow_le t ht0)

/-- An intertwining continuous linear map `ι : F →L[ℝ] E` intertwines operator exponentials. -/
theorem exp_smul_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ι : F →L[ℝ] E) {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F}
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) (t : ℝ) (x : F) :
    NormedSpace.exp (t • T_E) (ι x) = ι (NormedSpace.exp (t • T_F) x) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hpow : ∀ k : ℕ, ((t • T_E) ^ k) (ι x) = ι (((t • T_F) ^ k) x) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih,
        smul_apply, smul_apply, hcomm, map_smul]
  have hL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T_E)).mapL
    (ContinuousLinearMap.apply ℝ E (ι x))
  have hR := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T_F)).mapL
    (ContinuousLinearMap.apply ℝ F x)).mapL ι
  refine (hL.congr_fun fun k ↦ ?_).unique hR
  change ι (((k.factorial⁻¹ : ℝ) • ((t • T_F) ^ k)) x) =
    ((k.factorial⁻¹ : ℝ) • ((t • T_E) ^ k)) (ι x)
  rw [smul_apply, smul_apply, hpow k, map_smul]

/-- An injective real intertwiner pulls back the complexified spectrum. -/
theorem spectrum_subset_of_intertwine_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ι : F →L[ℝ] E) (hinj : Function.Injective ι)
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    spectrum ℂ T_F.complexify ⊆ spectrum ℂ T_E.complexify := by
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : FiniteDimensional ℝ (TauCeti.Complexification F) :=
    (TauCeti.Complexification.equivProd F).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification F) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  intro z hz
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz ⊢
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  let w : TauCeti.Complexification E := ⟨ι v.re, ι v.im⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hv.2 <| TauCeti.Complexification.ext
    (hinj (by simpa [w] using congrArg TauCeti.Complexification.re h0))
    (hinj (by simpa [w] using congrArg TauCeti.Complexification.im h0))
  have hw_eig : T_E.complexify w = z • w := by
    have hv_eq := Module.End.mem_eigenspace_iff.mp hv.1
    apply TauCeti.Complexification.ext
    · simpa [w, hcomm, map_sub, map_smul] using
        congrArg ι (congrArg TauCeti.Complexification.re hv_eq)
    · simpa [w, hcomm, map_add, map_smul] using
        congrArg ι (congrArg TauCeti.Complexification.im hv_eq)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hw_ne⟩

/-- An injective real intertwiner transfers `IsHurwitzOp` from `T_E` to `T_F`. -/
theorem isHurwitzOp_of_intertwine_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ι : F →L[ℝ] E) (hinj : Function.Injective ι)
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x))
    (hE : IsHurwitzOp T_E) : IsHurwitzOp T_F :=
  fun z hz ↦ hE z (spectrum_subset_of_intertwine_injective ι hinj hcomm hz)

/-- An injective real intertwiner bounds the complexified spectral radius of `T_F` by `T_E`. -/
theorem spectralRadius_le_of_intertwine_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ι : F →L[ℝ] E) (hinj : Function.Injective ι)
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    spectralRadius ℂ T_F.complexify ≤ spectralRadius ℂ T_E.complexify := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  exact iSup₂_le fun z hz ↦
    le_iSup₂_of_le z (spectrum_subset_of_intertwine_injective ι hinj hcomm hz) le_rfl

end HurwitzOpGeneral

/-! ### 3. Matrix-to-Lyapunov Hurwitz Equivalence and Resolvent Integrals -/

section LyapunovOperatorHurwitz

open scoped Matrix.Norms.L2Operator

private def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ where
  toFun M := v ⬝ᵥ M *ᵥ v
  map_add' M N := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)

private def transposeCLM {n : Type*} [Fintype n] : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_lyapunovLeftRightCLM_apply (A W : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • lyapunovLeftRightCLM A) W =
      NormedSpace.exp (t • A) * W * NormedSpace.exp (t • Aᵀ) := by
  let z : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A) * W * NormedSpace.exp (s • Aᵀ)
  have hz_cont : Continuous z := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hz_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (lyapunovLeftRightCLM A (z s)) (Set.Ici s) s := fun s _ ↦
    (hasDerivAt_exp_smul_mul_exp_smul_transpose A W s).hasDerivWithinAt
  simpa [z] using (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont.continuousOn
    hz_deriv ht).symm

private lemma isHurwitzOp_lyapunovLeftRightCLM_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : IsHurwitzOp (lyapunovLeftRightCLM A) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  refine isHurwitzOp_of_exp_decay (K := K ^ 2) (α := 2 * α) (by positivity) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦ ?_
  rw [exp_smul_lyapunovLeftRightCLM_apply A W ht]
  have hL := hdecay t ht
  have hR : ‖NormedSpace.exp (t • Aᵀ)‖ ≤ K * Real.exp (-α * t) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (t • A))).le.trans hL
  have hexp : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-(2 * α) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (t • A) * W * NormedSpace.exp (t • Aᵀ)‖
      ≤ ‖NormedSpace.exp (t • A)‖ * ‖W‖ * ‖NormedSpace.exp (t • Aᵀ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (K * Real.exp (-α * t)) * ‖W‖ * (K * Real.exp (-α * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR
          (norm_nonneg _) (by positivity)
    _ = K ^ 2 * Real.exp (-(2 * α) * t) * ‖W‖ := by rw [← hexp]; ring

private lemma isHurwitzStable_of_isHurwitzOp_lyapunovSymCLM {A : Matrix n n ℝ}
    (hL : IsHurwitzOp (lyapunovSymCLM A)) : A.IsHurwitzStable := by
  have : FiniteDimensional ℝ (TauCeti.Complexification (symMatrixSubmodule n ℝ)) :=
    (TauCeti.Complexification.equivProd _).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification (symMatrixSubmodule n ℝ)) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  let Z : Matrix n n ℂ := Matrix.vecMulVec v v
  have hZ_ne : Z ≠ 0 := fun h0 ↦ let ⟨i, hi⟩ := Function.ne_iff.mp hv
    hi (mul_self_eq_zero.mp (by
      simpa [Z, Matrix.vecMulVec_apply] using congrFun (congrFun h0 i) i))
  have hZ_symm : Zᵀ = Z := by ext i j; simp [Z, Matrix.vecMulVec_apply, mul_comm]
  let w : TauCeti.Complexification (symMatrixSubmodule n ℝ) :=
    ⟨⟨Matrix.of fun i j ↦ (Z i j).re,
        by ext i j; simpa using congrArg Complex.re (congrFun (congrFun hZ_symm i) j)⟩,
     ⟨Matrix.of fun i j ↦ (Z i j).im,
        by ext i j; simpa using congrArg Complex.im (congrFun (congrFun hZ_symm i) j)⟩⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hZ_ne <| by
    ext i j
    have hre := congrArg (fun M : symMatrixSubmodule n ℝ ↦ M.val i j)
      (congrArg TauCeti.Complexification.re h0)
    have him := congrArg (fun M : symMatrixSubmodule n ℝ ↦ M.val i j)
      (congrArg TauCeti.Complexification.im h0)
    exact Complex.ext (by simpa [w] using hre) (by simpa [w] using him)
  have hAZ : (A.map (algebraMap ℝ ℂ)) * Z + Z * (A.map (algebraMap ℝ ℂ))ᵀ = (2 * z) • Z := by
    ext i j; have hi := congrFun hAv i; have hj := congrFun hAv j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi hj
    have h1 : ∑ k, (A.map (algebraMap ℝ ℂ)) i k * (v k * v j) = z * v i * v j := by
      rw [← hi, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k, v i * v k * (A.map (algebraMap ℝ ℂ)) j k = v i * (z * v j) := by
      rw [← hj, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [Z, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, h2]; ring
  have hw_eig : (lyapunovSymCLM A).complexify w = (2 * z) • w := by
    apply TauCeti.Complexification.ext <;> apply Subtype.ext <;> ext i j
    · have hre := congrArg Complex.re (congrFun (congrFun hAZ i) j)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.transpose_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.add_re, Matrix.smul_apply,
        smul_eq_mul, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at hre
      simpa [w, Matrix.mul_apply] using hre
    · have him := congrArg Complex.im (congrFun (congrFun hAZ i) j)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.transpose_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.add_im,
        Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
      have him' : ∑ x, A i x * (Z x j).im + ∑ x, (Z i x).im * A j x =
          2 * z.im * (Z i j).re + 2 * z.re * (Z i j).im := by linarith
      simpa [w, Matrix.mul_apply] using him'
  have h2z_mem : 2 * z ∈ spectrum ℂ (lyapunovSymCLM A).complexify := by
    rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hw_eig, hw_ne⟩
  have hre : (2 * z).re = 2 * z.re := by simp
  linarith [hL (2 * z) h2z_mem]

/-- `lyapunovSymCLM A` is a Hurwitz operator if and only if `A` is Hurwitz stable. -/
theorem isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable (A : Matrix n n ℝ) :
    IsHurwitzOp (lyapunovSymCLM A) ↔ A.IsHurwitzStable :=
  ⟨isHurwitzStable_of_isHurwitzOp_lyapunovSymCLM, fun hA ↦
    isHurwitzOp_of_intertwine_injective (symMatrixSubmodule n ℝ).subtypeL Subtype.val_injective
      (fun _ ↦ rfl) (isHurwitzOp_lyapunovLeftRightCLM_of_isHurwitzStable hA)⟩

/-- `lyapunovLeftRightCLM A` is a Hurwitz operator if and only if `A` is Hurwitz stable. -/
theorem isHurwitzOp_lyapunovLeftRightCLM_iff_isHurwitzStable (A : Matrix n n ℝ) :
    IsHurwitzOp (lyapunovLeftRightCLM A) ↔ A.IsHurwitzStable :=
  ⟨fun hL ↦ (isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mp
    (isHurwitzOp_of_intertwine_injective (symMatrixSubmodule n ℝ).subtypeL Subtype.val_injective
      (fun _ ↦ rfl) hL),
    isHurwitzOp_lyapunovLeftRightCLM_of_isHurwitzStable⟩

/-- If `A` is Hurwitz stable, then `lyapunovLeftRightCLM A` is invertible. -/
theorem isUnit_lyapunovLeftRightCLM_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : IsUnit (lyapunovLeftRightCLM A) :=
  ((isHurwitzOp_lyapunovLeftRightCLM_iff_isHurwitzStable A).mpr hA).isUnit

/-- If `A` is Hurwitz stable, then `lyapunovSymCLM A` is invertible. -/
theorem isUnit_lyapunovSymCLM_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : IsUnit (lyapunovSymCLM A) :=
  ((isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mpr hA).isUnit

/-- **Integral formula for the inverse Lyapunov operator**: when `A` is Hurwitz stable,
`Ring.inverse (lyapunovLeftRightCLM A) W = -(∫ t in Set.Ici 0, exp (t • A) * W * exp (t • Aᵀ))`. -/
theorem ringInverse_lyapunovLeftRightCLM_eq_neg_integral {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (W : Matrix n n ℝ) :
    Ring.inverse (lyapunovLeftRightCLM A) W =
      -(∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • A) * W * NormedSpace.exp (t • Aᵀ)) := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  let f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A) * W * NormedSpace.exp (t • Aᵀ)
  have hf_int := hA.integrableOn_exp_smul_mul_exp_smul_transpose W
  have hlim_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (∫ t in Set.Ici (0 : ℝ), f t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf_int) tendsto_id
  have hftc : ∀ T : ℝ, lyapunovLeftRightCLM A (∫ t in (0 : ℝ)..T, f t) = f T - W := fun T ↦ by
    have hcont : Continuous f := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
        continuous_const).mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
    have hcomm := (lyapunovLeftRightCLM A).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 T)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T, HasDerivAt f (lyapunovLeftRightCLM A (f s)) s :=
      fun s _ ↦ hasDerivAt_exp_smul_mul_exp_smul_transpose A W s
    rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((lyapunovLeftRightCLM A).continuous.comp hcont).intervalIntegrable 0 T)]
    simp [f]
  have hLA := tendsto_nhds_unique
    (((lyapunovLeftRightCLM A).continuous.continuousAt.tendsto.comp hlim_int).congr hftc)
    (by simpa [f, Matrix.zero_mul, Matrix.mul_zero, zero_sub] using
      ((hA.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        hA.transpose.tendsto_exp_smul_atTop_zero).sub tendsto_const_nhds)
  have hneg : lyapunovLeftRightCLM A (-(∫ t in Set.Ici (0 : ℝ), f t)) = W := by
    rw [map_neg, hLA, neg_neg]
  have hinv := congrArg
    (fun g : Matrix n n ℝ →L[ℝ] Matrix n n ℝ ↦ g (-(∫ t in Set.Ici (0 : ℝ), f t)))
    (Ring.inverse_mul_cancel (lyapunovLeftRightCLM A)
      (isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hA))
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self, hneg]
    at hinv
  exact hinv

/-- For Hurwitz-stable `A` and symmetric `W`, `Ring.inverse (lyapunovSymCLM A) W` agrees with
`Ring.inverse (lyapunovLeftRightCLM A) W.1`. -/
theorem coe_ringInverse_lyapunovSymCLM_eq {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (W : symMatrixSubmodule n ℝ) :
    ((Ring.inverse (lyapunovSymCLM A) W : symMatrixSubmodule n ℝ) : Matrix n n ℝ) =
      Ring.inverse (lyapunovLeftRightCLM A) W.val := by
  have hL : lyapunovLeftRightCLM A (Ring.inverse (lyapunovSymCLM A) W).val = W.val := by
    simpa [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun g : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ ↦ (g W).val)
        (Ring.mul_inverse_cancel (lyapunovSymCLM A) (isUnit_lyapunovSymCLM_of_isHurwitzStable hA))
  have hinv := congrArg
    (fun g : Matrix n n ℝ →L[ℝ] Matrix n n ℝ ↦ g (Ring.inverse (lyapunovSymCLM A) W).val)
    (Ring.inverse_mul_cancel (lyapunovLeftRightCLM A)
      (isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hA))
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self, hL]
    at hinv
  exact hinv.symm

/-- For Hurwitz-stable `A`, `-Ring.inverse (lyapunovSymCLM A)` is positive on symmetric matrices. -/
theorem isPositiveSymOp_neg_ringInverse_lyapunovSymCLM {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    IsPositiveSymOp (-(Ring.inverse (lyapunovSymCLM A))).toLinearMap := fun X hX ↦ by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  change (-(Ring.inverse (lyapunovSymCLM A) X)).val.PosSemidef
  rw [Submodule.coe_neg, coe_ringInverse_lyapunovSymCLM_eq hA X,
    ringInverse_lyapunovLeftRightCLM_eq_neg_integral hA X.val, neg_neg]
  let f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A) * X.val * NormedSpace.exp (t • Aᵀ)
  have hf_int := hA.integrableOn_exp_smul_mul_exp_smul_transpose X.val
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hT : (∫ t in Set.Ici (0 : ℝ), f t)ᵀ = ∫ t in Set.Ici (0 : ℝ), f t := by
      change transposeCLM (∫ t in Set.Ici (0 : ℝ), f t) = _
      rw [← (transposeCLM (n := n)).integral_comp_comm hf_int]
      exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by
        change (f t)ᵀ = f t
        simp only [f, Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul,
          Matrix.transpose_transpose, Matrix.mul_assoc, X.property.eq]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT
  · rw [star_trivial, show v ⬝ᵥ (∫ t in Set.Ici (0 : ℝ), f t) *ᵥ v =
      quadFormCLM v (∫ t in Set.Ici (0 : ℝ), f t) from rfl,
      ← (quadFormCLM v).integral_comp_comm hf_int]
    refine setIntegral_nonneg measurableSet_Ici fun t _ ↦ ?_
    have hconj : NormedSpace.exp (t • Aᵀ) = (NormedSpace.exp (t • A))ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
        Matrix.transpose_smul]
    simpa [quadFormCLM, f, hconj, star_trivial] using
      (hX.mul_mul_conjTranspose_same (NormedSpace.exp (t • A))).dotProduct_mulVec_nonneg v

end LyapunovOperatorHurwitz

end Matrix
