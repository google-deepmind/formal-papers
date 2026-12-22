/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Hermitian–Einstein Curvature Contractions and the Kobayashi–Hitchin Subbundle Trace Inequality

Pointwise Kähler curvature contractions, Hermitian–Einstein endomorphisms and connections,
tensor-product and dual Hermitian–Einstein factor algebra, and Kobayashi's subbundle curvature-trace
deficit formula and holomorphic orthogonal splitting criterion on smooth Hermitian vector bundles.

## Main declarations

- `LinearMap.kahlerContraction`, `LinearMap.IsHermitianEinsteinOp`,
  `LinearMap.inner_kahlerContraction_eq`, `LinearMap.im_inner_kahlerContraction_self`,
  `LinearMap.IsHermitianEinsteinOp.trace_eq`, `factor_eq_re_trace_div`,
  `eq_of_isHermitianEinsteinOp`, `LinearMap.tensorCurvatureOp`, `LinearMap.dualCurvatureOp`
- `CovariantDerivative.kahlerCurvatureContraction`, `kahlerSubbundleCurvatureContraction`,
  `CovariantDerivative.IsHermitianEinsteinAt`,
  `CovariantDerivative.IsHermitianCompatible.re_inner_kahlerSubbundleCurvatureContraction_eq`,
  `re_inner_kahlerSubbundleCurvatureContraction_eq_two_mul`,
  `avg_re_inner_kahlerSubbundleCurvatureContraction_eq`,
  `avg_re_inner_kahlerSubbundleCurvatureContraction_le`,
  `avg_re_inner_kahlerSubbundleCurvatureContraction_eq_iff`
- `TauCeti.exists_nontrivial_hermitianEinsteinOp_witnesses`,
  `TauCeti.exists_nontrivial_hermitianEinsteinAt_and_kobayashi_witnesses`
-/

@[expose] public section

open Bundle ContinuousLinearMap FiberBundle TauCeti VectorField
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

noncomputable section

namespace LinearMap

section KahlerContractionDefs
variable {ι T W : Type*} [Fintype ι] [AddCommMonoid T] [Module ℝ T]
  [AddCommMonoid W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- Hermitian Kähler contraction `i Λ_{J_T, e} Ω = ∑ α, i • Ω (e α) (J_T (e α))`. -/
def kahlerContraction (J_T : T →ₗ[ℝ] T) (e : ι → T) (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    W →ₗ[ℂ] W := ∑ α : ι, Complex.I • Ω (e α) (J_T (e α))

/-- Definitional formula for `LinearMap.kahlerContraction`. -/
theorem kahlerContraction_def (J_T : T →ₗ[ℝ] T) (e : ι → T) (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContraction J_T e Ω = ∑ α : ι, Complex.I • Ω (e α) (J_T (e α)) := rfl

/-- Pointwise evaluation of `LinearMap.kahlerContraction` on a vector `w : W`. -/
@[simp, grind =] theorem kahlerContraction_apply (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) (w : W) :
    kahlerContraction J_T e Ω w = ∑ α : ι, Complex.I • Ω (e α) (J_T (e α)) w := by
  simp [kahlerContraction_def, LinearMap.sum_apply]

/-- The Hermitian Kähler contraction of the zero curvature operator vanishes. -/
@[simp] theorem kahlerContraction_zero (J_T : T →ₗ[ℝ] T) (e : ι → T) :
    kahlerContraction J_T e (0 : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) = 0 := by simp [kahlerContraction_def]

/-- Additivity of `LinearMap.kahlerContraction` in the curvature operator `Ω`. -/
theorem kahlerContraction_add (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω₁ Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContraction J_T e (Ω₁ + Ω₂) =
      kahlerContraction J_T e Ω₁ + kahlerContraction J_T e Ω₂ := by
  ext w; simp [kahlerContraction_apply, smul_add, Finset.sum_add_distrib]

/-- Real scalar linearity of `LinearMap.kahlerContraction` in the curvature operator `Ω`. -/
theorem kahlerContraction_smul (J_T : T →ₗ[ℝ] T) (e : ι → T) (r : ℝ)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContraction J_T e (r • Ω) = r • kahlerContraction J_T e Ω := by
  ext w; simp only [kahlerContraction_apply, LinearMap.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← algebraMap_smul ℂ r (Ω (e α) (J_T (e α)) w),
      ← algebraMap_smul ℂ r (Complex.I • Ω (e α) (J_T (e α)) w), smul_comm]

/-- Bundled `ℝ`-linear map sending `Ω` to its Hermitian Kähler contraction `i Λ_{J_T, e} Ω`. -/
def kahlerContractionLinearMap (J_T : T →ₗ[ℝ] T) (e : ι → T) :
    (T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) →ₗ[ℝ] (W →ₗ[ℂ] W) :=
  { toFun := kahlerContraction J_T e, map_add' := kahlerContraction_add J_T e,
    map_smul' := kahlerContraction_smul J_T e }

/-- Pointwise evaluation of `LinearMap.kahlerContractionLinearMap`. -/
@[simp, grind =] theorem kahlerContractionLinearMap_apply (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContractionLinearMap J_T e Ω = kahlerContraction J_T e Ω := rfl

/-- An `ℝ`-bilinear curvature operator `Ω` is *Hermitian–Einstein with factor `γ ∈ ℝ`* relative to
`(J_T, e)` if `kahlerContraction J_T e Ω = (γ : ℂ) • LinearMap.id`. -/
def IsHermitianEinsteinOp (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) (γ : ℝ) : Prop :=
  kahlerContraction J_T e Ω = (γ : ℂ) • LinearMap.id

/-- Definitional equality for `LinearMap.IsHermitianEinsteinOp`. -/
theorem isHermitianEinsteinOp_def (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) (γ : ℝ) :
    IsHermitianEinsteinOp J_T e Ω γ = (kahlerContraction J_T e Ω = (γ : ℂ) • LinearMap.id) := rfl

/-- Unpacked equivalence for `LinearMap.IsHermitianEinsteinOp`. -/
@[simp, grind =] theorem isHermitianEinsteinOp_iff {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} :
    IsHermitianEinsteinOp J_T e Ω γ ↔ kahlerContraction J_T e Ω = (γ : ℂ) • LinearMap.id := Iff.rfl

/-- Pointwise evaluation of a Hermitian–Einstein curvature operator `Ω` on any `w : W`. -/
theorem IsHermitianEinsteinOp.kahlerContraction_apply_eq {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} (h : IsHermitianEinsteinOp J_T e Ω γ) (w : W) :
    kahlerContraction J_T e Ω w = (γ : ℂ) • w := by simpa using LinearMap.congr_fun h w

/-- The zero curvature operator is Hermitian–Einstein with factor `0`. -/
theorem isHermitianEinsteinOp_zero (J_T : T →ₗ[ℝ] T) (e : ι → T) :
    IsHermitianEinsteinOp J_T e (0 : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) 0 := by
  simp [IsHermitianEinsteinOp]

/-- Sum of two Hermitian–Einstein curvature operators adds their Einstein factors. -/
theorem IsHermitianEinsteinOp.add {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω₁ Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ₁ γ₂ : ℝ}
    (h₁ : IsHermitianEinsteinOp J_T e Ω₁ γ₁) (h₂ : IsHermitianEinsteinOp J_T e Ω₂ γ₂) :
    IsHermitianEinsteinOp J_T e (Ω₁ + Ω₂) (γ₁ + γ₂) := by
  rw [isHermitianEinsteinOp_iff, kahlerContraction_add, h₁, h₂, Complex.ofReal_add, add_smul]

/-- Real scalar multiple of a Hermitian–Einstein curvature operator scales its Einstein factor. -/
theorem IsHermitianEinsteinOp.smul {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} (r : ℝ) (h : IsHermitianEinsteinOp J_T e Ω γ) :
    IsHermitianEinsteinOp J_T e (r • Ω) (r * γ) := by
  rw [isHermitianEinsteinOp_iff, kahlerContraction_smul, h,
    ← algebraMap_smul ℂ r ((γ : ℂ) • (LinearMap.id : W →ₗ[ℂ] W)), Complex.coe_algebraMap,
    smul_smul, Complex.ofReal_mul]
end KahlerContractionDefs

section KahlerContractionGroup
variable {ι T W : Type*} [Fintype ι] [AddCommMonoid T] [Module ℝ T]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- Negation equivariance of `LinearMap.kahlerContraction` in `Ω`. -/
theorem kahlerContraction_neg (J_T : T →ₗ[ℝ] T) (e : ι → T) (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContraction J_T e (-Ω) = -kahlerContraction J_T e Ω := by
  ext w; simp [kahlerContraction_apply, Finset.sum_neg_distrib]

/-- Subtraction equivariance of `LinearMap.kahlerContraction` in `Ω`. -/
theorem kahlerContraction_sub (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω₁ Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) :
    kahlerContraction J_T e (Ω₁ - Ω₂) =
      kahlerContraction J_T e Ω₁ - kahlerContraction J_T e Ω₂ := by
  ext w; simp [kahlerContraction_apply, smul_sub, Finset.sum_sub_distrib]
end KahlerContractionGroup

section SelfAdjoint
variable {ι T W : Type*} [Fintype ι] [AddCommMonoid T] [Module ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Self-adjointness of `kahlerContraction`**: if `Ω u v` is skew-Hermitian on `W` for every
`u, v : T`, then `kahlerContraction J_T e Ω` is Hermitian self-adjoint on `W`. -/
theorem inner_kahlerContraction_eq (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (hskew : ∀ u v (w₁ w₂ : W), ⟪Ω u v w₁, w₂⟫_ℂ + ⟪w₁, Ω u v w₂⟫_ℂ = 0) (w₁ w₂ : W) :
    ⟪kahlerContraction J_T e Ω w₁, w₂⟫_ℂ = ⟪w₁, kahlerContraction J_T e Ω w₂⟫_ℂ := by
  simp only [kahlerContraction_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [inner_smul_left, inner_smul_right, Complex.conj_I,
      eq_neg_of_add_eq_zero_left (hskew (e α) (J_T (e α)) w₁ w₂), neg_mul_neg]

/-- **Real diagonal expectation of `kahlerContraction`**: if `Ω u v` is skew-Hermitian on `W` for
every `u, v : T`, then `⟪kahlerContraction J_T e Ω w, w⟫_ℂ` has zero imaginary part. -/
theorem im_inner_kahlerContraction_self (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (hskew : ∀ u v (w₁ w₂ : W), ⟪Ω u v w₁, w₂⟫_ℂ + ⟪w₁, Ω u v w₂⟫_ℂ = 0) (w : W) :
    (⟪kahlerContraction J_T e Ω w, w⟫_ℂ).im = 0 := by
  have h1 : (starRingEnd ℂ) ⟪kahlerContraction J_T e Ω w, w⟫_ℂ =
      ⟪w, kahlerContraction J_T e Ω w⟫_ℂ := inner_conj_symm w (kahlerContraction J_T e Ω w)
  exact Complex.conj_eq_iff_im.mp (h1.trans (inner_kahlerContraction_eq J_T e Ω hskew w w).symm)
end SelfAdjoint

section TraceFactor
variable {ι T W : Type*} [Fintype ι] [AddCommMonoid T] [Module ℝ T]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- **Hermitian–Einstein trace identity**: on finite-dimensional `W`, `IsHermitianEinsteinOp`
with factor `γ ∈ ℝ` implies `tr_ℂ (i Λ_{J_T, e} Ω) = (finrank ℂ W) * γ`. -/
theorem IsHermitianEinsteinOp.trace_eq [FiniteDimensional ℂ W] {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} (h : IsHermitianEinsteinOp J_T e Ω γ) :
    LinearMap.trace ℂ W (kahlerContraction J_T e Ω) = ((Module.finrank ℂ W : ℝ) * γ : ℂ) := by
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]; push_cast; ring

/-- **Complex trace-factor recovery** under `0 < Module.finrank ℂ W`. -/
theorem IsHermitianEinsteinOp.coe_factor_eq_inv_finrank_mul_trace [FiniteDimensional ℂ W]
    (hr : 0 < Module.finrank ℂ W) {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} (h : IsHermitianEinsteinOp J_T e Ω γ) :
    (γ : ℂ) = (Module.finrank ℂ W : ℂ)⁻¹ * LinearMap.trace ℂ W (kahlerContraction J_T e Ω) := by
  have hr_ne : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [h.trace_eq]; push_cast; exact (inv_mul_cancel_left₀ hr_ne (γ : ℂ)).symm

/-- **Real trace-factor formula** `γ = Re(tr_ℂ (i Λ Ω)) / finrank ℂ W` for positive rank. -/
theorem IsHermitianEinsteinOp.factor_eq_re_trace_div [FiniteDimensional ℂ W]
    (hr : 0 < Module.finrank ℂ W) {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ : ℝ} (h : IsHermitianEinsteinOp J_T e Ω γ) :
    γ = (LinearMap.trace ℂ W (kahlerContraction J_T e Ω)).re / (Module.finrank ℂ W : ℝ) := by
  have hr_ne : (Module.finrank ℂ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [h.trace_eq, Complex.mul_re, hr_ne]

/-- **Uniqueness of the Hermitian–Einstein factor** on any `[Nontrivial W]` complex module. -/
theorem IsHermitianEinsteinOp.eq_of_isHermitianEinsteinOp [Nontrivial W] {J_T : T →ₗ[ℝ] T}
    {e : ι → T} {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ₁ γ₂ : ℝ}
    (h₁ : IsHermitianEinsteinOp J_T e Ω γ₁) (h₂ : IsHermitianEinsteinOp J_T e Ω γ₂) : γ₁ = γ₂ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have heq := (h₁.kahlerContraction_apply_eq w).symm.trans (h₂.kahlerContraction_apply_eq w)
  have hsub : ((γ₁ : ℂ) - (γ₂ : ℂ)) • w = 0 := by rwa [sub_smul, sub_eq_zero]
  exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw))

/-- **Uniqueness of the Hermitian–Einstein factor** under positive finite complex rank. -/
theorem IsHermitianEinsteinOp.eq_of_finrank_pos [FiniteDimensional ℂ W]
    (hr : 0 < Module.finrank ℂ W) {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)} {γ₁ γ₂ : ℝ}
    (h₁ : IsHermitianEinsteinOp J_T e Ω γ₁) (h₂ : IsHermitianEinsteinOp J_T e Ω γ₂) : γ₁ = γ₂ :=
  (h₁.factor_eq_re_trace_div hr).trans (h₂.factor_eq_re_trace_div hr).symm
end TraceFactor

section TensorAndDualAlgebra
variable {ι T W₁ W₂ : Type*} [Fintype ι] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

private theorem tensorMap_smul_id_add (r : ℝ) (f : W₁ →ₗ[ℂ] W₁) (g : W₂ →ₗ[ℂ] W₂) :
    TensorProduct.map (r • f) LinearMap.id + TensorProduct.map LinearMap.id (r • g) =
      r • (TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id g) :=
  TensorProduct.ext' fun w₁ w₂ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [← algebraMap_smul ℂ r (f w₁), ← algebraMap_smul ℂ r (g w₂),
      ← TensorProduct.smul_tmul' (R := ℂ) (algebraMap ℝ ℂ r) (f w₁) w₂,
      TensorProduct.tmul_smul (R := ℂ) (algebraMap ℝ ℂ r) w₁ (g w₂), ← smul_add, algebraMap_smul]

/-- **Tensor-product curvature operator** `Ω₁(u, v) ⊗ id_{W₂} + id_{W₁} ⊗ Ω₂(u, v)`. -/
def tensorCurvatureOp (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁))
    (Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W₂ →ₗ[ℂ] W₂)) :
    T →ₗ[ℝ] T →ₗ[ℝ] (W₁ ⊗[ℂ] W₂ →ₗ[ℂ] W₁ ⊗[ℂ] W₂) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ TensorProduct.map (Ω₁ u v) LinearMap.id + TensorProduct.map LinearMap.id (Ω₂ u v))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, TensorProduct.map_add_left,
        TensorProduct.map_add_right]; abel)
    (fun r u v ↦ by simp only [map_smul, LinearMap.smul_apply]; exact tensorMap_smul_id_add r _ _)
    (fun _ _ _ ↦ by
      simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]; abel)
    (fun r u v ↦ by simp only [map_smul]; exact tensorMap_smul_id_add r _ _)

/-- Pointwise formula for `LinearMap.tensorCurvatureOp`. -/
@[simp, grind =] theorem tensorCurvatureOp_apply (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁))
    (Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W₂ →ₗ[ℂ] W₂)) (u v : T) :
    tensorCurvatureOp Ω₁ Ω₂ u v =
      TensorProduct.map (Ω₁ u v) LinearMap.id + TensorProduct.map LinearMap.id (Ω₂ u v) := rfl

/-- Action of `LinearMap.tensorCurvatureOp` on a pure tensor `w₁ ⊗ₜ[ℂ] w₂`. -/
theorem tensorCurvatureOp_tmul (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁))
    (Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W₂ →ₗ[ℂ] W₂)) (u v : T) (w₁ : W₁) (w₂ : W₂) :
    tensorCurvatureOp Ω₁ Ω₂ u v (w₁ ⊗ₜ[ℂ] w₂) =
      Ω₁ u v w₁ ⊗ₜ[ℂ] w₂ + w₁ ⊗ₜ[ℂ] Ω₂ u v w₂ := rfl

/-- Hermitian Kähler contraction of `tensorCurvatureOp Ω₁ Ω₂` splits as a derivation sum. -/
theorem kahlerContraction_tensorCurvatureOp (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)) (Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W₂ →ₗ[ℂ] W₂)) :
    kahlerContraction J_T e (tensorCurvatureOp Ω₁ Ω₂) =
      TensorProduct.map (kahlerContraction J_T e Ω₁) LinearMap.id +
        TensorProduct.map LinearMap.id (kahlerContraction J_T e Ω₂) :=
  TensorProduct.ext' fun w₁ w₂ ↦ by
    simp [kahlerContraction_apply, smul_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- **Tensor-product Hermitian–Einstein factor law**: factors `γ₁` and `γ₂` add to `γ₁ + γ₂`. -/
theorem IsHermitianEinsteinOp.tensorCurvatureOp {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)} {Ω₂ : T →ₗ[ℝ] T →ₗ[ℝ] (W₂ →ₗ[ℂ] W₂)} {γ₁ γ₂ : ℝ}
    (h₁ : IsHermitianEinsteinOp J_T e Ω₁ γ₁) (h₂ : IsHermitianEinsteinOp J_T e Ω₂ γ₂) :
    IsHermitianEinsteinOp J_T e (LinearMap.tensorCurvatureOp Ω₁ Ω₂) (γ₁ + γ₂) := by
  rw [isHermitianEinsteinOp_iff, kahlerContraction_tensorCurvatureOp, h₁, h₂,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id,
    Complex.ofReal_add, add_smul]

/-- **Dual curvature operator** `Ω₁^∨(u, v)(λ) = -(λ ∘ₗ Ω₁(u, v))` on `Module.Dual ℂ W₁`. -/
def dualCurvatureOp (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)) :
    T →ₗ[ℝ] T →ₗ[ℝ] (Module.Dual ℂ W₁ →ₗ[ℂ] Module.Dual ℂ W₁) :=
  Ω₁.compr₂ (-(Module.Dual.transpose (R := ℂ)).restrictScalars ℝ)

/-- Definitional formula for `LinearMap.dualCurvatureOp`. -/
theorem dualCurvatureOp_def (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)) (u v : T) :
    dualCurvatureOp Ω₁ u v = -Module.Dual.transpose (Ω₁ u v) := rfl

/-- Pointwise action of `LinearMap.dualCurvatureOp` on a dual functional `φ : Module.Dual ℂ W₁`. -/
@[simp, grind =] theorem dualCurvatureOp_apply (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)) (u v : T)
    (φ : Module.Dual ℂ W₁) : dualCurvatureOp Ω₁ u v φ = -(φ ∘ₗ Ω₁ u v) := rfl

/-- Hermitian Kähler contraction of `dualCurvatureOp Ω₁` is `-transpose (kahlerContraction Ω₁)`. -/
theorem kahlerContraction_dualCurvatureOp (J_T : T →ₗ[ℝ] T) (e : ι → T)
    (Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)) :
    kahlerContraction J_T e (dualCurvatureOp Ω₁) =
      -Module.Dual.transpose (kahlerContraction J_T e Ω₁) := by
  ext φ w; simp [kahlerContraction_apply, Module.Dual.transpose_apply, map_sum,
    Finset.sum_neg_distrib]

/-- **Dual Hermitian–Einstein factor law**: factor `γ₁` negates to `-γ₁` on `Module.Dual ℂ W₁`. -/
theorem IsHermitianEinsteinOp.dualCurvatureOp {J_T : T →ₗ[ℝ] T} {e : ι → T}
    {Ω₁ : T →ₗ[ℝ] T →ₗ[ℝ] (W₁ →ₗ[ℂ] W₁)} {γ₁ : ℝ} (h₁ : IsHermitianEinsteinOp J_T e Ω₁ γ₁) :
    IsHermitianEinsteinOp J_T e (LinearMap.dualCurvatureOp Ω₁) (-γ₁) := by
  have happ := h₁.kahlerContraction_apply_eq
  rw [isHermitianEinsteinOp_iff, kahlerContraction_dualCurvatureOp]
  ext φ w; simp [Module.Dual.transpose_apply, happ w]
end TensorAndDualAlgebra
end LinearMap

namespace CovariantDerivative
section BundleDefs
variable {ι E H M F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- Fiberwise Hermitian Kähler curvature contraction
`(i Λ_{j, e} F_∇)(σ)(x) = ∑ α, i • F_∇(e α, j(e α)) σ x` of `cov` along `(j, e)`. -/
def kahlerCurvatureContraction (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (x : M) : V x :=
  ∑ α : ι, Complex.I • cov.curvatureOperator (e α) (fun y ↦ j y (e α y)) σ x

/-- Definitional formula for `CovariantDerivative.kahlerCurvatureContraction`. -/
theorem kahlerCurvatureContraction_def (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (cov : CovariantDerivative I F V) (σ : Π x : M, V x) :
    cov.kahlerCurvatureContraction j e σ =
      fun x ↦ ∑ α : ι, Complex.I • cov.curvatureOperator (e α) (fun y ↦ j y (e α y)) σ x := rfl

/-- Pointwise evaluation of `CovariantDerivative.kahlerCurvatureContraction` at `x : M`. -/
@[simp, grind =] theorem kahlerCurvatureContraction_apply (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (x : M) :
    cov.kahlerCurvatureContraction j e σ x =
      ∑ α : ι, Complex.I • cov.curvatureOperator (e α) (fun y ↦ j y (e α y)) σ x := rfl

/-- Fiberwise Hermitian Kähler contraction of `subbundleCurvature P cov` along `(j, e)`. -/
def kahlerSubbundleCurvatureContraction (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (P : Π x : M, V x →L[ℂ] V x)
    (cov : CovariantDerivative I F V) (σ : Π x : M, V x) (x : M) : V x :=
  ∑ α : ι, Complex.I • subbundleCurvature P cov (e α) (fun y ↦ j y (e α y)) σ x

/-- Definitional formula for `CovariantDerivative.kahlerSubbundleCurvatureContraction`. -/
theorem kahlerSubbundleCurvatureContraction_def (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (P : Π x : M, V x →L[ℂ] V x)
    (cov : CovariantDerivative I F V) (σ : Π x : M, V x) :
    kahlerSubbundleCurvatureContraction j e P cov σ =
      fun x ↦ ∑ α : ι, Complex.I • subbundleCurvature P cov (e α) (fun y ↦ j y (e α y)) σ x := rfl

/-- Pointwise evaluation of `CovariantDerivative.kahlerSubbundleCurvatureContraction` at `x : M`. -/
@[simp, grind =] theorem kahlerSubbundleCurvatureContraction_apply
    (j : SmoothAlmostComplexStructure I M) (e : ι → Π x : M, TangentSpace I x)
    (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V) (σ : Π x : M, V x) (x : M) :
    kahlerSubbundleCurvatureContraction j e P cov σ x =
      ∑ α : ι, Complex.I • subbundleCurvature P cov (e α) (fun y ↦ j y (e α y)) σ x := rfl

/-- A connection `cov` is *Hermitian–Einstein with factor `γ ∈ ℝ` at `x ∈ M`* relative to `(j, e)`
if `cov.kahlerCurvatureContraction j e σ x = (γ : ℂ) • σ x` for every smooth section `σ`. -/
def IsHermitianEinsteinAt (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (cov : CovariantDerivative I F V) (γ : ℝ) (x : M) : Prop :=
  ∀ ⦃σ : Π y : M, V y⦄, CMDiff ∞ (T% σ) → cov.kahlerCurvatureContraction j e σ x = (γ : ℂ) • σ x

/-- Definitional equality for `CovariantDerivative.IsHermitianEinsteinAt`. -/
theorem isHermitianEinsteinAt_def (j : SmoothAlmostComplexStructure I M)
    (e : ι → Π x : M, TangentSpace I x) (cov : CovariantDerivative I F V) (γ : ℝ) (x : M) :
    cov.IsHermitianEinsteinAt j e γ x =
      (∀ ⦃σ : Π y : M, V y⦄, CMDiff ∞ (T% σ) →
        cov.kahlerCurvatureContraction j e σ x = (γ : ℂ) • σ x) := rfl

/-- Unpacked equivalence for `CovariantDerivative.IsHermitianEinsteinAt`. -/
@[simp, grind =] theorem isHermitianEinsteinAt_iff {j : SmoothAlmostComplexStructure I M}
    {e : ι → Π x : M, TangentSpace I x} {cov : CovariantDerivative I F V} {γ : ℝ} {x : M} :
    cov.IsHermitianEinsteinAt j e γ x ↔ ∀ ⦃σ : Π y : M, V y⦄, CMDiff ∞ (T% σ) →
      cov.kahlerCurvatureContraction j e σ x = (γ : ℂ) • σ x := Iff.rfl

/-- Elimination lemma for `CovariantDerivative.IsHermitianEinsteinAt` on a smooth section `σ`. -/
theorem IsHermitianEinsteinAt.apply_eq {j : SmoothAlmostComplexStructure I M}
    {e : ι → Π x : M, TangentSpace I x} {cov : CovariantDerivative I F V} {γ : ℝ} {x : M}
    (h : cov.IsHermitianEinsteinAt j e γ x) {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    cov.kahlerCurvatureContraction j e σ x = (γ : ℂ) • σ x := h hσ
end BundleDefs

section KobayashiSubbundleTrace
variable {ι E H M F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsHermitianCompatible) {P : Π x : M, V x →L[ℂ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
  (hidem : ∀ x u, P x (P x u) = P x u)
  (hsymm : ∀ x (u w : V x), inner ℂ (P x u) w = inner ℂ u (P x w))
  (j : SmoothAlmostComplexStructure I M)
  {e : ι → Π x : M, TangentSpace I x} (he : ∀ α, CMDiff ∞ (T% (e α)))
include hcov hP hidem hsymm he

/-- **Kobayashi–Griffiths contracted subbundle curvature (`2 * ∑ ‖β(e_α)‖²` form)**. -/
theorem IsHermitianCompatible.re_inner_kahlerSubbundleCurvatureContraction_eq_two_mul
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) {x : M}
    (hhol : ∀ α, secondFundamentalForm P cov (fun y ↦ j y (e α y)) σ x =
      Complex.I • secondFundamentalForm P cov (e α) σ x) :
    (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov σ x) (σ x)).re =
      (inner ℂ (cov.kahlerCurvatureContraction j e σ x) (σ x)).re -
        2 * ∑ α : ι, ‖secondFundamentalForm P cov (e α) σ x‖ ^ 2 := by
  have hsum : inner ℂ (kahlerSubbundleCurvatureContraction j e P cov σ x) (σ x) =
      inner ℂ (cov.kahlerCurvatureContraction j e σ x) (σ x) -
        ∑ α : ι, (2 : ℂ) * (‖secondFundamentalForm P cov (e α) σ x‖ : ℂ) ^ 2 := by
    rw [kahlerSubbundleCurvatureContraction_apply, kahlerCurvatureContraction_apply,
      sum_inner, sum_inner, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦
      hcov.inner_I_smul_subbundleCurvature_eq hP hidem hsymm j (he α) hσ hPσ (hhol α)
  have heq := congrArg Complex.re hsum; rw [Complex.sub_re, Complex.re_sum] at heq
  have hre : (∑ α : ι, ((2 : ℂ) * (‖secondFundamentalForm P cov (e α) σ x‖ : ℂ) ^ 2).re) =
      2 * ∑ α : ι, ‖secondFundamentalForm P cov (e α) σ x‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_; norm_cast
  rwa [hre] at heq

/-- **Kobayashi–Griffiths contracted subbundle curvature (symmetric `(e_α, j e_α)` form)**. -/
theorem IsHermitianCompatible.re_inner_kahlerSubbundleCurvatureContraction_eq
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) {x : M}
    (hhol : ∀ α, secondFundamentalForm P cov (fun y ↦ j y (e α y)) σ x =
      Complex.I • secondFundamentalForm P cov (e α) σ x) :
    (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov σ x) (σ x)).re =
      (inner ℂ (cov.kahlerCurvatureContraction j e σ x) (σ x)).re -
        ∑ α : ι, (‖secondFundamentalForm P cov (e α) σ x‖ ^ 2 +
          ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) σ x‖ ^ 2) := by
  rw [hcov.re_inner_kahlerSubbundleCurvatureContraction_eq_two_mul hP hidem hsymm j he hσ hPσ hhol]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [hhol α, norm_smul, Complex.norm_I, one_mul, two_mul]

/-- **Kobayashi–Hitchin subbundle curvature-trace deficit identity**. -/
theorem IsHermitianCompatible.avg_re_inner_kahlerSubbundleCurvatureContraction_eq
    {κ : Type*} [Fintype κ] [Nonempty κ] {γ : ℝ} {x : M} (hHE : cov.IsHermitianEinsteinAt j e γ x)
    {s : κ → Π y : M, V y} (hs : ∀ b, CMDiff ∞ (T% (s b))) (hPs : ∀ b y, P y (s b y) = s b y)
    (hunit : ∀ b, ‖s b x‖ = 1) (hhol : ∀ b α,
      secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x =
        Complex.I • secondFundamentalForm P cov (e α) (s b) x) :
    (1 / (Fintype.card κ : ℝ)) *
        ∑ b : κ, (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov (s b) x) (s b x)).re =
      γ - (1 / (Fintype.card κ : ℝ)) * ∑ b : κ, ∑ α : ι,
        (‖secondFundamentalForm P cov (e α) (s b) x‖ ^ 2 +
          ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x‖ ^ 2) := by
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (b : κ) :
      (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov (s b) x) (s b x)).re =
        γ - ∑ α : ι, (‖secondFundamentalForm P cov (e α) (s b) x‖ ^ 2 +
          ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x‖ ^ 2) := by
    rw [hcov.re_inner_kahlerSubbundleCurvatureContraction_eq hP hidem hsymm j he
      (hs b) (hPs b) (hhol b), hHE.apply_eq (hs b), inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, hunit b]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne]

/-- **Kobayashi–Hitchin subbundle curvature-trace inequality** (`≤ γ`). -/
theorem IsHermitianCompatible.avg_re_inner_kahlerSubbundleCurvatureContraction_le
    {κ : Type*} [Fintype κ] [Nonempty κ] {γ : ℝ} {x : M} (hHE : cov.IsHermitianEinsteinAt j e γ x)
    {s : κ → Π y : M, V y} (hs : ∀ b, CMDiff ∞ (T% (s b))) (hPs : ∀ b y, P y (s b y) = s b y)
    (hunit : ∀ b, ‖s b x‖ = 1) (hhol : ∀ b α,
      secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x =
        Complex.I • secondFundamentalForm P cov (e α) (s b) x) :
    (1 / (Fintype.card κ : ℝ)) *
        ∑ b : κ, (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov (s b) x) (s b x)).re ≤
      γ := by
  rw [hcov.avg_re_inner_kahlerSubbundleCurvatureContraction_eq hP hidem hsymm j he hHE hs hPs
    hunit hhol]
  have hnonneg : 0 ≤ (1 / (Fintype.card κ : ℝ)) * ∑ b : κ, ∑ α : ι,
      (‖secondFundamentalForm P cov (e α) (s b) x‖ ^ 2 +
        ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun α _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- **Kobayashi–Hitchin equality and second-fundamental-form vanishing criterion**. -/
theorem IsHermitianCompatible.avg_re_inner_kahlerSubbundleCurvatureContraction_eq_iff
    {κ : Type*} [Fintype κ] [Nonempty κ] {γ : ℝ} {x : M} (hHE : cov.IsHermitianEinsteinAt j e γ x)
    {s : κ → Π y : M, V y} (hs : ∀ b, CMDiff ∞ (T% (s b))) (hPs : ∀ b y, P y (s b y) = s b y)
    (hunit : ∀ b, ‖s b x‖ = 1) (hhol : ∀ b α,
      secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x =
        Complex.I • secondFundamentalForm P cov (e α) (s b) x) :
    (1 / (Fintype.card κ : ℝ)) *
        ∑ b : κ, (inner ℂ (kahlerSubbundleCurvatureContraction j e P cov (s b) x) (s b x)).re =
      γ ↔ ∀ (b : κ) (α : ι), secondFundamentalForm P cov (e α) (s b) x = 0 ∧
        secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x = 0 := by
  rw [hcov.avg_re_inner_kahlerSubbundleCurvatureContraction_eq hP hidem hsymm j he hHE hs hPs
    hunit hhol]
  have hpos : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun h b α ↦ ?_, fun h ↦ ?_⟩
  · have hmul0 : (1 / (Fintype.card κ : ℝ)) * ∑ b' : κ, ∑ α' : ι,
        (‖secondFundamentalForm P cov (e α') (s b') x‖ ^ 2 +
          ‖secondFundamentalForm P cov (fun y ↦ j y (e α' y)) (s b') x‖ ^ 2) = 0 := by linarith
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp
        ((mul_eq_zero.mp hmul0).resolve_left hpos.ne') b (Finset.mem_univ b)
    have hα0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hb0 α (Finset.mem_univ α)
    have h1 : ‖secondFundamentalForm P cov (e α) (s b) x‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖secondFundamentalForm P cov (e α) (s b) x‖,
        sq_nonneg ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x‖]
    have h2 : ‖secondFundamentalForm P cov (fun y ↦ j y (e α y)) (s b) x‖ ^ 2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rw [Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun α _ ↦ by
      rw [(h b α).1, (h b α).2, norm_zero]; ring, mul_zero, sub_zero]
end KobayashiSubbundleTrace
end CovariantDerivative

namespace TauCeti
open CovariantDerivative SmoothAlmostComplexStructure _root_.LinearMap
open scoped TauCeti.ComplexManifold
private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private noncomputable abbrev trivCov₂ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) E₂

private noncomputable def complexStdJ : ℂ →ₗ[ℝ] ℂ := DistribSMul.toLinearMap ℝ ℂ Complex.I

private noncomputable def mkSkewBilin (A : E₂ →ₗ[ℂ] E₂) : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] (E₂ →ₗ[ℂ] E₂) :=
  let reL := Complex.reCLM.toLinearMap; let imL := Complex.imCLM.toLinearMap
  reL.smulRight (imL.smulRight (-Complex.I • A)) - imL.smulRight (reL.smulRight (-Complex.I • A))

/-- `[Nontrivial]` positive and negative witnesses for `LinearMap.IsHermitianEinsteinOp`, trace
recovery, tensor-product curvature, and dual curvature on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_nontrivial_hermitianEinsteinOp_witnesses :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      (∃ (J_T : ℂ →ₗ[ℝ] ℂ) (e : Fin 2 → ℂ)
          (Ω_pos Ω_neg :
            ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
        (∀ u, J_T (J_T u) = -u) ∧
        (∀ u v (w₁ w₂ : EuclideanSpace ℂ (Fin 2)),
          ⟪Ω_pos u v w₁, w₂⟫_ℂ + ⟪w₁, Ω_pos u v w₂⟫_ℂ = 0) ∧
        IsHermitianEinsteinOp J_T e Ω_pos 6 ∧
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) (kahlerContraction J_T e Ω_pos) = 12 ∧
        IsHermitianEinsteinOp J_T e (tensorCurvatureOp Ω_pos Ω_pos) 12 ∧
        IsHermitianEinsteinOp J_T e (dualCurvatureOp Ω_pos) (-6) ∧
        (∀ u v (w₁ w₂ : EuclideanSpace ℂ (Fin 2)),
          ⟪Ω_neg u v w₁, w₂⟫_ℂ + ⟪w₁, Ω_neg u v w₂⟫_ℂ = 0) ∧
        ∀ γ : ℝ, ¬ IsHermitianEinsteinOp J_T e Ω_neg γ) := by
  let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := by simp [e₀]
  have he₁_ne : e₁ ≠ 0 := by simp [e₁]
  let frame : Fin 2 → ℂ := ![1, Complex.I]
  let p₀ : E₂ →ₗ[ℂ] E₂ := ((ℂ ∙ e₀).starProjection).toLinearMap
  let Ω_pos := mkSkewBilin (((3 : ℝ) : ℂ) • LinearMap.id); let Ω_neg := mkSkewBilin p₀
  have hJ : ∀ u : ℂ, complexStdJ (complexStdJ u) = -u := fun u ↦ by
    change Complex.I • (Complex.I • u) = -u; rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hmk (A : E₂ →ₗ[ℂ] E₂) (u v : ℂ) (w : E₂) :
      mkSkewBilin A u v w = ((u.re * v.im - u.im * v.re : ℝ) : ℂ) • (-Complex.I • A w) := by
    change u.re • (v.im • (-Complex.I • A w)) - u.im • (v.re • (-Complex.I • A w)) = _
    rw [smul_smul, smul_smul, ← sub_smul, ← algebraMap_smul ℂ (u.re * v.im - u.im * v.re)]
    rfl
  have hskew_mk (A : E₂ →ₗ[ℂ] E₂) (hA : ∀ w₁ w₂ : E₂, ⟪A w₁, w₂⟫_ℂ = ⟪w₁, A w₂⟫_ℂ)
      (u v : ℂ) (w₁ w₂ : E₂) :
      ⟪mkSkewBilin A u v w₁, w₂⟫_ℂ + ⟪w₁, mkSkewBilin A u v w₂⟫_ℂ = 0 := by
    rw [hmk, hmk, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      Complex.conj_ofReal, map_neg, Complex.conj_I, hA w₁ w₂]; ring
  have hcontr (A : E₂ →ₗ[ℂ] E₂) :
      kahlerContraction complexStdJ frame (mkSkewBilin A) = (2 : ℂ) • A :=
    LinearMap.ext fun w ↦ by
      rw [kahlerContraction_apply, Fin.sum_univ_two, LinearMap.smul_apply, hmk, hmk]
      have h0 : ((frame 0).re * (complexStdJ (frame 0)).im -
          (frame 0).im * (complexStdJ (frame 0)).re : ℝ) = 1 := by simp [frame, complexStdJ]
      have h1 : ((frame 1).re * (complexStdJ (frame 1)).im -
          (frame 1).im * (complexStdJ (frame 1)).re : ℝ) = 1 := by simp [frame, complexStdJ]
      rw [h0, h1, Complex.ofReal_one, one_smul, ← mul_smul, ← two_smul ℂ]; norm_num
  have hHE_pos : IsHermitianEinsteinOp complexStdJ frame Ω_pos 6 := by
    rw [isHermitianEinsteinOp_iff, hcontr, smul_smul]; norm_num
  have htr : LinearMap.trace ℂ E₂ (kahlerContraction complexStdJ frame Ω_pos) = 12 := by
    rw [hHE_pos.trace_eq, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  refine ⟨⟨⟨0, e₀, he₀_ne.symm⟩⟩, complexStdJ, frame, Ω_pos, Ω_neg, hJ,
    hskew_mk _ (fun _ _ ↦ by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]),
    hHE_pos, htr,
    by simpa only [(by norm_num : (6 : ℝ) + 6 = 12)] using hHE_pos.tensorCurvatureOp hHE_pos,
    hHE_pos.dualCurvatureOp,
    hskew_mk p₀ (fun w₁ w₂ ↦ Submodule.inner_starProjection_left_eq_right (ℂ ∙ e₀) w₁ w₂),
    fun γ hHE_neg ↦ ?_⟩
  rw [isHermitianEinsteinOp_iff, hcontr] at hHE_neg
  have h0 := LinearMap.congr_fun hHE_neg e₀; have h1 := LinearMap.congr_fun hHE_neg e₁
  have hp0 : p₀ e₀ = e₀ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)
  have hp1 : p₀ e₁ = 0 := by
    have horth : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
    change (ℂ ∙ e₀).starProjection e₁ = 0; simp [Submodule.starProjection_singleton, horth]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, hp0, hp1, smul_zero] at h0 h1
  have hγ0 : (γ : ℂ) = 0 := (smul_eq_zero.mp h1.symm).resolve_right he₁_ne
  rw [hγ0, zero_smul] at h0; exact (smul_eq_zero.mp h0).elim (by norm_num) he₀_ne

private noncomputable def selfAdjointOneForm (L : E₂ →L[ℂ] E₂) (z : ℂ) :
    Bundle.Trivial ℂ E₂ z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ E₂ z :=
  z.re • ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ E₂ Complex.imCLM).comp
    (((-Complex.I) • L).restrictScalars ℝ))

private theorem selfAdjointOneForm_apply (L : E₂ →L[ℂ] E₂) (z : ℂ) (u : E₂)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    selfAdjointOneForm L z u v = (z.re * (v : ℂ).im) • ((-Complex.I) • L u) := by
  change z.re • ((v : ℂ).im • ((-Complex.I) • L u)) = _; rw [mul_smul]

private instance instContMDiffSelfAdjointOneForm (L : E₂ →L[ℂ] E₂) :
    ContMDiffCovariantDerivative (trivCov₂.addOneForm (selfAdjointOneForm L)) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    let _ : FiniteDimensional ℝ E₂ := Module.Finite.trans ℂ E₂
    rw [contMDiffOn_univ] at hσ ⊢
    have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] E₂)) ∞
        (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] E₂)
          (E := fun w : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) w →L[ℝ] Bundle.Trivial ℂ E₂ w)
          z (trivCov₂ σ z)) :=
      contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hσ.contMDiffOn)
    have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E₂) ∞ σ := fun w ↦ by
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using (hσ.of_le (by simp)) w
    let Φ : ℂ → (ℂ →L[ℝ] E₂) := fun z ↦ selfAdjointOneForm L z (σ z)
    have hΦ : ContDiff ℝ ∞ Φ := contDiff_clm_apply_iff.mpr fun v ↦ by
      have hv : (fun z : ℂ ↦ Φ z v) = fun z : ℂ ↦ (z.re * v.im) • ((-Complex.I) • L (σ z)) :=
        funext fun z ↦ selfAdjointOneForm_apply L z (σ z) v
      rw [hv]; exact (Complex.reCLM.contDiff.mul contDiff_const).smul
        ((L.restrictScalars ℝ).contDiff.comp hf.contDiff |>.const_smul _)
    exact h1.add_section fun z ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
      hΦ.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ by
        refine ContinuousLinearMap.ext fun _ ↦ ?_
        simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
          TangentBundle.symmL_model_space]; rfl⟩

private theorem isChern_and_contraction_selfAdjointOneForm (L : E₂ →L[ℂ] E₂)
    (hL : ∀ u w : E₂, inner ℂ (L u) w = inner ℂ u (L w)) :
    let cov := trivCov₂.addOneForm (selfAdjointOneForm L)
    let j := ofComplexManifold ℂ ℂ
    let e : Fin 1 → Π w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w := fun _ _ ↦ (1 : ℂ)
    cov.IsChernConnection j (fun σ z ↦ j.zeroOnePart (cov σ z)) ∧
      ∀ (z : ℂ) ⦃σ : Π w : ℂ, Bundle.Trivial ℂ E₂ w⦄,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂)) ∞
          (fun w ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) w (σ w)) →
        cov.kahlerCurvatureContraction j e σ z = L (σ z) := by
  intro cov j e; have htriv := isChernConnection_trivial_euclideanTwo
  refine ⟨?_, fun z σ hσ ↦ ?_⟩
  · rw [isChernConnection_iff, isComplexConnection_iff, isHermitianCompatible_iff]
    refine ⟨fun σ z hσ ↦ ContinuousLinearMap.ext fun w ↦ ?_,
      fun z σ τ hσ hτ v ↦ ?_, fun _ _ _ ↦ rfl⟩
    · rw [CovariantDerivative.addOneForm_apply, smul_apply, CovariantDerivative.addOneForm_apply,
        add_apply, add_apply, htriv.isComplexConnection.complex_I_smul hσ, smul_apply, smul_add]
      congr 1; simp only [selfAdjointOneForm_apply, Pi.smul_apply, map_smul]
      rw [smul_comm Complex.I (z.re * (w : ℂ).im), smul_comm Complex.I (-Complex.I)]
    · rw [CovariantDerivative.addOneForm_apply, CovariantDerivative.addOneForm_apply,
        add_apply, add_apply, htriv.isHermitianCompatible.mvfderiv_inner_eq hσ hτ v,
        inner_add_left, inner_add_right]
      set t : ℝ := z.re * (v : ℂ).im
      have hskew : inner ℂ (t • ((-Complex.I) • L (σ z))) (τ z) +
          inner ℂ (σ z) (t • ((-Complex.I) • L (τ z))) = 0 := by
        rw [← algebraMap_smul ℂ t ((-Complex.I) • L (σ z)),
          ← algebraMap_smul ℂ t ((-Complex.I) • L (τ z)), Complex.coe_algebraMap,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          Complex.conj_ofReal, map_neg, Complex.conj_I, hL (σ z) (τ z)]; ring
      rw [selfAdjointOneForm_apply, selfAdjointOneForm_apply]; linear_combination -hskew
  · rw [kahlerCurvatureContraction_apply, Fin.sum_univ_one]; set X := e 0
    have hX : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% X) := fun _ ↦ by
      rw [contMDiffAt_section_iff]; simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    have hjX : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (fun w ↦ j w (X w))) :=
      j.contMDiff_apply (b := _root_.id) hX
    have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E₂) ∞ σ := fun w ↦ by
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hσ w
    have hXσ := (trivCov₂.contMDiff_apply hX hσ).mdifferentiable (by simp) z
    have hjXσ := (trivCov₂.contMDiff_apply hjX hσ).mdifferentiable (by simp) z
    have hAX : (fun y : ℂ ↦ selfAdjointOneForm L y (σ y) (X y)) = fun _ ↦ 0 := funext fun y ↦ by
      rw [selfAdjointOneForm_apply]; change (y.re * (1 : ℂ).im) • _ = 0; simp
    have hj_apply (y : ℂ) : (j y (X y) : ℂ) = Complex.I := by
      simpa only [smul_eq_mul, mul_one] using ofComplexManifold_apply (E := ℂ) y (1 : ℂ)
    have hAY : (fun y : ℂ ↦ selfAdjointOneForm L y (σ y) (j y (X y))) =
        fun y ↦ y.re • ((-Complex.I) • L (σ y)) := funext fun y ↦ by
      rw [selfAdjointOneForm_apply, hj_apply y, Complex.I_im, mul_one]
    have hAX_md : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂))
        (fun y ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) y
          (selfAdjointOneForm L y (σ y) (X y))) z := by
      simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, hAX] using (mdifferentiableAt_const (c := (0 : E₂)))
    have hAY_sm : ContDiff ℝ ∞ (fun y : ℂ ↦ y.re • ((-Complex.I) • L (σ y))) :=
      Complex.reCLM.contDiff.smul ((L.restrictScalars ℝ).contDiff.comp hf.contDiff |>.const_smul _)
    have hAY_md : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂))
        (fun y ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) y
          (selfAdjointOneForm L y (σ y) (j y (X y)))) z := by
      simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, hAY] using hAY_sm.contMDiff.mdifferentiable (by simp) z
    have htriv_curv : trivCov₂.curvatureOperator X (fun w ↦ j w (X w)) σ z = 0 := by
      let _ : IsManifold 𝓘(ℝ, ℂ) (minSmoothness ℝ 2) ℂ :=
        IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
      have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := 𝓘(ℝ, ℂ)) (F := E₂) (n := 2)
        ((hf.of_le (m := 2) (by simp)).contMDiffAt) (by rw [minSmoothness_of_isRCLikeNormedField])
        (hX.mdifferentiable (by simp) z) (hjX.mdifferentiable (by simp) z)
      simp only [curvatureOperator_apply, CovariantDerivative.trivial_apply]; rw [hcomm]; abel
    rw [curvatureOperator_addOneForm trivCov₂ (selfAdjointOneForm L) hXσ hjXσ hAX_md hAY_md,
      htriv_curv, hAX, hAY, show mlieBracket 𝓘(ℝ, ℂ) X (fun w ↦ j w (X w)) z = 0 by
        rw [funext hj_apply]; exact mlieBracket_const_model_space (𝕜 := ℝ) (F := ℂ) 1 Complex.I z]
    have hderivAY : trivCov₂ (fun y : ℂ ↦ y.re • ((-Complex.I) • L (σ y))) z (X z) =
        (-Complex.I) • L (σ z) + z.re • ((-Complex.I) • L (trivCov₂ σ z (X z))) := by
      let M_op : E₂ →L[ℝ] E₂ := ((-Complex.I) • L).restrictScalars ℝ
      have h1 : HasFDerivAt (fun y : ℂ ↦ y.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
      have h3 : HasFDerivAt (fun y : ℂ ↦ M_op (σ y)) (M_op.comp (fderiv ℝ σ z)) z :=
        M_op.hasFDerivAt.comp z (hf.mdifferentiable (by simp) z).differentiableAt.hasFDerivAt
      have hd : fderiv ℝ (fun y : ℂ ↦ y.re • M_op (σ y)) z (1 : ℂ) =
          M_op (σ z) + z.re • M_op (fderiv ℝ σ z (1 : ℂ)) := by
        change fderiv ℝ ((fun y : ℂ ↦ y.re) • fun y : ℂ ↦ M_op (σ y)) z (1 : ℂ) = _
        rw [(h1.smul h3).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.one_re, one_smul]
        exact add_comm _ _
      rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
        TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]; exact hd
    have hzero0 : trivCov₂ (fun _ : ℂ ↦ (0 : E₂)) z (j z (X z)) = 0 := by
      rw [CovariantDerivative.trivial_apply, mvfderiv_const, zero_apply]
    have hAXz (u : E₂) : selfAdjointOneForm L z u (X z) = 0 := by
      rw [selfAdjointOneForm_apply]; change (z.re * (1 : ℂ).im) • _ = 0; simp
    have hAYz (u : E₂) : selfAdjointOneForm L z u (j z (X z)) = z.re • ((-Complex.I) • L u) := by
      rw [selfAdjointOneForm_apply, hj_apply z, Complex.I_im, mul_one]
    rw [hderivAY, hzero0, ContinuousLinearMap.map_zero, sub_zero, zero_add, sub_zero,
      hAXz (trivCov₂ σ z (j z (X z))), hAXz (selfAdjointOneForm L z (σ z) (j z (X z))),
      hAXz (σ z), ContinuousLinearMap.map_zero, zero_apply, sub_self, add_zero,
      hAYz (trivCov₂ σ z (X z)), zero_sub, add_neg_cancel_right, ← mul_smul]; norm_num

private theorem starProj_smooth {s : ℂ → E₂} (hs : ContDiff ℝ ∞ s) (hne : ∀ z, s z ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂ →L[ℝ] E₂)) ∞
      (fun z ↦ TotalSpace.mk' (E₂ →L[ℝ] E₂)
        (E := fun w : ℂ ↦ Bundle.Trivial ℂ E₂ w →L[ℝ] Bundle.Trivial ℂ E₂ w)
        z (((ℂ ∙ s z).starProjection).restrictScalars ℝ)) ∧
    (∀ z u, (ℂ ∙ s z).starProjection ((ℂ ∙ s z).starProjection u) = (ℂ ∙ s z).starProjection u) ∧
    (∀ z (u w : E₂), inner ℂ ((ℂ ∙ s z).starProjection u) w =
      inner ℂ u ((ℂ ∙ s z).starProjection w)) ∧
    (∀ z, (ℂ ∙ s z).starProjection (s z) = s z) :=
  ⟨contMDiff_starProjection_span_singleton hs hne,
    fun z u ↦ DFunLike.congr_fun (ℂ ∙ s z).isIdempotentElem_starProjection.eq u,
    fun z u w ↦ Submodule.inner_starProjection_left_eq_right (ℂ ∙ s z) u w,
    fun z ↦ Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self (s z))⟩

/-- `[Nontrivial]` bundle-level witnesses on `Bundle.Trivial ℂ (EuclideanSpace ℂ (Fin 2))`
realizing nonzero-factor `IsHermitianEinsteinAt` connections (with both holomorphic-splitting
equality `= γ` and strict subbundle curvature-trace decrease `< γ`) and a non-Hermitian–Einstein
Chern connection failing `IsHermitianEinsteinAt` for every `γ : ℝ`. -/
theorem exists_nontrivial_hermitianEinsteinAt_and_kobayashi_witnesses :
    let F₂ := EuclideanSpace ℂ (Fin 2)
    let j := ofComplexManifold ℂ ℂ
    let e : Fin 1 → Π w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w := fun _ _ ↦ (1 : ℂ)
    Nontrivial ℂ ∧ Nontrivial F₂ ∧
      (∃ cov_pos : CovariantDerivative 𝓘(ℝ, ℂ) F₂ (Bundle.Trivial ℂ F₂),
        ContMDiffCovariantDerivative cov_pos ∞ ∧
        cov_pos.IsChernConnection j (fun σ z ↦ j.zeroOnePart (cov_pos σ z)) ∧
        cov_pos.IsHermitianEinsteinAt j e 3 0 ∧ ¬ cov_pos.IsHermitianEinsteinAt j e 0 0 ∧
        (∃ (P_split P_twist : Π _ : ℂ, F₂ →L[ℂ] F₂) (s_split s_twist : Fin 1 → ℂ → F₂),
          (∀ b, ‖s_split b 0‖ = 1) ∧ (∀ b z, P_split z (s_split b z) = s_split b z) ∧
          (1 / (Fintype.card (Fin 1) : ℝ)) *
              ∑ b : Fin 1, (inner ℂ (kahlerSubbundleCurvatureContraction j e P_split cov_pos
                (s_split b) 0) (s_split b 0)).re = 3 ∧
          (∀ b, ‖s_twist b 0‖ = 1) ∧ (∀ b z, P_twist z (s_twist b z) = s_twist b z) ∧
          (1 / (Fintype.card (Fin 1) : ℝ)) *
              ∑ b : Fin 1, (inner ℂ (kahlerSubbundleCurvatureContraction j e P_twist cov_pos
                (s_twist b) 0) (s_twist b 0)).re < 3)) ∧
      (∃ cov_neg : CovariantDerivative 𝓘(ℝ, ℂ) F₂ (Bundle.Trivial ℂ F₂),
        cov_neg.IsChernConnection j (fun σ z ↦ j.zeroOnePart (cov_neg σ z)) ∧
        ∀ γ : ℝ, ¬ cov_neg.IsHermitianEinsteinAt j e γ 0) := by
  intro F₂ j e
  let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
  have h01 : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by simp [e₀]
  have he₁_ne : e₁ ≠ 0 := by simp [e₁]
  have hc (u : E₂) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂)) ∞
      (fun z : ℂ ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) z u) := fun _ ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using contMDiffAt_const
  have he_sm : ∀ α : Fin 1, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (e α)) := fun _ _ ↦ by
    rw [contMDiffAt_section_iff]; simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  let L₃ : E₂ →L[ℂ] E₂ := ((3 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E₂
  let cov_pos := trivCov₂.addOneForm (selfAdjointOneForm L₃)
  obtain ⟨hChern3, hCurv3⟩ := isChern_and_contraction_selfAdjointOneForm L₃ (fun _ _ ↦ by
    simp only [L₃, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal])
  have hHE3 : cov_pos.IsHermitianEinsteinAt j e 3 0 := fun _ hσ ↦ hCurv3 0 hσ
  have hnotHE0 : ¬ cov_pos.IsHermitianEinsteinAt j e 0 0 := fun h0 ↦ by
    have eq0 := (hHE3.apply_eq (hc e₀)).symm.trans (h0.apply_eq (hc e₀))
    rw [Complex.ofReal_zero, zero_smul] at eq0
    exact (smul_eq_zero.mp eq0).elim (by norm_num) he₀_ne
  let p₀ : E₂ →L[ℂ] E₂ := (ℂ ∙ e₀).starProjection
  let P_split : Π _ : ℂ, E₂ →L[ℂ] E₂ := fun _ ↦ p₀; let s_split : Fin 1 → ℂ → E₂ := fun _ _ ↦ e₀
  rcases starProj_smooth (s := fun _ ↦ e₀) contDiff_const (fun _ ↦ he₀_ne)
    with ⟨hP_split, hid_sp, hsym_sp, hPs_sp0⟩
  have hβ_sp : ∀ (b : Fin 1) (X : Π w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w),
      secondFundamentalForm P_split cov_pos X (s_split b) 0 = 0 := fun _ X ↦ by
    rw [secondFundamentalForm_apply, show (fun y ↦ P_split y e₀) = fun _ ↦ e₀ from funext hPs_sp0,
      CovariantDerivative.addOneForm_apply, add_apply, CovariantDerivative.trivial_apply,
      mvfderiv_const, zero_apply, zero_add, selfAdjointOneForm_apply, Complex.zero_re, zero_mul,
      zero_smul, map_zero]
  have hcomp3 := hChern3.isHermitianCompatible
  have heq_split : (1 / (Fintype.card (Fin 1) : ℝ)) *
      ∑ b : Fin 1, (inner ℂ (kahlerSubbundleCurvatureContraction j e P_split cov_pos
        (s_split b) 0) (s_split b 0)).re = 3 := by
    rw [hcomp3.avg_re_inner_kahlerSubbundleCurvatureContraction_eq_iff
      hP_split hid_sp hsym_sp j he_sm hHE3 (fun _ ↦ hc e₀) (fun _ ↦ hPs_sp0)
      (fun _ ↦ he₀_norm) (fun b α ↦ by rw [hβ_sp b, hβ_sp b, smul_zero])]
    exact fun b α ↦ ⟨hβ_sp b (e α), hβ_sp b (fun y ↦ j y (e α y))⟩
  let s_raw : ℂ → E₂ := fun z ↦ e₀ + z • e₁
  have hs_raw_sm : ContDiff ℝ ∞ s_raw := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hs_raw_ne : ∀ z : ℂ, s_raw z ≠ 0 := fun z h ↦ by
    have h0 : (s_raw z).ofLp 0 = 1 := by
      change (e₀ + z • e₁).ofLp 0 = 1; rw [PiLp.add_apply, PiLp.smul_apply]; simp [e₀, e₁]
    simp [h] at h0
  let P_twist : Π _ : ℂ, E₂ →L[ℂ] E₂ := fun z ↦ (ℂ ∙ s_raw z).starProjection
  let s_twist : Fin 1 → ℂ → E₂ := fun _ ↦ s_raw
  rcases starProj_smooth hs_raw_sm hs_raw_ne with ⟨hP_twist, hid_tw, hsym_tw, hPs_tw0⟩
  have hs_tw_sm : ∀ b : Fin 1, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂)) ∞
      (fun z ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) z (s_twist b z)) := fun _ _ ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply, s_twist] using hs_raw_sm.contMDiff.contMDiffAt
  have hs_tw_unit : ∀ b : Fin 1, ‖s_twist b 0‖ = 1 := fun _ ↦ by
    change ‖e₀ + (0 : ℂ) • e₁‖ = 1; rw [zero_smul, add_zero]; exact he₀_norm
  have hderiv_s (v : TangentSpace 𝓘(ℝ, ℂ) 0) :
      cov_pos s_raw 0 v = @HSMul.hSMul ℂ E₂ E₂ inferInstance v e₁ := by
    have hd : HasFDerivAt s_raw ((ContinuousLinearMap.id ℝ ℂ).smulRight e₁) 0 := by
      simpa [s_raw] using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const e₁
    rw [CovariantDerivative.addOneForm_apply, add_apply, CovariantDerivative.trivial_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv, selfAdjointOneForm_apply, Complex.zero_re,
      zero_mul, zero_smul, add_zero]; rfl
  have hp_tw_e₁ : P_twist 0 e₁ = 0 := by
    change (ℂ ∙ (e₀ + (0 : ℂ) • e₁)).starProjection e₁ = 0
    rw [zero_smul, add_zero, Submodule.starProjection_singleton, h01, zero_div, zero_smul]
  have hβ_tw_e0 : secondFundamentalForm P_twist cov_pos (e 0) s_raw 0 = e₁ := by
    rw [secondFundamentalForm_apply, funext hPs_tw0, hderiv_s (e 0 0)]
    change (ContinuousLinearMap.id ℂ E₂ - P_twist 0) ((1 : ℂ) • e₁) = e₁
    rw [one_smul, sub_apply, ContinuousLinearMap.id_apply, hp_tw_e₁, sub_zero]
  have hβ_tw_je0 : secondFundamentalForm P_twist cov_pos (fun y ↦ j y (e 0 y)) s_raw 0 =
      Complex.I • e₁ := by
    have hj0 : @HSMul.hSMul ℂ E₂ E₂ inferInstance (j 0 (e 0 0)) e₁ = Complex.I • e₁ := by
      have h : (j 0 (e 0 0) : ℂ) = Complex.I := by
        simpa only [smul_eq_mul, mul_one] using ofComplexManifold_apply (E := ℂ) (0 : ℂ) (1 : ℂ)
      exact congrArg (fun c : ℂ ↦ c • e₁) h
    rw [secondFundamentalForm_apply, funext hPs_tw0, hderiv_s (j 0 (e 0 0)), hj0, sub_apply,
      ContinuousLinearMap.id_apply, map_smul, hp_tw_e₁, smul_zero, sub_zero]
  have hhol_tw : ∀ (b : Fin 1) (α : Fin 1),
      secondFundamentalForm P_twist cov_pos (fun y ↦ j y (e α y)) (s_twist b) 0 =
        Complex.I • secondFundamentalForm P_twist cov_pos (e α) (s_twist b) 0 := fun b α ↦ by
    fin_cases b; fin_cases α; rw [hβ_tw_je0, hβ_tw_e0]
  have hle_tw := hcomp3.avg_re_inner_kahlerSubbundleCurvatureContraction_le
    hP_twist hid_tw hsym_tw j he_sm hHE3 hs_tw_sm (fun _ ↦ hPs_tw0) hs_tw_unit hhol_tw
  have hne_tw : (1 / (Fintype.card (Fin 1) : ℝ)) *
      ∑ b : Fin 1, (inner ℂ (kahlerSubbundleCurvatureContraction j e P_twist cov_pos
        (s_twist b) 0) (s_twist b 0)).re ≠ 3 := fun heq ↦
    he₁_ne <| hβ_tw_e0.symm.trans <|
      ((hcomp3.avg_re_inner_kahlerSubbundleCurvatureContraction_eq_iff
        hP_twist hid_tw hsym_tw j he_sm hHE3 hs_tw_sm (fun _ ↦ hPs_tw0) hs_tw_unit hhol_tw).mp
        heq 0 0).1
  let cov_neg := trivCov₂.addOneForm (selfAdjointOneForm p₀)
  obtain ⟨hChern_neg, hCurv_neg⟩ := isChern_and_contraction_selfAdjointOneForm p₀
    (fun u w ↦ Submodule.inner_starProjection_left_eq_right (ℂ ∙ e₀) u w)
  have hnot_neg : ∀ γ : ℝ, ¬ cov_neg.IsHermitianEinsteinAt j e γ 0 := fun γ hHE_neg ↦ by
    have heq₀ := (hCurv_neg 0 (hc e₀)).symm.trans (hHE_neg.apply_eq (hc e₀))
    have heq₁ := (hCurv_neg 0 (hc e₁)).symm.trans (hHE_neg.apply_eq (hc e₁))
    have hp₀_e₁ : p₀ e₁ = 0 := by
      change (ℂ ∙ e₀).starProjection e₁ = 0
      rw [Submodule.starProjection_singleton, h01, zero_div, zero_smul]
    rw [hPs_sp0 0] at heq₀; rw [hp₀_e₁] at heq₁
    have hγ0 : (γ : ℂ) = 0 := (smul_eq_zero.mp heq₁.symm).resolve_right he₁_ne
    rw [hγ0, zero_smul] at heq₀; exact he₀_ne heq₀
  exact ⟨inferInstance, ⟨⟨0, e₀, he₀_ne.symm⟩⟩,
    ⟨cov_pos, inferInstance, hChern3, hHE3, hnotHE0,
      ⟨P_split, P_twist, s_split, s_twist, fun _ ↦ he₀_norm, fun _ ↦ hPs_sp0, heq_split,
        hs_tw_unit, fun _ ↦ hPs_tw0, lt_of_le_of_ne hle_tw hne_tw⟩⟩,
    ⟨cov_neg, hChern_neg, hnot_neg⟩⟩

end TauCeti
