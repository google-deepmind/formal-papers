/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.ClosedGeodesic
public import Mathlib.Topology.CompactOpen
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Isometries, Isometry Group, Identity Component, and Homogeneity

This module develops smooth pseudo-Riemannian isometries, the self-isometry group equipped with the
compact-open subspace topology and its connected normal identity component, and homogeneous
pseudo-Riemannian manifolds together with non-vacuity witnesses:

1. **Pseudo-Riemannian isometries** (`TauCeti.Manifold.PseudoRiemannianIsometry`): smooth
   diffeomorphisms `Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂` preserving metric pairings, their groupoid operations
   (`refl`, `symm`, `trans`), bridges to `IsPseudoLocalIsometry` and `IsLocalIsometry`, invariance
   of pointwise signature and causal character, and two-way equivalences for geodesics, periodic
   geodesics, closed geodesics (spacelike, timelike, null), and weakly closed geodesics.
2. **Self-isometry group and identity component** (`ContMDiffNondegenerateMetric.PseudoIsom`,
   `ContMDiffNondegenerateMetric.isomIdentityComponent`): evaluation `MulAction`, continuous
   embedding into `C(M, M)` with the compact-open topology, joint `ContinuousSMul` and
   `ContinuousMul` on locally compact manifolds, and the connected normal identity component
   `connectedComponent 1` with functoriality from preconnected spaces and continuous homomorphisms.
3. **Homogeneous pseudo-Riemannian manifolds** (`TauCeti.Manifold.IsHomogeneousPseudoRiemannian`):
   pretransitivity of `g.PseudoIsom` on `M`, global constancy of signature across `M`, invariance
   under `PseudoRiemannianIsometry`, signature `(finrank, 0)` of smooth Riemannian bundle metrics, a
   `[Nontrivial]` positive witness on `ℝ`, and a `[Nontrivial]` negative witness on `PuncturedReal`
   (`ℝ \ {0}`) with `x · dx²` whose signatures at `1` and `-1` are `(1, 0)` and `(0, 1)`.

Orthogonal products of pseudo-Riemannian manifolds, componentwise Levi-Civita and geodesic
splittings, product isometries, and product homogeneity are developed in
`PaperLib.Geometry.HomogeneousPseudoRiemannian.ProductMetric`.

## Main declarations

* `TauCeti.Manifold.pullbackBilinSection`
* `TauCeti.Manifold.PseudoRiemannianIsometry`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.PseudoIsom`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isomIdentityComponent`
* `TauCeti.Manifold.IsHomogeneousPseudoRiemannian`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_ofRiemannianBundle`
* `TauCeti.Manifold.PuncturedReal`, `TauCeti.Manifold.puncturedRealSignedMetric`,
  `TauCeti.Manifold.not_isHomogeneousPseudoRiemannian_puncturedRealSignedMetric`

## References

* Souheib Allout, Abderrahmane Belkacem, Abdelghani Zeghib, *On closed geodesics in Lorentz
  manifolds*, arXiv:2307.16810 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Smooth Pullback of Bilinear Form Sections -/

section PullbackBilinSection

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- Pullback of a smooth section of continuous bilinear forms on `TM₂` along a smooth map
`f : M₁ → M₂`. -/
def pullbackBilinSection (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f)
    (b : Cₛ^∞⟮I₂; E₂ →L[ℝ] E₂ →L[ℝ] ℝ,
      fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ⟯) :
    Cₛ^∞⟮I₁; E₁ →L[ℝ] E₁ →L[ℝ] ℝ,
      fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x →L[ℝ] ℝ⟯ where
  toFun x := (ContinuousLinearMap.precomp ℝ (mfderiv I₁ I₂ f x)).comp
    ((b (f x)).comp (mfderiv I₁ I₂ f x))
  contMDiff_toFun x₀ :=
    Bundle.contMDiffAt_bilinearForm_pullback (n := ∞) (b.contMDiff (f x₀)) (hf x₀)

theorem pullbackBilinSection_def (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f)
    (b : Cₛ^∞⟮I₂; E₂ →L[ℝ] E₂ →L[ℝ] ℝ,
      fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ⟯) :
    (pullbackBilinSection f hf b :
      ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x →L[ℝ] ℝ) =
      fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I₁ I₂ f x)).comp
        ((b (f x)).comp (mfderiv I₁ I₂ f x)) := rfl

@[simp, grind =]
theorem pullbackBilinSection_apply (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f)
    (b : Cₛ^∞⟮I₂; E₂ →L[ℝ] E₂ →L[ℝ] ℝ,
      fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ⟯)
    (x : M₁) (u v : TangentSpace I₁ x) :
    pullbackBilinSection f hf b x u v = b (f x) (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) := rfl

end PullbackBilinSection

/-! ### 1. Pseudo-Riemannian Isometries, Isometry Group, Identity Component, and Homogeneity -/

section PseudoRiemannianIsometry

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]

/-- A **pseudo-Riemannian isometry** between smooth manifolds equipped with smooth nondegenerate
metrics `g₁` and `g₂`: a smooth diffeomorphism `Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂` whose differential
preserves the metric pairing at every point. -/
structure PseudoRiemannianIsometry
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    extends M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂ where
  /-- Differential preservation `g₂ (Φ x) (dΦ_x u) (dΦ_x v) = g₁ x u v`. -/
  apply_mfderiv' : ∀ (x : M₁) (u v : TangentSpace I₁ x),
    g₂ (toDiffeomorph x) (mfderiv I₁ I₂ toDiffeomorph x u) (mfderiv I₁ I₂ toDiffeomorph x v) =
      g₁ x u v

namespace PseudoRiemannianIsometry

variable {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
  {g₃ : ContMDiffNondegenerateMetric (I := I₃) (M := M₃)}

/-- Coercion of a pseudo-Riemannian isometry as an `EquivLike` equivalence `M₁ → M₂`. -/
instance instEquivLike : EquivLike (PseudoRiemannianIsometry g₁ g₂) M₁ M₂ where
  coe Φ := Φ.toDiffeomorph
  inv Φ := Φ.toDiffeomorph.symm
  left_inv Φ := Φ.left_inv
  right_inv Φ := Φ.right_inv
  coe_injective' Φ Ψ h₁ _ := by cases Φ; cases Ψ; congr; exact DFunLike.coe_injective h₁

@[simp, grind =] theorem coe_toDiffeomorph (Φ : PseudoRiemannianIsometry g₁ g₂) :
    ⇑Φ.toDiffeomorph = ⇑Φ := rfl

@[simp, grind =] theorem coe_mk (d : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂)
    (hd : ∀ x u v, g₂ (d x) (mfderiv I₁ I₂ d x u) (mfderiv I₁ I₂ d x v) = g₁ x u v) :
    ⇑(mk d hd) = ⇑d := rfl

/-- Two pseudo-Riemannian isometries are equal iff they agree pointwise on `M₁`. -/
@[ext] theorem ext {Φ Ψ : PseudoRiemannianIsometry g₁ g₂} (H : ∀ x, Φ x = Ψ x) : Φ = Ψ :=
  DFunLike.ext Φ Ψ H

/-- A pseudo-Riemannian isometry is `C^∞`-smooth. -/
protected theorem contMDiff (Φ : PseudoRiemannianIsometry g₁ g₂) : ContMDiff I₁ I₂ ∞ Φ :=
  Φ.toDiffeomorph.contMDiff

/-- A pseudo-Riemannian isometry is continuous. -/
protected theorem continuous (Φ : PseudoRiemannianIsometry g₁ g₂) : Continuous Φ :=
  Φ.toDiffeomorph.continuous

/-- A pseudo-Riemannian isometry is differentiable everywhere. -/
protected theorem mdifferentiable (Φ : PseudoRiemannianIsometry g₁ g₂) :
    MDifferentiable I₁ I₂ Φ := Φ.toDiffeomorph.mdifferentiable (by simp)

/-- A pseudo-Riemannian isometry is differentiable at every point. -/
protected theorem mdifferentiableAt (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁) :
    MDifferentiableAt I₁ I₂ Φ x := Φ.mdifferentiable x

/-- Underlying bundled continuous map `C(M₁, M₂)` of a pseudo-Riemannian isometry. -/
def toContinuousMap (Φ : PseudoRiemannianIsometry g₁ g₂) : C(M₁, M₂) := ⟨Φ, Φ.continuous⟩

theorem toContinuousMap_def (Φ : PseudoRiemannianIsometry g₁ g₂) :
    Φ.toContinuousMap = ⟨Φ, Φ.continuous⟩ := rfl

@[simp, grind =] theorem toContinuousMap_apply (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁) :
    Φ.toContinuousMap x = Φ x := rfl

/-- Forgetting the smooth and metric structure to `C(M₁, M₂)` is injective. -/
theorem toContinuousMap_injective :
    Injective (toContinuousMap : PseudoRiemannianIsometry g₁ g₂ → C(M₁, M₂)) :=
  fun _ _ H ↦ ext fun x ↦ DFunLike.congr_fun H x

@[simp, grind =] theorem apply_mfderiv (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁)
    (u v : TangentSpace I₁ x) :
    g₂ (Φ x) (mfderiv I₁ I₂ Φ x u) (mfderiv I₁ I₂ Φ x v) = g₁ x u v := Φ.apply_mfderiv' x u v

/-- Every pseudo-Riemannian isometry is a `ContMDiffNondegenerateMetric.IsPseudoLocalIsometry`. -/
theorem isPseudoLocalIsometry (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₁.IsPseudoLocalIsometry g₂ Φ := ⟨Φ.toDiffeomorph.isLocalDiffeomorph, Φ.apply_mfderiv⟩

/-- Every pseudo-Riemannian isometry is a smooth `TauCeti` local isometry `IsLocalIsometry`. -/
theorem isLocalIsometry (Φ : PseudoRiemannianIsometry g₁ g₂) : g₁.IsLocalIsometry g₂ Φ :=
  ⟨Φ.contMDiff, fun x ↦ (Φ.toDiffeomorph.isLocalDiffeomorph x).isInvertible_mfderiv (by simp),
    Φ.apply_mfderiv⟩

/-- The differential of a pseudo-Riemannian isometry is injective at every point. -/
theorem injective_mfderiv (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁) :
    Injective (mfderiv I₁ I₂ Φ x) := Φ.isPseudoLocalIsometry.injective_mfderiv x

/-- A pseudo-Riemannian isometry preserves pointwise inertia signature `(p, q)`. -/
@[simp, grind =] theorem signature_apply (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁) :
    g₂.signature (Φ x) = g₁.signature x := Φ.isPseudoLocalIsometry.signature_eq x

/-- A pseudo-Riemannian isometry preserves spacelike tangent vectors. -/
@[grind =] theorem isSpacelikeAt_mfderiv_iff (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁)
    (v : TangentSpace I₁ x) :
    g₂.IsSpacelikeAt (Φ x) (mfderiv I₁ I₂ Φ x v) ↔ g₁.IsSpacelikeAt x v :=
  Φ.isPseudoLocalIsometry.isSpacelikeAt_mfderiv_iff x v

/-- A pseudo-Riemannian isometry preserves timelike tangent vectors. -/
@[grind =] theorem isTimelikeAt_mfderiv_iff (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁)
    (v : TangentSpace I₁ x) :
    g₂.IsTimelikeAt (Φ x) (mfderiv I₁ I₂ Φ x v) ↔ g₁.IsTimelikeAt x v :=
  Φ.isPseudoLocalIsometry.isTimelikeAt_mfderiv_iff x v

/-- A pseudo-Riemannian isometry preserves null tangent vectors. -/
@[grind =] theorem isNullAt_mfderiv_iff (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁)
    (v : TangentSpace I₁ x) :
    g₂.IsNullAt (Φ x) (mfderiv I₁ I₂ Φ x v) ↔ g₁.IsNullAt x v :=
  Φ.isPseudoLocalIsometry.isNullAt_mfderiv_iff x v

/-- A pseudo-Riemannian isometry preserves non-null tangent vectors. -/
@[grind =] theorem isNonNullAt_mfderiv_iff (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁)
    (v : TangentSpace I₁ x) :
    g₂.IsNonNullAt (Φ x) (mfderiv I₁ I₂ Φ x v) ↔ g₁.IsNonNullAt x v := by
  rw [ContMDiffNondegenerateMetric.isNonNullAt_iff, ContMDiffNondegenerateMetric.isNonNullAt_iff,
    Φ.apply_mfderiv]

/-- Identity diffeomorphism as a pseudo-Riemannian isometry. -/
protected def refl (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    PseudoRiemannianIsometry g₁ g₁ where
  toDiffeomorph := Diffeomorph.refl I₁ M₁ ∞
  apply_mfderiv' _ _ _ := by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl

theorem refl_def (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    PseudoRiemannianIsometry.refl g₁ =
      ⟨Diffeomorph.refl I₁ M₁ ∞, fun _ _ _ ↦ by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : M₁) : PseudoRiemannianIsometry.refl g₁ x = x := rfl

@[simp, grind =] theorem refl_toDiffeomorph :
    (PseudoRiemannianIsometry.refl g₁).toDiffeomorph = Diffeomorph.refl I₁ M₁ ∞ := rfl

/-- Inverse of a pseudo-Riemannian isometry. -/
protected def symm (Φ : PseudoRiemannianIsometry g₁ g₂) : PseudoRiemannianIsometry g₂ g₁ where
  toDiffeomorph := Φ.toDiffeomorph.symm
  apply_mfderiv' y u v := by
    obtain ⟨x, rfl⟩ : ∃ x : M₁, Φ.toDiffeomorph x = y :=
      ⟨Φ.toDiffeomorph.symm y, Φ.toDiffeomorph.apply_symm_apply y⟩
    have h₁ := Φ.apply_mfderiv' x
      (mfderiv I₂ I₁ Φ.toDiffeomorph.symm (Φ.toDiffeomorph x) u)
      (mfderiv I₂ I₁ Φ.toDiffeomorph.symm (Φ.toDiffeomorph x) v)
    rw [Φ.toDiffeomorph.symm_apply_apply x]
    rw [Diffeomorph.mfderiv_apply_mfderiv_symm_apply Φ.toDiffeomorph (by simp) x u,
      Diffeomorph.mfderiv_apply_mfderiv_symm_apply Φ.toDiffeomorph (by simp) x v] at h₁
    exact h₁.symm

theorem symm_def (Φ : PseudoRiemannianIsometry g₁ g₂) :
    (Φ.symm : M₂ → M₁) = Φ.toDiffeomorph.symm := rfl

@[simp, grind =] theorem symm_toDiffeomorph (Φ : PseudoRiemannianIsometry g₁ g₂) :
    Φ.symm.toDiffeomorph = Φ.toDiffeomorph.symm := Diffeomorph.ext fun _ ↦ rfl

@[simp, grind =] theorem symm_apply_apply (Φ : PseudoRiemannianIsometry g₁ g₂) (x : M₁) :
    Φ.symm (Φ x) = x := Φ.toDiffeomorph.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (Φ : PseudoRiemannianIsometry g₁ g₂) (y : M₂) :
    Φ (Φ.symm y) = y := Φ.toDiffeomorph.apply_symm_apply y

@[simp, grind =] theorem symm_comp_self (Φ : PseudoRiemannianIsometry g₁ g₂) :
    ⇑Φ.symm ∘ ⇑Φ = id := funext Φ.symm_apply_apply

@[simp, grind =] theorem self_comp_symm (Φ : PseudoRiemannianIsometry g₁ g₂) :
    ⇑Φ ∘ ⇑Φ.symm = id := funext Φ.apply_symm_apply

@[simp, grind =] theorem symm_symm (Φ : PseudoRiemannianIsometry g₁ g₂) : Φ.symm.symm = Φ :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem symm_refl :
    (PseudoRiemannianIsometry.refl g₁).symm = PseudoRiemannianIsometry.refl g₁ := ext fun _ ↦ rfl

/-- Composition of pseudo-Riemannian isometries (`Φ.trans Ψ` applies `Φ` then `Ψ`). -/
protected def trans (Φ : PseudoRiemannianIsometry g₁ g₂) (Ψ : PseudoRiemannianIsometry g₂ g₃) :
    PseudoRiemannianIsometry g₁ g₃ where
  toDiffeomorph := Φ.toDiffeomorph.trans Ψ.toDiffeomorph
  apply_mfderiv' x u v := by
    change g₃ (Ψ (Φ x)) (mfderiv I₁ I₃ (Ψ ∘ Φ) x u) (mfderiv I₁ I₃ (Ψ ∘ Φ) x v) = g₁ x u v
    rw [mfderiv_comp x (Ψ.mdifferentiableAt (Φ x)) (Φ.mdifferentiableAt x)]
    exact (Ψ.apply_mfderiv (Φ x) _ _).trans (Φ.apply_mfderiv x u v)

theorem trans_def (Φ : PseudoRiemannianIsometry g₁ g₂) (Ψ : PseudoRiemannianIsometry g₂ g₃) :
    (Φ.trans Ψ : M₁ → M₃) = Ψ ∘ Φ := rfl

@[simp, grind =] theorem trans_apply (Φ : PseudoRiemannianIsometry g₁ g₂)
    (Ψ : PseudoRiemannianIsometry g₂ g₃) (x : M₁) : Φ.trans Ψ x = Ψ (Φ x) := rfl

@[simp, grind =] theorem trans_toDiffeomorph (Φ : PseudoRiemannianIsometry g₁ g₂)
    (Ψ : PseudoRiemannianIsometry g₂ g₃) :
    (Φ.trans Ψ).toDiffeomorph = Φ.toDiffeomorph.trans Ψ.toDiffeomorph :=
  Diffeomorph.ext fun _ ↦ rfl

@[simp, grind =] theorem refl_trans (Φ : PseudoRiemannianIsometry g₁ g₂) :
    (PseudoRiemannianIsometry.refl g₁).trans Φ = Φ := ext fun _ ↦ rfl

@[simp, grind =] theorem trans_refl (Φ : PseudoRiemannianIsometry g₁ g₂) :
    Φ.trans (PseudoRiemannianIsometry.refl g₂) = Φ := ext fun _ ↦ rfl

@[simp, grind =] theorem self_trans_symm (Φ : PseudoRiemannianIsometry g₁ g₂) :
    Φ.trans Φ.symm = PseudoRiemannianIsometry.refl g₁ := ext Φ.symm_apply_apply

@[simp, grind =] theorem symm_trans_self (Φ : PseudoRiemannianIsometry g₁ g₂) :
    Φ.symm.trans Φ = PseudoRiemannianIsometry.refl g₂ := ext Φ.apply_symm_apply

/-- Lorentzian signature `(n, 1)` is invariant under pseudo-Riemannian isometries. -/
theorem isLorentzianMetric_iff (Φ : PseudoRiemannianIsometry g₁ g₂) (n : ℕ) :
    IsLorentzianMetric n g₂ ↔ IsLorentzianMetric n g₁ := by
  simp only [TauCeti.Manifold.isLorentzianMetric_iff]
  exact ⟨fun h x ↦ (Φ.signature_apply x).symm.trans (h (Φ x)),
    fun h y ↦ (Φ.symm.signature_apply y).symm.trans (h (Φ.symm y))⟩

private theorem map_curveVelocity_zero (Φ : PseudoRiemannianIsometry g₁ g₂) {γ : ℝ → M₁}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ 0) :
    curveVelocity I₂ (Φ ∘ γ) 0 = mfderiv I₁ I₂ Φ (γ 0) (curveVelocity I₁ γ 0) := by
  rw [← curveVelocityWithin_univ,
    curveVelocityWithin_map (Φ.mdifferentiableAt (γ 0)) uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt,
    curveVelocityWithin_univ]

private theorem map_curveVelocity_zero_of_isPeriodic [FiniteDimensional ℝ E₁]
    (Φ : PseudoRiemannianIsometry g₁ g₂) {γ : ℝ → M₁} {T : ℝ}
    (hT : g₁.IsPeriodicPseudoGeodesic γ T) :
    curveVelocity I₂ (Φ ∘ γ) 0 = mfderiv I₁ I₂ Φ (γ 0) (curveVelocity I₁ γ 0) :=
  Φ.map_curveVelocity_zero (by
    rw [← mdifferentiableWithinAt_univ]; exact hT.2.1.mdifferentiableOn 0 (mem_univ 0))

section GeodesicEquivalences

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- A curve `γ : ℝ → M₁` is a geodesic on `s` for `g₁` iff `Φ ∘ γ` is a geodesic on `s` for `g₂`. -/
@[simp, grind =] theorem isPseudoGeodesicCurveOn_comp_iff (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} {s : Set ℝ} :
    g₂.leviCivitaConnection.IsGeodesicOn (Φ ∘ γ) s ↔
      g₁.leviCivitaConnection.IsGeodesicOn γ s := by
  refine ⟨fun h ↦ ?_, Φ.isPseudoLocalIsometry.isPseudoGeodesicCurveOn_comp⟩
  have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  exact hcomp ▸ Φ.symm.isPseudoLocalIsometry.isPseudoGeodesicCurveOn_comp h

/-- All-time specialization: `Φ ∘ γ` is a `g₂`-geodesic iff `γ` is a `g₁`-geodesic. -/
theorem isPseudoGeodesicCurve_comp_iff (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} :
    g₂.leviCivitaConnection.IsGeodesicOn (Φ ∘ γ) univ ↔
      g₁.leviCivitaConnection.IsGeodesicOn γ univ :=
  Φ.isPseudoGeodesicCurveOn_comp_iff

/-- `Φ ∘ γ` is a `T`-periodic `g₂`-geodesic iff `γ` is a `T`-periodic `g₁`-geodesic. -/
@[grind =] theorem isPeriodicPseudoGeodesic_comp_iff (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} {T : ℝ} :
    g₂.IsPeriodicPseudoGeodesic (Φ ∘ γ) T ↔ g₁.IsPeriodicPseudoGeodesic γ T := by
  refine ⟨fun h ↦ ?_, Φ.isPseudoLocalIsometry.isPeriodicPseudoGeodesic_comp⟩
  have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  exact hcomp ▸ Φ.symm.isPseudoLocalIsometry.isPeriodicPseudoGeodesic_comp h

/-- Pushforward of a closed geodesic on `s` along a pseudo-Riemannian isometry. -/
theorem isClosedPseudoGeodesicOn_comp (Φ : PseudoRiemannianIsometry g₁ g₂) {γ : ℝ → M₁} {s : Set ℝ}
    (hγ : g₁.IsClosedPseudoGeodesicOn γ s) : g₂.IsClosedPseudoGeodesicOn (Φ ∘ γ) s := by
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, hne, hpt, hv₂, hvel⟩ := hγ
  exact Φ.isPseudoLocalIsometry.isClosedPseudoGeodesicOn_comp_of_mfderiv_eq hgeo ht₁ ht₂ hne
    (congrArg Φ hpt) hv₂ (by rw [hpt, hvel])

/-- `Φ ∘ γ` is a closed `g₂`-geodesic on `s` iff `γ` is a closed `g₁`-geodesic on `s`. -/
@[grind =] theorem isClosedPseudoGeodesicOn_comp_iff (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} {s : Set ℝ} :
    g₂.IsClosedPseudoGeodesicOn (Φ ∘ γ) s ↔ g₁.IsClosedPseudoGeodesicOn γ s := by
  refine ⟨fun h ↦ ?_, Φ.isClosedPseudoGeodesicOn_comp⟩
  have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  exact hcomp ▸ Φ.symm.isClosedPseudoGeodesicOn_comp h

/-- `Φ ∘ γ` is a closed `g₂`-geodesic iff `γ` is a closed `g₁`-geodesic. -/
@[grind =] theorem isClosedPseudoGeodesic_comp_iff (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} : g₂.IsClosedPseudoGeodesic (Φ ∘ γ) ↔ g₁.IsClosedPseudoGeodesic γ :=
  exists_congr fun _ ↦ Φ.isPeriodicPseudoGeodesic_comp_iff

/-- Existence of a closed geodesic is invariant under pseudo-Riemannian isometries. -/
theorem hasClosedPseudoGeodesic_iff (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₂.HasClosedPseudoGeodesic ↔ g₁.HasClosedPseudoGeodesic :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨Φ.symm ∘ γ, Φ.symm.isPseudoLocalIsometry.isClosedPseudoGeodesic_comp hγ⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨Φ ∘ γ, Φ.isPseudoLocalIsometry.isClosedPseudoGeodesic_comp hγ⟩⟩

/-- Pushforward of `HasSpacelikeClosedPseudoGeodesic` along a pseudo-Riemannian isometry. -/
theorem hasSpacelikeClosedPseudoGeodesic (Φ : PseudoRiemannianIsometry g₁ g₂)
    (h : g₁.HasSpacelikeClosedPseudoGeodesic) : g₂.HasSpacelikeClosedPseudoGeodesic := by
  obtain ⟨γ, ⟨T, hT⟩, hsp⟩ := h
  refine ⟨Φ ∘ γ, ⟨T, Φ.isPseudoLocalIsometry.isPeriodicPseudoGeodesic_comp hT⟩, ?_⟩
  rwa [Function.comp_apply, Φ.map_curveVelocity_zero_of_isPeriodic hT,
    Φ.isSpacelikeAt_mfderiv_iff]

/-- Existence of a spacelike closed geodesic is invariant under pseudo-Riemannian isometries. -/
theorem hasSpacelikeClosedPseudoGeodesic_iff (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₂.HasSpacelikeClosedPseudoGeodesic ↔ g₁.HasSpacelikeClosedPseudoGeodesic :=
  ⟨Φ.symm.hasSpacelikeClosedPseudoGeodesic, Φ.hasSpacelikeClosedPseudoGeodesic⟩

/-- Pushforward of `HasTimelikeClosedPseudoGeodesic` along a pseudo-Riemannian isometry. -/
theorem hasTimelikeClosedPseudoGeodesic (Φ : PseudoRiemannianIsometry g₁ g₂)
    (h : g₁.HasTimelikeClosedPseudoGeodesic) : g₂.HasTimelikeClosedPseudoGeodesic := by
  obtain ⟨γ, ⟨T, hT⟩, htl⟩ := h
  refine ⟨Φ ∘ γ, ⟨T, Φ.isPseudoLocalIsometry.isPeriodicPseudoGeodesic_comp hT⟩, ?_⟩
  rwa [Function.comp_apply, Φ.map_curveVelocity_zero_of_isPeriodic hT,
    Φ.isTimelikeAt_mfderiv_iff]

/-- Existence of a timelike closed geodesic is invariant under pseudo-Riemannian isometries. -/
theorem hasTimelikeClosedPseudoGeodesic_iff (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₂.HasTimelikeClosedPseudoGeodesic ↔ g₁.HasTimelikeClosedPseudoGeodesic :=
  ⟨Φ.symm.hasTimelikeClosedPseudoGeodesic, Φ.hasTimelikeClosedPseudoGeodesic⟩

/-- Pushforward of `HasNullClosedPseudoGeodesic` along a pseudo-Riemannian isometry. -/
theorem hasNullClosedPseudoGeodesic (Φ : PseudoRiemannianIsometry g₁ g₂)
    (h : g₁.HasNullClosedPseudoGeodesic) : g₂.HasNullClosedPseudoGeodesic := by
  obtain ⟨γ, ⟨T, hT⟩, hnl⟩ := h
  refine ⟨Φ ∘ γ, ⟨T, Φ.isPseudoLocalIsometry.isPeriodicPseudoGeodesic_comp hT⟩, ?_⟩
  rwa [Function.comp_apply, Φ.map_curveVelocity_zero_of_isPeriodic hT,
    Φ.isNullAt_mfderiv_iff]

/-- Existence of a null closed geodesic is invariant under pseudo-Riemannian isometries. -/
theorem hasNullClosedPseudoGeodesic_iff (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₂.HasNullClosedPseudoGeodesic ↔ g₁.HasNullClosedPseudoGeodesic :=
  ⟨Φ.symm.hasNullClosedPseudoGeodesic, Φ.hasNullClosedPseudoGeodesic⟩

/-- Pushforward of a weakly closed geodesic on `s` along a pseudo-Riemannian isometry. -/
theorem isWeaklyClosedPseudoGeodesicOn_comp (Φ : PseudoRiemannianIsometry g₁ g₂)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.IsWeaklyClosedPseudoGeodesicOn γ s) :
    g₂.IsWeaklyClosedPseudoGeodesicOn (Φ ∘ γ) s := by
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, μ, hne, hμ1, hpt, hv₂, hvel⟩ := hγ
  refine Φ.isPseudoLocalIsometry.isWeaklyClosedPseudoGeodesicOn_comp_of_mfderiv_eq hgeo ht₁ ht₂
    hne hμ1 (congrArg Φ hpt) hv₂ ?_
  rw [hpt, hvel, (mfderiv I₁ I₂ Φ (γ t₂)).map_smul]

/-- `Φ ∘ γ` is a weakly closed `g₂`-geodesic on `s` iff `γ` is a weakly closed `g₁`-geodesic on
`s`. -/
@[grind =] theorem isWeaklyClosedPseudoGeodesicOn_comp_iff
    (Φ : PseudoRiemannianIsometry g₁ g₂) {γ : ℝ → M₁} {s : Set ℝ} :
    g₂.IsWeaklyClosedPseudoGeodesicOn (Φ ∘ γ) s ↔ g₁.IsWeaklyClosedPseudoGeodesicOn γ s := by
  refine ⟨fun h ↦ ?_, Φ.isWeaklyClosedPseudoGeodesicOn_comp⟩
  have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  exact hcomp ▸ Φ.symm.isWeaklyClosedPseudoGeodesicOn_comp h

/-- Existence of a weakly closed geodesic is invariant under pseudo-Riemannian isometries. -/
theorem hasWeaklyClosedPseudoGeodesic_iff (Φ : PseudoRiemannianIsometry g₁ g₂) :
    g₂.HasWeaklyClosedPseudoGeodesic ↔ g₁.HasWeaklyClosedPseudoGeodesic :=
  ⟨fun ⟨a, b, hab, γ, hγ⟩ ↦
      ⟨a, b, hab, Φ.symm ∘ γ, Φ.symm.isWeaklyClosedPseudoGeodesicOn_comp hγ⟩,
    fun ⟨a, b, hab, γ, hγ⟩ ↦
      ⟨a, b, hab, Φ ∘ γ, Φ.isWeaklyClosedPseudoGeodesicOn_comp hγ⟩⟩

end GeodesicEquivalences

end PseudoRiemannianIsometry

namespace ContMDiffNondegenerateMetric

/-- The group $\mathrm{Isom}(M, g)$ of smooth pseudo-Riemannian self-isometries of `(M, g)`. -/
abbrev PseudoIsom (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :=
  PseudoRiemannianIsometry g g

section PseudoIsomGroup

variable {g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  {h : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}

/-- Composition group structure on `g.PseudoIsom`, with `(Φ * Ψ) x = Φ (Ψ x)`. -/
instance instGroupPseudoIsom : Group g.PseudoIsom where
  mul Φ Ψ := Ψ.trans Φ
  one := .refl g
  inv := .symm
  mul_assoc _ _ _ := PseudoRiemannianIsometry.ext fun _ ↦ rfl
  one_mul _ := PseudoRiemannianIsometry.ext fun _ ↦ rfl
  mul_one _ := PseudoRiemannianIsometry.ext fun _ ↦ rfl
  inv_mul_cancel Φ := PseudoRiemannianIsometry.ext Φ.symm_apply_apply

@[simp, grind =] theorem pseudoIsom_one_apply (x : M₁) : (1 : g.PseudoIsom) x = x := rfl

@[simp, grind =] theorem pseudoIsom_mul_apply (Φ Ψ : g.PseudoIsom) (x : M₁) :
    (Φ * Ψ) x = Φ (Ψ x) := rfl

@[simp, grind =] theorem pseudoIsom_inv_apply (Φ : g.PseudoIsom) (x : M₁) :
    Φ⁻¹ x = Φ.symm x := rfl

@[grind =] theorem pseudoIsom_inv_apply_self (Φ : g.PseudoIsom) (x : M₁) :
    Φ⁻¹ (Φ x) = x := Φ.symm_apply_apply x

@[grind =] theorem pseudoIsom_apply_inv_self (Φ : g.PseudoIsom) (x : M₁) :
    Φ (Φ⁻¹ x) = x := Φ.apply_symm_apply x

@[simp, grind =] theorem toContinuousMap_one :
    (1 : g.PseudoIsom).toContinuousMap = ContinuousMap.id M₁ := ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =] theorem toContinuousMap_mul (Φ Ψ : g.PseudoIsom) :
    (Φ * Ψ).toContinuousMap = Φ.toContinuousMap.comp Ψ.toContinuousMap :=
  ContinuousMap.ext fun _ ↦ rfl

/-- Conjugation isomorphism `g.PseudoIsom ≃* h.PseudoIsom` induced by a pseudo-Riemannian isometry
`Φ : PseudoRiemannianIsometry g h`. -/
def _root_.TauCeti.Manifold.PseudoRiemannianIsometry.conjMulEquiv
    (Φ : PseudoRiemannianIsometry g h) : g.PseudoIsom ≃* h.PseudoIsom where
  toFun Ψ := (Φ.symm.trans Ψ).trans Φ
  invFun Ξ := (Φ.trans Ξ).trans Φ.symm
  left_inv Ψ := PseudoRiemannianIsometry.ext fun _ ↦ by simp
  right_inv Ξ := PseudoRiemannianIsometry.ext fun _ ↦ by simp
  map_mul' _ _ := PseudoRiemannianIsometry.ext fun _ ↦ by simp

@[simp, grind =] theorem _root_.TauCeti.Manifold.PseudoRiemannianIsometry.conjMulEquiv_apply
    (Φ : PseudoRiemannianIsometry g h) (Ψ : g.PseudoIsom) (y : M₂) :
    Φ.conjMulEquiv Ψ y = Φ (Ψ (Φ.symm y)) := rfl

@[simp, grind =] theorem _root_.TauCeti.Manifold.PseudoRiemannianIsometry.conjMulEquiv_symm_apply
    (Φ : PseudoRiemannianIsometry g h) (Ξ : h.PseudoIsom) (x : M₁) :
    Φ.conjMulEquiv.symm Ξ x = Φ.symm (Ξ (Φ x)) := rfl

/-- Evaluation action `Φ • x = Φ x` of `g.PseudoIsom` on `M₁`. -/
instance instMulActionPseudoIsom : MulAction g.PseudoIsom M₁ where
  smul Φ x := Φ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =] theorem pseudoIsom_smul_apply (Φ : g.PseudoIsom) (x : M₁) : Φ • x = Φ x := rfl

/-- The evaluation action of `g.PseudoIsom` on `M₁` is faithful. -/
instance instFaithfulSMulPseudoIsom : FaithfulSMul g.PseudoIsom M₁ :=
  ⟨fun h ↦ PseudoRiemannianIsometry.ext h⟩

/-- Each self-isometry acts continuously on `M₁`. -/
instance instContinuousConstSMulPseudoIsom : ContinuousConstSMul g.PseudoIsom M₁ :=
  ⟨fun Φ ↦ Φ.continuous⟩

/-- Each self-isometry acts smoothly on `M₁`. -/
instance instContMDiffConstSMulPseudoIsom : ContMDiffConstSMul I₁ ∞ g.PseudoIsom M₁ :=
  ⟨fun Φ ↦ Φ.contMDiff⟩

/-- Subspace topology on `g.PseudoIsom` induced from the compact-open topology on `C(M₁, M₁)`. -/
instance instTopologicalSpacePseudoIsom : TopologicalSpace g.PseudoIsom :=
  TopologicalSpace.induced PseudoRiemannianIsometry.toContinuousMap ContinuousMap.compactOpen

/-- Inclusion `g.PseudoIsom → C(M₁, M₁)` is topology-inducing. -/
theorem isInducing_toContinuousMap :
    Topology.IsInducing (PseudoRiemannianIsometry.toContinuousMap : g.PseudoIsom → C(M₁, M₁)) :=
  ⟨rfl⟩

/-- Inclusion `g.PseudoIsom → C(M₁, M₁)` is a topological embedding. -/
theorem isEmbedding_toContinuousMap :
    Topology.IsEmbedding (PseudoRiemannianIsometry.toContinuousMap : g.PseudoIsom → C(M₁, M₁)) :=
  ⟨isInducing_toContinuousMap, PseudoRiemannianIsometry.toContinuousMap_injective⟩

/-- Inclusion `g.PseudoIsom → C(M₁, M₁)` is continuous. -/
theorem continuous_toContinuousMap :
    Continuous (PseudoRiemannianIsometry.toContinuousMap : g.PseudoIsom → C(M₁, M₁)) :=
  isInducing_toContinuousMap.continuous

theorem continuous_pseudoIsom_iff {X : Type*} [TopologicalSpace X] {f : X → g.PseudoIsom} :
    Continuous f ↔ Continuous fun x ↦ (f x).toContinuousMap :=
  isInducing_toContinuousMap.continuous_iff

/-- A family `f : X → g.PseudoIsom` whose uncurried action `X × M₁ → M₁` is jointly continuous is
continuous into `g.PseudoIsom` with the compact-open subspace topology. -/
theorem continuous_pseudoIsom_of_continuous_uncurry {X : Type*} [TopologicalSpace X]
    {f : X → g.PseudoIsom} (hf : Continuous fun p : X × M₁ ↦ f p.1 p.2) : Continuous f :=
  continuous_pseudoIsom_iff.mpr (ContinuousMap.continuous_of_continuous_uncurry _ hf)

/-- When `M₁` is Hausdorff, `g.PseudoIsom` is Hausdorff. -/
instance instT2SpacePseudoIsom [T2Space M₁] : T2Space g.PseudoIsom :=
  isEmbedding_toContinuousMap.t2Space

/-- Left multiplication in `g.PseudoIsom` is continuous in the compact-open subspace topology. -/
theorem continuous_mul_left_pseudoIsom (Φ : g.PseudoIsom) :
    Continuous (fun Ψ : g.PseudoIsom ↦ Φ * Ψ) := by
  rw [continuous_pseudoIsom_iff]
  exact ((ContinuousMap.continuous_postcomp Φ.toContinuousMap).comp
    continuous_toContinuousMap).congr fun Ψ ↦ (toContinuousMap_mul Φ Ψ).symm

/-- Right multiplication in `g.PseudoIsom` is continuous in the compact-open subspace topology. -/
theorem continuous_mul_right_pseudoIsom (Φ : g.PseudoIsom) :
    Continuous (fun Ψ : g.PseudoIsom ↦ Ψ * Φ) := by
  rw [continuous_pseudoIsom_iff]
  exact ((ContinuousMap.continuous_precomp Φ.toContinuousMap).comp
    continuous_toContinuousMap).congr fun Ψ ↦ (toContinuousMap_mul Ψ Φ).symm

/-- Pointwise evaluation `Φ ↦ Φ x` on `g.PseudoIsom` is continuous. -/
theorem continuous_eval_const_pseudoIsom (x : M₁) : Continuous (fun Φ : g.PseudoIsom ↦ Φ x) :=
  (continuous_eval_const (F := C(M₁, M₁)) x).comp continuous_toContinuousMap

/-- On a locally compact manifold `M₁`, the evaluation action of `g.PseudoIsom` on `M₁` is jointly
continuous. -/
instance instContinuousSMulPseudoIsom [LocallyCompactSpace M₁] :
    ContinuousSMul g.PseudoIsom M₁ where
  continuous_smul :=
    (continuous_eval (F := C(M₁, M₁))).comp (continuous_toContinuousMap.prodMap continuous_id)

/-- On a locally compact manifold `M₁`, multiplication on `g.PseudoIsom` is jointly continuous in
the compact-open subspace topology. -/
instance instContinuousMulPseudoIsom [LocallyCompactSpace M₁] :
    ContinuousMul g.PseudoIsom where
  continuous_mul := continuous_pseudoIsom_of_continuous_uncurry <| by
    have h₂ : Continuous fun p : (g.PseudoIsom × g.PseudoIsom) × M₁ ↦ p.1.2 • p.2 :=
      continuous_smul.comp (continuous_fst.snd.prodMk continuous_snd)
    exact continuous_smul.comp (continuous_fst.fst.prodMk h₂)

/-- The **identity component** $\mathrm{Isom}_0(M, g)$ of `g.PseudoIsom`, defined as the connected
component of `1` in the compact-open subspace topology. -/
def isomIdentityComponent (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    Subgroup g.PseudoIsom where
  carrier := connectedComponent (1 : g.PseudoIsom)
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    rw [connectedComponent_eq ha]
    exact (isPreconnected_connectedComponent.image _
      (continuous_mul_left_pseudoIsom a).continuousOn).subset_connectedComponent
      ⟨1, mem_connectedComponent, mul_one a⟩ ⟨b, hb, rfl⟩
  inv_mem' {a} ha :=
    (isPreconnected_connectedComponent.image _
      (continuous_mul_left_pseudoIsom a⁻¹).continuousOn).subset_connectedComponent
      ⟨a, ha, inv_mul_cancel a⟩ ⟨1, mem_connectedComponent, mul_one a⁻¹⟩

theorem isomIdentityComponent_def (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    (g.isomIdentityComponent : Set g.PseudoIsom) = connectedComponent (1 : g.PseudoIsom) := rfl

@[simp, grind =] theorem mem_isomIdentityComponent_iff {Φ : g.PseudoIsom} :
    Φ ∈ g.isomIdentityComponent ↔ Φ ∈ connectedComponent (1 : g.PseudoIsom) := Iff.rfl

/-- `g.isomIdentityComponent` is closed in `g.PseudoIsom`. -/
theorem isClosed_isomIdentityComponent : IsClosed (g.isomIdentityComponent : Set g.PseudoIsom) :=
  isClosed_connectedComponent

/-- `g.isomIdentityComponent` is a normal subgroup of `g.PseudoIsom`. -/
instance normal_isomIdentityComponent : g.isomIdentityComponent.Normal where
  conj_mem a ha k :=
    (isPreconnected_connectedComponent.image (fun Ψ : g.PseudoIsom ↦ k * Ψ * k⁻¹)
      (((continuous_mul_right_pseudoIsom k⁻¹).comp
        (continuous_mul_left_pseudoIsom k)).continuousOn)).subset_connectedComponent
      ⟨1, mem_connectedComponent, by simp⟩ ⟨a, ha, rfl⟩

/-- `g.isomIdentityComponent` is a connected topological space. -/
instance connectedSpace_isomIdentityComponent : ConnectedSpace g.isomIdentityComponent :=
  Subtype.connectedSpace isConnected_connectedComponent

/-- `g.isomIdentityComponent` acts faithfully on `M₁`. -/
instance instFaithfulSMulIsomIdentityComponent : FaithfulSMul g.isomIdentityComponent M₁ :=
  ⟨fun h ↦ Subtype.ext (PseudoRiemannianIsometry.ext h)⟩

/-- Each element of `g.isomIdentityComponent` acts smoothly on `M₁`. -/
instance instContMDiffConstSMulIsomIdentityComponent :
    ContMDiffConstSMul I₁ ∞ g.isomIdentityComponent M₁ :=
  ⟨fun Φ ↦ Φ.val.contMDiff⟩

/-- Any continuous map from a preconnected space sending a basepoint into `g.isomIdentityComponent`
takes all values in `g.isomIdentityComponent`. -/
theorem mem_isomIdentityComponent_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → g.PseudoIsom} (hf : Continuous f) {x₀ : X}
    (hx₀ : f x₀ ∈ g.isomIdentityComponent) (x : X) :
    f x ∈ g.isomIdentityComponent := by
  rw [mem_isomIdentityComponent_iff, connectedComponent_eq hx₀]
  exact (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponent
    ⟨x₀, mem_univ x₀, rfl⟩ ⟨x, mem_univ x, rfl⟩

/-- Functoriality under continuous homomorphisms from preconnected monoids: any continuous monoid
homomorphism `φ : G →* g.PseudoIsom` from a preconnected monoid `G` lands inside
`g.isomIdentityComponent`. -/
theorem apply_mem_isomIdentityComponent_of_continuous {G : Type*} [Monoid G] [TopologicalSpace G]
    [PreconnectedSpace G] {φ : G →* g.PseudoIsom} (hφ : Continuous φ) (x : G) :
    φ x ∈ g.isomIdentityComponent :=
  mem_isomIdentityComponent_of_preconnectedSpace hφ
    (by rw [φ.map_one]; exact g.isomIdentityComponent.one_mem) x

/-- Induced group homomorphism `G →* g.isomIdentityComponent` from a continuous homomorphism
`φ : G →* g.PseudoIsom` out of a preconnected group `G`. -/
def liftIsomIdentityComponent {G : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
    (φ : G →* g.PseudoIsom) (hφ : Continuous φ) : G →* g.isomIdentityComponent :=
  φ.codRestrict g.isomIdentityComponent (apply_mem_isomIdentityComponent_of_continuous hφ)

theorem liftIsomIdentityComponent_def {G : Type*} [Group G] [TopologicalSpace G]
    [PreconnectedSpace G] (φ : G →* g.PseudoIsom) (hφ : Continuous φ) :
    liftIsomIdentityComponent φ hφ =
      φ.codRestrict g.isomIdentityComponent (apply_mem_isomIdentityComponent_of_continuous hφ) :=
  rfl

@[simp, grind =] theorem coe_liftIsomIdentityComponent_apply {G : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] (φ : G →* g.PseudoIsom) (hφ : Continuous φ) (x : G) :
    (liftIsomIdentityComponent φ hφ x : g.PseudoIsom) = φ x := rfl

/-- Any continuous homomorphism `ψ : g.PseudoIsom →* h.PseudoIsom` maps `g.isomIdentityComponent`
into `h.isomIdentityComponent`. -/
theorem map_isomIdentityComponent_le {ψ : g.PseudoIsom →* h.PseudoIsom} (hψ : Continuous ψ) :
    g.isomIdentityComponent.map ψ ≤ h.isomIdentityComponent := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact apply_mem_isomIdentityComponent_of_continuous (G := g.isomIdentityComponent)
    (φ := ψ.comp g.isomIdentityComponent.subtype) (hψ.comp continuous_subtypeVal) ⟨Φ, hΦ⟩

end PseudoIsomGroup

end ContMDiffNondegenerateMetric

/-! ### Homogeneity and Non-Vacuity Witnesses -/

/-- Typeclass asserting that `(M₁, g)` is a **homogeneous pseudo-Riemannian manifold**: its
self-isometry group `g.PseudoIsom` acts pretransitively on `M₁`. -/
class IsHomogeneousPseudoRiemannian
    (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) : Prop where
  /-- Pretransitivity of `g.PseudoIsom` on `M₁`. -/
  isPretransitive : MulAction.IsPretransitive g.PseudoIsom M₁

attribute [instance] IsHomogeneousPseudoRiemannian.isPretransitive

theorem isHomogeneousPseudoRiemannian_def
    (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    IsHomogeneousPseudoRiemannian g ↔ MulAction.IsPretransitive g.PseudoIsom M₁ :=
  ⟨fun h ↦ h.isPretransitive, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isHomogeneousPseudoRiemannian_iff
    (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    IsHomogeneousPseudoRiemannian g ↔ MulAction.IsPretransitive g.PseudoIsom M₁ :=
  isHomogeneousPseudoRiemannian_def g

/-- On a homogeneous pseudo-Riemannian manifold, any two points are linked by a self-isometry. -/
theorem exists_pseudoIsom_apply_eq {g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    [IsHomogeneousPseudoRiemannian g] (x y : M₁) : ∃ Φ : g.PseudoIsom, Φ x = y :=
  MulAction.exists_smul_eq g.PseudoIsom x y

/-- Any pretransitive action on `M₁` realized by self-isometries makes `(M₁, g)` homogeneous. -/
theorem IsHomogeneousPseudoRiemannian.of_smul {G : Type*} [Group G] [MulAction G M₁]
    [MulAction.IsPretransitive G M₁] {g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    (ρ : G → g.PseudoIsom) (hρ : ∀ (γ : G) (x : M₁), ρ γ x = γ • x) :
    IsHomogeneousPseudoRiemannian g :=
  ⟨⟨fun x y ↦ by obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq G x y; exact ⟨ρ γ, hρ γ x⟩⟩⟩

/-- On a homogeneous pseudo-Riemannian manifold `(M₁, g)`, the pointwise signature `g.signature`
is globally constant across `M₁` (even if `M₁` is disconnected). -/
theorem ContMDiffNondegenerateMetric.signature_eq_of_isHomogeneousPseudoRiemannian
    (g : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) [IsHomogeneousPseudoRiemannian g]
    (x y : M₁) : g.signature x = g.signature y := by
  obtain ⟨Φ, rfl⟩ := exists_pseudoIsom_apply_eq (g := g) y x; exact Φ.signature_apply y

/-- Transport of `IsHomogeneousPseudoRiemannian` along a pseudo-Riemannian isometry. -/
theorem PseudoRiemannianIsometry.isHomogeneousPseudoRiemannian
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (Φ : PseudoRiemannianIsometry g₁ g₂) [IsHomogeneousPseudoRiemannian g₁] :
    IsHomogeneousPseudoRiemannian g₂ :=
  ⟨⟨fun y₁ y₂ ↦ by
    obtain ⟨Ψ, hΨ⟩ := exists_pseudoIsom_apply_eq (g := g₁) (Φ.symm y₁) (Φ.symm y₂)
    exact ⟨Φ.conjMulEquiv Ψ, by simp [hΨ]⟩⟩⟩

/-- Homogeneity is invariant under pseudo-Riemannian isometries. -/
theorem PseudoRiemannianIsometry.isHomogeneousPseudoRiemannian_iff
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (Φ : PseudoRiemannianIsometry g₁ g₂) :
    IsHomogeneousPseudoRiemannian g₂ ↔ IsHomogeneousPseudoRiemannian g₁ :=
  ⟨fun _ ↦ Φ.symm.isHomogeneousPseudoRiemannian, fun _ ↦ Φ.isHomogeneousPseudoRiemannian⟩

/-- Pointwise signature of a smooth Riemannian bundle metric `ofRiemannianBundle I₁ M₁` is
`(Module.finrank ℝ E₁, 0)`. -/
@[simp, grind =] theorem ContMDiffNondegenerateMetric.signature_ofRiemannianBundle
    [FiniteDimensional ℝ E₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)] (x : M₁) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I₁ M₁).signature x =
      (Module.finrank ℝ E₁, 0) := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by norm_num)
  let e := (trivializationAt E₁ (TangentSpace I₁) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt E₁ (TangentSpace I₁) x)
  have : FiniteDimensional ℝ (TangentSpace I₁ x) := e.symm.toLinearEquiv.finiteDimensional
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I₁ M₁
  let Q : QuadraticForm ℝ (TangentSpace I₁ x) := (g x).toBilinForm.toQuadraticMap
  have hneg : sigNeg Q = 0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp fun v ↦ by
    change 0 ≤ g x v v
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]; exact real_inner_self_nonneg
  have hnd : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
  rw [hneg, add_zero, e.toLinearEquiv.finrank_eq] at hsum
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsum
  · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg

end PseudoRiemannianIsometry

section HomogeneityWitnesses

/-- Positive `[Nontrivial]` witness: the standard Riemannian metric on `ℝ` is homogeneous. -/
instance isHomogeneousPseudoRiemannian_real :
    IsHomogeneousPseudoRiemannian (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ) where
  isPretransitive := ⟨fun x y ↦ by
    let d : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toEquiv := Equiv.addLeft (y - x)
        contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
        contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id) }
    refine ⟨⟨d, fun z u v ↦ ?_⟩, sub_add_cancel y x⟩
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    have hd (w : TangentSpace 𝓘(ℝ, ℝ) z) :
        NormedSpace.fromTangentSpace (d z) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) d z w) =
          NormedSpace.fromTangentSpace z w := by
      have hdf : fderiv ℝ (⇑d) z = ContinuousLinearMap.id ℝ ℝ :=
        ((hasFDerivAt_id z).const_add (y - x)).fderiv
      rw [mfderiv_eq_fderiv, hdf]
      change NormedSpace.fromTangentSpace (d z)
        ((NormedSpace.fromTangentSpace (d z)).symm (NormedSpace.fromTangentSpace z w)) = _
      exact LinearEquiv.apply_symm_apply _ _
    change NormedSpace.fromTangentSpace (d z) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) d z v) *
        NormedSpace.fromTangentSpace (d z) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) d z u) =
      NormedSpace.fromTangentSpace z v * NormedSpace.fromTangentSpace z u
    rw [hd u, hd v]⟩

/-- Punctured real line `{x : ℝ | x ≠ 0}` as an open smooth submanifold of `ℝ`. -/
abbrev PuncturedReal : TopologicalSpace.Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- `PuncturedReal` is `[Nontrivial]`, witnessed by `1` and `-1`. -/
instance instNontrivialPuncturedReal : Nontrivial PuncturedReal :=
  ⟨⟨1, one_ne_zero⟩, ⟨-1, by norm_num⟩, fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩

/-- Smooth nondegenerate metric $g_x(u, v) = x \cdot g_{\mathbb{R}}(d\iota_x u, d\iota_x v)$
(`x · dx²`) on `PuncturedReal = ℝ \ {0}`. -/
def puncturedRealSignedMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := PuncturedReal) :=
  let gℝ := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ
  let pb := pullbackBilinSection (M₁ := PuncturedReal) (M₂ := ℝ)
    Subtype.val contMDiff_subtypeVal gℝ.toContMDiffSection
  { toContMDiffSection :=
      { toFun := fun x ↦ (x.val : ℝ) • pb x
        contMDiff_toFun := ContMDiff.smul_section (f := fun x : PuncturedReal ↦ (x.val : ℝ))
          contMDiff_subtypeVal pb.contMDiff }
    symm := fun x ↦ ⟨fun u v ↦ by
      change x.val * gℝ x.val _ _ = x.val * gℝ x.val _ _; rw [gℝ.apply_comm]⟩
    nondegenerate := fun x ↦ by
      have hside : ∀ u, (∀ v, x.val * gℝ x.val (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x u)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x v) = 0) → u = 0 := fun u hu ↦ by
        have hu' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x u = 0 :=
          (gℝ.nondegenerate x.val).1 _ fun w ↦ by
            obtain ⟨v, hv⟩ : ∃ v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x v = w :=
              ⟨(tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm w, by
                rw [mfderiv_subtype_val]; exact ContinuousLinearEquiv.apply_symm_apply _ _⟩
            rw [← hv]; exact (mul_eq_zero.mp (hu v)).resolve_left x.property
        exact mfderiv_subtype_val_injective (I := 𝓘(ℝ, ℝ)) x
          (hu'.trans (map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x)).symm)
      refine ⟨hside, fun u hu ↦ hside u fun v ↦ ?_⟩
      rw [gℝ.apply_comm]; exact hu v }

theorem puncturedRealSignedMetric_def (x : PuncturedReal) :
    puncturedRealSignedMetric x =
      (x.val : ℝ) • pullbackBilinSection (M₁ := PuncturedReal) (M₂ := ℝ)
        Subtype.val contMDiff_subtypeVal
        (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ).toContMDiffSection x := rfl

@[simp, grind =] theorem puncturedRealSignedMetric_apply (x : PuncturedReal)
    (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    puncturedRealSignedMetric x u v =
      x.val * (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ) x.val
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x u)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Subtype.val x v) := rfl

private theorem quadraticEquiv_puncturedRealSignedMetric (x : PuncturedReal) :
    QuadraticMap.Equivalent (puncturedRealSignedMetric x).toBilinForm.toQuadraticMap
      (x.val • ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ x.val
        ).toBilinForm.toQuadraticMap)) :=
  ⟨{ toLinearEquiv := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).toLinearEquiv
     map_app' := fun u ↦ by
       change x.val * (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ) x.val
         (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x u) (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x u) =
         puncturedRealSignedMetric x u u
       rw [puncturedRealSignedMetric_apply, mfderiv_subtype_val]; rfl }⟩

private theorem sigPos_sigNeg_real_at (y : ℝ) :
    sigPos ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ y
        ).toBilinForm.toQuadraticMap) = 1 ∧
      sigNeg ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ y
        ).toBilinForm.toQuadraticMap) = 0 := by
  let gℝ := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, ℝ) ℝ
  have hsig : gℝ.signature y = (1, 0) := by
    rw [ContMDiffNondegenerateMetric.signature_ofRiemannianBundle (I₁ := 𝓘(ℝ, ℝ)) (M₁ := ℝ) y,
      Module.finrank_self]
  exact ⟨by rw [← gℝ.signature_fst y, hsig], by rw [← gℝ.signature_snd y, hsig]⟩

/-- On `{x ∈ PuncturedReal | 0 < x}`, `puncturedRealSignedMetric` has Riemannian signature
`(1, 0)`. -/
theorem signature_puncturedRealSignedMetric_of_pos {x : PuncturedReal} (hx : 0 < x.val) :
    puncturedRealSignedMetric.signature x = (1, 0) := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_real_at x.val
  have heq := quadraticEquiv_puncturedRealSignedMetric x
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_smul_of_pos _ hx, hp]
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_smul_of_pos _ hx, hn]

/-- On `{x ∈ PuncturedReal | x < 0}`, `puncturedRealSignedMetric` has negative-definite signature
`(0, 1)`. -/
theorem signature_puncturedRealSignedMetric_of_neg {x : PuncturedReal} (hx : x.val < 0) :
    puncturedRealSignedMetric.signature x = (0, 1) := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_real_at x.val
  have heq := quadraticEquiv_puncturedRealSignedMetric x
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_smul_of_neg _ hx, hn]
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_smul_of_neg _ hx, hp]

/-- Negative `[Nontrivial]` witness: `puncturedRealSignedMetric` (`x · dx²` on `ℝ \ {0}`) is not
homogeneous because its signatures at `1` (`(1, 0)`) and `-1` (`(0, 1)`) differ. -/
theorem not_isHomogeneousPseudoRiemannian_puncturedRealSignedMetric :
    ¬ IsHomogeneousPseudoRiemannian puncturedRealSignedMetric := by
  intro hhom
  let pPos : PuncturedReal := ⟨1, one_ne_zero⟩
  let pNeg : PuncturedReal := ⟨-1, by norm_num⟩
  have hsig := puncturedRealSignedMetric.signature_eq_of_isHomogeneousPseudoRiemannian pPos pNeg
  rw [signature_puncturedRealSignedMetric_of_pos (x := pPos) one_pos,
    signature_puncturedRealSignedMetric_of_neg (x := pNeg) (by norm_num : (-1 : ℝ) < 0)] at hsig
  exact absurd (congrArg Prod.fst hsig) one_ne_zero

end HomogeneityWitnesses

end TauCeti.Manifold

end
