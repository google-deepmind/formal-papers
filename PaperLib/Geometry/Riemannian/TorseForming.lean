/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Torse-Forming, Concircular, Torqued, and Anti-Torqued Vector Fields

Riemannian theory of geodesic, torse-forming, concircular, torqued, and anti-torqued vector fields
on finite-dimensional smooth Riemannian manifolds (`IsManifold`, `RiemannianBundle`,
`IsContMDiffRiemannianBundle`, `leviCivitaConnection I M`).

A vector field `V` is:
* **geodesic** (`IsGeodesicVectorField`) if `∇_V V = 0`;
* **torse-forming** (`IsTorseFormingField`) with conformal scalar `f` and generating 1-form `ω`
  if `∇_u V = f(x) u + ω_x(u) V(x)`;
* **concircular** (`IsConcircularField`) with conformal scalar `f` if `∇_u V = f(x) u`;
* **torqued** (`IsTorquedField`) if `V` is nowhere zero, torse-forming, and `ω_x(V(x)) = 0`;
* **anti-torqued** (`IsAntiTorquedField`) with conformal scalar `f` if `V` is nowhere zero and
  `∇_u V = f(x) (u - ⟪u, V(x)⟫ V(x))`.

## Main declarations

* **Core definitions & API**: `IsGeodesicVectorField`, `IsTorseFormingField`,
  `IsConcircularField`, `isTorseFormingField_zero_iff_isConcircularField`, `IsTorquedField`,
  `IsTorquedField.inner_rieszDual_eq_zero`, `IsAntiTorquedField`,
  `isAntiTorquedField_iff_isTorseFormingField`, and `IsLocalRiemannianIsometry` pullback lemmas.
* **Structure of anti-torqued fields**: `IsAntiTorquedField.isGeodesicVectorField_of_norm_eq_one`,
  `IsAntiTorquedField.eq_zero_of_isConcircularField`,
  `IsAntiTorquedField.not_isConcircularField`,
  `IsAntiTorquedField.not_isConcircularField_of_finrank`, `unitField`, `contMDiff_unitField`,
  `IsAntiTorquedField.unitField_isAntiTorquedField`,
  `IsAntiTorquedField.unitField_isGeodesicVectorField`,
  `IsAntiTorquedField.mvfderiv_norm_unitField`,
  `IsAntiTorquedField.mvfderiv_norm_eq_zero_of_orth`,
  `IsAntiTorquedField.one_sub_norm_sq_mul_mvfderiv_eq_zero_of_orth`, and
  `IsAntiTorquedField.mvfderiv_div_norm_eq_zero_of_orth_of_norm_ne_one`.
* **Warped-product converse**: `openRealUnitField`, `warpedHorizontalLift`,
  `warpedProdOpenIntervalUnitLift`, `isAntiTorquedField_warpedHorizontalLift`,
  `isAntiTorquedField_warpedProd_openInterval`.
* **Euclidean radial & sharpness witnesses**: `puncturedEuclideanOpens`,
  `puncturedEuclideanMetric`, `puncturedEuclideanRadial`, `puncturedEuclideanUnitRadial`,
  `isConcircularField_puncturedEuclideanRadial`,
  `isAntiTorquedField_puncturedEuclideanUnitRadial`,
  `not_isConcircularField_puncturedEuclideanUnitRadial_two`,
  `isConcircularField_puncturedEuclideanUnitRadial_one`.

## References

* Muhittin Evren Aydin, Adela Mihai, Cihan Özgür, *Rectifying submanifolds of Riemannian
  manifolds with anti-torqued axis*, arXiv:2404.16788 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped InnerProductSpace Manifold Topology

namespace Manifold

/-! ### Section 1: Core Definitions, Equivalences, and Closure Properties -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A vector field `V` is a **geodesic vector field** if `∇_V V = 0` everywhere. -/
def IsGeodesicVectorField (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, leviCivitaConnection I M V x (V x) = 0

/-- Definitional unfolding of `IsGeodesicVectorField`. -/
theorem isGeodesicVectorField_def (V : Π x : M, TangentSpace I x) :
    IsGeodesicVectorField I V ↔ ∀ x : M, leviCivitaConnection I M V x (V x) = 0 := Iff.rfl

/-- Characterization of `IsGeodesicVectorField`. -/
theorem isGeodesicVectorField_iff (V : Π x : M, TangentSpace I x) :
    IsGeodesicVectorField I V ↔ ∀ x : M, leviCivitaConnection I M V x (V x) = 0 := Iff.rfl

/-- The zero vector field is a geodesic vector field. -/
theorem isGeodesicVectorField_zero :
    IsGeodesicVectorField I (0 : Π x : M, TangentSpace I x) := fun x ↦ by simp

variable {I} in
/-- A constant scalar multiple of a differentiable geodesic vector field is geodesic. -/
theorem IsGeodesicVectorField.const_smul {V : Π x : M, TangentSpace I x}
    (hV : IsGeodesicVectorField I V) (hVd : ∀ x, MDiffAt (T% V) x) (c : ℝ) :
    IsGeodesicVectorField I (c • V) := fun x ↦ by
  have hc : (c • V) = (fun _ : M ↦ c) • V := rfl
  change leviCivitaConnection I M (c • V) x (c • V x) = 0
  rw [hc, map_smul,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
      (hVd x) (mdifferentiableAt_const (c := c)) (V x),
    mvfderiv_const, zero_apply, zero_smul, add_zero, hV x, smul_zero, smul_zero]

/-- A vector field `V` is **torse-forming** with conformal scalar `f` and generating 1-form `ω`
if `∇_u V = f(x) u + ω_x(u) V(x)` for all `x` and `u ∈ T_x M`. -/
def IsTorseFormingField (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x),
    leviCivitaConnection I M V x u = f x • u + ω x u • V x

/-- Definitional unfolding of `IsTorseFormingField`. -/
theorem isTorseFormingField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsTorseFormingField I V f ω ↔
      ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M V x u = f x • u + ω x u • V x := Iff.rfl

/-- Characterization of `IsTorseFormingField`. -/
theorem isTorseFormingField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsTorseFormingField I V f ω ↔
      ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M V x u = f x • u + ω x u • V x := Iff.rfl

/-- The zero vector field is torse-forming with conformal scalar `0` and any generating 1-form. -/
theorem isTorseFormingField_zero (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsTorseFormingField I (0 : Π x : M, TangentSpace I x) 0 ω := fun x u ↦ by simp

variable {I} in
/-- The sum of two differentiable torse-forming fields sharing `ω` is torse-forming. -/
theorem IsTorseFormingField.add {V₁ V₂ : Π x : M, TangentSpace I x} {f₁ f₂ : M → ℝ}
    {ω : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hV₁ : IsTorseFormingField I V₁ f₁ ω)
    (hV₂ : IsTorseFormingField I V₂ f₂ ω) (hV₁d : ∀ x, MDiffAt (T% V₁) x)
    (hV₂d : ∀ x, MDiffAt (T% V₂) x) :
    IsTorseFormingField I (V₁ + V₂) (f₁ + f₂) ω := fun x u ↦ by
  have hadd := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add (hV₁d x) (hV₂d x)
    (Set.mem_univ x)
  rw [hadd, add_apply, hV₁ x u, hV₂ x u]
  simp only [Pi.add_apply, add_smul, smul_add]
  abel

variable {I} in
/-- Scaling a differentiable torse-forming field by `c : ℝ` gives conformal scalar `c • f`. -/
theorem IsTorseFormingField.const_smul {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hV : IsTorseFormingField I V f ω)
    (hVd : ∀ x, MDiffAt (T% V) x) (c : ℝ) :
    IsTorseFormingField I (c • V) (c • f) ω := fun x u ↦ by
  have hc : (c • V) = (fun _ : M ↦ c) • V := rfl
  rw [hc, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply
    (hVd x) (mdifferentiableAt_const (c := c)) u, mvfderiv_const, zero_apply, zero_smul, add_zero,
    hV x u, ← hc]
  simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, mul_comm c (ω x u)]

variable {I} in
/-- Rescaling a differentiable torse-forming field by a nowhere-vanishing differentiable scalar
`φ` shifts its generating 1-form by `φ⁻¹ dφ`. -/
theorem IsTorseFormingField.smul {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hV : IsTorseFormingField I V f ω)
    (hVd : ∀ x, MDiffAt (T% V) x) {φ : M → ℝ} (hφ : ∀ x, MDiffAt φ x) (hφ₀ : ∀ x, φ x ≠ 0) :
    IsTorseFormingField I (φ • V) (φ * f)
      (fun x ↦ ω x + (φ x)⁻¹ • mvfderiv I φ x) := fun x u ↦ by
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply (hVd x) (hφ x) u,
    hV x u]
  simp only [Pi.mul_apply, Pi.smul_apply', smul_eq_mul, add_apply, smul_apply, smul_add, smul_smul]
  rw [add_mul, add_smul, mul_comm (ω x u) (φ x), mul_comm ((φ x)⁻¹) ((d% φ x) u), mul_assoc,
    inv_mul_cancel₀ (hφ₀ x), mul_one, add_assoc]

/-- A vector field `V` is **concircular** with conformal scalar `f` if `∇_u V = f(x) u`. -/
def IsConcircularField (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M V x u = f x • u

/-- Definitional unfolding of `IsConcircularField`. -/
theorem isConcircularField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsConcircularField I V f ↔
      ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M V x u = f x • u := Iff.rfl

/-- Characterization of `IsConcircularField`. -/
theorem isConcircularField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsConcircularField I V f ↔
      ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M V x u = f x • u := Iff.rfl

/-- Torse-forming with vanishing generating 1-form `ω = 0` is equivalent to concircular. -/
theorem isTorseFormingField_zero_iff_isConcircularField (V : Π x : M, TangentSpace I x)
    (f : M → ℝ) :
    IsTorseFormingField I V f 0 ↔ IsConcircularField I V f := by
  simp [isTorseFormingField_iff, isConcircularField_iff]

variable {I} in
/-- Every concircular vector field is torse-forming with zero generating 1-form. -/
theorem IsConcircularField.isTorseFormingField {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : IsConcircularField I V f) : IsTorseFormingField I V f 0 :=
  (isTorseFormingField_zero_iff_isConcircularField I V f).2 hV

/-- The zero vector field is concircular with conformal scalar `0`. -/
theorem isConcircularField_zero :
    IsConcircularField I (0 : Π x : M, TangentSpace I x) 0 :=
  (isTorseFormingField_zero_iff_isConcircularField I 0 0).1 (isTorseFormingField_zero I 0)

variable {I} in
/-- The sum of two differentiable concircular vector fields is concircular. -/
theorem IsConcircularField.add {V₁ V₂ : Π x : M, TangentSpace I x} {f₁ f₂ : M → ℝ}
    (hV₁ : IsConcircularField I V₁ f₁) (hV₂ : IsConcircularField I V₂ f₂)
    (hV₁d : ∀ x, MDiffAt (T% V₁) x) (hV₂d : ∀ x, MDiffAt (T% V₂) x) :
    IsConcircularField I (V₁ + V₂) (f₁ + f₂) :=
  (isTorseFormingField_zero_iff_isConcircularField I _ _).1
    (hV₁.isTorseFormingField.add hV₂.isTorseFormingField hV₁d hV₂d)

variable {I} in
/-- Scaling a differentiable concircular vector field by `c : ℝ` preserves concircularity. -/
theorem IsConcircularField.const_smul {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : IsConcircularField I V f) (hVd : ∀ x, MDiffAt (T% V) x) (c : ℝ) :
    IsConcircularField I (c • V) (c • f) :=
  (isTorseFormingField_zero_iff_isConcircularField I _ _).1
    (hV.isTorseFormingField.const_smul hVd c)

variable {I} in
/-- Negating a differentiable concircular vector field negates its conformal scalar. -/
theorem IsConcircularField.neg {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : IsConcircularField I V f) (hVd : ∀ x, MDiffAt (T% V) x) :
    IsConcircularField I (-V) (-f) := by
  simpa using hV.const_smul hVd (-1 : ℝ)

variable {I} in
/-- A concircular geodesic field has vanishing conformal scalar where `V x ≠ 0`. -/
theorem IsConcircularField.eq_zero_of_isGeodesicVectorField {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} (hV : IsConcircularField I V f) (hgeo : IsGeodesicVectorField I V)
    {x : M} (hx : V x ≠ 0) : f x = 0 := by
  have h0 : f x • V x = 0 := by rw [← hV x (V x), hgeo x]
  exact (smul_eq_zero.mp h0).resolve_right hx

/-- A vector field `V` is **torqued** with `(f, ω)` if `V` is nowhere vanishing, torse-forming
with `(f, ω)`, and `ω_x(V(x)) = 0` everywhere. -/
def IsTorquedField (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (∀ x : M, V x ≠ 0) ∧ IsTorseFormingField I V f ω ∧ ∀ x : M, ω x (V x) = 0

/-- Definitional unfolding of `IsTorquedField`. -/
theorem isTorquedField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsTorquedField I V f ω ↔
      (∀ x : M, V x ≠ 0) ∧ IsTorseFormingField I V f ω ∧ ∀ x : M, ω x (V x) = 0 := Iff.rfl

/-- Characterization of `IsTorquedField`. -/
theorem isTorquedField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsTorquedField I V f ω ↔
      (∀ x : M, V x ≠ 0) ∧ IsTorseFormingField I V f ω ∧ ∀ x : M, ω x (V x) = 0 := Iff.rfl

section TorquedAPI

variable {I} {V : Π x : M, TangentSpace I x} {f : M → ℝ}
  {ω : Π x : M, TangentSpace I x →L[ℝ] ℝ}

/-- A torqued vector field is nowhere vanishing. -/
theorem IsTorquedField.ne_zero (hV : IsTorquedField I V f ω) (x : M) : V x ≠ 0 := hV.1 x

/-- Every torqued vector field is torse-forming. -/
theorem IsTorquedField.isTorseFormingField (hV : IsTorquedField I V f ω) :
    IsTorseFormingField I V f ω := hV.2.1

/-- The generating 1-form of a torqued vector field vanishes on `V` itself. -/
theorem IsTorquedField.apply_self_eq_zero (hV : IsTorquedField I V f ω) (x : M) :
    ω x (V x) = 0 := hV.2.2 x

/-- The Riesz dual vector of the generating 1-form of a torqued field is orthogonal to `V`. -/
theorem IsTorquedField.inner_rieszDual_eq_zero (hV : IsTorquedField I V f ω) (x : M) :
    inner ℝ (rieszDual (I := I) x (ω x)) (V x) = 0 := by
  rw [inner_rieszDual, hV.apply_self_eq_zero x]

/-- Every nowhere-vanishing concircular vector field is torqued with generating 1-form `0`. -/
theorem IsConcircularField.isTorquedField (hV : IsConcircularField I V f)
    (hne : ∀ x : M, V x ≠ 0) : IsTorquedField I V f 0 :=
  ⟨hne, hV.isTorseFormingField, fun _ ↦ rfl⟩

end TorquedAPI

/-- A vector field `V` is **anti-torqued** with conformal scalar `f` if `V` is nowhere vanishing
and `∇_u V = f(x) (u - ⟪u, V(x)⟫ V(x))` for all `x` and `u ∈ T_x M`. -/
def IsAntiTorquedField (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  (∀ x : M, V x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x),
    leviCivitaConnection I M V x u = f x • (u - inner ℝ u (V x) • V x)

/-- Definitional unfolding of `IsAntiTorquedField`. -/
theorem isAntiTorquedField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsAntiTorquedField I V f ↔
      (∀ x : M, V x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M V x u = f x • (u - inner ℝ u (V x) • V x) := Iff.rfl

/-- Characterization of `IsAntiTorquedField`. -/
theorem isAntiTorquedField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsAntiTorquedField I V f ↔
      (∀ x : M, V x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M V x u = f x • (u - inner ℝ u (V x) • V x) := Iff.rfl

/-- An anti-torqued field is equivalent to a nowhere-vanishing torse-forming field with generating
1-form `fun x ↦ -f x • innerSL ℝ (V x)`. -/
theorem isAntiTorquedField_iff_isTorseFormingField (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsAntiTorquedField I V f ↔
      (∀ x : M, V x ≠ 0) ∧ IsTorseFormingField I V f (fun x ↦ -f x • innerSL ℝ (V x)) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x u ↦ ?_
  simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_comm (V x) u, smul_eq_mul,
    sub_eq_add_neg, neg_smul, smul_add, smul_neg, smul_smul]

section AntiTorquedAPI

variable {I} {V : Π x : M, TangentSpace I x} {f : M → ℝ}

/-- An anti-torqued vector field is nowhere vanishing. -/
theorem IsAntiTorquedField.ne_zero (hV : IsAntiTorquedField I V f) (x : M) : V x ≠ 0 := hV.1 x

/-- Pointwise covariant derivative formula for an anti-torqued vector field. -/
theorem IsAntiTorquedField.leviCivitaConnection_apply (hV : IsAntiTorquedField I V f) (x : M)
    (u : TangentSpace I x) :
    leviCivitaConnection I M V x u = f x • (u - inner ℝ u (V x) • V x) := hV.2 x u

/-- Covariant derivative along itself: `∇_V V = f(x) (1 - ‖V(x)‖²) V(x)`. -/
theorem IsAntiTorquedField.leviCivitaConnection_self (hV : IsAntiTorquedField I V f) (x : M) :
    leviCivitaConnection I M V x (V x) = (f x * (1 - ‖V x‖ ^ 2)) • V x := by
  rw [hV.leviCivitaConnection_apply x (V x), real_inner_self_eq_norm_sq, smul_sub, smul_smul]
  nth_rw 1 [← one_smul ℝ (V x)]
  rw [smul_smul, ← sub_smul, mul_one, mul_sub, mul_one]

/-- An anti-torqued vector field is torse-forming with `ω x = -f x • innerSL ℝ (V x)`. -/
theorem IsAntiTorquedField.isTorseFormingField (hV : IsAntiTorquedField I V f) :
    IsTorseFormingField I V f (fun x ↦ -f x • innerSL ℝ (V x)) :=
  ((isAntiTorquedField_iff_isTorseFormingField I V f).1 hV).2

/-- An anti-torqued vector field that is also torqued with `-f • innerSL ℝ (V x)` has `f = 0`. -/
theorem IsAntiTorquedField.eq_zero_of_isTorquedField (hV : IsAntiTorquedField I V f)
    (ht : IsTorquedField I V f (fun x ↦ -f x • innerSL ℝ (V x))) (x : M) : f x = 0 := by
  have h0 := ht.apply_self_eq_zero x
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, neg_mul,
    neg_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h0
  exact h0.resolve_right (hV.ne_zero x)

end AntiTorquedAPI

end CoreDefinitions

section RieszDualHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Riesz dual of the canonical generating 1-form of an anti-torqued field is `-f • V`. -/
theorem IsAntiTorquedField.rieszDual_form (V : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M) :
    rieszDual (I := I) x (-f x • innerSL ℝ (V x)) = -f x • V x := by
  symm
  rw [eq_rieszDual_iff_inner_eq]
  intro w
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, neg_mul]

end RieszDualHelper

/-! ### Section 2: Pullback Invariance under Local Riemannian Isometries -/

section PullbackInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {φ : M → N}

/-- Pullback of a differentiable geodesic vector field along a local Riemannian isometry. -/
theorem IsGeodesicVectorField.mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    {V : Π y : N, TangentSpace J y} (hV : IsGeodesicVectorField J V)
    (hVd : ∀ x : M, MDiffAt (T% V) (φ x)) :
    IsGeodesicVectorField I (VectorField.mpullback I J φ V) := fun x ↦ by
  apply hφ.mfderiv_injective x
  rw [hφ.mfderiv_leviCivitaConnection_mpullback (hVd x), hφ.mfderiv_apply_mpullback, hV (φ x),
    map_zero]

/-- Pullback of a differentiable torse-forming field along a local Riemannian isometry. -/
theorem IsTorseFormingField.mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    {V : Π y : N, TangentSpace J y} {f : N → ℝ} {ω : Π y : N, TangentSpace J y →L[ℝ] ℝ}
    (hV : IsTorseFormingField J V f ω) (hVd : ∀ x : M, MDiffAt (T% V) (φ x)) :
    IsTorseFormingField I (VectorField.mpullback I J φ V) (f ∘ φ)
      (fun x ↦ (ω (φ x)).comp (mfderiv I J φ x)) := fun x u ↦ by
  apply hφ.mfderiv_injective x
  rw [hφ.mfderiv_leviCivitaConnection_mpullback (hVd x), hV (φ x) (mfderiv I J φ x u), map_add,
    map_smul, map_smul, hφ.mfderiv_apply_mpullback]
  rfl

/-- Pullback of a differentiable concircular field along a local Riemannian isometry. -/
theorem IsConcircularField.mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    {V : Π y : N, TangentSpace J y} {f : N → ℝ} (hV : IsConcircularField J V f)
    (hVd : ∀ x : M, MDiffAt (T% V) (φ x)) :
    IsConcircularField I (VectorField.mpullback I J φ V) (f ∘ φ) := fun x u ↦ by
  have htf := hV.isTorseFormingField.mpullback hφ hVd x u
  simpa only [Pi.zero_apply, ContinuousLinearMap.zero_comp, zero_apply, zero_smul, add_zero]
    using htf

/-- Pullback of a differentiable torqued field along a local Riemannian isometry. -/
theorem IsTorquedField.mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    {V : Π y : N, TangentSpace J y} {f : N → ℝ} {ω : Π y : N, TangentSpace J y →L[ℝ] ℝ}
    (hV : IsTorquedField J V f ω) (hVd : ∀ x : M, MDiffAt (T% V) (φ x)) :
    IsTorquedField I (VectorField.mpullback I J φ V) (f ∘ φ)
      (fun x ↦ (ω (φ x)).comp (mfderiv I J φ x)) := by
  refine ⟨fun x h0 ↦ hV.ne_zero (φ x) ?_, hV.isTorseFormingField.mpullback hφ hVd, fun x ↦ ?_⟩
  · rw [← hφ.mfderiv_apply_mpullback V x, h0, map_zero]
  · simp only [ContinuousLinearMap.comp_apply, hφ.mfderiv_apply_mpullback,
      hV.apply_self_eq_zero (φ x)]

/-- Pullback of a differentiable anti-torqued field along a local Riemannian isometry. -/
theorem IsAntiTorquedField.mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    {V : Π y : N, TangentSpace J y} {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (hVd : ∀ x : M, MDiffAt (T% V) (φ x)) :
    IsAntiTorquedField I (VectorField.mpullback I J φ V) (f ∘ φ) := by
  refine ⟨fun x h0 ↦ hV.ne_zero (φ x) ?_, fun x u ↦ ?_⟩
  · rw [← hφ.mfderiv_apply_mpullback V x, h0, map_zero]
  · apply hφ.mfderiv_injective x
    rw [hφ.mfderiv_leviCivitaConnection_mpullback (hVd x),
      hV.leviCivitaConnection_apply (φ x) (mfderiv I J φ x u), map_smul, map_sub, map_smul,
      hφ.mfderiv_apply_mpullback, ← hφ.inner_mfderiv x u (VectorField.mpullback I J φ V x),
      hφ.mfderiv_apply_mpullback]
    rfl

end PullbackInvariance

open scoped ContDiff

/-! ### Section 3: Structure of Anti-Torqued Vector Fields -/

section OrthogonalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- In dimension at least `2`, every tangent vector admits a nonzero orthogonal tangent vector. -/
theorem exists_inner_eq_zero_ne_zero_of_two_le_finrank
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M) (v : TangentSpace I x) :
    ∃ u : TangentSpace I x, inner ℝ u v = 0 ∧ u ≠ 0 := by
  have _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hfin : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let e₀ : TangentSpace I x := b ⟨0, by omega⟩
  let e₁ : TangentSpace I x := b ⟨1, by omega⟩
  have he01 : inner ℝ e₀ e₁ = 0 := b.orthonormal.2 (by simp)
  have he00 : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow]
  by_cases h0 : inner ℝ e₁ v = 0
  · exact ⟨e₁, h0, b.orthonormal.ne_zero _⟩
  · refine ⟨e₀ - (inner ℝ e₀ v / inner ℝ e₁ v) • e₁, ?_, ?_⟩
    · simp only [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ h0, sub_self]
    · intro hzero
      have hdot : inner ℝ e₀ (e₀ - (inner ℝ e₀ v / inner ℝ e₁ v) • e₁) = 0 := by
        rw [hzero, inner_zero_right]
      simp only [inner_sub_right, real_inner_smul_right, he00, he01, mul_zero, sub_zero] at hdot
      exact one_ne_zero hdot

end OrthogonalExistence

section AntiTorquedAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {V : Π x : M, TangentSpace I x} {f : M → ℝ}

/-- Every unit anti-torqued vector field is a geodesic vector field (`∇_V V = 0`). -/
theorem IsAntiTorquedField.isGeodesicVectorField_of_norm_eq_one
    (hV : IsAntiTorquedField I V f) (hunit : ∀ x : M, ‖V x‖ = 1) :
    IsGeodesicVectorField I V := fun x ↦ by
  rw [hV.leviCivitaConnection_self x, hunit x, one_pow, sub_self, mul_zero, zero_smul]

/-- If a unit anti-torqued vector field `V` is also concircular with `g`, then `g x = 0`. -/
theorem IsAntiTorquedField.eq_zero_of_isConcircularField (hV : IsAntiTorquedField I V f)
    {x : M} (hunit : ‖V x‖ = 1) {g : M → ℝ} (hg : IsConcircularField I V g) : g x = 0 := by
  have h1 : g x • V x = 0 := by
    rw [← hg x (V x), hV.leviCivitaConnection_self x, hunit, one_pow, sub_self, mul_zero,
      zero_smul]
  exact (smul_eq_zero.mp h1).resolve_right (hV.ne_zero x)

/-- If `f x ≠ 0` and there exists a nonzero vector orthogonal to `V x`, then `V` cannot be
concircular for any scalar function `g`. -/
theorem IsAntiTorquedField.not_isConcircularField (hV : IsAntiTorquedField I V f) {x : M}
    (hf : f x ≠ 0) (hu : ∃ u : TangentSpace I x, inner ℝ u (V x) = 0 ∧ u ≠ 0) :
    ¬ ∃ g : M → ℝ, IsConcircularField I V g := by
  rintro ⟨g, hg⟩
  obtain ⟨u, hu_orth, hu_ne⟩ := hu
  have h1 : g x = f x * (1 - ‖V x‖ ^ 2) :=
    smul_left_injective ℝ (hV.ne_zero x) <| by
      dsimp only
      rw [← hg x (V x), hV.leviCivitaConnection_self x]
  have h2 : g x = f x := smul_left_injective ℝ hu_ne <| by
    dsimp only
    rw [← hg x u, hV.leviCivitaConnection_apply x u, hu_orth, zero_smul, sub_zero]
  have hsq : f x * ‖V x‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq with hfx | hVx
  · exact hf hfx
  · exact hV.ne_zero x (norm_eq_zero.mp (sq_eq_zero_iff.mp hVx))

/-- On a manifold of dimension at least `2`, an anti-torqued vector field with `f x ≠ 0` at some
point `x` is never concircular. -/
theorem IsAntiTorquedField.not_isConcircularField_of_finrank (hV : IsAntiTorquedField I V f)
    (hdim : 2 ≤ Module.finrank ℝ E) {x : M} (hf : f x ≠ 0) :
    ¬ ∃ g : M → ℝ, IsConcircularField I V g :=
  hV.not_isConcircularField hf (exists_inner_eq_zero_ne_zero_of_two_le_finrank hdim x (V x))

end AntiTorquedAlgebraic

section UnitNormalization

section UnitDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The unit normalization `(‖V x‖)⁻¹ • V x` of a vector field `V`. -/
@[expose] def unitField (V : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (‖V x‖)⁻¹ • V x

/-- Definitional unfolding of `unitField`. -/
theorem unitField_def (V : Π x : M, TangentSpace I x) (x : M) :
    unitField V x = (‖V x‖)⁻¹ • V x := rfl

theorem unitField_apply (V : Π x : M, TangentSpace I x) (x : M) :
    unitField V x = (‖V x‖)⁻¹ • V x := rfl

/-- The unit normalization of a nonzero tangent vector has unit norm. -/
@[simp]
theorem norm_unitField {V : Π x : M, TangentSpace I x} {x : M} (hx : V x ≠ 0) :
    ‖unitField V x‖ = 1 := by
  rw [unitField_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The unit normalization of a nonzero tangent vector is nonzero. -/
theorem unitField_ne_zero {V : Π x : M, TangentSpace I x} {x : M} (hx : V x ≠ 0) :
    unitField V x ≠ 0 := fun h0 ↦ by
  have h1 := norm_unitField hx
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- The self-inner product of the unit normalization of a nonzero vector is `1`. -/
theorem inner_unitField_self {V : Π x : M, TangentSpace I x} {x : M} (hx : V x ≠ 0) :
    inner ℝ (unitField V x) (unitField V x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitField hx, one_pow]

/-- Orthogonality to `V x` is equivalent to orthogonality to `unitField V x` when `V x ≠ 0`. -/
theorem inner_unitField_eq_zero_iff {V : Π x : M, TangentSpace I x} {x : M} (hx : V x ≠ 0)
    (u : TangentSpace I x) :
    inner ℝ u (unitField V x) = 0 ↔ inner ℝ u (V x) = 0 := by
  rw [unitField_apply, real_inner_smul_right, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hx))

section Regularity

variable [IsManifold I 1 M]

private theorem mdifferentiableAt_norm_of_ne_zero
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : Π x : M, TangentSpace I x} {x : M} (hVx : MDiffAt (T% V) x) (hne : V x ≠ 0) :
    MDiffAt (fun y ↦ ‖V y‖) x := by
  have hsq : MDiffAt (fun y ↦ inner ℝ (V y) (V y)) x := mdifferentiableAt_inner hVx hVx
  have hne_sq : inner ℝ (V x) (V x) ≠ 0 := by
    rwa [real_inner_self_eq_norm_sq, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff]
  have hs := ((Real.contDiffAt_sqrt (n := 1) hne_sq).differentiableAt one_ne_zero).mdifferentiableAt
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    hs.comp x hsq

private theorem mvfderiv_inv_norm_of_ne_zero
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : Π x : M, TangentSpace I x} {x : M} (hVx : MDiffAt (T% V) x) (hne : V x ≠ 0)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ (‖V y‖)⁻¹) x u =
      -(‖V x‖ ^ 2)⁻¹ * mvfderiv I (fun y ↦ ‖V y‖) x u := by
  have hnorm_diff := mdifferentiableAt_norm_of_ne_zero hVx hne
  have hs := TauCeti.mvfderiv_scalar_comp hnorm_diff
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hne)).differentiableAt
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) hs
  simp only [Function.comp_def, smul_apply, smul_eq_mul,
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hne)).deriv] at hd
  exact hd

variable {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- The pointwise norm `y ↦ ‖V y‖` of a `C^n` nowhere-vanishing vector field is `C^n` at `x`. -/
theorem contMDiffAt_norm_of_ne_zero {V : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiffAt n (T% V) x) (hx : V x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ‖V y‖) x := by
  have hsq : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (V y) (V y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hV hV
  have hne : inner ℝ (V x) (V x) ≠ 0 := by
    rwa [real_inner_self_eq_norm_sq, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff]
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (Real.contDiffAt_sqrt hne).comp_contMDiffAt (f := fun y ↦ inner ℝ (V y) (V y)) hsq

/-- The pointwise norm `y ↦ ‖V y‖` of a `C^n` nowhere-vanishing vector field is `C^n` on `M`. -/
theorem contMDiff_norm_of_ne_zero {V : Π x : M, TangentSpace I x}
    (hV : CMDiff n (T% V)) (hne : ∀ x : M, V x ≠ 0) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ ‖V y‖) :=
  fun x ↦ contMDiffAt_norm_of_ne_zero (hV x) (hne x)

/-- The unit normalization `unitField V` of a `C^n` nowhere-vanishing vector field is `C^n` at
`x`. -/
theorem contMDiffAt_unitField {V : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiffAt n (T% V) x) (hx : V x ≠ 0) :
    CMDiffAt n (T% (unitField V)) x :=
  ((contMDiffAt_norm_of_ne_zero hV hx).inv₀ (norm_ne_zero_iff.mpr hx)).smul_section hV

/-- The unit normalization `unitField V` of a `C^n` nowhere-vanishing vector field is `C^n`. -/
theorem contMDiff_unitField {V : Π x : M, TangentSpace I x}
    (hV : CMDiff n (T% V)) (hne : ∀ x : M, V x ≠ 0) :
    CMDiff n (T% (unitField V)) :=
  fun x ↦ contMDiffAt_unitField (hV x) (hne x)

end Regularity

end UnitDef

section NormDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Directional derivative of `y ↦ ‖V y‖`: `d(‖V‖)_x(u) = ⟪∇_u V, V x⟫ / ‖V x‖`. -/
theorem mvfderiv_norm_of_ne_zero {V : Π x : M, TangentSpace I x} {x : M}
    (hVx : MDiffAt (T% V) x) (hne : V x ≠ 0) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ‖V y‖) x u =
      inner ℝ (leviCivitaConnection I M V x u) (V x) / ‖V x‖ := by
  have hnorm_diff : MDiffAt (fun y ↦ ‖V y‖) x := mdifferentiableAt_norm_of_ne_zero hVx hne
  have hprod : mvfderiv I (fun y ↦ ‖V y‖ * ‖V y‖) x u =
      2 * ‖V x‖ * mvfderiv I (fun y ↦ ‖V y‖) x u := by
    rw [mvfderiv_fun_mul hnorm_diff hnorm_diff]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hmetric := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E u) hVx hVx
  simp only [FiberBundle.extend_apply_self] at hmetric
  have heq : (fun y ↦ ‖V y‖ * ‖V y‖) = (fun y ↦ inner ℝ (V y) (V y)) :=
    funext fun y ↦ by rw [← sq, real_inner_self_eq_norm_sq]
  rw [heq, hmetric] at hprod
  have hsym : inner ℝ (V x) (leviCivitaConnection I M V x u) =
      inner ℝ (leviCivitaConnection I M V x u) (V x) := real_inner_comm _ _
  have hnx : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hnx]
  linarith

/-- Directional derivative of `‖V‖` for an anti-torqued field:
`d(‖V‖)_x(u) = f(x) (1 - ‖V x‖²) ⟪u, unitField V x⟫`. -/
theorem IsAntiTorquedField.mvfderiv_norm_eq {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : IsAntiTorquedField I V f) {x : M} (hVx : MDiffAt (T% V) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ‖V y‖) x u =
      f x * (1 - ‖V x‖ ^ 2) * inner ℝ u (unitField V x) := by
  rw [mvfderiv_norm_of_ne_zero hVx (hV.ne_zero x) u, hV.leviCivitaConnection_apply x u,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    unitField_apply, real_inner_smul_right]
  ring

/-- Along `E₁ = unitField V`, `d(‖V‖)_x(E₁(x)) = f(x) (1 - ‖V x‖²)`. -/
theorem IsAntiTorquedField.mvfderiv_norm_unitField {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : IsAntiTorquedField I V f) {x : M} (hVx : MDiffAt (T% V) x) :
    mvfderiv I (fun y ↦ ‖V y‖) x (unitField V x) = f x * (1 - ‖V x‖ ^ 2) := by
  rw [hV.mvfderiv_norm_eq hVx (unitField V x), inner_unitField_self (hV.ne_zero x), mul_one]

/-- If `u ⊥ V x`, then `d(‖V‖)_x(u) = 0`. -/
theorem IsAntiTorquedField.mvfderiv_norm_eq_zero_of_orth {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} (hV : IsAntiTorquedField I V f) {x : M} (hVx : MDiffAt (T% V) x)
    {u : TangentSpace I x} (hu : inner ℝ u (V x) = 0) :
    mvfderiv I (fun y ↦ ‖V y‖) x u = 0 := by
  rw [hV.mvfderiv_norm_eq hVx u, (inner_unitField_eq_zero_iff (hV.ne_zero x) u).2 hu, mul_zero]

/-- `unitField V` of a differentiable anti-torqued field with conformal scalar `f` is unit
anti-torqued with conformal scalar `fun x ↦ f x / ‖V x‖`. -/
theorem IsAntiTorquedField.unitField_isAntiTorquedField {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} (hV : IsAntiTorquedField I V f) (hVd : ∀ x : M, MDiffAt (T% V) x) :
    IsAntiTorquedField I (unitField V) (fun x ↦ f x / ‖V x‖) := by
  refine ⟨fun x ↦ unitField_ne_zero (hV.ne_zero x), fun x u ↦ ?_⟩
  have hnx : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (hV.ne_zero x)
  have hinv_diff : MDiffAt (fun y ↦ (‖V y‖)⁻¹) x :=
    (mdifferentiableAt_norm_of_ne_zero (hVd x) (hV.ne_zero x)).inv hnx
  have hunit_eq : unitField V = (fun y ↦ (‖V y‖)⁻¹) • V := rfl
  rw [hunit_eq,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply (hVd x) hinv_diff u,
    hV.leviCivitaConnection_apply x u, mvfderiv_inv_norm_of_ne_zero (hVd x) (hV.ne_zero x) u,
    hV.mvfderiv_norm_eq (hVd x) u]
  simp only [Pi.smul_apply', unitField_apply, real_inner_smul_right, smul_smul,
    sub_eq_add_neg, smul_add, smul_neg, neg_mul, neg_smul]
  rw [add_assoc, ← neg_add, ← add_smul]
  have hc₁ : (‖V x‖)⁻¹ * f x = f x / ‖V x‖ := by ring
  have hc₂ : (‖V x‖)⁻¹ * (f x * inner ℝ u (V x)) +
      (‖V x‖ ^ 2)⁻¹ * (f x * (1 + -‖V x‖ ^ 2) * ((‖V x‖)⁻¹ * inner ℝ u (V x))) =
      f x / ‖V x‖ * ((‖V x‖)⁻¹ * inner ℝ u (V x) * (‖V x‖)⁻¹) := by
    field_simp [hnx]; ring
  rw [hc₁, hc₂]

/-- `unitField V` of a differentiable anti-torqued vector field is a geodesic vector field. -/
theorem IsAntiTorquedField.unitField_isGeodesicVectorField {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} (hV : IsAntiTorquedField I V f) (hVd : ∀ x : M, MDiffAt (T% V) x) :
    IsGeodesicVectorField I (unitField V) :=
  (hV.unitField_isAntiTorquedField hVd).isGeodesicVectorField_of_norm_eq_one
    fun x ↦ norm_unitField (hV.ne_zero x)

/-- `unitField V` of a nowhere-vanishing differentiable concircular field with scalar `g` is
unit anti-torqued with conformal scalar `fun x ↦ g x / ‖V x‖`. -/
theorem IsConcircularField.unitField_isAntiTorquedField {V : Π x : M, TangentSpace I x}
    {g : M → ℝ} (hV : IsConcircularField I V g) (hne : ∀ x : M, V x ≠ 0)
    (hVd : ∀ x : M, MDiffAt (T% V) x) :
    IsAntiTorquedField I (unitField V) (fun x ↦ g x / ‖V x‖) := by
  refine ⟨fun x ↦ unitField_ne_zero (hne x), fun x u ↦ ?_⟩
  have hnx : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne x)
  have hinv_diff : MDiffAt (fun y ↦ (‖V y‖)⁻¹) x :=
    (mdifferentiableAt_norm_of_ne_zero (hVd x) (hne x)).inv hnx
  have hnorm_deriv : mvfderiv I (fun y ↦ ‖V y‖) x u = g x * inner ℝ u (V x) / ‖V x‖ := by
    rw [mvfderiv_norm_of_ne_zero (hVd x) (hne x) u, hV x u, real_inner_smul_left]
  have hunit_eq : unitField V = (fun y ↦ (‖V y‖)⁻¹) • V := rfl
  rw [hunit_eq,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply (hVd x) hinv_diff u,
    hV x u, mvfderiv_inv_norm_of_ne_zero (hVd x) (hne x) u, hnorm_deriv]
  simp only [Pi.smul_apply', real_inner_smul_right, smul_smul,
    sub_eq_add_neg, smul_add, smul_neg, neg_mul, neg_smul]
  have hc₁ : (‖V x‖)⁻¹ * g x = g x / ‖V x‖ := by ring
  have hc₂ : (‖V x‖ ^ 2)⁻¹ * (g x * inner ℝ u (V x) / ‖V x‖) =
      g x / ‖V x‖ * ((‖V x‖)⁻¹ * inner ℝ u (V x) * (‖V x‖)⁻¹) := by
    field_simp [hnx]
  rw [hc₁, hc₂]

end NormDerivatives

section AutomaticOrthogonality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- **Automatic orthogonality of `df`**: for any `C^2` anti-torqued vector field `V` with
conformal scalar `f` (differentiable at `x`), if `u ⊥ V(x)` then
`(1 - ‖V(x)‖²) * df_x(u) = 0`. -/
theorem IsAntiTorquedField.one_sub_norm_sq_mul_mvfderiv_eq_zero_of_orth
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} (hV : IsAntiTorquedField I V f)
    (hV_sm : CMDiff 2 (T% V)) {x : M} (hf_diff : MDiffAt f x) {u : TangentSpace I x}
    (hu : inner ℝ u (V x) = 0) :
    (1 - ‖V x‖ ^ 2) * mvfderiv I f x u = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let E₁ := unitField V
  have hVd : ∀ y : M, MDiffAt (T% V) y := fun y ↦ (hV_sm y).mdifferentiableAt (by norm_num)
  have hE₁_sm : CMDiff 2 (T% E₁) := contMDiff_unitField hV_sm hV.ne_zero
  have hE₁d : ∀ y : M, MDiffAt (T% E₁) y := fun y ↦ (hE₁_sm y).mdifferentiableAt (by norm_num)
  let X₀ : Π y : M, TangentSpace I y := FiberBundle.extend E u
  let X : Π y : M, TangentSpace I y := fun y ↦ X₀ y - inner ℝ (X₀ y) (E₁ y) • E₁ y
  have hX₀d : MDiffAt (T% X₀) x := FiberBundle.mdifferentiableAt_extend I E u
  have hinnerd : MDiffAt (fun y ↦ inner ℝ (X₀ y) (E₁ y)) x :=
    mdifferentiableAt_inner hX₀d (hE₁d x)
  have hXd : MDiffAt (T% X) x := mdifferentiableAt_sub_section hX₀d (hinnerd.smul_section (hE₁d x))
  have hX_orth : ∀ y : M, inner ℝ (X y) (E₁ y) = 0 := fun y ↦ by
    simp only [X, inner_sub_left, real_inner_smul_left]
    rw [inner_unitField_self (hV.ne_zero y), mul_one, sub_self]
  have hX_self : X x = u := by
    have huE₁ : inner ℝ u (E₁ x) = 0 := (inner_unitField_eq_zero_iff (hV.ne_zero x) u).2 hu
    simp only [X, X₀, FiberBundle.extend_apply_self, huE₁, zero_smul, sub_zero]
  have hbr_orth : inner ℝ (mlieBracket I E₁ X x) (E₁ x) = 0 := by
    have htor := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection I M)).1
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) (hE₁d x) hXd
    have hbr_eq : mlieBracket I E₁ X x =
        leviCivitaConnection I M X x (E₁ x) - leviCivitaConnection I M E₁ x (X x) := htor.symm
    have hterm1 : inner ℝ (leviCivitaConnection I M X x (E₁ x)) (E₁ x) = 0 := by
      have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (FiberBundle.extend E (E₁ x)) hXd (hE₁d x)
      have hzero : (fun y ↦ inner ℝ (X y) (E₁ y)) = fun _ ↦ 0 := funext hX_orth
      rw [hzero, mvfderiv_const, zero_apply] at hm
      dsimp only at hm
      rw [FiberBundle.extend_apply_self, hV.unitField_isGeodesicVectorField hVd x,
        inner_zero_right, add_zero] at hm
      exact hm.symm
    have hterm2 : inner ℝ (leviCivitaConnection I M E₁ x (X x)) (E₁ x) = 0 := by
      have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (FiberBundle.extend E (X x)) (hE₁d x) (hE₁d x)
      have hone : (fun y ↦ inner ℝ (E₁ y) (E₁ y)) = fun _ ↦ 1 :=
        funext fun y ↦ inner_unitField_self (hV.ne_zero y)
      rw [hone, mvfderiv_const, zero_apply] at hm
      dsimp only at hm
      rw [FiberBundle.extend_apply_self] at hm
      have hsym : inner ℝ (leviCivitaConnection I M E₁ x (X x)) (E₁ x) =
          inner ℝ (E₁ x) (leviCivitaConnection I M E₁ x (X x)) := real_inner_comm _ _
      linarith
    rw [hbr_eq, inner_sub_left, hterm1, hterm2, sub_zero]
  have hbr_orth_V : inner ℝ (mlieBracket I E₁ X x) (V x) = 0 :=
    (inner_unitField_eq_zero_iff (hV.ne_zero x) _).1 hbr_orth
  have hnorm_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖V y‖) :=
    contMDiff_norm_of_ne_zero hV_sm hV.ne_zero
  have hcomm := mvfderiv_mlieBracket (hnorm_sm x) (by simp) (hE₁d x) hXd
  rw [hV.mvfderiv_norm_eq_zero_of_orth (hVd x) hbr_orth_V] at hcomm
  have hX_zero_fn : (fun y ↦ mvfderiv I (fun z ↦ ‖V z‖) y (X y)) = fun _ ↦ 0 := funext fun y ↦
    hV.mvfderiv_norm_eq_zero_of_orth (hVd y)
      ((inner_unitField_eq_zero_iff (hV.ne_zero y) (X y)).1 (hX_orth y))
  have hE₁_fn : (fun y ↦ mvfderiv I (fun z ↦ ‖V z‖) y (E₁ y)) =
      fun y ↦ f y * (1 - ‖V y‖ ^ 2) := funext fun y ↦ hV.mvfderiv_norm_unitField (hVd y)
  rw [hX_zero_fn, hE₁_fn, mvfderiv_const, zero_apply, zero_sub] at hcomm
  have hnorm_d : MDiffAt (fun y ↦ ‖V y‖) x := (hnorm_sm x).mdifferentiableAt (by norm_num)
  have hsq_d : MDiffAt (fun y ↦ ‖V y‖ * ‖V y‖) x := hnorm_d.mul hnorm_d
  have hfactor_diff : MDiffAt (fun y ↦ 1 - ‖V y‖ * ‖V y‖) x := mdifferentiableAt_const.sub hsq_d
  have hfactor_deriv : mvfderiv I (fun y ↦ 1 - ‖V y‖ * ‖V y‖) x (X x) = 0 := by
    have hsub_u := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
      (mvfderiv_fun_sub (mdifferentiableAt_const (c := (1 : ℝ))) hsq_d)
    rw [hsub_u, mvfderiv_const, sub_apply, zero_apply, zero_sub, mvfderiv_fun_mul hnorm_d hnorm_d]
    simp only [add_apply, smul_apply, smul_eq_mul, hX_self,
      hV.mvfderiv_norm_eq_zero_of_orth (hVd x) hu, mul_zero, add_zero, neg_zero]
  have hprod_eq : (fun y ↦ f y * (1 - ‖V y‖ ^ 2)) = (fun y ↦ f y * (1 - ‖V y‖ * ‖V y‖)) :=
    funext fun y ↦ by rw [sq]
  rw [hprod_eq] at hcomm
  have hmul_u := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
    (mvfderiv_fun_mul hf_diff hfactor_diff)
  rw [hX_self] at hfactor_deriv
  simp only [add_apply, smul_apply, smul_eq_mul, hX_self, hfactor_deriv, mul_zero, zero_add]
    at hmul_u
  rw [hX_self] at hcomm
  have hsq_x : 1 - ‖V x‖ ^ 2 = 1 - ‖V x‖ * ‖V x‖ := by rw [sq]
  rw [hsq_x]
  linarith

/-- Where `‖V x‖ ≠ 1` and `u ⊥ V(x)`, `d(f / ‖V‖)_x(u) = 0`. -/
theorem IsAntiTorquedField.mvfderiv_div_norm_eq_zero_of_orth_of_norm_ne_one
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} (hV : IsAntiTorquedField I V f)
    (hV_sm : CMDiff 2 (T% V)) {x : M} (hf_diff : MDiffAt f x) (hnorm : ‖V x‖ ≠ 1)
    {u : TangentSpace I x} (hu : inner ℝ u (V x) = 0) :
    mvfderiv I (fun y ↦ f y / ‖V y‖) x u = 0 := by
  have h1 : 1 - ‖V x‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖V x‖ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact hnorm hpos
    · linarith [norm_nonneg (V x)]
  have hdf : mvfderiv I f x u = 0 :=
    (mul_eq_zero.mp (hV.one_sub_norm_sq_mul_mvfderiv_eq_zero_of_orth hV_sm hf_diff hu)).resolve_left
      h1
  have hnorm_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖V y‖) :=
    contMDiff_norm_of_ne_zero hV_sm hV.ne_zero
  have hnorm_d : MDiffAt (fun y ↦ ‖V y‖) x := (hnorm_sm x).mdifferentiableAt (by norm_num)
  have hdnorm : mvfderiv I (fun y ↦ ‖V y‖) x u = 0 :=
    hV.mvfderiv_norm_eq_zero_of_orth ((hV_sm x).mdifferentiableAt (by norm_num)) hu
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
    (hf_diff.hasMFDerivAt.div hnorm_d.hasMFDerivAt (norm_ne_zero_iff.mpr (hV.ne_zero x))).mfderiv
  change mvfderiv I (fun y ↦ f y / ‖V y‖) x u =
    ((1 / ‖V x‖) • mvfderiv I f x - (f x / ‖V x‖ ^ 2) • mvfderiv I (fun y ↦ ‖V y‖) x) u at hd
  simp only [sub_apply, smul_apply, smul_eq_mul] at hd
  rw [hd, hdf, hdnorm]
  ring

end AutomaticOrthogonality

end UnitNormalization

/-! ### Section 4: Warped-Product Converse -/

section WarpedProductConverse

/-- The canonical unit tangent vector field `s ↦ ∂_s` on an open subset `J ⊆ ℝ`. -/
@[expose] def openRealUnitField (J : Opens ℝ) (s : J) : TangentSpace 𝓘(ℝ, ℝ) s :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s).symm ((NormedSpace.fromTangentSpace (s : ℝ)).symm 1)

/-- Definitional unfolding of `openRealUnitField`. -/
theorem openRealUnitField_def (J : Opens ℝ) (s : J) :
    openRealUnitField J s =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s).symm
        ((NormedSpace.fromTangentSpace (s : ℝ)).symm 1) := rfl

theorem tangentSpaceOpenEquiv_openRealUnitField (J : Opens ℝ) (s : J) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s (openRealUnitField J s) =
      (NormedSpace.fromTangentSpace (s : ℝ)).symm 1 := by
  rw [openRealUnitField_def, ContinuousLinearEquiv.apply_symm_apply]

private theorem isLocalRiemannianIsometry_subtypeVal_open (J : Opens ℝ) :
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
    IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) :=
  let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  { contMDiff := contMDiff_subtypeVal
    isInvertible_mfderiv := fun s ↦
      ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s, (mfderiv_subtype_val s).symm⟩
    inner_mfderiv := fun s v w ↦ by
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, inner_tangentSpace_open]
      rfl }

private theorem openRealUnitField_eq_mpullback (J : Opens ℝ) :
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
    openRealUnitField J =
      VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ)
        (fun r : ℝ ↦ (NormedSpace.fromTangentSpace r).symm 1) := by
  funext s
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s).injective
  let _ : RiemannianBundle (fun x : J ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  have hloc := isLocalRiemannianIsometry_subtypeVal_open J
  have hleft := tangentSpaceOpenEquiv_openRealUnitField J s
  have hright : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s)
      (VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ)
        (fun r : ℝ ↦ (NormedSpace.fromTangentSpace r).symm 1) s) =
      (NormedSpace.fromTangentSpace (s : ℝ)).symm 1 := by
    rw [← ContinuousLinearEquiv.coe_coe, ← mfderiv_subtype_val s]
    exact hloc.mfderiv_apply_mpullback (fun r : ℝ ↦ (NormedSpace.fromTangentSpace r).symm 1) s
  exact hleft.trans hright.symm

private theorem contMDiff_modelSpace_section {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F → F} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (T% (fun z : F ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (g z))) := by
  intro y
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hfun : (fun z : F ↦ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) y
      ⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (g z)⟩).2) = g := by
    funext z
    rw [← (trivializationAt F (TangentSpace 𝓘(ℝ, F)) y).continuousLinearMapAt_apply_of_mem
      (R := ℝ) (mem_univ z),
      TangentBundle.continuousLinearMapAt_model_space, NormedSpace.fromTangentSpace_symm_apply]
    rfl
  rw [hfun]
  exact hg.contDiffAt.contMDiffAt

/-- `openRealUnitField J` is smooth (`C^∞`) on `J`. -/
theorem contMDiff_openRealUnitField (J : Opens ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% (openRealUnitField J)) := by
  let _ : RiemannianBundle (fun x : J ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  have hloc := isLocalRiemannianIsometry_subtypeVal_open J
  rw [openRealUnitField_eq_mpullback J]
  exact hloc.contMDiff_mpullback (contMDiff_modelSpace_section contDiff_const)

/-- Under the restricted Euclidean metric on `J : Opens ℝ`, `openRealUnitField J` has unit norm. -/
@[simp]
theorem norm_openRealUnitField (J : Opens ℝ) (s : J) :
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
    ‖openRealUnitField J s‖ = 1 :=
  (norm_tangentSpace_open (I := 𝓘(ℝ, ℝ)) J s (openRealUnitField J s)).trans (by
    rw [tangentSpaceOpenEquiv_openRealUnitField, norm_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, norm_one])

private theorem sub_inner_openRealUnitField_smul (J : Opens ℝ) (s : J)
    (v : TangentSpace 𝓘(ℝ, ℝ) s) :
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
    v - inner ℝ v (openRealUnitField J s) • openRealUnitField J s = 0 := by
  intro inst
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s).injective
  apply (NormedSpace.fromTangentSpace (s : ℝ)).injective
  have hin : inner ℝ v (openRealUnitField J s) =
      (NormedSpace.fromTangentSpace (s : ℝ)) ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s) v) := by
    have hi := inner_tangentSpace_open (I := 𝓘(ℝ, ℝ)) J s v (openRealUnitField J s)
    change _ = _ at hi
    rw [hi, tangentSpaceOpenEquiv_openRealUnitField]
    change inner ℝ ((NormedSpace.fromTangentSpace (s : ℝ))
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) s) v)) (1 : ℝ) = _
    simp
  rw [map_sub, map_sub, map_smul, map_smul, tangentSpaceOpenEquiv_openRealUnitField,
    ContinuousLinearEquiv.apply_symm_apply, hin, smul_eq_mul, mul_one, sub_self, map_zero, map_zero]

/-- Under the restricted Euclidean metric on `J : Opens ℝ`, `openRealUnitField J` is parallel. -/
theorem leviCivitaConnection_openRealUnitField (J : Opens ℝ) (s : J) :
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
    let _ := instIsContMDiffRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
    leviCivitaConnection 𝓘(ℝ, ℝ) J (openRealUnitField J) s = 0 := by
  let _ : RiemannianBundle (fun x : J ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun x : J ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instIsContMDiffRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
  have hloc : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) :=
    isLocalRiemannianIsometry_subtypeVal_open J
  refine ContinuousLinearMap.ext fun u ↦ ?_
  apply hloc.mfderiv_injective s
  have hmd : MDiffAt (T% (fun r : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ)))
      (s : ℝ) :=
    ((contMDiff_modelSpace_section (F := ℝ) (g := fun _ : ℝ ↦ (1 : ℝ)) contDiff_const)
      (s : ℝ)).mdifferentiableAt (by simp)
  have h1 := hloc.mfderiv_leviCivitaConnection_mpullback hmd u
  have h2 : leviCivitaConnection 𝓘(ℝ, ℝ) J (openRealUnitField J) s u =
      leviCivitaConnection 𝓘(ℝ, ℝ) J (VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (Subtype.val : J → ℝ) (fun r : ℝ ↦ (NormedSpace.fromTangentSpace r).symm 1)) s u := by
    have hpull := openRealUnitField_eq_mpullback J
    change _ = _ at hpull
    rw [hpull]
  rw [h2, h1, zero_apply, map_zero]
  change leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (fun _ : ℝ ↦ (1 : ℝ)) (s : ℝ)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) s u) = 0
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)).injective
  have hlc := leviCivitaConnection_eq_fderiv_model_space (F := ℝ)
    (V := fun y : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (1 : ℝ)) (x := (s : ℝ))
    (differentiableAt_const (1 : ℝ))
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) s u))
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (fun _ : ℝ ↦ (1 : ℝ)) (s : ℝ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)).symm
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) s u)))) =
    fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) (s : ℝ)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : ℝ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) s u)) at hlc
  rw [ContinuousLinearEquiv.symm_apply_apply, fderiv_fun_const] at hlc
  simpa using hlc

/-- Directional derivative of `φ : J → ℝ` along `openRealUnitField J s` equals
`deriv (φ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm) s`. -/
theorem mvfderiv_openRealUnitField_eq_deriv {J : Opens ℝ} (φ : J → ℝ) (s : J) :
    mvfderiv 𝓘(ℝ, ℝ) φ s (openRealUnitField J s) =
      deriv (φ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm) (s : ℝ) := by
  let g : ℝ → ℝ := φ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm
  have hext_symm : ∀ y ∈ (chartAt ℝ s).source, (extChartAt 𝓘(ℝ, ℝ) s).symm (y : ℝ) = y := by
    intro y hy
    have hy' : y ∈ (extChartAt 𝓘(ℝ, ℝ) s).source := by simpa using hy
    exact (extChartAt 𝓘(ℝ, ℝ) s).left_inv hy'
  have heq : φ =ᶠ[𝓝 s] g ∘ (Subtype.val : J → ℝ) := by
    filter_upwards [chart_source_mem_nhds ℝ s] with y hy
    simp only [Function.comp_apply, g, hext_symm y hy]
  by_cases hφ : MDiffAt φ s
  · have hgs : DifferentiableAt ℝ g (s : ℝ) := by
      have hg1 : MDiffAt (g ∘ (Subtype.val : J → ℝ)) s := hφ.congr_of_eventuallyEq heq.symm
      rw [mdifferentiableAt_comp_subtype_val_iff] at hg1
      exact hg1.differentiableAt
    rw [heq.mvfderiv_eq,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hgs
        ((contMDiff_subtypeVal (U := J) s).mdifferentiableAt one_ne_zero),
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_openRealUnitField,
      NormedSpace.fromTangentSpace_symm_apply]
    exact fderiv_apply_one_eq_deriv
  · have hnd : ¬ DifferentiableAt ℝ g (s : ℝ) := by
      intro hd
      apply hφ
      have hcomp : MDiffAt (g ∘ (Subtype.val : J → ℝ)) s :=
        hd.mdifferentiableAt.comp s
          ((contMDiff_subtypeVal (U := J) s).mdifferentiableAt one_ne_zero)
      exact hcomp.congr_of_eventuallyEq heq
    rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hφ, ContinuousLinearMap.comp_zero,
      zero_apply, deriv_zero_of_not_differentiableAt hnd]

/-- The unit horizontal lift `(s, y) ↦ (∂_s, 0)` on `J × N`. -/
@[expose] def warpedHorizontalLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (I_N : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] (J : Opens ℝ) :
    Π p : J × N, TangentSpace (𝓘(ℝ, ℝ).prod I_N) p :=
  prodVectorField (openRealUnitField J) (0 : Π y : N, TangentSpace I_N y)

/-- Definitional unfolding of `warpedHorizontalLift`. -/
theorem warpedHorizontalLift_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (I_N : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] (J : Opens ℝ) :
    warpedHorizontalLift I_N J =
      prodVectorField (openRealUnitField J) (0 : Π y : N, TangentSpace I_N y) := rfl

theorem tangentSpaceProdEquiv_warpedHorizontalLift {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] (I_N : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] (J : Opens ℝ) (p : J × N) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I_N) p (warpedHorizontalLift I_N J p) =
      (openRealUnitField J p.1, 0) :=
  tangentSpaceProdEquiv_prodVectorField (openRealUnitField J) 0 p

/-- `warpedHorizontalLift I_N J` is smooth (`C^∞`) on `J × N`. -/
theorem contMDiff_warpedHorizontalLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (I_N : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I_N ∞ N] (J : Opens ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N).tangent ∞
      (T% (warpedHorizontalLift I_N (N := N) J)) := by
  have h0 : ContMDiff I_N I_N.tangent ∞ (T% (0 : Π y : N, TangentSpace I_N y)) :=
    contMDiff_zeroSection ℝ (TangentSpace I_N : N → Type _)
  rw [warpedHorizontalLift_def]
  exact contMDiff_prodVectorField (contMDiff_openRealUnitField J) h0

section WarpedProdDirect

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {I_N : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 F (fun y : N ↦ TangentSpace I_N y)]

/-- **Direct warped-product converse** on `J × N` carrying `IsWarpedProduct 𝓘(ℝ, ℝ) I_N N lam`:
`warpedHorizontalLift I_N J` is a unit anti-torqued vector field with conformal scalar
`(s, y) ↦ deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm) s / lam s`. -/
theorem IsWarpedProduct.isAntiTorquedField_warpedHorizontalLift {J : Opens ℝ} {lam : J → ℝ}
    (hlam : ∀ s : J, MDiffAt lam s)
    [RiemannianBundle (fun p : J × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod I_N) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod I_N) 1 (ℝ × F)
      (fun p : J × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod I_N) p)]
    (hwarp : let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
      IsWarpedProduct 𝓘(ℝ, ℝ) I_N N lam) :
    (∀ p : J × N, ‖warpedHorizontalLift I_N J p‖ = 1) ∧
      IsAntiTorquedField (𝓘(ℝ, ℝ).prod I_N) (warpedHorizontalLift I_N J)
        (fun p : J × N ↦
          deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm) (p.1 : ℝ) / lam p.1) := by
  let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  let _ := instIsContMDiffRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
  have hunit : ∀ p : J × N, ‖warpedHorizontalLift I_N J p‖ = 1 := fun p ↦ by
    rw [norm_eq_sqrt_real_inner, hwarp.inner_eq, tangentSpaceProdEquiv_warpedHorizontalLift,
      inner_zero_left, mul_zero, add_zero, real_inner_self_eq_norm_sq, norm_openRealUnitField,
      one_pow, Real.sqrt_one]
  refine ⟨hunit, fun p h0 ↦ ?_, fun p u ↦ ?_⟩
  · have h1 := hunit p
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  · apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I_N) p).injective
    have hlc := hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      (hlam p.1) ((contMDiff_openRealUnitField J p.1).mdifferentiableAt (by simp)) u
    rw [← warpedHorizontalLift_def, leviCivitaConnection_openRealUnitField J p.1, zero_apply,
      mvfderiv_openRealUnitField_eq_deriv lam p.1] at hlc
    rw [hlc]
    have hinner : inner ℝ u (warpedHorizontalLift I_N J p) =
        inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I_N) p u).1
          (openRealUnitField J p.1) := by
      rw [hwarp.inner_eq, tangentSpaceProdEquiv_warpedHorizontalLift, inner_zero_right, mul_zero,
        add_zero]
    rw [map_smul, map_sub, map_smul, tangentSpaceProdEquiv_warpedHorizontalLift, hinner,
      Prod.smul_mk, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero,
      sub_inner_openRealUnitField_smul]
    ext <;> simp

end WarpedProdDirect

section WarpedProdWithMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {I_N : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I_N ∞ N]

/-- The unit horizontal lift `(s, y) ↦ (∂_s, 0)` on the metric-bundled warped product
`WithMetric (gJ.warpedProdTangentSpace lam hlam hlam_ne gN)`. -/
@[expose] def warpedProdOpenIntervalUnitLift {J : Opens ℝ}
    (gJ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun s : J ↦ TangentSpace 𝓘(ℝ, ℝ) s))
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_ne : ∀ s : J, lam s ≠ 0)
    (p : WithMetric (gJ.warpedProdTangentSpace lam hlam hlam_ne gN)) :
    TangentSpace (𝓘(ℝ, ℝ).prod I_N) p :=
  VectorField.mpullback (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N) WithMetric.ofWithMetric
    (warpedHorizontalLift I_N J) p

theorem tangentSpaceProdEquiv_warpedProdOpenIntervalUnitLift {J : Opens ℝ}
    (gJ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun s : J ↦ TangentSpace 𝓘(ℝ, ℝ) s))
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_ne : ∀ s : J, lam s ≠ 0)
    (p : WithMetric (gJ.warpedProdTangentSpace lam hlam hlam_ne gN)) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I_N) p.ofWithMetric
        (mfderiv (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N) WithMetric.ofWithMetric p
          (warpedProdOpenIntervalUnitLift gJ gN lam hlam hlam_ne p)) =
      (openRealUnitField J p.ofWithMetric.1, 0) := by
  have hinv : (mfderiv (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N)
      (WithMetric.ofWithMetric :
        WithMetric (gJ.warpedProdTangentSpace lam hlam hlam_ne gN) → J × N) p).IsInvertible := by
    rw [WithMetric.mfderiv_ofWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  rw [warpedProdOpenIntervalUnitLift, VectorField.mpullback_apply,
    hinv.self_apply_inverse, tangentSpaceProdEquiv_warpedHorizontalLift]

/-- **Metric-bundled warped-product converse**: on
`WithMetric (gJ.warpedProdTangentSpace lam ... gN)`, the unit horizontal lift
`warpedProdOpenIntervalUnitLift` is a smooth unit anti-torqued vector field with conformal scalar
`(s, y) ↦ deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm) s / lam s`. -/
theorem isAntiTorquedField_warpedProd_openInterval [FiniteDimensional ℝ F] (J : Opens ℝ)
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_pos : ∀ s : J, 0 < lam s) :
    let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
    let hlam_ne := fun s : J ↦ (hlam_pos s).ne'
    let V := warpedProdOpenIntervalUnitLift gJ gN lam hlam hlam_ne
    ContMDiff (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N).tangent ∞ (T% V) ∧
      (∀ p, ‖V p‖ = 1) ∧
      IsAntiTorquedField (𝓘(ℝ, ℝ).prod I_N) V
        (fun p ↦ deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.ofWithMetric.1).symm) p.ofWithMetric.1 /
          lam p.ofWithMetric.1) := by
  intro gJ hlam_ne V
  let gW := gJ.warpedProdTangentSpace lam hlam hlam_ne gN
  let _ : RiemannianBundle (fun s : J ↦ TangentSpace 𝓘(ℝ, ℝ) s) :=
    instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) J
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨gN.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_N ∞ F (fun y : N ↦ TangentSpace I_N y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  let _ : RiemannianBundle (fun p : J × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod I_N) p) :=
    ⟨gW.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod I_N) ∞ (ℝ × F)
      (fun p : J × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod I_N) p) :=
    Bundle.instIsContMDiffRiemannianBundle gW
  have hloc : IsLocalRiemannianIsometry (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N)
      (WithMetric.ofWithMetric : WithMetric gW → J × N) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun p ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun p v w ↦ (WithMetric.inner_def p v w).symm }
  have hJ (s : J) (a b : TangentSpace 𝓘(ℝ, ℝ) s) : gJ.inner s a b = inner ℝ a b :=
    (contMDiffRiemannianMetricOpen_inner (I := 𝓘(ℝ, ℝ)) (n := ∞) J s a b).trans
      (inner_tangentSpace_open J s a b).symm
  have hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) I_N N lam := ⟨fun p v w ↦ by
    change gW.inner p v w = _
    rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner, hJ]
    rfl⟩
  obtain ⟨hunit_prod, hAT_prod⟩ := IsWarpedProduct.isAntiTorquedField_warpedHorizontalLift
    (fun s ↦ (hlam s).mdifferentiableAt (by simp)) hwarp
  have hV_sm : ContMDiff (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N).tangent ∞ (T% V) :=
    hloc.contMDiff_mpullback (contMDiff_warpedHorizontalLift I_N J)
  have hV_unit : ∀ p : WithMetric gW, ‖V p‖ = 1 := fun p ↦ by
    dsimp only [V]
    rw [norm_eq_sqrt_real_inner, warpedProdOpenIntervalUnitLift, hloc.inner_mpullback,
      real_inner_self_eq_norm_sq, hunit_prod p.ofWithMetric, one_pow, Real.sqrt_one]
  have hV_AT : IsAntiTorquedField (𝓘(ℝ, ℝ).prod I_N) V
      (fun p ↦ deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.ofWithMetric.1).symm) p.ofWithMetric.1 /
        lam p.ofWithMetric.1) :=
    hAT_prod.mpullback hloc fun p ↦
      ((contMDiff_warpedHorizontalLift I_N J) p.ofWithMetric).mdifferentiableAt (by simp)
  exact ⟨hV_sm, hV_unit, hV_AT⟩

end WarpedProdWithMetric

end WarpedProductConverse

/-! ### Section 5: Euclidean Radial Witnesses and Non-Concircular Sharpness -/

section EuclideanWitnesses

/-- Punctured `d`-dimensional Euclidean space `ℝᵈ \ {0}` as an open subset. -/
@[expose] def puncturedEuclideanOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

@[simp]
theorem mem_puncturedEuclideanOpens_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ puncturedEuclideanOpens d ↔ x ≠ 0 := by
  simp [puncturedEuclideanOpens]

/-- The restricted standard Euclidean metric on `ℝᵈ \ {0}`. -/
@[expose] def puncturedEuclideanMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : puncturedEuclideanOpens d ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
  contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞)
    (puncturedEuclideanOpens d)

private theorem mfderiv_puncturedEuclideanIncl_apply (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : WithMetric (puncturedEuclideanMetric d) ↦
        (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x v = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) x.ofWithMetric :=
    (contMDiff_subtypeVal (U := puncturedEuclideanOpens d) x.ofWithMetric).mdifferentiableAt
      one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (WithMetric.ofWithMetric :
        WithMetric (puncturedEuclideanMetric d) → puncturedEuclideanOpens d) x :=
    (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      ((Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) ∘
        WithMetric.ofWithMetric) x v = v
  rw [mfderiv_comp_apply x h1 h2 v, WithMetric.mfderiv_ofWithMetric_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  exact tangentSpaceOpenEquiv_apply x.ofWithMetric v

/-- The canonical inclusion `WithMetric (puncturedEuclideanMetric d) → EuclideanSpace ℝ (Fin d)`
is a local Riemannian isometry. -/
private theorem isLocalRiemannianIsometry_puncturedEuclideanIncl (d : ℕ) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : WithMetric (puncturedEuclideanMetric d) ↦
        (x.ofWithMetric : EuclideanSpace ℝ (Fin d))) where
  contMDiff := contMDiff_subtypeVal.comp WithMetric.contMDiff_ofWithMetric
  isInvertible_mfderiv x := ⟨ContinuousLinearEquiv.refl ℝ _,
    ContinuousLinearMap.ext fun v ↦ (mfderiv_puncturedEuclideanIncl_apply d x v).symm⟩
  inner_mfderiv x v w := by
    rw [mfderiv_puncturedEuclideanIncl_apply, mfderiv_puncturedEuclideanIncl_apply,
      WithMetric.inner_def]
    have h1 := contMDiffRiemannianMetricOpen_inner (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞)
      (puncturedEuclideanOpens d) x.ofWithMetric
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        WithMetric.ofWithMetric x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        WithMetric.ofWithMetric x w)
    conv_rhs at h1 =>
      rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply,
        WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
    change ((puncturedEuclideanMetric d).inner x.ofWithMetric)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        WithMetric.ofWithMetric x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        WithMetric.ofWithMetric x w) = _ at h1
    rw [h1]; rfl

/-- The radial Euler vector field `E(x) = x` on `WithMetric (puncturedEuclideanMetric d)`. -/
@[expose] def puncturedEuclideanRadial (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    (fun y : WithMetric (puncturedEuclideanMetric d) ↦
      (y.ofWithMetric : EuclideanSpace ℝ (Fin d)))
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (NormedSpace.fromTangentSpace y).symm y) x

/-- Pointwise norm of `puncturedEuclideanRadial d x` equals `‖(x.ofWithMetric : ℝᵈ)‖`. -/
theorem norm_puncturedEuclideanRadial (d : ℕ) (x : WithMetric (puncturedEuclideanMetric d)) :
    ‖puncturedEuclideanRadial d x‖ = ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin d))‖ := by
  have hloc := isLocalRiemannianIsometry_puncturedEuclideanIncl d
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, puncturedEuclideanRadial, hloc.inner_mpullback]
  change inner ℝ ((NormedSpace.fromTangentSpace (x.ofWithMetric : EuclideanSpace ℝ (Fin d))).symm
    (x.ofWithMetric : EuclideanSpace ℝ (Fin d)))
    ((NormedSpace.fromTangentSpace (x.ofWithMetric : EuclideanSpace ℝ (Fin d))).symm
    (x.ofWithMetric : EuclideanSpace ℝ (Fin d))) = _
  rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]

/-- `puncturedEuclideanRadial d` is nowhere vanishing on `ℝᵈ \ {0}`. -/
theorem puncturedEuclideanRadial_ne_zero (d : ℕ) (x : WithMetric (puncturedEuclideanMetric d)) :
    puncturedEuclideanRadial d x ≠ 0 := by
  intro h0
  have hn := norm_puncturedEuclideanRadial d x
  rw [h0, norm_zero, eq_comm, norm_eq_zero] at hn
  exact (mem_puncturedEuclideanOpens_iff d x.ofWithMetric).mp x.ofWithMetric.property hn

private theorem contMDiff_ambientRadial (d : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (fun y : EuclideanSpace ℝ (Fin d) ↦
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm y)) :=
  contMDiff_modelSpace_section (F := EuclideanSpace ℝ (Fin d)) contDiff_id

/-- `puncturedEuclideanRadial d` is smooth (`C^∞`). -/
theorem contMDiff_puncturedEuclideanRadial (d : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (puncturedEuclideanRadial d)) :=
  (isLocalRiemannianIsometry_puncturedEuclideanIncl d).contMDiff_mpullback
    (contMDiff_ambientRadial d)

/-- Evaluation of `puncturedEuclideanRadial` as the ambient position vector. -/
@[simp]
theorem puncturedEuclideanRadial_apply (d : ℕ) (x : WithMetric (puncturedEuclideanMetric d)) :
    puncturedEuclideanRadial d x = (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
  have hloc := isLocalRiemannianIsometry_puncturedEuclideanIncl d
  have hm := hloc.mfderiv_apply_mpullback
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (NormedSpace.fromTangentSpace y).symm y) x
  rw [← puncturedEuclideanRadial, mfderiv_puncturedEuclideanIncl_apply] at hm
  exact hm

/-- On `ℝᵈ \ {0}`, the radial Euler field `E(x) = x` is concircular with conformal scalar
`f ≡ 1`. -/
theorem isConcircularField_puncturedEuclideanRadial (d : ℕ) :
    IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (puncturedEuclideanRadial d)
      (fun _ ↦ 1) := by
  have hloc := isLocalRiemannianIsometry_puncturedEuclideanIncl d
  let Eamb : Π y : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm y
  have hE_con : IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Eamb (fun _ ↦ 1) := fun y u ↦ by
    apply (NormedSpace.fromTangentSpace y).injective
    have hlc := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin d))
      (V := Eamb) (differentiableAt_id : DifferentiableAt ℝ Eamb y)
      (NormedSpace.fromTangentSpace y u)
    change NormedSpace.fromTangentSpace y
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) _ Eamb y
          ((NormedSpace.fromTangentSpace y).symm (NormedSpace.fromTangentSpace y u))) =
      fderiv ℝ Eamb y (NormedSpace.fromTangentSpace y u) at hlc
    rw [ContinuousLinearEquiv.symm_apply_apply] at hlc
    rw [hlc, one_smul]
    exact DFunLike.congr_fun (fderiv_id (𝕜 := ℝ) (x := y)) (NormedSpace.fromTangentSpace y u)
  exact hE_con.mpullback hloc fun x ↦ ((contMDiff_ambientRadial d) _).mdifferentiableAt (by simp)

/-- The unit radial vector field `V(x) = ‖x‖⁻¹ • x` on `WithMetric (puncturedEuclideanMetric d)`.
-/
@[expose] def puncturedEuclideanUnitRadial (d : ℕ) :
    Π x : WithMetric (puncturedEuclideanMetric d),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  unitField (puncturedEuclideanRadial d)

/-- Definitional unfolding of `puncturedEuclideanUnitRadial`. -/
theorem puncturedEuclideanUnitRadial_def (d : ℕ) :
    puncturedEuclideanUnitRadial d = unitField (puncturedEuclideanRadial d) := rfl

/-- Pointwise evaluation of `puncturedEuclideanUnitRadial`. -/
@[simp]
theorem puncturedEuclideanUnitRadial_apply (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    puncturedEuclideanUnitRadial d x =
      ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin d))‖⁻¹ •
        (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
  rw [puncturedEuclideanUnitRadial_def, unitField_apply, norm_puncturedEuclideanRadial,
    puncturedEuclideanRadial_apply]
  rfl

/-- `puncturedEuclideanUnitRadial d` has unit Riemannian norm everywhere. -/
theorem norm_puncturedEuclideanUnitRadial (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) : ‖puncturedEuclideanUnitRadial d x‖ = 1 :=
  norm_unitField (puncturedEuclideanRadial_ne_zero d x)

/-- `puncturedEuclideanUnitRadial d` is smooth (`C^∞`) on `ℝᵈ \ {0}`. -/
theorem contMDiff_puncturedEuclideanUnitRadial (d : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)).tangent ∞
      (T% (puncturedEuclideanUnitRadial d)) :=
  contMDiff_unitField (contMDiff_puncturedEuclideanRadial d) (puncturedEuclideanRadial_ne_zero d)

/-- On `ℝᵈ \ {0}`, `V(x) = ‖x‖⁻¹ • x` is unit anti-torqued with conformal scalar `‖x‖⁻¹`. -/
theorem isAntiTorquedField_puncturedEuclideanUnitRadial (d : ℕ) :
    IsAntiTorquedField 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (puncturedEuclideanUnitRadial d)
      (fun x ↦ ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin d))‖⁻¹) := by
  have h := (isConcircularField_puncturedEuclideanRadial d).unitField_isAntiTorquedField
    (puncturedEuclideanRadial_ne_zero d)
    fun x ↦ ((contMDiff_puncturedEuclideanRadial d) x).mdifferentiableAt (by simp)
  rw [puncturedEuclideanUnitRadial_def]
  simpa only [one_div, norm_puncturedEuclideanRadial] using h

/-- On `ℝᵈ \ {0}`, the unit radial field `V(x) = ‖x‖⁻¹ • x` is a geodesic vector field. -/
theorem isGeodesicVectorField_puncturedEuclideanUnitRadial (d : ℕ) :
    IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (puncturedEuclideanUnitRadial d) :=
  (isAntiTorquedField_puncturedEuclideanUnitRadial d).isGeodesicVectorField_of_norm_eq_one
    (norm_puncturedEuclideanUnitRadial d)

/-- Negative sharpness witness: on `ℝ² \ {0}`, `V(x) = ‖x‖⁻¹ • x` is unit anti-torqued and is NOT
concircular for any scalar function `g`. -/
theorem not_isConcircularField_puncturedEuclideanUnitRadial_two :
    ¬ ∃ g : WithMetric (puncturedEuclideanMetric 2) → ℝ,
      IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (puncturedEuclideanUnitRadial 2) g := by
  let x₀ : WithMetric (puncturedEuclideanMetric 2) :=
    WithMetric.toWithMetric (puncturedEuclideanMetric 2) ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : (x₀.ofWithMetric : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (mem_puncturedEuclideanOpens_iff 2 x₀.ofWithMetric).mp x₀.ofWithMetric.property
  exact (isAntiTorquedField_puncturedEuclideanUnitRadial 2).not_isConcircularField_of_finrank
    (by rw [finrank_euclideanSpace_fin]) (inv_ne_zero (norm_ne_zero_iff.mpr hne))

/-- Dimension-1 sharpness contrast: on `ℝ¹ \ {0}`, `V(x) = ‖x‖⁻¹ • x` IS concircular with `g = 0`,
showing `2 ≤ finrank ℝ E` is sharp in `not_isConcircularField_of_finrank`. -/
theorem isConcircularField_puncturedEuclideanUnitRadial_one :
    IsConcircularField 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (puncturedEuclideanUnitRadial 1) 0 := by
  intro x u
  rw [(isAntiTorquedField_puncturedEuclideanUnitRadial 1).leviCivitaConnection_apply x u]
  have hsub : u - inner ℝ u (puncturedEuclideanUnitRadial 1 x) •
      puncturedEuclideanUnitRadial 1 x = 0 := by
    have hloc := isLocalRiemannianIsometry_puncturedEuclideanIncl 1
    apply hloc.mfderiv_injective x
    rw [map_zero, map_sub, map_smul, ← hloc.inner_mfderiv x u (puncturedEuclideanUnitRadial 1 x)]
    apply (NormedSpace.fromTangentSpace (x.ofWithMetric : EuclideanSpace ℝ (Fin 1))).injective
    have heq : ∀ a b : EuclideanSpace ℝ (Fin 1), ‖b‖ = 1 → a - inner ℝ a b • b = 0 := by
      intro a b hb
      ext i
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hnb : b.ofLp 0 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hb; simpa [EuclideanSpace.norm_sq_eq] using h
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply,
        conj_trivial, PiLp.zero_apply]
      linear_combination -a.ofLp 0 * hnb
    have hnorm : ‖NormedSpace.fromTangentSpace (x.ofWithMetric : EuclideanSpace ℝ (Fin 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (fun y : WithMetric (puncturedEuclideanMetric 1) ↦
            (y.ofWithMetric : EuclideanSpace ℝ (Fin 1))) x
          (puncturedEuclideanUnitRadial 1 x))‖ = 1 := by
      rw [← norm_tangentSpace_vectorSpace, norm_eq_sqrt_real_inner, hloc.inner_mfderiv,
        real_inner_self_eq_norm_sq, norm_puncturedEuclideanUnitRadial 1 x, one_pow, Real.sqrt_one]
    exact heq _ _ hnorm
  rw [hsub, smul_zero, Pi.zero_apply, zero_smul]

end EuclideanWitnesses
end Manifold
end
