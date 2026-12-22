/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import PaperLib.Analysis.Calculus.RadialPotential
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Radial Dirichlet Sobolev Space `H^1_{0,rad}(B_ρ)` and `C²` Euclidean Radial Lifts

This module constructs the orthogonal-group invariant radial Dirichlet Sobolev space
`PaperLib.RadialNodalSchrodinger.H10Radial ρ` on the open three-dimensional ball `B_ρ ⊂ ℝ³`,
proves its Hilbert-space completeness, continuous Sobolev embeddings into `L²(B_ρ)`, `L⁴(B_ρ)`,
and `L⁶(B_ρ)`, and Rellich–Kondrachov compactness into `L²(B_ρ)`, and develops the global
`C²(ℝ³)` Euclidean lift `radialLift3D u (x) = u ‖x‖` of even-origin one-dimensional profiles
`u ∈ C²(ℝ)` (`u'(0) = 0`), including the pointwise Laplacian formula
`Δ(u ∘ ‖·‖)(x) = u''(‖x‖) + (2 / ‖x‖) u'(‖x‖)` away from the origin (`3 u''(0)` at `0`),
canonical `H^1_{0,rad}(B_ρ)` membership when `u(ρ) = 0`, and weak integration by parts against all
`φ ∈ H^1_0(B_ρ)`.

## Main definitions

- `PaperLib.RadialNodalSchrodinger.ballOpens3`, `PaperLib.RadialNodalSchrodinger.w1p0CompO3`,
  `PaperLib.RadialNodalSchrodinger.h10RadialSubmodule`,
  `PaperLib.RadialNodalSchrodinger.H10Radial`, `PaperLib.RadialNodalSchrodinger.H10Radial.mk`:
  open ball in `ℝ³`, orthogonal-group action on `H^1_0(B_ρ)`, closed fixed subspace, and the
  radial Dirichlet Hilbert space `H^1_{0,rad}(B_ρ)`.
- `PaperLib.RadialNodalSchrodinger.H10Radial.toW1pL`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.toW1p0L`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.valueL`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.gradientL`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.sobolevSixL`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.lpFourL`: ambient inclusions, `L²`/`L²(ℝ³)` value and
  weak-gradient operators, and continuous `L⁶` and `L⁴` Sobolev embeddings.
- `PaperLib.RadialNodalSchrodinger.radialLaplacian3D`,
  `PaperLib.RadialNodalSchrodinger.radialLift3D`,
  `PaperLib.RadialNodalSchrodinger.h10RadialOfClassical`: 3D radial Laplacian, global `C²(ℝ³)`
  Euclidean radial lift, and canonical `H^1_{0,rad}(B_ρ)` embedding of classical profiles.

## Main results

- `PaperLib.RadialNodalSchrodinger.mem_h10RadialSubmodule_iff`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.inner_eq_setIntegral`,
  `PaperLib.RadialNodalSchrodinger.H10Radial.isCompactOperator_valueL`: characterization of radial
  membership, integral Hilbert inner product, and Rellich–Kondrachov compactness into `L²(B_ρ)`.
- `PaperLib.RadialNodalSchrodinger.continuous_dslope_deriv`,
  `PaperLib.RadialNodalSchrodinger.mul_dslope_deriv`,
  `PaperLib.RadialNodalSchrodinger.contDiff_two_radialLift3D`,
  `PaperLib.RadialNodalSchrodinger.gradient_radialLift3D`,
  `PaperLib.RadialNodalSchrodinger.laplacian_radialLift3D_zero`,
  `PaperLib.RadialNodalSchrodinger.laplacian_radialLift3D_of_ne_zero`: continuity and identity of
  the derivative slope, global `C²(ℝ³)` regularity, gradient, and pointwise Laplacian formulas at
  `0` and away from `0`.
- `PaperLib.RadialNodalSchrodinger.value_h10RadialOfClassical_ae`,
  `PaperLib.RadialNodalSchrodinger.gradient_h10RadialOfClassical_ae`,
  `PaperLib.RadialNodalSchrodinger.setIntegral_inner_gradient_h10RadialOfClassical`: almost
  everywhere value and gradient representatives and weak divergence identity against `H^1_0(B_ρ)`.

## References

* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., New York, NY: McGraw-Hill,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Springer, New York, Ch. 1 & Ch. 4, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

Sobolev space, radial symmetry, Rellich-Kondrachov compactness, Laplacian, integration by parts
-/

public section

noncomputable section

namespace PaperLib.RadialNodalSchrodinger

open Bornology Filter Function Gradient InnerProductSpace Laplacian MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. The Radial Dirichlet Sobolev Space `H^1_{0,rad}(B_ρ)` -/

section H10RadialSpace

local instance instFactOneLeFourENNReal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instFactOneLeSixENNReal : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Open ball `B_ρ = {x ∈ ℝ³ : ‖x‖ < ρ}` as an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
def ballOpens3 (ρ : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩

@[simp]
theorem coe_ballOpens3 (ρ : ℝ) :
    (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 ρ := by
  unfold ballOpens3
  rfl

/-- Orthogonal transformations of `ℝ³` preserve `ballOpens3 ρ`. -/
theorem ballOpens3_eq_preimage (ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) =
      T.toAffineIsometryEquiv ⁻¹' (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x
  simp

/-- Continuous linear action `(C_T u)(x) = u(T x)` of a linear isometry `T` of `ℝ³` on
`H^1_0(B_ρ) = W^{1,2}_0(B_ρ)`. -/
def w1p0CompO3 (ρ : ℝ) (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    W1p0 volume (ballOpens3 ρ) 2 →L[ℝ] W1p0 volume (ballOpens3 ρ) 2 :=
  ((W1p.compAffineIsometryEquivL (p := 2) T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T)).comp
    (w1p0Submodule volume (ballOpens3 ρ) 2).toSubmodule.subtypeL).codRestrict
    (w1p0Submodule volume (ballOpens3 ρ) 2).toSubmodule fun u ↦
      (ClosedSubmodule.mem_toSubmodule_iff _ _).2 <|
        W1p.compAffineIsometryEquivL_mem_w1p0Submodule T.toAffineIsometryEquiv
          (ballOpens3_eq_preimage ρ T) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)

@[simp]
theorem coe_w1p0CompO3_apply (ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : W1p0 volume (ballOpens3 ρ) 2) :
    (w1p0CompO3 ρ T u : W1p volume (ballOpens3 ρ) 2) =
      W1p.compAffineIsometryEquivL T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T)
        (u : W1p volume (ballOpens3 ρ) 2) := by
  unfold w1p0CompO3
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ u

/-- Almost-everywhere value evaluation of `w1p0CompO3 ρ T u` on `B_ρ`. -/
theorem value_w1p0CompO3_ae (ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : W1p0 volume (ballOpens3 ρ) 2) :
    W1p.value (w1p0CompO3 ρ T u : W1p volume (ballOpens3 ρ) 2) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ W1p.value (u : W1p volume (ballOpens3 ρ) 2) (T x) := by
  rw [coe_w1p0CompO3_apply]
  exact W1p.value_compAffineIsometryEquivL_ae
    T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T) (u : W1p volume (ballOpens3 ρ) 2)

/-- Closed subspace of `W^{1,2}(B_ρ)` consisting of `H^1_0(B_ρ)` jets fixed by every linear
isometry of `ℝ³`. -/
def h10RadialSubmodule (ρ : ℝ) : ClosedSubmodule ℝ (W1p volume (ballOpens3 ρ) 2) where
  toSubmodule :=
    { carrier := {u | u ∈ w1p0Submodule volume (ballOpens3 ρ) 2 ∧
        ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          W1p.compAffineIsometryEquivL T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T) u = u}
      add_mem' {a b} ha hb :=
        ⟨add_mem ha.1 hb.1, fun T ↦ by rw [map_add, ha.2 T, hb.2 T]⟩
      zero_mem' := ⟨zero_mem _, fun T ↦ map_zero _⟩
      smul_mem' c {a} ha :=
        ⟨Submodule.smul_mem _ c ha.1, fun T ↦ by rw [map_smul, ha.2 T]⟩ }
  isClosed' := by
    have hEq :
        {u : W1p volume (ballOpens3 ρ) 2 | u ∈ w1p0Submodule volume (ballOpens3 ρ) 2 ∧
          ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
            W1p.compAffineIsometryEquivL T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T) u =
              u} =
        (w1p0Submodule volume (ballOpens3 ρ) 2 : Set (W1p volume (ballOpens3 ρ) 2)) ∩
          ⋂ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
            (W1p.compAffineIsometryEquivL (p := 2) T.toAffineIsometryEquiv
              (ballOpens3_eq_preimage ρ T) -
              ContinuousLinearMap.id ℝ (W1p volume (ballOpens3 ρ) 2)) ⁻¹'
                {(0 : W1p volume (ballOpens3 ρ) 2)} := by
      ext u
      simp [sub_eq_zero]
    rw [hEq]
    exact (w1p0Submodule volume (ballOpens3 ρ) 2).isClosed.inter <| isClosed_iInter fun T ↦
      isClosed_singleton.preimage
        (W1p.compAffineIsometryEquivL (p := 2) T.toAffineIsometryEquiv
          (ballOpens3_eq_preimage ρ T) -
          ContinuousLinearMap.id ℝ (W1p volume (ballOpens3 ρ) 2)).continuous

/-- Membership in `h10RadialSubmodule ρ` is `H^1_0(B_ρ)` boundary vanishing together with
invariance under every linear isometry of `ℝ³`. -/
theorem mem_h10RadialSubmodule_iff {ρ : ℝ} {u : W1p volume (ballOpens3 ρ) 2} :
    u ∈ h10RadialSubmodule ρ ↔
      u ∈ w1p0Submodule volume (ballOpens3 ρ) 2 ∧
        ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
          W1p.compAffineIsometryEquivL T.toAffineIsometryEquiv (ballOpens3_eq_preimage ρ T) u =
            u := by
  rfl

/-- The radial Dirichlet Sobolev space `H^1_{0,rad}(B_ρ)` on `B_ρ ⊂ ℝ³`. -/
def H10Radial (ρ : ℝ) : Type :=
  (h10RadialSubmodule ρ).toSubmodule

/-- Normed additive group structure on `H10Radial ρ` inherited from `H^1_0(B_ρ)`. -/
instance instNormedAddCommGroupH10Radial (ρ : ℝ) : NormedAddCommGroup (H10Radial ρ) :=
  inferInstanceAs (NormedAddCommGroup (h10RadialSubmodule ρ).toSubmodule)

/-- Real inner product space structure on `H10Radial ρ` inherited from `H^1_0(B_ρ)`. -/
instance instInnerProductSpaceH10Radial (ρ : ℝ) : InnerProductSpace ℝ (H10Radial ρ) :=
  inferInstanceAs (InnerProductSpace ℝ (h10RadialSubmodule ρ).toSubmodule)

/-- Completeness of `H10Radial ρ` as a closed subspace of the Hilbert space `H^1_0(B_ρ)`. -/
instance instCompleteSpaceH10Radial (ρ : ℝ) : CompleteSpace (H10Radial ρ) :=
  (h10RadialSubmodule ρ).isClosed.completeSpace_coe

/-- Construct an element of `H10Radial ρ` from `u : H^1_0(B_ρ)` and `O(3)`-invariance. -/
def H10Radial.mk {ρ : ℝ} (u : W1p0 volume (ballOpens3 ρ) 2)
    (hu : ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      w1p0CompO3 ρ T u = u) : H10Radial ρ :=
  ⟨u.val, ⟨(ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property, fun T ↦ by
    have hT := congrArg (Subtype.val : W1p0 volume (ballOpens3 ρ) 2 → W1p volume (ballOpens3 ρ) 2)
      (hu T)
    rwa [coe_w1p0CompO3_apply] at hT⟩⟩

/-- Continuous linear isometric-norm inclusion `H^1_{0,rad}(B_ρ) →L[ℝ] W^{1,2}(B_ρ)`. -/
def H10Radial.toW1pL (ρ : ℝ) : H10Radial ρ →L[ℝ] W1p volume (ballOpens3 ρ) 2 :=
  (h10RadialSubmodule ρ).toSubmodule.subtypeL

/-- Continuous linear isometric-norm inclusion `H^1_{0,rad}(B_ρ) →L[ℝ] H^1_0(B_ρ)`. -/
def H10Radial.toW1p0L (ρ : ℝ) : H10Radial ρ →L[ℝ] W1p0 volume (ballOpens3 ρ) 2 :=
  (H10Radial.toW1pL ρ).codRestrict (w1p0Submodule volume (ballOpens3 ρ) 2).toSubmodule fun u ↦
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (mem_h10RadialSubmodule_iff.mp u.property).1

@[simp]
theorem H10Radial.coe_toW1p0L {ρ : ℝ} (u : H10Radial ρ) :
    (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) = H10Radial.toW1pL ρ u := by
  unfold H10Radial.toW1p0L
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ u

@[simp]
theorem H10Radial.toW1p0L_mk {ρ : ℝ} (u : W1p0 volume (ballOpens3 ρ) 2)
    (hu : ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      w1p0CompO3 ρ T u = u) :
    H10Radial.toW1p0L ρ (H10Radial.mk u hu) = u := by
  apply Subtype.ext
  rw [H10Radial.coe_toW1p0L]
  rfl

/-- `H10Radial.toW1p0L ρ` is injective. -/
theorem H10Radial.toW1p0L_injective (ρ : ℝ) : Function.Injective (H10Radial.toW1p0L ρ) := by
  intro u v h
  have h1 : (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) =
      (H10Radial.toW1p0L ρ v : W1p volume (ballOpens3 ρ) 2) :=
    congrArg (Subtype.val : W1p0 volume (ballOpens3 ρ) 2 → W1p volume (ballOpens3 ρ) 2) h
  rw [H10Radial.coe_toW1p0L, H10Radial.coe_toW1p0L] at h1
  exact Subtype.ext h1

@[ext]
theorem H10Radial.ext {ρ : ℝ} {u v : H10Radial ρ}
    (h : H10Radial.toW1p0L ρ u = H10Radial.toW1p0L ρ v) : u = v :=
  H10Radial.toW1p0L_injective ρ h

/-- `H10Radial.toW1p0L ρ` preserves the Sobolev `H^1` norm. -/
theorem H10Radial.norm_toW1p0L {ρ : ℝ} (u : H10Radial ρ) :
    ‖H10Radial.toW1p0L ρ u‖ = ‖u‖ := by
  change ‖(H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2)‖ = ‖u‖
  rw [H10Radial.coe_toW1p0L]
  rfl

/-- Orthogonal-group invariance of the ambient `H^1_0(B_ρ)` representative of `u : H10Radial ρ`. -/
theorem H10Radial.w1p0CompO3_toW1p0L {ρ : ℝ} (u : H10Radial ρ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    w1p0CompO3 ρ T (H10Radial.toW1p0L ρ u) = H10Radial.toW1p0L ρ u := by
  apply Subtype.ext
  rw [coe_w1p0CompO3_apply, H10Radial.coe_toW1p0L]
  exact (mem_h10RadialSubmodule_iff.mp u.property).2 T

private lemma w1pSubmodule_inner_eq_setIntegral {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (S : Submodule ℝ (W1p μ Ω 2)) (u v : S) :
    ⟪u, v⟫_ℝ =
      (∫ x in (Ω : Set E), W1p.value u.val x * W1p.value v.val x ∂μ) +
        ∫ x in (Ω : Set E), ⟪W1p.gradient u.val x, W1p.gradient v.val x⟫_ℝ ∂μ := by
  rw [Submodule.coe_inner, W1p.inner_eq_inner_value_add_inner_gradient,
    W1p.inner_value_eq_setIntegral, L2.inner_def]

/-- Explicit integral formula for the Hilbert inner product on `H10Radial ρ`. -/
theorem H10Radial.inner_eq_setIntegral {ρ : ℝ} (u v : H10Radial ρ) :
    ⟪u, v⟫_ℝ =
      (∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) x *
          W1p.value (H10Radial.toW1p0L ρ v : W1p volume (ballOpens3 ρ) 2) x) +
      ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪W1p.gradient (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) x,
          W1p.gradient (H10Radial.toW1p0L ρ v : W1p volume (ballOpens3 ρ) 2) x⟫_ℝ := by
  rw [H10Radial.coe_toW1p0L, H10Radial.coe_toW1p0L]
  exact w1pSubmodule_inner_eq_setIntegral (h10RadialSubmodule ρ).toSubmodule u v

/-- Continuous linear value embedding `H^1_{0,rad}(B_ρ) →L[ℝ] L²(B_ρ)`. -/
def H10Radial.valueL (ρ : ℝ) :
    H10Radial ρ →L[ℝ] Lp ℝ 2 (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (W1p0.valueL (mu := volume) (Omega := ballOpens3 ρ) (p := 2)).comp (H10Radial.toW1p0L ρ)

theorem H10Radial.valueL_apply {ρ : ℝ} (u : H10Radial ρ) :
    H10Radial.valueL ρ u = W1p.value (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) := by
  rw [H10Radial.valueL, ContinuousLinearMap.comp_apply]
  exact W1p0.valueL_apply (H10Radial.toW1p0L ρ u)

/-- Extensionality in `H10Radial ρ` via equality of `L²(B_ρ)` values. -/
theorem H10Radial.ext_valueL {ρ : ℝ} {u v : H10Radial ρ}
    (h : H10Radial.valueL ρ u = H10Radial.valueL ρ v) : u = v := by
  rw [H10Radial.valueL_apply, H10Radial.valueL_apply] at h
  exact H10Radial.ext (Subtype.ext (W1p.ext_value h))

/-- Continuous linear weak-gradient operator `H^1_{0,rad}(B_ρ) →L[ℝ] L²(B_ρ; ℝ³)`. -/
def H10Radial.gradientL (ρ : ℝ) :
    H10Radial ρ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (W1p.gradient (mu := volume) (Omega := ballOpens3 ρ) (p := 2)).comp (H10Radial.toW1pL ρ)

theorem H10Radial.gradientL_apply {ρ : ℝ} (u : H10Radial ρ) :
    H10Radial.gradientL ρ u =
      W1p.gradient (H10Radial.toW1p0L ρ u : W1p volume (ballOpens3 ρ) 2) := by
  rw [H10Radial.coe_toW1p0L, H10Radial.gradientL, ContinuousLinearMap.comp_apply]

private lemma sobolevSix_exp_euclid3 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin]
  change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num

/-- Critical three-dimensional Sobolev embedding `H^1_{0,rad}(B_ρ) →L[ℝ] L⁶(B_ρ)`. -/
def H10Radial.sobolevSixL (ρ : ℝ) :
    H10Radial ρ →L[ℝ] Lp ℝ 6 (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (W1p0.sobolevEmbeddingL (mu := volume) (Omega := ballOpens3 ρ) (p := 2) (pstar := 6)
    (by simp) sobolevSix_exp_euclid3).comp (H10Radial.toW1p0L ρ)

/-- `H10Radial.sobolevSixL ρ u` agrees almost everywhere on `B_ρ` with `H10Radial.valueL ρ u`. -/
theorem H10Radial.coeFn_sobolevSixL {ρ : ℝ} (u : H10Radial ρ) :
    (H10Radial.sobolevSixL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
      (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [H10Radial.valueL_apply]
  exact W1p0.coeFn_sobolevEmbeddingL (mu := volume) (Omega := ballOpens3 ρ) (p := 2) (pstar := 6)
    (by simp) sobolevSix_exp_euclid3 (H10Radial.toW1p0L ρ u)

private lemma memLp_four_w1p0 {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (u : W1p0 μ Ω 2) :
    MemLp (W1p0.valueL u : EuclideanSpace ℝ (Fin 3) → ℝ) 4 (μ.restrict Ω) := by
  have hpn : (2 : ℝ≥0∞) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hpq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹ ≤
      ((4 : ℝ≥0) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hle := W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded (mu := μ) (Omega := Ω)
    (p := 2) (q := 4) hpn hpq hΩ ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)
  rw [W1p0.valueL_apply, memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  simpa using lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

private def w1p0LpFourLinear {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    W1p0 μ Ω 2 →ₗ[ℝ] Lp ℝ 4 (μ.restrict Ω) where
  toFun u := (memLp_four_w1p0 hΩ u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    rw [map_add]
    exact Lp.coeFn_add _ _
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    simp only [RingHom.id_apply, map_smul]
    exact Lp.coeFn_smul _ _

private def w1p0LpFourL {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    W1p0 μ Ω 2 →L[ℝ] Lp ℝ 4 (μ.restrict Ω) := by
  let C : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ μ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (2 : ℝ≥0∞).toNNReal 4
  refine (w1p0LpFourLinear hΩ).mkContinuous C fun u ↦ ?_
  have hpn : (2 : ℝ≥0∞) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hpq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹ ≤
      ((4 : ℝ≥0) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hle := W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded (mu := μ) (Omega := Ω)
    (p := 2) (q := 4) hpn hpq hΩ ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)
  change ‖(memLp_four_w1p0 hΩ u).toLp _‖ ≤ (C : ℝ) * ‖u‖
  rw [Lp.norm_toLp, W1p0.valueL_apply]
  have hgrad : ‖W1p.gradient (u : W1p μ Ω 2)‖ ≤ ‖u‖ :=
    W1p.norm_gradient_le (u : W1p μ Ω 2)
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left hgrad (NNReal.coe_nonneg C))
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ofReal_norm]

private lemma coeFn_w1p0LpFourL {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (u : W1p0 μ Ω 2) :
    (w1p0LpFourL hΩ u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ.restrict Ω]
      (W1p0.valueL u : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [w1p0LpFourL, LinearMap.mkContinuous_apply]
  exact (memLp_four_w1p0 hΩ u).coeFn_toLp

/-- Subcritical bounded-ball Sobolev embedding `H^1_{0,rad}(B_ρ) →L[ℝ] L⁴(B_ρ)`. -/
def H10Radial.lpFourL (ρ : ℝ) :
    H10Radial ρ →L[ℝ] Lp ℝ 4
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (w1p0LpFourL (μ := volume) (Ω := ballOpens3 ρ)
    (show Bornology.IsBounded (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) by
      rw [coe_ballOpens3]; exact Metric.isBounded_ball)).comp (H10Radial.toW1p0L ρ)

/-- `H10Radial.lpFourL ρ u` agrees almost everywhere on `B_ρ` with `H10Radial.valueL ρ u`. -/
theorem H10Radial.coeFn_lpFourL {ρ : ℝ} (u : H10Radial ρ) :
    (H10Radial.lpFourL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
      (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [H10Radial.lpFourL, ContinuousLinearMap.comp_apply, H10Radial.valueL,
    ContinuousLinearMap.comp_apply]
  exact coeFn_w1p0LpFourL _ (H10Radial.toW1p0L ρ u)

/-- Rellich–Kondrachov compactness of the value inclusion `H^1_{0,rad}(B_ρ) →L[ℝ] L²(B_ρ)`. -/
theorem H10Radial.isCompactOperator_valueL (ρ : ℝ) :
    IsCompactOperator (H10Radial.valueL ρ) := by
  have hdd : Bornology.IsBounded (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_ballOpens3]
    exact Metric.isBounded_ball
  exact (W1p0.isCompactOperator_valueL (mu := volume) (Omega := ballOpens3 ρ) (p := 2)
    (by norm_num) hdd).comp_clm (H10Radial.toW1p0L ρ)

end H10RadialSpace

/-! ### 2. Classical Radial Profiles, `C²(ℝ³)` Lifts, and Weak Integration by Parts -/

section RadialLift

/-- Three-dimensional radial Laplacian `(Δ_rad u)(r) = u''(r) + (2 / r) u'(r)` for `r : ℝ`.
Division by `0` uses Lean's totalized convention `x / 0 = 0`, so theorems guard `r ≠ 0`. -/
def radialLaplacian3D (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + 2 / r * deriv u r

theorem radialLaplacian3D_def (u : ℝ → ℝ) (r : ℝ) :
    radialLaplacian3D u r = deriv (deriv u) r + 2 / r * deriv u r := by
  unfold radialLaplacian3D
  rfl

/-- Euclidean radial lift `U(x) = u(‖x‖)` of a profile `u : ℝ → ℝ` to `ℝ³`. -/
def radialLift3D (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u ‖x‖

theorem radialLift3D_def (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialLift3D u x = u ‖x‖ := by
  unfold radialLift3D
  rfl

@[simp]
theorem radialLift3D_zero (u : ℝ → ℝ) :
    radialLift3D u 0 = u 0 := by
  simp [radialLift3D]

/-- For `u ∈ C²(ℝ)`, the difference-quotient slope `dslope (deriv u) 0` is globally continuous. -/
theorem continuous_dslope_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (dslope (deriv u) 0) := by
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu).deriv'
  exact continuousOn_univ.mp ((continuousOn_dslope univ_mem).2
    ⟨hu1.continuous.continuousOn, hu1.differentiable one_ne_zero 0⟩)

/-- When `u'(0) = 0`, `r * dslope (deriv u) 0 r = u'(r)` for every `r : ℝ`. -/
theorem mul_dslope_deriv {u : ℝ → ℝ} (hu0 : deriv u 0 = 0) (r : ℝ) :
    r * dslope (deriv u) 0 r = deriv u r := by
  simpa [sub_zero] using sub_smul_dslope_of_zero hu0 r

private lemma radialFlux_deriv_eq_dslope_smul {u : ℝ → ℝ} (hu0 : deriv u 0 = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    radialFlux (deriv u) x = dslope (deriv u) 0 ‖x‖ • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialFlux_zero]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [radialFlux_apply_of_ne_zero _ hx, dslope_of_ne _ hnx, slope_def_field, hu0, sub_zero,
      sub_zero]

private lemma radialLift3D_eq_add_radialPotential {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    radialLift3D u = fun x : EuclideanSpace ℝ (Fin 3) ↦ u 0 + radialPotential (deriv u) x := by
  funext x
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu).deriv'
  have hd : ∀ r ∈ uIcc (0 : ℝ) ‖x‖, HasDerivAt u (deriv u r) r := fun r _ ↦
    (hu.differentiable (by norm_num) r).hasDerivAt
  have hint : IntervalIntegrable (deriv u) volume 0 ‖x‖ :=
    hu1.continuous.intervalIntegrable 0 ‖x‖
  rw [radialLift3D_def, radialPotential_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma hasFDerivAt_radialLift3D {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : deriv u 0 = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (radialLift3D u) (innerSL ℝ (dslope (deriv u) 0 ‖x‖ • x)) x := by
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu).deriv'
  rw [radialLift3D_eq_add_radialPotential hu, ← radialFlux_deriv_eq_dslope_smul hu0 x]
  simpa using (hasFDerivAt_radialPotential hu1.continuous.continuousOn hu0 x).const_add (u 0)

/-- Classical Euclidean gradient `∇(u ∘ ‖·‖)(x) = dslope u' 0 ‖x‖ • x` on `ℝ³` when `u ∈ C²(ℝ)`
and `u'(0) = 0`. -/
theorem gradient_radialLift3D {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : deriv u 0 = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (radialLift3D u) x = dslope (deriv u) 0 ‖x‖ • x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_radialLift3D hu hu0 x)).gradient

private def radialLiftHessianOp (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if x = 0 then deriv (deriv u) 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  else radialFluxDeriv (deriv (deriv u) ‖x‖) (deriv u ‖x‖ / ‖x‖) x

private lemma hasFDerivAt_radialFlux_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (radialFlux (deriv u)) (radialLiftHessianOp u x) x := by
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu).deriv'
  rcases eq_or_ne x 0 with rfl | hx
  · have hg_cont : ContinuousAt (dslope (deriv u) 0) 0 :=
      (continuous_dslope_deriv hu).continuousAt
    have h0 : radialLiftHessianOp u 0 =
        deriv (deriv u) 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [radialLiftHessianOp]
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hδ_pos] with h hh
    rw [mem_ball_zero_iff] at hh
    have hdiff : radialFlux (deriv u) (0 + h) - radialFlux (deriv u) 0 -
        (deriv (deriv u) 0 • ContinuousLinearMap.id ℝ _) h =
        (dslope (deriv u) 0 ‖h‖ - dslope (deriv u) 0 0) • h := by
      rw [zero_add, radialFlux_zero, sub_zero, radialFlux_deriv_eq_dslope_smul hu0 h, dslope_same,
        smul_apply, ContinuousLinearMap.id_apply, sub_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hdist : dist ‖h‖ 0 < δ := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg h)] using hh
    have hbound : |dslope (deriv u) 0 ‖h‖ - dslope (deriv u) 0 0| ≤ c :=
      le_of_lt (by simpa [Real.dist_eq] using hδ hdist)
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg h)
  · have hnx : radialLiftHessianOp u x =
        radialFluxDeriv (deriv (deriv u) ‖x‖) (deriv u ‖x‖ / ‖x‖) x := by
      simp [radialLiftHessianOp, hx]
    rw [hnx]
    exact hasFDerivAt_radialFlux_of_ne_zero hx ((hu1.differentiable one_ne_zero ‖x‖).hasDerivAt)

private lemma continuous_radialLiftHessianOp {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) :
    Continuous (radialLiftHessianOp u) := by
  set g := dslope (deriv u) 0 with hg_def
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu).deriv'
  have hg : Continuous g := continuous_dslope_deriv hu
  have hu2 : Continuous (deriv (deriv u)) := hu1.continuous_deriv le_rfl
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hlim1 :
        Tendsto (fun y : EuclideanSpace ℝ (Fin 3) ↦
          |g ‖y‖ - g 0| + |deriv (deriv u) ‖y‖ - g ‖y‖|) (𝓝 0) (𝓝 0) := by
      have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
          |g ‖y‖ - g 0| + |deriv (deriv u) ‖y‖ - g ‖y‖|) :=
        ((hg.comp continuous_norm).sub continuous_const).abs.add
          (((hu2.comp continuous_norm).sub (hg.comp continuous_norm)).abs)
      simpa [hg_def, dslope_same] using
        (hc1.continuousAt (x := (0 : EuclideanSpace ℝ (Fin 3)))).tendsto
    filter_upwards [hlim1 (Metric.ball_mem_nhds 0 hε)] with y hy
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)] at hy
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_) hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp only [sub_self, zero_apply, norm_zero, abs_zero, zero_add]
      positivity
    · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      have hg_eq : deriv u ‖y‖ / ‖y‖ = g ‖y‖ := by
        rw [hg_def, dslope_of_ne _ hny, slope_def_field, hu0, sub_zero, sub_zero]
      have happly : (radialLiftHessianOp u y - radialLiftHessianOp u 0) h =
          (g ‖y‖ - g 0) • h + ((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2 * ⟪y, h⟫_ℝ) • y := by
        simp only [sub_apply, radialLiftHessianOp, hy0, ↓reduceIte,
          radialFluxDeriv_apply_of_ne_zero _ _ hy0, hg_eq, hg_def, dslope_same,
          smul_apply, ContinuousLinearMap.id_apply]
        module
      rw [happly]
      have hcs : |((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2 * ⟪y, h⟫_ℝ)| * ‖y‖ ≤
          |deriv (deriv u) ‖y‖ - g ‖y‖| * ‖h‖ := by
        rw [abs_mul, abs_div, abs_pow, sq_abs]
        have hinner : |⟪y, h⟫_ℝ| ≤ ‖y‖ * ‖h‖ := abs_real_inner_le_norm y h
        calc (|deriv (deriv u) ‖y‖ - g ‖y‖| / ‖y‖ ^ 2 * |⟪y, h⟫_ℝ|) * ‖y‖
            ≤ (|deriv (deriv u) ‖y‖ - g ‖y‖| / ‖y‖ ^ 2 * (‖y‖ * ‖h‖)) * ‖y‖ := by
              gcongr
          _ = |deriv (deriv u) ‖y‖ - g ‖y‖| * ‖h‖ := by
              field_simp [hny]
      calc ‖(g ‖y‖ - g 0) • h + ((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2 * ⟪y, h⟫_ℝ) • y‖
          ≤ ‖(g ‖y‖ - g 0) • h‖ + ‖((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2 * ⟪y, h⟫_ℝ) • y‖ :=
            norm_add_le _ _
        _ = |g ‖y‖ - g 0| * ‖h‖ +
            |((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2 * ⟪y, h⟫_ℝ)| * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|g ‖y‖ - g 0| + |deriv (deriv u) ‖y‖ - g ‖y‖|) * ‖h‖ := by linarith
  · let F : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y ↦
      g ‖y‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y).smulRight y
    have hF_eq : radialLiftHessianOp u =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hg_eq : deriv u ‖y‖ / ‖y‖ = g ‖y‖ := by
        rw [hg_def, dslope_of_ne _ hny, slope_def_field, hu0, sub_zero, sub_zero]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [radialLiftHessianOp, hy, radialFluxDeriv_apply_of_ne_zero _ _ hy, hg_eq, F, smul_apply]
    have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
    have hF_cont : ContinuousAt F x := by
      have hc1 : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            g ‖y‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
        (hg.comp continuous_norm).continuousAt.smul continuousAt_const
      have hc_coef : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ (deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2) x :=
        (((hu2.comp continuous_norm).sub (hg.comp continuous_norm)).continuousAt).div
          ((continuous_norm.pow 2).continuousAt) hnx2
      have hc_lin : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            ((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y) x :=
        hc_coef.smul (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.continuousAt
      have hc2 : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            (((deriv (deriv u) ‖y‖ - g ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y).smulRight y) x :=
        ((continuousAt_const :
          ContinuousAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦
            ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin 3))
              (EuclideanSpace ℝ (Fin 3))) x).clm_apply hc_lin).clm_apply continuousAt_id
      exact hc1.add hc2
    exact hF_cont.congr_of_eventuallyEq hF_eq

/-- Global `C²(ℝ³)` regularity of `radialLift3D u` when `u ∈ C²(ℝ)` and `u'(0) = 0`. -/
theorem contDiff_two_radialLift3D {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : deriv u 0 = 0) :
    ContDiff ℝ 2 (radialLift3D u) := by
  have hflux_diff : Differentiable ℝ (radialFlux (E := EuclideanSpace ℝ (Fin 3)) (deriv u)) :=
    fun x ↦ (hasFDerivAt_radialFlux_deriv hu hu0 x).differentiableAt
  have hflux_fderiv :
      fderiv ℝ (radialFlux (E := EuclideanSpace ℝ (Fin 3)) (deriv u)) = radialLiftHessianOp u :=
    funext fun x ↦ (hasFDerivAt_radialFlux_deriv hu hu0 x).fderiv
  have hflux_c1 : ContDiff ℝ 1 (radialFlux (E := EuclideanSpace ℝ (Fin 3)) (deriv u)) :=
    contDiff_one_iff_fderiv.mpr ⟨hflux_diff, hflux_fderiv ▸ continuous_radialLiftHessianOp hu hu0⟩
  have hlift_diff : Differentiable ℝ (radialLift3D u) :=
    fun x ↦ (hasFDerivAt_radialLift3D hu hu0 x).differentiableAt
  have hlift_fderiv : fderiv ℝ (radialLift3D u) =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))) ∘ radialFlux (deriv u) := by
    funext x
    rw [(hasFDerivAt_radialLift3D hu hu0 x).fderiv, Function.comp_apply,
      radialFlux_deriv_eq_dslope_smul hu0 x]
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hlift_diff, by simp, ?_⟩
  rw [hlift_fderiv]
  exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).contDiff.comp hflux_c1

private lemma iteratedFDeriv_two_radialLift3D_diag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) (x v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (radialLift3D u) x ![v, v] = ⟪radialLiftHessianOp u x v, v⟫_ℝ := by
  have hlift_fderiv : fderiv ℝ (radialLift3D u) =
      fun y ↦ innerSL ℝ (radialFlux (deriv u) y) := by
    funext y
    rw [(hasFDerivAt_radialLift3D hu hu0 y).fderiv, radialFlux_deriv_eq_dslope_smul hu0 y]
  have h2 : HasFDerivAt (fderiv ℝ (radialLift3D u))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).comp (radialLiftHessianOp u x)) x := by
    rw [hlift_fderiv]
    exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp x
      (hasFDerivAt_radialFlux_deriv hu hu0 x)
  rw [iteratedFDeriv_two_apply, h2.fderiv]
  simp

/-- At the origin `x = 0`, the Euclidean Laplacian of `radialLift3D u` equals `3 * u''(0)`. -/
theorem laplacian_radialLift3D_zero {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : deriv u 0 = 0) :
    Δ (radialLift3D u) 0 = 3 * deriv (deriv u) 0 := by
  set b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (radialLift3D u) b) 0]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (radialLift3D u) 0 ![b i, b i] = deriv (deriv u) 0 := by
    intro i
    rw [iteratedFDeriv_two_radialLift3D_diag hu hu0 0 (b i)]
    simp [radialLiftHessianOp, real_inner_smul_left, b.orthonormal.norm_eq_one i]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Away from the origin (`x ≠ 0`), `Δ(radialLift3D u)(x) = radialLaplacian3D u ‖x‖`. -/
theorem laplacian_radialLift3D_of_ne_zero {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Δ (radialLift3D u) x = radialLaplacian3D u ‖x‖ := by
  set b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (radialLift3D u) b) x]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (radialLift3D u) x ![b i, b i] =
        (deriv u ‖x‖ / ‖x‖) +
          (deriv (deriv u) ‖x‖ - deriv u ‖x‖ / ‖x‖) * (⟪x, b i⟫_ℝ ^ 2 / ‖x‖ ^ 2) := by
    intro i
    rw [iteratedFDeriv_two_radialLift3D_diag hu hu0 x (b i)]
    simp only [radialLiftHessianOp, hx, ↓reduceIte,
      inner_radialFluxDeriv_self_eq _ _ hx (b i), b.orthonormal.norm_eq_one i, one_pow, mul_one]
  have hsum_sq : ∑ i : Fin 3, ⟪x, b i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    simpa [sq, real_inner_comm (b _), real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner x x
  have hsum_div : ∑ i : Fin 3, ⟪x, b i⟫_ℝ ^ 2 / ‖x‖ ^ 2 = 1 := by
    rw [← Finset.sum_div, hsum_sq, div_self (pow_ne_zero 2 hnx)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_div, mul_one, radialLaplacian3D_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnx]
  ring

private lemma exists_w1p_radialLift3D {ρ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) :
    ∃ v : W1p volume (ballOpens3 ρ) 2,
      W1p.value v =ᵐ[volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
          radialLift3D u ∧
        W1p.gradient v =ᵐ[volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
          ∇ (radialLift3D u) := by
  have hdd : Bornology.IsBounded (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_ballOpens3]
    exact Metric.isBounded_ball
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    ((contDiff_two_radialLift3D hu hu0).of_le (by norm_num)).contDiffOn
    hdd.isCompact_closure subset_closure (subset_univ _)

/-- Canonical embedding of a classical radial profile `u ∈ C²(ℝ)` satisfying `u'(0) = 0` and
`u(ρ) = 0` into `H10Radial ρ` (`ρ > 0`). -/
def h10RadialOfClassical {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) (huρ : u ρ = 0) : H10Radial ρ := by
  let v : W1p volume (ballOpens3 ρ) 2 := (exists_w1p_radialLift3D (ρ := ρ) hu hu0).choose
  have hv_val : W1p.value v =ᵐ[volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
      radialLift3D u :=
    (exists_w1p_radialLift3D (ρ := ρ) hu hu0).choose_spec.1
  have hdd : Bornology.IsBounded (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_ballOpens3]
    exact Metric.isBounded_ball
  have hv_mem0 : v ∈ (w1p0Submodule volume (ballOpens3 ρ) 2).toSubmodule :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 <| by
      refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hdd
        (contDiff_two_radialLift3D hu hu0).continuous.continuousOn (fun x hx ↦ ?_) hv_val
      rw [coe_ballOpens3, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hρ.ne',
        mem_sphere_zero_iff_norm] at hx
      rw [radialLift3D_def, hx, huρ]
  refine H10Radial.mk ⟨v, hv_mem0⟩ fun T ↦ ?_
  have hpre : T ⁻¹' (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) =
      (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext y
    simp
  have hmp : MeasurePreserving T
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))))
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) := by
    simpa [hpre] using T.measurePreserving.restrict_preimage (ballOpens3 ρ).isOpen.measurableSet
  apply Subtype.ext
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [value_w1p0CompO3_ae ρ T ⟨v, hv_mem0⟩,
    hmp.quasiMeasurePreserving.ae hv_val, hv_val] with x hcomp hTx hx
  rw [hcomp, hTx, hx, radialLift3D_def, radialLift3D_def, T.norm_map]

/-- Value of `h10RadialOfClassical` agrees almost everywhere on `B_ρ` with `radialLift3D u`. -/
theorem value_h10RadialOfClassical_ae {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) (huρ : u ρ = 0) :
    (H10Radial.valueL ρ (h10RadialOfClassical hρ hu hu0 huρ) :
      EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))] radialLift3D u := by
  rw [H10Radial.valueL_apply, h10RadialOfClassical, H10Radial.toW1p0L_mk]
  exact (exists_w1p_radialLift3D (ρ := ρ) hu hu0).choose_spec.1

/-- Weak gradient of `h10RadialOfClassical` agrees almost everywhere on `B_ρ` with
`∇ (radialLift3D u)`. -/
theorem gradient_h10RadialOfClassical_ae {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : deriv u 0 = 0) (huρ : u ρ = 0) :
    (H10Radial.gradientL ρ (h10RadialOfClassical hρ hu hu0 huρ) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
        ∇ (radialLift3D u) := by
  rw [H10Radial.gradientL_apply, h10RadialOfClassical, H10Radial.toW1p0L_mk]
  exact (exists_w1p_radialLift3D (ρ := ρ) hu hu0).choose_spec.2

private lemma green_first_identity_compactSupport {U ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) :
    ∫ x, ⟪∇ U x, ∇ ψ x⟫_ℝ = -∫ x, Δ U x * ψ x := by
  set b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  have hcs_d (v : EuclideanSpace ℝ (Fin 3)) : HasCompactSupport fun x ↦ fderiv ℝ ψ x v :=
    (hcψ.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L v) (zero_apply v)
  have hU1 : ContDiff ℝ 1 (fderiv ℝ U) :=
    (show ContDiff ℝ (1 + 1) U from hU).fderiv_right le_rfl
  have hgrad (x : EuclideanSpace ℝ (Fin 3)) :
      ⟪∇ U x, ∇ ψ x⟫_ℝ = ∑ i, fderiv ℝ U x (b i) * fderiv ℝ ψ x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ U x) (∇ ψ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (∇ ψ x), inner_gradient_left]
  have hΔU (x : EuclideanSpace ℝ (Fin 3)) :
      Δ U x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ U y (b i)) x (b i) :=
    laplacian_eq_sum_fderiv_fderiv_apply b (hU1.differentiable one_ne_zero x)
  have hint_l (i : Fin 3) : Integrable (fun x ↦ fderiv ℝ U x (b i) * fderiv ℝ ψ x (b i)) :=
    (((hU1.continuous.clm_apply continuous_const).mul
      ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).integrable_of_hasCompactSupport (hcs_d (b i)).mul_left
  have hint_r (i : Fin 3) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y (b i)) x (b i) * ψ x) :=
    ((((hU1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
  simp_rw [hgrad, hΔU, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ hint_l i, integral_finsetSum _ fun i _ ↦ hint_r i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : ContDiff ℝ 1 (fun y ↦ fderiv ℝ U y (b i)) := hU1.clm_apply contDiff_const
  have ha' : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y (b i)) x (b i)) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb' : Continuous (fun x ↦ fderiv ℝ ψ x (b i)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun y ↦ fderiv ℝ U y (b i))
    (f' := fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y (b i)) x (b i))
    (g := ψ) (g' := fun x ↦ fderiv ℝ ψ x (b i))
    ((ha'.mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left)
    ((ha.continuous.mul hb').integrable_of_hasCompactSupport (hcs_d (b i)).mul_left)
    ((ha.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left)
    (fun x _ ↦ ((ha.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt (b i))
    (fun x _ ↦ ((hψ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt (b i))

private lemma inner_gradient_eq_neg_inner_value_of_test
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (gLp : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μ.restrict Ω))
    (dLp : Lp ℝ 2 (μ.restrict Ω))
    (htest : ∀ ψ : 𝓓(Ω, ℝ),
      ⟪gLp, gradientTestFunctionLp (mu := μ) 2 ψ⟫_ℝ =
        -⟪dLp, testFunctionLp (mu := μ) 2 ψ⟫_ℝ)
    (φ : W1p0 μ Ω 2) :
    ⟪gLp, W1p.gradient (φ : W1p μ Ω 2)⟫_ℝ = -⟪dLp, W1p.value (φ : W1p μ Ω 2)⟫_ℝ := by
  let L : W1p μ Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ gLp).comp (W1p.gradient (mu := μ) (Omega := Ω) (p := 2)) +
      (innerSL ℝ dLp).comp (W1p.value (mu := μ) (Omega := Ω) (p := 2))
  have hclosed : IsClosed (L ⁻¹' {(0 : ℝ)}) := isClosed_singleton.preimage L.continuous
  have hmem : (φ : W1p μ Ω 2) ∈ L ⁻¹' {(0 : ℝ)} := by
    refine w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 φ.property)
    simp only [mem_preimage, mem_singleton_iff, L, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ, htest ψ, neg_add_cancel]
  simp only [mem_preimage, mem_singleton_iff, L, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    add_eq_zero_iff_eq_neg] at hmem
  exact hmem

/-- Weak divergence formula: for `u ∈ C²(ℝ)` with `u'(0) = 0`, `u(ρ) = 0` (`ρ > 0`), and every
`φ ∈ H^1_0(B_ρ)`, `∫_{B_ρ} ⟪∇[U], ∇φ⟫ = -∫_{B_ρ} Δ(radialLift3D u) φ`. -/
theorem setIntegral_inner_gradient_h10RadialOfClassical {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : deriv u 0 = 0) (huρ : u ρ = 0)
    (φ : W1p0 volume (ballOpens3 ρ) 2) :
    ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪H10Radial.gradientL ρ (h10RadialOfClassical hρ hu hu0 huρ) x,
          W1p.gradient (φ : W1p volume (ballOpens3 ρ) 2) x⟫_ℝ =
      -∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        Δ (radialLift3D u) x * W1p.value (φ : W1p volume (ballOpens3 ρ) 2) x := by
  have hU : ContDiff ℝ 2 (radialLift3D u) := contDiff_two_radialLift3D hu hu0
  have hdd : Bornology.IsBounded (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_ballOpens3]
    exact Metric.isBounded_ball
  have hgradU_mem : MemLp (∇ (radialLift3D u)) 2
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hU.continuous_fderiv (by norm_num))).continuousOn.memLp_restrict_of_subset_isCompact
        hdd.isCompact_closure (ballOpens3 ρ).isOpen.measurableSet subset_closure 2
  have hΔU_mem : MemLp (Δ (radialLift3D u)) 2
      (volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    hU.continuous_laplacian.continuousOn.memLp_restrict_of_subset_isCompact
      hdd.isCompact_closure (ballOpens3 ρ).isOpen.measurableSet subset_closure 2
  let gLp := hgradU_mem.toLp (∇ (radialLift3D u))
  let dLp := hΔU_mem.toLp (Δ (radialLift3D u))
  have hmem := inner_gradient_eq_neg_inner_value_of_test (μ := volume) (Ω := ballOpens3 ρ)
    gLp dLp (fun ψ ↦ ?_) φ
  · rw [L2.inner_def, L2.inner_def] at hmem
    have hlhs : ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪H10Radial.gradientL ρ (h10RadialOfClassical hρ hu hu0 huρ) x,
          W1p.gradient (φ : W1p volume (ballOpens3 ρ) 2) x⟫_ℝ =
        ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪gLp x, W1p.gradient (φ : W1p volume (ballOpens3 ρ) 2) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [gradient_h10RadialOfClassical_ae hρ hu hu0 huρ, hgradU_mem.coeFn_toLp]
        with x h1 h2
      rw [h1, h2]
    have hrhs : ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        Δ (radialLift3D u) x * W1p.value (φ : W1p volume (ballOpens3 ρ) 2) x =
        ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪dLp x, W1p.value (φ : W1p volume (ballOpens3 ρ) 2) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hΔU_mem.coeFn_toLp] with x h1
      rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlhs, hrhs, hmem]
  · rw [L2.inner_def, L2.inner_def]
    have hlhs : ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪gLp x, gradientTestFunctionLp (mu := volume) 2 ψ x⟫_ℝ =
        ∫ x, ⟪∇ (radialLift3D u) x, ∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
      have hae : ∀ᵐ x ∂volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪gLp x, gradientTestFunctionLp (mu := volume) 2 ψ x⟫_ℝ =
            ⟪∇ (radialLift3D u) x, ∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
        filter_upwards [hgradU_mem.coeFn_toLp,
          gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x h1 h2
        rw [h1, h2]
      rw [integral_congr_ae hae]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hx_supp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
        fun hm ↦ hx (ψ.tsupport_subset hm)
      have h0 : ∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
        have hev : (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hx_supp
        rw [gradient, hev.fderiv_eq]
        simp
      rw [h0, inner_zero_right]
    have hrhs : ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪dLp x, testFunctionLp (mu := volume) 2 ψ x⟫_ℝ =
        ∫ x, Δ (radialLift3D u) x * ψ x := by
      have hae : ∀ᵐ x ∂volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪dLp x, testFunctionLp (mu := volume) 2 ψ x⟫_ℝ = Δ (radialLift3D u) x * ψ x := by
        filter_upwards [hΔU_mem.coeFn_toLp,
          testFunctionLp_apply_ae (mu := volume) 2 ψ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hae]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hx_supp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
        fun hm ↦ hx (ψ.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hx_supp, mul_zero]
    rw [hlhs, hrhs]
    exact green_first_identity_compactSupport hU (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport

end RadialLift

end PaperLib.RadialNodalSchrodinger
