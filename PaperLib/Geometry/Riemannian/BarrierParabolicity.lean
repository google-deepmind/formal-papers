/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Scaling

import PaperLib.Geometry.Riemannian.SpectralCurvature
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Harmonic Functions, Barrier-Superharmonicity, and Parabolicity

This module develops foundational Riemannian parabolicity theory on smooth boundaryless manifolds:

1. **Harmonicity and equivalence with Calabi barrier-superharmonicity (`IsHarmonic`)**:
   A function `u : M → ℝ` is `IsHarmonic I u` if it is `C²` and satisfies `Δ u = 0` everywhere.
   Every `C²` function with `Δ u ≤ 0` (in particular, every harmonic function) satisfies
   `IsBarrierSuperharmonic I u`, and conversely any barrier-superharmonic function that is `C²` at
   `p` satisfies `Δ u p ≤ 0`.
2. **Parabolicity and the positive-harmonic Liouville property (`IsParabolic`,
   `HasPositiveHarmonicLiouville`)**:
   A smooth boundaryless Riemannian manifold `(M, g)` is *parabolic* if every strictly positive
   barrier-superharmonic function on `M` is constant, and satisfies the *positive-harmonic
   Liouville property* if every strictly positive `C²` harmonic function on `M` is constant.
   Parabolicity implies the positive-harmonic Liouville property.
3. **Invariance under isometries and homotheties**:
   Local Riemannian isometries preserve harmonicity and barrier-superharmonicity; global
   Riemannian isometries and smooth homotheties (`⟨dΦ v, dΦ w⟩ = c ⟨v, w⟩` with `c > 0`, as well
   as constant metric rescalings `c g`) preserve both `IsParabolic` and
   `HasPositiveHarmonicLiouville`.
4. **Canonical base-case and sharpness witnesses**:
   * Every compact, connected, smooth boundaryless Riemannian manifold is parabolic
     (`isParabolic_of_compactSpace`).
   * The Euclidean real line `ℝ` is parabolic (`isParabolic_real`).
   * For every `n ≥ 3`, Euclidean space `EuclideanSpace ℝ (Fin n)` is non-parabolic via
     `u(x) = (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)` (`not_isParabolic_euclideanSpace_of_three_le`,
     `not_isParabolic_euclideanSpace_three`), separating parabolicity from the positive-harmonic
     Liouville property.

## Main declarations

* `TauCeti.Manifold.IsHarmonic`, `TauCeti.Manifold.isHarmonic_def`,
  `TauCeti.Manifold.isHarmonic_iff`, `TauCeti.Manifold.isHarmonic_const`,
  `TauCeti.Manifold.IsHarmonic.add`, `TauCeti.Manifold.IsHarmonic.sub`,
  `TauCeti.Manifold.IsHarmonic.neg`, `TauCeti.Manifold.IsHarmonic.smul`,
  `TauCeti.Manifold.IsHarmonic.isBarrierSuperharmonic`.
* `TauCeti.Manifold.isBarrierSuperharmonic_of_contMDiff_laplaceBeltrami_nonpos`,
  `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isBarrierSuperharmonic`,
  `TauCeti.Manifold.isBarrierSuperharmonic_iff_laplaceBeltrami_nonpos`.
* `TauCeti.Manifold.IsParabolic`, `TauCeti.Manifold.isParabolic_def`,
  `TauCeti.Manifold.isParabolic_iff`, `TauCeti.Manifold.not_isParabolic_iff`,
  `TauCeti.Manifold.not_isParabolic_of_isBarrierSuperharmonic`,
  `TauCeti.Manifold.not_isParabolic_of_isHarmonic`,
  `TauCeti.Manifold.HasPositiveHarmonicLiouville`,
  `TauCeti.Manifold.hasPositiveHarmonicLiouville_def`,
  `TauCeti.Manifold.hasPositiveHarmonicLiouville_iff`,
  `TauCeti.Manifold.IsParabolic.hasPositiveHarmonicLiouville`,
  `TauCeti.Manifold.not_hasPositiveHarmonicLiouville_of_isHarmonic`.
* `TauCeti.Manifold.isHarmonic_comp_isLocalRiemannianIsometry`,
  `TauCeti.Manifold.isBarrierSuperharmonic_comp_isLocalRiemannianIsometry`,
  `TauCeti.Manifold.isHarmonic_comp_riemannianIsometry_iff`,
  `TauCeti.Manifold.isBarrierSuperharmonic_comp_riemannianIsometry_iff`,
  `TauCeti.Manifold.isParabolic_iff_of_riemannianIsometry`,
  `TauCeti.Manifold.hasPositiveHarmonicLiouville_iff_of_riemannianIsometry`,
  `TauCeti.Manifold.isHarmonic_withMetric_rescale_const_iff`,
  `TauCeti.Manifold.isBarrierSuperharmonic_withMetric_rescale_const_iff`,
  `TauCeti.Manifold.isParabolic_withMetric_rescale_const_iff`,
  `TauCeti.Manifold.hasPositiveHarmonicLiouville_withMetric_rescale_const_iff`,
  `TauCeti.Manifold.isHarmonic_comp_homothety_iff`,
  `TauCeti.Manifold.isBarrierSuperharmonic_comp_homothety_iff`,
  `TauCeti.Manifold.isParabolic_iff_of_homothety`,
  `TauCeti.Manifold.hasPositiveHarmonicLiouville_iff_of_homothety`.
* `TauCeti.Manifold.isParabolic_of_compactSpace`, `TauCeti.Manifold.isParabolic_real`,
  `TauCeti.Manifold.not_isParabolic_euclideanSpace_of_three_le`,
  `TauCeti.Manifold.not_isParabolic_euclideanSpace_three`.

## References

* Leonardo Bonorino, Giovanni Nunes, Álvaro Ramos, Jaime Ripoll, Lisandra Sauer, et al., *On the
  non-parabolicity of $Sol_3$*, arXiv:2312.16302 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Harmonicity and Equivalence with Barrier-Superharmonicity -/

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A function `u : M → ℝ` is harmonic on `(M, g)` if it is `C²` and satisfies
`laplaceBeltrami I u x = 0` everywhere. -/
@[expose] def IsHarmonic (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0

/-- Definitional unfolding of `TauCeti.Manifold.IsHarmonic`. -/
theorem isHarmonic_def (u : M → ℝ) :
    IsHarmonic I u = (ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0) :=
  rfl

/-- Characterization of `TauCeti.Manifold.IsHarmonic`. -/
@[simp, grind =]
theorem isHarmonic_iff (u : M → ℝ) :
    IsHarmonic I u ↔ ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0 :=
  Iff.rfl

variable {I}

/-- Smoothness (`C²`) of a harmonic function. -/
theorem IsHarmonic.contMDiff {u : M → ℝ} (hu : IsHarmonic I u) : ContMDiff I 𝓘(ℝ) 2 u := hu.1

/-- Pointwise vanishing of the Laplace–Beltrami operator of a harmonic function. -/
theorem IsHarmonic.laplaceBeltrami_eq_zero {u : M → ℝ} (hu : IsHarmonic I u) (x : M) :
    laplaceBeltrami I u x = 0 := hu.2 x

/-- Every constant function is harmonic. -/
theorem isHarmonic_const (c : ℝ) : IsHarmonic I (fun _ : M ↦ c) :=
  ⟨contMDiff_const, fun x ↦ laplaceBeltrami_const I c x⟩

/-- The sum of two harmonic functions is harmonic. -/
theorem IsHarmonic.add {u v : M → ℝ} (hu : IsHarmonic I u) (hv : IsHarmonic I v) :
    IsHarmonic I (u + v) :=
  ⟨hu.1.add hv.1, fun x ↦ by rw [laplaceBeltrami_add I hu.1 hv.1 x, hu.2 x, hv.2 x, add_zero]⟩

/-- The negation of a harmonic function is harmonic. -/
theorem IsHarmonic.neg {u : M → ℝ} (hu : IsHarmonic I u) : IsHarmonic I (-u) :=
  ⟨hu.1.neg, fun x ↦ by rw [laplaceBeltrami_neg I hu.1 x, hu.2 x, neg_zero]⟩

/-- The difference of two harmonic functions is harmonic. -/
theorem IsHarmonic.sub {u v : M → ℝ} (hu : IsHarmonic I u) (hv : IsHarmonic I v) :
    IsHarmonic I (u - v) :=
  ⟨hu.1.sub hv.1, fun x ↦ by rw [laplaceBeltrami_sub I hu.1 hv.1 x, hu.2 x, hv.2 x, sub_zero]⟩

/-- A real scalar multiple of a harmonic function is harmonic. -/
theorem IsHarmonic.smul (c : ℝ) {u : M → ℝ} (hu : IsHarmonic I u) :
    IsHarmonic I (c • u) :=
  ⟨contMDiff_const.mul hu.1, fun x ↦ by
    rw [laplaceBeltrami_smul I c hu.1 x, hu.2 x, mul_zero]⟩

end Harmonic

section BarrierEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every `C²` function with nonpositive Laplace–Beltrami operator (`Δ u ≤ 0`) is
barrier-superharmonic. -/
theorem isBarrierSuperharmonic_of_contMDiff_laplaceBeltrami_nonpos {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hlap : ∀ x : M, laplaceBeltrami I u x ≤ 0) :
    IsBarrierSuperharmonic I u :=
  ⟨hu.continuous, fun p _ hε ↦ ⟨u, hu.contMDiffAt, rfl, Eventually.of_forall fun _ ↦ le_rfl,
    (hlap p).trans hε.le⟩⟩

/-- Every `C²` harmonic function is barrier-superharmonic. -/
theorem IsHarmonic.isBarrierSuperharmonic {u : M → ℝ} (hu : IsHarmonic I u) :
    IsBarrierSuperharmonic I u :=
  isBarrierSuperharmonic_of_contMDiff_laplaceBeltrami_nonpos hu.1 fun x ↦ (hu.2 x).le

/-- Conversely, a barrier-superharmonic function that is `C²` at `p` has nonpositive
Laplace–Beltrami operator at `p`. -/
theorem laplaceBeltrami_nonpos_of_isBarrierSuperharmonic [I.Boundaryless] {u : M → ℝ}
    (hu : IsBarrierSuperharmonic I u) {p : M} (hup : ContMDiffAt I 𝓘(ℝ) 2 u p) :
    laplaceBeltrami I u p ≤ 0 := by
  let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg_sm, hgp, hge, hglap⟩ := hu.2 p ε hε
  have hle : laplaceBeltrami I u p ≤ laplaceBeltrami I g p :=
    TauCeti.Manifold.laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE
      hup hg_sm BoundarylessManifold.isInteriorPoint hge hgp.symm
  linarith

/-- For a `C²` function, Calabi barrier-superharmonicity is equivalent to `Δ u ≤ 0` everywhere. -/
theorem isBarrierSuperharmonic_iff_laplaceBeltrami_nonpos [I.Boundaryless] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    IsBarrierSuperharmonic I u ↔ ∀ x : M, laplaceBeltrami I u x ≤ 0 :=
  ⟨fun h x ↦ laplaceBeltrami_nonpos_of_isBarrierSuperharmonic h (hu x),
    isBarrierSuperharmonic_of_contMDiff_laplaceBeltrami_nonpos hu⟩

/-- Positive scalar multiplication preserves barrier-superharmonicity. -/
theorem IsBarrierSuperharmonic.smul_pos {u : M → ℝ}
    (hu : IsBarrierSuperharmonic I u) {c : ℝ} (hc : 0 < c) :
    IsBarrierSuperharmonic I (c • u) := by
  refine ⟨continuous_const.mul hu.1, fun p ε hε ↦ ?_⟩
  obtain ⟨g, hg_sm, hgp, hge, hglap⟩ := hu.2 p (ε / c) (div_pos hε hc)
  refine ⟨c • g, contMDiffAt_const.mul hg_sm, by simp [hgp], ?_, ?_⟩
  · filter_upwards [hge] with x hx
    exact mul_le_mul_of_nonneg_left hx hc.le
  · let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [laplaceBeltrami_smul_of_contMDiffAt I c hg_sm]
    exact (mul_le_mul_of_nonneg_left hglap hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

/-- Adding a constant preserves barrier-superharmonicity. -/
theorem IsBarrierSuperharmonic.add_const {u : M → ℝ}
    (hu : IsBarrierSuperharmonic I u) (c : ℝ) :
    IsBarrierSuperharmonic I (fun x ↦ u x + c) := by
  refine ⟨hu.1.add continuous_const, fun p ε hε ↦ ?_⟩
  obtain ⟨g, hg_sm, hgp, hge, hglap⟩ := hu.2 p ε hε
  refine ⟨fun x ↦ g x + c, hg_sm.add contMDiffAt_const, by simp [hgp], ?_, ?_⟩
  · filter_upwards [hge] with x hx
    linarith
  · let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [I.laplaceBeltrami_add_const g c p]
    exact hglap

/-- Subtracting a constant preserves barrier-superharmonicity. -/
theorem IsBarrierSuperharmonic.sub_const {u : M → ℝ}
    (hu : IsBarrierSuperharmonic I u) (c : ℝ) :
    IsBarrierSuperharmonic I (fun x ↦ u x - c) := by
  simpa only [sub_eq_add_neg] using IsBarrierSuperharmonic.add_const hu (-c)

end BarrierEquivalence

/-! ### 2. Parabolicity and the Positive-Harmonic Liouville Property -/

section ParabolicityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth boundaryless Riemannian manifold `(M, g)` is **parabolic** if every strictly positive
barrier-superharmonic function on `M` is constant. -/
@[expose] def IsParabolic : Prop :=
  ∀ u : M → ℝ, IsBarrierSuperharmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y

/-- A smooth boundaryless Riemannian manifold `(M, g)` satisfies the **positive-harmonic Liouville
property** if every strictly positive `C²` harmonic function on `M` is constant. -/
@[expose] def HasPositiveHarmonicLiouville : Prop :=
  ∀ u : M → ℝ, IsHarmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y

/-- Definitional unfolding of `TauCeti.Manifold.IsParabolic`. -/
theorem isParabolic_def :
    IsParabolic I M =
      (∀ u : M → ℝ, IsBarrierSuperharmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y) :=
  rfl

/-- Characterization of `TauCeti.Manifold.IsParabolic`. -/
@[simp, grind =]
theorem isParabolic_iff :
    IsParabolic I M ↔
      ∀ u : M → ℝ, IsBarrierSuperharmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y :=
  Iff.rfl

/-- Definitional unfolding of `TauCeti.Manifold.HasPositiveHarmonicLiouville`. -/
theorem hasPositiveHarmonicLiouville_def :
    HasPositiveHarmonicLiouville I M =
      (∀ u : M → ℝ, IsHarmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y) :=
  rfl

/-- Characterization of `TauCeti.Manifold.HasPositiveHarmonicLiouville`. -/
@[simp, grind =]
theorem hasPositiveHarmonicLiouville_iff :
    HasPositiveHarmonicLiouville I M ↔
      ∀ u : M → ℝ, IsHarmonic I u → (∀ x : M, 0 < u x) → ∀ x y : M, u x = u y :=
  Iff.rfl

variable {I M}

/-- Characterization of non-parabolicity: existence of a strictly positive nonconstant
barrier-superharmonic function. -/
theorem not_isParabolic_iff :
    ¬ IsParabolic I M ↔
      ∃ u : M → ℝ, IsBarrierSuperharmonic I u ∧ (∀ x : M, 0 < u x) ∧ ∃ x y : M, u x ≠ u y := by
  simp [IsParabolic]

/-- A manifold admitting a strictly positive nonconstant barrier-superharmonic function is
non-parabolic. -/
theorem not_isParabolic_of_isBarrierSuperharmonic {u : M → ℝ}
    (hu : IsBarrierSuperharmonic I u) (hpos : ∀ x : M, 0 < u x)
    (hne : ∃ x y : M, u x ≠ u y) :
    ¬ IsParabolic I M :=
  not_isParabolic_iff.mpr ⟨u, hu, hpos, hne⟩

/-- A manifold admitting a strictly positive nonconstant `C²` harmonic function fails the
positive-harmonic Liouville property. -/
theorem not_hasPositiveHarmonicLiouville_of_isHarmonic {u : M → ℝ}
    (hu : IsHarmonic I u) (hpos : ∀ x : M, 0 < u x) (hne : ∃ x y : M, u x ≠ u y) :
    ¬ HasPositiveHarmonicLiouville I M := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := hne
  exact hxy (h u hu hpos x y)

/-- A manifold admitting a strictly positive nonconstant `C²` harmonic function is
non-parabolic. -/
theorem not_isParabolic_of_isHarmonic {u : M → ℝ} (hu : IsHarmonic I u)
    (hpos : ∀ x : M, 0 < u x) (hne : ∃ x y : M, u x ≠ u y) :
    ¬ IsParabolic I M :=
  not_isParabolic_of_isBarrierSuperharmonic hu.isBarrierSuperharmonic hpos hne

/-- Every parabolic manifold satisfies the positive-harmonic Liouville property. -/
theorem IsParabolic.hasPositiveHarmonicLiouville (hpar : IsParabolic I M) :
    HasPositiveHarmonicLiouville I M := fun u hu hpos x y ↦
  hpar u hu.isBarrierSuperharmonic hpos x y

end ParabolicityDefs

/-! ### 3. Invariance under Isometries, Constant Metric Rescalings, and Homotheties -/

section IsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Pulling back a `C²` harmonic function along a local Riemannian isometry yields a harmonic
function. -/
theorem isHarmonic_comp_isLocalRiemannianIsometry
    [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {u : N → ℝ} (hu : IsHarmonic J u) :
    IsHarmonic I (u ∘ f) := by
  refine ⟨hu.1.comp (hf.contMDiff.of_le (by simp)), fun x ↦ ?_⟩
  rw [hf.laplaceBeltrami_comp (hu.1 (f x)), hu.2 (f x)]

/-- Pulling back a barrier-superharmonic function along a local Riemannian isometry yields a
barrier-superharmonic function. -/
theorem isBarrierSuperharmonic_comp_isLocalRiemannianIsometry
    [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {u : N → ℝ}
    (hu : IsBarrierSuperharmonic J u) :
    IsBarrierSuperharmonic I (u ∘ f) := by
  let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨hu.1.comp hf.contMDiff.continuous, fun p ε hε ↦ ?_⟩
  obtain ⟨g, hg_sm, hgp, hge, hglap⟩ := hu.2 (f p) ε hε
  refine ⟨g ∘ f, hg_sm.comp p (hf.contMDiff.contMDiffAt.of_le (by simp)), hgp, ?_, ?_⟩
  · exact (hf.contMDiff.continuous.continuousAt (x := p)).eventually hge
  · rw [hf.laplaceBeltrami_comp hg_sm]
    exact hglap

/-- Precomposition with a global Riemannian isometry preserves harmonicity. -/
theorem isHarmonic_comp_riemannianIsometry_iff
    [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (u : N → ℝ) :
    IsHarmonic I (u ∘ Φ) ↔ IsHarmonic J u := by
  refine ⟨fun h ↦ ?_, isHarmonic_comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry⟩
  have heq : u = (u ∘ Φ) ∘ Φ.symm := by ext y; simp
  rw [heq]
  exact isHarmonic_comp_isLocalRiemannianIsometry Φ.symm.isLocalRiemannianIsometry h

/-- Precomposition with a global Riemannian isometry preserves barrier-superharmonicity. -/
theorem isBarrierSuperharmonic_comp_riemannianIsometry_iff
    [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (u : N → ℝ) :
    IsBarrierSuperharmonic I (u ∘ Φ) ↔ IsBarrierSuperharmonic J u := by
  refine ⟨fun h ↦ ?_,
    isBarrierSuperharmonic_comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry⟩
  have heq : u = (u ∘ Φ) ∘ Φ.symm := by ext y; simp
  rw [heq]
  exact isBarrierSuperharmonic_comp_isLocalRiemannianIsometry Φ.symm.isLocalRiemannianIsometry h

/-- Parabolicity is invariant under global Riemannian isometries. -/
theorem isParabolic_iff_of_riemannianIsometry
    [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    IsParabolic I M ↔ IsParabolic J N := by
  constructor
  · intro hM u hu hpos y₁ y₂
    have hu' := (isBarrierSuperharmonic_comp_riemannianIsometry_iff Φ u).mpr hu
    have hxy := hM (u ∘ Φ) hu' (fun x ↦ hpos (Φ x)) (Φ.symm y₁) (Φ.symm y₂)
    simpa using hxy
  · intro hN u hu hpos x₁ x₂
    have hu' := (isBarrierSuperharmonic_comp_riemannianIsometry_iff Φ.symm u).mpr hu
    have hxy := hN (u ∘ Φ.symm) hu' (fun y ↦ hpos (Φ.symm y)) (Φ x₁) (Φ x₂)
    simpa using hxy

/-- The positive-harmonic Liouville property is invariant under global Riemannian isometries. -/
theorem hasPositiveHarmonicLiouville_iff_of_riemannianIsometry
    [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    HasPositiveHarmonicLiouville I M ↔ HasPositiveHarmonicLiouville J N := by
  constructor
  · intro hM u hu hpos y₁ y₂
    have hu' := (isHarmonic_comp_riemannianIsometry_iff Φ u).mpr hu
    have hxy := hM (u ∘ Φ) hu' (fun x ↦ hpos (Φ x)) (Φ.symm y₁) (Φ.symm y₂)
    simpa using hxy
  · intro hN u hu hpos x₁ x₂
    have hu' := (isHarmonic_comp_riemannianIsometry_iff Φ.symm u).mpr hu
    have hxy := hN (u ∘ Φ.symm) hu' (fun y ↦ hpos (Φ.symm y)) (Φ x₁) (Φ x₂)
    simpa using hxy

end IsometryInvariance

section RescalingAndHomothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem laplaceBeltrami_rescale_const_at
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
     laplaceBeltrami I f x) =
      c⁻¹ *
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
           IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
         laplaceBeltrami I f x) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hf' : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) f x := by
    simpa only [one_add_one_eq_two] using hf
  have hY : MDiffAt (T% (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; TauCeti.Manifold.mgradient I f)) x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact (contMDiffAt_mgradient (I := I) (n := 1) hf').mdifferentiableAt one_ne_zero
  have hY' : MDiffAt (T% (c⁻¹ • (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; TauCeti.Manifold.mgradient I f))) x :=
    mdifferentiableAt_const.smul_section hY
  have hgrad : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient I f) =
      c⁻¹ • (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        TauCeti.Manifold.mgradient I f) :=
    funext fun y ↦ g.mgradient_rescale_const hc f y
  dsimp only
  simp only [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def]
  rw [hgrad, g.leviCivitaConnection_rescale_const_apply (by simp) hc hY']
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [(CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const
    c⁻¹ hY]
  simp

private def withMetricOfIsom
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    RiemannianIsometry I I (WithMetric g) M :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  { toDiffeomorph := WithMetric.diffeomorph g ∞
    inner_mfderiv' := fun x v w ↦ by
      rw [WithMetric.inner_def, WithMetric.coe_diffeomorph,
        Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle] }

private theorem coe_withMetricOfIsom
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ⇑(withMetricOfIsom g) = WithMetric.ofWithMetric :=
  WithMetric.coe_diffeomorph ∞

private theorem laplaceBeltrami_withMetric_rescale_const_at
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
    let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    laplaceBeltrami I (φ ∘ (WithMetric.ofWithMetric : WithMetric gc → M))
        (WithMetric.toWithMetric gc x) =
      c⁻¹ * laplaceBeltrami I (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M))
        (WithMetric.toWithMetric g x) := by
  let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have h1 : laplaceBeltrami I (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M))
      (WithMetric.toWithMetric g x) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       laplaceBeltrami I φ x) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hcomp : φ ∘ (WithMetric.ofWithMetric : WithMetric g → M) =
        φ ∘ ⇑(withMetricOfIsom g) := by
      rw [coe_withMetricOfIsom]
    have hpt : (withMetricOfIsom g) (WithMetric.toWithMetric g x) = x := by
      rw [coe_withMetricOfIsom, WithMetric.ofWithMetric_toWithMetric]
    rw [hcomp]
    have hφ' : ContMDiffAt I 𝓘(ℝ) 2 φ ((withMetricOfIsom g) (WithMetric.toWithMetric g x)) := by
      rwa [hpt]
    exact ((withMetricOfIsom g).isLocalRiemannianIsometry.laplaceBeltrami_comp
      (x := WithMetric.toWithMetric g x) hφ').trans (by rw [hpt])
  have h2 : laplaceBeltrami I (φ ∘ (WithMetric.ofWithMetric : WithMetric gc → M))
      (WithMetric.toWithMetric gc x) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gc.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       laplaceBeltrami I φ x) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gc.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hcomp : φ ∘ (WithMetric.ofWithMetric : WithMetric gc → M) =
        φ ∘ ⇑(withMetricOfIsom gc) := by
      rw [coe_withMetricOfIsom]
    have hpt : (withMetricOfIsom gc) (WithMetric.toWithMetric gc x) = x := by
      rw [coe_withMetricOfIsom, WithMetric.ofWithMetric_toWithMetric]
    rw [hcomp]
    have hφ' : ContMDiffAt I 𝓘(ℝ) 2 φ ((withMetricOfIsom gc) (WithMetric.toWithMetric gc x)) := by
      rwa [hpt]
    exact ((withMetricOfIsom gc).isLocalRiemannianIsometry.laplaceBeltrami_comp
      (x := WithMetric.toWithMetric gc x) hφ').trans (by rw [hpt])
  dsimp only [gc] at h2 ⊢
  rw [h2, h1]
  exact laplaceBeltrami_rescale_const_at g hc hφ

/-- Constant positive metric rescaling `c g` preserves harmonicity of functions. -/
theorem isHarmonic_withMetric_rescale_const_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (u : M → ℝ) :
    IsHarmonic I (M := WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)))
        (u ∘ WithMetric.ofWithMetric) ↔
      IsHarmonic I (M := WithMetric g) (u ∘ WithMetric.ofWithMetric) := by
  let _ : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  have hcont_iff :
      ContMDiff I 𝓘(ℝ) 2 (u ∘ (WithMetric.ofWithMetric : WithMetric gc → M)) ↔
        ContMDiff I 𝓘(ℝ) 2 (u ∘ (WithMetric.ofWithMetric : WithMetric g → M)) := by
    constructor <;> intro h
    · exact (h.comp (WithMetric.contMDiff_toWithMetric (g := gc))).comp
        WithMetric.contMDiff_ofWithMetric
    · exact (h.comp (WithMetric.contMDiff_toWithMetric (g := g))).comp
        WithMetric.contMDiff_ofWithMetric
  refine ⟨fun ⟨hsm, hlap⟩ ↦ ?_, fun ⟨hsm, hlap⟩ ↦ ?_⟩
  · have hsm' : ContMDiff I 𝓘(ℝ) 2 (u ∘ (WithMetric.ofWithMetric : WithMetric g → M)) :=
      hcont_iff.mp hsm
    refine ⟨hsm', fun y ↦ ?_⟩
    have huM : ContMDiff I 𝓘(ℝ) 2 u := by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        hsm'.comp (WithMetric.contMDiff_toWithMetric (g := g))
    have hscaled := laplaceBeltrami_withMetric_rescale_const_at g hc (huM y.ofWithMetric)
    dsimp only at hscaled
    rw [WithMetric.toWithMetric_ofWithMetric] at hscaled
    have h0 := hlap (WithMetric.toWithMetric gc y.ofWithMetric)
    rw [hscaled, mul_eq_zero, inv_eq_zero] at h0
    exact h0.resolve_left hc.ne'
  · have hsm' : ContMDiff I 𝓘(ℝ) 2 (u ∘ (WithMetric.ofWithMetric : WithMetric gc → M)) :=
      hcont_iff.mpr hsm
    refine ⟨hsm', fun y ↦ ?_⟩
    have huM : ContMDiff I 𝓘(ℝ) 2 u := by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        hsm.comp (WithMetric.contMDiff_toWithMetric (g := g))
    have hscaled := laplaceBeltrami_withMetric_rescale_const_at g hc (huM y.ofWithMetric)
    dsimp only at hscaled
    rw [WithMetric.toWithMetric_ofWithMetric] at hscaled
    rw [hscaled, hlap (WithMetric.toWithMetric g y.ofWithMetric), mul_zero]

/-- Constant positive metric rescaling `c g` preserves barrier-superharmonicity. -/
theorem isBarrierSuperharmonic_withMetric_rescale_const_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (u : M → ℝ) :
    IsBarrierSuperharmonic I (M := WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)))
        (u ∘ WithMetric.ofWithMetric) ↔
      IsBarrierSuperharmonic I (M := WithMetric g) (u ∘ WithMetric.ofWithMetric) := by
  let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  have hcont_iff :
      Continuous (u ∘ (WithMetric.ofWithMetric : WithMetric gc → M)) ↔
        Continuous (u ∘ (WithMetric.ofWithMetric : WithMetric g → M)) := by
    constructor <;> intro h
    · exact (h.comp (WithMetric.continuous_toWithMetric (g := gc))).comp
        WithMetric.continuous_ofWithMetric
    · exact (h.comp (WithMetric.continuous_toWithMetric (g := g))).comp
        WithMetric.continuous_ofWithMetric
  constructor
  · rintro ⟨huc, hbar⟩
    refine ⟨hcont_iff.mp huc, fun p ε hε ↦ ?_⟩
    obtain ⟨φ, hφ_sm, hφ_eq, hφ_ge, hφ_lap⟩ :=
      hbar (WithMetric.toWithMetric gc p.ofWithMetric) (ε / c) (div_pos hε hc)
    let ψ : M → ℝ := φ ∘ WithMetric.toWithMetric gc
    have hψ_at : ContMDiffAt I 𝓘(ℝ) 2 ψ p.ofWithMetric :=
      hφ_sm.comp p.ofWithMetric ((WithMetric.contMDiff_toWithMetric (k := 2)) p.ofWithMetric)
    refine ⟨ψ ∘ WithMetric.ofWithMetric,
      hψ_at.comp p ((WithMetric.contMDiff_ofWithMetric (k := 2)) p), ?_, ?_, ?_⟩
    · simpa [ψ] using hφ_eq
    · have hmap : Tendsto (fun x : WithMetric g ↦ WithMetric.toWithMetric gc x.ofWithMetric)
          (𝓝 p) (𝓝 (WithMetric.toWithMetric gc p.ofWithMetric)) :=
        (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).continuousAt
      simpa [ψ] using hmap.eventually hφ_ge
    · have hscaled := laplaceBeltrami_withMetric_rescale_const_at g hc hψ_at
      have hcomp : ψ ∘ (WithMetric.ofWithMetric : WithMetric gc → M) = φ := by
        ext q; simp [ψ]
      dsimp only at hscaled
      rw [hcomp, WithMetric.toWithMetric_ofWithMetric] at hscaled
      have hpos : laplaceBeltrami I (ψ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) p =
          c * laplaceBeltrami I φ (WithMetric.toWithMetric gc p.ofWithMetric) := by
        rw [hscaled]
        field_simp [hc.ne']
      rw [hpos]
      exact (mul_le_mul_of_nonneg_left hφ_lap hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')
  · rintro ⟨huc, hbar⟩
    refine ⟨hcont_iff.mpr huc, fun p ε hε ↦ ?_⟩
    obtain ⟨φ, hφ_sm, hφ_eq, hφ_ge, hφ_lap⟩ :=
      hbar (WithMetric.toWithMetric g p.ofWithMetric) (c * ε) (mul_pos hc hε)
    let ψ : M → ℝ := φ ∘ WithMetric.toWithMetric g
    have hψ_at : ContMDiffAt I 𝓘(ℝ) 2 ψ p.ofWithMetric :=
      hφ_sm.comp p.ofWithMetric ((WithMetric.contMDiff_toWithMetric (k := 2)) p.ofWithMetric)
    refine ⟨ψ ∘ WithMetric.ofWithMetric,
      hψ_at.comp p ((WithMetric.contMDiff_ofWithMetric (k := 2)) p), ?_, ?_, ?_⟩
    · simpa [ψ] using hφ_eq
    · have hmap : Tendsto (fun x : WithMetric gc ↦ WithMetric.toWithMetric g x.ofWithMetric)
          (𝓝 p) (𝓝 (WithMetric.toWithMetric g p.ofWithMetric)) :=
        (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).continuousAt
      simpa [ψ] using hmap.eventually hφ_ge
    · have hscaled := laplaceBeltrami_withMetric_rescale_const_at g hc hψ_at
      have hcomp : ψ ∘ (WithMetric.ofWithMetric : WithMetric g → M) = φ := by
        ext q; simp [ψ]
      dsimp only at hscaled
      rw [hcomp, WithMetric.toWithMetric_ofWithMetric] at hscaled
      rw [hscaled]
      calc c⁻¹ * laplaceBeltrami I φ (WithMetric.toWithMetric g p.ofWithMetric)
          ≤ c⁻¹ * (c * ε) := by gcongr
        _ = ε := by field_simp [hc.ne']

/-- Parabolicity is invariant under positive constant metric rescaling. -/
theorem isParabolic_withMetric_rescale_const_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    IsParabolic I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) ↔
      IsParabolic I (WithMetric g) := by
  let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  constructor
  · intro hcpar u hu hpos x y
    let v : M → ℝ := u ∘ WithMetric.toWithMetric g
    have hv_eq : u = v ∘ WithMetric.ofWithMetric := by ext q; simp [v]
    rw [hv_eq] at hu
    have hv_sc := (isBarrierSuperharmonic_withMetric_rescale_const_iff g hc v).mpr hu
    have hxy := hcpar (v ∘ WithMetric.ofWithMetric) hv_sc
      (fun q ↦ hpos (WithMetric.toWithMetric g q.ofWithMetric))
      (WithMetric.toWithMetric gc x.ofWithMetric)
      (WithMetric.toWithMetric gc y.ofWithMetric)
    simp only [v, Function.comp_apply, WithMetric.toWithMetric_ofWithMetric] at hxy
    exact hxy
  · intro hpar u hu hpos x y
    let v : M → ℝ := u ∘ WithMetric.toWithMetric gc
    have hv_eq : u = v ∘ WithMetric.ofWithMetric := by ext q; simp [v]
    rw [hv_eq] at hu
    have hv_sc := (isBarrierSuperharmonic_withMetric_rescale_const_iff g hc v).mp hu
    have hxy := hpar (v ∘ WithMetric.ofWithMetric) hv_sc
      (fun q ↦ hpos (WithMetric.toWithMetric gc q.ofWithMetric))
      (WithMetric.toWithMetric g x.ofWithMetric)
      (WithMetric.toWithMetric g y.ofWithMetric)
    simp only [v, Function.comp_apply, WithMetric.toWithMetric_ofWithMetric] at hxy
    exact hxy

/-- The positive-harmonic Liouville property is invariant under positive constant metric
rescaling. -/
theorem hasPositiveHarmonicLiouville_withMetric_rescale_const_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    HasPositiveHarmonicLiouville I
        (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) ↔
      HasPositiveHarmonicLiouville I (WithMetric g) := by
  let gc := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  constructor
  · intro hcpar u hu hpos x y
    let v : M → ℝ := u ∘ WithMetric.toWithMetric g
    have hv_eq : u = v ∘ WithMetric.ofWithMetric := by ext q; simp [v]
    rw [hv_eq] at hu
    have hv_h := (isHarmonic_withMetric_rescale_const_iff g hc v).mpr hu
    have hxy := hcpar (v ∘ WithMetric.ofWithMetric) hv_h
      (fun q ↦ hpos (WithMetric.toWithMetric g q.ofWithMetric))
      (WithMetric.toWithMetric gc x.ofWithMetric)
      (WithMetric.toWithMetric gc y.ofWithMetric)
    simp only [v, Function.comp_apply, WithMetric.toWithMetric_ofWithMetric] at hxy
    exact hxy
  · intro hpar u hu hpos x y
    let v : M → ℝ := u ∘ WithMetric.toWithMetric gc
    have hv_eq : u = v ∘ WithMetric.ofWithMetric := by ext q; simp [v]
    rw [hv_eq] at hu
    have hv_h := (isHarmonic_withMetric_rescale_const_iff g hc v).mp hu
    have hxy := hpar (v ∘ WithMetric.ofWithMetric) hv_h
      (fun q ↦ hpos (WithMetric.toWithMetric gc q.ofWithMetric))
      (WithMetric.toWithMetric g x.ofWithMetric)
      (WithMetric.toWithMetric g y.ofWithMetric)
    simp only [v, Function.comp_apply, WithMetric.toWithMetric_ofWithMetric] at hxy
    exact hxy

section Homothety

private def homothetyFromWithMetricIsom
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * gM.inner x v w) :
    RiemannianIsometry I J
      (WithMetric (gM.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) N :=
  let gc := gM.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  { toDiffeomorph := (WithMetric.diffeomorph gc ∞).trans Φ
    inner_mfderiv' := fun x v w ↦ by
      have hx : MDifferentiableAt I J Φ x.ofWithMetric :=
        (Φ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      have hof : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric gc → M) x :=
        (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt one_ne_zero
      have hcoe : ⇑((WithMetric.diffeomorph gc ∞).trans Φ) =
          (Φ : M → N) ∘ WithMetric.ofWithMetric := by
        ext q
        change Φ ((WithMetric.diffeomorph gc ∞) q) = Φ q.ofWithMetric
        rw [WithMetric.coe_diffeomorph]
      rw [hcoe, mfderiv_comp_apply x hx hof, mfderiv_comp_apply x hx hof, hΦ,
        WithMetric.inner_def (g := gc) x v w,
        Bundle.ContMDiffRiemannianMetric.rescale_inner] }

private theorem coe_homothetyFromWithMetricIsom
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * gM.inner x v w) :
    ⇑(homothetyFromWithMetricIsom gM Φ hc hΦ) = (Φ : M → N) ∘ WithMetric.ofWithMetric := by
  ext q
  change Φ ((WithMetric.diffeomorph _ ∞) q) = Φ q.ofWithMetric
  rw [WithMetric.coe_diffeomorph]

private def withMetricToBundleSelfIsom
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hgM : ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = gM.inner x v w) :
    RiemannianIsometry I I (WithMetric gM) M where
  toDiffeomorph := WithMetric.diffeomorph gM ∞
  inner_mfderiv' x v w := by
    rw [WithMetric.inner_def, WithMetric.coe_diffeomorph, hgM]

private theorem coe_withMetricToBundleSelfIsom
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hgM : ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = gM.inner x v w) :
    ⇑(withMetricToBundleSelfIsom gM hgM) = WithMetric.ofWithMetric :=
  WithMetric.coe_diffeomorph ∞

omit [FiniteDimensional ℝ E] in
private theorem exists_contMDiffRiemannianMetric_of_bundle
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [hM : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = gM.inner x v w := by
  obtain ⟨g₀, hg₀_sm, hg₀_eq⟩ := hM.exists_contMDiff
  refine ⟨⟨g₀, fun b v w ↦ by rw [← hg₀_eq, ← hg₀_eq, real_inner_comm],
    fun b v hv ↦ by rw [← hg₀_eq]; exact real_inner_self_pos.2 hv,
    fun b ↦ by
      have hset : {v : TangentSpace I b | g₀ b v v < 1} =
          {v : TangentSpace I b |
            (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner b v v < 1} := by
        ext v
        simp only [Set.mem_ofPred_eq, ← hg₀_eq b v v]
        rfl
      rw [hset]
      exact (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).isVonNBounded b,
    hg₀_sm⟩, hg₀_eq⟩

private theorem exists_homothety_factorization
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * inner ℝ v w) :
    ∃ (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (Φ₁ : RiemannianIsometry I I (WithMetric gM) M)
      (Φ₂ : RiemannianIsometry I J
        (WithMetric (gM.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))) N),
      ⇑Φ₁ = WithMetric.ofWithMetric ∧
      ⇑Φ₂ = (Φ : M → N) ∘ WithMetric.ofWithMetric := by
  obtain ⟨gM, hgM⟩ := exists_contMDiffRiemannianMetric_of_bundle (I := I) (M := M)
  have hΦ' : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * gM.inner x v w := fun x v w ↦
    (hΦ x v w).trans (by rw [hgM])
  exact ⟨gM, withMetricToBundleSelfIsom gM hgM, homothetyFromWithMetricIsom gM Φ hc hΦ',
    coe_withMetricToBundleSelfIsom gM hgM, coe_homothetyFromWithMetricIsom gM Φ hc hΦ'⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Precomposition with a smooth homothety (`⟨dΦ v, dΦ w⟩ = c ⟨v, w⟩`, `c > 0`) preserves
harmonicity. -/
theorem isHarmonic_comp_homothety_iff (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * inner ℝ v w)
    (u : N → ℝ) :
    IsHarmonic I (u ∘ Φ) ↔ IsHarmonic J u := by
  obtain ⟨gM, Φ₁, Φ₂, hΦ₁, hΦ₂⟩ := exists_homothety_factorization Φ hc hΦ
  have h1 := (isHarmonic_comp_riemannianIsometry_iff Φ₁ (u ∘ Φ)).symm
  have h3 := isHarmonic_comp_riemannianIsometry_iff Φ₂ u
  rw [hΦ₁] at h1
  rw [hΦ₂] at h3
  exact h1.trans ((isHarmonic_withMetric_rescale_const_iff gM hc (u ∘ Φ)).symm.trans h3)

/-- Precomposition with a smooth homothety (`⟨dΦ v, dΦ w⟩ = c ⟨v, w⟩`, `c > 0`) preserves
barrier-superharmonicity. -/
theorem isBarrierSuperharmonic_comp_homothety_iff
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * inner ℝ v w)
    (u : N → ℝ) :
    IsBarrierSuperharmonic I (u ∘ Φ) ↔ IsBarrierSuperharmonic J u := by
  obtain ⟨gM, Φ₁, Φ₂, hΦ₁, hΦ₂⟩ := exists_homothety_factorization Φ hc hΦ
  have h1 := (isBarrierSuperharmonic_comp_riemannianIsometry_iff Φ₁ (u ∘ Φ)).symm
  have h3 := isBarrierSuperharmonic_comp_riemannianIsometry_iff Φ₂ u
  rw [hΦ₁] at h1
  rw [hΦ₂] at h3
  exact h1.trans
    ((isBarrierSuperharmonic_withMetric_rescale_const_iff gM hc (u ∘ Φ)).symm.trans h3)

/-- Parabolicity is invariant under smooth homotheties (`⟨dΦ v, dΦ w⟩ = c ⟨v, w⟩`, `c > 0`). -/
theorem isParabolic_iff_of_homothety
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * inner ℝ v w) :
    IsParabolic I M ↔ IsParabolic J N := by
  obtain ⟨gM, Φ₁, Φ₂, -, -⟩ := exists_homothety_factorization Φ hc hΦ
  exact (isParabolic_iff_of_riemannianIsometry Φ₁).symm.trans <|
    (isParabolic_withMetric_rescale_const_iff gM hc).symm.trans
      (isParabolic_iff_of_riemannianIsometry Φ₂)

/-- The positive-harmonic Liouville property is invariant under smooth homotheties. -/
theorem hasPositiveHarmonicLiouville_iff_of_homothety
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Φ x v) (mfderiv I J Φ x w) = c * inner ℝ v w) :
    HasPositiveHarmonicLiouville I M ↔ HasPositiveHarmonicLiouville J N := by
  obtain ⟨gM, Φ₁, Φ₂, -, -⟩ := exists_homothety_factorization Φ hc hΦ
  exact (hasPositiveHarmonicLiouville_iff_of_riemannianIsometry Φ₁).symm.trans <|
    (hasPositiveHarmonicLiouville_withMetric_rescale_const_iff gM hc).symm.trans
      (hasPositiveHarmonicLiouville_iff_of_riemannianIsometry Φ₂)

end Homothety

end RescalingAndHomothety

/-! ### 4. Canonical Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Every compact, connected, smooth boundaryless Riemannian manifold is parabolic. -/
theorem isParabolic_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsParabolic I M := by
  intro u hu _ x y
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨x, Set.mem_univ x⟩ hu.1.continuousOn
  have hmin : ∀ z : M, 0 ≤ u z - u x₀ := fun z ↦ sub_nonneg.mpr (hx₀ (Set.mem_univ z))
  have hzero := TauCeti.eq_zero_of_isBarrierSuperharmonic_of_nonneg (I := I)
    (IsBarrierSuperharmonic.sub_const hu (u x₀)) hmin (sub_self (u x₀))
  linarith [hzero x, hzero y]

private lemma isBarrierSuperharmonic_real_concave_on_Icc
    {u : ℝ → ℝ} (hu : IsBarrierSuperharmonic 𝓘(ℝ, ℝ) u) {a b : ℝ} (hab : a < b) :
    ∀ x ∈ Icc a b, ((b - x) * u a + (x - a) * u b) / (b - a) ≤ u x := by
  let L : ℝ → ℝ := fun x ↦ ((b - x) * u a + (x - a) * u b) / (b - a)
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  have hba : 0 < b - a := sub_pos.mpr hab
  let δ : ℝ := (L x₀ - u x₀) / (2 * ((b - a) ^ 2 + 1))
  have hδ : 0 < δ := by
    have : 0 < L x₀ - u x₀ := sub_pos.mpr hlt
    positivity
  let w : ℝ → ℝ := fun x ↦ u x - L x + δ * (x - a) * (b - x)
  have hw_cont : Continuous w := by
    have hL : Continuous L := by fun_prop
    exact (hu.1.sub hL).add (by fun_prop)
  have hwx₀ : w x₀ < 0 := by
    have hquad : (x₀ - a) * (b - x₀) ≤ (b - a) ^ 2 := by
      have h1 : 0 ≤ x₀ - a := sub_nonneg.mpr hx₀.1
      have h2 : 0 ≤ b - x₀ := sub_nonneg.mpr hx₀.2
      nlinarith [show x₀ - a ≤ b - a by linarith, show b - x₀ ≤ b - a by linarith]
    have hmul : δ * (x₀ - a) * (b - x₀) ≤ (L x₀ - u x₀) / 2 := by
      calc δ * (x₀ - a) * (b - x₀)
          = δ * ((x₀ - a) * (b - x₀)) := by ring
        _ ≤ δ * ((b - a) ^ 2 + 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = (L x₀ - u x₀) / 2 := by
            dsimp [δ]; field_simp
    dsimp [w]
    linarith
  obtain ⟨p, hp_mem, hp_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₀, hx₀⟩ hw_cont.continuousOn
  have hwp_neg : w p < 0 := (hp_min hx₀).trans_lt hwx₀
  have hpa : p ≠ a := fun h ↦ by
    have hwa : w a = 0 := by dsimp [w, L]; field_simp [hba.ne']; ring
    linarith [h ▸ hwp_neg]
  have hpb : p ≠ b := fun h ↦ by
    have hwb : w b = 0 := by dsimp [w, L]; field_simp [hba.ne']; ring
    linarith [h ▸ hwp_neg]
  have hp_ioo : p ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hp_mem.1 hpa.symm, lt_of_le_of_ne hp_mem.2 hpb⟩
  have hp_min_loc : IsLocalMin w p :=
    Filter.eventually_of_mem (Icc_mem_nhds hp_ioo.1 hp_ioo.2) fun y hy ↦ hp_min hy
  obtain ⟨g, hg_sm, hgp, hge, hglap⟩ := hu.2 p δ hδ
  let q : ℝ → ℝ := fun x ↦ L x - δ * (x - a) * (b - x)
  have hq_cd : ContDiff ℝ 2 q := by
    have hL : ContDiff ℝ 2 L := by
      dsimp [L]
      exact (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        ((contDiff_id.sub contDiff_const).mul contDiff_const)).div_const (b - a)
    exact hL.sub (((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id)))
  have hq_lap : laplaceBeltrami 𝓘(ℝ, ℝ) q p = 2 * δ := by
    rw [laplaceBeltrami_eq_laplacian hq_cd p]
    let c₀ : ℝ := (a + b) / 2 - (u b - u a) / (2 * δ * (b - a))
    let k₀ : ℝ := (b * u a - a * u b) / (b - a) + δ * a * b - δ * c₀ ^ 2
    have hq_quad : q = (fun x : ℝ ↦ δ * ‖x + (-c₀)‖ ^ 2) + fun _ : ℝ ↦ k₀ := by
      ext x
      change q x = δ * ‖x + (-c₀)‖ ^ 2 + k₀
      rw [Real.norm_eq_abs, sq_abs]
      dsimp [q, L, c₀, k₀]
      field_simp [hba.ne', hδ.ne']
      ring
    have hcd1 : ContDiff ℝ 2 (fun x : ℝ ↦ ‖x + (-c₀)‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
    have hcd2 : ContDiff ℝ 2 (fun x : ℝ ↦ δ * ‖x + (-c₀)‖ ^ 2) :=
      contDiff_const.mul hcd1
    have hcd1_at : ContDiffAt ℝ 2 (fun x : ℝ ↦ ‖x + (-c₀)‖ ^ 2) p := hcd1.contDiffAt
    have hcd2_at : ContDiffAt ℝ 2 (fun x : ℝ ↦ δ * ‖x + (-c₀)‖ ^ 2) p := hcd2.contDiffAt
    have hconst_at : ContDiffAt ℝ 2 (fun _ : ℝ ↦ k₀) p := contDiff_const.contDiffAt
    rw [hq_quad, hcd2_at.laplacian_add hconst_at]
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero]
    change Laplacian.laplacian (δ • fun x : ℝ ↦ ‖x + (-c₀)‖ ^ 2) p = 2 * δ
    rw [InnerProductSpace.laplacian_smul δ hcd1_at,
      TauCeti.laplacian_comp_add_right (fun x : ℝ ↦ ‖x‖ ^ 2) (-c₀)]
    simp; ring
  have hq_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 (fun x ↦ q x + (g p - q p)) p :=
    hq_cd.contMDiff.contMDiffAt.add contMDiffAt_const
  have hle_ev : (fun x ↦ q x + (g p - q p)) ≤ᶠ[𝓝 p] g := by
    filter_upwards [hge, hp_min_loc] with y hy_ge hy_min
    have hwp_eq : w p = g p - q p := by dsimp [w, q]; rw [hgp]; ring
    have hwy_le : w y ≤ g y - q y := by dsimp [w, q]; linarith
    linarith
  have hle : laplaceBeltrami 𝓘(ℝ, ℝ) (fun x ↦ q x + (g p - q p)) p ≤
      laplaceBeltrami 𝓘(ℝ, ℝ) g p :=
    TauCeti.Manifold.laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE
      hq_at hg_sm BoundarylessManifold.isInteriorPoint hle_ev (by ring)
  rw [𝓘(ℝ, ℝ).laplaceBeltrami_add_const q (g p - q p) p, hq_lap] at hle
  linarith

private lemma isParabolic_real_le
    {u : ℝ → ℝ} (hu : IsBarrierSuperharmonic 𝓘(ℝ, ℝ) u) (hpos : ∀ x : ℝ, 0 < u x)
    {x y : ℝ} (hxy : x ≤ y) :
    u x = u y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  have hle : u x ≤ u y := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let N : ℝ := max (y + 1) (x + (y - x) * |u x| / ε + 1)
    have hxN : x < N := by
      have : y + 1 ≤ N := le_max_left _ _
      linarith
    have hy_mem : y ∈ Icc x N := ⟨hlt.le, by have : y + 1 ≤ N := le_max_left _ _; linarith⟩
    have hconc := isBarrierSuperharmonic_real_concave_on_Icc hu hxN y hy_mem
    have hN_pos : 0 < N - x := sub_pos.mpr hxN
    have hlow : ((N - y) * u x) / (N - x) < u y := by
      have hterm : 0 < ((y - x) * u N) / (N - x) :=
        div_pos (mul_pos (sub_pos.mpr hlt) (hpos N)) hN_pos
      have hadd : ((N - y) * u x) / (N - x) + ((y - x) * u N) / (N - x) ≤ u y := by
        simpa [add_div] using hconc
      linarith
    have hclose : (y - x) * u x / (N - x) < ε := by
      have hN_big : (y - x) * |u x| / ε < N - x := by
        have : x + (y - x) * |u x| / ε + 1 ≤ N := le_max_right _ _
        linarith
      have hux_pos : 0 < u x := hpos x
      rw [abs_of_pos hux_pos] at hN_big
      calc (y - x) * u x / (N - x)
          < (y - x) * u x / ((y - x) * u x / ε) := by
            exact div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hlt) hux_pos)
              (div_pos (mul_pos (sub_pos.mpr hlt) hux_pos) hε) hN_big
        _ = ε := by
            have hne : (y - x) * u x ≠ 0 := (mul_pos (sub_pos.mpr hlt) hux_pos).ne'
            field_simp [hne, hε.ne']
    have heq : u x - (y - x) * u x / (N - x) = (N - y) * u x / (N - x) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  have hge : u y ≤ u x := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let A : ℝ := min (x - 1) (y - (y - x) * |u y| / ε - 1)
    have hAy : A < y := by
      have : A ≤ x - 1 := min_le_left _ _
      linarith
    have hx_mem : x ∈ Icc A y := ⟨by have : A ≤ x - 1 := min_le_left _ _; linarith, hlt.le⟩
    have hconc := isBarrierSuperharmonic_real_concave_on_Icc hu hAy x hx_mem
    have hyA_pos : 0 < y - A := sub_pos.mpr hAy
    have hlow : ((x - A) * u y) / (y - A) < u x := by
      have hterm : 0 < ((y - x) * u A) / (y - A) :=
        div_pos (mul_pos (sub_pos.mpr hlt) (hpos A)) hyA_pos
      have hadd : ((y - x) * u A) / (y - A) + ((x - A) * u y) / (y - A) ≤ u x := by
        simpa [add_div] using hconc
      linarith
    have hclose : (y - x) * u y / (y - A) < ε := by
      have hA_big : (y - x) * |u y| / ε < y - A := by
        have : A ≤ y - (y - x) * |u y| / ε - 1 := min_le_right _ _
        linarith
      have huy_pos : 0 < u y := hpos y
      rw [abs_of_pos huy_pos] at hA_big
      calc (y - x) * u y / (y - A)
          < (y - x) * u y / ((y - x) * u y / ε) := by
            exact div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hlt) huy_pos)
              (div_pos (mul_pos (sub_pos.mpr hlt) huy_pos) hε) hA_big
        _ = ε := by
            have hne : (y - x) * u y ≠ 0 := (mul_pos (sub_pos.mpr hlt) huy_pos).ne'
            field_simp [hne, hε.ne']
    have heq : u y - (y - x) * u y / (y - A) = (x - A) * u y / (y - A) := by
      field_simp [hyA_pos.ne']
      ring
    linarith
  exact le_antisymm hle hge

/-- The Euclidean real line `ℝ` is parabolic. -/
theorem isParabolic_real : IsParabolic 𝓘(ℝ, ℝ) ℝ := by
  intro u hu hpos x y
  rcases le_total x y with hxy | hyx
  · exact isParabolic_real_le hu hpos hxy
  · exact (isParabolic_real_le hu hpos hyx).symm

/-- Sharpness witness: for every dimension `n ≥ 3`, Euclidean space `EuclideanSpace ℝ (Fin n)`
is non-parabolic via the positive smooth superharmonic function
`u(x) = (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)`. -/
theorem not_isParabolic_euclideanSpace_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsParabolic 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (f x) ^ (-1 / 2 : ℝ)
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by dsimp [f]; positivity
  have hf_ne : ∀ x, f x ≠ 0 := fun x ↦ (hf_pos x).ne'
  have hf_cd : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_norm_sq ℝ)
  have hu_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2 u := by
    rw [contMDiff_iff_contDiff]
    exact (hf_cd.of_le (by simp)).rpow_const_of_ne (p := (-1 / 2 : ℝ)) hf_ne
  have hu_pos : ∀ x, 0 < u x := fun x ↦ Real.rpow_pos_of_pos (hf_pos x) _
  have hgrad_f : ∀ x, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x‖ ^ 2 = 4 * ‖x‖ ^ 2 := fun x ↦ by
    have hfd : HasFDerivAt f ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [f, two_smul] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add (1 : ℝ)
    have hgr : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x =
        (NormedSpace.fromTangentSpace x).symm ((2 : ℝ) • x) := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_mgradient, mvfderiv_eq_fderiv, hfd.fderiv]
      change (2 : ℝ) * inner ℝ x (NormedSpace.fromTangentSpace x v) =
        inner ℝ ((NormedSpace.fromTangentSpace x).symm ((2 : ℝ) • x)) v
      rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
        real_inner_smul_left]
    rw [hgr, norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
      Real.sq_sqrt (sq_nonneg _), norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hlap_f : ∀ x, laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x = 2 * (n : ℝ) := fun x ↦ by
    have h2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) :=
      contDiff_norm_sq ℝ (n := 2)
    have heq : f = (fun _ ↦ (1 : ℝ)) + fun y ↦ ‖y‖ ^ 2 := rfl
    rw [heq, laplaceBeltrami_add 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) contDiff_const.contMDiff
        h2.contMDiff x,
      laplaceBeltrami_const, zero_add, laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
  have hlap_u : ∀ x, laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x ≤ 0 := fun x ↦ by
    have hrpow := laplaceBeltrami_rpow 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (hf_cd.contMDiff.of_le (by simp)) hf_ne (-1 / 2 : ℝ) x
    change laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x = _ at hrpow
    rw [hrpow, hlap_f x, hgrad_f x]
    have hpow_rel : (f x) ^ ((-1 / 2 : ℝ) - 1) = (f x) * (f x) ^ ((-1 / 2 : ℝ) - 2) := by
      have h0 := Real.rpow_add (hf_pos x) 1 ((-1 / 2 : ℝ) - 2)
      rw [Real.rpow_one] at h0
      rw [← h0]
      congr 1
      ring
    rw [hpow_rel]
    have hpos_pow : 0 < (f x) ^ ((-1 / 2 : ℝ) - 2) := Real.rpow_pos_of_pos (hf_pos x) _
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff : -(n : ℝ) * (1 + ‖x‖ ^ 2) + 3 * ‖x‖ ^ 2 ≤ 0 := by
      have hmul : 3 * ‖x‖ ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hn_real (sq_nonneg _)
      linarith
    calc (-1 / 2 : ℝ) * (f x * f x ^ ((-1 / 2 : ℝ) - 2)) * (2 * (n : ℝ)) +
          (-1 / 2 : ℝ) * ((-1 / 2 : ℝ) - 1) * f x ^ ((-1 / 2 : ℝ) - 2) * (4 * ‖x‖ ^ 2)
        = (-(n : ℝ) * f x + 3 * ‖x‖ ^ 2) * f x ^ ((-1 / 2 : ℝ) - 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeff hpos_pow.le
  refine not_isParabolic_of_isBarrierSuperharmonic
    (isBarrierSuperharmonic_of_contMDiff_laplaceBeltrami_nonpos hu_cd hlap_u) hu_pos ?_
  have hn0 : 0 < n := by omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ 1
  refine ⟨0, e₀, fun h0 ↦ ?_⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hfe : f e₀ = 2 := by
    have he_norm : ‖e₀‖ = 1 := by simp [e₀]
    dsimp [f]
    rw [he_norm]
    norm_num
  have hpow : (1 : ℝ) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa [u, hf0, hfe] using h0
  rw [Real.one_rpow] at hpow
  have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hpow
  have h2_eq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ (2 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.one_rpow, h2_eq] at hsq
  norm_num at hsq

/-- Concrete sharpness witness in dimension `3`: `EuclideanSpace ℝ (Fin 3)` is non-parabolic. -/
theorem not_isParabolic_euclideanSpace_three :
    ¬ IsParabolic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  not_isParabolic_euclideanSpace_of_three_le le_rfl

end Witnesses

end TauCeti.Manifold

end
