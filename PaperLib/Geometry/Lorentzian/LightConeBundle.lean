/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.RegularValue

import PaperLib.Geometry.Manifold.IteratedTangent
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Past Light Cone Bundles and Celestial Sphere Bundles on Spacetimes

This module develops the intrinsic geometry of past light cone bundles (PLCB), past celestial
sphere bundles (PCSB), their global product factorization, and their regular-level embedded
submanifold structure inside the tangent bundle on smooth time-oriented Lorentzian manifolds:

* Past-directed causal and lightlike tangent vectors (`LorentzianGeometry.IsPastCausalVector`,
  `LorentzianGeometry.IsPastLightlikeVector`), scaling invariance, and reverse Cauchy--Schwarz.
* The past light cone bundle `LorentzianGeometry.pastLightConeBundle` (`PastLightConeBundle`) and
  past celestial sphere bundle `LorentzianGeometry.pastCelestialSphereBundle`
  (`PastCelestialSphereBundle`) associated with a time orientation `τ` on `(M, g)`.
* Global and fiberwise homeomorphisms `LorentzianGeometry.pastLightConeBundleHomeomorph` and
  `LorentzianGeometry.pastLightConeFiberHomeomorph` realizing `ℝ>0 × CSM ≃ₜ PLCB`.
* Smoothness, regular-value / submersion surjectivity, and codimension-1 / codimension-2 embedded
  submanifold theorems (`LorentzianGeometry.isOpen_pastHalfSpaceBundle`,
  `LorentzianGeometry.contMDiff_nullQuadraticForm`,
  `LorentzianGeometry.surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle`,
  `LorentzianGeometry.isEmbeddedSubmanifold_pastLightConeBundle`,
  `LorentzianGeometry.surjective_mfderiv_celestialConstraintMap_of_mem_pastCelestialSphereBundle`,
  `LorentzianGeometry.isRegularValue_celestialConstraintMap`,
  `LorentzianGeometry.isEmbeddedSubmanifold_pastCelestialSphereBundle`).

## Main declarations

* `LorentzianGeometry.IsPastCausalVector`, `LorentzianGeometry.IsPastLightlikeVector`
* `LorentzianGeometry.pastLightCone`, `LorentzianGeometry.pastLightConeBundle`,
  `LorentzianGeometry.PastLightConeFiber`, `LorentzianGeometry.PastLightConeBundle`
* `LorentzianGeometry.pastCelestialSphere`, `LorentzianGeometry.pastCelestialSphereBundle`,
  `LorentzianGeometry.PastCelestialSphereFiber`, `LorentzianGeometry.PastCelestialSphereBundle`
* `LorentzianGeometry.pastLightConeFiberHomeomorph`,
  `LorentzianGeometry.pastLightConeBundleHomeomorph`
* `LorentzianGeometry.nullQuadraticForm`, `LorentzianGeometry.timePairingForm`,
  `LorentzianGeometry.celestialConstraintMap`, `LorentzianGeometry.pastHalfSpaceBundle`,
  `LorentzianGeometry.isOpen_pastHalfSpaceBundle`,
  `LorentzianGeometry.surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle`,
  `LorentzianGeometry.isRegularPoint_nullQuadraticForm_of_mem_pastHalfSpaceBundle`,
  `LorentzianGeometry.isEmbeddedSubmanifold_pastLightConeBundle`,
  `LorentzianGeometry.surjective_mfderiv_celestialConstraintMap_of_mem_pastCelestialSphereBundle`,
  `LorentzianGeometry.isRegularValue_celestialConstraintMap`,
  `LorentzianGeometry.isEmbeddedSubmanifold_pastCelestialSphereBundle`

## References

* José M. Isidro, Claudio F. Paganini, Alessandro Pesci, *Gravitation as a Statistical Theory on
  the Light Cone*, arXiv:2407.13317 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace LorentzianGeometry

section PastVectors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tangent vector `v` at `x` is **past-pointing causal** with respect to a time orientation
`τ` if `g x v v ≤ 0` and `0 < g x (τ x) v`. -/
def IsPastCausalVector {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  g x v v ≤ 0 ∧ 0 < g x (τ x) v

/-- A tangent vector `v` at `x` is **past-pointing lightlike** (null) with respect to a time
orientation `τ` if `g x v v = 0` and `0 < g x (τ x) v`. -/
abbrev IsPastLightlikeVector {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  Lorentzian.IsPastLightlikeVector τ x v

theorem isPastCausalVector_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsPastCausalVector τ x v ↔ g x v v ≤ 0 ∧ 0 < g x (τ x) v := Iff.rfl

theorem isPastLightlikeVector_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsPastLightlikeVector τ x v ↔ g x v v = 0 ∧ 0 < g x (τ x) v :=
  Lorentzian.isPastLightlikeVector_iff τ x v

@[simp, grind =] theorem isPastCausalVector_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsPastCausalVector τ x v ↔ g x v v ≤ 0 ∧ 0 < g x (τ x) v := Iff.rfl

@[simp, grind =] theorem isPastLightlikeVector_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsPastLightlikeVector τ x v ↔ g x v v = 0 ∧ 0 < g x (τ x) v :=
  Lorentzian.isPastLightlikeVector_iff τ x v

/-- A vector `v` is past-pointing causal iff `-v` is future-pointing causal. -/
theorem isPastCausalVector_iff_isFutureCausalVector_neg
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsPastCausalVector τ x v ↔ IsFutureCausalVector τ x (-v) := by
  simp only [isPastCausalVector_iff, isFutureCausalVector_iff, map_neg, neg_apply, neg_neg]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every past-pointing lightlike vector is nonzero. -/
theorem IsPastLightlikeVector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsPastLightlikeVector τ x v) : v ≠ 0 :=
  Lorentzian.IsPastLightlikeVector.ne_zero hv

/-- Every past-pointing lightlike vector is lightlike. -/
theorem IsPastLightlikeVector.isLightlikeVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsPastLightlikeVector τ x v) : IsLightlikeVector g x v :=
  Lorentzian.IsPastLightlikeVector.isLightlikeVector hv

/-- Every past-pointing lightlike vector is past-pointing causal. -/
theorem IsPastLightlikeVector.isPastCausalVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsPastLightlikeVector τ x v) : IsPastCausalVector τ x v :=
  let h := (isPastLightlikeVector_iff τ x v).1 hv
  ⟨h.1.le, h.2⟩

/-- Positive scaling preserves past-pointing lightlike vectors. -/
theorem IsPastLightlikeVector.smul {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {v : TangentSpace I x} {c : ℝ}
    (hv : IsPastLightlikeVector τ x v) (hc : 0 < c) :
    IsPastLightlikeVector τ x (c • v) :=
  Lorentzian.IsPastLightlikeVector.smul hv hc

/-- Positive scaling preserves past-pointing causal vectors. -/
theorem IsPastCausalVector.smul {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {v : TangentSpace I x} {c : ℝ}
    (hv : IsPastCausalVector τ x v) (hc : 0 < c) :
    IsPastCausalVector τ x (c • v) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hv.1
  · simp only [map_smul, smul_eq_mul]; exact mul_pos hc hv.2

/-- Reverse Cauchy--Schwarz inequality for past-pointing causal vectors in Lorentzian signature. -/
theorem apply_nonpos_of_isPastCausalVector [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : M}
    {v w : TangentSpace I x} (hv : IsPastCausalVector τ x v) (hw : IsPastCausalVector τ x w) :
    g x v w ≤ 0 := by
  have hv' : IsFutureCausalVector τ x (-v) :=
    (isPastCausalVector_iff_isFutureCausalVector_neg τ x v).1 hv
  have hw' : IsFutureCausalVector τ x (-w) :=
    (isPastCausalVector_iff_isFutureCausalVector_neg τ x w).1 hw
  simpa using hg.apply_nonpos_of_isFutureCausalVector hv' hw'

/-- Strict reverse Cauchy--Schwarz inequality when one past causal vector is timelike. -/
theorem apply_lt_zero_of_isPastTimelike_of_isPastCausal
    [FiniteDimensional ℝ E] {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : M}
    {u v : TangentSpace I x} (hu1 : g x u u < 0) (hu2 : 0 < g x (τ x) u)
    (hv : IsPastCausalVector τ x v) : g x u v < 0 := by
  refine lt_of_le_of_ne (apply_nonpos_of_isPastCausalVector hg ⟨hu1.le, hu2⟩ hv) fun hzero ↦ ?_
  have hv_pos := hg.pos_of_ortho_timelike hu1 hzero
    (neg_ne_zero.1 ((isPastCausalVector_iff_isFutureCausalVector_neg τ x v).1 hv).ne_zero)
  linarith [hv.1]

end PastVectors

section Bundles
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **past light cone** at a point `x : M`: the set of past-pointing lightlike vectors in
`TangentSpace I x`. -/
def pastLightCone {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) : Set (TangentSpace I x) :=
  {v | IsPastLightlikeVector τ x v}

/-- The **past light cone bundle** (PLCB) over `M`: the subset of `TangentBundle I M` consisting of
all `(x, v)` with `v` past-pointing lightlike. -/
def pastLightConeBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) : Set (TangentBundle I M) :=
  {p | IsPastLightlikeVector τ p.proj p.snd}

@[simp, grind =] theorem mem_pastLightCone_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    v ∈ pastLightCone τ x ↔ IsPastLightlikeVector τ x v := Iff.rfl

@[simp, grind =] theorem mem_pastLightConeBundle_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ pastLightConeBundle τ ↔ IsPastLightlikeVector τ p.proj p.snd := Iff.rfl

/-- The fiber of the past light cone bundle at `x : M`, as a subtype of `TangentSpace I x`. -/
@[ext] structure PastLightConeFiber {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) where
  /-- The underlying tangent vector at `x`. -/
  val : TangentSpace I x
  /-- Proof that `val` is past-pointing lightlike. -/
  property : IsPastLightlikeVector τ x val

/-- The total space of the **past light cone bundle** (PLCB), as a subtype of
`TangentBundle I M`. -/
@[ext] structure PastLightConeBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) where
  /-- The underlying point of the tangent bundle. -/
  toTotalSpace : TangentBundle I M
  /-- Proof that the vector is past-pointing lightlike. -/
  property : IsPastLightlikeVector τ toTotalSpace.proj toTotalSpace.snd

instance instTopologicalSpacePastLightConeFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) : TopologicalSpace (PastLightConeFiber τ x) :=
  TopologicalSpace.induced PastLightConeFiber.val inferInstance

instance instTopologicalSpacePastLightConeBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) : TopologicalSpace (PastLightConeBundle τ) :=
  TopologicalSpace.induced PastLightConeBundle.toTotalSpace inferInstance

instance instMeasurableSpacePastLightConeFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) : MeasurableSpace (PastLightConeFiber τ x) :=
  borel (PastLightConeFiber τ x)

instance instBorelSpacePastLightConeFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) : BorelSpace (PastLightConeFiber τ x) := ⟨rfl⟩

/-- The **past celestial sphere** at `x : M` normalized by `τ`:
`{v ∈ T_x M | g_x(v, v) = 0 ∧ g_x(τ x, v) = 1}`. -/
def pastCelestialSphere {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) : Set (TangentSpace I x) :=
  {v | g x v v = 0 ∧ g x (τ x) v = 1}

/-- The **past celestial sphere bundle** (PCSB) over `M`:
`{(x, v) ∈ TM | g_x(v, v) = 0 ∧ g_x(τ x, v) = 1}`. -/
def pastCelestialSphereBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) : Set (TangentBundle I M) :=
  {p | g p.proj p.snd p.snd = 0 ∧ g p.proj (τ p.proj) p.snd = 1}

@[simp, grind =] theorem mem_pastCelestialSphere_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    v ∈ pastCelestialSphere τ x ↔ g x v v = 0 ∧ g x (τ x) v = 1 := Iff.rfl

@[simp, grind =] theorem mem_pastCelestialSphereBundle_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ pastCelestialSphereBundle τ ↔ g p.proj p.snd p.snd = 0 ∧ g p.proj (τ p.proj) p.snd = 1 :=
  Iff.rfl

/-- Every vector in the past celestial sphere lies in the past light cone. -/
theorem pastCelestialSphere_subset_pastLightCone
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M) :
    pastCelestialSphere τ x ⊆ pastLightCone τ x := fun _ ⟨h0, h1⟩ ↦
  (isPastLightlikeVector_iff τ x _).2 ⟨h0, h1.symm ▸ zero_lt_one⟩

/-- The past celestial sphere bundle is contained in the past light cone bundle. -/
theorem pastCelestialSphereBundle_subset_pastLightConeBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) :
    pastCelestialSphereBundle τ ⊆ pastLightConeBundle τ := fun _ ⟨h0, h1⟩ ↦
  (isPastLightlikeVector_iff τ _ _).2 ⟨h0, h1.symm ▸ zero_lt_one⟩

/-- The fiber of the past celestial sphere bundle at `x : M`. -/
@[ext]
structure PastCelestialSphereFiber {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) where
  /-- The underlying tangent vector at `x`. -/
  val : TangentSpace I x
  /-- Nullity condition `g_x(v, v) = 0`. -/
  null_sq : g x val val = 0
  /-- Normalization condition `g_x(τ x, v) = 1`. -/
  time_pairing : g x (τ x) val = 1

/-- The total space of the **past celestial sphere bundle** (PCSB). -/
@[ext]
structure PastCelestialSphereBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) where
  /-- The underlying point of the tangent bundle. -/
  toTotalSpace : TangentBundle I M
  /-- Nullity condition `g_x(v, v) = 0`. -/
  null_sq : g toTotalSpace.proj toTotalSpace.snd toTotalSpace.snd = 0
  /-- Normalization condition `g_x(τ x, v) = 1`. -/
  time_pairing : g toTotalSpace.proj (τ toTotalSpace.proj) toTotalSpace.snd = 1

instance instTopologicalSpacePastCelestialSphereFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) :
    TopologicalSpace (PastCelestialSphereFiber τ x) :=
  TopologicalSpace.induced PastCelestialSphereFiber.val inferInstance

instance instTopologicalSpacePastCelestialSphereBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) :
    TopologicalSpace (PastCelestialSphereBundle τ) :=
  TopologicalSpace.induced PastCelestialSphereBundle.toTotalSpace inferInstance

/-- The natural inclusion of `PastCelestialSphereFiber τ x` into `PastLightConeFiber τ x`. -/
@[expose] def PastCelestialSphereFiber.toPastLightConeFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (u : PastCelestialSphereFiber τ x) : PastLightConeFiber τ x :=
  ⟨u.val, (isPastLightlikeVector_iff τ x u.val).2 ⟨u.null_sq, u.time_pairing.symm ▸ zero_lt_one⟩⟩

@[simp]
theorem PastCelestialSphereFiber.toPastLightConeFiber_val
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (u : PastCelestialSphereFiber τ x) :
    u.toPastLightConeFiber.val = u.val := rfl

end Bundles

section SmoothnessAndSubmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The fiberwise quadratic form `(x, v) ↦ g_x(v, v)` on `TangentBundle I M`. -/
@[expose] def nullQuadraticForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (p : TangentBundle I M) : ℝ :=
  g p.proj p.snd p.snd

theorem nullQuadraticForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (p : TangentBundle I M) : nullQuadraticForm g p = g p.proj p.snd p.snd := rfl

/-- The fiberwise pairing `(x, v) ↦ g_x(τ x, v)` on `TangentBundle I M`. -/
@[expose] def timePairingForm {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) : ℝ :=
  g p.proj (τ p.proj) p.snd

theorem timePairingForm_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) :
    timePairingForm τ p = g p.proj (τ p.proj) p.snd := rfl

/-- The joint constraint map `(x, v) ↦ (g_x(v, v), g_x(τ x, v))` defining the PCSB. -/
@[expose] def celestialConstraintMap {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) : ℝ × ℝ :=
  (g p.proj p.snd p.snd, g p.proj (τ p.proj) p.snd)

theorem celestialConstraintMap_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) :
    celestialConstraintMap τ p = (g p.proj p.snd p.snd, g p.proj (τ p.proj) p.snd) := rfl

/-- The open past half-space bundle `{(x, v) ∈ TM | 0 < g_x(τ x, v)}`. -/
def pastHalfSpaceBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) : Set (TangentBundle I M) :=
  {p | 0 < g p.proj (τ p.proj) p.snd}

@[simp, grind =]
theorem mem_pastHalfSpaceBundle_iff {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ pastHalfSpaceBundle τ ↔ 0 < g p.proj (τ p.proj) p.snd := Iff.rfl

private theorem contMDiffAt_pair_tangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {s₁ s₂ : TangentBundle I M → TangentBundle I M}
    (hs₁ : ∀ p, (s₁ p).proj = p.proj) (hs₂ : ∀ p, (s₂ p).proj = p.proj)
    (h1 : ContMDiff I.tangent I.tangent ∞ s₁)
    (h2 : ContMDiff I.tangent I.tangent ∞ s₂)
    (p₀ : TangentBundle I M) :
    ContMDiffAt I.tangent 𝓘(ℝ) ∞ (fun p ↦ g p.proj (s₁ p).snd (s₂ p).snd) p₀ := by
  let a := p₀.proj
  let e := trivializationAt E (TangentSpace I) a
  have hp₀ : p₀ ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt E _ a)
  have hs₁_src : s₁ p₀ ∈ e.source := by
    rw [e.mem_source, hs₁ p₀]
    exact mem_baseSet_trivializationAt E _ a
  have hs₂_src : s₂ p₀ ∈ e.source := by
    rw [e.mem_source, hs₂ p₀]
    exact mem_baseSet_trivializationAt E _ a
  have hg_in : ContMDiffAt I.tangent 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : TangentBundle I M ↦ g.inCoordinates a p.proj) p₀ :=
    (g.contMDiffAt_inCoordinates a (mem_baseSet_trivializationAt E _ a)).comp p₀
      (Bundle.contMDiff_proj (TangentSpace I) p₀)
  have hcoord1 : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun p : TangentBundle I M ↦ (e (s₁ p)).2) p₀ :=
    ((e.contMDiffAt_iff hs₁_src).1 (h1 p₀)).2
  have hcoord2 : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun p : TangentBundle I M ↦ (e (s₂ p)).2) p₀ :=
    ((e.contMDiffAt_iff hs₂_src).1 (h2 p₀)).2
  have hpair : ContMDiffAt I.tangent 𝓘(ℝ) ∞
      (fun p : TangentBundle I M ↦ g.inCoordinates a p.proj (e (s₁ p)).2 (e (s₂ p)).2) p₀ :=
    (hg_in.clm_apply hcoord1).clm_apply hcoord2
  refine hpair.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp₀] with p hp
  have hbase : p.proj ∈ e.baseSet := e.mem_source.1 hp
  rw [g.inCoordinates_apply a hbase]
  have hsymm (q : TangentBundle I M) (hq : q.proj = p.proj) :
      e.symm p.proj (e q).2 = q.snd := by
    have hq' : q = ⟨p.proj, q.snd⟩ := TotalSpace.ext hq HEq.rfl
    rw [hq']
    exact e.symm_apply_apply_mk hbase q.snd
  rw [hsymm (s₁ p) (hs₁ p), hsymm (s₂ p) (hs₂ p)]

/-- The fiberwise quadratic form `(x, v) ↦ g_x(v, v)` is smooth on `TangentBundle I M`. -/
theorem contMDiff_nullQuadraticForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (nullQuadraticForm g) := fun p₀ ↦
  contMDiffAt_pair_tangentSpace g (s₁ := id) (s₂ := id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) contMDiff_id contMDiff_id p₀

/-- The fiberwise pairing `(x, v) ↦ g_x(τ x, v)` is smooth on `TangentBundle I M`. -/
theorem contMDiff_timePairingForm {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (timePairingForm τ) := fun p₀ ↦ by
  have hτ : ContMDiff I.tangent I.tangent ∞
      (fun p : TangentBundle I M ↦ (⟨p.proj, τ p.proj⟩ : TangentBundle I M)) :=
    τ.contMDiff.comp (Bundle.contMDiff_proj (TangentSpace I))
  exact contMDiffAt_pair_tangentSpace g (s₁ := fun p ↦ ⟨p.proj, τ p.proj⟩) (s₂ := id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hτ contMDiff_id p₀

/-- The joint constraint map `(x, v) ↦ (g_x(v, v), g_x(τ x, v))` is smooth on
`TangentBundle I M`. -/
theorem contMDiff_celestialConstraintMap {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ × ℝ) ∞ (celestialConstraintMap τ) :=
  (contMDiff_nullQuadraticForm g).prodMk_space (contMDiff_timePairingForm τ)

/-- The past half-space bundle `{(x, v) ∈ TM | 0 < g_x(τ x, v)}` is open in `TangentBundle I M`. -/
theorem isOpen_pastHalfSpaceBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) : IsOpen (pastHalfSpaceBundle τ) := by
  have heq : pastHalfSpaceBundle τ = timePairingForm τ ⁻¹' Set.Ioi 0 := rfl
  rw [heq]
  exact isOpen_Ioi.preimage (contMDiff_timePairingForm τ).continuous

/-- Fiberwise scaling `(c, p) ↦ ⟨p.proj, c • p.2⟩` on `TangentBundle I M` is continuous. -/
theorem continuous_tangentSpace_smul :
    Continuous (fun q : ℝ × TangentBundle I M ↦
      (⟨q.2.proj, q.1 • q.2.snd⟩ : TangentBundle I M)) := by
  refine ContMDiff.continuous (I := 𝓘(ℝ).prod I.tangent) (I' := I.tangent) (n := ∞)
    fun ⟨c₀, p₀⟩ ↦ ?_
  let a := p₀.proj
  let e := trivializationAt E (TangentSpace I) a
  have hp₀ : p₀ ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt E _ a)
  have htarget : (⟨p₀.proj, c₀ • p₀.snd⟩ : TangentBundle I M) ∈ e.source :=
    e.mem_source.2 (mem_baseSet_trivializationAt E _ a)
  rw [e.contMDiffAt_iff (f := fun q : ℝ × TangentBundle I M ↦
    (⟨q.2.proj, q.1 • q.2.snd⟩ : TangentBundle I M)) htarget]
  refine ⟨((Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_snd).contMDiffAt, ?_⟩
  have hcoord : ContMDiffAt (𝓘(ℝ).prod I.tangent) 𝓘(ℝ, E) ∞
      (fun q : ℝ × TangentBundle I M ↦ q.1 • (e q.2).2) (c₀, p₀) :=
    contMDiffAt_fst.smul ((e.contMDiffAt_iff hp₀).1 contMDiffAt_snd).2
  refine hcoord.congr_of_eventuallyEq ?_
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod Filter.univ_mem (e.open_source.mem_nhds hp₀)] with
    ⟨c, p⟩ ⟨_, hp⟩
  have hbase : p.proj ∈ e.baseSet := e.mem_source.1 hp
  have hp_eq : (⟨p.proj, p.snd⟩ : TangentBundle I M) = p := TotalSpace.ext rfl HEq.rfl
  change (e ⟨p.proj, c • p.snd⟩).2 = c • (e p).2
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (e.mem_source.2 hbase) (c • p.snd),
    map_smul, e.continuousLinearMapAt_apply_of_mem (R := ℝ) (e.mem_source.2 hbase) p.snd, hp_eq]

private theorem hasFDerivAt_quadratic_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u) (v₀ : V) :
    HasFDerivAt (fun u ↦ B u u) (2 • B v₀) v₀ := by
  have h1 : HasFDerivAt (fun _ : V ↦ B) (0 : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) v₀ :=
    hasFDerivAt_const B v₀
  have h2 : HasFDerivAt (fun u : V ↦ u) (ContinuousLinearMap.id ℝ V) v₀ := hasFDerivAt_id v₀
  have h3 := (h1.clm_apply h2).clm_apply h2
  convert h3 using 1
  ext w
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, zero_apply, add_zero, hB v₀ w]

private def fiberEmb (x : M) (u : E) : TangentBundle I M :=
  ⟨x, (trivializationAt E (TangentSpace I) x).symm x u⟩

private theorem contMDiff_fiberEmb (x : M) :
    ContMDiff 𝓘(ℝ, E) I.tangent ∞ (fiberEmb (I := I) (M := M) x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx_base : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  intro u₀
  rw [e.contMDiffAt_iff (f := fiberEmb x) (e.mem_source.2 hx_base)]
  refine ⟨contMDiffAt_const, ?_⟩
  have hcoord : (fun u : E ↦ (e (fiberEmb x u)).2) = id := funext fun u ↦ by
    change (e ⟨x, e.symm x u⟩).2 = u
    have ht : (x, u) ∈ e.target := e.mem_target.2 hx_base
    have h1 := e.apply_symm_apply ht
    rw [← e.mk_symm hx_base u] at h1
    exact congrArg Prod.snd h1
  rw [hcoord]
  exact contMDiffAt_id

/-- At every point of `pastHalfSpaceBundle τ`, the differential of `nullQuadraticForm g` is
surjective onto `ℝ`, making `0` a regular value on `pastHalfSpaceBundle τ`. -/
theorem surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ pastHalfSpaceBundle τ) :
    Function.Surjective (mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) p) := by
  let x := p.proj
  let e := trivializationAt E (TangentSpace I) x
  have hx_base : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x x
  have hB_apply : ∀ u w : E, B u w = g x (e.symm x u) (e.symm x w) :=
    fun u w ↦ g.inCoordinates_apply x hx_base u w
  have hB : ∀ u w : E, B u w = B w u := fun u w ↦ by
    rw [hB_apply, hB_apply, g.apply_comm]
  let v₀ : E := (e p).2
  have hv₀ : e.symm x v₀ = p.snd := by
    have hp_eq : p = ⟨x, p.snd⟩ := TotalSpace.ext rfl HEq.rfl
    change e.symm x (e p).2 = p.snd
    rw [hp_eq, e.symm_apply_apply_mk hx_base p.snd]
  have hf : HasFDerivAt (nullQuadraticForm g ∘ fiberEmb x) (2 • B v₀) v₀ :=
    (hasFDerivAt_quadratic_apply B hB v₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        change g x (e.symm x u) (e.symm x u) = B u u; rw [hB_apply])
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (nullQuadraticForm g ∘ fiberEmb x) v₀ = 2 • B v₀ := by
    rw [mfderiv_eq_fderiv, hf.fderiv]
    ext w
    rfl
  have hp_eq : fiberEmb (I := I) (M := M) x v₀ = p :=
    TotalSpace.ext rfl (by simp [fiberEmb, e, hv₀])
  have hcomp_deriv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (nullQuadraticForm g ∘ fiberEmb (I := I) (M := M) x) v₀ =
        (mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) (fiberEmb (I := I) (M := M) x v₀)).comp
          (mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀) := by
    have hdg : MDifferentiableAt I.tangent 𝓘(ℝ) (nullQuadraticForm g)
        (fiberEmb (I := I) (M := M) x v₀) :=
      (contMDiff_nullQuadraticForm (I := I) (M := M) g
        (fiberEmb (I := I) (M := M) x v₀)).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀ :=
      (contMDiff_fiberEmb (I := I) (M := M) x v₀).mdifferentiableAt (by simp)
    exact mfderiv_comp v₀ hdg hdf
  intro r
  let r' : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) (nullQuadraticForm g p) r
  have hr : (tangentSpaceCastModel 𝓘(ℝ, ℝ) (nullQuadraticForm g p)).symm r' = r :=
    ContinuousLinearEquiv.symm_apply_apply _ r
  have hpos : 0 < 2 * g x p.snd (τ x) := by rw [g.apply_comm]; exact mul_pos two_pos hp
  let w₀ : E := (e ⟨x, τ x⟩).2
  have hw₀ : e.symm x w₀ = τ x := e.symm_apply_apply_mk hx_base (τ x)
  let u₀ : E := (r' / (2 * g x p.snd (τ x))) • w₀
  let u : TangentSpace 𝓘(ℝ, E) v₀ := (tangentSpaceCastModel 𝓘(ℝ, E) v₀).symm u₀
  have hval : (2 • B v₀) u = r' := by
    have h2B : (2 • B v₀) u = 2 * B v₀ u₀ := by
      rw [two_smul]
      exact (two_mul (B v₀ u₀)).symm
    rw [h2B, map_smul, hB_apply, hw₀, hv₀]
    simp only [smul_eq_mul]
    have hne : g x p.snd (τ x) ≠ 0 := by linarith
    field_simp [hne]
  have hu_eq : (mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) (fiberEmb (I := I) (M := M) x v₀))
      ((mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀) u) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ)
        (nullQuadraticForm g (fiberEmb (I := I) (M := M) x v₀))).symm r' := by
    rw [← ContinuousLinearMap.comp_apply, ← hcomp_deriv, hmf]
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) _).symm hval
  rw [← hr]
  exact hp_eq ▸ ⟨mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀ u, hu_eq⟩

/-- Every point of `pastHalfSpaceBundle τ` is a regular point of `nullQuadraticForm g`. -/
theorem isRegularPoint_nullQuadraticForm_of_mem_pastHalfSpaceBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ pastHalfSpaceBundle τ) :
    IsRegularPoint I.tangent 𝓘(ℝ) (nullQuadraticForm g) p :=
  isRegularPoint_iff.2
    (surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle τ hp)

/-- Existence of a point `p ∈ pastHalfSpaceBundle τ` forces `1 ≤ Module.finrank ℝ E`. -/
private theorem one_le_finrank_of_mem_pastHalfSpaceBundle [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g}
    {p : TangentBundle I M} (hp : p ∈ pastHalfSpaceBundle τ) :
    1 ≤ Module.finrank ℝ E := by
  have hp2 : p.snd ≠ 0 := fun hzero ↦ by
    have h : 0 < g p.proj (τ p.proj) p.snd := hp
    rw [hzero, map_zero] at h
    exact lt_irrefl 0 h
  have : Nontrivial (TangentSpace I p.proj) := ⟨⟨p.snd, 0, hp2⟩⟩
  exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := TangentSpace I p.proj))

/-- The **Past Light Cone Bundle** `pastLightConeBundle τ` is a smooth (`C^∞`) embedded
submanifold of `TangentBundle I M` of dimension `2 * finrank ℝ E - 1` (codimension `1`). -/
theorem isEmbeddedSubmanifold_pastLightConeBundle [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) :
    Manifold.IsEmbeddedSubmanifold I.tangent ∞
      (2 * Module.finrank ℝ E - 1) (pastLightConeBundle τ) := by
  have _ : IsManifold I.tangent ∞ (TangentBundle I M) := isManifold_tangentBundle_infty
  have hfin : Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E := by
    rw [Module.finrank_prod, two_mul]
  by_cases h0 : Module.finrank ℝ E = 0
  · have hzero : 2 * Module.finrank ℝ E - 1 = 0 := by rw [h0]
    have hempty : pastLightConeBundle τ = ∅ := by
      ext p
      simp only [mem_pastLightConeBundle_iff, mem_empty_iff_false, iff_false]
      intro hp
      have h1 := one_le_finrank_of_mem_pastHalfSpaceBundle
        ((mem_pastHalfSpaceBundle_iff τ p).2 ((isPastLightlikeVector_iff τ p.proj p.snd).1 hp).2)
      omega
    rw [hzero, hempty]
    exact Manifold.isEmbeddedSubmanifold_empty I.tangent ∞ (Nat.zero_le _)
  · have hpos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero h0
    have hcodim : Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1) = 1 := by
      rw [hfin]; omega
    let q : TangentBundle I M →
        (Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ) :=
      fun p _ ↦ nullQuadraticForm g p
    let e1 : ℝ ≃L[ℝ] (Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ) :=
      { toFun := fun r _ ↦ r
        invFun := fun f ↦ f ⟨0, by omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_pi fun _ ↦ continuous_id
        continuous_invFun := continuous_apply _ }
    have hq_eq : q = e1 ∘ nullQuadraticForm g := rfl
    have hq_smooth : ContMDiff I.tangent
        𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ) ∞ q := by
      rw [hq_eq]
      exact e1.contDiff.contMDiff.comp (contMDiff_nullQuadraticForm g)
    refine Manifold.isEmbeddedSubmanifold_of_local_submersion
      (I := I.tangent) (r := ∞) (d := 2 * Module.finrank ℝ E - 1)
      (by simp) (by rw [hfin]; omega) fun p hp ↦ ?_
    have hp_pos : 0 < g p.proj (τ p.proj) p.snd :=
        ((isPastLightlikeVector_iff τ p.proj p.snd).1 hp).2
    refine ⟨pastHalfSpaceBundle τ, q, isOpen_pastHalfSpaceBundle τ, hp_pos, hq_smooth.contMDiffOn,
      ?_, ?_⟩
    · ext z
      simp only [mem_inter_iff, mem_pastLightConeBundle_iff, isPastLightlikeVector_iff,
        mem_pastHalfSpaceBundle_iff, mem_ofPred_eq, funext_iff, q, nullQuadraticForm_def]
      exact ⟨fun ⟨⟨hz0, hzp⟩, _⟩ ↦ ⟨hzp, fun _ ↦ hz0⟩,
        fun ⟨hzp, hz0⟩ ↦ ⟨⟨hz0 ⟨0, by omega⟩, hzp⟩, hzp⟩⟩
    · have hsurj := surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle τ
        ((mem_pastHalfSpaceBundle_iff τ p).2 hp_pos)
      have hmd : MDifferentiableAt I.tangent 𝓘(ℝ) (nullQuadraticForm g) p :=
        (contMDiff_nullQuadraticForm g p).mdifferentiableAt (by simp)
      have he1_md : MDifferentiableAt 𝓘(ℝ)
          𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ)
          e1 (nullQuadraticForm g p) :=
        (e1.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
      have he1_surj : Function.Surjective
          (mfderiv 𝓘(ℝ)
            𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ)
            e1 (nullQuadraticForm g p)) := by
        intro w
        refine ⟨e1.symm w, ?_⟩
        rw [mfderiv_eq_fderiv, show fderiv ℝ (e1 : ℝ → _) (nullQuadraticForm g p) =
          e1.toContinuousLinearMap from e1.toContinuousLinearMap.hasFDerivAt.fderiv]
        exact e1.apply_symm_apply w
      have hmf : mfderiv I.tangent
          𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ) q p =
          (mfderiv 𝓘(ℝ)
              𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - (2 * Module.finrank ℝ E - 1)) → ℝ)
              e1 (nullQuadraticForm g p)).comp
            (mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) p) := by
        rw [hq_eq]
        exact mfderiv_comp p he1_md hmd
      rw [hmf]
      exact he1_surj.comp hsurj

/-- At every point of `pastCelestialSphereBundle τ`, the differential of `celestialConstraintMap τ`
is surjective onto `ℝ × ℝ`, making `(0, 1)` a regular value. -/
theorem surjective_mfderiv_celestialConstraintMap_of_mem_pastCelestialSphereBundle
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ pastCelestialSphereBundle τ) :
    Function.Surjective (mfderiv I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ) p) := by
  let x := p.proj
  let e := trivializationAt E (TangentSpace I) x
  have hx_base : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x x
  have hB_apply : ∀ u w : E, B u w = g x (e.symm x u) (e.symm x w) :=
    fun u w ↦ g.inCoordinates_apply x hx_base u w
  have hB : ∀ u w : E, B u w = B w u := fun u w ↦ by
    rw [hB_apply, hB_apply, g.apply_comm]
  let L : E →L[ℝ] ℝ :=
    { toLinearMap := (g x (τ x)).toLinearMap.comp (e.symmL ℝ x).toLinearMap
      cont := (g x (τ x)).continuous.comp (e.symmL ℝ x).continuous }
  have hL_apply : ∀ u : E, L u = g x (τ x) (e.symm x u) := fun u ↦ by
    change g x (τ x) (e.symmL ℝ x u) = g x (τ x) (e.symm x u)
    rw [e.symmL_apply hx_base u]
  let v₀ : E := (e p).2
  have hv₀ : e.symm x v₀ = p.snd := by
    have hp_eq : p = ⟨x, p.snd⟩ := TotalSpace.ext rfl HEq.rfl
    change e.symm x (e p).2 = p.snd
    rw [hp_eq, e.symm_apply_apply_mk hx_base p.snd]
  have hf : HasFDerivAt (celestialConstraintMap τ ∘ fiberEmb x) ((2 • B v₀).prod L) v₀ :=
    ((hasFDerivAt_quadratic_apply B hB v₀).prodMk L.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        ext
        · change g x (e.symm x u) (e.symm x u) = B u u; rw [hB_apply]
        · change g x (τ x) (e.symm x u) = L u; rw [hL_apply])
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ ∘ fiberEmb x) v₀ =
      (2 • B v₀).prod L := by
    rw [mfderiv_eq_fderiv, hf.fderiv]
    ext w; rfl
  have hp_eq : fiberEmb (I := I) (M := M) x v₀ = p :=
    TotalSpace.ext rfl (by simp [fiberEmb, e, hv₀])
  have hcomp_deriv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ)
          (celestialConstraintMap τ ∘ fiberEmb (I := I) (M := M) x) v₀ =
        (mfderiv I.tangent 𝓘(ℝ, ℝ × ℝ)
            (celestialConstraintMap τ) (fiberEmb (I := I) (M := M) x v₀)).comp
          (mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀) := by
    have hdg : MDifferentiableAt I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ)
        (fiberEmb (I := I) (M := M) x v₀) :=
      (contMDiff_celestialConstraintMap (I := I) (M := M) τ
        (fiberEmb (I := I) (M := M) x v₀)).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀ :=
      (contMDiff_fiberEmb (I := I) (M := M) x v₀).mdifferentiableAt (by simp)
    exact mfderiv_comp v₀ hdg hdf
  intro ab
  let ab' : ℝ × ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ p) ab
  have hab : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ p)).symm ab' = ab :=
    ContinuousLinearEquiv.symm_apply_apply _ ab
  let c₀ : ℝ := ab'.1 / 2
  let c₁ : ℝ := ab'.2 - c₀ * g x (τ x) (τ x)
  let w₀ : E := (e ⟨x, τ x⟩).2
  have hw₀ : e.symm x w₀ = τ x := e.symm_apply_apply_mk hx_base (τ x)
  let u₀ : E := c₀ • w₀ + c₁ • v₀
  let u : TangentSpace 𝓘(ℝ, E) v₀ := (tangentSpaceCastModel 𝓘(ℝ, E) v₀).symm u₀
  have hvv : g x p.snd p.snd = 0 := hp.1
  have hτv : g x (τ x) p.snd = 1 := hp.2
  have hvτ : g x p.snd (τ x) = 1 := by rw [g.apply_comm]; exact hτv
  have hval1 : (2 • B v₀) u = ab'.1 := by
    have h2B : (2 • B v₀) u = 2 * B v₀ u₀ := by
      rw [two_smul]
      exact (two_mul (B v₀ u₀)).symm
    rw [h2B, map_add, map_smul, map_smul, hB_apply, hB_apply, hw₀, hv₀, hvτ, hvv]
    simp only [smul_eq_mul, c₀]; ring
  have hval2 : L u = ab'.2 := by
    have hL : L u = L (c₀ • w₀ + c₁ • v₀) := rfl
    rw [hL, map_add, map_smul, map_smul, hL_apply, hL_apply, hw₀, hv₀, hτv]
    simp only [smul_eq_mul, c₁]; ring
  have hu_eq : (mfderiv I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ)
        (fiberEmb (I := I) (M := M) x v₀))
      ((mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀) u) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ)
        (celestialConstraintMap τ (fiberEmb (I := I) (M := M) x v₀))).symm ab' := by
    rw [← ContinuousLinearMap.comp_apply, ← hcomp_deriv, hmf]
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) _).symm (Prod.ext hval1 hval2)
  rw [← hab]
  exact hp_eq ▸ ⟨mfderiv 𝓘(ℝ, E) I.tangent (fiberEmb (I := I) (M := M) x) v₀ u, hu_eq⟩

/-- `(0, 1) : ℝ × ℝ` is a regular value of `celestialConstraintMap τ`. -/
theorem isRegularValue_celestialConstraintMap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) :
    IsRegularValue I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ) (0, 1) := by
  rw [isRegularValue_iff]
  intro p hp
  have hp' : p ∈ pastCelestialSphereBundle τ := ⟨(Prod.ext_iff.1 hp).1, (Prod.ext_iff.1 hp).2⟩
  exact isRegularPoint_iff.2
    (surjective_mfderiv_celestialConstraintMap_of_mem_pastCelestialSphereBundle τ hp')

/-- The **Past Celestial Sphere Bundle** `pastCelestialSphereBundle τ` is a smooth (`C^∞`) embedded
submanifold of `TangentBundle I M` of dimension `2 * finrank ℝ E - 2` (codimension `2`) whenever
`1 ≤ finrank ℝ E` (in particular, on any nonempty spacetime with a time orientation). -/
theorem isEmbeddedSubmanifold_pastCelestialSphereBundle [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    Manifold.IsEmbeddedSubmanifold I.tangent ∞
      (2 * Module.finrank ℝ E - 2) (pastCelestialSphereBundle τ) := by
  have _ : IsManifold I.tangent ∞ (TangentBundle I M) := isManifold_tangentBundle_infty
  have hpre : pastCelestialSphereBundle τ = celestialConstraintMap τ ⁻¹' {(0, 1)} := by
    ext p
    simp only [mem_pastCelestialSphereBundle_iff, mem_preimage, mem_singleton_iff,
      celestialConstraintMap_def, Prod.ext_iff]
  have hfin : Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E := by
    rw [Module.finrank_prod, two_mul]
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue
    (I := I.tangent) (J := 𝓘(ℝ, ℝ × ℝ)) (r := ∞) (by simp)
    (contMDiff_celestialConstraintMap τ)
    (by simp [ModelWithCorners.IsInteriorPoint]) (isRegularValue_celestialConstraintMap τ)
    (by rw [hfin, hfin2]; omega)
  rwa [hfin, hfin2, ← hpre] at hsub

end SmoothnessAndSubmersion

section Factorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Fiberwise global factorization homeomorphism `ℝ>0 × CSM_x ≃ₜ PLCB_x`. -/
@[expose] def pastLightConeFiberHomeomorph {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) :
    (Set.Ioi (0 : ℝ) × PastCelestialSphereFiber τ x) ≃ₜ PastLightConeFiber τ x where
  toFun q := ⟨q.1.val • q.2.val, IsPastLightlikeVector.smul
    ((isPastLightlikeVector_iff τ x q.2.val).2 ⟨q.2.null_sq, q.2.time_pairing.symm ▸ zero_lt_one⟩)
    q.1.property⟩
  invFun v :=
    let hv := (isPastLightlikeVector_iff τ x v.val).1 v.property
    let lam : ℝ := g x (τ x) v.val
    have hlam : 0 < lam := hv.2
    ⟨⟨lam, hlam⟩, ⟨lam⁻¹ • v.val,
      by simp only [map_smul, smul_apply, smul_eq_mul, hv.1, mul_zero],
      by simp only [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hlam.ne'⟩⟩
  left_inv q := by
    rcases q with ⟨⟨lam, hlam⟩, ⟨u, hu0, hu1⟩⟩
    ext
    · simp only [map_smul, smul_eq_mul, hu1, mul_one]
    · simp only [map_smul, smul_eq_mul, hu1, mul_one, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  right_inv v := by
    rcases v with ⟨v, hv⟩
    have hv1 : 0 < g x (τ x) v := ((isPastLightlikeVector_iff τ x v).1 hv).2
    ext
    simp only [smul_smul, mul_inv_cancel₀ hv1.ne', one_smul]
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact (continuous_subtypeVal.comp continuous_fst).smul
      (continuous_induced_dom.comp continuous_snd)
  continuous_invFun := by
    have hpair : Continuous (fun v : PastLightConeFiber τ x ↦ g x (τ x) v.val) :=
      (g x (τ x)).continuous.comp continuous_induced_dom
    refine Continuous.prodMk (Continuous.subtype_mk hpair _) ?_
    rw [continuous_induced_rng]
    exact (Continuous.inv₀ hpair fun v ↦
      ((isPastLightlikeVector_iff τ x v.val).1 v.property).2.ne').smul continuous_induced_dom

@[simp] theorem pastLightConeFiberHomeomorph_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M)
    (lam : Set.Ioi (0 : ℝ)) (u : PastCelestialSphereFiber τ x) :
    (pastLightConeFiberHomeomorph τ x (lam, u)).val = lam.val • u.val := rfl

@[simp] theorem pastLightConeFiberHomeomorph_symm_apply_fst
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M)
    (v : PastLightConeFiber τ x) :
    ((pastLightConeFiberHomeomorph τ x).symm v).1.val = g x (τ x) v.val := rfl

@[simp] theorem pastLightConeFiberHomeomorph_symm_apply_snd
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M)
    (v : PastLightConeFiber τ x) :
    ((pastLightConeFiberHomeomorph τ x).symm v).2.val = (g x (τ x) v.val)⁻¹ • v.val := rfl

theorem pastLightConeFiberHomeomorph_symm_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M)
    (v : PastLightConeFiber τ x) :
    ((pastLightConeFiberHomeomorph τ x).symm v).1.val = g x (τ x) v.val ∧
      ((pastLightConeFiberHomeomorph τ x).symm v).2.val =
        (g x (τ x) v.val)⁻¹ • v.val := ⟨rfl, rfl⟩

/-- Global factorization homeomorphism `ℝ>0 × CSM ≃ₜ PLCB` of the Past Light Cone Bundle by the
Past Celestial Sphere Bundle. -/
@[expose] def pastLightConeBundleHomeomorph {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) :
    (Set.Ioi (0 : ℝ) × PastCelestialSphereBundle τ) ≃ₜ PastLightConeBundle τ where
  toFun q :=
    ⟨⟨q.2.toTotalSpace.proj, q.1.val • q.2.toTotalSpace.snd⟩,
      IsPastLightlikeVector.smul ((isPastLightlikeVector_iff _ _ _).2
        ⟨q.2.null_sq, q.2.time_pairing.symm ▸ zero_lt_one⟩) q.1.property⟩
  invFun p :=
    let hp := (isPastLightlikeVector_iff τ p.toTotalSpace.proj p.toTotalSpace.snd).1 p.property
    let lam : ℝ := g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.snd
    have hlam : 0 < lam := hp.2
    ⟨⟨lam, hlam⟩, ⟨⟨p.toTotalSpace.proj, lam⁻¹ • p.toTotalSpace.snd⟩,
      by simp only [map_smul, smul_apply, smul_eq_mul, hp.1, mul_zero],
      by simp only [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hlam.ne'⟩⟩
  left_inv q := by
    rcases q with ⟨⟨lam, hlam⟩, ⟨⟨x, u⟩, hu0, hu1⟩⟩
    ext
    · simp only [map_smul, smul_eq_mul, hu1, mul_one]
    · rfl
    · simp only [map_smul, smul_eq_mul, hu1, mul_one, smul_smul, inv_mul_cancel₀ hlam.ne',
        one_smul, heq_eq_eq]
  right_inv p := by
    rcases p with ⟨⟨x, v⟩, hv⟩
    have hv1 : 0 < g x (τ x) v := ((isPastLightlikeVector_iff τ x v).1 hv).2
    ext
    · rfl
    · simp only [smul_smul, mul_inv_cancel₀ hv1.ne', one_smul, heq_eq_eq]
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hlam : Continuous (fun q : Set.Ioi (0 : ℝ) × PastCelestialSphereBundle τ ↦ q.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hto : Continuous (fun q : Set.Ioi (0 : ℝ) × PastCelestialSphereBundle τ ↦
        q.2.toTotalSpace) :=
      continuous_induced_dom.comp continuous_snd
    exact (continuous_tangentSpace_smul (I := I) (M := M)).comp (hlam.prodMk hto)
  continuous_invFun := by
    have hto : Continuous (fun p : PastLightConeBundle τ ↦ p.toTotalSpace) := continuous_induced_dom
    have hpair : Continuous (fun p : PastLightConeBundle τ ↦ timePairingForm τ p.toTotalSpace) :=
      (contMDiff_timePairingForm (I := I) (M := M) τ).continuous.comp hto
    have hne : ∀ p : PastLightConeBundle τ, timePairingForm τ p.toTotalSpace ≠ 0 := fun p ↦
      ((isPastLightlikeVector_iff τ p.toTotalSpace.proj p.toTotalSpace.snd).1 p.property).2.ne'
    refine Continuous.prodMk (Continuous.subtype_mk hpair _) ?_
    rw [continuous_induced_rng]
    exact (continuous_tangentSpace_smul (I := I) (M := M)).comp
      ((Continuous.inv₀ hpair hne).prodMk hto)

@[simp] theorem pastLightConeBundleHomeomorph_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (lam : Set.Ioi (0 : ℝ)) (u : PastCelestialSphereBundle τ) :
    (pastLightConeBundleHomeomorph τ (lam, u)).toTotalSpace =
      ⟨u.toTotalSpace.proj, lam.val • u.toTotalSpace.snd⟩ := rfl

@[simp] theorem pastLightConeBundleHomeomorph_symm_apply_fst
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (p : PastLightConeBundle τ) :
    ((pastLightConeBundleHomeomorph τ).symm p).1.val =
      g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.snd := rfl

@[simp] theorem pastLightConeBundleHomeomorph_symm_apply_snd
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (p : PastLightConeBundle τ) :
    ((pastLightConeBundleHomeomorph τ).symm p).2.toTotalSpace =
      ⟨p.toTotalSpace.proj,
        (g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.snd)⁻¹ •
          p.toTotalSpace.snd⟩ := rfl

theorem pastLightConeBundleHomeomorph_symm_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (p : PastLightConeBundle τ) :
    ((pastLightConeBundleHomeomorph τ).symm p).1.val =
        g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.snd ∧
      ((pastLightConeBundleHomeomorph τ).symm p).2.toTotalSpace =
        ⟨p.toTotalSpace.proj,
          (g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.snd)⁻¹ •
            p.toTotalSpace.snd⟩ := ⟨rfl, rfl⟩

end Factorization
end LorentzianGeometry
end
