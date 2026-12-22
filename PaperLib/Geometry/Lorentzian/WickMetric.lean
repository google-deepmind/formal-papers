/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Temporal Functions, Wick-Rotated Metrics, and Compact Metric Comparison

This module develops the Riemannian and causal comparison tools around smooth temporal functions
on a Lorentzian manifold:

* **Lorentzian gradients and temporal functions**: `TauCeti.Manifold.lorentzGrad`, smooth temporal
  functions `TauCeti.Manifold.IsTemporalFunction`, steep temporal functions
  `TauCeti.Manifold.IsSteepTemporalFunction`, and `h`-steep temporal functions
  `TauCeti.Manifold.IsHSteepTemporalFunction`.
* **Müller--Sánchez decomposition and Wick-rotated Riemannian metric**: the lapse function
  `TauCeti.Manifold.temporalLapse`, the spatial bilinear form
  `TauCeti.Manifold.temporalSpatialBilin` satisfying the orthogonal splitting `g = -α dτ² + ḡ`,
  and the smooth Wick-rotated Riemannian metric `TauCeti.Manifold.wickMetric` (`g_W = dτ² + α⁻¹ ḡ`)
  together with its pointwise causal norm bounds.
* **Complete conformal rescaling and compact comparison**: the conformal Nomizu--Ozeki theorem
  `TauCeti.Manifold.exists_complete_conformal_contMDiffRiemannianMetric` producing a complete
  proper rescaling `g_R = Ω² g₀` (`Ω ≥ 1`), the general topological local-to-compact bi-Lipschitz
  lemma `TauCeti.Manifold.exists_biLip_on_compact_of_local`, Burtscher's theorem on the
  bi-Lipschitz equivalence of any two smooth Riemannian metrics on compact subsets
  `TauCeti.Manifold.exists_biLip_riemannianDist_on_compact`, and the conformal length and distance
  comparison bounds on compact subsets (`TauCeti.Manifold.exists_biLip_conformal_on_compact`).
* **Non-vacuity witnesses**: `2`-dimensional Minkowski space with `τ(x, t) = t` as a steep
  temporal function whose Wick metric is the standard Euclidean metric, contrasted with non-steep
  and non-temporal witnesses.

## Main declarations

* `TauCeti.Manifold.lorentzGrad`, `TauCeti.Manifold.contMDiff_lorentzGrad`
* `TauCeti.Manifold.IsTemporalFunction`, `TauCeti.Manifold.IsSteepTemporalFunction`,
  `TauCeti.Manifold.IsHSteepTemporalFunction`
* `TauCeti.Manifold.temporalLapse`, `TauCeti.Manifold.temporalSpatialBilin`,
  `TauCeti.Manifold.muller_sanchez_decomp`
* `TauCeti.Manifold.wickMetric`, `TauCeti.Manifold.abs_mvfderiv_le_wick_norm`,
  `TauCeti.Manifold.wick_norm_le_sqrt_two_mul_abs_mvfderiv`
* `TauCeti.Manifold.exists_complete_conformal_contMDiffRiemannianMetric`
* `TauCeti.Manifold.exists_biLip_on_compact_of_local`,
  `TauCeti.Manifold.exists_biLip_riemannianDist_on_compact`,
  `TauCeti.Manifold.exists_biLip_conformal_on_compact`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section TemporalFunctions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **Lorentzian gradient** `∇_g f` of a scalar function `f : X → ℝ` with respect to a smooth
nondegenerate metric `g`, defined pointwise as the sharp musical dual of `df`. -/
@[expose] def lorentzGrad (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (f : X → ℝ) (x : X) : TangentSpace I x :=
  g.sharp x (mvfderiv I f x)

/-- Unfolding lemma for `TauCeti.Manifold.lorentzGrad`. -/
theorem lorentzGrad_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (f : X → ℝ) (x : X) :
    lorentzGrad g f x = g.sharp x (mvfderiv I f x) :=
  rfl

@[simp]
theorem apply_lorentzGrad_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (f : X → ℝ) (x : X) (v : TangentSpace I x) :
    g x (lorentzGrad g f x) v = mvfderiv I f x v :=
  g.apply_sharp_apply x (mvfderiv I f x) v

@[simp]
theorem apply_apply_lorentzGrad (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (f : X → ℝ) (x : X) (v : TangentSpace I x) :
    g x v (lorentzGrad g f x) = mvfderiv I f x v :=
  g.apply_apply_sharp x (mvfderiv I f x) v

/-- A tangent vector equals `lorentzGrad g f x` iff pairing with `g x` reproduces `df_x`. -/
theorem eq_lorentzGrad_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (f : X → ℝ) (x : X) (w : TangentSpace I x) :
    w = lorentzGrad g f x ↔ ∀ v, g x w v = mvfderiv I f x v :=
  g.eq_sharp_iff x w (mvfderiv I f x)

/-- The Lorentzian gradient of a smooth function is a smooth vector field. -/
theorem contMDiff_lorentzGrad (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (lorentzGrad g f x)) :=
  g.contMDiff_sharp le_rfl (ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hf))

/-- A smooth function `τ : X → ℝ` is a **temporal function** with respect to a time orientation
`τ_or` for `g` if its gradient `∇τ` is everywhere past-directed timelike, equivalently `-∇τ` is
everywhere future-directed timelike. -/
def IsTemporalFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ τ ∧ ∀ x : X, IsFutureTimelikeVector τ_or x (-lorentzGrad g τ x)

/-- Unfolding lemma for `TauCeti.Manifold.IsTemporalFunction`. -/
theorem isTemporalFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsTemporalFunction τ_or τ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ τ ∧ ∀ x : X, IsFutureTimelikeVector τ_or x (-lorentzGrad g τ x) :=
  Iff.rfl

@[simp, grind =]
theorem isTemporalFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsTemporalFunction τ_or τ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ τ ∧ ∀ x : X, IsFutureTimelikeVector τ_or x (-lorentzGrad g τ x) :=
  Iff.rfl

theorem IsTemporalFunction.contMDiff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ τ :=
  hτ.1

theorem IsTemporalFunction.grad_timelike {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (x : X) :
    g x (lorentzGrad g τ x) (lorentzGrad g τ x) < 0 := by
  have h := (isFutureTimelikeVector_iff _ _ _).mp (hτ.2 x)
  simpa only [map_neg, neg_apply, neg_neg] using h.1

theorem IsTemporalFunction.grad_ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (x : X) :
    lorentzGrad g τ x ≠ 0 := by
  intro h0
  have h := hτ.grad_timelike x
  simp only [h0, map_zero, lt_self_iff_false] at h

/-- Along any future-directed causal vector `v` in a Lorentzian spacetime `(X, g, τ_or)`, the
differential `dτ(v)` of a temporal function is strictly positive. -/
theorem IsTemporalFunction.mvfderiv_pos_of_isFutureCausalVector {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {x : X} {v : TangentSpace I x} (hv : IsFutureCausalVector τ_or x v) :
    0 < mvfderiv I τ x v := by
  have hneg := hg.apply_neg_of_isFutureTimelikeVector (hτ.2 x) hv
  rw [map_neg, neg_apply, apply_lorentzGrad_apply] at hneg
  linarith

/-- A temporal function `τ` is **steep** if `g(∇τ, ∇τ) ≤ -1` everywhere on `X`. -/
def IsSteepTemporalFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  IsTemporalFunction τ_or τ ∧ ∀ x : X, g x (lorentzGrad g τ x) (lorentzGrad g τ x) ≤ -1

/-- Unfolding lemma for `TauCeti.Manifold.IsSteepTemporalFunction`. -/
theorem isSteepTemporalFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsSteepTemporalFunction τ_or τ ↔
      IsTemporalFunction τ_or τ ∧ ∀ x : X, g x (lorentzGrad g τ x) (lorentzGrad g τ x) ≤ -1 :=
  Iff.rfl

@[simp, grind =]
theorem isSteepTemporalFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsSteepTemporalFunction τ_or τ ↔
      IsTemporalFunction τ_or τ ∧ ∀ x : X, g x (lorentzGrad g τ x) (lorentzGrad g τ x) ≤ -1 :=
  Iff.rfl

theorem IsSteepTemporalFunction.isTemporalFunction
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsSteepTemporalFunction τ_or τ) : IsTemporalFunction τ_or τ :=
  hτ.1

/-- Given a smooth Riemannian metric `h`, a temporal function `τ` is **`h`-steep** if
`√(h(v, v)) ≤ dτ(v)` for every future-directed causal vector `v`. -/
def IsHSteepTemporalFunction {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (h : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) : Prop :=
  IsTemporalFunction τ_or τ ∧
    ∀ (x : X) (v : TangentSpace I x), IsFutureCausalVector τ_or x v →
      Real.sqrt (h.inner x v v) ≤ mvfderiv I τ x v

/-- Unfolding lemma for `TauCeti.Manifold.IsHSteepTemporalFunction`. -/
theorem isHSteepTemporalFunction_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (h : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) :
    IsHSteepTemporalFunction τ_or h τ ↔
      IsTemporalFunction τ_or τ ∧
        ∀ (x : X) (v : TangentSpace I x), IsFutureCausalVector τ_or x v →
          Real.sqrt (h.inner x v v) ≤ mvfderiv I τ x v :=
  Iff.rfl

@[simp, grind =]
theorem isHSteepTemporalFunction_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (h : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) :
    IsHSteepTemporalFunction τ_or h τ ↔
      IsTemporalFunction τ_or τ ∧
        ∀ (x : X) (v : TangentSpace I x), IsFutureCausalVector τ_or x v →
          Real.sqrt (h.inner x v v) ≤ mvfderiv I τ x v :=
  Iff.rfl

theorem IsHSteepTemporalFunction.isTemporalFunction
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {h : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsHSteepTemporalFunction τ_or h τ) : IsTemporalFunction τ_or τ :=
  hτ.1

/-- In a Lorentzian spacetime, `h`-steepness of a temporal function is equivalent to the squared
inequality `h(v, v) ≤ dτ(v)²` for all future-directed causal vectors `v`. -/
theorem isHSteepTemporalFunction_iff_sq {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (h : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (τ : X → ℝ) :
    IsHSteepTemporalFunction τ_or h τ ↔
      IsTemporalFunction τ_or τ ∧
        ∀ (x : X) (v : TangentSpace I x), IsFutureCausalVector τ_or x v →
          h.inner x v v ≤ mvfderiv I τ x v ^ 2 := by
  refine and_congr_right fun hτ ↦ forall₃_congr fun x v hv ↦ ?_
  have hnn : 0 ≤ h.inner x v v := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (h.pos x v hv0).le
  have hpos : 0 < mvfderiv I τ x v := hτ.mvfderiv_pos_of_isFutureCausalVector hg hv
  constructor
  · intro hle
    calc h.inner x v v = Real.sqrt (h.inner x v v) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ mvfderiv I τ x v ^ 2 := by nlinarith [Real.sqrt_nonneg (h.inner x v v)]
  · intro hsq
    calc Real.sqrt (h.inner x v v) ≤ Real.sqrt (mvfderiv I τ x v ^ 2) := Real.sqrt_le_sqrt hsq
      _ = mvfderiv I τ x v := Real.sqrt_sq hpos.le

end TemporalFunctions

section WickMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **temporal lapse function** `α = (-g(∇τ, ∇τ))⁻¹` associated to a temporal function `τ`. -/
@[expose] def temporalLapse (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) : ℝ :=
  (-g x (lorentzGrad g τ x) (lorentzGrad g τ x))⁻¹

/-- Unfolding lemma for `TauCeti.Manifold.temporalLapse`. -/
theorem temporalLapse_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) :
    temporalLapse g τ x = (-g x (lorentzGrad g τ x) (lorentzGrad g τ x))⁻¹ :=
  rfl

theorem temporalLapse_pos {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (x : X) :
    0 < temporalLapse g τ x :=
  inv_pos.mpr (neg_pos.mpr (hτ.grad_timelike x))

private theorem contMDiff_grad_self_pairing
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {τ : X → ℝ} (hτ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ τ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ g x (lorentzGrad g τ x) (lorentzGrad g τ x)) := by
  have hgrad := contMDiff_lorentzGrad g hτ_sm
  have hpair := g.contMDiff.clm_bundle_apply₂ hgrad hgrad
  exact fun x ↦ (contMDiffAt_totalSpace_iff.mp (hpair x)).2

/-- The temporal lapse function `α = (-g(∇τ, ∇τ))⁻¹` of a temporal function is smooth. -/
theorem contMDiff_temporalLapse {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (temporalLapse g τ) :=
  (contMDiff_grad_self_pairing g hτ.contMDiff).neg.inv₀ fun x ↦
    neg_ne_zero.mpr (hτ.grad_timelike x).ne

/-- The **spatial bilinear form** `ḡ = g + α dτ ⊗ dτ` in the Müller--Sánchez orthogonal
splitting of `g` along the temporal function `τ`. -/
@[expose] def temporalSpatialBilin (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g x + temporalLapse g τ x • (mvfderiv I τ x).smulRight (mvfderiv I τ x)

@[simp]
theorem temporalSpatialBilin_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) (v w : TangentSpace I x) :
    temporalSpatialBilin g τ x v w =
      g x v w + temporalLapse g τ x * mvfderiv I τ x v * mvfderiv I τ x w := by
  simp only [temporalSpatialBilin, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, mul_assoc]

theorem temporalSpatialBilin_symm (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) (v w : TangentSpace I x) :
    temporalSpatialBilin g τ x v w = temporalSpatialBilin g τ x w v := by
  simp only [temporalSpatialBilin_apply, g.apply_comm]
  ring

theorem temporalSpatialBilin_lorentzGrad_left
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (x : X) (w : TangentSpace I x) :
    temporalSpatialBilin g τ x (lorentzGrad g τ x) w = 0 := by
  have hne : g x (lorentzGrad g τ x) (lorentzGrad g τ x) ≠ 0 := (hτ.grad_timelike x).ne
  rw [apply_lorentzGrad_apply] at hne
  rw [temporalSpatialBilin_apply, temporalLapse_def, apply_lorentzGrad_apply,
    apply_lorentzGrad_apply]
  field_simp [hne]
  ring

/-- The spatial bilinear form `ḡ` is positive semidefinite on every tangent space. -/
theorem temporalSpatialBilin_nonneg {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (x : X) (v : TangentSpace I x) :
    0 ≤ temporalSpatialBilin g τ x v v := by
  set T := lorentzGrad g τ x
  set α := temporalLapse g τ x
  let u : TangentSpace I x := v + (α * mvfderiv I τ x v) • T
  have hT : g x T T < 0 := hτ.grad_timelike x
  have hT0 : g x T T ≠ 0 := hT.ne
  have hT0' : mvfderiv I τ x T ≠ 0 := by rwa [← apply_lorentzGrad_apply g τ x T]
  have hu : g x T u = 0 := by
    simp only [u, map_add, map_smul, smul_eq_mul, α, temporalLapse_def]
    rw [apply_lorentzGrad_apply]
    change mvfderiv I τ x v + (-g x T T)⁻¹ * mvfderiv I τ x v * g x T T = 0
    field_simp [hT0]
    ring
  have hnn : 0 ≤ g x u u := hg.nonneg_of_ortho_timelike hT hu
  have heq : temporalSpatialBilin g τ x v v = g x u u := by
    simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x T v,
      temporalSpatialBilin_apply, α, temporalLapse_def]
    have hTv : g x v T = mvfderiv I τ x v := apply_apply_lorentzGrad g τ x v
    have hTT : g x T T = mvfderiv I τ x T := apply_lorentzGrad_apply g τ x T
    rw [hTv, hTT]
    field_simp [hT0']
    ring
  rw [heq]
  exact hnn

/-- The spatial bilinear form `ḡ` is strictly positive definite on `ker(dτ_x)`. -/
theorem temporalSpatialBilin_pos_of_ker {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {x : X} {v : TangentSpace I x} (hker : mvfderiv I τ x v = 0) (hv : v ≠ 0) :
    0 < temporalSpatialBilin g τ x v v := by
  simp only [temporalSpatialBilin_apply, hker, mul_zero, add_zero]
  refine hg.pos_of_ortho_timelike (hτ.grad_timelike x) ?_ hv
  rwa [apply_lorentzGrad_apply]

/-- **Müller--Sánchez orthogonal decomposition**: `g = -α dτ² + ḡ`. -/
theorem muller_sanchez_decomp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : X → ℝ) (x : X) (v w : TangentSpace I x) :
    g x v w =
      -temporalLapse g τ x * mvfderiv I τ x v * mvfderiv I τ x w +
        temporalSpatialBilin g τ x v w := by
  rw [temporalSpatialBilin_apply]
  ring

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_smulRight_mvfderiv {τ : X → ℝ} (hτ : ContMDiff I 𝓘(ℝ, ℝ) ∞ τ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : X ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ((mvfderiv I τ x).smulRight (mvfderiv I τ x))) := by
  have hdτ := ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hτ)
  intro x₀
  have hd₀ := hdτ x₀
  rw [contMDiffAt_section_iff] at hd₀ ⊢
  let inst1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let inst2 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let inst3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let inst4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hd₀).clm_apply hd₀
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I : X → Type _) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : X → Type _) x₀)] with y hy
  have hyH : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, by simp⟩
  ext u w
  simp only [Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, map_smul, smul_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀) hyH (mvfderiv I τ y),
    hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  simp_rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt ℝ (fun _ : X ↦ ℝ) x₀) (by simp)]
  rfl

private theorem wickInner_pos {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTemporalFunction τ_or τ) (x : X) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < (temporalLapse g τ x)⁻¹ * g x v v + 2 * mvfderiv I τ x v * mvfderiv I τ x v := by
  have hα : 0 < (temporalLapse g τ x)⁻¹ := inv_pos.mpr (temporalLapse_pos hτ x)
  have hsp : 0 ≤ temporalSpatialBilin g τ x v v := temporalSpatialBilin_nonneg hg hτ x v
  have hsplit : (temporalLapse g τ x)⁻¹ * g x v v + 2 * mvfderiv I τ x v * mvfderiv I τ x v =
      mvfderiv I τ x v ^ 2 + (temporalLapse g τ x)⁻¹ * temporalSpatialBilin g τ x v v := by
    rw [temporalSpatialBilin_apply]
    have hne : temporalLapse g τ x ≠ 0 := (temporalLapse_pos hτ x).ne'
    field_simp [hne]
    ring
  rw [hsplit]
  by_cases hker : mvfderiv I τ x v = 0
  · rw [hker, sq, mul_zero, zero_add]
    exact mul_pos hα (temporalSpatialBilin_pos_of_ker hg hτ hker hv)
  · have h1 : 0 < mvfderiv I τ x v ^ 2 := sq_pos_iff.mpr hker
    have h2 : 0 ≤ (temporalLapse g τ x)⁻¹ * temporalSpatialBilin g τ x v v :=
      mul_nonneg hα.le hsp
    linarith

/-- The **Wick-rotated smooth Riemannian metric** `g_W = dτ² + α⁻¹ ḡ = α⁻¹ g + 2 dτ²`
associated to a temporal function `τ` on a Lorentzian spacetime `(X, g, τ_or)`. -/
@[expose] def wickMetric {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTemporalFunction τ_or τ) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x) where
  inner x :=
    (temporalLapse g τ x)⁻¹ • g x + (2 : ℝ) • (mvfderiv I τ x).smulRight (mvfderiv I τ x)
  symm x v w := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      g.apply_comm]
    ring
  pos x _ hv := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    simpa only [mul_assoc] using wickInner_pos hg hτ x hv
  isVonNBounded x := by
    let e := VectorBundle.continuousLinearEquivAt ℝ E (fun y : X ↦ TangentSpace I y) x
    let : IsNormableSpace ℝ (TangentSpace I x) := e.isNormableSpace
    let b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      (temporalLapse g τ x)⁻¹ • g x + (2 : ℝ) • (mvfderiv I τ x).smulRight (mvfderiv I τ x)
    let c := b.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
    have hc : Bornology.IsVonNBounded ℝ {v : E | c v v < 1} :=
      c.isVonNBounded_setOf_lt_one_of_pos fun v hv ↦ by
        have hv' : e.symm v ≠ 0 := fun h0 ↦ hv (e.symm.injective (by simpa using h0))
        simpa only [c, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
          b, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          mul_assoc] using wickInner_pos hg hτ x hv'
    refine (hc.image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    exact ⟨e v, by simpa [c, b] using hv, by simp⟩
  contMDiff := by
    have hinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (temporalLapse g τ x)⁻¹) :=
      (contMDiff_temporalLapse hτ).inv₀ fun x ↦ (temporalLapse_pos hτ x).ne'
    have h1 := hinv.smul_section g.contMDiff
    have h2 := (contMDiff_const (c := (2 : ℝ))).smul_section
      (contMDiff_smulRight_mvfderiv hτ.contMDiff)
    exact h1.add_section h2

@[simp]
theorem wickMetric_inner {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTemporalFunction τ_or τ) (x : X) (v w : TangentSpace I x) :
    (wickMetric hg hτ).inner x v w =
      (temporalLapse g τ x)⁻¹ * g x v w + 2 * mvfderiv I τ x v * mvfderiv I τ x w := by
  simp only [wickMetric, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem wickMetric_inner_eq_add_spatial {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (x : X) (v : TangentSpace I x) :
    (wickMetric hg hτ).inner x v v =
      mvfderiv I τ x v ^ 2 + (temporalLapse g τ x)⁻¹ * temporalSpatialBilin g τ x v v := by
  rw [wickMetric_inner, temporalSpatialBilin_apply]
  have hne : temporalLapse g τ x ≠ 0 := (temporalLapse_pos hτ x).ne'
  field_simp [hne]
  ring

theorem g_eq_wickMetric_sub_two_sq {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (x : X) (v : TangentSpace I x) :
    (temporalLapse g τ x)⁻¹ * g x v v =
      (wickMetric hg hτ).inner x v v - 2 * mvfderiv I τ x v ^ 2 := by
  rw [wickMetric_inner]
  ring

/-- For every tangent vector `v`, `|dτ(v)|` is bounded by the `g_W`-norm of `v`. -/
theorem abs_mvfderiv_le_wick_norm {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (x : X) (v : TangentSpace I x) :
    |mvfderiv I τ x v| ≤ Real.sqrt ((wickMetric hg hτ).inner x v v) := by
  have hα : 0 < (temporalLapse g τ x)⁻¹ := inv_pos.mpr (temporalLapse_pos hτ x)
  have hsp : 0 ≤ temporalSpatialBilin g τ x v v := temporalSpatialBilin_nonneg hg hτ x v
  have hle : mvfderiv I τ x v ^ 2 ≤ (wickMetric hg hτ).inner x v v := by
    rw [wickMetric_inner_eq_add_spatial]
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- For every causal tangent vector `v` (`g(v, v) ≤ 0`), the `g_W`-norm of `v` is bounded by
`√2 |dτ(v)|`. -/
theorem wick_norm_le_sqrt_two_mul_abs_mvfderiv {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {x : X} {v : TangentSpace I x} (hv : g x v v ≤ 0) :
    Real.sqrt ((wickMetric hg hτ).inner x v v) ≤ Real.sqrt 2 * |mvfderiv I τ x v| := by
  have hα : 0 < (temporalLapse g τ x)⁻¹ := inv_pos.mpr (temporalLapse_pos hτ x)
  have h1 : (temporalLapse g τ x)⁻¹ * g x v v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hv
  have h2 : (wickMetric hg hτ).inner x v v ≤ 2 * mvfderiv I τ x v ^ 2 := by
    have heq := g_eq_wickMetric_sub_two_sq hg hτ x v
    linarith
  have hsq : (wickMetric hg hτ).inner x v v ≤ (Real.sqrt 2 * |mvfderiv I τ x v|) ^ 2 := by
    calc (wickMetric hg hτ).inner x v v ≤ 2 * mvfderiv I τ x v ^ 2 := h2
      _ = (Real.sqrt 2 * |mvfderiv I τ x v|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

end WickMetric

section CompleteConformalAndBurtscher

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Helper: for any smooth function `f : X → ℝ`, the conformally rescaled metric
`g = φ · g₀` with `1 + ‖∇_{g₀} f‖²_{g₀} ≤ φ` makes `f` 1-Lipschitz for `riemannianEDist`. -/
private theorem ofReal_abs_sub_le_riemannianEDist_rescale [IsManifold I ∞ X]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (f : X → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {φ : X → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_ge : ∀ x, 1 + ‖mgradient I (f ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g₀ x)‖ ^ 2 ≤ φ x)
    (p q : X) :
    ENNReal.ofReal |f q - f p| ≤
      riemannianEDist I (WithMetric.toWithMetric (g₀.rescale φ hφ hφ_pos) p)
        (WithMetric.toWithMetric (g₀.rescale φ hφ hφ_pos) q) := by
  let g := g₀.rescale φ hφ hφ_pos
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  let u : ℝ → ℝ := (f ∘ WithMetric.ofWithMetric) ∘ γ
  have hf_with : ContMDiff I 𝓘(ℝ) ∞ (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) :=
    hf.comp WithMetric.contMDiff_ofWithMetric
  have hu_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 u (Icc 0 1) :=
    (hf_with.of_le (by simp)).comp_contMDiffOn hγ
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hu_sm
  have hu_cont : ContinuousOn u (Icc 0 1) := hu_cd.continuousOn
  have hderiv_at : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u (mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
        (curveVelocity I γ t)) t := by
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_at.mdifferentiableAt one_ne_zero
    have hhas : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) := by
      have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t) = mfderiv 𝓘(ℝ, ℝ) I γ t :=
        ContinuousLinearMap.ext_ring <| by
          change (1 : ℝ) • curveVelocity I γ t = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
          rw [one_smul, curveVelocity_apply]
      rw [heq]
      exact hmd_γ.hasMFDerivAt
    exact hasDerivAt_comp_curve (hf_with.mdifferentiable (by simp) (γ t)) hhas
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
        (curveVelocity I γ t)‖ ≤ ‖curveVelocity I γ t‖ := by
    intro t _
    set x : WithMetric g := γ t
    set v : TangentSpace I x := curveVelocity I γ t
    have hmvf : mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x v =
        inner ℝ (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v :=
      (inner_mgradient (I := I) (f := (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ)) v).symm
    rw [hmvf, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm
      (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v
    have hgrad_le : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ≤ 1 := by
      have hsq : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx_eq : x = WithMetric.toWithMetric g x.ofWithMetric :=
          (WithMetric.toWithMetric_ofWithMetric g x).symm
        rw [hx_eq, WithMetric.inner_mgradient_rescale (g := g₀) (hf := hφ) (hf_pos := hφ_pos),
          real_inner_self_eq_norm_sq]
        have hpos : 0 < φ x.ofWithMetric := hφ_pos x.ofWithMetric
        have hge := hφ_ge x.ofWithMetric
        rw [inv_mul_le_iff₀ hpos, mul_one]
        linarith
      nlinarith [norm_nonneg (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x)]
    calc |inner ℝ (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v|
        ≤ ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ * ‖v‖ := hcs
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hu'_cont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_u' : IntervalIntegrable (derivWithin u (Icc 0 1)) MeasureTheory.volume 0 1 :=
    hu'_cont.intervalIntegrable_of_Icc zero_le_one
  have hderiv_eq : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (derivWithin u (Icc 0 1) t) t := fun t ht ↦ by
    have h := hderiv_at t ht
    have heq : derivWithin u (Icc 0 1) t =
        mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
          (curveVelocity I γ t) := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact h.deriv
    rwa [heq]
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t = u 1 - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hu_cont hderiv_eq hint_u'
  have hu0 : u 0 = f p := by simp [u, hγ0]
  have hu1 : u 1 = f q := by simp [u, hγ1]
  have hdiff_le : |f q - f p| ≤ ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ := by
    rw [← hu0, ← hu1, ← hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in Ioc (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.integral_of_le zero_le_one
      _ = ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
  calc ENNReal.ofReal |f q - f p|
      ≤ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖) :=
        ENNReal.ofReal_le_ofReal hdiff_le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ₑ := by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          ((hu'_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have h := hderiv_at t ht
        have heq : derivWithin u (Icc 0 1) t =
            mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
              (curveVelocity I γ t) := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact h.deriv
        rw [heq, ← curveVelocity_apply, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbound t ht)
    _ = pathELength I γ 0 1 := pathELength_eq_lintegral_mfderiv_Ioo.symm

/-- **Conformal Nomizu--Ozeki theorem**: given any smooth Riemannian metric `g₀` on a preconnected
Hausdorff second-countable smooth manifold modelled on a finite-dimensional space, there exists a
smooth conformal factor `Ω ≥ 1` such that `g_R = Ω² g₀` is proper and complete. -/
theorem exists_complete_conformal_contMDiffRiemannianMetric
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [IsManifold I ∞ X]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    ∃ (Ω : X → ℝ) (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x),
      let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
      let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
      let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
      ProperSpace (WithMetric g_R) ∧ CompleteSpace (WithMetric g_R) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace X := inferInstance
  obtain ⟨f, hf_proper, -⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg (M := X) I
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := f.contMDiff
  have hgrad_sq_sm : ContMDiff I 𝓘(ℝ) ∞
      (fun x : X ↦ ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g₀ → ℝ)
        (WithMetric.toWithMetric g₀ x)‖ ^ 2) := by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) (WithMetric g₀) := by
      simpa using (inferInstance : IsManifold I ∞ (WithMetric g₀))
    have h1 : ContMDiff I 𝓘(ℝ) ∞
        (fun y : WithMetric g₀ ↦ ‖mgradient I (f ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
      contMDiff_norm_sq_mgradient (I := I) (n := ∞)
        (by simpa using hf_sm.comp WithMetric.contMDiff_ofWithMetric)
    exact h1.comp WithMetric.contMDiff_toWithMetric
  let φ : X → ℝ := fun x ↦
    1 + ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g₀ → ℝ)
      (WithMetric.toWithMetric g₀ x)‖ ^ 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_const.add hgrad_sq_sm
  have hφ_ge : ∀ x : X, 1 ≤ φ x := fun x ↦ by
    dsimp [φ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let Ω : X → ℝ := fun x ↦ Real.sqrt (φ x)
  have hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω := fun x ↦
    (Real.contDiffAt_sqrt (by have := hφ_ge x; positivity)).comp_contMDiffAt (hφ x)
  have hΩ_ge : ∀ x : X, 1 ≤ Ω x := fun x ↦ by
    simpa only [Ω, Real.sqrt_one] using Real.sqrt_le_sqrt (hφ_ge x)
  have hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
  have hΩ_sq_pos : ∀ x : X, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
  let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
  have hg_R_eq : (fun x ↦ Ω x ^ 2) = φ := funext fun x ↦
    Real.sq_sqrt ((zero_le_one : (0 : ℝ) ≤ 1).trans (hφ_ge x))
  refine ⟨Ω, hΩ, hΩ_ge, ?_⟩
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hproper : ProperSpace (WithMetric g_R) := by
    refine ⟨fun x r ↦ ?_⟩
    have hsub : closedBall x r ⊆
        (f ∘ WithMetric.ofWithMetric) ⁻¹' Icc (f x.ofWithMetric - r) (f x.ofWithMetric + r) := by
      intro y hy
      rw [mem_closedBall, dist_comm] at hy
      have hlip : ENNReal.ofReal |f y.ofWithMetric - f x.ofWithMetric| ≤
          riemannianEDist I x y := by
        have h := ofReal_abs_sub_le_riemannianEDist_rescale g₀ f hf_sm hΩ_sq hΩ_sq_pos
          (fun z ↦ by simp only [congrFun hg_R_eq z]; exact le_rfl)
          x.ofWithMetric y.ofWithMetric
        simpa only [WithMetric.toWithMetric_ofWithMetric] using h
      have hdist : |f y.ofWithMetric - f x.ofWithMetric| ≤ dist x y := by
        rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
        have h1 := ENNReal.toReal_mono (riemannianEDist_ne_top I x y) hlip
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      have habs : |f y.ofWithMetric - f x.ofWithMetric| ≤ r := hdist.trans hy
      rw [abs_le] at habs
      simp only [mem_preimage, Function.comp_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    have hcomp_pre : IsCompact ((f ∘ WithMetric.ofWithMetric : WithMetric g_R → ℝ) ⁻¹'
        Icc (f x.ofWithMetric - r) (f x.ofWithMetric + r)) := by
      have hprop : IsProperMap (f ∘ WithMetric.ofWithMetric : WithMetric g_R → ℝ) := by
        rw [← WithMetric.coe_homeomorph (g := g_R)]
        exact hf_proper.comp (WithMetric.homeomorph g_R).isProperMap
      exact hprop.isCompact_preimage isCompact_Icc
    exact hcomp_pre.of_isClosed_subset isClosed_closedBall hsub
  exact ⟨hproper, complete_of_proper⟩

section CompactComparison

/-- **Local-to-compact bi-Lipschitz extension**: on any topological space `Y`, two continuous
nonnegative functions `d₁, d₂ : Y → Y → ℝ` that are strictly positive off the diagonal on a compact
set `K` and locally bi-Lipschitz around every point of `K` are globally bi-Lipschitz on `K`. -/
theorem exists_biLip_on_compact_of_local {Y : Type*} [TopologicalSpace Y]
    (d₁ d₂ : Y → Y → ℝ) {K : Set Y} (hK : IsCompact K)
    (hd₁_cont : Continuous (fun p : Y × Y ↦ d₁ p.1 p.2))
    (hd₂_cont : Continuous (fun p : Y × Y ↦ d₂ p.1 p.2))
    (hd₁_nonneg : ∀ p ∈ K, ∀ q ∈ K, 0 ≤ d₁ p q)
    (hd₂_nonneg : ∀ p ∈ K, ∀ q ∈ K, 0 ≤ d₂ p q)
    (hd₁_pos : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → 0 < d₁ p q)
    (hd₂_pos : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → 0 < d₂ p q)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ C ≥ (1 : ℝ), ∀ p ∈ U, ∀ q ∈ U,
      (1 / C) * d₁ p q ≤ d₂ p q ∧ d₂ p q ≤ C * d₁ p q) :
    ∃ C ≥ (1 : ℝ), ∀ p ∈ K, ∀ q ∈ K,
      (1 / C) * d₁ p q ≤ d₂ p q ∧ d₂ p q ≤ C * d₁ p q := by
  by_contra hno
  have hseq : ∀ n : ℕ, ∃ p ∈ K, ∃ q ∈ K,
      ¬ ((1 / ((n : ℝ) + 1)) * d₁ p q ≤ d₂ p q ∧ d₂ p q ≤ ((n : ℝ) + 1) * d₁ p q) := by
    intro n
    by_contra hok
    push Not at hok
    exact hno ⟨(n : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) n], hok⟩
  choose p hp q hq hbad using hseq
  let z : ℕ → Y × Y := fun n ↦ (p n, q n)
  have hzK : ∀ n, z n ∈ K ×ˢ K := fun n ↦ ⟨hp n, hq n⟩
  have hz_tend : Tendsto z atTop (𝓟 (K ×ˢ K)) := tendsto_principal.mpr (Eventually.of_forall hzK)
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, hcl⟩ := (hK.prod hK).exists_clusterPt hz_tend
  have hcl_nat : ∀ W ∈ 𝓝 (a, b), ∀ N : ℕ, ∃ n ≥ N, z n ∈ W := fun W hW N ↦ by
    obtain ⟨w, hwW, n, hnN, rfl⟩ := hcl.nonempty_of_mem
      (inter_mem (mem_inf_of_left hW) (mem_inf_of_right (image_mem_map (Ici_mem_atTop N))))
    exact ⟨n, hnN, hwW⟩
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨U, hU, C, hC1, hCU⟩ := hloc a haK
    obtain ⟨N, hN⟩ := exists_nat_ge C
    obtain ⟨n, hnN, hnU⟩ := hcl_nat (U ×ˢ U) (prod_mem_nhds hU hU) N
    have hCn : C ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))
    obtain ⟨hlo, hhi⟩ := hCU (p n) hnU.1 (q n) hnU.2
    have hd₁_nn : 0 ≤ d₁ (p n) (q n) := hd₁_nonneg (p n) (hp n) (q n) (hq n)
    refine hbad n ⟨(mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by linarith) hCn) hd₁_nn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hCn hd₁_nn)⟩
  · have h1pos : 0 < d₁ a b := hd₁_pos a haK b hbK hab
    have h2pos : 0 < d₂ a b := hd₂_pos a haK b hbK hab
    let C₀ : ℝ := max 1 (max (4 * d₂ a b / d₁ a b) (4 * d₁ a b / d₂ a b))
    obtain ⟨N, hN⟩ := exists_nat_ge C₀
    have hW1 : {w : Y × Y | d₁ a b / 2 < d₁ w.1 w.2} ∈ 𝓝 (a, b) :=
      hd₁_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    have hW2 : {w : Y × Y | d₁ w.1 w.2 < 2 * d₁ a b} ∈ 𝓝 (a, b) :=
      hd₁_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    have hW3 : {w : Y × Y | d₂ a b / 2 < d₂ w.1 w.2} ∈ 𝓝 (a, b) :=
      hd₂_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    have hW4 : {w : Y × Y | d₂ w.1 w.2 < 2 * d₂ a b} ∈ 𝓝 (a, b) :=
      hd₂_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    obtain ⟨n, hnN, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩⟩ :=
      hcl_nat _ (inter_mem (inter_mem hW1 hW2) (inter_mem hW3 hW4)) N
    dsimp only [z, Set.mem_ofPred_eq] at h1a h1b h2a h2b
    have hC₀n : C₀ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))
    have hd₁_nn : 0 ≤ d₁ (p n) (q n) := hd₁_nonneg (p n) (hp n) (q n) (hq n)
    have hd₂_nn : 0 ≤ d₂ (p n) (q n) := hd₂_nonneg (p n) (hp n) (q n) (hq n)
    have hhi : d₂ (p n) (q n) ≤ ((n : ℝ) + 1) * d₁ (p n) (q n) := by
      have hc2 : 2 * d₂ a b = (4 * d₂ a b / d₁ a b) * (d₁ a b / 2) := by
        field_simp [h1pos.ne']; ring
      have hc3 : (4 * d₂ a b / d₁ a b) * (d₁ a b / 2) ≤ C₀ * d₁ (p n) (q n) :=
        mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) h1a.le (by positivity)
          (by positivity)
      exact h2b.le.trans (hc2 ▸ hc3.trans (mul_le_mul_of_nonneg_right hC₀n hd₁_nn))
    have hlo : (1 / ((n : ℝ) + 1)) * d₁ (p n) (q n) ≤ d₂ (p n) (q n) := by
      have hc2 : 2 * d₁ a b = (4 * d₁ a b / d₂ a b) * (d₂ a b / 2) := by
        field_simp [h2pos.ne']; ring
      have hc3 : (4 * d₁ a b / d₂ a b) * (d₂ a b / 2) ≤ C₀ * d₂ (p n) (q n) :=
        mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) h2a.le (by positivity)
          (by positivity)
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact h1b.le.trans (hc2 ▸ hc3.trans (mul_le_mul_of_nonneg_right hC₀n hd₂_nn))
    exact hbad n ⟨hlo, hhi⟩

variable [IsManifold I ∞ X]

/-- Pointwise comparison of path velocity enorms between two smooth Riemannian metrics `h₁, h₂`
when `h₂.inner (γ t) v v ≤ C ^ 2 * h₁.inner (γ t) v v`. -/
private theorem enorm_mfderiv_withMetric_le
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (γ : ℝ → X) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ v : TangentSpace I (γ t),
      h₂.inner (γ t) v v ≤ C ^ 2 * h₁.inner (γ t) v v) :
    ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₂ ∘ γ) t (1 : ℝ)‖ₑ ≤
      ENNReal.ofReal C *
        ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₁ ∘ γ) t (1 : ℝ)‖ₑ := by
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · set v : TangentSpace I (γ t) := mfderiv 𝓘(ℝ, ℝ) I γ t 1
    have hv₁ : mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₁ ∘ γ) t 1 =
        mfderiv I I (WithMetric.toWithMetric h₁) (γ t) v := by
      rw [mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hγ,
        ContinuousLinearMap.comp_apply]
    have hv₂ : mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₂ ∘ γ) t 1 =
        mfderiv I I (WithMetric.toWithMetric h₂) (γ t) v := by
      rw [mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hγ,
        ContinuousLinearMap.comp_apply]
    have hn₁ : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₁ ∘ γ) t 1‖ ^ 2 =
        h₁.inner (γ t) v v := by
      rw [hv₁, ← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hn₂ : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₂ ∘ γ) t 1‖ ^ 2 =
        h₂.inner (γ t) v v := by
      rw [hv₂, ← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hnorm_le : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₂ ∘ γ) t 1‖ ≤
        C * ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₁ ∘ γ) t 1‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
      rw [hn₂, mul_pow, hn₁]
      exact hle v
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  · have hnd₁ : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₁ ∘ γ) t := fun h ↦
      hγ <| by
        have h' := (WithMetric.hasMFDerivAt_ofWithMetric
          (WithMetric.toWithMetric h₁ (γ t))).mdifferentiableAt.comp t h
        simpa [Function.comp_def] using h'
    have hnd₂ : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric h₂ ∘ γ) t := fun h ↦
      hγ <| by
        have h' := (WithMetric.hasMFDerivAt_ofWithMetric
          (WithMetric.toWithMetric h₂ (γ t))).mdifferentiableAt.comp t h
        simpa [Function.comp_def] using h'
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd₁, mfderiv_zero_of_not_mdifferentiableAt hnd₂]
    change ‖(0 : ℝ →L[ℝ] TangentSpace I _) (1 : ℝ)‖ₑ ≤
      ENNReal.ofReal C * ‖(0 : ℝ →L[ℝ] TangentSpace I _) (1 : ℝ)‖ₑ
    simp

/-- For any conformal rescaling `g_R = Ω² g₀` with `Ω ≥ 1`, path lengths for `g₀` are bounded
above by path lengths for `g_R`. -/
theorem pathELength_le_rescale
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {Ω : X → ℝ} (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x)
    (γ : ℝ → X) (a b : ℝ) :
    let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
    let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
    let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
    pathELength I (WithMetric.toWithMetric g₀ ∘ γ) a b ≤
      pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b := by
  intro hΩ_sq hΩ_sq_pos g_R
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_
  have hle := enorm_mfderiv_withMetric_le g_R g₀ γ t zero_le_one fun v ↦ by
    rw [one_pow, one_mul, Bundle.ContMDiffRiemannianMetric.rescale_inner]
    have h1 : 1 ≤ Ω (γ t) ^ 2 := one_le_pow₀ (hΩ_ge (γ t))
    have hnn : 0 ≤ g₀.inner (γ t) v v := by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · exact (g₀.pos (γ t) v hv0).le
    exact le_mul_of_one_le_left hnn h1
  rw [ENNReal.ofReal_one, one_mul] at hle
  exact hle

/-- For any conformal rescaling `g_R = Ω² g₀` with `Ω ≥ 1`, the Riemannian extended distance for
`g₀` is bounded above by that for `g_R`. -/
theorem riemannianEDist_le_rescale
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {Ω : X → ℝ} (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x)
    (p q : X) :
    let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
    let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
    let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
    riemannianEDist I (WithMetric.toWithMetric g₀ p) (WithMetric.toWithMetric g₀ q) ≤
      riemannianEDist I (WithMetric.toWithMetric g_R p) (WithMetric.toWithMetric g_R q) := by
  intro hΩ_sq hΩ_sq_pos g_R
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  let γ₀ : ℝ → X := WithMetric.ofWithMetric ∘ γ
  have hγ₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (WithMetric.toWithMetric g₀ ∘ γ₀) (Icc 0 1) :=
    ((WithMetric.contMDiff_toWithMetric (k := 1)).comp
      (WithMetric.contMDiff_ofWithMetric (k := 1))).comp_contMDiffOn hγ
  have h0 : (WithMetric.toWithMetric g₀ ∘ γ₀) 0 = WithMetric.toWithMetric g₀ p := by
    change WithMetric.toWithMetric g₀ (γ 0).ofWithMetric = _
    rw [hγ0]
  have h1 : (WithMetric.toWithMetric g₀ ∘ γ₀) 1 = WithMetric.toWithMetric g₀ q := by
    change WithMetric.toWithMetric g₀ (γ 1).ofWithMetric = _
    rw [hγ1]
  have hed := riemannianEDist_le_pathELength hγ₀_sm h0 h1 zero_le_one
  have hlen := pathELength_le_rescale g₀ hΩ hΩ_ge γ₀ 0 1
  dsimp only at hlen
  have heq : WithMetric.toWithMetric g_R ∘ γ₀ = γ := funext fun t ↦ rfl
  rw [heq] at hlen
  exact hed.trans hlen

/-- Along any curve remaining in a set `K` where `Ω ≤ c_K` (`c_K ≥ 0`), the `g_R`-length for
`g_R = Ω² g₀` is at most `c_K` times the `g₀`-length. -/
theorem pathELength_rescale_le_of_mapsTo
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {Ω : X → ℝ} (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x)
    {K : Set X} {c_K : ℝ} (hcK : 0 ≤ c_K) (hΩ_le : ∀ x ∈ K, Ω x ≤ c_K)
    {γ : ℝ → X} {a b : ℝ} (hγK : MapsTo γ (Icc a b) K) :
    let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
    let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
    let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
    pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤
      ENNReal.ofReal c_K * pathELength I (WithMetric.toWithMetric g₀ ∘ γ) a b := by
  intro hΩ_sq hΩ_sq_pos g_R
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  refine enorm_mfderiv_withMetric_le g₀ g_R γ t hcK fun v ↦ ?_
  rw [Bundle.ContMDiffRiemannianMetric.rescale_inner]
  have hΩt : Ω (γ t) ≤ c_K := hΩ_le (γ t) (hγK ht)
  have hΩt0 : 0 ≤ Ω (γ t) := (zero_le_one : (0 : ℝ) ≤ 1).trans (hΩ_ge (γ t))
  have hsq : Ω (γ t) ^ 2 ≤ c_K ^ 2 := by nlinarith
  have hnn : 0 ≤ g₀.inner (γ t) v v := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (g₀.pos (γ t) v hv0).le
  exact mul_le_mul_of_nonneg_right hsq hnn

/-- On any compact set `K`, there exists `c_K ≥ 1` (`max_{x ∈ K} Ω(x)` when `K` is nonempty)
controlling `g_R`-lengths of curves inside `K` in terms of their `g₀`-lengths. -/
theorem exists_pathELength_rescale_le_of_compact
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {Ω : X → ℝ} (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x)
    {K : Set X} (hK : IsCompact K) :
    ∃ c_K ≥ (1 : ℝ), (∀ x ∈ K, Ω x ≤ c_K) ∧
      ∀ (γ : ℝ → X) (a b : ℝ), MapsTo γ (Icc a b) K →
        let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
        let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
        let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
        pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b ≤
          ENNReal.ofReal c_K * pathELength I (WithMetric.toWithMetric g₀ ∘ γ) a b := by
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hΩ.continuous.continuousOn
    refine ⟨Ω x₀, hΩ_ge x₀, fun x hx ↦ hmax hx, fun γ a b hγK ↦ ?_⟩
    exact pathELength_rescale_le_of_mapsTo g₀ hΩ hΩ_ge
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (hΩ_ge x₀)) (fun x hx ↦ hmax hx) hγK
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨1, le_rfl, fun _ hx ↦ False.elim (Set.notMem_empty _ hx), fun γ a b hγK ↦ ?_⟩
    exact pathELength_rescale_le_of_mapsTo g₀ hΩ hΩ_ge zero_le_one
      (fun _ hx ↦ False.elim (Set.notMem_empty _ hx)) hγK

/-- Local equivalence of two smooth Riemannian metric tensors on tangent spaces near a point. -/
private theorem exists_nhds_inner_le_mul
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x₀ : X) :
    ∃ V ∈ 𝓝 x₀, ∃ M ≥ (1 : ℝ), ∀ y ∈ V, ∀ v : TangentSpace I y,
      h₂.inner y v v ≤ M ^ 2 * h₁.inner y v v ∧
        h₁.inner y v v ≤ M ^ 2 * h₂.inner y v v := by
  obtain ⟨C₁, hC₁, h1a⟩ := eventually_norm_trivializationAt_lt E
    (fun x : WithMetric h₁ ↦ TangentSpace I x) (WithMetric.toWithMetric h₁ x₀)
  obtain ⟨C₁', hC₁', h1b⟩ := eventually_norm_symmL_trivializationAt_lt E
    (fun x : WithMetric h₁ ↦ TangentSpace I x) (WithMetric.toWithMetric h₁ x₀)
  obtain ⟨C₂, hC₂, h2a⟩ := eventually_norm_trivializationAt_lt E
    (fun x : WithMetric h₂ ↦ TangentSpace I x) (WithMetric.toWithMetric h₂ x₀)
  obtain ⟨C₂', hC₂', h2b⟩ := eventually_norm_symmL_trivializationAt_lt E
    (fun x : WithMetric h₂ ↦ TangentSpace I x) (WithMetric.toWithMetric h₂ x₀)
  have h1a' := (WithMetric.continuous_toWithMetric (g := h₁)).continuousAt.eventually h1a
  have h1b' := (WithMetric.continuous_toWithMetric (g := h₁)).continuousAt.eventually h1b
  have h2a' := (WithMetric.continuous_toWithMetric (g := h₂)).continuousAt.eventually h2a
  have h2b' := (WithMetric.continuous_toWithMetric (g := h₂)).continuousAt.eventually h2b
  let V : Set X := (chartAt H x₀).source ∩
    ({y | ‖(trivializationAt E (fun x : WithMetric h₁ ↦ TangentSpace I x)
        (WithMetric.toWithMetric h₁ x₀)).continuousLinearMapAt ℝ
        (WithMetric.toWithMetric h₁ y)‖ < C₁} ∩
      ({y | ‖(trivializationAt E (fun x : WithMetric h₁ ↦ TangentSpace I x)
          (WithMetric.toWithMetric h₁ x₀)).symmL ℝ (WithMetric.toWithMetric h₁ y)‖ < C₁'} ∩
        ({y | ‖(trivializationAt E (fun x : WithMetric h₂ ↦ TangentSpace I x)
            (WithMetric.toWithMetric h₂ x₀)).continuousLinearMapAt ℝ
            (WithMetric.toWithMetric h₂ y)‖ < C₂} ∩
          {y | ‖(trivializationAt E (fun x : WithMetric h₂ ↦ TangentSpace I x)
            (WithMetric.toWithMetric h₂ x₀)).symmL ℝ (WithMetric.toWithMetric h₂ y)‖ < C₂'})))
  have hV : V ∈ 𝓝 x₀ := inter_mem (chart_source_mem_nhds H x₀)
    (inter_mem h1a' (inter_mem h1b' (inter_mem h2a' h2b')))
  let M : ℝ := max 1 (max (C₂' * C₁) (C₁' * C₂))
  refine ⟨V, hV, M, le_max_left _ _, fun y ⟨hyc, hy1a, hy1b, hy2a, hy2b⟩ v ↦ ?_⟩
  let y₁ : WithMetric h₁ := WithMetric.toWithMetric h₁ y
  let y₂ : WithMetric h₂ := WithMetric.toWithMetric h₂ y
  let x₁ : WithMetric h₁ := WithMetric.toWithMetric h₁ x₀
  let x₂ : WithMetric h₂ := WithMetric.toWithMetric h₂ x₀
  let e₁ := trivializationAt E (fun x : WithMetric h₁ ↦ TangentSpace I x) x₁
  let e₂ := trivializationAt E (fun x : WithMetric h₂ ↦ TangentSpace I x) x₂
  have hy₁_base : y₁ ∈ e₁.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, WithMetric.mem_chartAt_source_iff]; exact hyc
  have hy₂_base : y₂ ∈ e₂.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, WithMetric.mem_chartAt_source_iff]; exact hyc
  let v₁ : TangentSpace I y₁ := v
  let v₂ : TangentSpace I y₂ := v
  have hn₁ : ‖v₁‖ ^ 2 = h₁.inner y v v := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
  have hn₂ : ‖v₂‖ ^ 2 = h₂.inner y v v := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
  let w : E := (e₁ ⟨y₁, v₁⟩).2
  have hw_eq : (e₂ ⟨y₂, v₂⟩).2 = w := by
    dsimp only [w, e₁, e₂]
    rw [WithMetric.trivializationAt_apply_snd x₁ y₁ v₁,
      WithMetric.trivializationAt_apply_snd x₂ y₂ v₂]
  have hw₁_clm : e₁.continuousLinearMapAt ℝ y₁ v₁ = w :=
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₁ hy₁_base v₁
  have hw₂_clm : e₂.continuousLinearMapAt ℝ y₂ v₂ = w :=
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₂ hy₂_base v₂).trans hw_eq
  have hv₁_eq : e₁.symmL ℝ y₁ w = v₁ := by
    rw [← hw₁_clm]; exact e₁.symmL_continuousLinearMapAt hy₁_base v₁
  have hv₂_eq : e₂.symmL ℝ y₂ w = v₂ := by
    rw [← hw₂_clm]; exact e₂.symmL_continuousLinearMapAt hy₂_base v₂
  have hw₁ : ‖w‖ ≤ C₁ * ‖v₁‖ := by
    rw [← hw₁_clm]; exact (e₁.continuousLinearMapAt ℝ y₁).le_of_opNorm_le hy1a.le v₁
  have hw₂ : ‖w‖ ≤ C₂ * ‖v₂‖ := by
    rw [← hw₂_clm]; exact (e₂.continuousLinearMapAt ℝ y₂).le_of_opNorm_le hy2a.le v₂
  have hv₂_le : ‖v₂‖ ≤ M * ‖v₁‖ := by
    calc ‖v₂‖ = ‖e₂.symmL ℝ y₂ w‖ := by rw [hv₂_eq]
      _ ≤ ‖e₂.symmL ℝ y₂‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂' * (C₁ * ‖v₁‖) := mul_le_mul hy2b.le hw₁ (norm_nonneg w) hC₂'.le
      _ ≤ M * ‖v₁‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  have hv₁_le : ‖v₁‖ ≤ M * ‖v₂‖ := by
    calc ‖v₁‖ = ‖e₁.symmL ℝ y₁ w‖ := by rw [hv₁_eq]
      _ ≤ ‖e₁.symmL ℝ y₁‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁' * (C₂ * ‖v₂‖) := mul_le_mul hy1b.le hw₂ (norm_nonneg w) hC₁'.le
      _ ≤ M * ‖v₂‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
  constructor
  · rw [← hn₂, ← hn₁, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg v₂) hv₂_le 2
  · rw [← hn₁, ← hn₂, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg v₁) hv₁_le 2

/-- Local distance bound from one Riemannian metric to another on a neighborhood where the metric
tensors are bounded by a constant `M`. -/
private theorem dist_le_mul_of_nhds_inner_le [T2Space X] [PreconnectedSpace X]
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {x₀ : X} {V : Set X} (hV : V ∈ 𝓝 x₀) {M : ℝ} (hM : 0 < M)
    (hinner : ∀ y ∈ V, ∀ v : TangentSpace I y, h₂.inner y v v ≤ M ^ 2 * h₁.inner y v v) :
    let _ : MetricSpace (WithMetric h₁) := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
    let _ : MetricSpace (WithMetric h₂) := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
    ∃ U ∈ 𝓝 x₀, ∀ p ∈ U, ∀ q ∈ U,
      dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ≤
        M * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) := by
  dsimp only
  let _ : MetricSpace (WithMetric h₁) := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
  let _ : MetricSpace (WithMetric h₂) := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
  have hV₁ : WithMetric.ofWithMetric ⁻¹' V ∈ 𝓝 (WithMetric.toWithMetric h₁ x₀) :=
    (WithMetric.continuous_ofWithMetric (g := h₁)).continuousAt.preimage_mem_nhds hV
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hV₁
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  let U : Set X := WithMetric.toWithMetric h₁ ⁻¹' ball (WithMetric.toWithMetric h₁ x₀) r
  have hU : U ∈ 𝓝 x₀ :=
    (WithMetric.continuous_toWithMetric (g := h₁)).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ hr)
  refine ⟨U, hU, fun p hp q hq ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / (M + 1)) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hpq : dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) <
      dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ :=
    lt_add_of_pos_right _ hδ
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I hpq
  let γ₀ : ℝ → X := WithMetric.ofWithMetric ∘ γ
  have hγ_maps : MapsTo γ₀ (Icc 0 1) V := by
    intro s hs
    have h1 : dist (WithMetric.toWithMetric h₁ p) (γ s) ≤
        (pathELength I γ 0 s).toReal := by
      have hed : edist (WithMetric.toWithMetric h₁ p) (γ s) ≤ pathELength I γ 0 s := by
        rw [← hγ0]
        exact IsRiemannianManifold.edist_le_pathELength
          (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hs.1
      have hne_top : pathELength I γ 0 s ≠ ⊤ := by
        have hlt : pathELength I γ 0 s < ⊤ :=
          (pathELength_mono le_rfl hs.2).trans_lt (hlen.trans_le le_top)
        exact hlt.ne
      rw [dist_edist]
      exact ENNReal.toReal_mono hne_top hed
    have h2 : (pathELength I γ 0 s).toReal <
        dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ := by
      have hle : pathELength I γ 0 s ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hs.2
      have hlt : pathELength I γ 0 s <
          ENNReal.ofReal (dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ) :=
        hle.trans_lt hlen
      have h3 := (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h3
    have hp_r : dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ x₀) < r := hp
    have hq_r : dist (WithMetric.toWithMetric h₁ q) (WithMetric.toWithMetric h₁ x₀) < r := hq
    have hpq_2r : dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) < 2 * r := by
      calc dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q)
          ≤ dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ x₀) +
            dist (WithMetric.toWithMetric h₁ x₀) (WithMetric.toWithMetric h₁ q) :=
          dist_triangle _ _ _
        _ < r + r := add_lt_add hp_r (by rwa [dist_comm])
        _ = 2 * r := by ring
    have hx₀_s : dist (γ s) (WithMetric.toWithMetric h₁ x₀) < R := by
      calc dist (γ s) (WithMetric.toWithMetric h₁ x₀)
          ≤ dist (γ s) (WithMetric.toWithMetric h₁ p) +
            dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ x₀) :=
          dist_triangle _ _ _
        _ < (dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ) + r := by
          rw [dist_comm (γ s)]
          exact add_lt_add (h1.trans_lt h2) hp_r
        _ < 2 * r + r / 2 + r := by
          have : δ ≤ r / 2 := min_le_right _ _
          linarith
        _ < R := by dsimp [r]; linarith
    exact hball (mem_ball.mpr hx₀_s)
  have hγ₂_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (WithMetric.toWithMetric h₂ ∘ γ₀) (Icc 0 1) :=
    ((WithMetric.contMDiff_toWithMetric (k := 1)).comp
      (WithMetric.contMDiff_ofWithMetric (k := 1))).comp_contMDiffOn hγ
  have hlen₂ : pathELength I (WithMetric.toWithMetric h₂ ∘ γ₀) 0 1 ≤
      ENNReal.ofReal M * pathELength I γ 0 1 := by
    simp only [pathELength_eq_lintegral_mfderiv_Icc]
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
    have heq : WithMetric.toWithMetric h₁ ∘ γ₀ = γ := funext fun t ↦ rfl
    rw [← heq]
    exact enorm_mfderiv_withMetric_le h₁ h₂ γ₀ s hM.le (hinner (γ₀ s) (hγ_maps hs))
  have hlen₂_le : pathELength I (WithMetric.toWithMetric h₂ ∘ γ₀) 0 1 ≤
      ENNReal.ofReal
        (M * (dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ)) := by
    refine hlen₂.trans ?_
    rw [ENNReal.ofReal_mul hM.le]
    gcongr
  have hne_top : pathELength I (WithMetric.toWithMetric h₂ ∘ γ₀) 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen₂_le
  have hdist₂ : dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ≤
      (pathELength I (WithMetric.toWithMetric h₂ ∘ γ₀) 0 1).toReal := by
    refine IsRiemannianManifold.dist_le_toReal_pathELength I hγ₂_sm ?_ ?_ zero_le_one hne_top
    · change WithMetric.toWithMetric h₂ (γ 0).ofWithMetric = _; rw [hγ0]
    · change WithMetric.toWithMetric h₂ (γ 1).ofWithMetric = _; rw [hγ1]
  have hdist₂_le : (pathELength I (WithMetric.toWithMetric h₂ ∘ γ₀) 0 1).toReal ≤
      M * (dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen₂_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hMδ : M * δ ≤ ε := by
    have h1 : δ ≤ ε / (M + 1) := min_le_left _ _
    calc M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left h1 hM.le
      _ ≤ (M + 1) * (ε / (M + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by linarith)
  calc dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q)
      ≤ M * (dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + δ) :=
        hdist₂.trans hdist₂_le
    _ = M * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + M * δ := by ring
    _ ≤ M * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) + ε := by linarith

/-- **Burtscher's theorem**: any two smooth Riemannian metrics `h₁, h₂` on a preconnected Hausdorff
finite-dimensional smooth manifold are bi-Lipschitz equivalent on every compact subset `K`. -/
theorem exists_biLip_riemannianDist_on_compact [T2Space X] [PreconnectedSpace X]
    (h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {K : Set X} (hK : IsCompact K) :
    let _ : MetricSpace (WithMetric h₁) := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
    let _ : MetricSpace (WithMetric h₂) := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
    ∃ C ≥ (1 : ℝ), ∀ p ∈ K, ∀ q ∈ K,
      (1 / C) * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) ≤
        dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ∧
      dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q) ≤
        C * dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q) := by
  dsimp only
  let _ : MetricSpace (WithMetric h₁) := MetricSpace.ofRiemannianMetric I (WithMetric h₁)
  let _ : MetricSpace (WithMetric h₂) := MetricSpace.ofRiemannianMetric I (WithMetric h₂)
  let d₁ : X → X → ℝ := fun p q ↦ dist (WithMetric.toWithMetric h₁ p) (WithMetric.toWithMetric h₁ q)
  let d₂ : X → X → ℝ := fun p q ↦ dist (WithMetric.toWithMetric h₂ p) (WithMetric.toWithMetric h₂ q)
  have hd₁_cont : Continuous (fun p : X × X ↦ d₁ p.1 p.2) :=
    (continuous_dist (α := WithMetric h₁)).comp
      (((WithMetric.continuous_toWithMetric (g := h₁)).comp continuous_fst).prodMk
        ((WithMetric.continuous_toWithMetric (g := h₁)).comp continuous_snd))
  have hd₂_cont : Continuous (fun p : X × X ↦ d₂ p.1 p.2) :=
    (continuous_dist (α := WithMetric h₂)).comp
      (((WithMetric.continuous_toWithMetric (g := h₂)).comp continuous_fst).prodMk
        ((WithMetric.continuous_toWithMetric (g := h₂)).comp continuous_snd))
  refine exists_biLip_on_compact_of_local d₁ d₂ hK hd₁_cont hd₂_cont
    (fun _ _ _ _ ↦ dist_nonneg) (fun _ _ _ _ ↦ dist_nonneg) ?_ ?_ ?_
  · intro p _ q _ hpq
    exact dist_pos.mpr fun heq ↦ hpq (WithMetric.toWithMetric_injective h₁ heq)
  · intro p _ q _ hpq
    exact dist_pos.mpr fun heq ↦ hpq (WithMetric.toWithMetric_injective h₂ heq)
  · intro x₀ _
    obtain ⟨V, hV, M, hM1, hinner⟩ := exists_nhds_inner_le_mul h₁ h₂ x₀
    obtain ⟨U₁₂, hU₁₂, hle₁₂⟩ := dist_le_mul_of_nhds_inner_le h₁ h₂ hV (by linarith)
      fun y hy v ↦ (hinner y hy v).1
    obtain ⟨U₂₁, hU₂₁, hle₂₁⟩ := dist_le_mul_of_nhds_inner_le h₂ h₁ hV (by linarith)
      fun y hy v ↦ (hinner y hy v).2
    refine ⟨U₁₂ ∩ U₂₁, inter_mem hU₁₂ hU₂₁, M, hM1, fun p hp q hq ↦ ⟨?_, hle₁₂ p hp.1 q hq.1⟩⟩
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hle₂₁ p hp.2 q hq.2

/-- **Conformal distance comparison on compact sets** (`lem:complete`): for `g_R = Ω² g₀` with
`Ω ≥ 1`, on any compact set `K` and any prescribed lower bound `c_K`, there exists `C_K ≥ c_K`
such that `d_{g₀}(p, q) ≤ d_{g_R}(p, q) ≤ C_K d_{g₀}(p, q)` for all `p, q ∈ K`. -/
theorem exists_biLip_conformal_on_compact [T2Space X] [PreconnectedSpace X]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {Ω : X → ℝ} (hΩ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Ω) (hΩ_ge : ∀ x : X, 1 ≤ Ω x)
    {K : Set X} (hK : IsCompact K) (c_K : ℝ) :
    let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
    let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
    let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
    let _ : MetricSpace (WithMetric g₀) := MetricSpace.ofRiemannianMetric I (WithMetric g₀)
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    ∃ C_K ≥ c_K, ∀ p ∈ K, ∀ q ∈ K,
      dist (WithMetric.toWithMetric g₀ p) (WithMetric.toWithMetric g₀ q) ≤
        dist (WithMetric.toWithMetric g_R p) (WithMetric.toWithMetric g_R q) ∧
      dist (WithMetric.toWithMetric g_R p) (WithMetric.toWithMetric g_R q) ≤
        C_K * dist (WithMetric.toWithMetric g₀ p) (WithMetric.toWithMetric g₀ q) := by
  dsimp only
  let hΩ_sq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Ω x ^ 2) := hΩ.pow 2
  let hΩ_sq_pos : ∀ x, 0 < Ω x ^ 2 := fun x ↦ by have := hΩ_ge x; positivity
  let g_R := g₀.rescale (fun x ↦ Ω x ^ 2) hΩ_sq hΩ_sq_pos
  let _ : MetricSpace (WithMetric g₀) := MetricSpace.ofRiemannianMetric I (WithMetric g₀)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨C, -, hC⟩ := exists_biLip_riemannianDist_on_compact g₀ g_R hK
  refine ⟨max C c_K, le_max_right _ _, fun p hp q hq ↦ ⟨?_, ?_⟩⟩
  · rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I,
      IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
    exact ENNReal.toReal_mono (riemannianEDist_ne_top I _ _)
      (riemannianEDist_le_rescale g₀ hΩ hΩ_ge p q)
  · exact (hC p hp q hq).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end CompactComparison

end CompleteConformalAndBurtscher

section Witness

/-- `2`-dimensional Minkowski space `minkowskiMetric2` has Lorentzian signature `(1, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric2 :
    IsLorentzianMetric 1 (minkowskiMetric2 :
      ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)) := by
  rw [isLorentzianMetric_iff]
  intro x
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
    (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
  let e : (minkowskiMetric2 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv
      map_app' := fun v ↦ by
        change (v : ℝ × ℝ).1 * (v : ℝ × ℝ).1 + -((v : ℝ × ℝ).2 * (v : ℝ × ℝ).2) =
          minkowskiMetric2 x v v
        rw [minkowskiMetric2_apply]
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

private theorem mvfderiv_snd_minkowski (x : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (Prod.snd : ℝ × ℝ → ℝ) x v = (v : ℝ × ℝ).2 := by
  have h : (Prod.snd : ℝ × ℝ → ℝ) = ContinuousLinearMap.snd ℝ ℝ ℝ := rfl
  rw [h, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

private theorem lorentzGrad_snd_minkowski (x : ℝ × ℝ) :
    (lorentzGrad minkowskiMetric2 (Prod.snd : ℝ × ℝ → ℝ) x : ℝ × ℝ) = (0, -1) := by
  let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((0 : ℝ), (-1 : ℝ))
  refine ((eq_lorentzGrad_iff minkowskiMetric2 Prod.snd x u).mpr fun w ↦ ?_).symm
  rw [minkowskiMetric2_apply, mvfderiv_snd_minkowski]
  change (0 : ℝ) * (w : ℝ × ℝ).1 - (-1 : ℝ) * (w : ℝ × ℝ).2 = (w : ℝ × ℝ).2
  ring

/-- **Non-vacuity witness**: on `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`,
the coordinate function `τ(x, t) = t` is a steep temporal function, with lapse `1` and Wick metric
equal to the standard Euclidean inner product `v.1 * w.1 + v.2 * w.2`. -/
theorem minkowski_snd_steepTemporal_and_wickMetric :
    ∃ (hτ : IsSteepTemporalFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ)),
      (∀ x : ℝ × ℝ, temporalLapse minkowskiMetric2 Prod.snd x = 1) ∧
      (∀ (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (wickMetric isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction).inner x v w =
          (v : ℝ × ℝ).1 * (w : ℝ × ℝ).1 + (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2) := by
  have hτ_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
  have hτ : IsSteepTemporalFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) := by
    refine ⟨⟨hτ_sm, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · have heq : -lorentzGrad minkowskiMetric2 Prod.snd x = minkowskiTimeOrientation2 x := by
        apply Prod.ext
        · change -(lorentzGrad minkowskiMetric2 Prod.snd x : ℝ × ℝ).1 =
            (minkowskiTimeOrientation2 x : ℝ × ℝ).1
          rw [lorentzGrad_snd_minkowski, minkowskiTimeOrientation2_apply]; norm_num
        · change -(lorentzGrad minkowskiMetric2 Prod.snd x : ℝ × ℝ).2 =
            (minkowskiTimeOrientation2 x : ℝ × ℝ).2
          rw [lorentzGrad_snd_minkowski, minkowskiTimeOrientation2_apply]; norm_num
      rw [heq]
      exact minkowskiTimeOrientation2.isFutureTimelikeVector_self x
    · rw [minkowskiMetric2_apply, lorentzGrad_snd_minkowski]
      norm_num
  have hlapse : ∀ x : ℝ × ℝ, temporalLapse minkowskiMetric2 Prod.snd x = 1 := fun x ↦ by
    rw [temporalLapse_def, minkowskiMetric2_apply, lorentzGrad_snd_minkowski]
    norm_num
  refine ⟨hτ, hlapse, fun x v w ↦ ?_⟩
  rw [wickMetric_inner, hlapse, minkowskiMetric2_apply, mvfderiv_snd_minkowski,
    mvfderiv_snd_minkowski]
  ring

/-- **Negative witness**: on `2`-dimensional Minkowski space, `τ(x, t) = t / 2` is temporal
(`IsTemporalFunction`) yet not steep (`¬ IsSteepTemporalFunction`), and the constant zero function
is not temporal (`¬ IsTemporalFunction`). -/
theorem minkowski_temporal_not_steep_and_not_temporal_witness :
    (IsTemporalFunction minkowskiTimeOrientation2 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2) ∧
      ¬ IsSteepTemporalFunction minkowskiTimeOrientation2 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2)) ∧
    ¬ IsTemporalFunction minkowskiTimeOrientation2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2
  have hf_grad (x : ℝ × ℝ) :
      (lorentzGrad minkowskiMetric2 f x : ℝ × ℝ) = (0, -(1 / 2 : ℝ)) := by
    let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((0 : ℝ), -(1 / 2 : ℝ))
    refine ((eq_lorentzGrad_iff minkowskiMetric2 f x u).mpr fun w ↦ ?_).symm
    have hd : fderiv ℝ f x = (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
    rw [minkowskiMetric2_apply, mvfderiv_eq_fderiv, hd]
    change (0 : ℝ) * (w : ℝ × ℝ).1 - (-(1 / 2 : ℝ)) * (w : ℝ × ℝ).2 = (1 / 2 : ℝ) * (w : ℝ × ℝ).2
    ring
  refine ⟨⟨⟨(contDiff_const.mul contDiff_snd).contMDiff, fun x ↦ ?_⟩, ?_⟩, ?_⟩
  · rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply]
    have hneg1 : (-lorentzGrad minkowskiMetric2 f x : ℝ × ℝ).1 = 0 := by
      change -(lorentzGrad minkowskiMetric2 f x : ℝ × ℝ).1 = 0
      rw [hf_grad]; norm_num
    have hneg2 : (-lorentzGrad minkowskiMetric2 f x : ℝ × ℝ).2 = 1 / 2 := by
      change -(lorentzGrad minkowskiMetric2 f x : ℝ × ℝ).2 = 1 / 2
      rw [hf_grad]; norm_num
    rw [hneg1, hneg2]
    constructor <;> norm_num
  · intro hs
    have h0 := hs.2 (0, 0)
    rw [minkowskiMetric2_apply, hf_grad] at h0
    norm_num at h0
  · intro hzero
    have h0 := (isFutureTimelikeVector_iff _ _ _).mp (hzero.2 (0, 0))
    have hgrad0 : lorentzGrad minkowskiMetric2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (0, 0) = 0 := by
      refine ((eq_lorentzGrad_iff minkowskiMetric2 _ (0, 0) 0).mpr fun w ↦ ?_).symm
      simp [mvfderiv_const]
    have h01 := h0.1
    simp only [hgrad0, neg_zero, map_zero, lt_self_iff_false] at h01

end Witness

end TauCeti.Manifold

end
