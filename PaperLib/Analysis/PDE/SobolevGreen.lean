/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BiharmonicCalderonZygmund
public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import PaperLib.Analysis.WholeSpaceSchrodinger.RellichPotential
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.PDE.BiharmonicBoundedPotential
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Space Sobolev Green Identities, Shifted Operators, and Bounded Potentials

This module develops canonical whole-space `L²(E)` bridges, first- and second-order Sobolev Green
identities, densely defined surjective shifted elliptic operators, and bounded-continuous potential
multiplication on a finite-dimensional real inner product space `E` equipped with Lebesgue measure
`volume`:

1. **Whole-space Sobolev bridges**: continuous real-linear value inclusions, forgetting maps, and
   weak differential operators from `TauCeti.W1p`, `TauCeti.Wkp`, and `TauCeti.LaplacianH2Space`
   into `Lp ℝ 2 (volume : Measure E)` and `Lp E 2 (volume : Measure E)`, together with injectivity,
   dense-range, and Hilbert inner-product decomposition theorems.
2. **First Sobolev Green identity and shifted Laplacian `1 - Δ_w`**: the integration-by-parts
   identity `⟪-Δ_w u, w⟫_{L²} = ⟪∇_w u, ∇_w w⟫_{L²}` for `u ∈ W^{2,2}(E)` and `w ∈ W^{1,2}(E)`,
   and the densely defined surjective partial linear operator `shiftedNegLaplacianPMap` on
   `W^{1,2}(E)` representing the `W^{1,2}(E)` inner product.
3. **Biharmonic Sobolev Green identity and shifted biharmonic operator `1 + Δ²_w`**: the
   fourth-order Green identity `⟪Δ²_w u, w⟫_{L²} = ⟪Δ_w u, Δ_w w⟫_{L²}` for `u ∈ W^{4,2}(E)` and
   `w ∈ LaplacianH2Space E`, and the densely defined surjective partial linear operator
   `shiftedBiharmonicPMap` on `LaplacianH2Space E` representing the Laplacian-graph inner product.
4. **Bounded-continuous potential multiplication on `L²(E)` and Gaussian benchmark on `ℝ`**: the
   continuous symmetric multiplication operator `mulBoundedContL2 V` for `V : E →ᵇ ℝ` with operator
   norm and quadratic-form bounds, together with a concrete one-dimensional Gaussian witness
   verifying strictly positive `L²` value and weak-gradient norms under standard Lean axioms.

## Main declarations

* `SobolevGreen.toWholeL2`, `SobolevGreen.toWholeVecL2`,
  `SobolevGreen.w1pValueL2`, `SobolevGreen.w1pGradL2`,
  `SobolevGreen.injective_w1pValueL2`, `SobolevGreen.denseRange_w1pValueL2`,
  `SobolevGreen.inner_w1p_eq`.
* `SobolevGreen.w22ToW1p`, `SobolevGreen.w22ValueL2`,
  `SobolevGreen.w22LaplacianL2`, `SobolevGreen.w1pValueL2_w22ToW1p`,
  `SobolevGreen.injective_w22ValueL2`, `SobolevGreen.injective_w22ToW1p`,
  `SobolevGreen.denseRange_w22ToW1p`, `SobolevGreen.denseRange_w22ValueL2`,
  `SobolevGreen.inner_neg_w22LaplacianL2_eq_grad`,
  `SobolevGreen.shiftedNegLaplacianPMap`,
  `SobolevGreen.dense_shiftedNegLaplacianPMap_domain`,
  `SobolevGreen.inner_shiftedNegLaplacianPMap`,
  `SobolevGreen.surjective_shiftedNegLaplacianPMap`.
* `SobolevGreen.h2ValueL2`, `SobolevGreen.h2LaplacianL2`,
  `SobolevGreen.injective_h2ValueL2`, `SobolevGreen.denseRange_h2ValueL2`,
  `SobolevGreen.inner_laplacianH2Space_eq`, `SobolevGreen.w42ToH2`,
  `SobolevGreen.w42BiharmonicL2`,
  `SobolevGreen.inner_w42BiharmonicL2_eq_laplacian`,
  `SobolevGreen.shiftedBiharmonicPMap`,
  `SobolevGreen.dense_shiftedBiharmonicPMap_domain`,
  `SobolevGreen.inner_shiftedBiharmonicPMap`,
  `SobolevGreen.surjective_shiftedBiharmonicPMap`.
* `SobolevGreen.mulBoundedContL2`, `SobolevGreen.mulBoundedContL2_ae`,
  `SobolevGreen.opNorm_mulBoundedContL2_le`,
  `SobolevGreen.inner_mulBoundedContL2`,
  `SobolevGreen.inner_mulBoundedContL2_self`,
  `SobolevGreen.inner_mulBoundedContL2_self_nonneg`,
  `SobolevGreen.real_gaussianH2_value_and_grad_pos`.

## References

* Ryo Ikehata, *A role of potential on L^{2}-estimates for some evolution equations*,
  arXiv:2211.03389 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SobolevGreen

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient NNReal Real
  RealInnerProductSpace SchwartzMap Topology

universe u

private lemma volume_restrict_top (α : Type*) [TopologicalSpace α] [MeasureSpace α] :
    (volume : Measure α).restrict ((⊤ : Opens α) : Set α) = (volume : Measure α) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_ae_restrict_top {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), p x) :
    ∀ᵐ x ∂μ, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-! ### 1. Whole-space Sobolev bridges, first Green identity, and shifted Laplacian -/

section SobolevGreenAndShiftedOperators

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear isometric identification of `L²` on `(⊤ : Opens E)` with whole-space
`Lp ℝ 2 (volume : Measure E)`. -/
def toWholeL2 :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure E) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E)

/-- Linear isometric identification of vector-valued `L²(⊤; E)` with whole-space `Lp E 2 volume`. -/
def toWholeVecL2 :
    Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≃ₗᵢ[ℝ]
      Lp E 2 (volume : Measure E) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E)

private lemma coeFn_toWholeL2
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (x : E) :
    (toWholeL2 f : E → ℝ) x = (f : E → ℝ) x :=
  TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E) f x

private lemma coeFn_toWholeVecL2
    (f : Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (x : E) :
    (toWholeVecL2 f : E → E) x = (f : E → E) x :=
  TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E) f x

/-- Continuous real-linear value inclusion `W^{1,2}(E) →L[ℝ] L²(E)`. -/
def w1pValueL2 : TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p.value

/-- Unapplied definition of `w1pValueL2`. -/
theorem w1pValueL2_def :
    w1pValueL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p.value := by
  rfl

/-- Applying `w1pValueL2` casts `TauCeti.W1p.value` to whole-space `L²(E)`. -/
theorem w1pValueL2_apply (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    w1pValueL2 u = toWholeL2 (TauCeti.W1p.value u) := by
  rw [w1pValueL2_def, ContinuousLinearMap.comp_apply]
  rfl

/-- Continuous real-linear weak-gradient map `W^{1,2}(E) →L[ℝ] L²(E; E)`. -/
def w1pGradL2 : TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp E 2 (volume : Measure E) :=
  toWholeVecL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p.gradient

/-- Unapplied definition of `w1pGradL2`. -/
theorem w1pGradL2_def :
    w1pGradL2 (E := E) =
      toWholeVecL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p.gradient := by
  rfl

/-- Applying `w1pGradL2` casts `TauCeti.W1p.gradient` to whole-space `L²(E; E)`. -/
theorem w1pGradL2_apply (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    w1pGradL2 u = toWholeVecL2 (TauCeti.W1p.gradient u) := by
  rw [w1pGradL2_def, ContinuousLinearMap.comp_apply]
  rfl

/-- The `L²` value projection on `W^{1,2}(E)` is injective. -/
theorem injective_w1pValueL2 : Function.Injective (w1pValueL2 (E := E)) := fun u v h ↦ by
  rw [w1pValueL2_apply, w1pValueL2_apply] at h
  exact TauCeti.W1p.ext_value (toWholeL2.injective h)

private lemma w1pValueL2_ofTestFunction_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
  have h1 := ae_of_ae_restrict_top
    (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := ⊤) 2 φ)
  filter_upwards [h1] with x hx
  rw [w1pValueL2_apply, coeFn_toWholeL2, TauCeti.W1p.value_ofTestFunctionₗ, hx]

/-- `W^{1,2}(E)` embeds with dense range into `L²(E)`. -/
theorem denseRange_w1pValueL2 : DenseRange (w1pValueL2 (E := E)) := by
  let S := {φ : 𝓢(E, ℝ) // HasCompactSupport (φ : E → ℝ)}
  have hd_sub : DenseRange (Subtype.val : S → 𝓢(E, ℝ)) := by
    change Dense (Set.range (Subtype.val : S → 𝓢(E, ℝ)))
    rw [Subtype.range_val_subtype]
    exact SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)
  have hd_lp : DenseRange (fun φ : S ↦ SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E) φ.val) :=
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).comp hd_sub
      (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)).continuous
  refine hd_lp.mono ?_
  rintro _ ⟨φ, rfl⟩
  let χ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ.val, φ.val.smooth ⊤, φ.property, Set.subset_univ _⟩
  refine ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ, Lp.ext ?_⟩
  exact (w1pValueL2_ofTestFunction_ae χ).trans
    (φ.val.coeFn_toLp (p := 2) two_ne_zero volume).symm

/-- The `W^{1,2}(E)` Hilbert inner product decomposes into `L²` value and gradient pairings. -/
theorem inner_w1p_eq (u w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ⟪u, w⟫_ℝ = ⟪w1pValueL2 u, w1pValueL2 w⟫_ℝ + ⟪w1pGradL2 u, w1pGradL2 w⟫_ℝ := by
  have hnorm (z : TauCeti.W1p (volume : Measure E) ⊤ 2) :
      ‖z‖ ^ 2 = ‖w1pValueL2 z‖ ^ 2 + ‖w1pGradL2 z‖ ^ 2 := by
    rw [w1pValueL2_apply, w1pGradL2_apply, toWholeL2.norm_map, toWholeVecL2.norm_map,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have h1 := norm_add_sq_real u w
  have h2 := norm_add_sq_real (w1pValueL2 u) (w1pValueL2 w)
  have h3 := norm_add_sq_real (w1pGradL2 u) (w1pGradL2 w)
  rw [hnorm (u + w), hnorm u, hnorm w, map_add (w1pValueL2 (E := E)),
    map_add (w1pGradL2 (E := E))] at h1
  linarith

/-- Continuous linear forgetting map `W^{2,2}(E) →L[ℝ] W^{1,2}(E)`. -/
def w22ToW1p :
    TauCeti.Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] TauCeti.W1p (volume : Measure E) ⊤ 2 :=
  TauCeti.Wkp.firstOrderL 1

/-- Unapplied definition of `w22ToW1p`. -/
theorem w22ToW1p_def : w22ToW1p (E := E) = TauCeti.Wkp.firstOrderL 1 := by rfl

/-- Applying `w22ToW1p` extracts the first-order Sobolev part `TauCeti.Wkp.firstOrder 1`. -/
theorem w22ToW1p_apply (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    w22ToW1p u = TauCeti.Wkp.firstOrder 1 u := by
  rw [w22ToW1p_def, TauCeti.Wkp.firstOrderL_apply]

/-- Continuous real-linear value inclusion `W^{2,2}(E) →L[ℝ] L²(E)`. -/
def w22ValueL2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp (TauCeti.Wkp.valueL 2)

/-- Unapplied definition of `w22ValueL2`. -/
theorem w22ValueL2_def :
    w22ValueL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp (TauCeti.Wkp.valueL 2) := by
  rfl

/-- Applying `w22ValueL2` casts `TauCeti.Wkp.value 2` to whole-space `L²(E)`. -/
theorem w22ValueL2_apply (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    w22ValueL2 u = toWholeL2 (TauCeti.Wkp.value 2 u) := by
  rw [w22ValueL2_def, ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply]
  rfl

/-- Continuous real-linear weak Laplacian `Δ_w : W^{2,2}(E) →L[ℝ] L²(E)`. -/
def w22LaplacianL2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.Wkp.laplacianL2

/-- Unapplied definition of `w22LaplacianL2`. -/
theorem w22LaplacianL2_def :
    w22LaplacianL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.Wkp.laplacianL2 (E := E)) := by
  rfl

/-- Applying `w22LaplacianL2` casts `TauCeti.Wkp.laplacianL2` to whole-space `L²(E)`. -/
theorem w22LaplacianL2_apply (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    w22LaplacianL2 u = toWholeL2 (TauCeti.Wkp.laplacianL2 u) := by
  rw [w22LaplacianL2_def, ContinuousLinearMap.comp_apply]
  rfl

/-- Compatibility of `w1pValueL2` and `w22ValueL2` along `w22ToW1p`. -/
@[grind =]
theorem w1pValueL2_w22ToW1p (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    w1pValueL2 (w22ToW1p u) = w22ValueL2 u := by
  rw [w1pValueL2_apply, w22ToW1p_apply, TauCeti.Wkp.value_firstOrder, w22ValueL2_apply]

/-- The `L²` value projection on `W^{2,2}(E)` is injective. -/
theorem injective_w22ValueL2 : Function.Injective (w22ValueL2 (E := E)) := fun u v h ↦ by
  rw [w22ValueL2_apply, w22ValueL2_apply] at h
  exact TauCeti.Wkp.ext 2 (toWholeL2.injective h)

/-- The inclusion `w22ToW1p : W^{2,2}(E) →L[ℝ] W^{1,2}(E)` is injective. -/
theorem injective_w22ToW1p : Function.Injective (w22ToW1p (E := E)) := fun u v h ↦
  injective_w22ValueL2 <| by rw [← w1pValueL2_w22ToW1p, ← w1pValueL2_w22ToW1p, h]

private lemma w22ToW1p_ofTestFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    w22ToW1p (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ := by
  apply TauCeti.W1p.ext_value
  rw [w22ToW1p_apply, TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
    TauCeti.W1p.value_ofTestFunctionₗ]

/-- `W^{2,2}(E)` embeds with dense range into `W^{1,2}(E)`. -/
theorem denseRange_w22ToW1p : DenseRange (w22ToW1p (E := E)) := by
  refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ, w22ToW1p_ofTestFunction φ⟩

/-- `W^{2,2}(E)` embeds with dense range into `L²(E)`. -/
theorem denseRange_w22ValueL2 : DenseRange (w22ValueL2 (E := E)) := by
  have heq : (w22ValueL2 (E := E) : _ → _) = w1pValueL2 ∘ w22ToW1p :=
    funext fun u ↦ (w1pValueL2_w22ToW1p u).symm
  rw [heq]
  exact denseRange_w1pValueL2.comp denseRange_w22ToW1p w1pValueL2.continuous

/-- **First Sobolev Green identity on `E`**: for every `u ∈ W^{2,2}(E)` and `w ∈ W^{1,2}(E)`,
`⟪-Δ_w u, w⟫_{L²} = ⟪∇u, ∇w⟫_{L²}`. -/
theorem inner_neg_w22LaplacianL2_eq_grad (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
    (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ⟪-w22LaplacianL2 u, w1pValueL2 w⟫_ℝ = ⟪w1pGradL2 (w22ToW1p u), w1pGradL2 w⟫_ℝ := by
  have hL : Continuous fun z : TauCeti.W1p (volume : Measure E) ⊤ 2 ↦
      ⟪-w22LaplacianL2 u, w1pValueL2 z⟫_ℝ :=
    continuous_const.inner w1pValueL2.continuous
  have hR : Continuous fun z : TauCeti.W1p (volume : Measure E) ⊤ 2 ↦
      ⟪w1pGradL2 (w22ToW1p u), w1pGradL2 z⟫_ℝ :=
    continuous_const.inner w1pGradL2.continuous
  refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on w (isClosed_eq hL hR) fun φ ↦ ?_
  set v₁ : TauCeti.W1p (volume : Measure E) ⊤ 2 := w22ToW1p u
  set b := stdOrthonormalBasis ℝ E
  have hlhs : ⟪-w22LaplacianL2 u, w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      -∫ x, Δ (φ : E → ℝ) x * TauCeti.W1p.value v₁ x := by
    rw [inner_neg_left, L2.inner_def]
    congr 1
    have h1 : ∫ x, ⟪(w22LaplacianL2 u : E → ℝ) x,
        (w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : E → ℝ) x⟫_ℝ =
        ∫ x, (φ : E → ℝ) x • TauCeti.Wkp.laplacianL2 u x := by
      refine integral_congr_ae ?_
      filter_upwards [w1pValueL2_ofTestFunction_ae φ] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, w22LaplacianL2_apply, coeFn_toWholeL2, smul_eq_mul]
    rw [h1, ← TauCeti.Wkp.integral_laplacian_smul_value_eq_laplacianL2 u φ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 1
    have hv1 : TauCeti.W1p.value v₁ = TauCeti.Wkp.value 2 u := by
      dsimp only [v₁]; rw [w22ToW1p_apply, TauCeti.Wkp.value_firstOrder 1 u]
    rw [hv1]
  have hrhs : ⟪w1pGradL2 v₁, w1pGradL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      ∫ x, ⟪TauCeti.W1p.gradient v₁ x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    rw [L2.inner_def]
    have hgφ : ∀ᵐ x ∂(volume : Measure E),
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x = ∇ (φ : E → ℝ) x := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top
        (TauCeti.gradientTestFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := ⊤) 2 φ)
    refine integral_congr_ae ?_
    filter_upwards [hgφ] with x hx
    rw [w1pGradL2_apply, w1pGradL2_apply, coeFn_toWholeVecL2, coeFn_toWholeVecL2, hx]
  rw [hlhs, hrhs]
  let ψ : Fin (finrank ℝ E) → 𝓓((⊤ : Opens E), ℝ) :=
    fun i ↦ TestFunction.lineDerivCLM ℝ (b i) φ
  have hψ_coe (i : Fin (finrank ℝ E)) (x : E) :
      (ψ i : E → ℝ) x = fderiv ℝ (φ : E → ℝ) x (b i) := by
    have h := congrFun (show ((ψ i : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) =
      fun y ↦ lineDeriv ℝ (φ : E → ℝ) y (b i) from
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top) x
    exact h.trans (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hΔ_sum (x : E) :
      Δ (φ : E → ℝ) x = ∑ i, lineDeriv ℝ (ψ i : E → ℝ) x (b i) := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ (φ : E → ℝ)) x :=
      ((contDiff_infty_iff_fderiv.mp φ.contDiff).2.differentiable (by simp)) x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (ψ i : E → ℝ) = fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i) := funext (hψ_coe i)
    have hdψ : DifferentiableAt ℝ (ψ i : E → ℝ) x := (ψ i).contDiff.differentiable (by simp) x
    rw [hdψ.lineDeriv_eq_fderiv, heq]
  have hibp (i : Fin (finrank ℝ E)) :
      ∫ x, lineDeriv ℝ (ψ i : E → ℝ) x (b i) * TauCeti.W1p.value v₁ x =
        -∫ x, (ψ i : E → ℝ) x * ⟪TauCeti.W1p.gradient v₁ x, b i⟫_ℝ := by
    have hw := ((TauCeti.W1p.hasWeakFDerivOn v₁).hasWeakLineDerivOn (b i))
      |>.integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    simpa only [smul_eq_mul, innerSL_apply_apply, real_inner_comm] using hw
  have hint_lhs (i : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ lineDeriv ℝ (ψ i : E → ℝ) x (b i) * TauCeti.W1p.value v₁ x) volume := by
    simpa only [smul_eq_mul] using
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        (MeasureTheory.Lp.locallyIntegrableOn (TauCeti.W1p.value v₁) Fact.out) (ψ i) (b i)
  have hint_rhs (i : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ (ψ i : E → ℝ) x * ⟪TauCeti.W1p.gradient v₁ x, b i⟫_ℝ) volume := by
    have hgrad_mem : MemLp (TauCeti.W1p.gradient v₁ : E → E) 2 (volume : Measure E) := by
      have hm := Lp.memLp (w1pGradL2 v₁)
      refine hm.ae_eq (ae_of_all _ fun x ↦ ?_)
      rw [w1pGradL2_apply, coeFn_toWholeVecL2]
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪TauCeti.W1p.gradient v₁ x, b i⟫_ℝ)
        ((⊤ : Opens E) : Set E) volume :=
      (hgrad_mem.inner_const (b i)).locallyIntegrable Fact.out |>.locallyIntegrableOn _
    simpa only [smul_eq_mul] using (ψ i).integrable_smul hloc
  have hsum_lhs : (∫ x, Δ (φ : E → ℝ) x * TauCeti.W1p.value v₁ x) =
      ∑ i, ∫ x, lineDeriv ℝ (ψ i : E → ℝ) x (b i) * TauCeti.W1p.value v₁ x := by
    simp_rw [hΔ_sum, Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_lhs i
  rw [hsum_lhs]
  simp_rw [hibp, Finset.sum_neg_distrib, neg_neg,
    ← integral_finsetSum Finset.univ (fun i _ ↦ hint_rhs i)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hgrad_inner (i : Fin (finrank ℝ E)) :
      (ψ i : E → ℝ) x * ⟪TauCeti.W1p.gradient v₁ x, b i⟫_ℝ =
        ⟪TauCeti.W1p.gradient v₁ x, b i⟫_ℝ * ⟪b i, ∇ (φ : E → ℝ) x⟫_ℝ := by
    rw [hψ_coe i x, ← inner_gradient_left, real_inner_comm (∇ _ x), mul_comm]
  simp_rw [hgrad_inner]
  exact b.sum_inner_mul_inner (TauCeti.W1p.gradient v₁ x) (∇ (φ : E → ℝ) x)

/-- The shifted negative Laplacian `1 - Δ_w` realized as a partial linear map from `W^{1,2}(E)` to
`L²(E)` with domain `range w22ToW1p`. -/
def shiftedNegLaplacianPMap :
    TauCeti.W1p (volume : Measure E) ⊤ 2 →ₗ.[ℝ] Lp ℝ 2 (volume : Measure E) where
  domain := LinearMap.range (w22ToW1p (E := E)).toLinearMap
  toFun := (w22ValueL2 (E := E) - w22LaplacianL2 (E := E)).toLinearMap.comp
    (LinearEquiv.ofInjective (w22ToW1p (E := E)).toLinearMap
      (injective_w22ToW1p (E := E))).symm.toLinearMap

/-- The domain of `shiftedNegLaplacianPMap` is `range w22ToW1p`. -/
@[simp]
theorem shiftedNegLaplacianPMap_domain :
    (shiftedNegLaplacianPMap (E := E)).domain =
      LinearMap.range (w22ToW1p (E := E)).toLinearMap := by rfl

/-- Evaluating `shiftedNegLaplacianPMap` on `w22ToW1p v` gives `v - Δ_w v` in `L²(E)`. -/
@[grind =]
theorem shiftedNegLaplacianPMap_apply_w22ToW1p (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    shiftedNegLaplacianPMap (E := E)
        ⟨w22ToW1p v, by rw [shiftedNegLaplacianPMap_domain]; exact ⟨v, rfl⟩⟩ =
      w22ValueL2 v - w22LaplacianL2 v := by
  have hsymm : (LinearEquiv.ofInjective (w22ToW1p (E := E)).toLinearMap
      (injective_w22ToW1p (E := E))).symm ⟨w22ToW1p v, ⟨v, rfl⟩⟩ = v :=
    (LinearEquiv.ofInjective (w22ToW1p (E := E)).toLinearMap
      (injective_w22ToW1p (E := E))).symm_apply_apply v
  change (w22ValueL2 (E := E) - w22LaplacianL2 (E := E))
    ((LinearEquiv.ofInjective (w22ToW1p (E := E)).toLinearMap
      (injective_w22ToW1p (E := E))).symm ⟨w22ToW1p v, ⟨v, rfl⟩⟩) = _
  rw [hsymm, sub_apply]

/-- The domain of `shiftedNegLaplacianPMap` is dense in `W^{1,2}(E)`. -/
theorem dense_shiftedNegLaplacianPMap_domain :
    Dense ((shiftedNegLaplacianPMap (E := E)).domain :
      Set (TauCeti.W1p (volume : Measure E) ⊤ 2)) := by
  rw [shiftedNegLaplacianPMap_domain, LinearMap.coe_range]
  exact denseRange_w22ToW1p

/-- Variational identity for `shiftedNegLaplacianPMap`:
`⟪(1 - Δ_w) u, w⟫_{L²} = ⟪u, w⟫_{W^{1,2}}`. -/
theorem inner_shiftedNegLaplacianPMap
    (u : (shiftedNegLaplacianPMap (E := E)).domain)
    (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ⟪shiftedNegLaplacianPMap u, w1pValueL2 w⟫_ℝ =
      ⟪(u : TauCeti.W1p (volume : Measure E) ⊤ 2), w⟫_ℝ := by
  have hu_mem : (u : TauCeti.W1p (volume : Measure E) ⊤ 2) ∈
      LinearMap.range (w22ToW1p (E := E)).toLinearMap := by
    rw [← shiftedNegLaplacianPMap_domain]; exact u.property
  obtain ⟨v, hv⟩ := hu_mem
  have hu_eq : u = ⟨w22ToW1p v, by rw [shiftedNegLaplacianPMap_domain]; exact ⟨v, rfl⟩⟩ :=
    Subtype.ext hv.symm
  rw [hu_eq, shiftedNegLaplacianPMap_apply_w22ToW1p]
  calc ⟪w22ValueL2 v - w22LaplacianL2 v, w1pValueL2 w⟫_ℝ
      = ⟪w22ValueL2 v, w1pValueL2 w⟫_ℝ + ⟪-w22LaplacianL2 v, w1pValueL2 w⟫_ℝ := by
          rw [sub_eq_add_neg, inner_add_left]
    _ = ⟪w1pValueL2 (w22ToW1p v), w1pValueL2 w⟫_ℝ + ⟪w1pGradL2 (w22ToW1p v), w1pGradL2 w⟫_ℝ := by
          rw [w1pValueL2_w22ToW1p, inner_neg_w22LaplacianL2_eq_grad]
    _ = ⟪w22ToW1p v, w⟫_ℝ := (inner_w1p_eq (w22ToW1p v) w).symm

/-- Surjectivity of `shiftedNegLaplacianPMap : W^{1,2}(E) →ₗ.[ℝ] L²(E)`. -/
theorem surjective_shiftedNegLaplacianPMap :
    Function.Surjective (shiftedNegLaplacianPMap (E := E)) := by
  intro f
  let uH2 := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one).symm
    (toWholeL2.symm f)
  refine ⟨⟨w22ToW1p uH2.toWkp, by rw [shiftedNegLaplacianPMap_domain]; exact ⟨uH2.toWkp, rfl⟩⟩, ?_⟩
  rw [shiftedNegLaplacianPMap_apply_w22ToW1p]
  have h1 := TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply
    (E := E) zero_lt_one (toWholeL2.symm f)
  rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, one_smul,
    TauCeti.LaplacianH2Space.laplacianCLM_apply, TauCeti.LaplacianH2Space.toL2CLM_apply] at h1
  have h2 := congrArg toWholeL2 h1
  rw [map_add, map_neg, toWholeL2.apply_symm_apply] at h2
  rw [w22ValueL2_apply, w22LaplacianL2_apply, sub_eq_add_neg, add_comm]
  exact h2

/-! ### 2. Biharmonic Sobolev Green identity and shifted biharmonic operator on `H²(E)` -/

/-- Continuous real-linear value inclusion `LaplacianH2Space E →L[ℝ] L²(E)`. -/
def h2ValueL2 : TauCeti.LaplacianH2Space E →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.LaplacianH2Space.toL2CLM

/-- Unapplied definition of `h2ValueL2`. -/
theorem h2ValueL2_def :
    h2ValueL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp
        TauCeti.LaplacianH2Space.toL2CLM := by rfl

/-- Applying `h2ValueL2` agrees with `w22ValueL2` on `u.toWkp`. -/
@[simp]
theorem h2ValueL2_apply (u : TauCeti.LaplacianH2Space E) :
    h2ValueL2 u = w22ValueL2 u.toWkp := by
  rw [h2ValueL2_def, ContinuousLinearMap.comp_apply, TauCeti.LaplacianH2Space.toL2CLM_apply,
    w22ValueL2_apply]
  rfl

/-- Continuous real-linear weak Laplacian `LaplacianH2Space E →L[ℝ] L²(E)`. -/
def h2LaplacianL2 : TauCeti.LaplacianH2Space E →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp TauCeti.LaplacianH2Space.laplacianCLM

/-- Unapplied definition of `h2LaplacianL2`. -/
theorem h2LaplacianL2_def :
    h2LaplacianL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp
        TauCeti.LaplacianH2Space.laplacianCLM := by rfl

/-- Applying `h2LaplacianL2` agrees with `w22LaplacianL2` on `u.toWkp`. -/
@[simp]
theorem h2LaplacianL2_apply (u : TauCeti.LaplacianH2Space E) :
    h2LaplacianL2 u = w22LaplacianL2 u.toWkp := by
  rw [h2LaplacianL2_def, ContinuousLinearMap.comp_apply,
    TauCeti.LaplacianH2Space.laplacianCLM_apply, w22LaplacianL2_apply]
  rfl

/-- The `L²` value projection on `LaplacianH2Space E` is injective. -/
theorem injective_h2ValueL2 : Function.Injective (h2ValueL2 (E := E)) := fun u v h ↦ by
  rw [h2ValueL2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
  exact TauCeti.LaplacianH2Space.toL2CLM_injective (toWholeL2.injective h)

/-- `LaplacianH2Space E` embeds with dense range into `L²(E)`. -/
theorem denseRange_h2ValueL2 : DenseRange (h2ValueL2 (E := E)) := by
  refine denseRange_w22ValueL2.mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v⟩, h2ValueL2_apply ⟨v⟩⟩

/-- The `LaplacianH2Space E` inner product decomposes into whole-space `L²` value and Laplacian
pairings. -/
theorem inner_laplacianH2Space_eq (u w : TauCeti.LaplacianH2Space E) :
    ⟪u, w⟫_ℝ = ⟪h2ValueL2 u, h2ValueL2 w⟫_ℝ + ⟪h2LaplacianL2 u, h2LaplacianL2 w⟫_ℝ := by
  rw [TauCeti.LaplacianH2Space.inner_eq, h2ValueL2_def, h2LaplacianL2_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change _ = ⟪toWholeL2 _, toWholeL2 _⟫_ℝ + ⟪toWholeL2 _, toWholeL2 _⟫_ℝ
  rw [toWholeL2.inner_map_map, toWholeL2.inner_map_map]

/-- Continuous linear forgetting map `W^{4,2}(E) →L[ℝ] LaplacianH2Space E`. -/
def w42ToH2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 4 →L[ℝ] TauCeti.LaplacianH2Space E :=
  (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.toContinuousLinearMap.comp
    ((TauCeti.Wkp.lowerOrderL 2).comp (TauCeti.Wkp.lowerOrderL 3))

/-- Unapplied definition of `w42ToH2`. -/
theorem w42ToH2_def :
    w42ToH2 (E := E) =
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.toContinuousLinearMap.comp
        ((TauCeti.Wkp.lowerOrderL 2).comp (TauCeti.Wkp.lowerOrderL 3)) := by rfl

/-- Applying `w42ToH2` wraps `lowerOrder 2 (lowerOrder 3 u)` in `LaplacianH2Space E`. -/
theorem w42ToH2_apply (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 4) :
    w42ToH2 u = ⟨TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 u)⟩ := by
  rw [w42ToH2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.LaplacianH2Space.toWkpCLE_symm_apply]

/-- Continuous real-linear weak biharmonic operator `Δ²_w : W^{4,2}(E) →L[ℝ] L²(E)`. -/
def w42BiharmonicL2 : TauCeti.Wkp (volume : Measure E) ⊤ 2 4 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  toWholeL2.toLinearIsometry.toContinuousLinearMap.comp (TauCeti.PDE.biharmonicWeakLp (V := E) 2)

/-- Unapplied definition of `w42BiharmonicL2`. -/
theorem w42BiharmonicL2_def :
    w42BiharmonicL2 (E := E) =
      toWholeL2.toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.PDE.biharmonicWeakLp (V := E) 2) := by rfl

/-- Applying `w42BiharmonicL2` casts `TauCeti.PDE.biharmonicWeakLp` to whole-space `L²(E)`. -/
theorem w42BiharmonicL2_apply (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 4) :
    w42BiharmonicL2 u = toWholeL2 (TauCeti.PDE.biharmonicWeakLp (V := E) 2 u) := by
  rw [w42BiharmonicL2_def, ContinuousLinearMap.comp_apply]
  rfl

private lemma h2ValueL2_w42ToH2 (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 4) :
    h2ValueL2 (w42ToH2 u) = toWholeL2 (TauCeti.Wkp.value 4 u) := by
  rw [h2ValueL2_apply, w42ToH2_apply, w22ValueL2_apply]
  congr 1
  rw [← TauCeti.Wkp.value_succ 2, ← TauCeti.Wkp.value_succ 3]

private lemma injective_w42ToH2 : Function.Injective (w42ToH2 (E := E)) := fun u v h ↦ by
  have hv := congrArg h2ValueL2 h
  rw [h2ValueL2_w42ToH2, h2ValueL2_w42ToH2] at hv
  exact TauCeti.Wkp.ext 4 (toWholeL2.injective hv)

private lemma w42ToH2_ofTestFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    w42ToH2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 4 φ) =
      ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ := by
  rw [w42ToH2_apply, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 3,
    TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 2]

private lemma denseRange_w42ToH2 : DenseRange (w42ToH2 (E := E)) := by
  have hd : DenseRange (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) :=
    (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.surjective.denseRange.comp
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.continuous
  refine hd.mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 4 φ,
    (w42ToH2_ofTestFunction φ).trans (TauCeti.LaplacianH2Space.toWkpCLE_symm_apply _).symm⟩

/-- **Biharmonic Sobolev Green identity on `E`**: for every `u ∈ W^{4,2}(E)` and
`w ∈ LaplacianH2Space E`, `⟪Δ²_w u, w⟫_{L²} = ⟪Δ_w u, Δ_w w⟫_{L²}`. -/
theorem inner_w42BiharmonicL2_eq_laplacian (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 4)
    (w : TauCeti.LaplacianH2Space E) :
    ⟪w42BiharmonicL2 u, h2ValueL2 w⟫_ℝ = ⟪h2LaplacianL2 (w42ToH2 u), h2LaplacianL2 w⟫_ℝ := by
  have hLu (z : TauCeti.LaplacianH2Space E) :
      Continuous fun v : TauCeti.Wkp (volume : Measure E) ⊤ 2 4 ↦
        ⟪w42BiharmonicL2 v, h2ValueL2 z⟫_ℝ :=
    (w42BiharmonicL2 (E := E)).continuous.inner continuous_const
  have hRu (z : TauCeti.LaplacianH2Space E) :
      Continuous fun v : TauCeti.Wkp (volume : Measure E) ⊤ 2 4 ↦
        ⟪h2LaplacianL2 (w42ToH2 v), h2LaplacianL2 z⟫_ℝ :=
    ((h2LaplacianL2 (E := E)).continuous.comp (w42ToH2 (E := E)).continuous).inner continuous_const
  refine (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top 4).induction_on u (isClosed_eq (hLu w) (hRu w)) fun ψ ↦ ?_
  have hd_h2 : DenseRange (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) :=
    (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.surjective.denseRange.comp
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
      (TauCeti.LaplacianH2Space.toWkpCLE (E := E)).symm.continuous
  refine hd_h2.induction_on w
    (isClosed_eq (continuous_const.inner (h2ValueL2 (E := E)).continuous)
      (continuous_const.inner (h2LaplacianL2 (E := E)).continuous)) fun φ ↦ ?_
  rw [TauCeti.LaplacianH2Space.toWkpCLE_symm_apply, w42ToH2_ofTestFunction]
  have hbih_ψ : (w42BiharmonicL2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 4 ψ) : E → ℝ) =ᵐ[volume]
      Δ (Δ (ψ : E → ℝ)) := by
    have hae := ae_of_ae_restrict_top
      (TauCeti.PDE.biharmonicWeakLp_ofTestFunctionₗ_ae_eq (V := E) (p := 2) ψ)
    exact hae.mono fun x hx ↦ by rw [w42BiharmonicL2_apply, coeFn_toWholeL2, hx]
  have hval_φ : (h2ValueL2 ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : E → ℝ)
      =ᵐ[volume] (φ : E → ℝ) := by
    have hae := ae_of_ae_restrict_top
      (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := ⊤) 2 φ)
    refine hae.mono fun x hx ↦ ?_
    rw [h2ValueL2_apply, w22ValueL2_apply, coeFn_toWholeL2, TauCeti.Wkp.value_ofTestFunctionₗ, hx]
  have hlap_test (χ : 𝓓((⊤ : Opens E), ℝ)) :
      (h2LaplacianL2 ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 χ⟩ : E → ℝ)
        =ᵐ[volume] Δ (χ : E → ℝ) := by
    have htr := ae_of_ae_restrict_top (TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq
      (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) χ)
    filter_upwards [TauCeti.Wkp.laplacianL2_ae
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 χ), htr] with x h1 h2
    rw [h2LaplacianL2_apply, w22LaplacianL2_apply, coeFn_toWholeL2, h1, h2]
  rw [L2.inner_def, L2.inner_def]
  have hlhs : ∫ x, ⟪(w42BiharmonicL2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 4 ψ) : E → ℝ) x,
      (h2ValueL2 ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : E → ℝ) x⟫_ℝ =
      ∫ x, (φ : E → ℝ) x • Δ (Δ (ψ : E → ℝ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hbih_ψ, hval_φ] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, smul_eq_mul]
  have hrhs : ∫ x, ⟪(h2LaplacianL2
      ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ⟩ : E → ℝ) x,
      (h2LaplacianL2 ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : E → ℝ) x⟫_ℝ =
      ∫ x, Δ (φ : E → ℝ) x • Δ (ψ : E → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hlap_test ψ, hlap_test φ] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, smul_eq_mul]
  rw [hlhs, hrhs]
  have hΔψ : ContDiffOn ℝ 2 (Δ (ψ : E → ℝ)) ((⊤ : Opens E) : Set E) := by
    have h4 : ContDiff ℝ 4 (ψ : E → ℝ) := ψ.contDiff.of_le (by norm_cast)
    exact (h4.laplacian (by norm_num)).contDiffOn
  exact (ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) hΔψ φ).symm

/-- The shifted biharmonic operator `1 + Δ²_w` realized as a partial linear map from
`LaplacianH2Space E` to `L²(E)` with domain `range w42ToH2`. -/
def shiftedBiharmonicPMap :
    TauCeti.LaplacianH2Space E →ₗ.[ℝ] Lp ℝ 2 (volume : Measure E) where
  domain := LinearMap.range (w42ToH2 (E := E)).toLinearMap
  toFun := ((h2ValueL2 (E := E)).comp (w42ToH2 (E := E)) + w42BiharmonicL2 (E := E)).toLinearMap
    |>.comp (LinearEquiv.ofInjective (w42ToH2 (E := E)).toLinearMap
      (injective_w42ToH2 (E := E))).symm.toLinearMap

/-- The domain of `shiftedBiharmonicPMap` is `range w42ToH2`. -/
@[simp]
theorem shiftedBiharmonicPMap_domain :
    (shiftedBiharmonicPMap (E := E)).domain =
      LinearMap.range (w42ToH2 (E := E)).toLinearMap := by rfl

/-- Evaluating `shiftedBiharmonicPMap` on `w42ToH2 v` gives `v + Δ²_w v` in `L²(E)`. -/
@[grind =]
theorem shiftedBiharmonicPMap_apply_w42ToH2 (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 4) :
    shiftedBiharmonicPMap (E := E)
        ⟨w42ToH2 v, by rw [shiftedBiharmonicPMap_domain]; exact ⟨v, rfl⟩⟩ =
      h2ValueL2 (w42ToH2 v) + w42BiharmonicL2 v := by
  have hsymm : (LinearEquiv.ofInjective (w42ToH2 (E := E)).toLinearMap
      (injective_w42ToH2 (E := E))).symm ⟨w42ToH2 v, ⟨v, rfl⟩⟩ = v :=
    (LinearEquiv.ofInjective (w42ToH2 (E := E)).toLinearMap
      (injective_w42ToH2 (E := E))).symm_apply_apply v
  change ((h2ValueL2 (E := E)).comp (w42ToH2 (E := E)) + w42BiharmonicL2 (E := E))
    ((LinearEquiv.ofInjective (w42ToH2 (E := E)).toLinearMap
      (injective_w42ToH2 (E := E))).symm ⟨w42ToH2 v, ⟨v, rfl⟩⟩) = _
  rw [hsymm, add_apply, ContinuousLinearMap.comp_apply]

/-- The domain of `shiftedBiharmonicPMap` is dense in `LaplacianH2Space E`. -/
theorem dense_shiftedBiharmonicPMap_domain :
    Dense ((shiftedBiharmonicPMap (E := E)).domain : Set (TauCeti.LaplacianH2Space E)) := by
  rw [shiftedBiharmonicPMap_domain, LinearMap.coe_range]
  exact denseRange_w42ToH2

/-- Variational identity for `shiftedBiharmonicPMap`:
`⟪(1 + Δ²_w) u, w⟫_{L²} = ⟪u, w⟫_{H²}`. -/
theorem inner_shiftedBiharmonicPMap
    (u : (shiftedBiharmonicPMap (E := E)).domain)
    (w : TauCeti.LaplacianH2Space E) :
    ⟪shiftedBiharmonicPMap u, h2ValueL2 w⟫_ℝ =
      ⟪(u : TauCeti.LaplacianH2Space E), w⟫_ℝ := by
  have hu_mem : (u : TauCeti.LaplacianH2Space E) ∈
      LinearMap.range (w42ToH2 (E := E)).toLinearMap := by
    rw [← shiftedBiharmonicPMap_domain]; exact u.property
  obtain ⟨v, hv⟩ := hu_mem
  have hu_eq : u = ⟨w42ToH2 v, by rw [shiftedBiharmonicPMap_domain]; exact ⟨v, rfl⟩⟩ :=
    Subtype.ext hv.symm
  rw [hu_eq, shiftedBiharmonicPMap_apply_w42ToH2, inner_add_left,
    inner_w42BiharmonicL2_eq_laplacian, ← inner_laplacianH2Space_eq]

/-- Surjectivity of `shiftedBiharmonicPMap : LaplacianH2Space E →ₗ.[ℝ] L²(E)` on nontrivial `E`. -/
theorem surjective_shiftedBiharmonicPMap [Nontrivial E] :
    Function.Surjective (shiftedBiharmonicPMap (E := E)) := by
  intro f
  obtain ⟨v, hv, _⟩ := (TauCeti.PDE.existsUnique_biharmonic_w4p_real (E := E) (p := 2)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top (lam := 1) zero_lt_one (toWholeL2.symm f)).1
  refine ⟨⟨w42ToH2 v, by rw [shiftedBiharmonicPMap_domain]; exact ⟨v, rfl⟩⟩, ?_⟩
  rw [shiftedBiharmonicPMap_apply_w42ToH2, h2ValueL2_w42ToH2]
  have h1 := congrArg toWholeL2 hv
  rw [map_add, one_smul, toWholeL2.apply_symm_apply] at h1
  rw [w42BiharmonicL2_apply, add_comm]
  exact h1

/-! ### 3. Bounded-continuous potential multiplication on `L²(E)` -/

/-- Multiplication by a bounded continuous potential `V : E →ᵇ ℝ` as a continuous real-linear
operator on whole-space `Lp ℝ 2 (volume : Measure E)`. -/
abbrev mulBoundedContL2 (V : E →ᵇ ℝ) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  TauCeti.mulBoundedContLpCLM V

/-- Unapplied definition of `mulBoundedContL2`. -/
theorem mulBoundedContL2_def (V : E →ᵇ ℝ) :
    mulBoundedContL2 (E := E) V = TauCeti.mulBoundedContLpCLM V := by rfl

/-- Pointwise a.e. formula for `mulBoundedContL2 V f`. -/
theorem mulBoundedContL2_ae (V : E →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    (mulBoundedContL2 V f : E → ℝ) =ᵐ[volume] fun x ↦ V x * f x :=
  TauCeti.mulBoundedContLpCLM_ae V f

/-- Operator norm bound `‖mulBoundedContL2 V‖ ≤ ‖V‖`. -/
theorem opNorm_mulBoundedContL2_le (V : E →ᵇ ℝ) : ‖mulBoundedContL2 (E := E) V‖ ≤ ‖V‖ :=
  TauCeti.opNorm_mulBoundedContLpCLM_le V

/-- Symmetry of `mulBoundedContL2 V` in `L²(E)`. -/
theorem inner_mulBoundedContL2 (V : E →ᵇ ℝ) (f g : Lp ℝ 2 (volume : Measure E)) :
    ⟪mulBoundedContL2 V f, g⟫_ℝ = ⟪f, mulBoundedContL2 V g⟫_ℝ :=
  TauCeti.inner_mulBoundedContLpCLM V f g

/-- Quadratic-form formula `⟪mulBoundedContL2 V f, f⟫_ℝ = ∫ x, V x * |f x| ^ 2`. -/
theorem inner_mulBoundedContL2_self (V : E →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪mulBoundedContL2 V f, f⟫_ℝ = ∫ x, V x * |f x| ^ 2 :=
  TauCeti.inner_mulBoundedContLpCLM_self V f

/-- Nonnegativity of the quadratic form `⟪mulBoundedContL2 V f, f⟫_ℝ` for `0 ≤ V`. -/
theorem inner_mulBoundedContL2_self_nonneg {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (f : Lp ℝ 2 (volume : Measure E)) : 0 ≤ ⟪mulBoundedContL2 V f, f⟫_ℝ :=
  TauCeti.inner_mulBoundedContLpCLM_self_nonneg hV f

end SobolevGreenAndShiftedOperators

/-! ### 4. Concrete Gaussian non-degeneracy benchmark on `ℝ` -/

/-- **Concrete Gaussian benchmark on `ℝ`**: the standard Gaussian `gaussianH2` in
`LaplacianH2Space ℝ` has strictly positive whole-space `L²` value norm and strictly positive
weak-gradient `L²` norm, with `⟪-Δ_w g, g⟫_{L²} = ‖∇_w g‖²_{L²} > 0`. -/
theorem real_gaussianH2_value_and_grad_pos :
    let g := TauCeti.LaplacianH2Space.gaussianH2 (E := ℝ)
    0 < ‖h2ValueL2 g‖ ∧
      0 < ‖w1pGradL2 (w22ToW1p g.toWkp)‖ ∧
      ⟪-w22LaplacianL2 g.toWkp, h2ValueL2 g⟫_ℝ = ‖w1pGradL2 (w22ToW1p g.toWkp)‖ ^ 2 := by
  intro g
  have hval_pos : 0 < ‖h2ValueL2 g‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ TauCeti.LaplacianH2Space.gaussianH2_ne_zero (E := ℝ) ?_
    exact injective_h2ValueL2 (h0.trans (map_zero (h2ValueL2 (E := ℝ))).symm)
  have hgreen : ⟪-w22LaplacianL2 g.toWkp, h2ValueL2 g⟫_ℝ =
      ‖w1pGradL2 (w22ToW1p g.toWkp)‖ ^ 2 := by
    rw [h2ValueL2_apply, ← w1pValueL2_w22ToW1p, inner_neg_w22LaplacianL2_eq_grad,
      real_inner_self_eq_norm_sq]
  have hgrad_pos : 0 < ‖w1pGradL2 (w22ToW1p g.toWkp)‖ := by
    refine norm_pos_iff.mpr fun hgrad0 ↦ ?_
    have horth : ∀ z : Lp ℝ 2 (volume : Measure ℝ), ⟪-w22LaplacianL2 g.toWkp, z⟫_ℝ = 0 :=
      fun z ↦ denseRange_w1pValueL2.induction_on z
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun w ↦ by
          rw [inner_neg_w22LaplacianL2_eq_grad, hgrad0, inner_zero_left]
    have hlap0 : w22LaplacianL2 g.toWkp = 0 :=
      neg_eq_zero.mp (inner_self_eq_zero.mp (horth (-w22LaplacianL2 g.toWkp)))
    have hclm0 : TauCeti.LaplacianH2Space.laplacianCLM g = 0 := by
      apply toWholeL2.injective
      rw [map_zero, TauCeti.LaplacianH2Space.laplacianCLM_apply, ← w22LaplacianL2_apply]
      exact hlap0
    have hae_zero : (TauCeti.LaplacianH2Space.laplacianCLM g : ℝ → ℝ) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
      rw [hclm0]
      exact ae_of_ae_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hae : Δ (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) =ᵐ[volume] (0 : ℝ → ℝ) :=
      (TauCeti.LaplacianH2Space.laplacianCLM_gaussianH2_ae (E := ℝ)).symm.trans hae_zero
    let ρ : ℝ → ℝ := fun r ↦ Real.exp (-r)
    have hρ : ContDiff ℝ 2 ρ := (Real.contDiff_exp.comp contDiff_neg).of_le le_top
    have hfn_eq : (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) = fun x : ℝ ↦ ρ (‖x‖ ^ 2) := rfl
    have hfn_smooth : ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) := by
      have hsq : (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) = fun x : ℝ ↦ Real.exp (-(x ^ 2)) := by
        ext x; simp [Real.norm_eq_abs]
      rw [hsq]
      exact (Real.contDiff_exp.comp (contDiff_id.pow 2).neg).of_le le_top
    have hlap_eq : Δ (fun x : ℝ ↦ Real.exp (-‖x‖ ^ 2)) = 0 :=
      (hfn_smooth.continuous_laplacian.ae_eq_iff_eq volume continuous_zero).mp hae
    have h0 := congrFun hlap_eq 0
    rw [hfn_eq, hρ.contDiffAt.laplacian_comp_norm_sq, Pi.zero_apply] at h0
    have hdρ : deriv ρ 0 = -1 := by
      have hd : HasDerivAt ρ (Real.exp (-0) * (-1)) 0 := ((hasDerivAt_id (0 : ℝ)).neg).exp
      simpa using hd.deriv
    rw [norm_zero, zero_pow two_ne_zero, Module.finrank_self, Nat.cast_one, hdρ] at h0
    linarith
  exact ⟨hval_pos, hgrad_pos, hgreen⟩

end SobolevGreen

end
