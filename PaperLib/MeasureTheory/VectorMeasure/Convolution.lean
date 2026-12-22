/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import TauCeti.MeasureTheory.VectorMeasure.Operations

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation

/-!
# Convolution of Vector Measures Valued in Normed Algebras

This module defines the multiplicative and additive convolution
(`MeasureTheory.VectorMeasure.mconv` and `MeasureTheory.VectorMeasure.conv`, scoped notations
`∗ₘᵥ` and `∗ᵥ`) of two countably additive vector measures on a measurable monoid or additive
monoid valued in a real non-unital normed ring `R`, via pushforward of the product vector measure
`MeasureTheory.VectorMeasure.prod` paired through `ContinuousLinearMap.mul ℝ R`.

## Main definitions

- `MeasureTheory.VectorMeasure.mconv`, `MeasureTheory.VectorMeasure.conv`: multiplicative and
  additive convolution of vector measures (`mconv_def`, `conv_def`, `mconv_apply`,
  `mconv_apply_symm`).

## Main results

- `MeasureTheory.VectorMeasure.variation_mconv_le`,
  `MeasureTheory.VectorMeasure.instIsFiniteMeasureVariationMconv`: total-variation bound
  `|μ ∗ₘᵥ ν| ≤ |μ| ∗ₘ |ν|` and finiteness closure.
- `MeasureTheory.VectorMeasure.zero_mconv`, `MeasureTheory.VectorMeasure.mconv_zero`,
  `MeasureTheory.VectorMeasure.mconv_add`, `MeasureTheory.VectorMeasure.add_mconv`,
  `MeasureTheory.VectorMeasure.neg_mconv`, `MeasureTheory.VectorMeasure.mconv_neg`,
  `MeasureTheory.VectorMeasure.sub_mconv`, `MeasureTheory.VectorMeasure.mconv_sub`,
  `MeasureTheory.VectorMeasure.mconv_smul_left`,
  `MeasureTheory.VectorMeasure.mconv_smul_right`: algebraic linearity laws.
- `MeasureTheory.VectorMeasure.dirac_prod_dirac`,
  `MeasureTheory.VectorMeasure.dirac_mconv_dirac`, `MeasureTheory.VectorMeasure.dirac_mconv`,
  `MeasureTheory.VectorMeasure.mconv_dirac`, `MeasureTheory.VectorMeasure.dirac_one_mconv`,
  `MeasureTheory.VectorMeasure.mconv_dirac_one`: Dirac convolution identities without requiring
  `MeasurableSingletonClass`.
- `MeasureTheory.VectorMeasure.integral_mconv`,
  `MeasureTheory.VectorMeasure.integral_mconv_symm`,
  `MeasureTheory.VectorMeasure.integral_mconv_flip_mul`,
  `MeasureTheory.VectorMeasure.integral_mconv_mul_symm`,
  `MeasureTheory.VectorMeasure.integral_mconv_mul`,
  `MeasureTheory.VectorMeasure.integral_mconv_smul`,
  `MeasureTheory.VectorMeasure.integral_mconv_smul_symm`: Fubini integration formulas for
  convolutions in general non-commutative and commutative normed algebras.
- `MeasureTheory.VectorMeasure.mconv_assoc`, `MeasureTheory.VectorMeasure.mconv_comm`,
  `MeasureTheory.VectorMeasure.map_mconv_monoidHom`,
  `MeasureTheory.VectorMeasure.mapRangeL_mconv`: associativity for general non-commutative
  algebras, commutativity, and functoriality under measurable monoid homomorphisms and continuous
  multiplicative linear maps.
- `MeasureTheory.VectorMeasure.dirac_perm_mconv_ne_comm`,
  `MeasureTheory.VectorMeasure.dirac_prodZeroDivisor_mconv`,
  `MeasureTheory.VectorMeasure.dirac_real_conv`: non-abelian group, zero-divisor strict
  variation drop, and additive real-line convolution witnesses.

## References

* [J. Diestel and J. J. Uhl, *Vector Measures*][DiestelUhl1977] (1977), Mathematical Surveys and
  Monographs, vol. 15, American Mathematical Society, doi:10.1090/surv/015, Zbl 0369.46039.
* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), 2nd ed., Birkhäuser Advanced Texts,
  Springer New York, doi:10.1007/978-1-4614-6956-8, ISBN 9781461469551.
* Elliott Tammaro, Hunter Angle, Edmund Mbadu, *Considering a superposition of classical
  reference frames*, arXiv:2312.13540 (2023) (source licensed under CC BY 4.0).

## Tags

vector measure, convolution, Fubini theorem, total variation, normed algebra
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.VectorMeasure

section ProductHelpers

private lemma map_map_of_measurable {α β γ V : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    [AddCommMonoid V] [TopologicalSpace V]
    (v : VectorMeasure α V) {f : α → β} {g : β → γ} (hf : Measurable f) (hg : Measurable g) :
    (v.map f).map g = v.map (g ∘ f) := by
  ext s hs
  rw [map_apply _ hg hs, map_apply _ hf (hs.preimage hg), map_apply _ (hg.comp hf) hs,
    Set.preimage_comp]

private lemma zero_prod {X Y E F G : Type*}
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ν : VectorMeasure Y F) (B : E →L[ℝ] F →L[ℝ] G) :
    (0 : VectorMeasure X E).prod ν B = 0 := by
  by_cases h : HasProd (0 : VectorMeasure X E) ν B
  · exact prod_eq_of_forall_apply_prod fun s t _ _ ↦ by simp
  · exact prod_eq_zero_of_not_hasProd h

private lemma prod_zero {X Y E F G : Type*}
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : VectorMeasure X E) (B : E →L[ℝ] F →L[ℝ] G) :
    μ.prod (0 : VectorMeasure Y F) B = 0 := by
  by_cases h : HasProd μ (0 : VectorMeasure Y F) B
  · exact prod_eq_of_forall_apply_prod fun s t _ _ ↦ by simp
  · exact prod_eq_zero_of_not_hasProd h

private lemma prod_add_of_left {X Y E F G : Type*}
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : VectorMeasure X E) (ν₁ ν₂ : VectorMeasure Y F)
    (B : E →L[ℝ] F →L[ℝ] G) [IsFiniteMeasure μ.variation] :
    μ.prod (ν₁ + ν₂) B = μ.prod ν₁ B + μ.prod ν₂ B := by
  refine prod_eq_of_forall_apply_prod fun s t _ _ ↦ ?_
  simp [prod_apply]

private lemma add_prod_of_right {X Y E F G : Type*}
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ₁ μ₂ : VectorMeasure X E) (ν : VectorMeasure Y F)
    (B : E →L[ℝ] F →L[ℝ] G) [IsFiniteMeasure ν.variation] :
    (μ₁ + μ₂).prod ν B = μ₁.prod ν B + μ₂.prod ν B := by
  refine prod_eq_of_forall_apply_prod fun s t _ _ ↦ ?_
  simp [prod_apply]

private lemma map_dirac_of_measurable {α β V : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    [AddCommMonoid V] [TopologicalSpace V]
    {f : α → β} (hf : Measurable f) (x : α) (v : V) :
    (dirac x v).map f = dirac (f x) v := by
  ext s hs
  rw [map_apply _ hf hs]
  by_cases hx : f x ∈ s
  · simp [hs, hs.preimage hf, hx]
  · simp [hx]

end ProductHelpers

section DiracProd

/-- The product of two Dirac vector measures through a continuous bilinear pairing `B` is the
Dirac vector measure at `(x, y)` with value `B a b`, without requiring
`MeasurableSingletonClass`. -/
theorem dirac_prod_dirac {X Y E F G : Type*}
    {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x : X) (y : Y) (a : E) (b : F) (B : E →L[ℝ] F →L[ℝ] G) :
    (dirac x a).prod (dirac y b) B = dirac (x, y) (B a b) := by
  refine prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
    simp [hs, ht, hs.prod ht, hx, hy]

scoped[MeasureTheory.VectorMeasure] attribute [simp] MeasureTheory.VectorMeasure.dirac_prod_dirac

end DiracProd

section ConvolutionDef

variable {M R : Type*} [Monoid M] [MeasurableSpace M]
  [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

/-- Multiplicative convolution of vector measures valued in a real non-unital normed ring `R`,
defined as the pushforward of `μ.prod ν (ContinuousLinearMap.mul ℝ R)` along `(x, y) ↦ x * y`. -/
@[expose, to_additive (dont_translate := R) /-- Additive convolution of vector measures
valued in a real non-unital normed ring `R`, defined as the pushforward of
`μ.prod ν (ContinuousLinearMap.mul ℝ R)` along `(x, y) ↦ x + y`. -/]
noncomputable def mconv (μ ν : VectorMeasure M R) : VectorMeasure M R :=
  (μ.prod ν (ContinuousLinearMap.mul ℝ R)).map fun p : M × M ↦ p.1 * p.2

/-- Scoped notation for the multiplicative convolution of vector measures. -/
scoped[MeasureTheory.VectorMeasure] infixr:80 " ∗ₘᵥ " => MeasureTheory.VectorMeasure.mconv

/-- Scoped notation for the additive convolution of vector measures. -/
scoped[MeasureTheory.VectorMeasure] infixr:80 " ∗ᵥ " => MeasureTheory.VectorMeasure.conv

open scoped MeasureTheory.VectorMeasure

/-- Definitional unfolding of `MeasureTheory.VectorMeasure.mconv`. -/
@[to_additive (dont_translate := R) /-- Definitional unfolding of
`MeasureTheory.VectorMeasure.conv`. -/]
theorem mconv_def (μ ν : VectorMeasure M R) :
    μ ∗ₘᵥ ν = (μ.prod ν (ContinuousLinearMap.mul ℝ R)).map fun p : M × M ↦ p.1 * p.2 :=
  rfl

/-- Fiber-slice evaluation of `(μ ∗ₘᵥ ν) s` integrating `y ↦ ν ((fun y ↦ x * y) ⁻¹' s)` against
`μ`. -/
@[to_additive (dont_translate := R) /-- Fiber-slice evaluation of `(μ ∗ᵥ ν) s` integrating
`y ↦ ν ((fun y ↦ x + y) ⁻¹' s)` against `μ`. -/]
theorem mconv_apply [CompleteSpace R] [MeasurableMul₂ M] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] {s : Set M} (hs : MeasurableSet s) :
    (μ ∗ₘᵥ ν) s =
      ∫ᵛ x, ν ((fun y ↦ x * y) ⁻¹' s) ∂[(ContinuousLinearMap.mul ℝ R).flip; μ] := by
  rw [mconv_def, map_apply _ measurable_mul hs, prod_apply_eq_integral (hs.preimage measurable_mul)]
  rfl

/-- Symmetric fiber-slice evaluation of `(μ ∗ₘᵥ ν) s` integrating `x ↦ μ ((fun x ↦ x * y) ⁻¹' s)`
against `ν`. -/
@[to_additive (dont_translate := R) /-- Symmetric fiber-slice evaluation of `(μ ∗ᵥ ν) s`
integrating `x ↦ μ ((fun x ↦ x + y) ⁻¹' s)` against `ν`. -/]
theorem mconv_apply_symm [CompleteSpace R] [MeasurableMul₂ M] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure ν.variation] {s : Set M} (hs : MeasurableSet s) :
    (μ ∗ₘᵥ ν) s =
      ∫ᵛ y, μ ((fun x ↦ x * y) ⁻¹' s) ∂[ContinuousLinearMap.mul ℝ R; ν] := by
  have hswap : μ.prod ν (ContinuousLinearMap.mul ℝ R) =
      (ν.prod μ (ContinuousLinearMap.mul ℝ R).flip).map Prod.swap := by
    rw [map_prod_swap, ContinuousLinearMap.flip_flip]
  rw [mconv_def, map_apply _ measurable_mul hs, hswap,
    map_apply _ measurable_swap (hs.preimage measurable_mul),
    prod_flip_apply_eq_integral ((hs.preimage measurable_mul).preimage measurable_swap)]
  rfl

@[to_additive (dont_translate := R)]
private lemma variation_prod_map_mul_le [CompleteSpace R] [MeasurableMul₂ M]
    (μ ν : VectorMeasure M R) [IsFiniteMeasure μ.variation] [SFinite ν.variation] :
    (μ.prod ν (ContinuousLinearMap.mul ℝ R)).variation.map (fun p : M × M ↦ p.1 * p.2) ≤
      μ.variation ∗ₘ ν.variation := by
  have hmul_enorm : ‖ContinuousLinearMap.mul ℝ R‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm]
    exact_mod_cast ContinuousLinearMap.opNorm_mul_le ℝ R
  have hle :
      ‖ContinuousLinearMap.mul ℝ R‖ₑ • μ.variation.prod ν.variation ≤
        μ.variation.prod ν.variation :=
    Measure.le_intro fun t _ _ ↦ by
      simpa [_root_.smul_apply, smul_eq_mul] using mul_le_of_le_one_left' hmul_enorm
  exact (Measure.map_mono variation_prod_le measurable_mul).trans
    (Measure.map_mono hle measurable_mul)

/-- Total-variation comparison `(μ ∗ₘᵥ ν).variation ≤ μ.variation ∗ₘ ν.variation`. -/
@[to_additive (dont_translate := R) /-- Total-variation comparison
`(μ ∗ᵥ ν).variation ≤ μ.variation ∗ ν.variation`. -/]
lemma variation_mconv_le [CompleteSpace R] [MeasurableMul₂ M] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] [SFinite ν.variation] :
    (μ ∗ₘᵥ ν).variation ≤ μ.variation ∗ₘ ν.variation := by
  rw [mconv_def]
  exact variation_map_le.trans (variation_prod_map_mul_le μ ν)

/-- Finite total-variation closure for multiplicative vector-measure convolution `μ ∗ₘᵥ ν`. -/
@[to_additive (dont_translate := R) /-- Finite total-variation closure for additive vector-measure
convolution `μ ∗ᵥ ν`. -/]
instance instIsFiniteMeasureVariationMconv [CompleteSpace R] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    IsFiniteMeasure (μ ∗ₘᵥ ν).variation := by
  rw [mconv_def]
  infer_instance

end ConvolutionDef

section AlgebraicProperties

open scoped MeasureTheory.VectorMeasure

variable {M R : Type*} [Monoid M] [MeasurableSpace M]
  [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

/-- Left zero absorption `0 ∗ₘᵥ ν = 0` for multiplicative vector-measure convolution. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Left zero absorption `0 ∗ᵥ ν = 0` for
additive vector-measure convolution. -/]
theorem zero_mconv (ν : VectorMeasure M R) :
    (0 : VectorMeasure M R) ∗ₘᵥ ν = 0 := by
  rw [mconv_def, zero_prod, map_zero]

/-- Right zero absorption `μ ∗ₘᵥ 0 = 0` for multiplicative vector-measure convolution. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Right zero absorption `μ ∗ᵥ 0 = 0` for
additive vector-measure convolution. -/]
theorem mconv_zero (μ : VectorMeasure M R) :
    μ ∗ₘᵥ (0 : VectorMeasure M R) = 0 := by
  rw [mconv_def, prod_zero, map_zero]

/-- Right additivity `μ ∗ₘᵥ (ν + ρ) = μ ∗ₘᵥ ν + μ ∗ₘᵥ ρ`. -/
@[to_additive (dont_translate := R) /-- Right additivity `μ ∗ᵥ (ν + ρ) = μ ∗ᵥ ν + μ ∗ᵥ ρ`. -/]
theorem mconv_add [CompleteSpace R] (μ ν ρ : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] :
    μ ∗ₘᵥ (ν + ρ) = μ ∗ₘᵥ ν + μ ∗ₘᵥ ρ := by
  rw [mconv_def, prod_add_of_left, map_add, mconv_def, mconv_def]

/-- Left additivity `(μ + ν) ∗ₘᵥ ρ = μ ∗ₘᵥ ρ + ν ∗ₘᵥ ρ`. -/
@[to_additive (dont_translate := R) /-- Left additivity `(μ + ν) ∗ᵥ ρ = μ ∗ᵥ ρ + ν ∗ᵥ ρ`. -/]
theorem add_mconv [CompleteSpace R] (μ ν ρ : VectorMeasure M R)
    [IsFiniteMeasure ρ.variation] :
    (μ + ν) ∗ₘᵥ ρ = μ ∗ₘᵥ ρ + ν ∗ₘᵥ ρ := by
  rw [mconv_def, add_prod_of_right, map_add, mconv_def, mconv_def]

/-- Left negation compatibility `(-μ) ∗ₘᵥ ν = -(μ ∗ₘᵥ ν)`. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Left negation compatibility
`(-μ) ∗ᵥ ν = -(μ ∗ᵥ ν)`. -/]
theorem neg_mconv [CompleteSpace R] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure ν.variation] :
    (-μ) ∗ₘᵥ ν = -(μ ∗ₘᵥ ν) := by
  apply add_right_cancel (b := μ ∗ₘᵥ ν)
  rw [← add_mconv, neg_add_cancel, zero_mconv, neg_add_cancel]

/-- Right negation compatibility `μ ∗ₘᵥ (-ν) = -(μ ∗ₘᵥ ν)`. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Right negation compatibility
`μ ∗ᵥ (-ν) = -(μ ∗ᵥ ν)`. -/]
theorem mconv_neg [CompleteSpace R] (μ ν : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] :
    μ ∗ₘᵥ (-ν) = -(μ ∗ₘᵥ ν) := by
  apply add_right_cancel (b := μ ∗ₘᵥ ν)
  rw [← mconv_add, neg_add_cancel, mconv_zero, neg_add_cancel]

/-- Left subtraction compatibility `(μ - ν) ∗ₘᵥ ρ = μ ∗ₘᵥ ρ - ν ∗ₘᵥ ρ`. -/
@[to_additive (dont_translate := R) /-- Left subtraction compatibility
`(μ - ν) ∗ᵥ ρ = μ ∗ᵥ ρ - ν ∗ᵥ ρ`. -/]
theorem sub_mconv [CompleteSpace R] (μ ν ρ : VectorMeasure M R)
    [IsFiniteMeasure ρ.variation] :
    (μ - ν) ∗ₘᵥ ρ = μ ∗ₘᵥ ρ - ν ∗ₘᵥ ρ := by
  rw [sub_eq_add_neg, add_mconv, neg_mconv, ← sub_eq_add_neg]

/-- Right subtraction compatibility `μ ∗ₘᵥ (ν - ρ) = μ ∗ₘᵥ ν - μ ∗ₘᵥ ρ`. -/
@[to_additive (dont_translate := R) /-- Right subtraction compatibility
`μ ∗ᵥ (ν - ρ) = μ ∗ᵥ ν - μ ∗ᵥ ρ`. -/]
theorem mconv_sub [CompleteSpace R] (μ ν ρ : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] :
    μ ∗ₘᵥ (ν - ρ) = μ ∗ₘᵥ ν - μ ∗ₘᵥ ρ := by
  rw [sub_eq_add_neg, mconv_add, mconv_neg, ← sub_eq_add_neg]

/-- Left scalar equivariance `(c • μ) ∗ₘᵥ ν = c • (μ ∗ₘᵥ ν)`. -/
@[to_additive (dont_translate := 𝕜 R) conv_smul_left /-- Left scalar equivariance
`(c • μ) ∗ᵥ ν = c • (μ ∗ᵥ ν)`. -/]
theorem mconv_smul_left [CompleteSpace R] {𝕜 : Type*} [Semiring 𝕜]
    [DistribMulAction 𝕜 R] [ContinuousConstSMul 𝕜 R] [IsScalarTower 𝕜 R R]
    (c : 𝕜) (μ ν : VectorMeasure M R) [IsFiniteMeasure ν.variation] :
    (c • μ) ∗ₘᵥ ν = c • (μ ∗ₘᵥ ν) := by
  have hprod :
      (c • μ).prod ν (ContinuousLinearMap.mul ℝ R) =
        c • (μ.prod ν (ContinuousLinearMap.mul ℝ R)) := by
    refine prod_eq_of_forall_apply_prod fun s t _ _ ↦ ?_
    simp [prod_apply, smul_mul_assoc]
  rw [mconv_def, hprod, map_smul, mconv_def]

/-- Right scalar equivariance `μ ∗ₘᵥ (c • ν) = c • (μ ∗ₘᵥ ν)`. -/
@[to_additive (dont_translate := 𝕜 R) conv_smul_right /-- Right scalar equivariance
`μ ∗ᵥ (c • ν) = c • (μ ∗ᵥ ν)`. -/]
theorem mconv_smul_right [CompleteSpace R] {𝕜 : Type*} [Semiring 𝕜]
    [DistribMulAction 𝕜 R] [ContinuousConstSMul 𝕜 R] [SMulCommClass 𝕜 R R]
    (c : 𝕜) (μ ν : VectorMeasure M R) [IsFiniteMeasure μ.variation] :
    μ ∗ₘᵥ (c • ν) = c • (μ ∗ₘᵥ ν) := by
  have hprod :
      μ.prod (c • ν) (ContinuousLinearMap.mul ℝ R) =
        c • (μ.prod ν (ContinuousLinearMap.mul ℝ R)) := by
    refine prod_eq_of_forall_apply_prod fun s t _ _ ↦ ?_
    simp [prod_apply, mul_smul_comm]
  rw [mconv_def, hprod, map_smul, mconv_def]

end AlgebraicProperties

section DiracConvolution

open scoped MeasureTheory.VectorMeasure

variable {M R : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]
  [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

/-- Convolution of two Dirac vector measures gives `dirac (x * y) (a * b)` without requiring
`MeasurableSingletonClass`. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Additive convolution of two Dirac vector
measures gives `dirac (x + y) (a * b)` without requiring `MeasurableSingletonClass`. -/]
theorem dirac_mconv_dirac (x y : M) (a b : R) :
    dirac x a ∗ₘᵥ dirac y b = dirac (x * y) (a * b) := by
  rw [mconv_def, dirac_prod_dirac, ContinuousLinearMap.mul_apply',
    map_dirac_of_measurable measurable_mul]

/-- Left convolution with a Dirac vector measure `dirac x a ∗ₘᵥ ν`. -/
@[to_additive (dont_translate := R) /-- Left additive convolution with a Dirac vector measure
`dirac x a ∗ᵥ ν`. -/]
theorem dirac_mconv [CompleteSpace R] (x : M) (a : R) (ν : VectorMeasure M R) :
    dirac x a ∗ₘᵥ ν = (ν.map fun y ↦ x * y).mapRangeL (ContinuousLinearMap.mul ℝ R a) := by
  ext s hs
  rw [mconv_apply _ _ hs]
  have hsm : StronglyMeasurable fun z : M ↦ ν ((fun y ↦ z * y) ⁻¹' s) :=
    stronglyMeasurable_vectorMeasure_prodMk_left (hs.preimage measurable_mul)
  rw [integral_dirac' hsm, mapRangeL_apply, map_apply _ (measurable_const_mul x) hs,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

/-- Right convolution with a Dirac vector measure `μ ∗ₘᵥ dirac x b`. -/
@[to_additive (dont_translate := R) /-- Right additive convolution with a Dirac vector measure
`μ ∗ᵥ dirac x b`. -/]
theorem mconv_dirac [CompleteSpace R] (μ : VectorMeasure M R) (x : M) (b : R) :
    μ ∗ₘᵥ dirac x b =
      (μ.map fun y ↦ y * x).mapRangeL ((ContinuousLinearMap.mul ℝ R).flip b) := by
  ext s hs
  rw [mconv_apply_symm _ _ hs]
  have hsm : StronglyMeasurable fun z : M ↦ μ ((fun y ↦ y * z) ⁻¹' s) := by
    have hs' : MeasurableSet ((fun p : M × M ↦ p.2 * p.1) ⁻¹' s) :=
      hs.preimage (measurable_mul.comp measurable_swap)
    simpa [Set.preimage] using stronglyMeasurable_vectorMeasure_prodMk_left (ν := μ) hs'
  rw [integral_dirac' hsm, mapRangeL_apply, map_apply _ (measurable_mul_const x) hs,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

/-- Left unit identity `dirac 1 1 ∗ₘᵥ ν = ν` for multiplicative vector-measure convolution. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Left unit identity `dirac 0 1 ∗ᵥ ν = ν` for
additive vector-measure convolution. -/]
theorem dirac_one_mconv {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ν : VectorMeasure M R) :
    dirac (1 : M) (1 : R) ∗ₘᵥ ν = ν := by
  rw [dirac_mconv]
  ext s hs
  rw [mapRangeL_apply, map_apply _ (measurable_const_mul 1) hs]
  simp

/-- Right unit identity `μ ∗ₘᵥ dirac 1 1 = μ` for multiplicative vector-measure convolution. -/
@[to_additive (dont_translate := R) (attr := simp) /-- Right unit identity `μ ∗ᵥ dirac 0 1 = μ`
for additive vector-measure convolution. -/]
theorem mconv_dirac_one {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (μ : VectorMeasure M R) :
    μ ∗ₘᵥ dirac (1 : M) (1 : R) = μ := by
  rw [mconv_dirac]
  ext s hs
  rw [mapRangeL_apply, map_apply _ (measurable_mul_const 1) hs]
  simp

end DiracConvolution

section Fubini

open scoped MeasureTheory.VectorMeasure

variable {M R G I J : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]
  [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

@[to_additive (dont_translate := R G I)]
private lemma integral_mconv_map_helper [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {D : G →L[ℝ] R →L[ℝ] I} {f : M → G} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂[D; μ ∗ₘᵥ ν] =
      ∫ᵛ p : M × M, f (p.1 * p.2) ∂[D; μ.prod ν (ContinuousLinearMap.mul ℝ R)] := by
  have hprod_int :
      (μ.prod ν (ContinuousLinearMap.mul ℝ R)).Integrable (fun p : M × M ↦ f (p.1 * p.2)) :=
    ((integrable_map_measure hf.aestronglyMeasurable
      measurable_mul.aemeasurable).mp hf).prod_vectorMeasure
  rw [mconv_def, integral_map measurable_mul
    (hf.aestronglyMeasurable.mono_measure (variation_prod_map_mul_le μ ν)) hprod_int]

/-- General Fubini theorem for integration against `μ ∗ₘᵥ ν` in a non-unital normed ring `R`
(compatible order `(x, y) ↦ f (x * y)`). -/
@[to_additive (dont_translate := R G I J) /-- General Fubini theorem for integration against
`μ ∗ᵥ ν` in a non-unital normed ring `R` (compatible order `(x, y) ↦ f (x + y)`). -/]
theorem integral_mconv [CompleteSpace R] [CompleteSpace J]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {B : G →L[ℝ] R →L[ℝ] J} {C : J →L[ℝ] R →L[ℝ] I} {D : G →L[ℝ] R →L[ℝ] I}
    {f : M → G} (hf : Integrable f (μ.variation ∗ₘ ν.variation))
    (h : ∀ v (r₁ r₂ : R), D v (r₁ * r₂) = C (B v r₂) r₁) :
    ∫ᵛ z, f z ∂[D; μ ∗ₘᵥ ν] = ∫ᵛ x, (∫ᵛ y, f (x * y) ∂[B; ν]) ∂[C; μ] := by
  have hfprod : Integrable (fun p : M × M ↦ f (p.1 * p.2)) (μ.variation.prod ν.variation) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_mul.aemeasurable).mp hf
  rw [integral_mconv_map_helper hf]
  exact integral_prod hfprod h

/-- Symmetric Fubini theorem for integration against `μ ∗ₘᵥ ν` in a non-unital normed ring `R`
(swapped iterated order `∫ᵛ y, ∫ᵛ x, f (x * y)`). -/
@[to_additive (dont_translate := R G I J) /-- Symmetric Fubini theorem for integration against
`μ ∗ᵥ ν` in a non-unital normed ring `R` (swapped iterated order `∫ᵛ y, ∫ᵛ x, f (x + y)`). -/]
theorem integral_mconv_symm [CompleteSpace R] [CompleteSpace J]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {B : G →L[ℝ] R →L[ℝ] J} {C : J →L[ℝ] R →L[ℝ] I} {D : G →L[ℝ] R →L[ℝ] I}
    {f : M → G} (hf : Integrable f (μ.variation ∗ₘ ν.variation))
    (h : ∀ v (r₁ r₂ : R), D v (r₂ * r₁) = C (B v r₂) r₁) :
    ∫ᵛ z, f z ∂[D; μ ∗ₘᵥ ν] = ∫ᵛ y, (∫ᵛ x, f (x * y) ∂[B; μ]) ∂[C; ν] := by
  have hfprod : Integrable (fun p : M × M ↦ f (p.1 * p.2)) (μ.variation.prod ν.variation) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_mul.aemeasurable).mp hf
  rw [integral_mconv_map_helper hf]
  exact integral_prod_symm hfprod h

/-- Multiplication-pairing Fubini theorem for general (possibly non-commutative) normed algebras `R`
using `(ContinuousLinearMap.mul ℝ R).flip`. -/
@[to_additive (dont_translate := R) integral_conv_flip_mul /-- Additive-domain
multiplication-pairing Fubini theorem for general (possibly non-commutative) normed algebras `R`
using `(ContinuousLinearMap.mul ℝ R).flip`. -/]
theorem integral_mconv_flip_mul [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : M → R} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂[(ContinuousLinearMap.mul ℝ R).flip; μ ∗ₘᵥ ν] =
      ∫ᵛ x, (∫ᵛ y, f (x * y) ∂[(ContinuousLinearMap.mul ℝ R).flip; ν])
        ∂[(ContinuousLinearMap.mul ℝ R).flip; μ] :=
  integral_mconv hf fun v r₁ r₂ ↦ by simp [mul_assoc]

/-- Symmetric multiplication-pairing Fubini theorem for general (possibly non-commutative) normed
algebras `R` using `ContinuousLinearMap.mul ℝ R`. -/
@[to_additive (dont_translate := R) integral_conv_mul_symm /-- Symmetric additive-domain
multiplication-pairing Fubini theorem for general (possibly non-commutative) normed algebras `R`
using `ContinuousLinearMap.mul ℝ R`. -/]
theorem integral_mconv_mul_symm [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : M → R} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ R; μ ∗ₘᵥ ν] =
      ∫ᵛ y, (∫ᵛ x, f (x * y) ∂[ContinuousLinearMap.mul ℝ R; μ])
        ∂[ContinuousLinearMap.mul ℝ R; ν] :=
  integral_mconv_symm hf fun v r₁ r₂ ↦ by simp [mul_assoc]

/-- Fubini theorem for integrating a real-valued function against `μ ∗ₘᵥ ν`. -/
@[to_additive (dont_translate := R) integral_conv_smul /-- Fubini theorem for integrating a
real-valued function against `μ ∗ᵥ ν`. -/]
theorem integral_mconv_smul [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : M → ℝ} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂•(μ ∗ₘᵥ ν) =
      ∫ᵛ x, (∫ᵛ y, f (x * y) ∂•ν) ∂[(ContinuousLinearMap.mul ℝ R).flip; μ] :=
  integral_mconv hf fun v r₁ r₂ ↦ by simp

/-- Symmetric Fubini theorem for integrating a real-valued function against `μ ∗ₘᵥ ν`. -/
@[to_additive (dont_translate := R) integral_conv_smul_symm /-- Symmetric Fubini theorem for
integrating a real-valued function against `μ ∗ᵥ ν`. -/]
theorem integral_mconv_smul_symm [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : M → ℝ} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂•(μ ∗ₘᵥ ν) =
      ∫ᵛ y, (∫ᵛ x, f (x * y) ∂•μ) ∂[ContinuousLinearMap.mul ℝ R; ν] :=
  integral_mconv_symm hf fun v r₁ r₂ ↦ by simp

end Fubini

section CommutativeFubini

open scoped MeasureTheory.VectorMeasure

/-- Fubini theorem for scalar-algebra convolution over a commutative non-unital normed ring `R`
(including `ℝ` and `ℂ`). -/
@[to_additive (dont_translate := R) integral_conv_mul /-- Fubini theorem for additive convolution
over a commutative non-unital normed ring `R` (including `ℝ` and `ℂ`). -/]
theorem integral_mconv_mul {M R : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    [NonUnitalNormedCommRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    [CompleteSpace R] {μ ν : VectorMeasure M R}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : M → R} (hf : Integrable f (μ.variation ∗ₘ ν.variation)) :
    ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ R; μ ∗ₘᵥ ν] =
      ∫ᵛ x, (∫ᵛ y, f (x * y) ∂[ContinuousLinearMap.mul ℝ R; ν])
        ∂[ContinuousLinearMap.mul ℝ R; μ] := by
  simpa [ContinuousLinearMap.flip_mul] using integral_mconv_flip_mul hf

end CommutativeFubini

section StructureLaws

open scoped MeasureTheory.VectorMeasure

variable {M M' R R' : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]
  [Monoid M'] [MeasurableSpace M'] [MeasurableMul₂ M']
  [NonUnitalNormedRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
  [NonUnitalNormedRing R'] [NormedSpace ℝ R'] [IsScalarTower ℝ R' R'] [SMulCommClass ℝ R' R']

/-- Convolution of vector measures is associative, without requiring commutativity of `M` or `R`
and requiring finite variation only on the first two factors. -/
@[to_additive (dont_translate := R) /-- Additive convolution of vector measures is associative,
without requiring commutativity of `M` or `R` and requiring finite variation only on the first two
factors. -/]
theorem mconv_assoc [CompleteSpace R] (μ ν ρ : VectorMeasure M R)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    (μ ∗ₘᵥ ν) ∗ₘᵥ ρ = μ ∗ₘᵥ (ν ∗ₘᵥ ρ) := by
  ext s hs
  rw [mconv_apply (μ ∗ₘᵥ ν) ρ hs, mconv_apply μ (ν ∗ₘᵥ ρ) hs]
  have hsm : StronglyMeasurable fun u : M ↦ ρ ((fun z ↦ u * z) ⁻¹' s) :=
    stronglyMeasurable_vectorMeasure_prodMk_left (hs.preimage measurable_mul)
  have hf : Integrable (fun u : M ↦ ρ ((fun z ↦ u * z) ⁻¹' s)) (μ.variation ∗ₘ ν.variation) :=
    Integrable.of_bound hsm.aestronglyMeasurable (ρ.bound : ℝ)
      (Eventually.of_forall fun _ ↦ norm_apply_le_bound)
  rw [integral_mconv_flip_mul hf]
  congr 1 with x
  have hsx : MeasurableSet ((fun w : M ↦ x * w) ⁻¹' s) := hs.preimage (measurable_const_mul x)
  rw [mconv_apply ν ρ hsx]
  congr 1 with y
  congr 1
  ext z
  simp [mul_assoc]

/-- Pushforward along a measurable monoid homomorphism distributes over convolution. -/
@[to_additive (dont_translate := R) /-- Pushforward along a measurable additive monoid
homomorphism distributes over additive convolution. -/]
theorem map_mconv_monoidHom [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure ν.variation]
    (φ : M →* M') (hφ : Measurable φ) :
    (μ ∗ₘᵥ ν).map φ = (μ.map φ) ∗ₘᵥ (ν.map φ) := by
  have hprod :
      (μ.prod ν (ContinuousLinearMap.mul ℝ R)).map (Prod.map φ φ) =
        (μ.map φ).prod (ν.map φ) (ContinuousLinearMap.mul ℝ R) := by
    refine (prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_).symm
    rw [map_apply _ (hφ.prodMap hφ) (hs.prod ht)]
    have hpre : Prod.map φ φ ⁻¹' (s ×ˢ t) = (φ ⁻¹' s) ×ˢ (φ ⁻¹' t) := rfl
    rw [hpre, prod_apply, ContinuousLinearMap.mul_apply',
      map_apply _ hφ hs, map_apply _ hφ ht, ContinuousLinearMap.mul_apply']
  rw [mconv_def, mconv_def, map_map_of_measurable _ measurable_mul hφ,
    ← hprod, map_map_of_measurable _ (hφ.prodMap hφ) measurable_mul]
  have hcomp : φ ∘ (fun p : M × M ↦ p.1 * p.2) = (fun p : M' × M' ↦ p.1 * p.2) ∘ Prod.map φ φ := by
    ext p
    simp
  rw [hcomp]

/-- Value-side continuous linear maps preserving multiplication distribute over convolution. -/
@[to_additive (dont_translate := R R') /-- Value-side continuous linear maps preserving
multiplication distribute over additive convolution. -/]
theorem mapRangeL_mconv [CompleteSpace R]
    {μ ν : VectorMeasure M R} [IsFiniteMeasure ν.variation]
    (ψ : R →L[ℝ] R') (hψ : ∀ a b : R, ψ (a * b) = ψ a * ψ b) :
    mapRangeL ψ (μ ∗ₘᵥ ν) = (mapRangeL ψ μ) ∗ₘᵥ (mapRangeL ψ ν) := by
  have : IsFiniteMeasure (mapRangeL ψ ν).variation := by
    refine isFiniteMeasure_of_le (‖ψ‖₊ • ν.variation) ?_
    refine variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [mapRangeL_apply, _root_.smul_apply, Measure.nnreal_smul_coe_apply]
    refine (ψ.le_opENorm _).trans ?_
    rw [eNorm_eq_nnNorm ψ]
    gcongr
    exact eNorm_measure_le_variation ν s
  have hprod :
      mapRangeL ψ (μ.prod ν (ContinuousLinearMap.mul ℝ R)) =
        (mapRangeL ψ μ).prod (mapRangeL ψ ν) (ContinuousLinearMap.mul ℝ R') := by
    refine (prod_eq_of_forall_apply_prod fun s t _ _ ↦ ?_).symm
    simp only [mapRangeL_apply, prod_apply, ContinuousLinearMap.mul_apply']
    exact hψ (μ s) (ν t)
  rw [mconv_def, mconv_def, ← hprod]
  ext s hs
  rw [mapRangeL_apply, map_apply _ measurable_mul hs, map_apply _ measurable_mul hs,
    mapRangeL_apply]

end StructureLaws

section Commutativity

open scoped MeasureTheory.VectorMeasure

/-- Commutativity of convolution when both `M` and `R` are commutative. -/
@[to_additive (dont_translate := R) /-- Commutativity of additive convolution when `M` is an
additive commutative monoid and `R` is a commutative non-unital normed ring. -/]
theorem mconv_comm {M R : Type*} [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    [NonUnitalNormedCommRing R] [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (μ ν : VectorMeasure M R) :
    μ ∗ₘᵥ ν = ν ∗ₘᵥ μ := by
  rw [mconv_def, mconv_def]
  have hswap : μ.prod ν (ContinuousLinearMap.mul ℝ R) =
      (ν.prod μ (ContinuousLinearMap.mul ℝ R)).map Prod.swap := by
    rw [map_prod_swap, ContinuousLinearMap.flip_mul]
  rw [hswap, map_map_of_measurable _ measurable_swap measurable_mul]
  congr 1
  ext p
  exact mul_comm p.2 p.1

end Commutativity

section Witnesses

open scoped MeasureTheory.VectorMeasure

/-- **Non-abelian witness**: convolution on `Equiv.Perm (Fin 3)` is non-commutative even for
real-valued Dirac measures. -/
theorem dirac_perm_mconv_ne_comm :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    dirac s₀ (1 : ℝ) ∗ₘᵥ dirac s₁ 1 ≠ dirac s₁ 1 ∗ₘᵥ dirac s₀ 1 := by
  intro _ s₀ s₁ h
  have : MeasurableMul₂ (Equiv.Perm (Fin 3)) :=
    ⟨measurable_of_finite _⟩
  have hval := congrArg (fun μ : SignedMeasure (Equiv.Perm (Fin 3)) ↦ μ {s₀ * s₁}) h
  simp only [dirac_mconv_dirac, one_mul] at hval
  have hne : s₀ * s₁ ≠ s₁ * s₀ := by
    intro heq
    have h0 := DFunLike.congr_fun heq 0
    revert h0
    decide
  rw [dirac_apply_of_mem MeasurableSet.of_discrete (Set.mem_singleton _),
    dirac_apply_of_notMem (Set.notMem_singleton_iff.mpr hne.symm)] at hval
  exact one_ne_zero hval

/-- **Zero-divisor witness**: over `ℝ × ℝ`, nonzero Dirac measures `(1, 0) δ_()` and `(0, 1) δ_()`
convolve to `0`, making `variation_mconv_le` strict. -/
theorem dirac_prodZeroDivisor_mconv :
    dirac () ((1 : ℝ), (0 : ℝ)) ∗ₘᵥ dirac () ((0 : ℝ), (1 : ℝ)) = 0 ∧
      (dirac () ((1 : ℝ), (0 : ℝ)) ∗ₘᵥ dirac () ((0 : ℝ), (1 : ℝ))).variation Set.univ <
        ((dirac () ((1 : ℝ), (0 : ℝ))).variation ∗ₘ
          (dirac () ((0 : ℝ), (1 : ℝ))).variation) Set.univ := by
  have : MeasurableMul₂ Unit := ⟨measurable_const⟩
  have hmul : ((1 : ℝ), (0 : ℝ)) * ((0 : ℝ), (1 : ℝ)) = 0 := by
    ext <;> simp
  have hconv : dirac () ((1 : ℝ), (0 : ℝ)) ∗ₘᵥ dirac () ((0 : ℝ), (1 : ℝ)) = 0 := by
    rw [dirac_mconv_dirac, hmul, dirac_zero]
  refine ⟨hconv, ?_⟩
  rw [hconv, variation_zero, Measure.mconv,
    Measure.map_apply measurable_mul MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ,
    Measure.prod_prod]
  simp only [FunLike.coe_zero, Pi.zero_apply, variation_dirac, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.mul_pos (by simp) (by simp)

/-- **Additive-convolution witness**: over `(ℝ, +)`, additive Dirac convolution shifts supports
and multiplies amplitudes, satisfies associativity and commutativity, and admits `dirac 0 1` as
two-sided identity. -/
theorem dirac_real_conv (μ : SignedMeasure ℝ) :
    dirac (1 : ℝ) (2 : ℝ) ∗ᵥ dirac (3 : ℝ) (4 : ℝ) = dirac 4 8 ∧
      dirac (0 : ℝ) (1 : ℝ) ∗ᵥ (dirac (1 : ℝ) (2 : ℝ) ∗ᵥ μ) =
        (μ ∗ᵥ dirac (1 : ℝ) (2 : ℝ)) ∗ᵥ dirac (0 : ℝ) (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [dirac_conv_dirac]
    norm_num
  · rw [dirac_zero_conv, conv_dirac_zero, conv_comm]

end Witnesses

end MeasureTheory.VectorMeasure
