/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

/-!
# Bochner Integrals Preserving Closed Positive Cones

In a real ordered Banach space `X` whose positive cone `{x : X | 0 ≤ x}` is norm-closed,
`orderClosedTopology_iff_isClosed_nonneg` produces `OrderClosedTopology X` and hence
`ClosedIciTopology X`. This module exposes direct Bochner integral, set integral, and interval
integral positivity, monotonicity, and symmetric order-interval estimate lemmas under the explicit
closed-cone hypothesis `IsClosed {x : X | 0 ≤ x}` (supplementing Mathlib's `ℝ`-specialized
`setIntegral_nonneg` and `intervalIntegral.integral_nonneg` helpers). All results are proved under
standard Lean axioms.

## Main results

- `MeasureTheory.integral_nonneg_of_ae_closedCone`, `MeasureTheory.integral_nonneg_closedCone`,
  `MeasureTheory.integral_mono_ae_closedCone`, `MeasureTheory.integral_mono_closedCone`,
  `MeasureTheory.integral_symm_bounds_closedCone`
- `MeasureTheory.setIntegral_nonneg_of_ae_restrict_closedCone`,
  `MeasureTheory.setIntegral_nonneg_closedCone`, `MeasureTheory.setIntegral_mono_on_closedCone`,
  `MeasureTheory.setIntegral_mono_set_of_nonneg_closedCone`,
  `MeasureTheory.integral_Ioi_mono_of_nonneg_closedCone`
- `intervalIntegral.integral_nonneg_closedCone`, `intervalIntegral.integral_mono_on_closedCone`,
  `intervalIntegral.integral_symm_bounds_closedCone`

## References

- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016 (`doi:10.1007/978-3-319-48520-1`).
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974
  (`doi:10.1007/978-3-642-65970-6`).
- R. G. Bartle, N. Dunford, and J. T. Schwartz, *Weak compactness and vector measures*, Canadian J.
  Math. 7 (1955), 289–305 (`doi:10.4153/cjm-1955-032-1`).
- H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), 620–709 (`doi:10.1137/1018114`).
* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Relatively uniformly continuous
  semigroups on ordered vector spaces*, arXiv:2412.21074 (2024) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set

namespace MeasureTheory

section FullAndSetIntegral

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X]

private lemma isOrderedModule_of_posSMulMono : IsOrderedModule ℝ X :=
  IsOrderedModule.of_smul_nonneg fun _ ha _ hb ↦ smul_nonneg ha hb

/-- In a normed ordered additive group with a closed positive cone, the Bochner integral of an
a.e. nonnegative function is nonnegative. -/
theorem integral_nonneg_of_ae_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f : α → X} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ ∫ x, f x ∂μ := by
  have : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr hclosed
  have : IsOrderedModule ℝ X := isOrderedModule_of_posSMulMono
  exact integral_nonneg_of_ae hf

/-- Pointwise version of `MeasureTheory.integral_nonneg_of_ae_closedCone`. -/
theorem integral_nonneg_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f : α → X} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x, f x ∂μ :=
  integral_nonneg_of_ae_closedCone hclosed (Filter.Eventually.of_forall hf)

/-- Monotonicity of Bochner integrals with respect to a.e. inequality in a closed-cone ordered
normed space. -/
theorem integral_mono_ae_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f g : α → X} (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  have : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr hclosed
  have : IsOrderedModule ℝ X := isOrderedModule_of_posSMulMono
  exact integral_mono_ae hf hg h

/-- Pointwise monotonicity of Bochner integrals in a closed-cone ordered normed space. -/
theorem integral_mono_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f g : α → X} (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
  integral_mono_ae_closedCone hclosed hf hg (Filter.Eventually.of_forall h)

/-- Symmetric order-interval preservation for Bochner integrals in a closed-cone ordered normed
space: if `-g ≤ f ≤ g` a.e., then `-(∫ g) ≤ ∫ f ≤ ∫ g`. -/
theorem integral_symm_bounds_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f g : α → X} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, -g x ≤ f x ∧ f x ≤ g x) :
    -(∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  refine ⟨?_, integral_mono_ae_closedCone hclosed hf hg (h.mono fun _ hx ↦ hx.2)⟩
  rw [← integral_neg]
  exact integral_mono_ae_closedCone hclosed hg.neg hf (h.mono fun _ hx ↦ hx.1)

/-- In a normed ordered additive group with a closed positive cone, the set Bochner integral of an
a.e. nonnegative function on `s` is nonnegative. -/
theorem setIntegral_nonneg_of_ae_restrict_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {s : Set α} {f : α → X} (hf : 0 ≤ᵐ[μ.restrict s] f) : 0 ≤ ∫ x in s, f x ∂μ :=
  integral_nonneg_of_ae_closedCone hclosed hf

/-- Pointwise set Bochner integral positivity in a closed-cone ordered normed space. -/
theorem setIntegral_nonneg_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {s : Set α} (hs : MeasurableSet s) {f : α → X} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∫ x in s, f x ∂μ :=
  setIntegral_nonneg_of_ae_restrict_closedCone hclosed
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall hf))

/-- Pointwise set Bochner integral monotonicity in a closed-cone ordered normed space. -/
theorem setIntegral_mono_on_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {s : Set α} {f g : α → X} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hs : MeasurableSet s) (h : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ∂μ ≤ ∫ x in s, g x ∂μ := by
  have : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr hclosed
  have : IsOrderedModule ℝ X := isOrderedModule_of_posSMulMono
  exact setIntegral_mono_on hf hg hs h

/-- Monotonicity of set Bochner integrals under enlargement of the domain of integration for
nonnegative integrands in a closed-cone ordered normed space. -/
theorem setIntegral_mono_set_of_nonneg_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {s t : Set α} {f : α → X} (hfi : IntegrableOn f t μ) (hf : 0 ≤ᵐ[μ.restrict t] f)
    (hst : s ≤ᵐ[μ] t) :
    ∫ x in s, f x ∂μ ≤ ∫ x in t, f x ∂μ := by
  have : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr hclosed
  have : IsOrderedModule ℝ X := isOrderedModule_of_posSMulMono
  exact setIntegral_mono_set hfi hf hst

/-- For a nonnegative integrand on `(0, ∞)` integrable with respect to Lebesgue measure in a
closed-cone ordered normed space, the tail integral over `(a, ∞)` (`0 ≤ a`) is bounded above by the
full half-line integral over `(0, ∞)`. -/
theorem integral_Ioi_mono_of_nonneg_closedCone (hclosed : IsClosed {x : X | 0 ≤ x})
    {f : ℝ → X} {a : ℝ} (ha : 0 ≤ a) (hfi : IntegrableOn f (Ioi 0))
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∫ t in Ioi a, f t ≤ ∫ t in Ioi 0, f t :=
  setIntegral_mono_set_of_nonneg_closedCone hclosed hfi hf
    (Filter.Eventually.of_forall fun _ hx ↦ ha.trans_lt hx)

end FullAndSetIntegral

end MeasureTheory

namespace intervalIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- In a normed ordered additive group with a closed positive cone, the Bochner interval integral
over `[a, b]` (`a ≤ b`) of a nonnegative integrand is nonnegative. -/
theorem integral_nonneg_closedCone (hclosed : IsClosed {x : X | 0 ≤ x}) {μ : Measure ℝ}
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → X} (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    0 ≤ ∫ t in a..b, f t ∂μ := by
  rw [integral_of_le hab]
  exact MeasureTheory.setIntegral_nonneg_of_ae_restrict_closedCone hclosed
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ hf t (Ioc_subset_Icc_self ht)))

/-- Pointwise monotonicity of Bochner interval integrals over `[a, b]` (`a ≤ b`) in a closed-cone
ordered normed space. -/
theorem integral_mono_on_closedCone (hclosed : IsClosed {x : X | 0 ≤ x}) {μ : Measure ℝ}
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → X}
    (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b)
    (h : ∀ t ∈ Icc a b, f t ≤ g t) :
    ∫ t in a..b, f t ∂μ ≤ ∫ t in a..b, g t ∂μ := by
  rw [integral_of_le hab, integral_of_le hab]
  exact MeasureTheory.setIntegral_mono_on_closedCone hclosed hf.1 hg.1 measurableSet_Ioc
    fun t ht ↦ h t (Ioc_subset_Icc_self ht)

/-- Symmetric order-interval preservation for Bochner interval integrals over `[a, b]` (`a ≤ b`)
in a closed-cone ordered normed space. -/
theorem integral_symm_bounds_closedCone (hclosed : IsClosed {x : X | 0 ≤ x}) {μ : Measure ℝ}
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → X}
    (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b)
    (h : ∀ t ∈ Icc a b, -g t ≤ f t ∧ f t ≤ g t) :
    -(∫ t in a..b, g t ∂μ) ≤ ∫ t in a..b, f t ∂μ ∧
      ∫ t in a..b, f t ∂μ ≤ ∫ t in a..b, g t ∂μ := by
  refine ⟨?_, integral_mono_on_closedCone hclosed hab hf hg fun t ht ↦ (h t ht).2⟩
  rw [← integral_neg]
  exact integral_mono_on_closedCone hclosed hab hg.neg hf fun t ht ↦ (h t ht).1

end intervalIntegral
