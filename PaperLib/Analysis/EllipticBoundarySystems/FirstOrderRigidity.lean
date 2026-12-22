/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.SurfaceWeakDeriv
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Zero-Extension, `C¹` Multipliers, and Compact-Support Lifts on `W^{1,2}_0`

Under standard Lean axioms, this module provides foundational operators and identities on
$W^{1,2}_0(\Omega)$ and $W^{1,2}_0(B)$ for open sets $\Omega \subseteq B \subseteq \mathbb{R}^2$
with $\Omega$ bounded, together with a compact-support lift into $W^{1,2}_0(B)$ for an arbitrary
open set $B \subseteq \mathbb{R}^2$ and compact subset $K \subseteq B$.

## Main definitions

* `PaperLib.Analysis.EllipticBoundarySystems.c1MulW1p0`: multiplication by a `C¹` function on an
  open neighborhood $V \supseteq \overline{\Omega}$ as a bounded linear operator on
  $W^{1,2}_0(\Omega)$ when $\Omega$ is bounded.
* `PaperLib.Analysis.EllipticBoundarySystems.prodExtW1p0`: composition of `c1MulW1p0` with the
  zero-extension operator `W1p0.extendByZeroL` into $W^{1,2}_0(B)$.
* `PaperLib.Analysis.EllipticBoundarySystems.compactSupportLiftW1p0`: lifts an $L^2(B)$ function
  vanishing a.e. outside a compact set $K \subseteq B$ with weak partial derivatives in $L^2(B)$
  into $W^{1,2}_0(B)$.

## Main results

* `PaperLib.Analysis.EllipticBoundarySystems.extendByZero_w1pPartialDerivL_ae`: commutes
  $\partial_\alpha$ with `W1p0.extendByZeroL` almost everywhere on $B$.
* `PaperLib.Analysis.EllipticBoundarySystems.value_c1MulW1p0_ae`,
  `PaperLib.Analysis.EllipticBoundarySystems.w1pPartialDerivL_c1MulW1p0_ae`: almost-everywhere
  value and product-rule derivative formulas for `c1MulW1p0` on $\Omega$.
* `PaperLib.Analysis.EllipticBoundarySystems.prodExtW1p0_value_ae`,
  `PaperLib.Analysis.EllipticBoundarySystems.prodExtW1p0_deriv_ae`,
  `PaperLib.Analysis.EllipticBoundarySystems.prodExtW1p0_sum_eq`: almost-everywhere value,
  product-rule derivative, and finite-sum identities for `prodExtW1p0` on $B$.
* `PaperLib.Analysis.EllipticBoundarySystems.value_compactSupportLiftW1p0`,
  `PaperLib.Analysis.EllipticBoundarySystems.w1pPartialDerivL_compactSupportLiftW1p0`: identifies
  the value and $\alpha$-th weak partial derivative ($\alpha \in \{0, 1\}$) of
  `compactSupportLiftW1p0` in $L^2(B)$.

## References

* Trung Hieu Giang, *Existence and uniqueness results for a nonlinear Budiansky-Sanders shell
  model*, arXiv:2411.17405 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace LineDeriv Matrix NNReal Topology

namespace PaperLib.Analysis.EllipticBoundarySystems

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section SobolevZeroExtension

/-- Weak partial derivative `∂_α` commutes with zero-extension `W1p0.extendByZeroL` a.e. on `B`. -/
lemma extendByZero_w1pPartialDerivL_ae {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (α : Fin 2) (u : W1p0 volume Ω 2) :
    w1pPartialDerivL α ((W1p0.extendByZeroL hΩB u : W1p0 volume B 2) : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hΩB)
        (w1pPartialDerivL α (u : W1p volume Ω 2)) := by
  have hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hae5 : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) →
      w1pPartialDerivL α (u : W1p volume Ω 2) x =
        innerSL ℝ (W1p.gradient (u : W1p volume Ω 2) x) (EuclideanSpace.single α (1 : ℝ)) :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (w1pPartialDerivL_apply_ae α (u : W1p volume Ω 2)))
      |>.filter_mono (ae_mono Measure.restrict_le_self)
  have hgrad_eq := W1p0.gradient_extendByZeroL hΩB u
  filter_upwards [w1pPartialDerivL_apply_ae α
      ((W1p0.extendByZeroL hΩB u : W1p0 volume B 2) : W1p volume B 2),
    coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet hsub
      (W1p.gradient (u : W1p volume Ω 2)),
    coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet hsub
      (w1pPartialDerivL α (u : W1p volume Ω 2)),
    hae5] with x hx1 hx3 hx4 hx5
  rw [hx1, hgrad_eq, hx3, hx4]
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hx5 hxΩ, (innerSL_apply_apply ℝ _ _).symm]
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, inner_zero_left _]

/-- Multiplication by a `C¹` function `ψ` on an open neighborhood `V ⊇ closure Ω` as a bounded
linear operator `W^{1,2}_0(Ω) →L[ℝ] W^{1,2}_0(Ω)` when `Ω` is bounded. -/
def c1MulW1p0 {Ω : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²}
    (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V) (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 :=
  have hM : ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M) ∧
      (∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) := by
    have hcontD : ContinuousOn (fderiv ℝ ψ) V := hψ.continuousOn_fderiv_of_isOpen hV le_rfl
    rcases (closure (Ω : Set ℝ²)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl,
        fun x hx ↦ by
          have : x ∈ closure (Ω : Set ℝ²) := subset_closure hx
          rw [hemp] at this; exact False.elim this,
        fun x hx ↦ by
          have : x ∈ closure (Ω : Set ℝ²) := subset_closure hx
          rw [hemp] at this; exact False.elim this⟩
    · obtain ⟨x₁, hx₁, hmax1⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hψ.continuousOn.norm.mono hclV)
      obtain ⟨x₂, hx₂, hmax2⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hcontD.norm.mono hclV)
      refine ⟨max ‖ψ x₁‖ ‖fderiv ℝ ψ x₂‖, le_max_of_le_left (norm_nonneg _),
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hle : ‖ψ x‖ ≤ ‖ψ x₁‖ := hmax1 (subset_closure hx)
        simpa only [Real.norm_eq_abs] using hle.trans (le_max_left _ _)
      · have hle : ‖fderiv ℝ ψ x‖ ≤ ‖fderiv ℝ ψ x₂‖ := hmax2 (subset_closure hx)
        exact hle.trans (le_max_right _ _)
  ((ParametricSurface.c1SMulW1pL ψ (hψ.mono (subset_closure.trans hclV)) hM.choose_spec.1
      hM.choose_spec.2.1 hM.choose_spec.2.2).comp
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL).codRestrict
    (w1p0Submodule volume Ω 2).toSubmodule
    fun w ↦ ParametricSurface.c1SMulW1pL_mem_w1p0Submodule _ _ _ _ w.property

/-- Pointwise a.e. value formula for `c1MulW1p0` on `Ω`. -/
lemma value_c1MulW1p0_ae {Ω : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²}
    (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V) (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V)
    (w : W1p0 volume Ω 2) :
    W1p.value (c1MulW1p0 hb hV hclV ψ hψ w : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * W1p.value (w : W1p volume Ω 2) x :=
  ParametricSurface.value_c1SMulW1pL_ae (hψ.mono (subset_closure.trans hclV)) _ _ _
    (w : W1p volume Ω 2)

/-- Pointwise a.e. product-rule derivative formula for `c1MulW1p0` on `Ω`. -/
lemma w1pPartialDerivL_c1MulW1p0_ae {Ω : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) (α : Fin 2) (w : W1p0 volume Ω 2) :
    w1pPartialDerivL α (c1MulW1p0 hb hV hclV ψ hψ w : W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * w1pPartialDerivL α (w : W1p volume Ω 2) x +
        fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ)) * W1p.value (w : W1p volume Ω 2) x :=
  ParametricSurface.w1pPartialDerivL_c1SMulW1pL_ae (hψ.mono (subset_closure.trans hclV)) _ _ _ α
    (w : W1p volume Ω 2)

/-- Multiplication by a `C¹` function `ψ` on `V ⊇ closure Ω` composed with zero-extension
`W1p0.extendByZeroL hΩB : W1p0 volume Ω 2 →L[ℝ] W1p0 volume B 2`. -/
def prodExtW1p0 {Ω B : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) (hΩB : Ω ≤ B)
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume B 2 :=
  (W1p0.extendByZeroL hΩB).comp (c1MulW1p0 hb hV hclV ψ hψ)

private lemma prodExtW1p0_value_aux {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (ψ : ℝ² → ℝ) (w cw : W1p0 volume Ω 2)
    (hcw : W1p.value (cw : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * W1p.value (w : W1p volume Ω 2) x) :
    W1p.value (W1p0.extendByZeroL hΩB cw : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator ψ x *
        W1p.value ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x := by
  let hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hae3 : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) →
      W1p.value (cw : W1p volume Ω 2) x = ψ x * W1p.value (w : W1p volume Ω 2) x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hcw).filter_mono (ae_mono Measure.restrict_le_self)
  have hext_cw : W1p.value (W1p0.extendByZeroL hΩB cw : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (cw : W1p volume Ω 2)) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub _
  have hext_w : W1p.value (W1p0.extendByZeroL hΩB w : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (w : W1p volume Ω 2)) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub _
  filter_upwards [hext_cw, hext_w, hae3] with x h1 h2 h3
  rw [h1, h2]
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · simp only [indicator_of_mem hxΩ, h3 hxΩ]
  · simp only [indicator_of_notMem hxΩ, zero_mul]

/-- Pointwise a.e. value formula for `prodExtW1p0` on `B`. -/
lemma prodExtW1p0_value_ae {Ω B : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) (hΩB : Ω ≤ B)
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) (w : W1p0 volume Ω 2) :
    W1p.value (prodExtW1p0 hb hΩB hV hclV ψ hψ w : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator ψ x *
        W1p.value ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x :=
  prodExtW1p0_value_aux hΩB ψ w _ (value_c1MulW1p0_ae hb hV hclV ψ hψ w)

private lemma prodExtW1p0_deriv_aux {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (ψ : ℝ² → ℝ) (α : Fin 2) (w cw : W1p0 volume Ω 2)
    (hcw : w1pPartialDerivL α (cw : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * w1pPartialDerivL α (w : W1p volume Ω 2) x +
        fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ)) * W1p.value (w : W1p volume Ω 2) x) :
    w1pPartialDerivL α (W1p0.extendByZeroL hΩB cw : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single α (1 : ℝ))) x *
          W1p.value ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator ψ x *
          w1pPartialDerivL α ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x := by
  let hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hae3 : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) →
      w1pPartialDerivL α (cw : W1p volume Ω 2) x =
        ψ x * w1pPartialDerivL α (w : W1p volume Ω 2) x +
          fderiv ℝ ψ x (EuclideanSpace.single α (1 : ℝ)) * W1p.value (w : W1p volume Ω 2) x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hcw).filter_mono (ae_mono Measure.restrict_le_self)
  have hext_w : W1p.value ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (w : W1p volume Ω 2)) :=
    W1p0.value_extendByZeroL hΩB w ▸
      coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
        (W1p.value (w : W1p volume Ω 2))
  have h12 : w1pPartialDerivL α (W1p0.extendByZeroL hΩB cw : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (cw : W1p volume Ω 2)) :=
    (extendByZero_w1pPartialDerivL_ae hΩB α cw).trans
      (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
        (w1pPartialDerivL α (cw : W1p volume Ω 2)))
  have h56 : w1pPartialDerivL α
      ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (w : W1p volume Ω 2)) :=
    (extendByZero_w1pPartialDerivL_ae hΩB α w).trans
      (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
        (w1pPartialDerivL α (w : W1p volume Ω 2)))
  filter_upwards [h12, hae3, hext_w, h56] with x h1 h3 h4 h5
  refine h1.trans ?_
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · simp only [indicator_of_mem hxΩ, h3 hxΩ, h4, h5]; ring
  · simp only [indicator_of_notMem hxΩ, h4, h5, zero_mul, add_zero]

/-- Pointwise a.e. product-rule derivative formula for `prodExtW1p0` on `B`. -/
lemma prodExtW1p0_deriv_ae {Ω B : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) (hΩB : Ω ≤ B)
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) (α : Fin 2) (w : W1p0 volume Ω 2) :
    w1pPartialDerivL α (prodExtW1p0 hb hΩB hV hclV ψ hψ w : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single α (1 : ℝ))) x *
          W1p.value ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator ψ x *
          w1pPartialDerivL α ((W1p0.extendByZeroL hΩB w : W1p0 volume B 2) : W1p volume B 2) x :=
  prodExtW1p0_deriv_aux hΩB ψ α w _ (w1pPartialDerivL_c1MulW1p0_ae hb hV hclV ψ hψ α w)

private lemma prodExtW1p0_sum_aux {Ω B : Opens ℝ²} (hΩB : Ω ≤ B) {m : ℕ}
    (u : Fin m → W1p0 volume Ω 2) (U : Fin m → W1p0 volume B 2)
    (hU : ∀ j, W1p.value (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (u j : W1p volume Ω 2)))
    (ψs : Fin m → ℝ² → ℝ)
    (gs : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    (hgs : ∀ j, gs j =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψs j x * W1p.value (u j : W1p volume Ω 2) x)
    (Ps : Fin m → W1p0 volume B 2)
    (hPs : ∀ j, W1p.value (Ps j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (ψs j) x *
        W1p.value (U j : W1p volume B 2) x)
    (lhs : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hlhs_ae : lhs =ᵐ[volume.restrict (B : Set ℝ²)]
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hΩB)
        (∑ j : Fin m, gs j)) :
    lhs = ∑ j : Fin m, W1p.value (Ps j : W1p volume B 2) := by
  let hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hae_sum : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) →
      (∑ j : Fin m, gs j) x = ∑ j : Fin m, gs j x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (Lp.coeFn_fun_finsetSum Finset.univ gs)).filter_mono (ae_mono Measure.restrict_le_self)
  have hae_mul : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), ∀ j : Fin m, x ∈ (Ω : Set ℝ²) →
      gs j x = ψs j x * W1p.value (u j : W1p volume Ω 2) x :=
    ae_all_iff.2 fun j ↦
      ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (hgs j)).filter_mono
        (ae_mono Measure.restrict_le_self)
  have hlhs_ind : lhs =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (⇑(∑ j : Fin m, gs j)) :=
    hlhs_ae.trans
      (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
        (∑ j : Fin m, gs j))
  apply Lp.ext
  filter_upwards [hlhs_ind,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin m ↦ W1p.value (Ps j : W1p volume B 2)),
    ae_all_iff.2 hPs, ae_all_iff.2 hU, hae_sum, hae_mul] with x h1 h3 h4 h5 h6 h7
  refine (h1.trans ?_).trans h3.symm
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · rw [indicator_of_mem hxΩ, h6 hxΩ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h7 j hxΩ, h4 j, indicator_of_mem hxΩ, h5 j, indicator_of_mem hxΩ]
  · rw [indicator_of_notMem hxΩ]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h4 j, indicator_of_notMem hxΩ, zero_mul]

/-- Expresses the zero-extension of a finite `C¹`-weighted sum as a sum of `prodExtW1p0` values. -/
lemma prodExtW1p0_sum_eq {Ω B : Opens ℝ²} (hb : IsBounded (Ω : Set ℝ²)) (hΩB : Ω ≤ B)
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V) {m : ℕ}
    (u : Fin m → W1p0 volume Ω 2)
    (ψs : Fin m → ℝ² → ℝ) (hψs : ∀ j, ContDiffOn ℝ 1 (ψs j) V)
    (lhs : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hlhs_ae : lhs =ᵐ[volume.restrict (B : Set ℝ²)]
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hΩB)
        (∑ j : Fin m,
          ParametricSurface.continuousOnClosureMulL hb ((hψs j).continuousOn.mono hclV)
            (W1p.value (u j : W1p volume Ω 2)))) :
    lhs = ∑ j : Fin m,
      W1p.value (prodExtW1p0 hb hΩB hV hclV (ψs j) (hψs j) (u j) : W1p volume B 2) :=
  prodExtW1p0_sum_aux hΩB u (fun j ↦ W1p0.extendByZeroL hΩB (u j))
    (fun j ↦ W1p0.value_extendByZeroL hΩB (u j) ▸
      coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hΩB) (W1p.value (u j : W1p volume Ω 2)))
    ψs _
    (fun j ↦
      ParametricSurface.continuousOnClosureMulL_apply_ae hb ((hψs j).continuousOn.mono hclV) _)
    _ (fun j ↦ prodExtW1p0_value_ae hb hΩB hV hclV (ψs j) (hψs j) (u j)) lhs hlhs_ae

private def compactSupportLiftGrad {B : Opens ℝ²}
    (D : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²))) :
    Lp ℝ² 2 (volume.restrict (B : Set ℝ²)) :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single 0 (1 : ℝ))).compLp (D 0)) +
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single 1 (1 : ℝ))).compLp (D 1))

private lemma compactSupportLift_hasWeakFDerivOn {B : Opens ℝ²}
    (w : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (D : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD : ∀ α : Fin 2, HasWeakLineDerivOn volume B w (D α) (EuclideanSpace.single α (1 : ℝ))) :
    HasWeakFDerivOn volume B w (fun x ↦ innerSL ℝ (compactSupportLiftGrad D x)) := by
  let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  have hb0 : HasWeakFDerivOn volume B w (fun x ↦ innerSL ℝ (D 0 x • e0 + D 1 x • e1)) := by
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (Lp.locallyIntegrableOn w (by norm_num)) fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    fin_cases i
    · refine (hD 0).congr_ae_deriv ?_
      filter_upwards with x
      simp [e0, e1, EuclideanSpace.inner_single_left]
    · refine (hD 1).congr_ae_deriv ?_
      filter_upwards with x
      simp [e0, e1, EuclideanSpace.inner_single_left]
  refine hb0.congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).compLp (D 0))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e1).compLp (D 1)),
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).coeFn_compLp (D 0),
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e1).coeFn_compLp (D 1)]
    with x hadd h0 h1
  dsimp only [compactSupportLiftGrad]
  rw [hadd, Pi.add_apply, h0, h1]
  rfl

/-- Lifts `w ∈ L²(B)` vanishing a.e. outside a compact subset `K ⊆ B` into `W^{1,2}_0(B)` given
weak directional derivatives `D α ∈ L²(B)` along `EuclideanSpace.single α 1` for `α : Fin 2`. -/
def compactSupportLiftW1p0 {B : Opens ℝ²} {K : Set ℝ²} (hK : IsCompact K) (hKB : K ⊆ (B : Set ℝ²))
    (w : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hw_supp : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∉ K → w x = 0)
    (D : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD : ∀ α : Fin 2, HasWeakLineDerivOn volume B w (D α) (EuclideanSpace.single α (1 : ℝ))) :
    W1p0 volume B 2 :=
  ⟨W1p.mk w (compactSupportLiftGrad D) (compactSupportLift_hasWeakFDerivOn w D hD), by
    refine W1p.mem_w1p0Submodule_of_isCompact (by simp) hK hKB ?_
    filter_upwards [hw_supp] with x hxK
    rw [W1p.value_mk]
    exact hxK⟩

/-- The `L²` value of `compactSupportLiftW1p0` equals `w`. -/
@[simp]
lemma value_compactSupportLiftW1p0 {B : Opens ℝ²} {K : Set ℝ²} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set ℝ²)) (w : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hw_supp : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∉ K → w x = 0)
    (D : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD : ∀ α : Fin 2, HasWeakLineDerivOn volume B w (D α) (EuclideanSpace.single α (1 : ℝ))) :
    W1p.value (compactSupportLiftW1p0 hK hKB w hw_supp D hD : W1p volume B 2) = w :=
  W1p.value_mk w (compactSupportLiftGrad D) (compactSupportLift_hasWeakFDerivOn w D hD)

/-- The `α`-th weak partial derivative of `compactSupportLiftW1p0` equals `D α`. -/
@[simp]
lemma w1pPartialDerivL_compactSupportLiftW1p0 {B : Opens ℝ²} {K : Set ℝ²} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set ℝ²)) (w : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hw_supp : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∉ K → w x = 0)
    (D : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD : ∀ α : Fin 2, HasWeakLineDerivOn volume B w (D α) (EuclideanSpace.single α (1 : ℝ)))
    (α : Fin 2) :
    w1pPartialDerivL α
        (compactSupportLiftW1p0 hK hKB w hw_supp D hD : W1p volume B 2) = D α := by
  let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  apply Lp.ext
  have hG_eq : W1p.gradient
      (compactSupportLiftW1p0 hK hKB w hw_supp D hD : W1p volume B 2) =
      compactSupportLiftGrad D :=
    W1p.gradient_mk w (compactSupportLiftGrad D) (compactSupportLift_hasWeakFDerivOn w D hD)
  filter_upwards [w1pPartialDerivL_apply_ae α
      (compactSupportLiftW1p0 hK hKB w hw_supp D hD : W1p volume B 2),
    Lp.coeFn_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).compLp (D 0))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e1).compLp (D 1)),
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).coeFn_compLp (D 0),
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e1).coeFn_compLp (D 1)]
    with x h1 hadd h0 h1'
  rw [h1, hG_eq]
  dsimp only [compactSupportLiftGrad]
  rw [hadd, Pi.add_apply, h0, h1']
  fin_cases α <;>
    simp [e0, e1, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

end SobolevZeroExtension

end PaperLib.Analysis.EllipticBoundarySystems

end
