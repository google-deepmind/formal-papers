/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.NormalForm.Basic
import TauCeti.Analysis.Fredholm.NormalForm.Determinant
import TauCeti.Analysis.Fredholm.NormalForm.Equivariant
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Discrete and Essential Spectra and Weyl's Resolvent Perturbation Theorem

This module introduces the resolvent sign bridge `LinearPMap.subInv` realizing `(T - z • I)⁻¹`,
the discrete spectrum `LinearPMap.discreteSpectrum` and non-discrete spectrum
`LinearPMap.nonDiscreteSpectrum` (together with their real slices) of a partial linear map
`T : H →ₗ.[ℂ] H`, unitary conjugation invariance, the resolvent spectral mapping characterization of
`T.nonDiscreteSpectrum` for self-adjoint operators, closedness of `T.nonDiscreteSpectrum`, Weyl's
essential spectrum theorem under compact resolvent differences, the inclusion
`T.weylSpectrum ⊆ T.nonDiscreteSpectrum`, semibounded spectrum collapse when
`[0, ∞) ⊆ T.nonDiscreteSpectrum`, and concrete diagonal witnesses on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `LinearPMap.subInv`: continuous inverse `(T - z • I)⁻¹` totalized to `0` off
  `T.continuousResolventSet`, with `subInv_def`, `@[simp, grind =] subInv_apply`, `norm_subInv`,
  `subInv_eq_zero_of_notMem_resolventSet`, `adjoint_subInv`, `isSelfAdjoint_subInv_of_im_eq_zero`,
  `subInv_apply_mem_domain`, `apply_subInv_sub`, `subInv_apply_sub`, and `unitaryConj_subInv`.
* `LinearPMap.discreteSpectrum`, `LinearPMap.realDiscreteSpectrum`,
  `LinearPMap.nonDiscreteSpectrum`, `LinearPMap.realNonDiscreteSpectrum`: discrete and
  non-discrete (self-adjoint essential) spectra with `_def`, `@[simp, grind =] mem_*_iff`,
  inclusions, disjointness, union decomposition, and unitary conjugation invariance
  (`discreteSpectrum_unitaryConj`, `nonDiscreteSpectrum_unitaryConj`).
* `IsSelfAdjoint.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_subInv`,
  `IsSelfAdjoint.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent`,
  `IsSelfAdjoint.isClosed_nonDiscreteSpectrum`: resolvent spectral mapping for the
  non-discrete essential spectrum at any resolvent point `z ∈ T.continuousResolventSet` and
  closedness of `T.nonDiscreteSpectrum`.
* `IsSelfAdjoint.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub`,
  `IsSelfAdjoint.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub`: Weyl's essential
  spectrum theorem for self-adjoint operators with compact resolvent difference.
* `IsSelfAdjoint.weylSpectrum_subset_nonDiscreteSpectrum`,
  `IsSelfAdjoint.spectrum_eq_ofReal_Ici_of_isNonnegative`,
  `IsSelfAdjoint.nonDiscreteSpectrum_eq_ofReal_Ici_of_isNonnegative`,
  `IsSelfAdjoint.discreteSpectrum_eq_empty_of_isNonnegative`: Weyl-sequence inclusion and
  nonnegative essential-spectrum collapse.
* `LinearPMap.zero_mem_nonDiscreteSpectrum_invSuccDiagPMap`,
  `LinearPMap.zero_notMem_discreteSpectrum_invSuccDiagPMap`,
  `LinearPMap.one_mem_discreteSpectrum_invSuccDiagPMap`,
  `LinearPMap.one_notMem_nonDiscreteSpectrum_invSuccDiagPMap` (complementing
  `LinearPMap.two_notMem_spectrum_invSuccDiagPMap`): diagonal operator witnesses on `ℓ²(ℕ, ℂ)`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VII.3.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), Theorem XIII.14.
* Michael Landrigan, Matthew Powell, *Fine dimensional properties of spectral measures*,
  arXiv:2107.10883 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Submodule TopologicalSpace Module.End
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Operator resolvent sign bridge `subInv` -/

section SubInv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **shifted inverse** `(T - z • I)⁻¹ = -(z • I - T)⁻¹` of a partial linear map
`T : H →ₗ.[ℂ] H`, totalized to `0` when `z ∉ T.continuousResolventSet`. -/
def subInv (T : H →ₗ.[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  by classical exact if z ∈ T.continuousResolventSet then -T.resolvent z else 0

theorem subInv_def (T : H →ₗ.[ℂ] H) (z : ℂ) :
    T.subInv z =
      by classical exact if z ∈ T.continuousResolventSet then -T.resolvent z else 0 := rfl

/-- On the continuous resolvent set, `T.subInv z` equals `-T.resolvent z`. -/
theorem subInv_eq_neg_resolvent {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ T.continuousResolventSet) :
    T.subInv z = -T.resolvent z := by
  simp only [subInv_def, hz, ↓reduceIte]

/-- Outside the continuous resolvent set, `T.subInv z` vanishes by totalization. -/
theorem subInv_eq_zero_of_notMem_resolventSet {T : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∉ T.continuousResolventSet) : T.subInv z = 0 := by
  simp only [subInv_def, hz, ↓reduceIte]

@[simp, grind =] theorem subInv_apply {T : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∈ T.continuousResolventSet) (y : H) : T.subInv z y = -T.resolvent z y := by
  rw [subInv_eq_neg_resolvent hz, _root_.neg_apply]

/-- On `T.continuousResolventSet`, `T.subInv z` has the same operator norm as `T.resolvent z`. -/
theorem norm_subInv {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ T.continuousResolventSet) :
    ‖T.subInv z‖ = ‖T.resolvent z‖ := by
  rw [subInv_eq_neg_resolvent hz, norm_neg]

/-- For `z ∈ T.continuousResolventSet`, `T.subInv z` maps every vector into `T.domain`. -/
theorem subInv_apply_mem_domain {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ T.continuousResolventSet)
    (y : H) : T.subInv z y ∈ T.domain := by
  rw [subInv_apply hz]
  exact T.domain.neg_mem (resolvent_mem_domain hz y)

/-- Right-inverse identity `(T - z • I) (T.subInv z y) = y` for `z ∈ T.continuousResolventSet`. -/
theorem apply_subInv_sub {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ T.continuousResolventSet) (y : H) :
    T ⟨T.subInv z y, T.subInv_apply_mem_domain hz y⟩ - z • T.subInv z y = y := by
  have hsub : (⟨T.subInv z y, T.subInv_apply_mem_domain hz y⟩ : T.domain) =
      -⟨T.resolvent z y, resolvent_mem_domain hz y⟩ := Subtype.ext (subInv_apply hz y)
  rw [hsub, T.map_neg, subInv_apply hz, _root_.smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact smul_sub_apply_resolvent hz y

/-- Left-inverse identity `T.subInv z (T x - z • x) = x` on `T.domain` for
`z ∈ T.continuousResolventSet`. -/
theorem subInv_apply_sub {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ T.continuousResolventSet)
    (x : T.domain) : T.subInv z (T x - z • (x : H)) = (x : H) := by
  rw [subInv_apply hz, ← neg_sub (z • (x : H)) (T x), _root_.map_neg, neg_neg,
    resolvent_smul_sub_apply hz x]

section SelfAdjointSubInv

variable [CompleteSpace H]

/-- Taking the Hilbert adjoint of `T.subInv z` conjugates `z` when `T` is self-adjoint. -/
theorem adjoint_subInv {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (z : ℂ) :
    (T.subInv z).adjoint = T.subInv (star z) := by
  by_cases hz : z ∈ T.continuousResolventSet
  · have hconj : star z ∈ T.continuousResolventSet := hT.conj_mem_continuousResolventSet hz
    rw [subInv_eq_neg_resolvent hz, subInv_eq_neg_resolvent hconj,
      ← ContinuousLinearMap.star_eq_adjoint, star_neg, ContinuousLinearMap.star_eq_adjoint,
      hT.adjoint_resolvent hz]
    rfl
  · have hconj : star z ∉ T.continuousResolventSet := fun hc ↦
      hz (star_star z ▸ hT.conj_mem_continuousResolventSet hc)
    rw [subInv_eq_zero_of_notMem_resolventSet hz, subInv_eq_zero_of_notMem_resolventSet hconj,
      ← ContinuousLinearMap.star_eq_adjoint, star_zero]

/-- At a real parameter `z` (`z.im = 0`), `T.subInv z` is a bounded self-adjoint operator when `T`
is self-adjoint. -/
theorem isSelfAdjoint_subInv_of_im_eq_zero {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z.im = 0) : IsSelfAdjoint (T.subInv z) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_subInv hT z, RCLike.star_def,
    RCLike.conj_eq_iff_im.mpr hz]

end SelfAdjointSubInv

section UnitarySubInv

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [CompleteSpace H] [CompleteSpace H']

/-- Unitary conjugation transports `subInv` via `U.conjStarAlgEquiv`. -/
theorem unitaryConj_subInv (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).subInv z = U.conjStarAlgEquiv (T.subInv z) := by
  by_cases hz : z ∈ T.continuousResolventSet
  · have hz' : z ∈ (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).continuousResolventSet := by
      rwa [continuousResolventSet_conj (U : H ≃L[ℂ] H') T]
    rw [subInv_eq_neg_resolvent hz', subInv_eq_neg_resolvent hz, _root_.map_neg,
      resolvent_conj (U : H ≃L[ℂ] H') hz]
    ext y
    simp
  · have hz' : z ∉ (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).continuousResolventSet := by
      rwa [continuousResolventSet_conj (U : H ≃L[ℂ] H') T]
    rw [subInv_eq_zero_of_notMem_resolventSet hz', subInv_eq_zero_of_notMem_resolventSet hz,
      _root_.map_zero]

end UnitarySubInv

end SubInv

/-! ### Discrete and essential spectra and invariance -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **discrete spectrum** `σ_disc(T)` of a partial linear map `T : H →ₗ.[ℂ] H`: isolated
points of `T.spectrum` belonging to `T.pointSpectrum` with finite-dimensional eigenspace. -/
def discreteSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | z ∈ T.spectrum ∧ (∃ r > 0, Metric.ball z r ∩ T.spectrum = {z}) ∧
    z ∈ T.pointSpectrum ∧ FiniteDimensional ℂ (LinearMap.ker (T.smulSub z))}

theorem discreteSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.discreteSpectrum =
      {z | z ∈ T.spectrum ∧ (∃ r > 0, Metric.ball z r ∩ T.spectrum = {z}) ∧
        z ∈ T.pointSpectrum ∧ FiniteDimensional ℂ (LinearMap.ker (T.smulSub z))} := rfl

@[simp, grind =] theorem mem_discreteSpectrum_iff {T : H →ₗ.[ℂ] H} {z : ℂ} :
    z ∈ T.discreteSpectrum ↔ z ∈ T.spectrum ∧
      (∃ r > 0, Metric.ball z r ∩ T.spectrum = {z}) ∧ z ∈ T.pointSpectrum ∧
      FiniteDimensional ℂ (LinearMap.ker (T.smulSub z)) := Iff.rfl

/-- The **real discrete spectrum** of `T : H →ₗ.[ℂ] H`: `{r : ℝ | (r : ℂ) ∈ T.discreteSpectrum}`. -/
def realDiscreteSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {r : ℝ | (r : ℂ) ∈ T.discreteSpectrum}

theorem realDiscreteSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realDiscreteSpectrum = {r : ℝ | (r : ℂ) ∈ T.discreteSpectrum} := rfl

@[simp, grind =] theorem mem_realDiscreteSpectrum_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realDiscreteSpectrum ↔ (r : ℂ) ∈ T.discreteSpectrum := Iff.rfl

/-- The **non-discrete (essential) spectrum** `T.spectrum \ T.discreteSpectrum` of a partial
linear map `T : H →ₗ.[ℂ] H`. For self-adjoint operators, this coincides with the essential
spectrum `σ_ess(T)`. -/
def nonDiscreteSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ := T.spectrum \ T.discreteSpectrum

theorem nonDiscreteSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.nonDiscreteSpectrum = T.spectrum \ T.discreteSpectrum := rfl

@[simp, grind =] theorem mem_nonDiscreteSpectrum_iff {T : H →ₗ.[ℂ] H} {z : ℂ} :
    z ∈ T.nonDiscreteSpectrum ↔ z ∈ T.spectrum ∧ z ∉ T.discreteSpectrum := Iff.rfl

/-- The **real non-discrete spectrum** of `T : H →ₗ.[ℂ] H`:
`{r : ℝ | (r : ℂ) ∈ T.nonDiscreteSpectrum}`. -/
def realNonDiscreteSpectrum (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {r : ℝ | (r : ℂ) ∈ T.nonDiscreteSpectrum}

theorem realNonDiscreteSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realNonDiscreteSpectrum = {r : ℝ | (r : ℂ) ∈ T.nonDiscreteSpectrum} := rfl

@[simp, grind =] theorem mem_realNonDiscreteSpectrum_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realNonDiscreteSpectrum ↔ (r : ℂ) ∈ T.nonDiscreteSpectrum := Iff.rfl

/-- Every point of the discrete spectrum belongs to `T.spectrum`. -/
theorem discreteSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) : T.discreteSpectrum ⊆ T.spectrum :=
  fun _ hz ↦ hz.1

/-- Every point of the discrete spectrum is an eigenvalue of `T`. -/
theorem discreteSpectrum_subset_pointSpectrum (T : H →ₗ.[ℂ] H) :
    T.discreteSpectrum ⊆ T.pointSpectrum :=
  fun _ hz ↦ hz.2.2.1

/-- Every point of the non-discrete spectrum belongs to `T.spectrum`. -/
theorem nonDiscreteSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) :
    T.nonDiscreteSpectrum ⊆ T.spectrum :=
  fun _ hz ↦ hz.1

/-- The discrete and non-discrete spectra of `T` are disjoint. -/
theorem disjoint_discreteSpectrum_nonDiscreteSpectrum (T : H →ₗ.[ℂ] H) :
    Disjoint T.discreteSpectrum T.nonDiscreteSpectrum :=
  disjoint_sdiff_self_right

/-- The spectrum of `T` is the disjoint union of its discrete and non-discrete spectra. -/
theorem discreteSpectrum_union_nonDiscreteSpectrum (T : H →ₗ.[ℂ] H) :
    T.discreteSpectrum ∪ T.nonDiscreteSpectrum = T.spectrum :=
  Set.union_sdiff_cancel (discreteSpectrum_subset_spectrum T)

section UnitaryInvariance

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

private def kerSmulSubUnitaryEquiv (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    LinearMap.ker (T.smulSub z) ≃ₗ[ℂ]
      LinearMap.ker ((T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).smulSub z) :=
  let e : H ≃ₗ[ℂ] H' := (U : H ≃L[ℂ] H')
  { toFun := fun x ↦ ⟨⟨e (x.val : H), map_mem_conj_domain (e := e) x.val⟩, by
      rw [LinearMap.mem_ker, smulSub_apply, conj_apply_map (e := e) x.val]
      dsimp only
      rw [← _root_.map_smul e, ← _root_.map_sub e]
      have hx := LinearMap.mem_ker.mp x.property
      rw [smulSub_apply] at hx
      rw [hx, _root_.map_zero]⟩
    invFun := fun y ↦
      ⟨⟨e.symm (y.val : H'), (mem_conj_domain_iff (e := e)).mp y.val.property⟩, by
      rw [LinearMap.mem_ker, smulSub_apply]
      have hy := LinearMap.mem_ker.mp y.property
      rw [smulSub_apply, conj_apply] at hy
      have hy' := congrArg e.symm hy
      rw [_root_.map_sub, _root_.map_smul, e.symm_apply_apply, _root_.map_zero] at hy'
      exact hy'⟩
    left_inv := fun x ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply (x.val : H)))
    right_inv := fun y ↦ Subtype.ext (Subtype.ext (e.apply_symm_apply (y.val : H')))
    map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (_root_.map_add e _ _))
    map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (_root_.map_smul e _ _)) }

/-- Unitary conjugation preserves the point spectrum of a partial linear map. -/
@[simp] theorem pointSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).pointSpectrum = T.pointSpectrum := by
  let e : H ≃ₗ[ℂ] H' := (U : H ≃L[ℂ] H')
  ext z
  simp only [mem_pointSpectrum_iff_exists]
  constructor
  · rintro ⟨x, hx0, hTx⟩
    refine ⟨⟨e.symm (x : H'), (mem_conj_domain_iff (e := e)).mp x.property⟩,
      fun h ↦ hx0 (e.symm.injective (by simpa using h)), ?_⟩
    have heq := congrArg e.symm hTx
    rw [conj_apply, e.symm_apply_apply, e.symm.map_smul] at heq
    exact heq
  · rintro ⟨x, hx0, hTx⟩
    refine ⟨⟨e (x : H), map_mem_conj_domain (e := e) x⟩,
      fun h ↦ hx0 (e.injective (by simpa using h)), ?_⟩
    rw [conj_apply_map (e := e) x, hTx, e.map_smul]

/-- Unitary conjugation preserves the discrete spectrum of a partial linear map. -/
@[simp] theorem discreteSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).discreteSpectrum = T.discreteSpectrum := by
  ext z
  simp only [mem_discreteSpectrum_iff, spectrum_conj (U : H ≃L[ℂ] H') T, pointSpectrum_unitaryConj]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun _ ↦ (kerSmulSubUnitaryEquiv U T z).symm.finiteDimensional,
      fun _ ↦ (kerSmulSubUnitaryEquiv U T z).finiteDimensional⟩

/-- Unitary conjugation preserves the non-discrete spectrum of a partial linear map. -/
@[simp] theorem nonDiscreteSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (T.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).nonDiscreteSpectrum = T.nonDiscreteSpectrum := by
  rw [nonDiscreteSpectrum_def, nonDiscreteSpectrum_def, spectrum_conj (U : H ≃L[ℂ] H') T,
    discreteSpectrum_unitaryConj]

end UnitaryInvariance

end Definitions

/-! ### Resolvent spectral mapping and Weyl's essential spectrum theorem -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The resolvent of a self-adjoint operator at any resolvent point is a bounded normal
operator. -/
theorem _root_.IsSelfAdjoint.isStarNormal_resolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z ∈ T.continuousResolventSet) : IsStarNormal (T.resolvent z) := by
  rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
    hT.adjoint_resolvent hz, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  exact resolvent_comm (hT.conj_mem_continuousResolventSet hz) hz

private lemma continuousOn_of_isolated_zero_complex {f : ℂ → ℂ} {s : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y ∈ Metric.ball (0 : ℂ) δ, ¬ (y ≠ 0 ∧ y ∈ s))
    (hcont_away : ∀ x ≠ 0, ContinuousWithinAt f s x) : ContinuousOn f s := fun x _ ↦ by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε ↦ ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
    have hy0 : y = 0 := by
      by_contra hne
      exact hgap y (by simpa [Metric.mem_ball] using hy_dist) ⟨hne, hy_mem⟩
    simpa [hy0] using hε
  · exact hcont_away x hx0

private lemma isFredholm_of_isolated_spectrum_isStarNormal {A : H →L[ℂ] H} [hA : IsStarNormal A]
    (hiso : ¬ AccPt (0 : ℂ) (𝓟 (_root_.spectrum ℂ A)))
    (hfin : FiniteDimensional ℂ A.ker) : A.IsFredholm := by
  obtain ⟨δ, hδ, hgap⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, not_frequently] at hiso)
  have hcont_P : ContinuousOn (({0} : Set ℂ).indicator (1 : ℂ → ℂ)) (_root_.spectrum ℂ A) :=
    continuousOn_of_isolated_zero_complex hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      refine fun ε hε ↦ ⟨‖x‖, norm_pos_iff.mpr hx0, fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦
        lt_irrefl _ (by rwa [h0, dist_zero_left] at hy_dist)
      simpa [hx0, hy0] using hε
  let g : ℂ → ℂ := fun x ↦ if x = 0 then 0 else x⁻¹
  have hcont_g : ContinuousOn g (_root_.spectrum ℂ A) :=
    continuousOn_of_isolated_zero_complex hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hx0) ε hε
      refine ⟨min η ‖x‖, lt_min hη (norm_pos_iff.mpr hx0), fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦ lt_irrefl _ (by
        have hlt := hy_dist.trans_le (min_le_right _ _)
        rwa [h0, dist_zero_left] at hlt)
      simpa [g, hx0, hy0] using hη_ball (hy_dist.trans_le (min_le_left _ _))
  set P : H →L[ℂ] H := cfc (({0} : Set ℂ).indicator (1 : ℂ → ℂ)) A
  set B : H →L[ℂ] H := cfc g A
  have hAP : A * P = 0 := by
    dsimp [P]; nth_rw 1 [← cfc_id ℂ A]
    rw [← cfc_mul _ _ A continuousOn_id hcont_P, ← cfc_zero ℂ A]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [hx0]
  have hBA : B * A = 1 - P := by
    dsimp [B, P]; nth_rw 2 [← cfc_id ℂ A]
    rw [← cfc_mul _ _ A hcont_g continuousOn_id, ← cfc_const_one ℂ A,
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hAB : A * B = 1 - P := by
    dsimp [B, P]; nth_rw 1 [← cfc_id ℂ A]
    rw [← cfc_mul _ _ A continuousOn_id hcont_g, ← cfc_const_one ℂ A,
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hPrange : P.range ≤ A.ker := by
    rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAP x
  have : FiniteDimensional ℂ P.range := Submodule.finiteDimensional_of_le hPrange
  have hPfin : LinearMap.HasFiniteRange (P : H →ₗ[ℂ] H) := Module.Finite.iff_fg.mp inferInstance
  have hnegP_cpt : IsCompactOperator (-P : H →L[ℂ] H) := by
    simpa only [FunLike.coe_neg] using hPfin.isCompactOperator.neg
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one (S := B)
    (by have hrw : B.comp A - 1 = -P := by change B * A - 1 = -P; rw [hBA]; abel
        rwa [hrw])
    (by have hrw : A.comp B - 1 = -P := by change A * B - 1 = -P; rw [hAB]; abel
        rwa [hrw])

private lemma hasAscentAt_one_of_isStarNormal {A : H →L[ℂ] H} (hA : IsStarNormal A) :
    HasAscentAt (A : Module.End ℂ H) 1 := by
  rw [hasAscentAt_iff, pow_one]
  refine le_antisymm (((A : Module.End ℂ H).iterateKer.monotone (Nat.le_succ 1))) fun x hx ↦ ?_
  rw [LinearMap.mem_ker] at hx ⊢
  change A (A x) = 0 at hx
  have hadj : ContinuousLinearMap.adjoint A (A x) = 0 :=
    (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hA (A x)).mpr hx
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  calc ⟪A x, A x⟫_ℂ = ⟪x, ContinuousLinearMap.adjoint A (A x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right A x (A x)).symm
    _ = 0 := by rw [hadj, inner_zero_right]

private lemma not_accPt_spectrum_zero_of_isFredholm_isStarNormal {A : H →L[ℂ] H}
    (hA : IsStarNormal A) (hF : A.IsFredholm) : ¬ AccPt (0 : ℂ) (𝓟 (_root_.spectrum ℂ A)) := by
  have ha1 : HasAscentAt (A : Module.End ℂ H) 1 := hasAscentAt_one_of_isStarNormal hA
  have hAF : LinearMap.IsFredholmLinearMap (A : Module.End ℂ H) := ⟨hF.finite_ker, hF.finite_coker⟩
  have hind0 : A.index = 0 :=
    ContinuousLinearMap.index_eq_zero_of_ker_adjoint_eq hF
      (ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker hA)
  have hd1 : HasDescentAt (A : Module.End ℂ H) 1 := (descent_le_natCast_iff _ 1).mp <|
    (hAF.descent_le_ascent_of_index_nonneg (by rw [← ContinuousLinearMap.index_def, hind0])).trans
      ((ascent_le_natCast_iff _ 1).mpr ha1)
  have hc : (LinearMap.ker ((A : Module.End ℂ H) ^ 1)).IsTopCompl
      (LinearMap.range ((A : Module.End ℂ H) ^ 1)) :=
    (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha1 hd1).isTopCompl_of_isClosed
      (by simpa only [pow_one] using A.isClosed_ker)
      (by simpa only [pow_one] using hF.isClosed_range)
  let N := LinearMap.range ((A : Module.End ℂ H) ^ 1)
  let P : H →L[ℂ] H := (LinearMap.ker ((A : Module.End ℂ H) ^ 1)).projectionL N hc
  have hP : P * P = P := Submodule.isIdempotentElem_projectionL hc
  have hPN : P.ker = N := Submodule.ker_projectionL hc
  have hAP : A * P = 0 := ContinuousLinearMap.ext fun x ↦ by
    have hx : P x ∈ LinearMap.ker ((A : Module.End ℂ H) ^ 1) :=
      Submodule.range_projectionL hc ▸ ⟨x, rfl⟩
    rw [pow_one, LinearMap.mem_ker] at hx; exact hx
  have h1P (v : H) : (1 - P) v ∈ N := by
    rw [← hPN, LinearMap.mem_ker]; change (P * (1 - P)) v = 0
    rw [mul_sub, mul_one, hP, sub_self, _root_.zero_apply]
  have hU : IsUnit (A + P) := by
    have h1 : A * (1 - P) + P = A + P := by rw [mul_sub, mul_one, hAP, sub_zero]
    rw [← h1]
    refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · set z := x - y
      have h0 : P z + A ((1 - P) z) = 0 := by
        have hu : (A * (1 - P) + P) (x - y) = 0 := by rw [_root_.map_sub, hxy, sub_self]
        change (A * (1 - P) + P) z = 0 at hu
        rwa [_root_.add_apply, _root_.mul_apply_eq_comp, add_comm] at hu
      have hAn : A ((1 - P) z) ∈ N := by
        obtain ⟨u, hu⟩ := h1P z
        exact ⟨A u, by rw [pow_one] at hu ⊢; exact congrArg A hu⟩
      have hPz0 : P z = 0 := Submodule.disjoint_def.mp hc.isCompl.disjoint (P z)
        (Submodule.range_projectionL hc ▸ ⟨z, rfl⟩)
        (eq_neg_of_add_eq_zero_left h0 ▸ N.neg_mem hAn)
      rw [hPz0, zero_add] at h0
      have hn0 : (1 - P) z = 0 := Submodule.disjoint_def.mp (ha1.disjoint_ker_pow_range_pow 1) _
        (by simpa [pow_one] using (h0 : (1 - P) z ∈ LinearMap.ker (A : Module.End ℂ H))) (h1P z)
      have hz : P z + (1 - P) z = z := by simp
      rw [hPz0, hn0, add_zero] at hz; exact sub_eq_zero.mp hz.symm
    · obtain ⟨u₀, hu₀⟩ : (1 - P) w ∈ LinearMap.range ((A : Module.End ℂ H) ^ 2) := hd1 ▸ h1P w
      let v : H := ((A : Module.End ℂ H) ^ 1) u₀
      have hAv : A v = (1 - P) w := by
        rw [← hu₀, pow_succ', _root_.mul_apply_eq_comp]; rfl
      have hPv : P v = 0 := LinearMap.mem_ker.mp (hPN.symm ▸ (⟨u₀, rfl⟩ : v ∈ N))
      have hPPw : P (P w) = P w := DFunLike.congr_fun hP w
      refine ⟨P w + v, ?_⟩
      rw [_root_.map_add, _root_.add_apply, _root_.add_apply,
        _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
        show (1 - P) (P w) = 0 by simp [_root_.sub_apply, hPPw], _root_.map_zero, zero_add,
        hPPw, show (1 - P) v = v by simp [_root_.sub_apply, hPv], hAv, hPv, add_zero]
      simp
  have hopen : IsOpen {μ : ℂ | IsUnit ((A + P) - μ • (1 - P))} :=
    Units.isOpen.preimage (by fun_prop)
  intro hacc
  obtain ⟨μ, ⟨hne, hμ_spec⟩, hμ_unit⟩ := ((accPt_iff_frequently.mp hacc).and_eventually
    (hopen.mem_nhds (by simpa using hU : (0 : ℂ) ∈ _))).exists
  have hQ_inv (a b : ℂ) : ((1 - P) - a • P) * ((1 - P) - b • P) = (1 - P) + (a * b) • P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP]; module
  have hQ : IsUnit ((1 - P) - μ • P) := ⟨⟨(1 - P) - μ • P, (1 - P) - μ⁻¹ • P,
    by rw [hQ_inv, mul_inv_cancel₀ hne, one_smul, sub_add_cancel],
    by rw [hQ_inv, inv_mul_cancel₀ hne, one_smul, sub_add_cancel]⟩, rfl⟩
  have hfact : ((A + P) - μ • (1 - P)) * ((1 - P) - μ • P) = A - μ • 1 := by
    simp only [sub_mul, mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, hP, hAP, smul_sub]; module
  have hneg : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact (hfact ▸ hμ_unit.mul hQ).neg
  exact (_root_.spectrum.mem_iff.mp hμ_spec) hneg

private lemma isStarNormal_sub_smul {R : H →L[ℂ] H} (hR : IsStarNormal R) (w : ℂ) :
    IsStarNormal (R - w • 1) :=
  Commute.isStarNormal_sub (by simpa using (Commute.one_right R).smul_right (star w))

omit [CompleteSpace H] in
private lemma accPt_zero_spectrum_sub_smul_iff (R : H →L[ℂ] H) (w : ℂ) :
    AccPt (0 : ℂ) (𝓟 (_root_.spectrum ℂ (R - w • 1))) ↔ AccPt w (𝓟 (_root_.spectrum ℂ R)) := by
  have hmem (z : ℂ) :
      z ∈ _root_.spectrum ℂ (R - w • 1) ↔ z + w ∈ _root_.spectrum ℂ R := by
    simp only [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, add_smul]
    rw [show (z • (1 : H →L[ℂ] H) + w • 1) - R = z • 1 - (R - w • 1) by abel]
  rw [← not_iff_not, accPt_iff_frequently, not_frequently, accPt_iff_frequently, not_frequently,
    Metric.eventually_nhds_iff_ball, Metric.eventually_nhds_iff_ball]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun y hy ⟨hne, hy_spec⟩ ↦ h (y - w) ?_ ⟨sub_ne_zero.mpr hne, ?_⟩⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hy
    · exact (hmem (y - w)).mpr (by simpa only [sub_add_cancel] using hy_spec)
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun z hz ⟨hne, hz_spec⟩ ↦ h (z + w) ?_ ⟨?_, (hmem z).mp hz_spec⟩⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hz
    · intro heq; exact hne (add_left_injective w (by simpa using heq))

private lemma mem_spectrum_diff_essentialSpectrum_iff_of_isStarNormal {R : H →L[ℂ] H}
    (hR : IsStarNormal R) {w : ℂ} :
    w ∈ _root_.spectrum ℂ R \ ContinuousLinearMap.essentialSpectrum ℂ R ↔
      w ∈ _root_.spectrum ℂ R ∧ ¬ AccPt w (𝓟 (_root_.spectrum ℂ R)) ∧
        FiniteDimensional ℂ (R - w • 1).ker := by
  constructor
  · rintro ⟨hw_spec, hw_not_ess⟩
    rw [ContinuousLinearMap.mem_essentialSpectrum_iff, not_not] at hw_not_ess
    have hN := isStarNormal_sub_smul hR w
    exact ⟨hw_spec, (accPt_zero_spectrum_sub_smul_iff R w).not.mp
      (not_accPt_spectrum_zero_of_isFredholm_isStarNormal hN hw_not_ess),
      hw_not_ess.finite_ker⟩
  · rintro ⟨hw_spec, hiso, hfin⟩
    refine ⟨hw_spec, ?_⟩
    rw [ContinuousLinearMap.mem_essentialSpectrum_iff, not_not]
    have _ : IsStarNormal (R - w • 1) := isStarNormal_sub_smul hR w
    exact isFredholm_of_isolated_spectrum_isStarNormal
      ((accPt_zero_spectrum_sub_smul_iff R w).not.mpr hiso) hfin

private lemma nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum_of_isStarNormal
    {R : H →L[ℂ] H} (hR : IsStarNormal R) {w : ℂ}
    (hw : w ∈ _root_.spectrum ℂ R \ ContinuousLinearMap.essentialSpectrum ℂ R) :
    Nontrivial (R - w • 1).ker := by
  obtain ⟨hw_spec, hw_not_ess⟩ := hw
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, not_not] at hw_not_ess
  rw [Submodule.nontrivial_iff_ne_bot]; intro hbot
  have hN := isStarNormal_sub_smul hR w
  obtain ⟨e, he⟩ := hw_not_ess.isInvertible_of_injective_of_index_eq_zero
    (LinearMap.ker_eq_bot.mp hbot)
    (ContinuousLinearMap.index_eq_zero_of_ker_adjoint_eq hw_not_ess
      (ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker hN))
  have hunit : IsUnit (R - w • 1) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr (he ▸ e.bijective)
  exact (_root_.spectrum.mem_iff.mp hw_spec)
    (by rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact hunit.neg)

private def kerSmulSubEquivKerResolventSub {T : H →ₗ.[ℂ] H} {z μ : ℂ}
    (hz : z ∈ T.continuousResolventSet) (hne : μ ≠ z) :
    LinearMap.ker (T.smulSub μ) ≃ₗ[ℂ] (T.resolvent z - (z - μ)⁻¹ • (1 : H →L[ℂ] H)).ker :=
  let w := (z - μ)⁻¹
  have hzw : z - μ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hw0 : w ≠ 0 := inv_ne_zero hzw
  { toFun := fun x ↦ ⟨(x.val : H), by
      have hTx : T x.val = μ • (x.val : H) := by
        have hx := LinearMap.mem_ker.mp x.property
        rw [smulSub_apply, sub_eq_zero] at hx
        exact hx.symm
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, _root_.sub_apply,
        _root_.smul_apply, one_apply_eq_self,
        resolvent_apply_of_apply_eq_smul hz x.val hTx, sub_self]⟩
    invFun := fun y ↦
      have hy : T.resolvent z y.val = w • y.val := by
        have hyk := LinearMap.mem_ker.mp y.property
        change (T.resolvent z - w • (1 : H →L[ℂ] H)) y.val = 0 at hyk
        rwa [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at hyk
      have hy_inv : T.resolvent z (w⁻¹ • (y : H)) = (y : H) := by
        rw [_root_.map_smul, hy, smul_smul, inv_mul_cancel₀ hw0, one_smul]
      have hy_dom : (y : H) ∈ T.domain := by
        rw [← hy_inv]
        exact resolvent_mem_domain hz _
      ⟨⟨y.val, hy_dom⟩, by
        rw [LinearMap.mem_ker, smulSub_apply]
        have heq : (⟨y.val, hy_dom⟩ : T.domain) =
            ⟨T.resolvent z (w⁻¹ • (y : H)), resolvent_mem_domain hz _⟩ :=
          Subtype.ext hy_inv.symm
        have hTy : T ⟨y.val, hy_dom⟩ = z • (y : H) - w⁻¹ • (y : H) := by
          rw [heq]
          exact (apply_resolvent hz (w⁻¹ • (y : H))).trans (by rw [hy_inv])
        rw [hTy, inv_inv]
        module⟩
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma not_accPt_iff_exists_ball_inter_eq {a : ℂ} {S : Set ℂ} (ha : a ∈ S) :
    ¬ AccPt a (𝓟 S) ↔ ∃ r > 0, Metric.ball a r ∩ S = {a} := by
  rw [accPt_iff_frequently, not_frequently, Metric.eventually_nhds_iff_ball]
  constructor
  · rintro ⟨r, hr, hgap⟩
    refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨Metric.mem_ball_self hr, ha⟩, ?_⟩⟩
    rintro y ⟨hy_ball, hy_S⟩
    by_contra hne
    exact hgap y hy_ball ⟨hne, hy_S⟩
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, hr, fun y hy_ball ⟨hne, hy_S⟩ ↦ ?_⟩
    exact hne (Set.mem_singleton_iff.mp (huniq ▸ ⟨hy_ball, hy_S⟩))

omit [CompleteSpace H] in
private lemma isolated_spectrum_iff_not_accPt_resolvent {T : H →ₗ.[ℂ] H} {z μ : ℂ}
    (hz : z ∈ T.continuousResolventSet) (hμ : μ ∈ T.spectrum) :
    (∃ r > 0, Metric.ball μ r ∩ T.spectrum = {μ}) ↔
      ¬ AccPt (z - μ)⁻¹ (𝓟 (_root_.spectrum ℂ (T.resolvent z))) := by
  have hne : μ ≠ z := fun h ↦ (T.mem_spectrum_iff μ).mp hμ (h ▸ hz)
  have hzw : z - μ ≠ 0 := sub_ne_zero.mpr hne.symm
  let w := (z - μ)⁻¹
  have hw0 : w ≠ 0 := inv_ne_zero hzw
  have hw_spec : w ∈ _root_.spectrum ℂ (T.resolvent z) := by
    have hmap := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hw0).not
    rw [inv_inv, sub_sub_cancel, ← T.mem_spectrum_iff] at hmap
    exact not_not.mp (hmap.mpr hμ)
  rw [not_accPt_iff_exists_ball_inter_eq hw_spec]
  let f : ℂ → ℂ := fun ζ ↦ (z - ζ)⁻¹
  let g : ℂ → ℂ := fun ν ↦ z - ν⁻¹
  have hf_cont : ContinuousAt f μ := (continuousAt_const.sub continuousAt_id).inv₀ hzw
  have hg_cont : ContinuousAt g w := continuousAt_const.sub (continuousAt_inv₀ hw0)
  constructor
  · rintro ⟨r, hr, hball⟩
    obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.continuousAt_iff.mp hg_cont r hr
    refine ⟨min ρ₀ ‖w‖, lt_min hρ₀ (norm_pos_iff.mpr hw0),
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨Metric.mem_ball_self (lt_min hρ₀ (norm_pos_iff.mpr hw0)), hw_spec⟩, ?_⟩⟩
    rintro ν ⟨hν_ball, hν_spec⟩
    have hν0 : ν ≠ 0 := fun h0 ↦ by
      have hlt : dist ν w < ‖w‖ := (Metric.mem_ball.mp hν_ball).trans_le (min_le_right _ _)
      rw [h0, dist_zero_left] at hlt
      exact lt_irrefl _ hlt
    have hgν_mem : g ν ∈ Metric.ball μ r := by
      have hlt : dist ν w < ρ₀ := (Metric.mem_ball.mp hν_ball).trans_le (min_le_left _ _)
      simpa only [g, w, inv_inv, sub_sub_cancel, Metric.mem_ball] using hρ₀_ball hlt
    have hgν_spec : g ν ∈ T.spectrum := by
      rw [T.mem_spectrum_iff]
      exact (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hν0).not.mp
        (not_not.mpr hν_spec)
    have hgν_eq : g ν = μ := Set.mem_singleton_iff.mp (hball ▸ ⟨hgν_mem, hgν_spec⟩)
    have hinv : ν⁻¹ = z - μ := by
      have := congrArg (z - ·) hgν_eq
      simpa only [g, sub_sub_cancel] using this
    exact inv_eq_iff_eq_inv.mp hinv
  · rintro ⟨ρ, hρ, hball⟩
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.continuousAt_iff.mp hf_cont ρ hρ
    refine ⟨min r₀ ‖z - μ‖, lt_min hr₀ (norm_pos_iff.mpr hzw),
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨Metric.mem_ball_self (lt_min hr₀ (norm_pos_iff.mpr hzw)), hμ⟩, ?_⟩⟩
    rintro ζ ⟨hζ_ball, hζ_spec⟩
    have hζ_ne : ζ ≠ z := fun h0 ↦ (T.mem_spectrum_iff ζ).mp hζ_spec (h0 ▸ hz)
    have hfζ0 : f ζ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hζ_ne.symm)
    have hfζ_mem : f ζ ∈ Metric.ball w ρ := by
      have hlt : dist ζ μ < r₀ := (Metric.mem_ball.mp hζ_ball).trans_le (min_le_left _ _)
      simpa only [f, w, Metric.mem_ball] using hr₀_ball hlt
    have hfζ_spec : f ζ ∈ _root_.spectrum ℂ (T.resolvent z) := by
      by_contra hnot
      have hres := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hfζ0).mp hnot
      simp only [f, inv_inv, sub_sub_cancel] at hres
      exact (T.mem_spectrum_iff ζ).mp hζ_spec hres
    have hfζ_eq : f ζ = w := Set.mem_singleton_iff.mp (hball ▸ ⟨hfζ_mem, hfζ_spec⟩)
    exact sub_right_inj.mp (inv_injective hfζ_eq)

/-- **Resolvent spectral mapping for the non-discrete spectrum**: for a self-adjoint operator `T`
and any resolvent point `z ∈ T.continuousResolventSet`, `μ ∈ T.nonDiscreteSpectrum` if and only if
`μ ≠ z` and `(z - μ)⁻¹ ∈ ContinuousLinearMap.essentialSpectrum ℂ (T.resolvent z)`. -/
theorem _root_.IsSelfAdjoint.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ T.continuousResolventSet) (μ : ℂ) :
    μ ∈ T.nonDiscreteSpectrum ↔
      μ ≠ z ∧ (z - μ)⁻¹ ∈ ContinuousLinearMap.essentialSpectrum ℂ (T.resolvent z) := by
  by_cases hμ : μ ∈ T.spectrum
  · have hne : μ ≠ z := fun h ↦ (T.mem_spectrum_iff μ).mp hμ (h ▸ hz)
    have hzw : z - μ ≠ 0 := sub_ne_zero.mpr hne.symm
    let w := (z - μ)⁻¹
    have hw0 : w ≠ 0 := inv_ne_zero hzw
    have hw_spec : w ∈ _root_.spectrum ℂ (T.resolvent z) := by
      have hmap := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hw0).not
      rw [inv_inv, sub_sub_cancel, ← T.mem_spectrum_iff] at hmap
      exact not_not.mp (hmap.mpr hμ)
    have hnorm := hT.isStarNormal_resolvent hz
    have hdisc : μ ∈ T.discreteSpectrum ↔
        w ∈ _root_.spectrum ℂ (T.resolvent z) \
          ContinuousLinearMap.essentialSpectrum ℂ (T.resolvent z) := by
      rw [mem_spectrum_diff_essentialSpectrum_iff_of_isStarNormal hnorm, mem_discreteSpectrum_iff]
      have hker := kerSmulSubEquivKerResolventSub hz hne
      have hpt : μ ∈ T.pointSpectrum ↔ Nontrivial (T.resolvent z - w • 1).ker := by
        rw [mem_pointSpectrum_iff_exists]
        constructor
        · rintro ⟨x, hx0, hTx⟩
          refine nontrivial_iff.mpr ⟨⟨(x : H), ?_⟩, 0, fun h0 ↦ hx0 (congrArg Subtype.val h0)⟩
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, _root_.sub_apply,
            _root_.smul_apply, one_apply_eq_self,
            resolvent_apply_of_apply_eq_smul hz x hTx, sub_self]
        · intro hnt
          obtain ⟨y₁, y₂, hne12⟩ := nontrivial_iff.mp hnt
          have hne_sub : hker.symm y₁ ≠ hker.symm y₂ := fun heq ↦ hne12 (hker.symm.injective heq)
          obtain ⟨⟨x, hx⟩, hx0⟩ : ∃ x : LinearMap.ker (T.smulSub μ), x ≠ 0 := by
            by_cases h1 : hker.symm y₁ = 0
            · exact ⟨hker.symm y₂, fun h2 ↦ hne_sub (h1.trans h2.symm)⟩
            · exact ⟨hker.symm y₁, h1⟩
          refine ⟨x, fun h0 ↦ hx0 (Subtype.ext (Subtype.ext h0)), ?_⟩
          have hx' := LinearMap.mem_ker.mp hx
          rw [smulSub_apply, sub_eq_zero] at hx'
          exact hx'.symm
      constructor
      · rintro ⟨_, hiso, _, _⟩
        exact ⟨hw_spec, (isolated_spectrum_iff_not_accPt_resolvent hz hμ).mp hiso,
          hker.finiteDimensional⟩
      · intro hw_diff
        have hnt := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum_of_isStarNormal hnorm
          ((mem_spectrum_diff_essentialSpectrum_iff_of_isStarNormal hnorm).mpr hw_diff)
        have : FiniteDimensional ℂ (T.resolvent z - w • 1).ker := hw_diff.2.2
        exact ⟨hμ, (isolated_spectrum_iff_not_accPt_resolvent hz hμ).mpr hw_diff.2.1,
          hpt.mpr hnt, hker.symm.finiteDimensional⟩
    rw [mem_nonDiscreteSpectrum_iff]
    constructor
    · intro ⟨_, hndisc⟩
      refine ⟨hne, ?_⟩
      by_contra hness
      exact hndisc (hdisc.mpr ⟨hw_spec, hness⟩)
    · rintro ⟨_, hess⟩
      exact ⟨hμ, fun hd ↦ (hdisc.mp hd).2 hess⟩
  · constructor
    · intro hess
      exact absurd hess.1 hμ
    · rintro ⟨hne, hess⟩
      have hw0 : (z - μ)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne.symm)
      have hres : μ ∈ T.continuousResolventSet := not_not.mp ((T.mem_spectrum_iff μ).not.mp hμ)
      have hnot : (z - μ)⁻¹ ∉ _root_.spectrum ℂ (T.resolvent z) := by
        rw [TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz hw0, inv_inv, sub_sub_cancel]
        exact hres
      exact absurd (ContinuousLinearMap.essentialSpectrum_subset_spectrum _ hess) hnot

/-- **Resolvent spectral mapping for the non-discrete spectrum (`subInv` form)**: for a
self-adjoint operator `T` and any `z ∈ T.continuousResolventSet`, `μ ∈ T.nonDiscreteSpectrum` if
and only if `μ ≠ z` and `(μ - z)⁻¹ ∈ ContinuousLinearMap.essentialSpectrum ℂ (T.subInv z)`. -/
theorem _root_.IsSelfAdjoint.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_subInv
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z ∈ T.continuousResolventSet) (μ : ℂ) :
    μ ∈ T.nonDiscreteSpectrum ↔
      μ ≠ z ∧ (μ - z)⁻¹ ∈ ContinuousLinearMap.essentialSpectrum ℂ (T.subInv z) := by
  rw [hT.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent hz]
  refine and_congr_right fun _ ↦ ?_
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_iff_not, subInv_eq_neg_resolvent hz, ← neg_sub z μ, inv_neg,
    show -T.resolvent z - (-(z - μ)⁻¹) • (1 : H →L[ℂ] H) =
      -(T.resolvent z - (z - μ)⁻¹ • (1 : H →L[ℂ] H)) by rw [_root_.neg_smul]; abel]
  exact ⟨fun h ↦ h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩

/-- The non-discrete spectrum of a self-adjoint operator is closed in `ℂ`. -/
theorem _root_.IsSelfAdjoint.isClosed_nonDiscreteSpectrum {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    _root_.IsClosed T.nonDiscreteSpectrum := by
  have heq : T.nonDiscreteSpectrum =
      {μ : ℂ | μ.im = 0} ∩
        (fun μ : ℂ ↦ (Complex.I - μ)⁻¹) ⁻¹'
          ContinuousLinearMap.essentialSpectrum ℂ (T.resolvent Complex.I) := by
    ext μ
    constructor
    · intro hμ
      have him : μ.im = 0 :=
        hT.spectrum_subset_im_eq_zero (nonDiscreteSpectrum_subset_spectrum T hμ)
      exact ⟨him, ((hT.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent
        hT.I_mem_continuousResolventSet μ).mp hμ).2⟩
    · rintro ⟨him, hmem⟩
      have hne : μ ≠ Complex.I := fun h ↦ by
        have him' : μ.im = 0 := Set.mem_ofPred_eq.mp him
        rw [h, Complex.I_im] at him'
        norm_num at him'
      exact (hT.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent
        hT.I_mem_continuousResolventSet μ).mpr ⟨hne, hmem⟩
  rw [heq]
  have hreal : _root_.IsClosed {μ : ℂ | μ.im = 0} :=
    isClosed_eq Complex.continuous_im continuous_const
  have hcont : ContinuousOn (fun μ : ℂ ↦ (Complex.I - μ)⁻¹) {μ : ℂ | μ.im = 0} := fun μ him ↦ by
    have hnz : Complex.I - μ ≠ 0 := fun h ↦ by
      have him' := congrArg Complex.im h
      simp [Set.mem_ofPred_eq.mp him] at him'
    exact ((continuousAt_const.sub continuousAt_id).inv₀ hnz).continuousWithinAt
  exact hcont.preimage_isClosed_of_isClosed hreal (ContinuousLinearMap.isClosed_essentialSpectrum _)

/-- **Weyl's Essential Spectrum Theorem (`subInv` form)**: if `T₁` and `T₂` are self-adjoint
operators sharing a resolvent point `z` at which `T₁.subInv z - T₂.subInv z` is compact, then
`T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum`. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.continuousResolventSet) (hz₂ : z ∈ T₂.continuousResolventSet)
    (hK : IsCompactOperator (T₁.subInv z - T₂.subInv z)) :
    T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum := by
  have heq : T₁.subInv z = T₂.subInv z + (T₁.subInv z - T₂.subInv z) := by abel
  have hess : ContinuousLinearMap.essentialSpectrum ℂ (T₁.subInv z) =
      ContinuousLinearMap.essentialSpectrum ℂ (T₂.subInv z) := by
    rw [heq]
    exact ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator (T₂.subInv z) hK
  ext μ
  rw [hT₁.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_subInv hz₁,
    hT₂.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_subInv hz₂, hess]

/-- **Weyl's Essential Spectrum Theorem (`resolvent` form)**: if `T₁` and `T₂` are self-adjoint
operators sharing a resolvent point `z` at which `T₁.resolvent z - T₂.resolvent z` is compact, then
`T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum`. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.continuousResolventSet) (hz₂ : z ∈ T₂.continuousResolventSet)
    (hK : IsCompactOperator (T₁.resolvent z - T₂.resolvent z)) :
    T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum := by
  refine hT₁.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub hT₂ hz₁ hz₂ ?_
  rw [subInv_eq_neg_resolvent hz₁, subInv_eq_neg_resolvent hz₂,
    show -T₁.resolvent z - -T₂.resolvent z = -(T₁.resolvent z - T₂.resolvent z) by abel]
  simpa only [FunLike.coe_neg] using hK.neg

/-- Every point of the Weyl spectrum of a self-adjoint operator belongs to its non-discrete
essential spectrum. -/
theorem _root_.IsSelfAdjoint.weylSpectrum_subset_nonDiscreteSpectrum {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) : T.weylSpectrum ⊆ T.nonDiscreteSpectrum := by
  rintro μ ⟨u, hu_ortho, hu_lim⟩
  have hμ_spec : μ ∈ T.spectrum := T.weylSpectrum_subset_spectrum ⟨u, hu_ortho, hu_lim⟩
  by_contra hnot
  have hne : μ ≠ Complex.I :=
    fun h ↦ (T.mem_spectrum_iff μ).mp hμ_spec (h ▸ hT.I_mem_continuousResolventSet)
  let R := T.resolvent Complex.I
  let w := (Complex.I - μ)⁻¹
  have hw_not_ess : w ∉ ContinuousLinearMap.essentialSpectrum ℂ R := by
    intro hess
    exact hnot ((hT.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent
      hT.I_mem_continuousResolventSet μ).mpr ⟨hne, hess⟩)
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, not_not] at hw_not_ess
  have hN := isStarNormal_sub_smul (hT.isStarNormal_resolvent hT.I_mem_continuousResolventSet) w
  have hw_weyl : (R - w • (1 : H →L[ℂ] H)).IsWeyl :=
    ContinuousLinearMap.isWeyl_iff.mpr ⟨hw_not_ess,
      ContinuousLinearMap.index_eq_zero_of_ker_adjoint_eq hw_not_ess
        (ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker hN)⟩
  obtain ⟨U, F, hU, hF_fin, hUF⟩ :=
    ((ContinuousLinearMap.isWeyl_tfae (R - w • (1 : H →L[ℂ] H))).out 1 2).mp hw_weyl
  have hR_lim : Tendsto (fun n ↦ ‖(R - w • (1 : H →L[ℂ] H)) (u n : H)‖) atTop (nhds 0) := by
    have hnorm : ∀ n, ‖(R - w • (1 : H →L[ℂ] H)) (u n : H)‖ ≤
        ‖w‖ * ‖R‖ * ‖T (u n) - μ • (u n : H)‖ := fun n ↦ by
      have hid : (Complex.I - μ) • ((R - w • (1 : H →L[ℂ] H)) (u n : H)) =
          R (T (u n) - μ • (u n : H)) := by
        have h1 : R (Complex.I • (u n : H) - T (u n)) = (u n : H) :=
          resolvent_smul_sub_apply hT.I_mem_continuousResolventSet (u n)
        have h2 : T (u n) - μ • (u n : H) =
            (Complex.I - μ) • (u n : H) - (Complex.I • (u n : H) - T (u n)) := by
          rw [sub_smul]; abel
        rw [h2, _root_.map_sub, _root_.map_smul, h1, _root_.sub_apply,
          _root_.smul_apply, one_apply_eq_self, smul_sub, smul_smul,
          mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm), one_smul]
      have hdiv : (R - w • (1 : H →L[ℂ] H)) (u n : H) = w • R (T (u n) - μ • (u n : H)) := by
        rw [← hid, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_smul]
      rw [hdiv, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg w)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
    simpa only [mul_zero] using hu_lim.const_mul (‖w‖ * ‖R‖)
  have _ : FiniteDimensional ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) :=
    Module.Finite.iff_fg.mpr hF_fin
  let seq : ℕ → LinearMap.range (F : H →ₗ[ℂ] H) := fun n ↦ ⟨F (u n : H), ⟨(u n : H), rfl⟩⟩
  have hF_bdd : ∃ C, ∀ n : ℕ, ‖seq n‖ ≤ C :=
    ⟨‖F‖, fun n ↦ by
      change ‖F (u n : H)‖ ≤ ‖F‖
      simpa only [hu_ortho.norm_eq_one n, mul_one] using F.le_opNorm (u n : H)⟩
  obtain ⟨y₀, -, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded (s := Set.range seq) (Metric.isBounded_iff_subset_ball 0 |>.mpr <| by
      obtain ⟨C, hC⟩ := hF_bdd
      exact ⟨C + 1, fun x ⟨n, hn⟩ ↦ by
        rw [← hn, Metric.mem_ball, dist_zero_right]
        exact (hC n).trans_lt (lt_add_one C)⟩) (x := seq) (fun n ↦ Set.mem_range_self n)
  have hF_lim : Tendsto (fun n ↦ F (u (φ n) : H)) atTop (nhds (y₀ : H)) :=
    (continuous_subtypeVal.tendsto y₀).comp hφ_lim
  have hR_sub_lim : Tendsto (fun n ↦ (R - w • (1 : H →L[ℂ] H)) (u (φ n) : H)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hR_lim.comp hφ_mono.tendsto_atTop)
  have hU_lim : Tendsto (fun n ↦ U (u (φ n) : H)) atTop (nhds (-(y₀ : H))) := by
    have heq : (fun n ↦ U (u (φ n) : H)) =
        fun n ↦ (R - w • (1 : H →L[ℂ] H)) (u (φ n) : H) - F (u (φ n) : H) := by
      funext n
      have hpt := DFunLike.congr_fun hUF (u (φ n) : H)
      rw [_root_.add_apply] at hpt
      exact eq_sub_of_add_eq hpt.symm
    rw [heq]
    simpa only [zero_sub] using hR_sub_lim.sub hF_lim
  obtain ⟨u₀, hu₀⟩ := hU
  have hinv_cont : Continuous (u₀.inv : H →L[ℂ] H) := u₀.inv.continuous
  have hu_lim' : Tendsto (fun n ↦ (u (φ n) : H)) atTop (nhds (u₀.inv (-(y₀ : H)))) := by
    have heq : (fun n ↦ (u (φ n) : H)) = fun n ↦ u₀.inv (U (u (φ n) : H)) := by
      funext n
      rw [← hu₀, ← _root_.mul_apply_eq_comp, u₀.inv_val, one_apply_eq_self]
    rw [heq]
    exact (hinv_cont.tendsto _).comp hU_lim
  have hcauchy := hu_lim'.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hdist : dist (u (φ N) : H) (u (φ (N + 1)) : H) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne_idx : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have hsq : ‖(u (φ N) : H) - (u (φ (N + 1)) : H)‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hu_ortho.norm_eq_one (φ N), hu_ortho.norm_eq_one (φ (N + 1)),
      hu_ortho.inner_eq_zero hne_idx, RCLike.zero_re]
    ring
  rw [dist_eq_norm] at hdist
  nlinarith [norm_nonneg ((u (φ N) : H) - (u (φ (N + 1)) : H))]

/-- If a self-adjoint operator `T` is nonnegative and `[0, ∞) ⊆ T.nonDiscreteSpectrum`, then
`T.spectrum = Complex.ofReal '' Set.Ici (0 : ℝ)`. -/
theorem _root_.IsSelfAdjoint.spectrum_eq_ofReal_Ici_of_isNonnegative {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hnn : T.IsNonnegative)
    (hsub : Complex.ofReal '' Set.Ici (0 : ℝ) ⊆ T.nonDiscreteSpectrum) :
    T.spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  refine Subset.antisymm (fun z hz ↦ ?_) (hsub.trans (nonDiscreteSpectrum_subset_spectrum T))
  have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [← hz_eq] at hz ⊢
  exact ⟨z.re, hT.hasLowerBound_imp_bddBelow_realSpectrum hnn z.re hz, rfl⟩

/-- If a self-adjoint operator `T` is nonnegative and `[0, ∞) ⊆ T.nonDiscreteSpectrum`, then
`T.nonDiscreteSpectrum = Complex.ofReal '' Set.Ici (0 : ℝ)`. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_ofReal_Ici_of_isNonnegative {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hnn : T.IsNonnegative)
    (hsub : Complex.ofReal '' Set.Ici (0 : ℝ) ⊆ T.nonDiscreteSpectrum) :
    T.nonDiscreteSpectrum = Complex.ofReal '' Set.Ici (0 : ℝ) :=
  Subset.antisymm
    ((nonDiscreteSpectrum_subset_spectrum T).trans_eq
      (hT.spectrum_eq_ofReal_Ici_of_isNonnegative hnn hsub))
    hsub

/-- If a self-adjoint operator `T` is nonnegative and `[0, ∞) ⊆ T.nonDiscreteSpectrum`, then
`T.discreteSpectrum = ∅`. -/
theorem _root_.IsSelfAdjoint.discreteSpectrum_eq_empty_of_isNonnegative {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hnn : T.IsNonnegative)
    (hsub : Complex.ofReal '' Set.Ici (0 : ℝ) ⊆ T.nonDiscreteSpectrum) :
    T.discreteSpectrum = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  have hz_spec : z ∈ T.spectrum := discreteSpectrum_subset_spectrum T hz
  rw [hT.spectrum_eq_ofReal_Ici_of_isNonnegative hnn hsub] at hz_spec
  exact (disjoint_discreteSpectrum_nonDiscreteSpectrum T).notMem_of_mem_left hz (hsub hz_spec)

end SelfAdjoint

/-! ### Non-vacuity and separation witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- `0` lies in the non-discrete spectrum of `invSuccDiagPMap`. -/
theorem zero_mem_nonDiscreteSpectrum_invSuccDiagPMap :
    (0 : ℂ) ∈ invSuccDiagPMap.nonDiscreteSpectrum :=
  isSelfAdjoint_invSuccDiagPMap.weylSpectrum_subset_nonDiscreteSpectrum
    zero_mem_weylSpectrum_invSuccDiagPMap

/-- `0` does not lie in the discrete spectrum of `invSuccDiagPMap`. -/
theorem zero_notMem_discreteSpectrum_invSuccDiagPMap :
    (0 : ℂ) ∉ invSuccDiagPMap.discreteSpectrum := fun h ↦
  zero_notMem_pointSpectrum_invSuccDiagPMap (discreteSpectrum_subset_pointSpectrum _ h)

/-- `1` lies in the discrete spectrum of `invSuccDiagPMap` (isolated simple eigenvalue at
`n = 0`). -/
theorem one_mem_discreteSpectrum_invSuccDiagPMap :
    (1 : ℂ) ∈ invSuccDiagPMap.discreteSpectrum := by
  have h1_spec : (1 : ℂ) ∈ invSuccDiagPMap.spectrum :=
    pointSpectrum_subset_spectrum one_mem_pointSpectrum_invSuccDiagPMap
  refine ⟨h1_spec, ⟨1 / 2, by norm_num, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨Metric.mem_ball_self (by norm_num), h1_spec⟩, ?_⟩⟩,
    one_mem_pointSpectrum_invSuccDiagPMap, ?_⟩
  · rintro z ⟨hz_ball, hz_spec⟩
    by_contra hne
    by_cases him : z.im ≠ 0
    · exact (invSuccDiagPMap.mem_spectrum_iff z).mp hz_spec
        (isSelfAdjoint_invSuccDiagPMap.mem_continuousResolventSet_of_im_ne_zero him)
    · rw [not_not] at him
      have hz_re_gt : (1 / 2 : ℝ) < z.re := by
        have hlt : |z.re - 1| < 1 / 2 := by
          have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
            simpa using Complex.abs_re_le_norm (z - 1)
          exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball)
        linarith [(abs_lt.mp hlt).1]
      let c : ℝ := min ‖z - 1‖ (z.re - 1 / 2)
      have hc : 0 < c := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by linarith)
      refine (invSuccDiagPMap.mem_spectrum_iff z).mp hz_spec
        (isSelfAdjoint_invSuccDiagPMap.mem_continuousResolventSet_of_norm_le hc fun x ↦ ?_)
      rw [invSuccDiagPMap_apply]
      set v : lp (fun _ : ℕ ↦ ℂ) 2 := (x : lp (fun _ : ℕ ↦ ℂ) 2)
      have hle_lp : ‖(c : ℂ) • v‖ ≤ ‖z • v - invSuccDiagCLM v‖ := by
        refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i ↦ ?_
        have hval : (z • v - invSuccDiagCLM v) i =
            (z - (1 / ((i : ℂ) + 1) : ℂ)) * v i := by
          change z * v i - (1 / ((i : ℂ) + 1) : ℂ) * v i = _; rw [sub_mul]
        have hge : c ≤ ‖z - (1 / ((i : ℂ) + 1) : ℂ)‖ := by
          rcases i with _ | k
          · simp only [Nat.cast_zero, zero_add, div_one, c]
            exact min_le_left _ _
          · have hcast : z - (1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) =
                ((z.re - (((k : ℝ) + 2)⁻¹ : ℝ) : ℝ) : ℂ) := by
              apply Complex.ext
              · simp [one_div]; ring_nf
              · simp [him]
            have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
              one_div (2 : ℝ) ▸ inv_anti₀ (by norm_num) hk2
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            exact (min_le_right _ _).trans (by linarith)
        have hmul : ‖((c : ℂ) • v) i‖ = c * ‖v i‖ := by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hc]
        rw [hmul, hval, norm_mul]
        exact mul_le_mul_of_nonneg_right hge (norm_nonneg _)
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] using hle_lp
  · let φ : LinearMap.ker (invSuccDiagPMap.smulSub 1) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ (x.val : lp (fun _ : ℕ ↦ ℂ) 2) 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hv : ∀ v : LinearMap.ker (invSuccDiagPMap.smulSub 1),
          φ v = 0 → v = 0 := fun v hv0 ↦ by
        refine Subtype.ext (Subtype.ext (lp.ext (funext fun i ↦ ?_)))
        rcases i with _ | k
        · exact hv0
        · have hv_ker := LinearMap.mem_ker.mp v.property
          rw [smulSub_apply, one_smul, invSuccDiagPMap_apply, sub_eq_zero] at hv_ker
          have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (k + 1)) hv_ker
          rw [invSuccDiagCLM_apply_apply] at hk
          have hne1 : (1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) ≠ 1 := by
            intro heq
            rw [one_div, inv_eq_one] at heq
            have hre := congrArg Complex.re heq
            simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Nat.cast_add,
              Nat.cast_one] at hre
            linarith [Nat.cast_nonneg (α := ℝ) k]
          by_contra hnz
          exact hne1 (mul_right_cancel₀ hnz (by simpa using hk.symm))
      exact sub_eq_zero.mp (hv (x - y) (sub_eq_zero.mpr hxy))
    exact Module.Finite.of_injective φ hφ_inj

/-- `1` does not lie in the non-discrete spectrum of `invSuccDiagPMap`. -/
theorem one_notMem_nonDiscreteSpectrum_invSuccDiagPMap :
    (1 : ℂ) ∉ invSuccDiagPMap.nonDiscreteSpectrum := fun h ↦
  h.2 one_mem_discreteSpectrum_invSuccDiagPMap

end Witnesses

end LinearPMap

end
