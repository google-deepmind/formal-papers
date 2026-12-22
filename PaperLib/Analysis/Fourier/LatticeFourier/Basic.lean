/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Algebra.Module.ZLattice.Covolume

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fourier Analysis on Fundamental Domains of Lattices

Let `E` be a finite-dimensional real inner product space, `L : Submodule ℤ E` a full lattice
(`[DiscreteTopology L] [IsZLattice ℝ L]`), and `Ω : Set E` an additive fundamental domain for `L`
(`MeasureTheory.IsAddFundamentalDomain L Ω volume`). This file develops the `L^p` and `L²` Fourier
analysis of functions on `Ω` equipped with its normalized probability measure
`fundamentalDomainMeasure Ω = (volume Ω)⁻¹ • volume.restrict Ω`.

For each `f : E → ℂ`, we construct an everywhere `L`-periodic extension `periodicExtend L Ω f`
agreeing with `f` almost everywhere on `Ω`, together with the periodic translation
`periodicTranslate L Ω h f x = periodicExtend L Ω f (x + h)` and periodic difference
`periodicDiff L Ω h f x = periodicTranslate L Ω h f x - f x`. Because `periodicExtend` is strictly
`L`-periodic and `h +ᵥ Ω` is again a fundamental domain of `L`, periodic translation preserves
integrals and every `eLpNorm` on `Ω`.

The Fourier coefficients `fourierCoeffFD L Ω f κ` indexed by the dual lattice `κ ∈ L^∨` satisfy
exact translation and difference modulation formulas, form the coordinates of an orthonormal
Hilbert basis `latticeFourierBasis L hΩ` of `L²(Ω)` obtained by transferring
`UnitAddTorus.mFourierBasis` along a `ℤ`-basis of `L`, and satisfy Parseval/Plancherel identities.
Every bounded symbol `σ : L^∨ → ℂ` induces a bounded `L²(Ω)` Fourier multiplier
`fourierMultiplierFD L hΩ σ hσ`.

## Main definitions

* `PaperLib.MeasureTheory.periodicExtend`, `PaperLib.MeasureTheory.periodicTranslate`,
  `PaperLib.MeasureTheory.periodicDiff`: strictly `L`-periodic extension, periodic translation, and
  periodic difference on `Ω`.
* `PaperLib.MeasureTheory.latticeChar`: additive character `x ↦ 𝐞(⟪κ, x⟫)` for `κ ∈ L^∨`.
* `PaperLib.MeasureTheory.fundamentalDomainMeasure`: normalized probability measure
  `(volume Ω)⁻¹ • volume.restrict Ω` on a fundamental domain `Ω`.
* `PaperLib.MeasureTheory.fourierCoeffFD`: Fourier coefficient on `Ω` at a dual lattice frequency
  `κ ∈ L^∨`.
* `PaperLib.MeasureTheory.latticeFourierBasis`: orthonormal Hilbert basis of `L²(Ω)` indexed by
  `L^∨`.
* `PaperLib.MeasureTheory.fourierMultiplierFD`: bounded `L²(Ω)` Fourier multiplier with bounded
  symbol `σ : L^∨ → ℂ`.

## Main results

* `PaperLib.MeasureTheory.isProbabilityMeasure_fundamentalDomainMeasure`: probability measure
  instance for any additive fundamental domain of a full lattice.
* `PaperLib.MeasureTheory.eLpNorm_periodicTranslate_eq`,
  `PaperLib.MeasureTheory.integral_periodicTranslate_eq`: measure-preserving `L^p` and integral
  invariance of periodic translation.
* `PaperLib.MeasureTheory.fourierCoeffFD_periodicTranslate`,
  `PaperLib.MeasureTheory.fourierCoeffFD_periodicDiff`: translation and difference modulation
  formulas.
* `PaperLib.MeasureTheory.tsum_norm_fourierCoeffFD_sq_eq`,
  `PaperLib.MeasureTheory.eLpNorm_fourierCoeffFD_two_eq`: Parseval and Plancherel identities on
  `Ω`.
* `PaperLib.MeasureTheory.fourierCoeffFD_fourierMultiplierFD`,
  `PaperLib.MeasureTheory.norm_fourierMultiplierFD_le`: multiplier action and operator norm bound.

## References

* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, DOI `10.1007/978-1-4939-1194-3`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman & Hall/CRC, 2016,
  DOI `10.1201/b19172`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI `10.1002/9781118165621`.
* H. Li and Y. Xu, *Discrete Fourier Analysis on Fundamental Domain and Simplex of A d Lattice in
  d-Variables*, J. Fourier Anal. Appl. (2009), DOI `10.1007/s00041-009-9106-9`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  DOI `10.1007/978-1-4612-0003-1`.
* Arne Hendrickx, *Titchmarsh theorems for Hölder-Lipschitz functions on fundamental domains of
  lattices in $\mathbb{R}^{d}$ with applications to boundedness of Fourier multipliers*,
  arXiv:2512.20158 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise

namespace PaperLib.MeasureTheory

/-! ### Strictly periodic extension, periodic translation, and periodic difference -/

section PeriodicDef

variable {E : Type*} [AddCommGroup E]

/-- Extend `f : E → ℂ` from `Ω` to an everywhere `L`-periodic function on `E` by evaluating `f`
at a chosen representative in `Ω` of the coset `x + L` (and `0` if the coset misses `Ω`). -/
@[expose] def periodicExtend (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (x : E) : ℂ :=
  by
    classical
    exact if h : ∃ y ∈ Ω, (y : E ⧸ L.toAddSubgroup) = (x : E ⧸ L.toAddSubgroup) then
      f h.choose
    else 0

theorem periodicExtend_def (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (x : E) :
    periodicExtend L Ω f x =
      (by
        classical
        exact if h : ∃ y ∈ Ω, (y : E ⧸ L.toAddSubgroup) = (x : E ⧸ L.toAddSubgroup) then
          f h.choose
        else 0) :=
  rfl

/-- `periodicExtend L Ω f` is strictly invariant under translations by elements of `L`. -/
@[simp]
theorem periodicExtend_add_lattice (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (l : L) (x : E) :
    periodicExtend L Ω f (x + (l : E)) = periodicExtend L Ω f x := by
  have hq : ((x + (l : E) : E) : E ⧸ L.toAddSubgroup) = (x : E ⧸ L.toAddSubgroup) := by
    rw [QuotientAddGroup.eq, neg_add_rev, add_assoc, neg_add_cancel, add_zero]
    exact neg_mem l.property
  have hcongr : ∀ q₁ q₂ : E ⧸ L.toAddSubgroup, q₁ = q₂ →
      (by classical exact if h : ∃ y ∈ Ω, (y : E ⧸ L.toAddSubgroup) = q₁ then f h.choose else 0) =
      (by classical exact if h : ∃ y ∈ Ω, (y : E ⧸ L.toAddSubgroup) = q₂ then f h.choose else 0) :=
    fun _ _ h ↦ h ▸ rfl
  exact hcongr _ _ hq

/-- `periodicExtend L Ω f` is strictly invariant under the additive action of `L`. -/
@[simp]
theorem periodicExtend_vadd_lattice (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (l : L) (x : E) :
    periodicExtend L Ω f (l +ᵥ x) = periodicExtend L Ω f x := by
  change periodicExtend L Ω f ((l : E) + x) = periodicExtend L Ω f x
  rw [add_comm, periodicExtend_add_lattice]

/-- Periodic translation of `f` on `Ω` by shift `h : E`, defined via `periodicExtend`. -/
@[expose] def periodicTranslate (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) : E → ℂ :=
  fun x ↦ periodicExtend L Ω f (x + h)

theorem periodicTranslate_def (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) :
    periodicTranslate L Ω h f = fun x ↦ periodicExtend L Ω f (x + h) :=
  rfl

theorem periodicTranslate_apply (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) (x : E) :
    periodicTranslate L Ω h f x = periodicExtend L Ω f (x + h) :=
  rfl

/-- Periodic first difference `periodicTranslate L Ω h f - f`. -/
@[expose] def periodicDiff (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) : E → ℂ :=
  fun x ↦ periodicTranslate L Ω h f x - f x

theorem periodicDiff_def (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) :
    periodicDiff L Ω h f = fun x ↦ periodicTranslate L Ω h f x - f x :=
  rfl

theorem periodicDiff_apply (L : Submodule ℤ E) (Ω : Set E) (h : E) (f : E → ℂ) (x : E) :
    periodicDiff L Ω h f x = periodicTranslate L Ω h f x - f x :=
  rfl

end PeriodicDef

/-! ### Characters and modulus identity -/

section Characters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The additive character `x ↦ 𝐞(⟪κ, x⟫)` associated with a dual lattice vector `κ ∈ L^∨`. -/
@[expose] def latticeChar (L : Submodule ℤ E) (κ : ZLattice.dual L) (x : E) : ℂ :=
  (Real.fourierChar ⟪(κ : E), x⟫_ℝ : ℂ)

theorem latticeChar_def (L : Submodule ℤ E) (κ : ZLattice.dual L) (x : E) :
    latticeChar L κ x = (Real.fourierChar ⟪(κ : E), x⟫_ℝ : ℂ) :=
  rfl

@[simp]
theorem norm_latticeChar (L : Submodule ℤ E) (κ : ZLattice.dual L) (x : E) :
    ‖latticeChar L κ x‖ = 1 :=
  Circle.norm_coe _

/-- The character `latticeChar L κ` is strictly `L`-periodic. -/
@[simp]
theorem latticeChar_add_lattice (L : Submodule ℤ E) (κ : ZLattice.dual L) (l : L) (x : E) :
    latticeChar L κ (x + (l : E)) = latticeChar L κ x := by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp κ.property l l.property
  simp only [latticeChar_def, inner_add_right, hm, Real.fourierChar_apply]
  have harg : (↑(2 * Real.pi * (⟪(κ : E), x⟫_ℝ + (m : ℝ))) * Complex.I : ℂ) =
      ↑(2 * Real.pi * ⟪(κ : E), x⟫_ℝ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Characters

/-! ### Normalized probability measure on a fundamental domain -/

section MeasureTheoryFD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalized measure `(volume Ω)⁻¹ • volume.restrict Ω` on a set `Ω ⊆ E`. When `Ω` is an
additive fundamental domain of a full lattice, this is a probability measure. -/
@[expose] def fundamentalDomainMeasure (Ω : Set E) : Measure E :=
  (volume Ω)⁻¹ • volume.restrict Ω

theorem fundamentalDomainMeasure_def (Ω : Set E) :
    fundamentalDomainMeasure Ω = (volume Ω)⁻¹ • volume.restrict Ω :=
  rfl

@[simp]
theorem integral_fundamentalDomainMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E) (f : E → F) :
    ∫ x, f x ∂(fundamentalDomainMeasure Ω) = (volume.real Ω)⁻¹ • ∫ x in Ω, f x := by
  rw [fundamentalDomainMeasure_def, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

@[simp]
theorem lintegral_fundamentalDomainMeasure (Ω : Set E) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂(fundamentalDomainMeasure Ω) = (volume Ω)⁻¹ * ∫⁻ x in Ω, f x := by
  rw [fundamentalDomainMeasure_def, lintegral_smul_measure, smul_eq_mul]

/-- Almost-everywhere `L`-periodicity of `periodicExtend L Ω f`. -/
theorem periodicExtend_add_lattice_ae (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (l : L) :
    (fun x ↦ periodicExtend L Ω f (x + (l : E))) =ᵐ[volume] periodicExtend L Ω f :=
  ae_of_all _ (periodicExtend_add_lattice L Ω f l)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem countable_lattice (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L :=
  Set.countable_univ_iff.mp isLindelof_univ.countable_of_discrete

private theorem lattice_instances (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L ∧ MeasurableVAdd L E ∧ VAddInvariantMeasure L E volume :=
  ⟨countable_lattice L, (inferInstance : MeasurableVAdd L.toAddSubgroup E),
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)⟩

section FundamentalDomainMeasure

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E}

/-- Every additive fundamental domain of a full lattice has volume equal to `ENNReal.ofReal` of the
lattice covolume. -/
theorem volume_fundamentalDomain_eq_ofReal_covolume (hΩ : IsAddFundamentalDomain L Ω volume) :
    volume Ω = ENNReal.ofReal (ZLattice.covolume L volume) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let b := Free.chooseBasis ℤ L
  have hfin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top
  have heq : volume Ω = volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) :=
    hΩ.measure_eq (ZLattice.isAddFundamentalDomain b volume)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hΩ, measureReal_def,
    ENNReal.ofReal_toReal (heq ▸ hfin.ne)]

/-- Every additive fundamental domain of a full lattice has strictly positive volume. -/
theorem volume_fundamentalDomain_pos (hΩ : IsAddFundamentalDomain L Ω volume) : 0 < volume Ω := by
  rw [volume_fundamentalDomain_eq_ofReal_covolume hΩ]
  exact ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos L volume)

/-- Every additive fundamental domain of a full lattice has finite volume. -/
theorem volume_fundamentalDomain_lt_top (hΩ : IsAddFundamentalDomain L Ω volume) :
    volume Ω < ⊤ := by
  rw [volume_fundamentalDomain_eq_ofReal_covolume hΩ]
  exact ENNReal.ofReal_lt_top

/-- Every additive fundamental domain of a full lattice has strictly positive real volume. -/
theorem volume_real_fundamentalDomain_pos (hΩ : IsAddFundamentalDomain L Ω volume) :
    0 < volume.real Ω := by
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain L volume hΩ]
  exact ZLattice.covolume_pos L volume

/-- The normalized measure on any additive fundamental domain of a full lattice is a probability
measure. -/
theorem isProbabilityMeasure_fundamentalDomainMeasure (hΩ : IsAddFundamentalDomain L Ω volume) :
    IsProbabilityMeasure (fundamentalDomainMeasure Ω) where
  measure_univ := by
    rw [fundamentalDomainMeasure_def, smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel (volume_fundamentalDomain_pos hΩ).ne'
        (volume_fundamentalDomain_lt_top hΩ).ne]

/-- Scaling relation for `eLpNorm` under `fundamentalDomainMeasure Ω`. -/
theorem eLpNorm_fundamentalDomainMeasure (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : E → ℂ) (p : ℝ≥0∞) :
    eLpNorm f p (fundamentalDomainMeasure Ω) =
      (volume Ω)⁻¹ ^ (1 / p).toReal * eLpNorm f p (volume.restrict Ω) := by
  have hc : (volume Ω)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (volume_fundamentalDomain_lt_top hΩ).ne
  simpa only [fundamentalDomainMeasure_def, smul_eq_mul] using
    eLpNorm_smul_measure_of_ne_zero hc f p (volume.restrict Ω)

theorem ae_fundamentalDomainMeasure_iff (hΩ : IsAddFundamentalDomain L Ω volume) {p : E → Prop} :
    (∀ᵐ x ∂(fundamentalDomainMeasure Ω), p x) ↔ ∀ᵐ x ∂(volume.restrict Ω), p x := by
  simp only [Filter.Eventually, mem_ae_iff, fundamentalDomainMeasure_def, smul_apply, smul_eq_mul,
    mul_eq_zero, ENNReal.inv_eq_zero, (volume_fundamentalDomain_lt_top hΩ).ne, false_or]

theorem aestronglyMeasurable_fundamentalDomainMeasure_iff
    (hΩ : IsAddFundamentalDomain L Ω volume) {F : Type*} [TopologicalSpace F] {f : E → F} :
    AEStronglyMeasurable f (fundamentalDomainMeasure Ω) ↔
      AEStronglyMeasurable f (volume.restrict Ω) := by
  have hc : (volume Ω)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (volume_fundamentalDomain_lt_top hΩ).ne
  exact ⟨fun h ↦ h.mono_ac (Measure.AbsolutelyContinuous.smul_right .rfl hc),
    fun h ↦ h.smul_measure _⟩

theorem memLp_fundamentalDomainMeasure_iff (hΩ : IsAddFundamentalDomain L Ω volume)
    {f : E → ℂ} {p : ℝ≥0∞} :
    MemLp f p (fundamentalDomainMeasure Ω) ↔ MemLp f p (volume.restrict Ω) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using volume_fundamentalDomain_lt_top hΩ⟩
  have hpos : 0 < (volume Ω)⁻¹ := ENNReal.inv_pos.mpr (volume_fundamentalDomain_lt_top hΩ).ne
  have hfin : (volume Ω)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (volume_fundamentalDomain_pos hΩ).ne'
  have hpow : (volume Ω)⁻¹ ^ (1 / p).toReal ≠ 0 := (ENNReal.rpow_pos hpos hfin).ne'
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure, memLp_iff_eLpNorm_of_isFiniteMeasure,
    eLpNorm_fundamentalDomainMeasure hΩ]
  exact ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦
      by rw [htop, ENNReal.mul_top hpow] at h; exact lt_irrefl ⊤ h,
    fun h ↦ ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hfin) h⟩

theorem integrable_fundamentalDomainMeasure_iff (hΩ : IsAddFundamentalDomain L Ω volume)
    {f : E → ℂ} :
    Integrable f (fundamentalDomainMeasure Ω) ↔ IntegrableOn f Ω volume := by
  rw [← memLp_one_iff_integrable, memLp_fundamentalDomainMeasure_iff hΩ,
    memLp_one_iff_integrable, IntegrableOn]

end FundamentalDomainMeasure

/-! ### Translation invariance of periodic extensions -/

section PeriodicInvariance

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E}

private theorem measurePreserving_add_right_restrict (Ω : Set E) (h : E) :
    MeasurePreserving (· + h) (volume.restrict Ω) (volume.restrict (h +ᵥ Ω)) := by
  have heq : (· + h) '' Ω = h +ᵥ Ω := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [← heq]
  exact (measurePreserving_add_right volume h).restrict_image_emb (measurableEmbedding_addRight h) Ω

omit [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem isAddFundamentalDomain_vadd_shift (hΩ : IsAddFundamentalDomain L Ω volume)
    (h : E) : IsAddFundamentalDomain L (h +ᵥ Ω) volume where
  nullMeasurableSet := by
    have heq : h +ᵥ Ω = (fun x : E ↦ x - h) ⁻¹' Ω := by
      ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]
    rw [heq]
    exact hΩ.nullMeasurableSet.preimage
      (measurePreserving_sub_right volume h).quasiMeasurePreserving
  ae_covers := by
    have hmp := measurePreserving_sub_right (volume : Measure E) h
    filter_upwards [hmp.quasiMeasurePreserving.ae hΩ.ae_covers] with x ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change -h + ((l : E) + x) ∈ Ω
    convert hl using 1
    change -h + ((l : E) + x) = (l : E) + (x - h)
    abel
  aedisjoint l₁ l₂ hne := by
    have hcomm : ∀ (l : L) (y : E), -l +ᵥ (-h +ᵥ y) = -h +ᵥ (-l +ᵥ y) := fun l y ↦ by
      change -(l : E) + (-h + y) = -h + (-(l : E) + y); abel
    have h1 : (l₁ +ᵥ (h +ᵥ Ω)) ∩ (l₂ +ᵥ (h +ᵥ Ω)) = h +ᵥ ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, hcomm]
    change volume ((l₁ +ᵥ (h +ᵥ Ω)) ∩ (l₂ +ᵥ (h +ᵥ Ω))) = 0
    rw [h1, measure_vadd]
    exact hΩ.aedisjoint hne

omit [IsZLattice ℝ L] in
/-- `periodicExtend L Ω f` agrees with `f` almost everywhere on `Ω` with respect to
`volume.restrict Ω`. -/
theorem periodicExtend_eq_self_ae_restrict (hΩ : IsAddFundamentalDomain L Ω volume) (f : E → ℂ) :
    periodicExtend L Ω f =ᵐ[volume.restrict Ω] f := by
  classical
  have : Countable L := countable_lattice L
  let N : Set E := ⋃ l : L, ⋃ (_ : l ≠ 0), Ω ∩ (l +ᵥ Ω)
  have hN : volume N = 0 :=
    measure_iUnion_null fun l ↦ measure_iUnion_null fun hl ↦ by
      simpa [AEDisjoint, zero_vadd] using hΩ.aedisjoint (show (0 : L) ≠ l from hl.symm)
  have hN' : volume.restrict Ω N = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hN)) bot_le
  filter_upwards [ae_restrict_mem₀ hΩ.nullMeasurableSet,
    compl_mem_ae_iff.mpr (by simpa using hN')] with x hxΩ hxN
  rw [periodicExtend_def]
  have hex : ∃ y ∈ Ω, (y : E ⧸ L.toAddSubgroup) = (x : E ⧸ L.toAddSubgroup) := ⟨x, hxΩ, rfl⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨hyΩ, hyq⟩ := hex.choose_spec
  have hsub : x - hex.choose ∈ L := by
    have := QuotientAddGroup.eq.mp hyq
    rwa [neg_add_eq_sub] at this
  let l : L := ⟨x - hex.choose, hsub⟩
  have hl0 : l = 0 := by
    by_contra hne
    refine hxN (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hne, hxΩ, ⟨hex.choose, hyΩ, ?_⟩⟩⟩)
    change (l : E) + hex.choose = x
    simp [l]
  rw [(sub_eq_zero.mp (congrArg Subtype.val hl0)).symm]

/-- `periodicExtend L Ω f` agrees with `f` almost everywhere with respect to
`fundamentalDomainMeasure Ω`. -/
theorem periodicExtend_eq_self_ae (hΩ : IsAddFundamentalDomain L Ω volume) (f : E → ℂ) :
    periodicExtend L Ω f =ᵐ[fundamentalDomainMeasure Ω] f :=
  (ae_fundamentalDomainMeasure_iff hΩ).mpr (periodicExtend_eq_self_ae_restrict hΩ f)

/-- Periodic translation preserves a.e. strong measurability on `Ω`. -/
theorem aestronglyMeasurable_periodicTranslate (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} (hf : AEStronglyMeasurable f (fundamentalDomainMeasure Ω)) :
    AEStronglyMeasurable (periodicTranslate L Ω h f) (fundamentalDomainMeasure Ω) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  rw [aestronglyMeasurable_fundamentalDomainMeasure_iff hΩ] at hf ⊢
  have hF : AEStronglyMeasurable (periodicExtend L Ω f) (volume.restrict Ω) :=
    hf.congr (periodicExtend_eq_self_ae_restrict hΩ f).symm
  have hFh := ((isAddFundamentalDomain_vadd_shift hΩ h).aestronglyMeasurable_on_iff hΩ
    (periodicExtend_vadd_lattice L Ω f)).mpr hF
  exact hFh.comp_measurePreserving (measurePreserving_add_right_restrict Ω h)

/-- Periodic translation preserves `eLpNorm` for every exponent `p : ℝ≥0∞`. -/
theorem eLpNorm_periodicTranslate_eq (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} (hf : AEStronglyMeasurable f (fundamentalDomainMeasure Ω)) (p : ℝ≥0∞) :
    eLpNorm (periodicTranslate L Ω h f) p (fundamentalDomainMeasure Ω) =
      eLpNorm f p (fundamentalDomainMeasure Ω) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have hΩh := isAddFundamentalDomain_vadd_shift hΩ h
  have hF : AEStronglyMeasurable (periodicExtend L Ω f) (volume.restrict Ω) :=
    ((aestronglyMeasurable_fundamentalDomainMeasure_iff hΩ).mp hf).congr
      (periodicExtend_eq_self_ae_restrict hΩ f).symm
  have hFh := (hΩh.aestronglyMeasurable_on_iff hΩ (periodicExtend_vadd_lattice L Ω f)).mpr hF
  rw [eLpNorm_fundamentalDomainMeasure hΩ, eLpNorm_fundamentalDomainMeasure hΩ]
  congr 1
  rw [show periodicTranslate L Ω h f = periodicExtend L Ω f ∘ (· + h) from rfl,
    eLpNorm_comp_measurePreserving hFh (measurePreserving_add_right_restrict Ω h),
    ← eLpNorm_congr_ae (periodicExtend_eq_self_ae_restrict hΩ f)]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hFh, hF]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hFh, eLpNorm_exponent_top hF]
    have hle : ∀ c : ℝ≥0∞,
        (∀ᵐ x ∂(volume.restrict (h +ᵥ Ω)), ‖periodicExtend L Ω f x‖ₑ ≤ c) ↔
        (∀ᵐ x ∂(volume.restrict Ω), ‖periodicExtend L Ω f x‖ₑ ≤ c) := by
      intro c
      let g : E → ℝ≥0∞ := ({x | c < ‖periodicExtend L Ω f x‖ₑ}).indicator fun _ ↦ 1
      have hg_per : ∀ (l : L) (x : E), g (l +ᵥ x) = g x := fun l x ↦ by
        simp [g, Set.indicator]
      have hiff : ∀ {μ : Measure E}, AEStronglyMeasurable (periodicExtend L Ω f) μ →
          ((∀ᵐ x ∂μ, ‖periodicExtend L Ω f x‖ₑ ≤ c) ↔ ∫⁻ x, g x ∂μ = 0) := fun {μ} hM ↦ by
        have hgm : AEMeasurable g μ :=
          aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hM.eNorm)
        rw [lintegral_eq_zero_iff' hgm]
        exact Filter.eventually_congr (ae_of_all _ fun x ↦ by simp [g, Set.indicator, not_lt])
      rw [hiff hFh, hiff hF, hΩh.setLIntegral_eq hΩ g hg_per]
    simp only [eLpNormEssSup, essSup_eq_sInf]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    have h1 : ∀ {μ : Measure E},
        μ {x | c < ‖periodicExtend L Ω f x‖ₑ} = 0 ↔
          ∀ᵐ x ∂μ, ‖periodicExtend L Ω f x‖ₑ ≤ c := fun {μ} ↦ by
      rw [ae_iff]; simp [not_le]
    rw [h1, h1, hle c]
  · rw [eLpNorm_eq_eLpNorm' hp0 hp_top hFh, eLpNorm_eq_eLpNorm' hp0 hp_top hF]
    simp only [eLpNorm']
    congr 1
    exact hΩh.setLIntegral_eq hΩ (fun x ↦ ‖periodicExtend L Ω f x‖ₑ ^ p.toReal) fun l x ↦ by simp

/-- Periodic translation preserves `MemLp` on `Ω`. -/
theorem memLp_periodicTranslate (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} {p : ℝ≥0∞} (hf : MemLp f p (fundamentalDomainMeasure Ω)) :
    MemLp (periodicTranslate L Ω h f) p (fundamentalDomainMeasure Ω) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure Ω) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩ
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure,
    eLpNorm_periodicTranslate_eq hΩ h hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

/-- Periodic translation preserves integrability on `Ω`. -/
theorem integrable_periodicTranslate (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} (hf : Integrable f (fundamentalDomainMeasure Ω)) :
    Integrable (periodicTranslate L Ω h f) (fundamentalDomainMeasure Ω) :=
  memLp_one_iff_integrable.mp (memLp_periodicTranslate hΩ h (memLp_one_iff_integrable.mpr hf))

/-- Periodic difference preserves `MemLp` on `Ω`. -/
theorem memLp_periodicDiff (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} {p : ℝ≥0∞} (hf : MemLp f p (fundamentalDomainMeasure Ω)) :
    MemLp (periodicDiff L Ω h f) p (fundamentalDomainMeasure Ω) :=
  (memLp_periodicTranslate hΩ h hf).sub hf

/-- Periodic difference preserves integrability on `Ω`. -/
theorem integrable_periodicDiff (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} (hf : Integrable f (fundamentalDomainMeasure Ω)) :
    Integrable (periodicDiff L Ω h f) (fundamentalDomainMeasure Ω) :=
  (integrable_periodicTranslate hΩ h hf).sub hf

omit [IsZLattice ℝ L] in
private theorem setIntegral_periodic_translate (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {g : E → ℂ} (hg : ∀ (l : L) (x : E), g (l +ᵥ x) = g x) :
    ∫ x in Ω, g (x + h) = ∫ x in Ω, g x := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have heq : (· + h) '' Ω = h +ᵥ Ω := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  calc
    ∫ x in Ω, g (x + h)
      = ∫ y in (· + h) '' Ω, g y :=
        ((measurePreserving_add_right volume h).setIntegral_image_emb
          (measurableEmbedding_addRight h) g Ω).symm
    _ = ∫ y in h +ᵥ Ω, g y := by rw [heq]
    _ = ∫ y in Ω, g y := (isAddFundamentalDomain_vadd_shift hΩ h).setIntegral_eq hΩ hg

omit [IsZLattice ℝ L] in
/-- Periodic translation preserves the integral over `Ω`. -/
theorem integral_periodicTranslate_eq (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    (f : E → ℂ) :
    ∫ x, periodicTranslate L Ω h f x ∂(fundamentalDomainMeasure Ω) =
      ∫ x, f x ∂(fundamentalDomainMeasure Ω) := by
  rw [integral_fundamentalDomainMeasure, integral_fundamentalDomainMeasure]
  congr 1
  exact (setIntegral_periodic_translate hΩ h (periodicExtend_vadd_lattice L Ω f)).trans
    (integral_congr_ae (periodicExtend_eq_self_ae_restrict hΩ f))

end PeriodicInvariance

/-! ### Fourier coefficients on a fundamental domain -/

/-- The `κ`-th Fourier coefficient of `f : E → ℂ` on a fundamental domain `Ω` of `L`, normalized
against the probability measure `fundamentalDomainMeasure Ω`. -/
@[expose] def fourierCoeffFD (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ)
    (κ : ZLattice.dual L) : ℂ :=
  ∫ x, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x ∂(fundamentalDomainMeasure Ω)

theorem fourierCoeffFD_def (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω f κ =
      ∫ x, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x ∂(fundamentalDomainMeasure Ω) :=
  rfl

@[simp]
theorem fourierCoeffFD_zero (L : Submodule ℤ E) (Ω : Set E) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω 0 κ = 0 := by
  simp [fourierCoeffFD_def]

theorem fourierCoeffFD_congr_ae {L : Submodule ℤ E} {Ω : Set E} {f g : E → ℂ}
    (hfg : f =ᵐ[fundamentalDomainMeasure Ω] g) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω f κ = fourierCoeffFD L Ω g κ :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem integrable_fourierChar_mul_iff {L : Submodule ℤ E} {Ω : Set E} {f : E → ℂ}
    (κ : ZLattice.dual L) :
    Integrable (fun x ↦ (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x)
      (fundamentalDomainMeasure Ω) ↔ Integrable f (fundamentalDomainMeasure Ω) := by
  have hcont : Continuous (fun x : E ↦ (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ)) := by fun_prop
  have hcont' : Continuous (fun x : E ↦ (Real.fourierChar ⟪(κ : E), x⟫_ℝ : ℂ)) := by fun_prop
  constructor
  · intro h
    have hmul : Integrable (fun x ↦ (Real.fourierChar ⟪(κ : E), x⟫_ℝ : ℂ) *
        ((Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x)) (fundamentalDomainMeasure Ω) :=
      h.norm.mono' (hcont'.aestronglyMeasurable.mul h.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by simp)
    refine hmul.congr (ae_of_all _ fun x ↦ ?_)
    simp [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  · intro h
    exact h.norm.mono' (hcont.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp)

theorem fourierCoeffFD_add {L : Submodule ℤ E} {Ω : Set E} {f g : E → ℂ}
    (hf : Integrable f (fundamentalDomainMeasure Ω))
    (hg : Integrable g (fundamentalDomainMeasure Ω)) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (f + g) κ = fourierCoeffFD L Ω f κ + fourierCoeffFD L Ω g κ := by
  simp only [fourierCoeffFD_def, Pi.add_apply, mul_add]
  exact integral_add ((integrable_fourierChar_mul_iff κ).mpr hf)
    ((integrable_fourierChar_mul_iff κ).mpr hg)

theorem fourierCoeffFD_sub {L : Submodule ℤ E} {Ω : Set E} {f g : E → ℂ}
    (hf : Integrable f (fundamentalDomainMeasure Ω))
    (hg : Integrable g (fundamentalDomainMeasure Ω)) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (f - g) κ = fourierCoeffFD L Ω f κ - fourierCoeffFD L Ω g κ := by
  simp only [fourierCoeffFD_def, Pi.sub_apply, mul_sub]
  exact integral_sub ((integrable_fourierChar_mul_iff κ).mpr hf)
    ((integrable_fourierChar_mul_iff κ).mpr hg)

@[simp]
theorem fourierCoeffFD_smul (L : Submodule ℤ E) (Ω : Set E) (c : ℂ) (f : E → ℂ)
    (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (c • f) κ = c * fourierCoeffFD L Ω f κ := by
  simp only [fourierCoeffFD_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

theorem fourierCoeffFD_const_mul (L : Submodule ℤ E) (Ω : Set E) (c : ℂ) (f : E → ℂ)
    (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (fun x ↦ c * f x) κ = c * fourierCoeffFD L Ω f κ :=
  fourierCoeffFD_smul L Ω c f κ

/-- Pointwise `L¹` bound for Fourier coefficients on `Ω`. -/
theorem norm_fourierCoeffFD_le_eLpNorm_one (L : Submodule ℤ E) (Ω : Set E) (f : E → ℂ)
    (κ : ZLattice.dual L) :
    ‖fourierCoeffFD L Ω f κ‖ₑ ≤ eLpNorm f 1 (fundamentalDomainMeasure Ω) := by
  by_cases hf : Integrable f (fundamentalDomainMeasure Ω)
  · have hle : ‖fourierCoeffFD L Ω f κ‖ ≤ ∫ x, ‖f x‖ ∂(fundamentalDomainMeasure Ω) := by
      rw [fourierCoeffFD_def]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp)
    calc
      ‖fourierCoeffFD L Ω f κ‖ₑ = ENNReal.ofReal ‖fourierCoeffFD L Ω f κ‖ :=
        (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫ x, ‖f x‖ ∂(fundamentalDomainMeasure Ω)) :=
        ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ x, ‖f x‖ₑ ∂(fundamentalDomainMeasure Ω) :=
        ofReal_integral_norm_eq_lintegral_eNorm hf
      _ = eLpNorm f 1 (fundamentalDomainMeasure Ω) :=
        (eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable).symm
  · have hni : ¬ Integrable (fun x ↦ (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x)
        (fundamentalDomainMeasure Ω) := by
      rwa [integrable_fourierChar_mul_iff]
    rw [fourierCoeffFD_def, integral_undef hni]
    simp

/-- The `L¹ → ℓ^∞` bound for Fourier coefficients on `Ω`. -/
theorem eLpNorm_fourierCoeffFD_top_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ω : Set E) (f : E → ℂ) :
    eLpNorm (fourierCoeffFD L Ω f) ∞ Measure.count ≤ eLpNorm f 1 (fundamentalDomainMeasure Ω) := by
  have : Countable (ZLattice.dual L) := countable_lattice (ZLattice.dual L)
  have hm : AEStronglyMeasurable (fourierCoeffFD L Ω f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_of_all _ fun κ ↦ norm_fourierCoeffFD_le_eLpNorm_one L Ω f κ)

section Modulation

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E}

omit [IsZLattice ℝ L] in
/-- Translating `f` periodically by `h` multiplies its `κ`-th Fourier coefficient by `𝐞(⟪κ, h⟫)`. -/
theorem fourierCoeffFD_periodicTranslate (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    (f : E → ℂ) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (periodicTranslate L Ω h f) κ =
      (Real.fourierChar ⟪(κ : E), h⟫_ℝ : ℂ) * fourierCoeffFD L Ω f κ := by
  let g : E → ℂ := fun x ↦ (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * periodicExtend L Ω f x
  have hg_per : ∀ (l : L) (x : E), g (l +ᵥ x) = g x := fun l x ↦ by
    change (Real.fourierChar (-⟪(κ : E), (l : E) + x⟫_ℝ) : ℂ) *
        periodicExtend L Ω f ((l : E) + x) =
      (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * periodicExtend L Ω f x
    rw [add_comm (l : E) x, periodicExtend_add_lattice]
    have hc : (Real.fourierChar (-⟪(κ : E), x + (l : E)⟫_ℝ) : ℂ) =
        (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) := by
      simpa [latticeChar_def] using latticeChar_add_lattice L (-κ) l x
    rw [hc]
  have hmul : ∀ x : E,
      (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * periodicExtend L Ω f (x + h) =
        (Real.fourierChar ⟪(κ : E), h⟫_ℝ : ℂ) * g (x + h) := fun x ↦ by
    dsimp only [g]
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    rw [inner_add_right]
    ring
  rw [fourierCoeffFD_def, fourierCoeffFD_def]
  simp only [periodicTranslate_apply, hmul, integral_const_mul, integral_fundamentalDomainMeasure]
  congr 2
  exact (setIntegral_periodic_translate hΩ h hg_per).trans
    (integral_congr_ae ((periodicExtend_eq_self_ae_restrict hΩ f).mono fun y hy ↦ by simp [g, hy]))

/-- Periodic differencing multiplies the `κ`-th Fourier coefficient by `𝐞(⟪κ, h⟫) - 1`. -/
theorem fourierCoeffFD_periodicDiff (hΩ : IsAddFundamentalDomain L Ω volume) (h : E)
    {f : E → ℂ} (hf : Integrable f (fundamentalDomainMeasure Ω)) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (periodicDiff L Ω h f) κ =
      ((Real.fourierChar ⟪(κ : E), h⟫_ℝ : ℂ) - 1) * fourierCoeffFD L Ω f κ := by
  change fourierCoeffFD L Ω (periodicTranslate L Ω h f - f) κ = _
  rw [fourierCoeffFD_sub (integrable_periodicTranslate hΩ h hf) hf,
    fourierCoeffFD_periodicTranslate hΩ h f, sub_mul, one_mul]

end Modulation

/-! ### Orthonormal Hilbert basis of `L²(Ω)` and Plancherel's theorem -/

section HilbertBasis

/-- Local Haar probability measure space on `UnitAddCircle` for transferring the torus basis. -/
local instance instMeasureSpaceUnitAddCircleHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

private def latticeRealBasis : Basis (Free.ChooseBasisIndex ℤ L) ℝ E :=
  (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L

private def latticeDualRealBasis : Basis (Free.ChooseBasisIndex ℤ L) ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner (latticeRealBasis L)

private def dualLatticeEquiv : (Free.ChooseBasisIndex ℤ L → ℤ) ≃ₗ[ℤ] ZLattice.dual L := by
  classical
  have hdual : Submodule.span ℤ (Set.range (latticeDualRealBasis L)) = ZLattice.dual L := by
    conv_rhs => rw [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
    exact (ZLattice.dual_span_basis (latticeRealBasis L)).symm
  let bD : Basis (Free.ChooseBasisIndex ℤ L) ℤ (ZLattice.dual L) :=
    (Basis.span ((latticeDualRealBasis L).linearIndependent.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ hdual)
  exact bD.equivFun.symm

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inner_dualLatticeEquiv (n : Free.ChooseBasisIndex ℤ L → ℤ) (x : E) :
    ⟪((dualLatticeEquiv L n : ZLattice.dual L) : E), x⟫_ℝ =
      ∑ i, (n i : ℝ) * (latticeRealBasis L).repr x i := by
  classical
  let B := latticeRealBasis L
  let D := latticeDualRealBasis L
  have hval : ((dualLatticeEquiv L n : ZLattice.dual L) : E) = ∑ i, (n i : ℝ) • D i := by
    simp only [dualLatticeEquiv, Basis.equivFun_symm_apply, Basis.map_apply,
      Basis.span_apply, Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ]
    rfl
  rw [hval, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]
  congr 1
  conv_lhs => rw [← B.sum_repr x]
  rw [inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · have h1 : ⟪D i, B i⟫_ℝ = 1 := by
      simp [D, B, latticeDualRealBasis]
    rw [h1, mul_one]
  · intro j _ hji
    have h0 : ⟪D i, B j⟫_ℝ = 0 := by
      simp [D, B, latticeDualRealBasis, Ne.symm hji]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def torusProj (x : E) : UnitAddTorus (Free.ChooseBasisIndex ℤ L) :=
  fun i ↦ ((latticeRealBasis L).repr x i : UnitAddCircle)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_torusProj : Continuous (torusProj L) := by
  refine continuous_pi fun i ↦ ?_
  have hcoord : Continuous (fun x : E ↦ (latticeRealBasis L).repr x i) :=
    ((latticeRealBasis L).coord i).continuous_of_finiteDimensional
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp hcoord

omit [MeasurableSpace E] [BorelSpace E] in
private theorem torusProj_vadd_lattice (l : L) (x : E) :
    torusProj L (l +ᵥ x) = torusProj L x := by
  ext i
  change ((latticeRealBasis L).repr ((l : E) + x) i : UnitAddCircle) =
    ((latticeRealBasis L).repr x i : UnitAddCircle)
  rw [map_add, add_apply]
  have hm : (latticeRealBasis L).repr (l : E) i = ((Free.chooseBasis ℤ L).repr l i : ℝ) := by
    simp [latticeRealBasis]
  rw [hm]
  simp [QuotientAddGroup.mk_add]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem mFourier_torusProj (n : Free.ChooseBasisIndex ℤ L → ℤ) (x : E) :
    UnitAddTorus.mFourier n (torusProj L x) = latticeChar L (dualLatticeEquiv L n) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, latticeChar_def,
    inner_dualLatticeEquiv, Real.fourierChar_apply, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

private def iocBox : Set E :=
  (latticeRealBasis L).equivFun ⁻¹' {t | ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1}

private theorem iocBox_ae_eq_fundamentalDomain :
    iocBox L =ᵐ[volume] ZSpan.fundamentalDomain (latticeRealBasis L) := by
  let B := latticeRealBasis L
  rw [ae_eq_set]
  have hsub : symmDiff (iocBox L) (ZSpan.fundamentalDomain B) ⊆
      ⋃ i, (fun x : E ↦ B.repr x i) ⁻¹' ({0, 1} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_symmDiff, iocBox, Set.mem_preimage, Set.mem_ofPred_eq,
      ZSpan.mem_fundamentalDomain, Basis.equivFun_apply, Set.mem_Ioc, Set.mem_Ico] at hx
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_exists, not_or] at hnot
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 fun i ↦ ⟨(h1 i).1.le, lt_of_le_of_ne (h1 i).2 (hnot i).2⟩
    · exact h2 fun i ↦ ⟨lt_of_le_of_ne (h1 i).1 (Ne.symm (hnot i).1), (h1 i).2.le⟩
  have hsymm : volume (symmDiff (iocBox L) (ZSpan.fundamentalDomain B)) = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hker : ∀ c : ℝ, volume ((fun x : E ↦ B.repr x i) ⁻¹' {c}) = 0 := by
      intro c
      let f : E →ₗ[ℝ] ℝ := B.coord i
      have hsurj : Function.Surjective f := fun r ↦ ⟨r • B i, by simp [f]⟩
      have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
        obtain ⟨x, hx⟩ := hsurj 1
        have : f x = 0 := LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
        linarith
      obtain ⟨x₀, hx₀⟩ := hsurj c
      have hpre : (fun x : E ↦ B.repr x i) ⁻¹' {c} = x₀ +ᵥ (LinearMap.ker f : Set E) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
          SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, hx₀, neg_add_eq_zero]
        exact eq_comm
      rw [hpre, measure_vadd]
      exact Measure.addHaar_submodule volume (LinearMap.ker f) hne
    rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} from rfl, Set.preimage_union]
    exact measure_union_null (hker 0) (hker 1)
  exact ⟨measure_mono_null subset_union_left hsymm, measure_mono_null subset_union_right hsymm⟩

private theorem isAddFundamentalDomain_iocBox :
    IsAddFundamentalDomain L (iocBox L) volume := by
  have h0 : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (latticeRealBasis L)) volume :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  have hae := iocBox_ae_eq_fundamentalDomain L
  obtain ⟨_, _, _⟩ := lattice_instances L
  have hvadd_ae : ∀ l : L,
      (l +ᵥ iocBox L : Set E) =ᵐ[volume] l +ᵥ ZSpan.fundamentalDomain (latticeRealBasis L) :=
    fun l ↦ by
      rw [ae_eq_set] at hae ⊢
      have hdiff : ∀ s t : Set E, (l +ᵥ s) \ (l +ᵥ t) = l +ᵥ (s \ t) := fun s t ↦ by
        ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
      rw [hdiff, hdiff, measure_vadd, measure_vadd]
      exact hae
  refine ⟨h0.nullMeasurableSet.congr hae.symm, ?_, ?_⟩
  · have hnull : volume (⋃ l : L, (-l) +ᵥ (ZSpan.fundamentalDomain (latticeRealBasis L) \
        iocBox L)) = 0 :=
      measure_iUnion_null fun l ↦ by rw [measure_vadd]; exact (ae_eq_set.mp hae).2
    filter_upwards [h0.ae_covers, compl_mem_ae_iff.mpr hnull] with x ⟨l, hl⟩ hx
    refine ⟨l, ?_⟩
    by_contra hnot
    refine hx (Set.mem_iUnion.mpr ⟨l, ?_⟩)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]
    exact ⟨hl, hnot⟩
  · intro l₁ l₂ hne
    exact (h0.aedisjoint hne).congr (hvadd_ae l₁) (hvadd_ae l₂)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem repr_equivFun_symm (t : Free.ChooseBasisIndex ℤ L → ℝ)
    (i : Free.ChooseBasisIndex ℤ L) :
    (latticeRealBasis L).repr ((latticeRealBasis L).equivFun.symm t) i = t i := by
  have h := congrFun ((latticeRealBasis L).equivFun.apply_symm_apply t) i
  rwa [Basis.equivFun_apply] at h

private theorem measurePreserving_torusSection :
    MeasurePreserving
      (fun u : UnitAddTorus (Free.ChooseBasisIndex ℤ L) ↦
        (latticeRealBasis L).equivFun.symm (UnitAddTorus.measurableEquivPiIoc 0 u).val)
      (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L)))
      (fundamentalDomainMeasure (iocBox L)) := by
  let ι := Free.ChooseBasisIndex ℤ L
  let B := latticeRealBasis L
  let S : Set (ι → ℝ) := {t | ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1}
  have hS : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let e := UnitAddTorus.measurableEquivPiIoc (ι := ι) 0
  have hmeas_sec : Measurable (fun u : UnitAddTorus ι ↦ B.equivFun.symm (e u).val) :=
    B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
      (measurable_subtypeVal.comp e.measurable)
  refine ⟨hmeas_sec, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas_sec hA, fundamentalDomainMeasure_def, smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]
  have h1 : MeasurePreserving e volume (volume.comap Subtype.val) := by
    simpa [e] using UnitAddTorus.measurePreserving_equivPiIoc (d := ι) 0
  have h2 : MeasurePreserving (Subtype.val : {t : ι → ℝ // ∀ i, t i ∈ Set.Ioc (0 : ℝ) (0 + 1)} →
      ι → ℝ) (volume.comap Subtype.val) (volume.restrict S) := by
    refine ⟨measurable_subtypeVal, ?_⟩
    have hS' : {t : ι → ℝ | ∀ i, t i ∈ Set.Ioc (0 : ℝ) (0 + 1)} = S := by simp [S]
    rw [← hS']
    exact map_comap_subtypeVal (hS'.symm ▸ hS) volume
  have hmp_pi := h2.comp h1
  have hA' : MeasurableSet (B.equivFun.symm ⁻¹' A) :=
    hA.preimage B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hmeas_eq : volume ((fun u ↦ B.equivFun.symm (e u).val) ⁻¹' A) =
      (volume.restrict S) (B.equivFun.symm ⁻¹' A) :=
    hmp_pi.measure_preimage hA'.nullMeasurableSet
  rw [hmeas_eq, Measure.restrict_apply hA']
  have himg : B.equivFun '' (A ∩ iocBox L) = B.equivFun.symm ⁻¹' A ∩ S := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxA, hxBox⟩, rfl⟩
      exact ⟨by simpa using hxA, hxBox⟩
    · rintro ⟨htA, htS⟩
      refine ⟨B.equivFun.symm t, ⟨htA, ?_⟩, B.equivFun.apply_symm_apply t⟩
      change B.equivFun (B.equivFun.symm t) ∈ S
      rwa [B.equivFun.apply_symm_apply]
  rw [← himg]
  have hvol := ZLattice.volume_image_eq_measure_div_covolume L (Free.chooseBasis ℤ L) volume
    (A ∩ iocBox L)
  have hcov : ENNReal.ofReal (ZLattice.covolume L volume) = volume (iocBox L) :=
    (volume_fundamentalDomain_eq_ofReal_covolume (isAddFundamentalDomain_iocBox L)).symm
  rw [show B = (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L from rfl, hvol, hcov, div_eq_mul_inv,
    mul_comm]

private theorem measurePreserving_torusProj {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    MeasurePreserving (torusProj L) (fundamentalDomainMeasure Ω)
      (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L))) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have hQ := isAddFundamentalDomain_iocBox L
  refine ⟨(continuous_torusProj L).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (continuous_torusProj L).measurable hA]
  have hper : ∀ (l : L) (x : E),
      ((torusProj L ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞))) (l +ᵥ x) =
      (torusProj L ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun l x ↦ by
    classical
    change (if l +ᵥ x ∈ torusProj L ⁻¹' A then (1 : ℝ≥0∞) else 0) =
      if x ∈ torusProj L ⁻¹' A then 1 else 0
    simp only [Set.mem_preimage, torusProj_vadd_lattice]
  have hmeas_pre : MeasurableSet (torusProj L ⁻¹' A) :=
    hA.preimage (continuous_torusProj L).measurable
  have hsame : fundamentalDomainMeasure Ω (torusProj L ⁻¹' A) =
      fundamentalDomainMeasure (iocBox L) (torusProj L ⁻¹' A) := by
    rw [fundamentalDomainMeasure_def, fundamentalDomainMeasure_def, smul_apply, smul_apply,
      hΩ.measure_eq hQ]
    congr 1
    rw [← lintegral_indicator_one hmeas_pre, ← lintegral_indicator_one hmeas_pre]
    exact hΩ.setLIntegral_eq hQ ((torusProj L ⁻¹' A).indicator fun _ ↦ (1 : ℝ≥0∞)) hper
  rw [hsame]
  have hcomp : ∀ u : UnitAddTorus (Free.ChooseBasisIndex ℤ L),
      torusProj L ((latticeRealBasis L).equivFun.symm
        (UnitAddTorus.measurableEquivPiIoc 0 u).val) = u := fun u ↦ by
    ext i
    simp only [torusProj, repr_equivFun_symm, UnitAddTorus.coe_measurableEquivPiIoc_apply]
    exact AddCircle.coe_equivIoc (y := u i)
  have hpre_eq : (fun u ↦ (latticeRealBasis L).equivFun.symm
      (UnitAddTorus.measurableEquivPiIoc 0 u).val) ⁻¹' (torusProj L ⁻¹' A) = A := by
    ext u
    change torusProj L ((latticeRealBasis L).equivFun.symm
      (UnitAddTorus.measurableEquivPiIoc 0 u).val) ∈ A ↔ u ∈ A
    rw [hcomp u]
  rw [← (measurePreserving_torusSection L).measure_preimage hmeas_pre.nullMeasurableSet, hpre_eq]

private def torusL2Equiv {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (fundamentalDomainMeasure Ω) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have hmp := measurePreserving_torusProj L hΩ
  let fₗᵢ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L))) →ₗᵢ[ℂ]
      Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
    { toLinearMap := Lp.compMeasurePreservingₗ ℂ (torusProj L) hmp
      norm_map' := fun g ↦ Lp.norm_compMeasurePreserving g hmp }
  refine LinearIsometryEquiv.ofSurjective fₗᵢ ?_
  intro f
  have hQ := isAddFundamentalDomain_iocBox L
  let F : E → ℂ := periodicExtend L Ω f
  have hF_ae : F =ᵐ[fundamentalDomainMeasure Ω] f := periodicExtend_eq_self_ae hΩ f
  have hF_memΩ : MemLp F 2 (volume.restrict Ω) :=
    (memLp_fundamentalDomainMeasure_iff hΩ).mp ((Lp.memLp f).ae_eq hF_ae.symm)
  have hF_asmQ := (hQ.aestronglyMeasurable_on_iff hΩ (periodicExtend_vadd_lattice L Ω f)).mpr
    hF_memΩ.aestronglyMeasurable
  have hF_memQ : MemLp F 2 (volume.restrict (iocBox L)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hF_asmQ, eLpNorm']
    have hlt := hF_memΩ.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hF_memΩ.aestronglyMeasurable,
      eLpNorm'] at hlt
    have hlin : ∫⁻ x in iocBox L, ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ x in Ω, ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal :=
      hQ.setLIntegral_eq hΩ (fun x ↦ ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun l x ↦ by simp [F])
    rwa [hlin]
  let sec : UnitAddTorus (Free.ChooseBasisIndex ℤ L) → E :=
    fun u ↦ (latticeRealBasis L).equivFun.symm (UnitAddTorus.measurableEquivPiIoc 0 u).val
  have hg_mem : MemLp (F ∘ sec) 2 (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L))) :=
    ((memLp_fundamentalDomainMeasure_iff hQ).mpr hF_memQ).comp_measurePreserving
      (measurePreserving_torusSection L)
  refine ⟨hg_mem.toLp (F ∘ sec), Lp.ext ?_⟩
  have hcomp_eq : ∀ x : E, F (sec (torusProj L x)) = F x := by
    intro x
    let B := latticeRealBasis L
    have hdiff : sec (torusProj L x) - x ∈ L := by
      have hspan : Submodule.span ℤ (Set.range B) = L :=
        (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
      have hcoords : ∀ i, ∃ m : ℤ, B.repr (sec (torusProj L x) - x) i = m := fun i ↦ by
        have hi : ((B.repr (sec (torusProj L x)) i : ℝ) : UnitAddCircle) =
            ((B.repr x i : ℝ) : UnitAddCircle) := by
          rw [show B.repr (sec (torusProj L x)) i =
              (UnitAddTorus.measurableEquivPiIoc 0 (torusProj L x)).val i from
              repr_equivFun_symm L _ i,
            UnitAddTorus.coe_measurableEquivPiIoc_apply]
          exact AddCircle.coe_equivIoc (y := torusProj L x i)
        have hmem := QuotientAddGroup.eq.mp hi.symm
        rw [neg_add_eq_sub] at hmem
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        exact ⟨m, by simpa [map_sub, sub_apply, zsmul_eq_mul] using hm.symm⟩
      choose m hm using hcoords
      have hsum : sec (torusProj L x) - x = ∑ i, m i • B i := by
        conv_lhs => rw [← B.sum_repr (sec (torusProj L x) - x)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i, Int.cast_smul_eq_zsmul ℝ]
      have hmem_span : sec (torusProj L x) - x ∈ Submodule.span ℤ (Set.range B) := by
        rw [hsum]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact hspan.le hmem_span
    let l : L := ⟨sec (torusProj L x) - x, hdiff⟩
    have hx : sec (torusProj L x) = x + (l : E) := by simp [l]
    change periodicExtend L Ω f (sec (torusProj L x)) = periodicExtend L Ω f x
    rw [hx, periodicExtend_add_lattice]
  filter_upwards [Lp.coeFn_compMeasurePreserving (hg_mem.toLp (F ∘ sec)) hmp,
    hmp.quasiMeasurePreserving.ae hg_mem.coeFn_toLp, hF_ae] with x h1 h2 h3
  change (Lp.compMeasurePreserving (torusProj L) hmp (hg_mem.toLp (F ∘ sec))) x = f x
  rw [h1, Function.comp_apply, h2, Function.comp_apply, hcomp_eq, h3]

/-- The orthonormal Hilbert basis of `L²(Ω)` indexed by the dual lattice `L^∨`, whose `κ`-th basis
vector is the character `x ↦ 𝐞(⟪κ, x⟫)`. -/
def latticeFourierBasis {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    HilbertBasis (ZLattice.dual L) ℂ (Lp ℂ 2 (fundamentalDomainMeasure Ω)) := by
  classical
  let e := torusL2Equiv L hΩ
  let v : ZLattice.dual L → Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
    fun κ ↦ e (UnitAddTorus.mFourierBasis ((dualLatticeEquiv L).symm κ))
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro κ₁ κ₂
    simp only [v, LinearIsometryEquiv.inner_map_map, UnitAddTorus.coe_mFourierBasis]
    rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((dualLatticeEquiv L).symm.injective h1) h2
    · exact absurd (congrArg (dualLatticeEquiv L).symm h2) h1
    · rfl
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    have hrange : Set.range v = e '' Set.range (UnitAddTorus.mFourierLp 2) := by
      ext y
      simp only [v, Set.mem_range, Set.mem_image, UnitAddTorus.coe_mFourierBasis]
      exact ⟨fun ⟨κ, hκ⟩ ↦ ⟨_, ⟨(dualLatticeEquiv L).symm κ, rfl⟩, hκ⟩,
        fun ⟨_, ⟨n, rfl⟩, hy⟩ ↦ ⟨dualLatticeEquiv L n, by simpa using hy⟩⟩
    have hspan_eq : Submodule.span ℂ (e '' Set.range (UnitAddTorus.mFourierLp 2)) =
        (Submodule.span ℂ (Set.range (UnitAddTorus.mFourierLp 2))).map e.toLinearMap := by
      simpa using (Submodule.map_span e.toLinearMap (Set.range (UnitAddTorus.mFourierLp 2))).symm
    rw [hrange, hspan_eq]
    have htop := UnitAddTorus.span_mFourierLp_closure_eq_top
      (d := Free.ChooseBasisIndex ℤ L) (p := 2) ENNReal.ofNat_ne_top
    intro y _
    let S : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ L)))) :=
      Submodule.span ℂ (Set.range (UnitAddTorus.mFourierLp 2))
    have hy : e.symm y ∈ closure (S : Set _) := by
      change e.symm y ∈ S.topologicalClosure
      rw [htop]
      trivial
    have hcl : e (e.symm y) ∈ closure (e '' (S : Set _)) :=
      image_closure_subset_closure_image e.continuous ⟨e.symm y, hy, rfl⟩
    rw [LinearIsometryEquiv.apply_symm_apply] at hcl
    change y ∈ closure ((S.map e.toLinearMap : Submodule ℂ _) : Set _)
    exact hcl
  exact HilbertBasis.mk horth hdense

/-- The `κ`-th element of `latticeFourierBasis L hΩ` is a.e. equal to `latticeChar L κ`. -/
theorem coeFn_latticeFourierBasis {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (κ : ZLattice.dual L) :
    (latticeFourierBasis L hΩ κ : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω] latticeChar L κ := by
  let n := (dualLatticeEquiv L).symm κ
  have hκ : dualLatticeEquiv L n = κ := (dualLatticeEquiv L).apply_symm_apply κ
  have hval : latticeFourierBasis L hΩ κ = torusL2Equiv L hΩ (UnitAddTorus.mFourierLp 2 n) := by
    simp [latticeFourierBasis, UnitAddTorus.coe_mFourierBasis, n]
  rw [hval]
  have hmp := measurePreserving_torusProj L hΩ
  filter_upwards [Lp.coeFn_compMeasurePreserving (UnitAddTorus.mFourierLp 2 n) hmp,
    hmp.quasiMeasurePreserving.ae (UnitAddTorus.coeFn_mFourierLp 2 n)] with x h1 h2
  change (Lp.compMeasurePreserving (torusProj L) hmp (UnitAddTorus.mFourierLp 2 n)) x = _
  rw [h1, Function.comp_apply, h2, mFourier_torusProj, hκ]

/-- The `κ`-th Fourier coefficient of `f ∈ L²(Ω)` equals the `L²` inner product with the `κ`-th
basis character. -/
theorem fourierCoeffFD_eq_inner_latticeFourierBasis {Ω : Set E}
    (hΩ : IsAddFundamentalDomain L Ω volume) (f : Lp ℂ 2 (fundamentalDomainMeasure Ω))
    (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω f κ = ⟪latticeFourierBasis L hΩ κ, f⟫_ℂ := by
  rw [L2.inner_def, fourierCoeffFD_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_latticeFourierBasis L hΩ κ] with x hx
  rw [hx, RCLike.inner_apply, latticeChar_def, mul_comm]
  congr 1
  simp only [Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The representation of `f ∈ L²(Ω)` in `latticeFourierBasis L hΩ` is given by `fourierCoeffFD`. -/
@[simp]
theorem latticeFourierBasis_repr_apply {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : Lp ℂ 2 (fundamentalDomainMeasure Ω)) (κ : ZLattice.dual L) :
    (latticeFourierBasis L hΩ).repr f κ = fourierCoeffFD L Ω f κ := by
  rw [HilbertBasis.repr_apply_apply, fourierCoeffFD_eq_inner_latticeFourierBasis]

/-- **Parseval's identity** on `Ω`: for `f ∈ L²(Ω)`, the sum of squared moduli of the Fourier
coefficients equals the integral of `‖f‖²` over `Ω`. -/
theorem tsum_norm_fourierCoeffFD_sq_eq {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    {f : E → ℂ} (hf : MemLp f 2 (fundamentalDomainMeasure Ω)) :
    ∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 ∂(fundamentalDomainMeasure Ω) := by
  let g := hf.toLp f
  have hcoeff : ∀ κ : ZLattice.dual L, fourierCoeffFD L Ω f κ =
      (latticeFourierBasis L hΩ).repr g κ := fun κ ↦ by
    rw [latticeFourierBasis_repr_apply]
    exact fourierCoeffFD_congr_ae hf.coeFn_toLp.symm κ
  simp_rw [hcoeff]
  have hnorm_sq : ∑' κ : ZLattice.dual L, ‖(latticeFourierBasis L hΩ).repr g κ‖ ^ 2 =
      ‖(latticeFourierBasis L hΩ).repr g‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (show (0 : ℝ) < (2 : ℝ≥0∞).toReal by norm_num)
      ((latticeFourierBasis L hΩ).repr g)
    simpa [Real.rpow_two] using h.symm
  rw [hnorm_sq, LinearIsometryEquiv.norm_map, Lp.norm_def,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g),
    eLpNorm', ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by norm_num), Real.rpow_one]
  have hcongr : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(fundamentalDomainMeasure Ω) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂(fundamentalDomainMeasure Ω) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, ← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- **Plancherel's theorem** on `Ω`: for `f ∈ L²(Ω)`, the `ℓ²(L^∨)` norm of the Fourier
coefficients equals the `L²(Ω)` norm of `f`. -/
theorem eLpNorm_fourierCoeffFD_two_eq {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    {f : E → ℂ} (hf : MemLp f 2 (fundamentalDomainMeasure Ω)) :
    eLpNorm (fourierCoeffFD L Ω f) 2 Measure.count =
      eLpNorm f 2 (fundamentalDomainMeasure Ω) := by
  have : Countable (ZLattice.dual L) := countable_lattice (ZLattice.dual L)
  have hm : AEStronglyMeasurable (fourierCoeffFD L Ω f) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hsumm : Summable (fun κ : ZLattice.dual L ↦ ‖fourierCoeffFD L Ω f κ‖ ^ 2) := by
    let g := hf.toLp f
    have hcoeff : (fun κ ↦ ‖fourierCoeffFD L Ω f κ‖ ^ 2) =
        fun κ ↦ ‖(latticeFourierBasis L hΩ).repr g κ‖ ^ 2 := funext fun κ ↦ by
      rw [latticeFourierBasis_repr_apply, fourierCoeffFD_congr_ae hf.coeFn_toLp.symm]
    rw [hcoeff]
    simpa [Real.rpow_two] using ((latticeFourierBasis L hΩ).repr g).memℓp.summable (by norm_num)
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    eLpNorm', eLpNorm', ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_count]
  have h1 : ∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑' κ : ZLattice.dual L, ‖fourierCoeffFD L Ω f κ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
    exact tsum_congr fun κ ↦ by
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(fundamentalDomainMeasure Ω) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂(fundamentalDomainMeasure Ω)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)])
  rw [h1, h2, tsum_norm_fourierCoeffFD_sq_eq L hΩ hf]

/-! ### Bounded `L²(Ω)` Fourier multipliers -/

private theorem lpTwoMul_mem_and_norm {ι : Type*} (σ : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ κ, ‖σ κ‖ ≤ C) (a : lp (fun _ : ι ↦ ℂ) 2) :
    ∃ hmem : Memℓp (fun κ ↦ σ κ * a κ) 2, ‖(⟨fun κ ↦ σ κ * a κ, hmem⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤
      C * ‖a‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun κ ↦ σ κ * a κ) 2 := by
    rw [memℓp_gen_iff h2]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun κ ↦ ?_)
      ((a.memℓp.summable h2).mul_left (C ^ (2 : ℝ≥0∞).toReal))
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    gcongr
    exact hC κ
  refine ⟨hmem, ?_⟩
  let b : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun κ ↦ σ κ * a κ, hmem⟩
  have hle : ‖b‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖a‖) ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2 b, Real.mul_rpow hC0 (norm_nonneg _), lp.norm_rpow_eq_tsum h2 a,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun κ ↦ ?_) (b.memℓp.summable h2)
      ((a.memℓp.summable h2).mul_left _)
    change ‖σ κ * a κ‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ (2 : ℝ≥0∞).toReal * ‖a κ‖ ^ (2 : ℝ≥0∞).toReal
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    gcongr
    exact hC κ
  have hpow := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ ((2 : ℝ≥0∞).toReal)⁻¹ by
    norm_num)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg hC0 (norm_nonneg _)),
    mul_inv_cancel₀ h2.ne', Real.rpow_one, Real.rpow_one] at hpow

private def lpTwoMulCLM {ι : Type*} (σ : ι → ℂ) (hσ : ∃ C, ∀ κ, ‖σ κ‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  let C : ℝ := max 0 hσ.choose
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC : ∀ κ, ‖σ κ‖ ≤ C := fun κ ↦ (hσ.choose_spec κ).trans (le_max_right _ _)
  let Lmap : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun a ↦ ⟨fun κ ↦ σ κ * a κ, (lpTwoMul_mem_and_norm σ hC0 hC a).1⟩
      map_add' := fun a b ↦ by ext κ; exact mul_add (σ κ) (a κ) (b κ)
      map_smul' := fun c a ↦ by ext κ; exact mul_left_comm (σ κ) c (a κ) }
  exact Lmap.mkContinuous C fun a ↦ (lpTwoMul_mem_and_norm σ hC0 hC a).2

/-- The bounded `L²(Ω)` Fourier multiplier with bounded symbol `σ : L^∨ → ℂ`. -/
def fourierMultiplierFD {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (σ : ZLattice.dual L → ℂ) (hσ : ∃ C, ∀ κ, ‖σ κ‖ ≤ C) :
    Lp ℂ 2 (fundamentalDomainMeasure Ω) →L[ℂ] Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
  (latticeFourierBasis L hΩ).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpTwoMulCLM σ hσ).comp
      (latticeFourierBasis L hΩ).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Action of `fourierMultiplierFD` on Fourier coefficients. -/
@[simp]
theorem fourierCoeffFD_fourierMultiplierFD {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (σ : ZLattice.dual L → ℂ) (hσ : ∃ C, ∀ κ, ‖σ κ‖ ≤ C)
    (f : Lp ℂ 2 (fundamentalDomainMeasure Ω)) (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (fourierMultiplierFD L hΩ σ hσ f) κ =
      σ κ * fourierCoeffFD L Ω f κ := by
  rw [← latticeFourierBasis_repr_apply L hΩ, fourierMultiplierFD]
  change ((latticeFourierBasis L hΩ).repr
    ((latticeFourierBasis L hΩ).repr.symm (lpTwoMulCLM σ hσ ((latticeFourierBasis L hΩ).repr f))))
    κ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change σ κ * (latticeFourierBasis L hΩ).repr f κ = _
  rw [latticeFourierBasis_repr_apply]

/-- Operator norm bound for `fourierMultiplierFD`: if `‖σ κ‖ ≤ C` for all `κ ∈ L^∨` with `0 ≤ C`,
then `‖fourierMultiplierFD L hΩ σ hσ‖ ≤ C`. -/
theorem norm_fourierMultiplierFD_le {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (σ : ZLattice.dual L → ℂ) (hσ : ∃ C, ∀ κ, ‖σ κ‖ ≤ C) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ κ, ‖σ κ‖ ≤ C) :
    ‖fourierMultiplierFD L hΩ σ hσ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦ ?_
  have hrep : (latticeFourierBasis L hΩ).repr (fourierMultiplierFD L hΩ σ hσ f) =
      ⟨fun κ ↦ σ κ * (latticeFourierBasis L hΩ).repr f κ,
        (lpTwoMul_mem_and_norm σ hC0 hC ((latticeFourierBasis L hΩ).repr f)).1⟩ := by
    ext κ
    simp [latticeFourierBasis_repr_apply]
  calc
    ‖fourierMultiplierFD L hΩ σ hσ f‖
      = ‖(latticeFourierBasis L hΩ).repr (fourierMultiplierFD L hΩ σ hσ f)‖ :=
        ((latticeFourierBasis L hΩ).repr.norm_map _).symm
    _ ≤ C * ‖(latticeFourierBasis L hΩ).repr f‖ := by
        rw [hrep]
        exact (lpTwoMul_mem_and_norm σ hC0 hC ((latticeFourierBasis L hΩ).repr f)).2
    _ = C * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

end HilbertBasis

end MeasureTheoryFD

end PaperLib.MeasureTheory
