/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Riesz `s`-Potentials, Riesz `s`-Energies, and Capacitary Hausdorff Dimension

This module develops the measure-theoretic potential theory of Riesz `s`-potentials
`rieszPotentialMeasure s μ x = ∫⁻ y, edist x y ^ (-s) ∂μ` and Riesz `s`-energies
`rieszEnergy s μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ` on extended metric and pseudometric
measure spaces, culminating in the capacitary characterization of Hausdorff dimension for analytic
(Souslin), Borel, and compact subsets of Euclidean space.

## Main declarations

* `MeasureTheory.rieszPotentialMeasure`: the Riesz `s`-potential `x ↦ ∫⁻ y, edist x y ^ (-s) ∂μ`
  of a measure `μ` on a pseudo-extended-metric space, valued in `ℝ≥0∞`.
* `MeasureTheory.rieszEnergy`: the Riesz `s`-energy `∫⁻ x, rieszPotentialMeasure s μ x ∂μ` of a
  measure `μ`, valued in `ℝ≥0∞`.
* `MeasureTheory.rieszEnergy_eq_lintegral_prod`: Tonelli product-measure representation
  `rieszEnergy s μ = ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ)`.
* `MeasureTheory.rieszEnergy_map_le_of_antilipschitzWith`,
  `MeasureTheory.rieszEnergy_map_isometry`: quantitative pushforward bound along anti-Lipschitz
  maps and exact invariance along measurable isometries.
* `MeasureTheory.nullSingletonClass_of_rieszEnergy_lt_top`: any Borel measure with finite
  `s`-energy for `0 < s` is atomless (`NullSingletonClass μ`).
* `MeasureTheory.rieszPotentialMeasure_eq_lintegral_closedEBall`,
  `MeasureTheory.rieszPotentialMeasure_eq_lintegral_eball`: Cavalieri / layer-cake representations
  `rieszPotentialMeasure s μ x = s ∫_{(0, ∞)} r ^ (-s - 1) μ(B(x, r)) dr` for arbitrary measures
  without finiteness or separability hypotheses.
* `MeasureTheory.IsFrostmanMeasure.rieszPotentialMeasure_le`,
  `MeasureTheory.IsFrostmanMeasure.rieszEnergy_le`,
  `MeasureTheory.IsFrostmanMeasure.rieszPotentialMeasure_lt_top`,
  `MeasureTheory.IsFrostmanMeasure.rieszEnergy_lt_top`: quantitative Frostman upper bounds and
  finiteness of `s`-potentials and `s`-energies for all `0 ≤ s < α`.
* `MeasureTheory.hausdorffMeasure_ne_zero_of_rieszEnergy_lt_top`,
  `MeasureTheory.ofReal_le_dimH_of_rieszEnergy_lt_top`: positive `s`-Hausdorff measure and
  Hausdorff dimension lower bound `s ≤ dimH F` for arbitrary subsets `F` supporting a nonzero
  finite Borel measure of finite `s`-energy.
* `MeasureTheory.exists_measure_rieszEnergy_lt_top_of_analyticSet_of_hausdorffMeasure_pos`,
  `MeasureTheory.exists_measure_rieszEnergy_lt_top_of_analyticSet_of_lt_dimH`: existence of
  nonzero finite Borel measures supported on an analytic set `E ⊆ ℝⁿ` with finite `s`-energy
  whenever `0 < μH[α] E` (`s < α`) or `s < dimH E`.
* `MeasureTheory.dimH_eq_iSup_rieszEnergy_of_analyticSet`,
  `MeasureTheory.dimH_eq_iSup_rieszEnergy_of_measurableSet`,
  `MeasureTheory.dimH_eq_iSup_rieszEnergy_of_isCompact`: exact capacitary characterization of
  Hausdorff dimension for analytic, Borel, and compact sets in `EuclideanSpace ℝ (Fin n)`.
* `MeasureTheory.rieszEnergy_volume_restrict_Icc_lt_top_iff`: exact phase transition
  `rieszEnergy s (volume.restrict (Set.Icc (0 : ℝ) 1)) < ⊤ ↔ s < 1` for `0 ≤ s`, witnessing both
  convergence for `s < 1` and critical-exponent divergence at `s = 1 = dimH [0, 1]`.

## Source correspondence

* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press (1995),
  Chapter 8: Riesz `s`-potentials and `s`-energies (§8.5, Eq. (8.4), pp. 109–110), energy lower
  bounds on Hausdorff measure and dimension (Theorem 8.7(1), p. 109), and the capacitary
  characterization of Hausdorff dimension for Borel and Suslin sets via Frostman's lemma
  (Theorem 8.9, p. 112).
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Univ. Press (2015),
  §2.5 (Theorems 2.8–2.9, pp. 23–25).

## References

* Benjamin B. Bruce, Malabika Pramanik, *Two-point patterns determined by curves*,
  arXiv:2304.02882 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal
open Metric Set Filter

namespace MeasureTheory

/-! ### Riesz `s`-potentials and `s`-energies on pseudo-extended-metric spaces -/

section Definitions

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The Riesz `s`-potential of a measure `μ` on a pseudo-extended-metric space `X` at `x : X`,
defined in `ℝ≥0∞` by `rieszPotentialMeasure s μ x = ∫⁻ y, edist x y ^ (-s) ∂μ`. -/
noncomputable def rieszPotentialMeasure (s : ℝ) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, edist x y ^ (-s) ∂μ

/-- Explicit integral unfolding of `rieszPotentialMeasure`. -/
theorem rieszPotentialMeasure_def (s : ℝ) (μ : Measure X) (x : X) :
    rieszPotentialMeasure s μ x = ∫⁻ y, edist x y ^ (-s) ∂μ := by
  rfl

/-- The Riesz `s`-energy of a measure `μ` on a pseudo-extended-metric space `X`, defined in `ℝ≥0∞`
by `rieszEnergy s μ = ∫⁻ x, rieszPotentialMeasure s μ x ∂μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ`. -/
noncomputable def rieszEnergy (s : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotentialMeasure s μ x ∂μ

/-- Explicit potential-integral unfolding of `rieszEnergy`. -/
theorem rieszEnergy_def (s : ℝ) (μ : Measure X) :
    rieszEnergy s μ = ∫⁻ x, rieszPotentialMeasure s μ x ∂μ := by
  rfl

/-- Iterated double-integral unfolding of `rieszEnergy`. -/
theorem rieszEnergy_eq_lintegral_lintegral (s : ℝ) (μ : Measure X) :
    rieszEnergy s μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by
  rfl

/-- Restricting `μ` to a subset `F` turns `rieszEnergy` into the double set Lebesgue integral
over `F × F`. -/
theorem rieszEnergy_restrict_eq_setLIntegral (s : ℝ) (μ : Measure X) (F : Set X) :
    rieszEnergy s (μ.restrict F) = ∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ := by
  rfl

@[simp, grind =]
theorem rieszPotentialMeasure_zero_measure (s : ℝ) (x : X) :
    rieszPotentialMeasure s (0 : Measure X) x = 0 := by
  simp [rieszPotentialMeasure_def]

@[simp, grind =]
theorem rieszPotentialMeasure_zero_exp (μ : Measure X) (x : X) :
    rieszPotentialMeasure 0 μ x = μ univ := by
  simp [rieszPotentialMeasure_def]

theorem rieszPotentialMeasure_mono_measure {s : ℝ} {μ ν : Measure X} (h : μ ≤ ν) (x : X) :
    rieszPotentialMeasure s μ x ≤ rieszPotentialMeasure s ν x := by
  rw [rieszPotentialMeasure_def, rieszPotentialMeasure_def]
  exact lintegral_mono' h le_rfl

theorem rieszPotentialMeasure_add (s : ℝ) (μ ν : Measure X) (x : X) :
    rieszPotentialMeasure s (μ + ν) x =
      rieszPotentialMeasure s μ x + rieszPotentialMeasure s ν x := by
  rw [rieszPotentialMeasure_def, lintegral_add_measure, ← rieszPotentialMeasure_def,
    ← rieszPotentialMeasure_def]

@[simp, grind =]
theorem rieszPotentialMeasure_smul (s : ℝ) (c : ℝ≥0∞) (μ : Measure X) (x : X) :
    rieszPotentialMeasure s (c • μ) x = c * rieszPotentialMeasure s μ x := by
  rw [rieszPotentialMeasure_def, lintegral_smul_measure, smul_eq_mul, ← rieszPotentialMeasure_def]

@[simp, grind =]
theorem rieszPotentialMeasure_nnreal_smul (s : ℝ) (c : ℝ≥0) (μ : Measure X) (x : X) :
    rieszPotentialMeasure s (c • μ) x = (c : ℝ≥0∞) * rieszPotentialMeasure s μ x := by
  change rieszPotentialMeasure s ((c : ℝ≥0∞) • μ) x = _
  exact rieszPotentialMeasure_smul s (c : ℝ≥0∞) μ x

@[simp, grind =]
theorem rieszPotentialMeasure_dirac [OpensMeasurableSpace X] (s : ℝ) (y x : X) :
    rieszPotentialMeasure s (Measure.dirac y) x = edist x y ^ (-s) := by
  rw [rieszPotentialMeasure_def, lintegral_dirac' y (by fun_prop)]

@[simp, grind =]
theorem rieszEnergy_zero_measure (s : ℝ) :
    rieszEnergy s (0 : Measure X) = 0 := by
  simp [rieszEnergy_def]

@[simp, grind =]
theorem rieszEnergy_zero_exp (μ : Measure X) :
    rieszEnergy 0 μ = μ univ ^ 2 := by
  simp [rieszEnergy_def, sq]

theorem rieszEnergy_mono_measure {s : ℝ} {μ ν : Measure X} (h : μ ≤ ν) :
    rieszEnergy s μ ≤ rieszEnergy s ν := by
  rw [rieszEnergy_def, rieszEnergy_def]
  exact (lintegral_mono fun x ↦ rieszPotentialMeasure_mono_measure h x).trans
    (lintegral_mono' h le_rfl)

theorem rieszEnergy_restrict_le (s : ℝ) (μ : Measure X) (F : Set X) :
    rieszEnergy s (μ.restrict F) ≤ rieszEnergy s μ :=
  rieszEnergy_mono_measure Measure.restrict_le_self

theorem rieszEnergy_smul_of_ne_top (s : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure X) :
    rieszEnergy s (c • μ) = c ^ 2 * rieszEnergy s μ := by
  rw [rieszEnergy_def, lintegral_smul_measure, smul_eq_mul]
  simp_rw [rieszPotentialMeasure_smul]
  rw [lintegral_const_mul' c _ hc, ← rieszEnergy_def, ← mul_assoc, ← sq]

@[simp, grind =]
theorem rieszEnergy_nnreal_smul (s : ℝ) (c : ℝ≥0) (μ : Measure X) :
    rieszEnergy s (c • μ) = (c : ℝ≥0∞) ^ 2 * rieszEnergy s μ := by
  change rieszEnergy s ((c : ℝ≥0∞) • μ) = _
  exact rieszEnergy_smul_of_ne_top s ENNReal.coe_ne_top μ

@[simp, grind =]
theorem rieszEnergy_dirac_of_pos [OpensMeasurableSpace X] {s : ℝ} (hs : 0 < s) (x : X) :
    rieszEnergy s (Measure.dirac x) = ⊤ := by
  rw [rieszEnergy_def]
  simp_rw [rieszPotentialMeasure_dirac]
  rw [lintegral_dirac' x (by fun_prop)]
  simp [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]

@[simp, grind =]
theorem rieszEnergy_dirac_of_neg [OpensMeasurableSpace X] {s : ℝ} (hs : s < 0) (x : X) :
    rieszEnergy s (Measure.dirac x) = 0 := by
  rw [rieszEnergy_def]
  simp_rw [rieszPotentialMeasure_dirac]
  rw [lintegral_dirac' x (by fun_prop)]
  simp [ENNReal.zero_rpow_of_pos (neg_pos.mpr hs)]

end Definitions

/-! ### Measurability, product representation, and metric pushforward properties -/

section ProductAndPushforward

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- On a second-countable space with measurable open sets, the Riesz `s`-potential of any
`s`-finite measure is Borel measurable. -/
@[fun_prop]
theorem measurable_rieszPotentialMeasure [OpensMeasurableSpace X] [SecondCountableTopology X]
    (s : ℝ) (μ : Measure X) [SFinite μ] :
    Measurable (rieszPotentialMeasure s μ) := by
  have hker : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-s) :=
    (ENNReal.continuous_rpow_const).measurable.comp measurable_edist
  rw [funext (rieszPotentialMeasure_def s μ)]
  exact hker.lintegral_prod_right'

/-- Tonelli representation of `rieszEnergy s μ` as a single integral against `μ.prod μ`. -/
theorem rieszEnergy_eq_lintegral_prod [OpensMeasurableSpace X] [SecondCountableTopology X]
    (s : ℝ) (μ : Measure X) [SFinite μ] :
    rieszEnergy s μ = ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
  have hker : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-s) :=
    (ENNReal.continuous_rpow_const).measurable.comp measurable_edist
  rw [rieszEnergy_eq_lintegral_lintegral]
  exact lintegral_lintegral hker.aemeasurable

@[simp, grind =]
theorem rieszEnergy_smul [OpensMeasurableSpace X] [SecondCountableTopology X]
    (s : ℝ) (c : ℝ≥0∞) (μ : Measure X) [SFinite μ] :
    rieszEnergy s (c • μ) = c ^ 2 * rieszEnergy s μ := by
  rw [rieszEnergy_def, lintegral_smul_measure, smul_eq_mul]
  simp_rw [rieszPotentialMeasure_smul]
  rw [lintegral_const_mul c (measurable_rieszPotentialMeasure s μ), ← rieszEnergy_def,
    ← mul_assoc, ← sq]

omit [MeasurableSpace X] in
private lemma edist_rpow_neg_le_of_antilipschitzWith {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} (hK : 0 < K) {s : ℝ} (hs : 0 ≤ s) {f : X → Y} (hf : AntilipschitzWith K f)
    (x y : X) :
    edist (f x) (f y) ^ (-s) ≤ (K : ℝ≥0∞) ^ s * edist x y ^ (-s) := by
  have hk0 : (K : ℝ≥0∞) ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hK) ENNReal.coe_ne_top).ne'
  have hktop : (K : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top
  have hpow : edist x y ^ s ≤ (K : ℝ≥0∞) ^ s * edist (f x) (f y) ^ s := by
    calc edist x y ^ s
        ≤ ((K : ℝ≥0∞) * edist (f x) (f y)) ^ s := ENNReal.rpow_le_rpow (hf x y) hs
      _ = (K : ℝ≥0∞) ^ s * edist (f x) (f y) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs
  have hinv : ((K : ℝ≥0∞) ^ s)⁻¹ * (edist (f x) (f y) ^ s)⁻¹ ≤ (edist x y ^ s)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl hk0) (Or.inl hktop)]
    exact ENNReal.inv_le_inv.mpr hpow
  calc edist (f x) (f y) ^ (-s)
      = ((K : ℝ≥0∞) ^ s * ((K : ℝ≥0∞) ^ s)⁻¹) * (edist (f x) (f y) ^ s)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hk0 hktop, one_mul, ENNReal.rpow_neg]
    _ = (K : ℝ≥0∞) ^ s * (((K : ℝ≥0∞) ^ s)⁻¹ * (edist (f x) (f y) ^ s)⁻¹) := mul_assoc _ _ _
    _ ≤ (K : ℝ≥0∞) ^ s * (edist x y ^ s)⁻¹ := mul_le_mul_right hinv _
    _ = (K : ℝ≥0∞) ^ s * edist x y ^ (-s) := by rw [ENNReal.rpow_neg]

/-- Pushing forward an `s`-finite measure along a measurable `K`-anti-Lipschitz map (`0 < K`,
`0 ≤ s`) scales Riesz `s`-energy by at most `K ^ s`. -/
theorem rieszEnergy_map_le_of_antilipschitzWith {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {K : ℝ≥0} (hK : 0 < K) {s : ℝ} (hs : 0 ≤ s) {f : X → Y}
    (hf_meas : Measurable f) (hf_anti : AntilipschitzWith K f) (μ : Measure X) [SFinite μ] :
    rieszEnergy s (μ.map f) ≤ (K : ℝ≥0∞) ^ s * rieszEnergy s μ := by
  have hpot_eq : ∀ z : Y,
      rieszPotentialMeasure s (μ.map f) z = ∫⁻ y, edist z (f y) ^ (-s) ∂μ := fun z ↦ by
    rw [rieszPotentialMeasure_def]
    exact lintegral_map (by fun_prop) hf_meas
  have hpot_meas : Measurable (rieszPotentialMeasure s (μ.map f)) := by
    rw [funext hpot_eq]
    have hker : Measurable fun p : Y × X ↦ edist p.1 (f p.2) ^ (-s) :=
      (ENNReal.continuous_rpow_const).measurable.comp
        (measurable_edist.comp (measurable_fst.prodMk (hf_meas.comp measurable_snd)))
    exact hker.lintegral_prod_right'
  rw [rieszEnergy_def, lintegral_map hpot_meas hf_meas]
  simp_rw [hpot_eq]
  calc ∫⁻ x, ∫⁻ y, edist (f x) (f y) ^ (-s) ∂μ ∂μ
      ≤ ∫⁻ x, ∫⁻ y, (K : ℝ≥0∞) ^ s * edist x y ^ (-s) ∂μ ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦
          edist_rpow_neg_le_of_antilipschitzWith hK hs hf_anti x y
    _ = (K : ℝ≥0∞) ^ s * rieszEnergy s μ := by
        have hktop : (K : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top
        simp_rw [lintegral_const_mul' _ _ hktop, ← rieszEnergy_eq_lintegral_lintegral]

/-- Pushing forward an `s`-finite measure along a measurable isometry preserves Riesz `s`-energy
for every exponent `s : ℝ`. -/
theorem rieszEnergy_map_isometry {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    (s : ℝ) {f : X → Y} (hf_meas : Measurable f) (hf_iso : Isometry f)
    (μ : Measure X) [SFinite μ] :
    rieszEnergy s (μ.map f) = rieszEnergy s μ := by
  have hpot_eq : ∀ z : Y,
      rieszPotentialMeasure s (μ.map f) z = ∫⁻ y, edist z (f y) ^ (-s) ∂μ := fun z ↦ by
    rw [rieszPotentialMeasure_def]
    exact lintegral_map (by fun_prop) hf_meas
  have hpot_meas : Measurable (rieszPotentialMeasure s (μ.map f)) := by
    rw [funext hpot_eq]
    have hker : Measurable fun p : Y × X ↦ edist p.1 (f p.2) ^ (-s) :=
      (ENNReal.continuous_rpow_const).measurable.comp
        (measurable_edist.comp (measurable_fst.prodMk (hf_meas.comp measurable_snd)))
    exact hker.lintegral_prod_right'
  rw [rieszEnergy_def, lintegral_map hpot_meas hf_meas]
  simp_rw [hpot_eq, hf_iso.edist_eq, ← rieszEnergy_eq_lintegral_lintegral]

end ProductAndPushforward

/-! ### Atomic obstruction and Cavalieri / layer-cake representations -/

section LayerCakeAndFrostman

/-- Any Borel measure on an extended metric space with finite `s`-energy for `0 < s` is atomless
(`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_rieszEnergy_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : 0 < s) {μ : Measure X} (hE : rieszEnergy s μ < ⊤) :
    NullSingletonClass μ := by
  constructor
  intro x
  by_contra hx
  have hpot_top : rieszPotentialMeasure s μ x = ⊤ := by
    rw [rieszPotentialMeasure_def]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * μ {x} := (ENNReal.top_mul hx).symm
      _ = ∫⁻ _ in ({x} : Set X), ⊤ ∂μ := (setLIntegral_const ({x} : Set X) ⊤).symm
      _ ≤ ∫⁻ y in ({x} : Set X), edist x y ^ (-s) ∂μ := by
          refine setLIntegral_mono' (measurableSet_singleton x) fun y hy ↦ ?_
          rw [mem_singleton_iff.mp hy, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
      _ ≤ ∫⁻ y, edist x y ^ (-s) ∂μ := setLIntegral_le_lintegral _ _
  have hE_top : rieszEnergy s μ = ⊤ := by
    rw [rieszEnergy_def]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * μ {x} := (ENNReal.top_mul hx).symm
      _ = ∫⁻ _ in ({x} : Set X), ⊤ ∂μ := (setLIntegral_const ({x} : Set X) ⊤).symm
      _ ≤ ∫⁻ z in ({x} : Set X), rieszPotentialMeasure s μ z ∂μ := by
          refine setLIntegral_mono' (measurableSet_singleton x) fun z hz ↦ ?_
          rw [mem_singleton_iff.mp hz, hpot_top]
      _ ≤ ∫⁻ z, rieszPotentialMeasure s μ z ∂μ := setLIntegral_le_lintegral _ _
  exact hE.ne hE_top

/-- For an atomless `SFinite` measure `μ` (`[NullSingletonClass μ]`) on a second-countable extended
metric space with measurable open sets, the diagonal `{p : X × X | p.1 = p.2}` is `(μ.prod μ)`-null
and `rieszEnergy s μ` equals the off-diagonal integral over `{p : X × X | p.1 ≠ p.2}`. -/
theorem rieszEnergy_eq_setLIntegral_ne_of_nullSingletonClass {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (s : ℝ)
    (μ : Measure X) [SFinite μ] [NullSingletonClass μ] :
    rieszEnergy s μ = ∫⁻ p in {p : X × X | p.1 ≠ p.2}, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
  have hm_diag : MeasurableSet {p : X × X | p.1 = p.2} := by
    have heq : {p : X × X | p.1 = p.2} = (fun p : X × X ↦ edist p.1 p.2) ⁻¹' {(0 : ℝ≥0∞)} := by
      ext p; simp
    rw [heq]
    exact measurable_edist (measurableSet_singleton 0)
  have hnull : (μ.prod μ) {p : X × X | p.1 ≠ p.2}ᶜ = 0 := by
    have hcompl : {p : X × X | p.1 ≠ p.2}ᶜ = {p : X × X | p.1 = p.2} := by ext p; simp
    rw [hcompl, Measure.prod_apply hm_diag]
    have hzero : ∀ x : X, μ (Prod.mk x ⁻¹' {p : X × X | p.1 = p.2}) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' {p : X × X | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hpre, measure_singleton]
    simp_rw [hzero]
    simp
  rw [rieszEnergy_eq_lintegral_prod, ← setLIntegral_univ]
  exact setLIntegral_congr (ae_eq_univ.mpr hnull).symm

private lemma lintegral_Ioi_s_mul_rpow_neg_sub_one {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    ∫⁻ r in Ioi d, ENNReal.ofReal (s * r ^ (-s - 1)) = ENNReal.ofReal (d ^ (-s)) := by
  have hlt : -s - 1 < -1 := by linarith
  have hint : IntegrableOn (fun r : ℝ ↦ s * r ^ (-s - 1)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt hlt hd).const_mul s
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi d)] fun r : ℝ ↦ s * r ^ (-s - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hs.le (Real.rpow_nonneg (hd.trans hr).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hlt hd]
  have hs' : -s - 1 + 1 = -s := by ring
  rw [hs']
  field_simp [hs.ne']

private lemma lintegral_Ioi_zero_s_mul_rpow_neg_sub_one {s : ℝ} (hs : 0 < s) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (s * r ^ (-s - 1)) = ⊤ := by
  by_contra hne
  have hlt_top : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (s * r ^ (-s - 1)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hm : AEMeasurable (fun r : ℝ ↦ s * r ^ (-s - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
    (ContinuousOn.aestronglyMeasurable
      (fun r hr ↦ ContinuousAt.continuousWithinAt <|
        continuousAt_const.mul
          (Real.continuousAt_rpow_const r (-s - 1) (Or.inl (mem_Ioi.mp hr).ne')))
      measurableSet_Ioi).aemeasurable
  have hint : IntegrableOn (fun r : ℝ ↦ s * r ^ (-s - 1)) (Ioi (0 : ℝ)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hlt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg hs.le (Real.rpow_nonneg (mem_Ioi.mp hr).le _)
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (-s - 1)) (Ioi (0 : ℝ)) := by
    simpa [IntegrableOn, inv_mul_cancel_left₀ hs.ne'] using hint.const_mul s⁻¹
  exact not_integrableOn_Ioi_rpow (-s - 1) hint_rpow

private lemma lintegral_indicator_closedEBall_eq_rpow {s : ℝ} (hs : 0 < s) (a : ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ),
      {r : ℝ | a ≤ ENNReal.ofReal r}.indicator (fun r ↦ ENNReal.ofReal (s * r ^ (-s - 1))) r =
        a ^ (-s) := by
  rcases eq_or_ne a ⊤ with rfl | hatop
  · have hemp : ∀ r : ℝ, ¬ ((⊤ : ℝ≥0∞) ≤ ENNReal.ofReal r) := fun r h ↦
      ENNReal.ofReal_ne_top (top_unique h)
    simp [hemp, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs)]
  rcases eq_or_ne a 0 with rfl | ha0
  · have hmem : ∀ r : ℝ, r ∈ {r' : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal r'} :=
      fun r ↦ show (0 : ℝ≥0∞) ≤ ENNReal.ofReal r from zero_le
    have hind : (fun r : ℝ ↦ {r' : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal r'}.indicator
        (fun r' ↦ ENNReal.ofReal (s * r' ^ (-s - 1))) r) =
        fun r : ℝ ↦ ENNReal.ofReal (s * r ^ (-s - 1)) :=
      funext fun r ↦ indicator_of_mem (hmem r) _
    rw [hind, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
    exact lintegral_Ioi_zero_s_mul_rpow_neg_sub_one hs
  · set d := a.toReal
    have hd : 0 < d := ENNReal.toReal_pos ha0 hatop
    have ha_eq : a = ENNReal.ofReal d := (ENNReal.ofReal_toReal hatop).symm
    have hset : Ioi (0 : ℝ) ∩ {r : ℝ | a ≤ ENNReal.ofReal r} = Ici d := by
      ext r
      change (0 < r ∧ a ≤ ENNReal.ofReal r) ↔ d ≤ r
      rw [ha_eq]
      exact ⟨fun ⟨hr, hdr⟩ ↦ (ENNReal.ofReal_le_ofReal_iff hr.le).mp hdr,
        fun hdr ↦ ⟨hd.trans_le hdr, ENNReal.ofReal_le_ofReal hdr⟩⟩
    rw [lintegral_indicator (measurableSet_le measurable_const ENNReal.measurable_ofReal),
      Measure.restrict_restrict (measurableSet_le measurable_const ENNReal.measurable_ofReal),
      inter_comm, hset, ← restrict_Ioi_eq_restrict_Ici,
      lintegral_Ioi_s_mul_rpow_neg_sub_one hs hd, ha_eq, ENNReal.ofReal_rpow_of_pos hd]

private lemma lintegral_indicator_eball_eq_rpow {s : ℝ} (hs : 0 < s) (a : ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ),
      {r : ℝ | a < ENNReal.ofReal r}.indicator (fun r ↦ ENNReal.ofReal (s * r ^ (-s - 1))) r =
        a ^ (-s) := by
  rw [← lintegral_indicator_closedEBall_eq_rpow hs a]
  rcases eq_or_ne a ⊤ with rfl | hatop
  · congr with r
    have h1 : r ∉ {r' : ℝ | (⊤ : ℝ≥0∞) < ENNReal.ofReal r'} :=
      fun (h : (⊤ : ℝ≥0∞) < ENNReal.ofReal r) ↦ (not_lt_of_ge le_top) h
    have h2 : r ∉ {r' : ℝ | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal r'} :=
      fun h ↦ ENNReal.ofReal_ne_top (top_unique h)
    rw [indicator_of_notMem h1, indicator_of_notMem h2]
  rcases eq_or_ne a 0 with rfl | ha0
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hpos : r ∈ {r' : ℝ | (0 : ℝ≥0∞) < ENNReal.ofReal r'} := ENNReal.ofReal_pos.mpr hr
    have hnn : r ∈ {r' : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal r'} :=
      show (0 : ℝ≥0∞) ≤ ENNReal.ofReal r from zero_le
    rw [indicator_of_mem hpos, indicator_of_mem hnn]
  · set d := a.toReal
    have hd_pos : 0 < d := ENNReal.toReal_pos ha0 hatop
    have ha_eq : a = ENNReal.ofReal d := (ENNReal.ofReal_toReal hatop).symm
    have hae_vol : ∀ᵐ r : ℝ ∂volume, r ≠ d := by
      rw [ae_iff]
      have hsub : {r : ℝ | ¬ r ≠ d} = {d} := by ext r; simp
      rw [hsub]
      exact Real.volume_singleton
    have hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ≠ d := ae_restrict_of_ae hae_vol
    refine lintegral_congr_ae (hae.mono fun r hrd ↦ ?_)
    have hr_iff : (a < ENNReal.ofReal r) ↔ (a ≤ ENNReal.ofReal r) := by
      rw [ha_eq]
      by_cases hr0 : 0 < r
      · rw [ENNReal.ofReal_lt_ofReal_iff hr0, ENNReal.ofReal_le_ofReal_iff hr0.le]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hrd.symm⟩
      · have hle0 : r ≤ 0 := not_lt.mp hr0
        rw [ENNReal.ofReal_of_nonpos hle0]
        exact ⟨fun h ↦ False.elim ((not_lt_of_ge bot_le) h),
          fun h ↦ False.elim ((ENNReal.ofReal_pos.mpr hd_pos).ne' (le_antisymm h bot_le))⟩
    by_cases hlt : a < ENNReal.ofReal r
    · rw [indicator_of_mem hlt, indicator_of_mem (hr_iff.mp hlt)]
    · rw [indicator_of_notMem hlt, indicator_of_notMem (mt hr_iff.mpr hlt)]

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma rieszPotentialMeasure_eq_lintegral_closedEBall_of_sFinite
    {s : ℝ} (hs : 0 < s) (μ : Measure X) [SFinite μ] (x : X) :
    rieszPotentialMeasure s μ x =
      ENNReal.ofReal s *
        ∫⁻ r in Ioi (0 : ℝ),
          μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
  have hm_set : MeasurableSet {p : X × ℝ | edist x p.1 ≤ ENNReal.ofReal p.2} :=
    measurableSet_le (measurable_edist_right.comp measurable_fst)
      (ENNReal.measurable_ofReal.comp measurable_snd)
  have hm_fun : Measurable fun p : X × ℝ ↦ ENNReal.ofReal (s * p.2 ^ (-s - 1)) :=
    ENNReal.measurable_ofReal.comp <|
      measurable_const.mul (measurable_snd.pow_const (-s - 1))
  let F : X → ℝ → ℝ≥0∞ := fun y r ↦
    {r' : ℝ | edist x y ≤ ENNReal.ofReal r'}.indicator
      (fun r' ↦ ENNReal.ofReal (s * r' ^ (-s - 1))) r
  have hmF : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F =
        {p : X × ℝ | edist x p.1 ≤ ENNReal.ofReal p.2}.indicator
          (fun p ↦ ENNReal.ofReal (s * p.2 ^ (-s - 1))) := by
      ext ⟨y, r⟩
      by_cases h : edist x y ≤ ENNReal.ofReal r <;> simp [F, h]
    rw [heq]
    exact hm_fun.indicator hm_set
  rw [rieszPotentialMeasure_def]
  calc ∫⁻ y, edist x y ^ (-s) ∂μ
      = ∫⁻ y, (∫⁻ r in Ioi (0 : ℝ), F y r) ∂μ :=
        lintegral_congr fun y ↦ (lintegral_indicator_closedEBall_eq_rpow hs (edist x y)).symm
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y, F y r ∂μ :=
        lintegral_lintegral_swap hmF.aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal s *
            (μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        have hF_y : (fun y : X ↦ F y r) =
            (Metric.closedEBall x (ENNReal.ofReal r)).indicator
              (fun _ ↦ ENNReal.ofReal (s * r ^ (-s - 1))) := by
          ext y
          have hmem_iff : (edist x y ≤ ENNReal.ofReal r) ↔
              y ∈ Metric.closedEBall x (ENNReal.ofReal r) := by
            rw [Metric.mem_closedEBall, edist_comm]
          by_cases hy : edist x y ≤ ENNReal.ofReal r
          · rw [show F y r = ENNReal.ofReal (s * r ^ (-s - 1)) from indicator_of_mem hy _,
              indicator_of_mem (hmem_iff.mp hy)]
          · rw [show F y r = 0 from indicator_of_notMem hy _,
              indicator_of_notMem (mt hmem_iff.mpr hy)]
        rw [hF_y, lintegral_indicator Metric.isClosed_closedEBall.measurableSet,
          setLIntegral_const, ENNReal.ofReal_mul hs.le]
        ring
    _ = ENNReal.ofReal s *
          ∫⁻ r in Ioi (0 : ℝ),
            μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma mul_lintegral_Ioi_eq_top_of_top {s : ℝ} (hs : 0 < s) {g : ℝ≥0∞ → ℝ≥0∞}
    (hmono : Monotone g) {n : ℕ} (hn : g (n + 1 : ℝ≥0∞) = ⊤) :
    ENNReal.ofReal s *
      ∫⁻ r in Ioi (0 : ℝ), g (ENNReal.ofReal r) * ENNReal.ofReal (r ^ (-s - 1)) = ⊤ := by
  have hsub : Ioc ((n : ℝ) + 1) ((n : ℝ) + 2) ⊆ Ioi (0 : ℝ) := fun r hr ↦ by
    have hr1 := (mem_Ioc.mp hr).1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mem_Ioi.mpr (by linarith)
  have hvol : volume (Ioc ((n : ℝ) + 1) ((n : ℝ) + 2)) ≠ 0 := by
    rw [Real.volume_Ioc]; norm_num
  have hinner : ∫⁻ r in Ioi (0 : ℝ), g (ENNReal.ofReal r) * ENNReal.ofReal (r ^ (-s - 1)) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * volume (Ioc ((n : ℝ) + 1) ((n : ℝ) + 2)) := (ENNReal.top_mul hvol).symm
      _ = ∫⁻ _ in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), ⊤ := (setLIntegral_const _ ⊤).symm
      _ ≤ ∫⁻ r in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
            g (ENNReal.ofReal r) * ENNReal.ofReal (r ^ (-s - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
          have hr_pos : 0 < r := mem_Ioi.mp (hsub hr)
          have hrad : (n + 1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
            have hcast : (n + 1 : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
                ENNReal.ofReal_natCast, ENNReal.ofReal_one]
            rw [hcast]; exact ENNReal.ofReal_le_ofReal (mem_Ioc.mp hr).1.le
          have hg_top : g (ENNReal.ofReal r) = ⊤ := top_unique (hn ▸ hmono hrad)
          rw [hg_top, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne']
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), g (ENNReal.ofReal r) * ENNReal.ofReal (r ^ (-s - 1)) :=
          lintegral_mono_set hsub
  rw [hinner, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne']

/-- **Cavalieri / layer-cake representation** of the Riesz `s`-potential (`0 < s`) in terms of
closed extended balls, valid for arbitrary measures on any pseudo-extended-metric space with
measurable open sets (without finiteness or second-countability assumptions). -/
theorem rieszPotentialMeasure_eq_lintegral_closedEBall {s : ℝ} (hs : 0 < s)
    (μ : Measure X) (x : X) :
    rieszPotentialMeasure s μ x =
      ENNReal.ofReal s *
        ∫⁻ r in Ioi (0 : ℝ),
          μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
  by_cases htop : ∃ n : ℕ, μ (Metric.closedEBall x (n + 1 : ℝ≥0∞)) = ⊤
  · obtain ⟨n, hn⟩ := htop
    have hlhs : rieszPotentialMeasure s μ x = ⊤ := by
      rw [rieszPotentialMeasure_def]
      refine top_unique ?_
      have hc0 : ((n + 1 : ℝ≥0∞) ^ (-s)) ≠ 0 := by
        refine (ENNReal.rpow_pos ?_ ?_).ne'
        · positivity
        · exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
      calc (⊤ : ℝ≥0∞)
          = ((n + 1 : ℝ≥0∞) ^ (-s)) * μ (Metric.closedEBall x (n + 1)) := by
            rw [hn, ENNReal.mul_top hc0]
        _ = ∫⁻ _ in Metric.closedEBall x (n + 1), ((n + 1 : ℝ≥0∞) ^ (-s)) ∂μ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Metric.closedEBall x (n + 1), edist x y ^ (-s) ∂μ := by
            refine setLIntegral_mono' Metric.isClosed_closedEBall.measurableSet fun y hy ↦ ?_
            rw [Metric.mem_closedEBall, edist_comm] at hy
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hy hs.le)
        _ ≤ ∫⁻ y, edist x y ^ (-s) ∂μ := setLIntegral_le_lintegral _ _
    rw [hlhs, mul_lintegral_Ioi_eq_top_of_top hs
      (fun _ _ h ↦ measure_mono (Metric.closedEBall_subset_closedEBall h)) hn]
  · push Not at htop
    let U : Set X := ⋃ n : ℕ, Metric.closedEBall x (n + 1 : ℝ≥0∞)
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedEBall.measurableSet
    let ν : Measure X := μ.restrict U
    have hν_sf : SigmaFinite ν := by
      refine ⟨⟨⟨fun n ↦ Metric.closedEBall x (n + 1 : ℝ≥0∞) ∪ Uᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
      · calc ν (Metric.closedEBall x (n + 1 : ℝ≥0∞) ∪ Uᶜ)
            ≤ ν (Metric.closedEBall x (n + 1 : ℝ≥0∞)) + ν Uᶜ := measure_union_le _ _
          _ = μ (Metric.closedEBall x (n + 1 : ℝ≥0∞) ∩ U) + μ (Uᶜ ∩ U) := by
              rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet,
                Measure.restrict_apply hU_meas.compl]
          _ ≤ μ (Metric.closedEBall x (n + 1 : ℝ≥0∞)) + 0 := by
              gcongr
              · exact inter_subset_left
              · simp
          _ < ⊤ := by simpa using lt_top_iff_ne_top.mpr (htop n)
      · ext y
        simp only [mem_iUnion, mem_union, mem_univ, iff_true]
        by_cases hyU : y ∈ U
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hyU
          exact ⟨n, Or.inl hn⟩
        · exact ⟨0, Or.inr hyU⟩
    have hpot_eq : rieszPotentialMeasure s μ x = rieszPotentialMeasure s ν x := by
      rw [rieszPotentialMeasure_def, rieszPotentialMeasure_def, ← lintegral_add_compl _ hU_meas]
      have hcompl : ∫⁻ y in Uᶜ, edist x y ^ (-s) ∂μ = 0 := by
        refine (setLIntegral_eq_zero_iff hU_meas.compl (by fun_prop)).mpr ?_
        refine Eventually.of_forall fun y hy ↦ ?_
        have htop_y : edist x y = ⊤ := by
          by_contra hlt
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt
          have hle : edist y x ≤ (n + 1 : ℝ≥0∞) := by
            rw [edist_comm]
            exact hn.le.trans le_self_add
          exact hy (mem_iUnion.mpr ⟨n, Metric.mem_closedEBall.mpr hle⟩)
        simp [htop_y, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs)]
      rw [hcompl, add_zero]
    have hball_eq : ∀ r : ℝ, 0 < r →
        μ (Metric.closedEBall x (ENNReal.ofReal r)) =
          ν (Metric.closedEBall x (ENNReal.ofReal r)) := fun r _ ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hsub : Metric.closedEBall x (ENNReal.ofReal r) ⊆ U := by
        refine Subset.trans (Metric.closedEBall_subset_closedEBall ?_)
          (subset_iUnion (fun k : ℕ ↦ Metric.closedEBall x (k + 1 : ℝ≥0∞)) n)
        calc ENNReal.ofReal r
            ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal hn.le
          _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
          _ ≤ (n + 1 : ℝ≥0∞) := le_self_add
      rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet,
        inter_eq_left.mpr hsub]
    have : SFinite ν := inferInstance
    rw [hpot_eq, rieszPotentialMeasure_eq_lintegral_closedEBall_of_sFinite hs ν x]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hball_eq r hr]

/-- **Cavalieri / layer-cake representation** of the Riesz `s`-potential (`0 < s`) in terms of open
extended balls, valid for arbitrary measures on any pseudo-extended-metric space with measurable
open sets. -/
theorem rieszPotentialMeasure_eq_lintegral_eball {s : ℝ} (hs : 0 < s)
    (μ : Measure X) (x : X) :
    rieszPotentialMeasure s μ x =
      ENNReal.ofReal s *
        ∫⁻ r in Ioi (0 : ℝ),
          μ (Metric.eball x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
  by_cases htop : ∃ n : ℕ, μ (Metric.eball x (n + 1 : ℝ≥0∞)) = ⊤
  · obtain ⟨n, hn⟩ := htop
    have hm : μ (Metric.closedEBall x (n + 1 : ℝ≥0∞)) = ⊤ :=
      top_unique (hn ▸ measure_mono Metric.eball_subset_closedEBall)
    rw [rieszPotentialMeasure_eq_lintegral_closedEBall hs μ x,
      mul_lintegral_Ioi_eq_top_of_top hs
        (fun _ _ h ↦ measure_mono (Metric.closedEBall_subset_closedEBall h)) hm,
      mul_lintegral_Ioi_eq_top_of_top hs
        (fun _ _ h ↦ measure_mono (Metric.eball_subset_eball h)) hn]
  · push Not at htop
    let U : Set X := ⋃ n : ℕ, Metric.eball x (n + 1 : ℝ≥0∞)
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun _ ↦ Metric.isOpen_eball.measurableSet
    let ν : Measure X := μ.restrict U
    have hν_sf : SigmaFinite ν := by
      refine ⟨⟨⟨fun n ↦ Metric.eball x (n + 1 : ℝ≥0∞) ∪ Uᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
      · calc ν (Metric.eball x (n + 1 : ℝ≥0∞) ∪ Uᶜ)
            ≤ ν (Metric.eball x (n + 1 : ℝ≥0∞)) + ν Uᶜ := measure_union_le _ _
          _ = μ (Metric.eball x (n + 1 : ℝ≥0∞) ∩ U) + μ (Uᶜ ∩ U) := by
              rw [Measure.restrict_apply Metric.isOpen_eball.measurableSet,
                Measure.restrict_apply hU_meas.compl]
          _ ≤ μ (Metric.eball x (n + 1 : ℝ≥0∞)) + 0 := by
              gcongr
              · exact inter_subset_left
              · simp
          _ < ⊤ := by simpa using lt_top_iff_ne_top.mpr (htop n)
      · ext y
        simp only [mem_iUnion, mem_union, mem_univ, iff_true]
        by_cases hyU : y ∈ U
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hyU
          exact ⟨n, Or.inl hn⟩
        · exact ⟨0, Or.inr hyU⟩
    have : SFinite ν := inferInstance
    have hm_set : MeasurableSet {p : X × ℝ | edist x p.1 < ENNReal.ofReal p.2} :=
      measurableSet_lt (measurable_edist_right.comp measurable_fst)
        (ENNReal.measurable_ofReal.comp measurable_snd)
    have hm_fun : Measurable fun p : X × ℝ ↦ ENNReal.ofReal (s * p.2 ^ (-s - 1)) :=
      ENNReal.measurable_ofReal.comp <|
        measurable_const.mul (measurable_snd.pow_const (-s - 1))
    let F : X → ℝ → ℝ≥0∞ := fun y r ↦
      {r' : ℝ | edist x y < ENNReal.ofReal r'}.indicator
        (fun r' ↦ ENNReal.ofReal (s * r' ^ (-s - 1))) r
    have hmF : Measurable (Function.uncurry F) := by
      have heq : Function.uncurry F =
          {p : X × ℝ | edist x p.1 < ENNReal.ofReal p.2}.indicator
            (fun p ↦ ENNReal.ofReal (s * p.2 ^ (-s - 1))) := by
        ext ⟨y, r⟩
        by_cases h : edist x y < ENNReal.ofReal r <;> simp [F, h]
      rw [heq]
      exact hm_fun.indicator hm_set
    have hpot_eq : rieszPotentialMeasure s μ x = rieszPotentialMeasure s ν x := by
      rw [rieszPotentialMeasure_def, rieszPotentialMeasure_def, ← lintegral_add_compl _ hU_meas]
      have hcompl : ∫⁻ y in Uᶜ, edist x y ^ (-s) ∂μ = 0 := by
        refine (setLIntegral_eq_zero_iff hU_meas.compl (by fun_prop)).mpr ?_
        refine Eventually.of_forall fun y hy ↦ ?_
        have htop_y : edist x y = ⊤ := by
          by_contra hlt
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt
          have hlt' : edist y x < (n + 1 : ℝ≥0∞) := by
            rw [edist_comm]
            exact hn.trans_le le_self_add
          exact hy (mem_iUnion.mpr ⟨n, Metric.mem_eball.mpr hlt'⟩)
        simp [htop_y, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs)]
      rw [hcompl, add_zero]
    rw [hpot_eq, rieszPotentialMeasure_def]
    calc ∫⁻ y, edist x y ^ (-s) ∂ν
        = ∫⁻ y, (∫⁻ r in Ioi (0 : ℝ), F y r) ∂ν :=
          lintegral_congr fun y ↦ (lintegral_indicator_eball_eq_rpow hs (edist x y)).symm
      _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y, F y r ∂ν :=
          lintegral_lintegral_swap hmF.aemeasurable
      _ = ENNReal.ofReal s *
            ∫⁻ r in Ioi (0 : ℝ),
              μ (Metric.eball x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_gt r
          have hsub : Metric.eball x (ENNReal.ofReal r) ⊆ U := by
            refine Subset.trans (Metric.eball_subset_eball ?_)
              (subset_iUnion (fun k : ℕ ↦ Metric.eball x (k + 1 : ℝ≥0∞)) n)
            calc ENNReal.ofReal r
                ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal hn.le
              _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
              _ ≤ (n + 1 : ℝ≥0∞) := le_self_add
          have hF_y : (fun y : X ↦ F y r) =
              (Metric.eball x (ENNReal.ofReal r)).indicator
                (fun _ ↦ ENNReal.ofReal (s * r ^ (-s - 1))) := by
            ext y
            have hmem_iff : (edist x y < ENNReal.ofReal r) ↔
                y ∈ Metric.eball x (ENNReal.ofReal r) := by
              rw [Metric.mem_eball, edist_comm]
            by_cases hy : edist x y < ENNReal.ofReal r
            · rw [show F y r = ENNReal.ofReal (s * r ^ (-s - 1)) from indicator_of_mem hy _,
                indicator_of_mem (hmem_iff.mp hy)]
            · rw [show F y r = 0 from indicator_of_notMem hy _,
                indicator_of_notMem (mt hmem_iff.mpr hy)]
          rw [hF_y, lintegral_indicator Metric.isOpen_eball.measurableSet, setLIntegral_const,
            Measure.restrict_apply Metric.isOpen_eball.measurableSet, inter_eq_left.mpr hsub,
            ENNReal.ofReal_mul hs.le]
          ring

/-- Quantitative pointwise upper bound on the Riesz `s`-potential of an `(α, C, r₀)`-Frostman
measure for `0 ≤ s < α` and any cutoff radius `0 < R` with `ENNReal.ofReal R ≤ r₀`:
`rieszPotentialMeasure s μ x ≤ C * (s / (α - s)) * R ^ (α - s) + μ univ * R ^ (-s)`. -/
theorem IsFrostmanMeasure.rieszPotentialMeasure_le
    {μ : Measure X} {α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C r₀)
    {s R : ℝ} (hs : 0 ≤ s) (hsα : s < α) (hR : 0 < R) (hRr₀ : ENNReal.ofReal R ≤ r₀) (x : X) :
    rieszPotentialMeasure s μ x ≤
      C * ENNReal.ofReal (s / (α - s) * R ^ (α - s)) + μ univ * ENNReal.ofReal (R ^ (-s)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [rieszPotentialMeasure_zero_exp]
  rw [rieszPotentialMeasure_eq_lintegral_closedEBall hs_pos μ x]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Ioc_disjoint_Ioi le_rfl
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj, mul_add]
  refine add_le_add ?_ ?_
  · calc ENNReal.ofReal s *
          ∫⁻ r in Ioc (0 : ℝ) R,
            μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1))
        ≤ ENNReal.ofReal s *
            ∫⁻ r in Ioc (0 : ℝ) R,
              (C * ENNReal.ofReal (r ^ α)) * ENNReal.ofReal (r ^ (-s - 1)) := by
          refine mul_le_mul_right ?_ _
          refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
          have hr_lt : ENNReal.ofReal r ≤ r₀ := (ENNReal.ofReal_le_ofReal hr.2).trans hRr₀
          have hball : μ (Metric.closedEBall x (ENNReal.ofReal r)) ≤
              C * ENNReal.ofReal (r ^ α) := by
            calc μ (Metric.closedEBall x (ENNReal.ofReal r))
                ≤ C * (ENNReal.ofReal r) ^ α := hμ.measure_closedEBall_le x hr_lt
              _ = C * ENNReal.ofReal (r ^ α) := by rw [ENNReal.ofReal_rpow_of_pos hr.1]
          exact mul_le_mul_left hball _
      _ = C * ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (s * r ^ (α - s - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ hμ.const_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          have hr_pos : 0 < r := hr.1
          have hprod : ENNReal.ofReal (r ^ α) * ENNReal.ofReal (r ^ (-s - 1)) =
              ENNReal.ofReal (r ^ (α - s - 1)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_add hr_pos]
            congr 2
            ring
          rw [mul_assoc C, hprod, mul_left_comm (ENNReal.ofReal s) C,
            ← ENNReal.ofReal_mul hs_pos.le]
      _ = C * ENNReal.ofReal (s / (α - s) * R ^ (α - s)) := by
          congr 1
          have hgt : -1 < α - s - 1 := by linarith
          have hint : IntervalIntegrable (fun r : ℝ ↦ s * r ^ (α - s - 1)) volume 0 R :=
            (intervalIntegral.intervalIntegrable_rpow' hgt).const_mul s
          have hint_on : IntegrableOn (fun r : ℝ ↦ s * r ^ (α - s - 1)) (Ioc (0 : ℝ) R) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint
          have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) R)] fun r : ℝ ↦ s * r ^ (α - s - 1) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact mul_nonneg hs_pos.le (Real.rpow_nonneg hr.1.le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
            ← intervalIntegral.integral_of_le hR.le,
            intervalIntegral.integral_const_mul, integral_rpow (Or.inl hgt)]
          congr 1
          have hexp : α - s - 1 + 1 = α - s := by ring
          have hne : α - s ≠ 0 := sub_ne_zero.mpr hsα.ne'
          rw [hexp, Real.zero_rpow hne, sub_zero]
          field_simp [hne]
  · calc ENNReal.ofReal s *
          ∫⁻ r in Ioi R,
            μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1))
        ≤ ENNReal.ofReal s *
            ∫⁻ r in Ioi R, μ univ * ENNReal.ofReal (r ^ (-s - 1)) := by
          refine mul_le_mul_right ?_ _
          exact lintegral_mono fun r ↦ mul_le_mul_left (measure_mono (subset_univ _)) _
      _ = μ univ * ∫⁻ r in Ioi R, ENNReal.ofReal (s * r ^ (-s - 1)) := by
          have hm : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-s - 1)) := by fun_prop
          rw [lintegral_const_mul (μ univ) hm, mul_left_comm (ENNReal.ofReal s) (μ univ),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [← ENNReal.ofReal_mul hs_pos.le]
      _ = μ univ * ENNReal.ofReal (R ^ (-s)) := by
          rw [lintegral_Ioi_s_mul_rpow_neg_sub_one hs_pos hR]

/-- Quantitative upper bound on the Riesz `s`-energy of an `(α, C, r₀)`-Frostman measure for
`0 ≤ s < α` and any cutoff radius `0 < R` with `ENNReal.ofReal R ≤ r₀`. -/
theorem IsFrostmanMeasure.rieszEnergy_le
    {μ : Measure X} {α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C r₀)
    {s R : ℝ} (hs : 0 ≤ s) (hsα : s < α) (hR : 0 < R) (hRr₀ : ENNReal.ofReal R ≤ r₀) :
    rieszEnergy s μ ≤
      (C * ENNReal.ofReal (s / (α - s) * R ^ (α - s)) + μ univ * ENNReal.ofReal (R ^ (-s))) *
        μ univ := by
  rw [rieszEnergy_def, ← lintegral_const]
  exact lintegral_mono fun x ↦ hμ.rieszPotentialMeasure_le hs hsα hR hRr₀ x

private lemma exists_pos_ofReal_le {r₀ : ℝ≥0∞} (hr₀ : 0 < r₀) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R ≤ r₀ := by
  rcases eq_or_ne r₀ ⊤ with rfl | htop
  · exact ⟨1, one_pos, le_top⟩
  · exact ⟨r₀.toReal, ENNReal.toReal_pos hr₀.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

/-- Every finite `(α, C, r₀)`-Frostman measure has finite Riesz `s`-potential at every point
whenever `0 ≤ s < α`. -/
theorem IsFrostmanMeasure.rieszPotentialMeasure_lt_top
    {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C r₀)
    {s : ℝ} (hs : 0 ≤ s) (hsα : s < α) (x : X) :
    rieszPotentialMeasure s μ x < ⊤ := by
  obtain ⟨R, hR, hRr₀⟩ := exists_pos_ofReal_le hμ.r₀_pos
  refine (hμ.rieszPotentialMeasure_le hs hsα hR hRr₀ x).trans_lt ?_
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hμ.const_ne_top.lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (measure_lt_top μ univ) ENNReal.ofReal_lt_top⟩

/-- Every finite `(α, C, r₀)`-Frostman measure has finite Riesz `s`-energy whenever `0 ≤ s < α`. -/
theorem IsFrostmanMeasure.rieszEnergy_lt_top
    {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ} {C r₀ : ℝ≥0∞} (hμ : IsFrostmanMeasure μ α C r₀)
    {s : ℝ} (hs : 0 ≤ s) (hsα : s < α) :
    rieszEnergy s μ < ⊤ := by
  obtain ⟨R, hR, hRr₀⟩ := exists_pos_ofReal_le hμ.r₀_pos
  refine (hμ.rieszEnergy_le hs hsα hR hRr₀).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ (measure_lt_top μ univ)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hμ.const_ne_top.lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (measure_lt_top μ univ) ENNReal.ofReal_lt_top⟩

end LayerCakeAndFrostman

/-! ### Energy lower bounds on Hausdorff measure and capacitary dimension on `ℝⁿ` -/

section CapacitaryDimension

/-- **Riesz energy lower bound on Hausdorff measure**: if a nonzero finite Borel measure `μ` on an
extended metric space `X` gives zero outer measure to `Fᶜ` (`F` need not be measurable) and has
finite `s`-energy (`0 ≤ s`), then `μH[s] F ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_rieszEnergy_lt_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} (hs : 0 ≤ s) {μ : Measure X} [IsFiniteMeasure μ] {F : Set X}
    (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0) (hE : rieszEnergy s μ < ⊤) :
    μH[s] F ≠ 0 := by
  obtain ⟨N, hFN, hN_meas, hμN⟩ := exists_measurable_superset_of_null hF
  set B : Set X := Nᶜ
  have hB_meas : MeasurableSet B := hN_meas.compl
  have hBF : B ⊆ F := fun x hx ↦ by_contra fun hxF ↦ hx (hFN hxF)
  have hμB : μ B = μ univ := by
    have huniv : μ univ = μ B + μ Bᶜ := (measure_add_measure_compl hB_meas).symm
    rw [huniv, show Bᶜ = N from compl_compl N, hμN, add_zero]
  have hB_pos : μ B ≠ 0 := hμB ▸ hμ0
  have hB_top : μ B ≠ ⊤ := measure_ne_top μ B
  have hE_B : ∫⁻ x in B, ∫⁻ y in B, edist x y ^ (-s) ∂μ ∂μ < ⊤ :=
    (rieszEnergy_restrict_le s μ B).trans_lt hE
  have hH_B : μH[s] B ≠ 0 :=
    hausdorffMeasure_ne_zero_of_lintegral_edist_rpow_lt_top hs hB_meas hB_pos hB_top hE_B
  exact fun hHF ↦ hH_B (measure_mono_null hBF hHF)

/-- **Riesz energy lower bound on Hausdorff dimension**: if a nonzero finite Borel measure `μ` on
an extended metric space `X` gives zero outer measure to `Fᶜ` and has finite `s`-energy (`0 ≤ s`),
then `ENNReal.ofReal s ≤ dimH F`. -/
theorem ofReal_le_dimH_of_rieszEnergy_lt_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} (hs : 0 ≤ s) {μ : Measure X} [IsFiniteMeasure μ] {F : Set X}
    (hμ0 : μ univ ≠ 0) (hF : μ Fᶜ = 0) (hE : rieszEnergy s μ < ⊤) :
    ENNReal.ofReal s ≤ dimH F := by
  let s₀ : ℝ≥0 := NNReal.mk s hs
  have hH : μH[(s₀ : ℝ)] F ≠ 0 :=
    hausdorffMeasure_ne_zero_of_rieszEnergy_lt_top hs hμ0 hF hE
  have hle : (s₀ : ℝ≥0∞) ≤ dimH F := le_dimH_of_hausdorffMeasure_ne_zero hH
  simpa [s₀, ENNReal.ofReal_eq_coe_nnreal hs] using hle

/-- In any Borel extended metric space and for any subset `F`, the supremum of exponents `s : ℝ≥0`
admitting a nonzero finite Borel measure on `F` with finite `s`-energy is at most `dimH F`. -/
theorem iSup_rieszEnergy_le_dimH
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (F : Set X) :
    (⨆ (s : ℝ≥0)
        (_ : ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ Fᶜ = 0 ∧ μ univ ≠ 0 ∧
          rieszEnergy (s : ℝ) μ < ⊤),
        (s : ℝ≥0∞)) ≤ dimH F := by
  refine iSup₂_le fun s ⟨μ, hfin, hF, hμ0, hE⟩ ↦ ?_
  simpa [ENNReal.ofReal_coe_nnreal] using
    @ofReal_le_dimH_of_rieszEnergy_lt_top X _ _ _ (s : ℝ) s.coe_nonneg μ hfin F hμ0 hF hE

/-- If an analytic (Souslin) subset `E ⊆ EuclideanSpace ℝ (Fin n)` has `0 < μH[α] E`, then for
every `0 ≤ s < α` there exists a finite Borel measure `μ` concentrated on `E` with `0 < μ E` and
`rieszEnergy s μ < ⊤`. -/
theorem exists_measure_rieszEnergy_lt_top_of_analyticSet_of_hausdorffMeasure_pos
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {s α : ℝ}
    (hs : 0 ≤ s) (hsα : s < α) (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧ rieszEnergy s μ < ⊤ := by
  obtain ⟨μ, C, hfin, hEc, hμE, hFrost⟩ :=
    exists_frostmanMeasure_of_analyticSet (hs.trans hsα.le) hE hpos
  exact ⟨μ, hfin, hEc, hμE, hFrost.rieszEnergy_lt_top hs hsα⟩

/-- If an analytic (Souslin) subset `E ⊆ EuclideanSpace ℝ (Fin n)` satisfies
`ENNReal.ofReal s < dimH E` (`0 ≤ s`), then there exists a finite Borel measure `μ` concentrated
on `E` with `0 < μ E` and `rieszEnergy s μ < ⊤`. -/
theorem exists_measure_rieszEnergy_lt_top_of_analyticSet_of_lt_dimH
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hs : 0 ≤ s) (hE : AnalyticSet E) (hlt : ENNReal.ofReal s < dimH E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧ rieszEnergy s μ < ⊤ := by
  have hex_α : ∃ α : ℝ, s < α ∧ ENNReal.ofReal α < dimH E := by
    rcases eq_or_ne (dimH E) ⊤ with htop | hntop
    · exact ⟨s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set d := (dimH E).toReal
      have hsd : s < d := by
        have hd_eq : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hntop
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp (hd_eq.symm ▸ hlt)
      refine ⟨(s + d) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((s + d) / 2)
          < ENNReal.ofReal d := ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
        _ = dimH E := ENNReal.ofReal_toReal hntop
  obtain ⟨α, hsα, hαlt⟩ := hex_α
  have hα0 : 0 ≤ α := hs.trans hsα.le
  let α₀ : ℝ≥0 := NNReal.mk α hα0
  have hα₀_lt : (α₀ : ℝ≥0∞) < dimH E := by
    simpa [α₀, ENNReal.ofReal_eq_coe_nnreal hα0] using hαlt
  have hH_top : μH[(α₀ : ℝ)] E = ⊤ := hausdorffMeasure_of_lt_dimH hα₀_lt
  have hH_pos : 0 < μH[α] E := by
    change 0 < μH[(α₀ : ℝ)] E
    rw [hH_top]
    exact ENNReal.zero_lt_top
  exact exists_measure_rieszEnergy_lt_top_of_analyticSet_of_hausdorffMeasure_pos hs hsα hE hH_pos

/-- **Capacitary characterization of Hausdorff dimension for analytic sets**: for every analytic
(Souslin) subset `E ⊆ EuclideanSpace ℝ (Fin n)`, `dimH E` equals the supremum of `s : ℝ≥0` for
which `E` supports a nonzero finite Borel measure of finite Riesz `s`-energy. -/
theorem dimH_eq_iSup_rieszEnergy_of_analyticSet
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} (hE : AnalyticSet E) :
    dimH E =
      ⨆ (s : ℝ≥0)
        (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy (s : ℝ) μ < ⊤),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_rieszEnergy_le_dimH E)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rcases eq_or_ne (dimH E) 0 with h0 | hne0
  · simp [h0]
  have hdim_ntop : dimH E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (dimH_mono (subset_univ E))
    rw [Real.dimH_univ_eq_finrank]
    exact ENNReal.natCast_ne_top _
  set d := (dimH E).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hne0 hdim_ntop
  by_cases hεd : d ≤ (ε : ℝ)
  · calc dimH E
        = ENNReal.ofReal d := (ENNReal.ofReal_toReal hdim_ntop).symm
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hεd
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ _ + (ε : ℝ≥0∞) := le_add_self
  · push Not at hεd
    let s₀ : ℝ≥0 := ⟨d - (ε : ℝ), sub_nonneg.mpr hεd.le⟩
    have hs₀_lt : ENNReal.ofReal (s₀ : ℝ) < dimH E := by
      calc ENNReal.ofReal (s₀ : ℝ)
          = ENNReal.ofReal (d - (ε : ℝ)) := rfl
        _ < ENNReal.ofReal d :=
            (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (sub_lt_self d (NNReal.coe_pos.mpr hε))
        _ = dimH E := ENNReal.ofReal_toReal hdim_ntop
    obtain ⟨μ, hfin, hEc, hμE, hRE⟩ :=
      exists_measure_rieszEnergy_lt_top_of_analyticSet_of_lt_dimH s₀.coe_nonneg hE hs₀_lt
    have hμ_univ : μ univ ≠ 0 := (hμE.trans_le (measure_mono (subset_univ E))).ne'
    have hle_sup : (s₀ : ℝ≥0∞) ≤
        ⨆ (s : ℝ≥0)
          (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
            IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy (s : ℝ) μ < ⊤),
          (s : ℝ≥0∞) :=
      le_iSup₂ (f := fun (s : ℝ≥0)
        (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy (s : ℝ) μ < ⊤) ↦ (s : ℝ≥0∞))
        s₀ ⟨μ, hfin, hEc, hμ_univ, hRE⟩
    have hd_sum : d = (s₀ : ℝ) + (ε : ℝ) := (sub_add_cancel d (ε : ℝ)).symm
    calc dimH E
        = ENNReal.ofReal d := (ENNReal.ofReal_toReal hdim_ntop).symm
      _ = ENNReal.ofReal ((s₀ : ℝ) + (ε : ℝ)) := congrArg ENNReal.ofReal hd_sum
      _ = (s₀ : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add s₀.coe_nonneg ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ _ + (ε : ℝ≥0∞) := by gcongr

/-- **Capacitary characterization of Hausdorff dimension for Borel sets** in
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_iSup_rieszEnergy_of_measurableSet
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    dimH E =
      ⨆ (s : ℝ≥0)
        (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy (s : ℝ) μ < ⊤),
        (s : ℝ≥0∞) :=
  dimH_eq_iSup_rieszEnergy_of_analyticSet hE.analyticSet

/-- **Capacitary characterization of Hausdorff dimension for compact sets** in
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_iSup_rieszEnergy_of_isCompact
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    dimH K =
      ⨆ (s : ℝ≥0)
        (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy (s : ℝ) μ < ⊤),
        (s : ℝ≥0∞) :=
  dimH_eq_iSup_rieszEnergy_of_measurableSet hK.isClosed.measurableSet

end CapacitaryDimension

/-! ### Sharp threshold witness on `[0, 1] ⊆ ℝ` -/

section UnitIntervalWitness

/-- For `0 ≤ s < 1`, Lebesgue measure restricted to `[0, 1] ⊆ ℝ` has finite Riesz `s`-energy. -/
theorem rieszEnergy_volume_restrict_Icc_lt_top {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    rieszEnergy s (volume.restrict (Icc (0 : ℝ) 1)) < ⊤ :=
  isFrostmanMeasure_volume_restrict_Icc.rieszEnergy_lt_top hs hs1

/-- For `1 ≤ s`, Lebesgue measure restricted to `[0, 1] ⊆ ℝ` has infinite Riesz `s`-energy
(including at the critical exponent `s = 1 = dimH [0, 1]`, demonstrating sharpness of the strict
inequality `s < α` in `IsFrostmanMeasure.rieszEnergy_lt_top`). -/
theorem rieszEnergy_volume_restrict_Icc_eq_top_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    rieszEnergy s (volume.restrict (Icc (0 : ℝ) 1)) = ⊤ := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hpot_top : ∀ x ∈ Icc (0 : ℝ) (1 / 2), rieszPotentialMeasure s μ x = ⊤ := by
    intro x hx
    rw [rieszPotentialMeasure_eq_lintegral_closedEBall hs_pos μ x]
    refine top_unique ?_
    let J : ℕ → Set ℝ := fun k ↦ Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))
    have hJ_sub : ∀ k : ℕ, J k ⊆ Ioc (0 : ℝ) (1 / 2) := fun k r hr ↦ by
      refine ⟨lt_of_le_of_lt (by positivity) hr.1, hr.2.trans ?_⟩
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.le_add_left 1 k)
    have hJ_disj : Pairwise (fun i j ↦ Disjoint (J i) (J j)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_left.mpr fun r hri hrj ↦ ?_
      have hpow_le : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact not_lt.mpr (hrj.2.trans hpow_le) hri.1
    have hinner_top : ∫⁻ r in Ioi (0 : ℝ),
        μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞)
          = ∑' _ : ℕ, ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
        _ ≤ ∑' k : ℕ, ∫⁻ r in J k,
              μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) := by
            refine tsum_le_tsum fun k ↦ ?_
            have hvol : volume (J k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
              rw [Real.volume_Ioc]
              congr 1
              ring
            calc ENNReal.ofReal (1 / 2)
                = ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 : ℝ)) * volume (J k) := by
                  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [Real.rpow_neg_one, pow_succ (1 / 2 : ℝ) (k + 1),
                    inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num))]
              _ = ∫⁻ _ in J k, ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 : ℝ)) :=
                  (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ r in J k, μ (Metric.closedEBall x (ENNReal.ofReal r)) *
                    ENNReal.ofReal (r ^ (-s - 1)) := by
                  refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
                  have hr_sub := hJ_sub k hr
                  have hr_pos : 0 < r := hr_sub.1
                  have hr_le_one : r ≤ 1 := hr_sub.2.trans (by norm_num)
                  have hIcc_sub : Icc x (x + r) ⊆ Icc (0 : ℝ) 1 ∩
                      Metric.closedEBall x (ENNReal.ofReal r) := by
                    intro y hy
                    refine ⟨⟨hx.1.trans hy.1, hy.2.trans (by linarith [hx.2, hr_sub.2])⟩, ?_⟩
                    rw [Metric.mem_closedEBall, edist_dist, Real.dist_eq]
                    refine ENNReal.ofReal_le_ofReal ?_
                    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
                    linarith [hy.2]
                  have hμ_ge : ENNReal.ofReal r ≤ μ (Metric.closedEBall x (ENNReal.ofReal r)) := by
                    calc ENNReal.ofReal r
                        = volume (Icc x (x + r)) := by rw [Real.volume_Icc]; ring_nf
                      _ ≤ volume (Icc (0 : ℝ) 1 ∩ Metric.closedEBall x (ENNReal.ofReal r)) :=
                          measure_mono hIcc_sub
                      _ = μ (Metric.closedEBall x (ENNReal.ofReal r)) := by
                          rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet,
                            inter_comm]
                  calc ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ (-1 : ℝ))
                      ≤ ENNReal.ofReal (r ^ (-1 : ℝ)) :=
                        ENNReal.ofReal_le_ofReal
                          (Real.rpow_le_rpow_of_nonpos hr_pos hr.2 (by norm_num))
                    _ ≤ ENNReal.ofReal (r ^ (-s)) :=
                        ENNReal.ofReal_le_ofReal
                          (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (by linarith))
                    _ = ENNReal.ofReal r * ENNReal.ofReal (r ^ (-s - 1)) := by
                        rw [← ENNReal.ofReal_mul hr_pos.le,
                          ← Real.rpow_one_add' hr_pos.le (by linarith)]
                        ring_nf
                    _ ≤ μ (Metric.closedEBall x (ENNReal.ofReal r)) *
                          ENNReal.ofReal (r ^ (-s - 1)) := by gcongr
        _ = ∫⁻ r in ⋃ k : ℕ, J k,
              μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) :=
            (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hJ_disj _).symm
        _ ≤ ∫⁻ r in Ioi (0 : ℝ),
              μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ (-s - 1)) :=
            lintegral_mono_set (iUnion_subset fun k ↦ (hJ_sub k).trans Ioc_subset_Ioi_self)
    rw [hinner_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs_pos).ne']
  rw [rieszEnergy_def]
  refine top_unique ?_
  have hμ_half : μ (Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  calc (⊤ : ℝ≥0∞)
      = ⊤ * μ (Icc (0 : ℝ) (1 / 2)) := (ENNReal.top_mul hμ_half).symm
    _ = ∫⁻ _ in Icc (0 : ℝ) (1 / 2), ⊤ ∂μ := (setLIntegral_const _ ⊤).symm
    _ ≤ ∫⁻ x in Icc (0 : ℝ) (1 / 2), rieszPotentialMeasure s μ x ∂μ :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦ (hpot_top x hx).ge
    _ ≤ ∫⁻ x, rieszPotentialMeasure s μ x ∂μ := setLIntegral_le_lintegral _ _

/-- **Exact Riesz energy threshold on `[0, 1] ⊆ ℝ`**: for `0 ≤ s`, the restricted Lebesgue measure
`volume.restrict [0, 1]` has finite `s`-energy if and only if `s < 1`. -/
theorem rieszEnergy_volume_restrict_Icc_lt_top_iff {s : ℝ} (hs : 0 ≤ s) :
    rieszEnergy s (volume.restrict (Icc (0 : ℝ) 1)) < ⊤ ↔ s < 1 := by
  refine ⟨fun hlt ↦ ?_, rieszEnergy_volume_restrict_Icc_lt_top hs⟩
  by_contra hge
  exact hlt.ne (rieszEnergy_volume_restrict_Icc_eq_top_of_one_le (not_lt.mp hge))

end UnitIntervalWitness

end MeasureTheory
