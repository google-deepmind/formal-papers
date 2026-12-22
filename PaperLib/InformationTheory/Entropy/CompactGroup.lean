module

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Normalized Haar Differential Entropy and Convolution Monotonicity on Compact Groups

This module defines the normalized Haar differential entropy `InformationTheory.haarDiffEntropy` of
a Borel probability measure and the conditional Haar differential entropy
`InformationTheory.condHaarDiffEntropy` of a Markov kernel on a compact Hausdorff topological group
relative to the normalized Haar probability measure `MeasureTheory.Measure.addHaarProbMeasure` from
`PaperLib.MeasureTheory.Group.MultiTranslate`.

## Main declarations

- `InformationTheory.haarDiffEntropy`, `InformationTheory.haarDiffEntropy_eq_neg_klDiv`,
  `InformationTheory.haarDiffEntropy_le_zero`, `InformationTheory.haarDiffEntropy_eq_zero_iff`,
  `InformationTheory.haarDiffEntropy_withDensity`, `InformationTheory.haarDiffEntropy_map_add_left`,
  `InformationTheory.haarDiffEntropy_map_add_right`,
  `InformationTheory.haarDiffEntropy_le_conv_left`,
  `InformationTheory.haarDiffEntropy_le_conv_right`: normalized Haar differential entropy, uniform
  rigidity, density formula, translation invariance, and convolution monotonicity via
  Kullback–Leibler data processing.
- `InformationTheory.condHaarDiffEntropy`,
  `InformationTheory.klDiv_compProd_const_addHaarProbMeasure`,
  `InformationTheory.integrable_toReal_haarDiffEntropy`,
  `InformationTheory.integral_toReal_haarDiffEntropy`,
  `InformationTheory.addShearMeasurableEquiv`, `InformationTheory.measurePreserving_addShear`:
  conditional Haar differential entropy, its Lebesgue and Bochner integral representations, and
  product-Haar invariance of the group shear map `(y₁, y₂) ↦ (y₁ + y₂, y₂)`.

## References

* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-- Measurable equivalences preserve Kullback–Leibler divergence between finite measures. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

section HaarDiffEntropy

variable (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The **normalized Haar differential entropy** `h_G(P) = -Ent_{μ_G}(P) ∈ [-∞, +∞]` of a Borel
measure `P` on `G` relative to `Measure.addHaarProbMeasure G`. -/
noncomputable def haarDiffEntropy (P : Measure G) : EReal :=
  -TauCeti.boltzmannEntropy (Measure.addHaarProbMeasure G) P

/-- Definitional unfolding of `InformationTheory.haarDiffEntropy`. -/
theorem haarDiffEntropy_def (P : Measure G) :
    haarDiffEntropy G P = -TauCeti.boltzmannEntropy (Measure.addHaarProbMeasure G) P := rfl

/-- The normalized Haar differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem haarDiffEntropy_zero : haarDiffEntropy G 0 = 0 := by
  simp [haarDiffEntropy_def]

/-- The normalized Haar differential entropy of the normalized Haar probability measure
vanishes. -/
@[simp, grind =]
theorem haarDiffEntropy_addHaarProbMeasure :
    haarDiffEntropy G (Measure.addHaarProbMeasure G) = 0 := by
  simp [haarDiffEntropy_def]

/-- For an `ℝ≥0`-valued density `f` whose `f log f` is integrable against `μ_G`, the normalized
Haar differential entropy of `μ_G.withDensity (fun x ↦ f x)` is `-∫ f log f dμ_G`. -/
theorem haarDiffEntropy_withDensity {f : G → ℝ≥0}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G))
    (hint : Integrable (fun x ↦ (f x : ℝ) * Real.log (f x)) (Measure.addHaarProbMeasure G)) :
    haarDiffEntropy G ((Measure.addHaarProbMeasure G).withDensity (fun x ↦ f x)) =
      -((∫ x, (f x : ℝ) * Real.log (f x) ∂Measure.addHaarProbMeasure G : ℝ) : EReal) := by
  rw [haarDiffEntropy_def, TauCeti.boltzmannEntropy_withDensity hf,
    TauCeti.potentialEnergy_of_integrable hint]

variable {G}

/-- For any Borel probability measure `P` on `G`, `haarDiffEntropy G P = -(klDiv P μ_G : EReal)`. -/
theorem haarDiffEntropy_eq_neg_klDiv (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P = -(klDiv P (Measure.addHaarProbMeasure G) : EReal) := by
  rw [haarDiffEntropy_def, TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)]

/-- Normalized Haar differential entropy of any probability measure is nonpositive. -/
theorem haarDiffEntropy_le_zero (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P ≤ 0 := by
  rw [haarDiffEntropy_eq_neg_klDiv]
  exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)

/-- Normalized Haar differential entropy of any probability measure is never `⊤`. -/
theorem haarDiffEntropy_ne_top (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P ≠ ⊤ :=
  ne_top_of_le_ne_top EReal.zero_ne_top (haarDiffEntropy_le_zero P)

/-- Normalized Haar differential entropy is finite (`≠ ⊥`) iff `klDiv P μ_G ≠ ⊤`. -/
theorem haarDiffEntropy_ne_bot_iff (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P ≠ ⊥ ↔ klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤ := by
  rw [haarDiffEntropy_eq_neg_klDiv, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]

/-- Real part of `haarDiffEntropy G P` equals `-(klDiv P (Measure.addHaarProbMeasure G)).toReal`. -/
theorem toReal_haarDiffEntropy (P : Measure G) [IsProbabilityMeasure P] :
    (haarDiffEntropy G P).toReal = -(klDiv P (Measure.addHaarProbMeasure G)).toReal := by
  rw [haarDiffEntropy_eq_neg_klDiv, EReal.toReal_neg_eq, EReal.toReal_coe_ennreal]

/-- **Uniform maximum-entropy rigidity**: `haarDiffEntropy G P = 0` iff `P` is Haar measure. -/
@[simp, grind =]
theorem haarDiffEntropy_eq_zero_iff (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G P = 0 ↔ P = Measure.addHaarProbMeasure G := by
  rw [haarDiffEntropy_eq_neg_klDiv, EReal.neg_eq_zero_iff, EReal.coe_ennreal_eq_zero,
    klDiv_eq_zero_iff]

/-- Left translation preserves normalized Haar differential entropy. -/
theorem haarDiffEntropy_map_add_left (P : Measure G) [IsProbabilityMeasure P] (a : G) :
    haarDiffEntropy G (P.map (fun x ↦ a + x)) = haarDiffEntropy G P := by
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv]
  congr 2
  have hhaar : (Measure.addHaarProbMeasure G).map (fun x ↦ a + x) =
      Measure.addHaarProbMeasure G := map_add_left_eq_self _ a
  conv_lhs => rw [← hhaar]
  exact klDiv_map_measurableEquiv P (Measure.addHaarProbMeasure G) (MeasurableEquiv.addLeft a)

/-- Right translation preserves normalized Haar differential entropy. -/
theorem haarDiffEntropy_map_add_right (P : Measure G) [IsProbabilityMeasure P] (a : G) :
    haarDiffEntropy G (P.map (fun x ↦ x + a)) = haarDiffEntropy G P := by
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv]
  congr 2
  have hhaar : (Measure.addHaarProbMeasure G).map (fun x ↦ x + a) =
      Measure.addHaarProbMeasure G := map_add_right_eq_self _ a
  conv_lhs => rw [← hhaar]
  exact klDiv_map_measurableEquiv P (Measure.addHaarProbMeasure G) (MeasurableEquiv.addRight a)

/-- Negation preserves normalized Haar differential entropy. -/
theorem haarDiffEntropy_map_neg (P : Measure G) [IsProbabilityMeasure P] :
    haarDiffEntropy G (P.map Neg.neg) = haarDiffEntropy G P := by
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv]
  congr 2
  have hhaar : (Measure.addHaarProbMeasure G).map Neg.neg =
      Measure.addHaarProbMeasure G := Measure.map_neg_eq_self _
  conv_lhs => rw [← hhaar]
  exact klDiv_map_measurableEquiv P (Measure.addHaarProbMeasure G) (MeasurableEquiv.neg G)

/-- The **conditional Haar differential entropy** `h_G(κ | μ)` of a Markov kernel `κ : Kernel Z G`
with input measure `μ : Measure Z`, defined as `-D(μ ⊗ₘ κ ‖ μ ⊗ₘ const μ_G)`. -/
noncomputable def condHaarDiffEntropy {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) : EReal :=
  -(klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Z (Measure.addHaarProbMeasure G)) : EReal)

/-- Definitional unfolding of `InformationTheory.condHaarDiffEntropy`. -/
theorem condHaarDiffEntropy_def {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) :
    condHaarDiffEntropy μ κ =
      -(klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Z (Measure.addHaarProbMeasure G)) : EReal) := rfl

/-- Conditional Haar differential entropy of any Markov kernel is nonpositive. -/
theorem condHaarDiffEntropy_le_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) : condHaarDiffEntropy μ κ ≤ 0 := by
  rw [condHaarDiffEntropy_def]
  exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)

/-- Conditional Haar differential entropy of any Markov kernel is never `⊤`. -/
theorem condHaarDiffEntropy_ne_top {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) : condHaarDiffEntropy μ κ ≠ ⊤ :=
  ne_top_of_le_ne_top EReal.zero_ne_top (condHaarDiffEntropy_le_zero μ κ)

/-- Conditional Haar differential entropy is finite (`≠ ⊥`) iff the joint relative entropy
against product Haar measure is finite. -/
theorem condHaarDiffEntropy_ne_bot_iff {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) :
    condHaarDiffEntropy μ κ ≠ ⊥ ↔
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Z (Measure.addHaarProbMeasure G)) ≠ ⊤ := by
  rw [condHaarDiffEntropy_def, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]

/-- Real part of `condHaarDiffEntropy μ κ`. -/
theorem toReal_condHaarDiffEntropy {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) :
    (condHaarDiffEntropy μ κ).toReal =
      -(klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Z (Measure.addHaarProbMeasure G))).toReal := by
  rw [condHaarDiffEntropy_def, EReal.toReal_neg_eq, EReal.toReal_coe_ennreal]

section ConvolutionAndCond

variable [SecondCountableTopology G]

/-- Convolving normalized Haar probability measure on the left with any probability measure `P`
returns `Measure.addHaarProbMeasure G`. -/
@[simp]
theorem addHaarProbMeasure_conv_left (P : Measure G) [IsProbabilityMeasure P] :
    Measure.addHaarProbMeasure G ∗ P = Measure.addHaarProbMeasure G := by
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply_symm (hs.preimage measurable_add)]
  have hslice : ∀ y : G,
      Measure.addHaarProbMeasure G
        ((fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) =
        Measure.addHaarProbMeasure G s := fun y ↦ by
    have hpre : (fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s) =
        (· + y) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_add_const y) hs, map_add_right_eq_self]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

/-- Convolving any probability measure `P` on the right with normalized Haar probability measure
returns `Measure.addHaarProbMeasure G`. -/
@[simp]
theorem conv_addHaarProbMeasure_right (P : Measure G) [IsProbabilityMeasure P] :
    P ∗ Measure.addHaarProbMeasure G = Measure.addHaarProbMeasure G := by
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add)]
  have hslice : ∀ x : G,
      Measure.addHaarProbMeasure G (Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) =
        Measure.addHaarProbMeasure G s := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s) = (x + ·) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add x) hs, map_add_left_eq_self]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

/-- Convolution with a probability measure cannot increase relative entropy against Haar measure. -/
theorem klDiv_conv_le_left (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G) ≤ klDiv P₁ (Measure.addHaarProbMeasure G) := by
  calc klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)
      = klDiv ((P₁.prod P₂).map (fun p : G × G ↦ p.1 + p.2))
          (((Measure.addHaarProbMeasure G).prod P₂).map (fun p : G × G ↦ p.1 + p.2)) := by
        rw [← Measure.conv, ← Measure.conv, addHaarProbMeasure_conv_left]
    _ ≤ klDiv (P₁.prod P₂) ((Measure.addHaarProbMeasure G).prod P₂) :=
        klDiv_map_le _ _ measurable_add
    _ = klDiv P₁ (Measure.addHaarProbMeasure G) := by
        rw [Measure.klDiv_prod_left, measure_univ, one_mul]

/-- Convolution on the left with a probability measure cannot increase relative entropy against Haar
measure. -/
theorem klDiv_conv_le_right (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G) ≤ klDiv P₂ (Measure.addHaarProbMeasure G) := by
  calc klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)
      = klDiv ((P₁.prod P₂).map (fun p : G × G ↦ p.1 + p.2))
          ((P₁.prod (Measure.addHaarProbMeasure G)).map (fun p : G × G ↦ p.1 + p.2)) := by
        rw [← Measure.conv, ← Measure.conv, conv_addHaarProbMeasure_right]
    _ ≤ klDiv (P₁.prod P₂) (P₁.prod (Measure.addHaarProbMeasure G)) :=
        klDiv_map_le _ _ measurable_add
    _ = klDiv P₂ (Measure.addHaarProbMeasure G) := by
        rw [Measure.klDiv_prod_right, measure_univ, one_mul]

/-- **Convolution monotonicity of differential entropy (left factor)**: `h_G(P₁) ≤ h_G(P₁ ∗ P₂)`. -/
theorem haarDiffEntropy_le_conv_left (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    haarDiffEntropy G P₁ ≤ haarDiffEntropy G (P₁ ∗ P₂) := by
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact klDiv_conv_le_left P₁ P₂

/-- **Convolution monotonicity of differential entropy (right factor)**:
`h_G(P₂) ≤ h_G(P₁ ∗ P₂)`. -/
theorem haarDiffEntropy_le_conv_right (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    haarDiffEntropy G P₂ ≤ haarDiffEntropy G (P₁ ∗ P₂) := by
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact klDiv_conv_le_right P₁ P₂

/-- **Two-sided convolution monotonicity**: `max h_G(P₁) h_G(P₂) ≤ h_G(P₁ ∗ P₂)`. -/
theorem sup_haarDiffEntropy_le_conv (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    haarDiffEntropy G P₁ ⊔ haarDiffEntropy G P₂ ≤ haarDiffEntropy G (P₁ ∗ P₂) :=
  sup_le (haarDiffEntropy_le_conv_left P₁ P₂) (haarDiffEntropy_le_conv_right P₁ P₂)

/-- Lebesgue integral representation of conditional relative entropy against normalized Haar
measure. -/
theorem klDiv_compProd_const_addHaarProbMeasure {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (κ : Kernel Z G) [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Z (Measure.addHaarProbMeasure G)) =
      ∫⁻ z, klDiv (κ z) (Measure.addHaarProbMeasure G) ∂μ := by
  rw [TauCeti.klDiv_compProd_right]
  simp only [Kernel.const_apply]

private lemma lintegral_klDiv_ne_top_of_condHaarDiffEntropy_ne_bot {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (κ : Kernel Z G) [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hfin : condHaarDiffEntropy μ κ ≠ ⊥) :
    ∫⁻ z, klDiv (κ z) (Measure.addHaarProbMeasure G) ∂μ ≠ ∞ := by
  rw [← klDiv_compProd_const_addHaarProbMeasure]
  exact (condHaarDiffEntropy_ne_bot_iff μ κ).mp hfin

private lemma measurable_klDiv_addHaarProbMeasure {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z G) [IsFiniteKernel κ] :
    Measurable fun z ↦ klDiv (κ z) (Measure.addHaarProbMeasure G) :=
  Kernel.measurable_klDiv κ (Kernel.const Z (Measure.addHaarProbMeasure G))

/-- If `condHaarDiffEntropy μ κ ≠ ⊥`, then `haarDiffEntropy G (κ z) ≠ ⊥` for `μ`-almost every
`z`. -/
theorem ae_haarDiffEntropy_ne_bot_of_condHaarDiffEntropy_ne_bot {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (κ : Kernel Z G) [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hfin : condHaarDiffEntropy μ κ ≠ ⊥) :
    ∀ᵐ z ∂μ, haarDiffEntropy G (κ z) ≠ ⊥ := by
  filter_upwards [ae_lt_top (measurable_klDiv_addHaarProbMeasure κ)
    (lintegral_klDiv_ne_top_of_condHaarDiffEntropy_ne_bot μ κ hfin)] with z hz
  exact (haarDiffEntropy_ne_bot_iff (κ z)).mpr hz.ne

/-- If `condHaarDiffEntropy μ κ ≠ ⊥`, then `z ↦ (haarDiffEntropy G (κ z)).toReal` is
`μ`-integrable. -/
theorem integrable_toReal_haarDiffEntropy {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (κ : Kernel Z G) [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hfin : condHaarDiffEntropy μ κ ≠ ⊥) :
    Integrable (fun z ↦ (haarDiffEntropy G (κ z)).toReal) μ := by
  simp_rw [toReal_haarDiffEntropy]
  exact (integrable_toReal_of_lintegral_ne_top (measurable_klDiv_addHaarProbMeasure κ).aemeasurable
    (lintegral_klDiv_ne_top_of_condHaarDiffEntropy_ne_bot μ κ hfin)).neg

/-- If `condHaarDiffEntropy μ κ ≠ ⊥`, then `∫ z, (haarDiffEntropy G (κ z)).toReal ∂μ` equals
`(condHaarDiffEntropy μ κ).toReal`. -/
theorem integral_toReal_haarDiffEntropy {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (κ : Kernel Z G) [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hfin : condHaarDiffEntropy μ κ ≠ ⊥) :
    ∫ z, (haarDiffEntropy G (κ z)).toReal ∂μ = (condHaarDiffEntropy μ κ).toReal := by
  have hmeas := measurable_klDiv_addHaarProbMeasure κ
  have hkl := lintegral_klDiv_ne_top_of_condHaarDiffEntropy_ne_bot μ κ hfin
  simp_rw [toReal_haarDiffEntropy]
  rw [integral_neg, integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hkl),
    ← klDiv_compProd_const_addHaarProbMeasure, toReal_condHaarDiffEntropy]

end ConvolutionAndCond

end HaarDiffEntropy

section Shear

variable (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- The group shear measurable equivalence `(y₁, y₂) ↦ (y₁ + y₂, y₂)` on `G × G`. -/
def addShearMeasurableEquiv : G × G ≃ᵐ G × G where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := by simp
  right_inv q := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

@[simp]
theorem addShearMeasurableEquiv_apply (p : G × G) :
    addShearMeasurableEquiv G p = (p.1 + p.2, p.2) := rfl

@[simp]
theorem addShearMeasurableEquiv_symm_apply (q : G × G) :
    (addShearMeasurableEquiv G).symm q = (q.1 - q.2, q.2) := rfl

/-- The group shear `(y₁, y₂) ↦ (y₁ + y₂, y₂)` preserves the product of normalized Haar
probability measures on `G × G`. -/
theorem measurePreserving_addShear [CompactSpace G] :
    MeasurePreserving (addShearMeasurableEquiv G)
      ((Measure.addHaarProbMeasure G).prod (Measure.addHaarProbMeasure G))
      ((Measure.addHaarProbMeasure G).prod (Measure.addHaarProbMeasure G)) := by
  refine ⟨(addShearMeasurableEquiv G).measurable, ?_⟩
  let μ := Measure.addHaarProbMeasure G
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (addShearMeasurableEquiv G).measurable (hs.prod ht),
    Measure.prod_apply_symm ((hs.prod ht).preimage (addShearMeasurableEquiv G).measurable)]
  have hrow : ∀ y₂ : G,
      μ ((Prod.mk · y₂) ⁻¹' (addShearMeasurableEquiv G ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ μ s) y₂ := fun y₂ ↦ by
    by_cases hy₂ : y₂ ∈ t
    · have hpre : (Prod.mk · y₂) ⁻¹' (addShearMeasurableEquiv G ⁻¹' (s ×ˢ t)) =
          (· + y₂) ⁻¹' s := by
        ext y₁
        simp only [Set.mem_preimage, addShearMeasurableEquiv_apply, Set.mem_prod,
          and_iff_left hy₂]
      rw [hpre, ← Measure.map_apply (measurable_add_const y₂) hs, map_add_right_eq_self,
        Set.indicator_of_mem hy₂]
    · have hpre : (Prod.mk · y₂) ⁻¹' (addShearMeasurableEquiv G ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y₁
        simp only [Set.mem_preimage, addShearMeasurableEquiv_apply, Set.mem_prod,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _
        exact hy₂
      rw [hpre, measure_empty, Set.indicator_of_notMem hy₂]
  rw [lintegral_congr hrow, lintegral_indicator ht, lintegral_const,
    Measure.restrict_apply_univ, mul_comm]

end Shear

end InformationTheory
