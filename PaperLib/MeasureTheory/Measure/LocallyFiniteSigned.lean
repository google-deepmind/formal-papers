/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Locally Finite Signed Measures, Real Densities, and Order-Bounded Functionals

Develops locally finite signed measures on topological measurable spaces via their minimal Jordan
decomposition `m = m⁺ - m⁻` into mutually singular positive measures finite on compact sets,
without requiring global finiteness on `Set.univ`. On `σ`-compact spaces, equips
`MeasureTheory.LocallyFiniteSignedMeasure X` with its real vector space structure, constructs
signed density measures for locally integrable real weights, develops integration, absolute
continuity, and real Radon–Nikodym derivatives, proves the Riesz–Markov–Kakutani correspondence
with order-bounded linear functionals on `C_c(X, ℝ)`, and exhibits a concrete infinite-variation
signed density measure on `ℝ`. All results hold under standard Lean axioms.

## Main definitions

* `MeasureTheory.LocallyFiniteSignedMeasure`: mutually singular pairs `(m⁺, m⁻)` of positive
  measures finite on compact sets.
* `MeasureTheory.LocallyFiniteSignedMeasure.ofMeasure`, `LocallyFiniteSignedMeasure.totalVariation`,
  `LocallyFiniteSignedMeasure.restrict`: embedding of locally finite positive measures, total
  variation `|m| = m⁺ + m⁻`, and set restriction.
* `MeasureTheory.LocallyFiniteSignedMeasure.ofMeasureSub`,
  `LocallyFiniteSignedMeasure.instAddCommGroup`, `LocallyFiniteSignedMeasure.instModuleReal`:
  minimal Jordan difference `μ ⊖ ν` and the real vector space structure on `σ`-compact spaces.
* `MeasureTheory.LocallyFiniteSignedMeasure.withDensity`, `LocallyFiniteSignedMeasure.Integrable`,
  `LocallyFiniteSignedMeasure.integral`, `LocallyFiniteSignedMeasure.AbsolutelyContinuous`,
  `LocallyFiniteSignedMeasure.rnDeriv`: signed density measures for locally integrable weights,
  signed integration, absolute continuity, and real Radon–Nikodym derivatives.
* `MeasureTheory.LocallyFiniteSignedMeasure.toCcLinear`: induced order-bounded linear functional
  on `C_c(X, ℝ)`.

## Main results

* `MeasureTheory.LocallyFiniteSignedMeasure.eq_of_posPart_add_eq`: uniqueness of mutually singular
  decompositions without global finiteness assumptions.
* `MeasureTheory.LocallyFiniteSignedMeasure.posPart_ofMeasureSub_add`,
  `MeasureTheory.LocallyFiniteSignedMeasure.posPart_add_eq_of_mutuallySingular`: characterizing
  cross-addition identity for `ofMeasureSub` and additivity under cross-singularity.
* `MeasureTheory.LocallyFiniteSignedMeasure.integral_withDensity`,
  `MeasureTheory.LocallyFiniteSignedMeasure.eq_withDensity_iff_rnDeriv`,
  `MeasureTheory.LocallyFiniteSignedMeasure.integral_mul_rnDeriv`: density integration, signed
  Radon–Nikodym characterization, and change-of-measure formula.
* `MeasureTheory.LocallyFiniteSignedMeasure.forall_bddAbove_image_Icc_iff_exists`: signed
  Riesz–Markov–Kakutani correspondence on locally compact `σ`-compact Hausdorff Borel spaces.
* `MeasureTheory.LocallyFiniteSignedMeasure.realId_posPart_univ_eq_top`,
  `MeasureTheory.LocallyFiniteSignedMeasure.realId_negPart_univ_eq_top`,
  `MeasureTheory.LocallyFiniteSignedMeasure.realId_integral_eq`: concrete infinite-variation
  signed density measure `x dx` on `ℝ`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  John Wiley & Sons, New York, 1984, §7.3.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed.,
  CRC Press, Boca Raton, FL, 2025, doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, §1.8.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Shifan Kang, Bingsong Long, Hairong Yuan, *Hypersonic similarity law for steady compressible
  Euler flows past slender bodies within the framework of Radon measure solutions*,
  arXiv:2508.16909 (2025) (source licensed under CC BY 4.0).

## Tags

signed measure, Jordan decomposition, Radon-Nikodym derivative, Riesz-Markov-Kakutani
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

/-- A locally finite signed measure on a topological measurable space `X`, represented by its
minimal Jordan decomposition into mutually singular positive and negative variations finite on
compact sets. -/
@[ext]
structure LocallyFiniteSignedMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- Positive variation in the Jordan decomposition. -/
  posPart : Measure X
  /-- Negative variation in the Jordan decomposition. -/
  negPart : Measure X
  /-- Finiteness of the positive variation on compact sets. -/
  isFinite_pos : IsFiniteMeasureOnCompacts posPart := by infer_instance
  /-- Finiteness of the negative variation on compact sets. -/
  isFinite_neg : IsFiniteMeasureOnCompacts negPart := by infer_instance
  /-- Mutual singularity of the positive and negative variations. -/
  mutuallySingular : posPart ⟂ₘ negPart

namespace LocallyFiniteSignedMeasure

attribute [instance] isFinite_pos isFinite_neg

local instance instIsFiniteMeasureOnCompactsAddLocal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasureOnCompacts (μ + ν) :=
  ⟨fun _ hK ↦ by simp [ENNReal.add_lt_top, hK.measure_lt_top]⟩

/-! ### 1. Minimal Jordan uniqueness and algebraic operations -/

section Basic

private lemma le_of_mutuallySingular_of_add_le {α : Type*} [MeasurableSpace α]
    {μ₁ ν₁ μ₂ ν₂ : Measure α} (h₁ : μ₁ ⟂ₘ ν₁) (hle : μ₁ + ν₂ ≤ μ₂ + ν₁) : μ₁ ≤ μ₂ := by
  rcases h₁ with ⟨S, hS, hμ₁S, hν₁Sc⟩
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  have hAS : μ₁ (A ∩ S) = 0 := measure_mono_null inter_subset_right hμ₁S
  have hASc : ν₁ (A ∩ Sᶜ) = 0 := measure_mono_null inter_subset_right hν₁Sc
  calc μ₁ A = μ₁ (A ∩ S) + μ₁ (A ∩ Sᶜ) := by
        rw [← measure_union (disjoint_compl_right.mono inf_le_right inf_le_right)
          (hA.inter hS.compl), inter_union_compl]
    _ = μ₁ (A ∩ Sᶜ) := by rw [hAS, zero_add]
    _ ≤ (μ₁ + ν₂) (A ∩ Sᶜ) := self_le_add_right _ _
    _ ≤ (μ₂ + ν₁) (A ∩ Sᶜ) := hle (A ∩ Sᶜ)
    _ = μ₂ (A ∩ Sᶜ) := by simp [hASc]
    _ ≤ μ₂ A := measure_mono inter_subset_left

/-- Minimal Jordan decompositions are unique: if `μ₁ ⟂ₘ ν₁`, `μ₂ ⟂ₘ ν₂`, and `μ₁ + ν₂ = μ₂ + ν₁`,
then `μ₁ = μ₂` and `ν₁ = ν₂` without any finiteness assumptions. -/
theorem eq_of_posPart_add_eq {X : Type*} [MeasurableSpace X] {μ₁ ν₁ μ₂ ν₂ : Measure X}
    (h₁ : μ₁ ⟂ₘ ν₁) (h₂ : μ₂ ⟂ₘ ν₂) (h : μ₁ + ν₂ = μ₂ + ν₁) : μ₁ = μ₂ ∧ ν₁ = ν₂ := by
  have h' : ν₁ + μ₂ = ν₂ + μ₁ := by simpa [add_comm] using h.symm
  exact ⟨le_antisymm (le_of_mutuallySingular_of_add_le h₁ h.le)
      (le_of_mutuallySingular_of_add_le h₂ h.symm.le),
    le_antisymm (le_of_mutuallySingular_of_add_le h₁.symm h'.le)
      (le_of_mutuallySingular_of_add_le h₂.symm h'.symm.le)⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Two locally finite signed measures are equal if and only if their cross-sums of positive and
negative variations agree. -/
theorem eq_iff_add_eq {m₁ m₂ : LocallyFiniteSignedMeasure X} :
    m₁ = m₂ ↔ m₁.posPart + m₂.negPart = m₂.posPart + m₁.negPart :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦
    let ⟨hp, hn⟩ := eq_of_posPart_add_eq m₁.mutuallySingular m₂.mutuallySingular h
    LocallyFiniteSignedMeasure.ext hp hn⟩

/-- Embed a nonnegative locally finite measure into `LocallyFiniteSignedMeasure X`. -/
@[expose]
def ofMeasure (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : LocallyFiniteSignedMeasure X :=
  ⟨μ, 0, inferInstance, inferInstance, Measure.MutuallySingular.zero_right⟩

/-- Definitional characterization of `ofMeasure μ`. -/
theorem ofMeasure_def (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    ofMeasure μ = ⟨μ, 0, inferInstance, inferInstance, Measure.MutuallySingular.zero_right⟩ := rfl

@[simp, grind =] theorem posPart_ofMeasure (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (ofMeasure μ).posPart = μ := rfl

@[simp, grind =] theorem negPart_ofMeasure (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (ofMeasure μ).negPart = 0 := rfl

/-- The zero locally finite signed measure. -/
instance instZero : Zero (LocallyFiniteSignedMeasure X) := ⟨ofMeasure 0⟩

@[simp, grind =] theorem posPart_zero : (0 : LocallyFiniteSignedMeasure X).posPart = 0 := rfl

@[simp, grind =] theorem negPart_zero : (0 : LocallyFiniteSignedMeasure X).negPart = 0 := rfl

@[simp, grind =] theorem ofMeasure_zero : ofMeasure (0 : Measure X) = 0 := rfl

/-- Negation of a locally finite signed measure swaps its positive and negative variations. -/
instance instNeg : Neg (LocallyFiniteSignedMeasure X) where
  neg m := ⟨m.negPart, m.posPart, m.isFinite_neg, m.isFinite_pos, m.mutuallySingular.symm⟩

@[simp, grind =] theorem posPart_neg (m : LocallyFiniteSignedMeasure X) :
    (-m).posPart = m.negPart := rfl

@[simp, grind =] theorem negPart_neg (m : LocallyFiniteSignedMeasure X) :
    (-m).negPart = m.posPart := rfl

/-- Negation on `LocallyFiniteSignedMeasure X` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg (LocallyFiniteSignedMeasure X) where
  neg_neg _ := LocallyFiniteSignedMeasure.ext rfl rfl

/-- Total variation `|m| = m⁺ + m⁻` of a locally finite signed measure. -/
@[expose]
def totalVariation (m : LocallyFiniteSignedMeasure X) : Measure X := m.posPart + m.negPart

/-- Definitional characterization of `m.totalVariation`. -/
theorem totalVariation_def (m : LocallyFiniteSignedMeasure X) :
    m.totalVariation = m.posPart + m.negPart := rfl

/-- The total variation of a locally finite signed measure is finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsTotalVariation (m : LocallyFiniteSignedMeasure X) :
    IsFiniteMeasureOnCompacts m.totalVariation := by rw [totalVariation_def]; infer_instance

@[simp, grind =] theorem totalVariation_zero :
    (0 : LocallyFiniteSignedMeasure X).totalVariation = 0 := by simp [totalVariation_def]

@[simp, grind =] theorem totalVariation_neg (m : LocallyFiniteSignedMeasure X) :
    (-m).totalVariation = m.totalVariation := by simp [totalVariation_def, add_comm]

@[simp, grind =] theorem totalVariation_ofMeasure (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (ofMeasure μ).totalVariation = μ := by simp [totalVariation_def]

@[simp] theorem totalVariation_eq_zero_iff {m : LocallyFiniteSignedMeasure X} :
    m.totalVariation = 0 ↔ m = 0 :=
  ⟨fun h ↦ LocallyFiniteSignedMeasure.ext
    (le_antisymm ((Measure.le_add_right le_rfl).trans_eq h) bot_le)
    (le_antisymm ((Measure.le_add_left le_rfl).trans_eq h) bot_le), fun h ↦ by simp [h]⟩

/-- Restrict a locally finite signed measure to a set `s` by restricting both variations. -/
@[expose]
def restrict (m : LocallyFiniteSignedMeasure X) (s : Set X) : LocallyFiniteSignedMeasure X :=
  ⟨m.posPart.restrict s, m.negPart.restrict s, inferInstance, inferInstance,
    m.mutuallySingular.mono_ac Measure.restrict_le_self.absolutelyContinuous
      Measure.restrict_le_self.absolutelyContinuous⟩

/-- Definitional characterization of `m.restrict s`. -/
theorem restrict_def (m : LocallyFiniteSignedMeasure X) (s : Set X) :
    m.restrict s = ⟨m.posPart.restrict s, m.negPart.restrict s, inferInstance, inferInstance,
      m.mutuallySingular.mono_ac Measure.restrict_le_self.absolutelyContinuous
        Measure.restrict_le_self.absolutelyContinuous⟩ := rfl

@[simp, grind =] theorem posPart_restrict (m : LocallyFiniteSignedMeasure X) (s : Set X) :
    (m.restrict s).posPart = m.posPart.restrict s := rfl

@[simp, grind =] theorem negPart_restrict (m : LocallyFiniteSignedMeasure X) (s : Set X) :
    (m.restrict s).negPart = m.negPart.restrict s := rfl

@[simp, grind =] theorem totalVariation_restrict (m : LocallyFiniteSignedMeasure X) (s : Set X) :
    (m.restrict s).totalVariation = m.totalVariation.restrict s := by
  simp [totalVariation_def, Measure.restrict_add]

@[simp] theorem restrict_univ (m : LocallyFiniteSignedMeasure X) : m.restrict univ = m :=
  LocallyFiniteSignedMeasure.ext (by simp) (by simp)

/-- Real scalar multiplication on `LocallyFiniteSignedMeasure X`. -/
instance instSMulReal : SMul ℝ (LocallyFiniteSignedMeasure X) where
  smul c m :=
    { posPart := ENNReal.ofReal c • m.posPart + ENNReal.ofReal (-c) • m.negPart
      negPart := ENNReal.ofReal (-c) • m.posPart + ENNReal.ofReal c • m.negPart
      isFinite_pos := by
        have := IsFiniteMeasureOnCompacts.smul m.posPart (c := ENNReal.ofReal c) (by simp)
        have := IsFiniteMeasureOnCompacts.smul m.negPart (c := ENNReal.ofReal (-c)) (by simp)
        infer_instance
      isFinite_neg := by
        have := IsFiniteMeasureOnCompacts.smul m.posPart (c := ENNReal.ofReal (-c)) (by simp)
        have := IsFiniteMeasureOnCompacts.smul m.negPart (c := ENNReal.ofReal c) (by simp)
        infer_instance
      mutuallySingular := by
        rcases le_total 0 c with hc | hc
        · simp only [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc), zero_smul, add_zero, zero_add]
          exact ((m.mutuallySingular.smul _).symm.smul _).symm
        · simp only [ENNReal.ofReal_eq_zero.mpr hc, zero_smul, zero_add, add_zero]
          exact ((m.mutuallySingular.symm.smul _).symm.smul _).symm }

@[simp] theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (m : LocallyFiniteSignedMeasure X) :
    (c • m).posPart = ENNReal.ofReal c • m.posPart := by
  change ENNReal.ofReal c • m.posPart + ENNReal.ofReal (-c) • m.negPart = _
  simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc)]

@[simp] theorem negPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (m : LocallyFiniteSignedMeasure X) :
    (c • m).negPart = ENNReal.ofReal c • m.negPart := by
  change ENNReal.ofReal (-c) • m.posPart + ENNReal.ofReal c • m.negPart = _
  simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc)]

@[simp] theorem posPart_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (m : LocallyFiniteSignedMeasure X) :
    (c • m).posPart = ENNReal.ofReal (-c) • m.negPart := by
  change ENNReal.ofReal c • m.posPart + ENNReal.ofReal (-c) • m.negPart = _
  simp [ENNReal.ofReal_eq_zero.mpr hc]

@[simp] theorem negPart_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (m : LocallyFiniteSignedMeasure X) :
    (c • m).negPart = ENNReal.ofReal (-c) • m.posPart := by
  change ENNReal.ofReal (-c) • m.posPart + ENNReal.ofReal c • m.negPart = _
  simp [ENNReal.ofReal_eq_zero.mpr hc]

private lemma ofReal_sub_add_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a - b) + ENNReal.ofReal b = ENNReal.ofReal (b - a) + ENNReal.ofReal a := by
  rcases le_total b a with h | h
  · rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) hb, sub_add_cancel,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), zero_add]
  · rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) ha, sub_add_cancel,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), zero_add]

private lemma ofReal_add_smul_eq (a b : ℝ) :
    ENNReal.ofReal (a + b) + ENNReal.ofReal (-a) + ENNReal.ofReal (-b) =
      ENNReal.ofReal (-(a + b)) + ENNReal.ofReal a + ENNReal.ofReal b := by
  have hm (x : ℝ) : ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
    rcases le_total 0 x with hx | hx <;> simp [hx]
  have hx (x : ℝ) : max x 0 - max (-x) 0 = x := by rcases le_total 0 x with h | h <;> simp [h]
  rw [hm (a + b), hm (-a), hm (-b), hm (-(a + b)), hm a, hm b,
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
  congr 1; linarith [hx a, hx b, hx (a + b)]

section SigmaCompact

variable [SigmaCompactSpace X]

/-- Minimal Jordan decomposition of the formal difference `μ - ν` of two locally finite measures
on a `σ`-compact space, constructed via Radon–Nikodym densities against `μ + ν`. -/
@[expose]
def ofMeasureSub (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] : LocallyFiniteSignedMeasure X where
  posPart := (μ + ν).withDensity fun x ↦
    ENNReal.ofReal ((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal)
  negPart := (μ + ν).withDensity fun x ↦
    ENNReal.ofReal (-((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal))
  isFinite_pos := ⟨fun K hK ↦
    (((withDensity_mono (ae_of_all _ fun _ ↦ (ENNReal.ofReal_mono
      (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le)).trans_eq
      (Measure.withDensity_rnDeriv_eq μ (μ + ν)
        (Measure.le_add_right le_rfl).absolutelyContinuous) : _ ≤ μ) K).trans_lt hK.measure_lt_top⟩
  isFinite_neg := ⟨fun K hK ↦
    (((withDensity_mono (ae_of_all _ fun _ ↦ by
      rw [neg_sub]
      exact (ENNReal.ofReal_mono (sub_le_self _ ENNReal.toReal_nonneg)).trans
        ENNReal.ofReal_toReal_le)).trans_eq
      (Measure.withDensity_rnDeriv_eq ν (μ + ν)
        (Measure.le_add_left le_rfl).absolutelyContinuous) : _ ≤ ν) K).trans_lt hK.measure_lt_top⟩
  mutuallySingular := withDensity_ofReal_mutuallySingular <|
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Positive variation of `ofMeasureSub μ ν` is dominated by `μ`. -/
theorem posPart_ofMeasureSub_le (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] : (ofMeasureSub μ ν).posPart ≤ μ :=
  (withDensity_mono (ae_of_all _ fun _ ↦ (ENNReal.ofReal_mono
    (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le)).trans_eq
    (Measure.withDensity_rnDeriv_eq μ (μ + ν) (Measure.le_add_right le_rfl).absolutelyContinuous)

/-- Negative variation of `ofMeasureSub μ ν` is dominated by `ν`. -/
theorem negPart_ofMeasureSub_le (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] : (ofMeasureSub μ ν).negPart ≤ ν :=
  (withDensity_mono (ae_of_all _ fun _ ↦ by
    rw [neg_sub]
    exact (ENNReal.ofReal_mono (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le)).trans_eq
    (Measure.withDensity_rnDeriv_eq ν (μ + ν) (Measure.le_add_left le_rfl).absolutelyContinuous)

/-- Exact cross-addition identity `(ofMeasureSub μ ν).posPart + ν = (ofMeasureSub μ ν).negPart + μ`
characterizing the Jordan decomposition of `μ - ν`. -/
theorem posPart_ofMeasureSub_add (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] :
    (ofMeasureSub μ ν).posPart + ν = (ofMeasureSub μ ν).negPart + μ := by
  set lam := μ + ν
  have hμ := Measure.withDensity_rnDeriv_eq μ lam (Measure.le_add_right le_rfl).absolutelyContinuous
  have hν := Measure.withDensity_rnDeriv_eq ν lam (Measure.le_add_left le_rfl).absolutelyContinuous
  have hd : Measurable fun x ↦ (μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  calc (ofMeasureSub μ ν).posPart + ν = lam.withDensity (fun x ↦ ENNReal.ofReal
          ((μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal)) +
          lam.withDensity (ν.rnDeriv lam) := congrArg _ hν.symm
    _ = lam.withDensity (fun x ↦ ENNReal.ofReal
          ((μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal) + ν.rnDeriv lam x) :=
        (withDensity_add_left hd.ennreal_ofReal _).symm
    _ = lam.withDensity (fun x ↦ ENNReal.ofReal
          (-((μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal)) + μ.rnDeriv lam x) := by
        refine withDensity_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top μ lam, Measure.rnDeriv_lt_top ν lam] with x hxμ hxν
        have h := ofReal_sub_add_eq (a := (μ.rnDeriv lam x).toReal) (b := (ν.rnDeriv lam x).toReal)
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have hnb : (ν.rnDeriv lam x).toReal - (μ.rnDeriv lam x).toReal =
            -((μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal) := (neg_sub _ _).symm
        rwa [ENNReal.ofReal_toReal hxμ.ne, ENNReal.ofReal_toReal hxν.ne, hnb] at h
    _ = (ofMeasureSub μ ν).negPart + lam.withDensity (μ.rnDeriv lam) :=
        withDensity_add_left hd.neg.ennreal_ofReal _
    _ = (ofMeasureSub μ ν).negPart + μ := congrArg _ hμ

/-- Characterization of equality with `ofMeasureSub μ ν` via the cross-addition identity. -/
theorem eq_ofMeasureSub_iff {m : LocallyFiniteSignedMeasure X} {μ ν : Measure X}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    m = ofMeasureSub μ ν ↔ m.posPart + ν = m.negPart + μ := by
  refine ⟨fun h ↦ h ▸ posPart_ofMeasureSub_add μ ν, fun h ↦ eq_iff_add_eq.mpr ?_⟩
  have hw := posPart_ofMeasureSub_add μ ν
  refine (Measure.add_left_inj ν _ _).mp ?_
  calc m.posPart + (ofMeasureSub μ ν).negPart + ν = (m.posPart + ν) + (ofMeasureSub μ ν).negPart :=
        by abel
    _ = m.negPart + ((ofMeasureSub μ ν).negPart + μ) := by rw [h]; abel
    _ = (ofMeasureSub μ ν).posPart + m.negPart + ν := by rw [← hw]; abel

@[simp] theorem ofMeasureSub_zero_right (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    ofMeasureSub μ 0 = ofMeasure μ := (eq_ofMeasureSub_iff.mpr (by simp)).symm

@[simp] theorem ofMeasureSub_zero_left (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    ofMeasureSub 0 μ = -ofMeasure μ := (eq_ofMeasureSub_iff.mpr (by simp)).symm

/-- Addition of locally finite signed measures on a `σ`-compact space. -/
instance instAdd : Add (LocallyFiniteSignedMeasure X) where
  add m₁ m₂ := ofMeasureSub (m₁.posPart + m₂.posPart) (m₁.negPart + m₂.negPart)

@[simp] theorem posPart_add_add_negPart (m₁ m₂ : LocallyFiniteSignedMeasure X) :
    (m₁ + m₂).posPart + (m₁.negPart + m₂.negPart) =
      (m₁ + m₂).negPart + (m₁.posPart + m₂.posPart) :=
  posPart_ofMeasureSub_add (m₁.posPart + m₂.posPart) (m₁.negPart + m₂.negPart)

/-- `LocallyFiniteSignedMeasure X` is an additive commutative group on any `σ`-compact space. -/
instance instAddCommGroup : AddCommGroup (LocallyFiniteSignedMeasure X) where
  add_assoc m₁ m₂ m₃ := by
    refine eq_ofMeasureSub_iff.mpr ((Measure.add_left_inj
      ((m₁ + m₂).negPart + (m₂.negPart + m₃.negPart)) _ _).mp ?_)
    have h12 := posPart_add_add_negPart m₁ m₂
    have h23 := posPart_add_add_negPart m₂ m₃
    have hL := posPart_add_add_negPart (m₁ + m₂) m₃
    calc (m₁ + m₂ + m₃).posPart + (m₁.negPart + (m₂ + m₃).negPart) +
            ((m₁ + m₂).negPart + (m₂.negPart + m₃.negPart)) =
          ((m₁ + m₂ + m₃).posPart + ((m₁ + m₂).negPart + m₃.negPart)) +
            m₁.negPart + m₂.negPart + (m₂ + m₃).negPart := by abel
      _ = (m₁ + m₂ + m₃).negPart + ((m₁ + m₂).posPart + (m₁.negPart + m₂.negPart)) +
            m₃.posPart + (m₂ + m₃).negPart := by rw [hL]; abel
      _ = (m₁ + m₂ + m₃).negPart + m₁.posPart +
            ((m₂ + m₃).negPart + (m₂.posPart + m₃.posPart)) + (m₁ + m₂).negPart := by rw [h12]; abel
      _ = (m₁ + m₂ + m₃).negPart + (m₁.posPart + (m₂ + m₃).posPart) +
            ((m₁ + m₂).negPart + (m₂.negPart + m₃.negPart)) := by rw [← h23]; abel
  zero_add m := (eq_ofMeasureSub_iff.mpr (by simp [add_comm])).symm
  add_zero m := (eq_ofMeasureSub_iff.mpr (by simp [add_comm])).symm
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel m := (eq_ofMeasureSub_iff.mpr (by simp [add_comm])).symm
  add_comm m₁ m₂ := eq_ofMeasureSub_iff.mpr (by simp [add_comm])

/-- `LocallyFiniteSignedMeasure X` is a real vector space on any `σ`-compact space. -/
instance instModuleReal : Module ℝ (LocallyFiniteSignedMeasure X) where
  one_smul m := LocallyFiniteSignedMeasure.ext
    (by simp [posPart_smul_of_nonneg]) (by simp [negPart_smul_of_nonneg])
  mul_smul a b m := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · exact LocallyFiniteSignedMeasure.ext
        (by simp [posPart_smul_of_nonneg, ha, hb, mul_nonneg ha hb, ENNReal.ofReal_mul ha,
          smul_smul])
        (by simp [negPart_smul_of_nonneg, ha, hb, mul_nonneg ha hb, ENNReal.ofReal_mul ha,
          smul_smul])
    · exact LocallyFiniteSignedMeasure.ext
        (by simp [posPart_smul_of_nonneg, posPart_smul_of_nonpos, ha, hb,
          mul_nonpos_of_nonneg_of_nonpos ha hb, ← mul_neg, ENNReal.ofReal_mul ha, smul_smul])
        (by simp [negPart_smul_of_nonpos, ha, hb,
          mul_nonpos_of_nonneg_of_nonpos ha hb, ← mul_neg, ENNReal.ofReal_mul ha, smul_smul])
    · have hna : 0 ≤ -a := neg_nonneg.mpr ha
      exact LocallyFiniteSignedMeasure.ext
        (by simp [posPart_smul_of_nonpos, ha, hb,
          mul_nonpos_of_nonpos_of_nonneg ha hb, ← neg_mul, ENNReal.ofReal_mul hna, smul_smul])
        (by simp [negPart_smul_of_nonpos, ha, hb,
          mul_nonpos_of_nonpos_of_nonneg ha hb, ← neg_mul, ENNReal.ofReal_mul hna, smul_smul])
    · have hna : 0 ≤ -a := neg_nonneg.mpr ha
      have hab : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos ha hb
      exact LocallyFiniteSignedMeasure.ext
        (by rw [posPart_smul_of_nonneg hab, posPart_smul_of_nonpos ha, negPart_smul_of_nonpos hb,
          ← neg_mul_neg a b, ENNReal.ofReal_mul hna, smul_smul])
        (by rw [negPart_smul_of_nonneg hab, negPart_smul_of_nonpos ha, posPart_smul_of_nonpos hb,
          ← neg_mul_neg a b, ENNReal.ofReal_mul hna, smul_smul])
  smul_zero c := by
    rcases le_total 0 c with hc | hc
    · exact LocallyFiniteSignedMeasure.ext
        (by simp [posPart_smul_of_nonneg hc]) (by simp [negPart_smul_of_nonneg hc])
    · exact LocallyFiniteSignedMeasure.ext
        (by simp [posPart_smul_of_nonpos hc]) (by simp [negPart_smul_of_nonpos hc])
  smul_add c m₁ m₂ := by
    refine eq_ofMeasureSub_iff.mpr ?_
    rcases le_total 0 c with hc | hc
    · simp only [posPart_smul_of_nonneg hc, negPart_smul_of_nonneg hc, ← smul_add]
      exact congrArg (ENNReal.ofReal c • ·) (posPart_add_add_negPart m₁ m₂)
    · simp only [posPart_smul_of_nonpos hc, negPart_smul_of_nonpos hc, ← smul_add]
      exact congrArg (ENNReal.ofReal (-c) • ·) (posPart_add_add_negPart m₁ m₂).symm
  add_smul a b m := by
    refine eq_ofMeasureSub_iff.mpr ?_
    change (ENNReal.ofReal (a + b) • m.posPart + ENNReal.ofReal (-(a + b)) • m.negPart) +
        ((ENNReal.ofReal (-a) • m.posPart + ENNReal.ofReal a • m.negPart) +
          (ENNReal.ofReal (-b) • m.posPart + ENNReal.ofReal b • m.negPart)) =
      (ENNReal.ofReal (-(a + b)) • m.posPart + ENNReal.ofReal (a + b) • m.negPart) +
        ((ENNReal.ofReal a • m.posPart + ENNReal.ofReal (-a) • m.negPart) +
          (ENNReal.ofReal b • m.posPart + ENNReal.ofReal (-b) • m.negPart))
    have h₁ := congrArg (· • m.posPart) (ofReal_add_smul_eq a b)
    have h₂ := congrArg (· • m.negPart) (ofReal_add_smul_eq (-a) (-b))
    simp only [add_smul, neg_neg, ← neg_add] at h₁ h₂
    calc _ = (ENNReal.ofReal (a + b) • m.posPart + ENNReal.ofReal (-a) • m.posPart +
            ENNReal.ofReal (-b) • m.posPart) +
            (ENNReal.ofReal (-(a + b)) • m.negPart + ENNReal.ofReal a • m.negPart +
              ENNReal.ofReal b • m.negPart) := by abel
      _ = _ := by rw [h₁, h₂]; abel
  zero_smul m := LocallyFiniteSignedMeasure.ext
    (by simp [posPart_smul_of_nonneg]) (by simp [negPart_smul_of_nonneg])

/-- Difference of two embedded positive measures agrees with `ofMeasureSub μ ν`. -/
@[simp] theorem ofMeasure_sub (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] : ofMeasure μ - ofMeasure ν = ofMeasureSub μ ν := by
  symm; rw [sub_eq_add_neg]
  change ofMeasureSub μ ν = ofMeasureSub
    ((ofMeasure μ).posPart + (-ofMeasure ν).posPart)
    ((ofMeasure μ).negPart + (-ofMeasure ν).negPart)
  exact eq_ofMeasureSub_iff.mpr (by simpa using posPart_ofMeasureSub_add μ ν)

/-- Minimal Jordan difference of `m.posPart` and `m.negPart` recovers `m`. -/
@[simp] theorem ofMeasureSub_posPart_negPart (m : LocallyFiniteSignedMeasure X) :
    ofMeasureSub m.posPart m.negPart = m :=
  (eq_ofMeasureSub_iff.mpr (add_comm _ _)).symm

/-- Every locally finite signed measure is the difference of its positive and negative
variations. -/
theorem ofMeasure_posPart_sub_negPart (m : LocallyFiniteSignedMeasure X) :
    ofMeasure m.posPart - ofMeasure m.negPart = m := by
  rw [ofMeasure_sub, ofMeasureSub_posPart_negPart]

/-- Embedding locally finite positive measures is additive. -/
@[simp] theorem ofMeasure_add (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts (μ + ν)] :
    ofMeasure (μ + ν) = ofMeasure μ + ofMeasure ν := eq_ofMeasureSub_iff.mpr (by simp)

private lemma parts_add_eq_of_mutuallySingular {m₁ m₂ : LocallyFiniteSignedMeasure X}
    (h₁₂ : m₁.posPart ⟂ₘ m₂.negPart) (h₂₁ : m₂.posPart ⟂ₘ m₁.negPart) :
    (m₁ + m₂).posPart = m₁.posPart + m₂.posPart ∧
      (m₁ + m₂).negPart = m₁.negPart + m₂.negPart :=
  eq_of_posPart_add_eq (m₁ + m₂).mutuallySingular
    ((m₁.mutuallySingular.add_right h₁₂).add_left (h₂₁.add_right m₂.mutuallySingular))
    ((posPart_add_add_negPart m₁ m₂).trans (add_comm _ _))

/-- Positive variation of `m₁ + m₂` is additive when cross-variations are mutually singular. -/
theorem posPart_add_eq_of_mutuallySingular {m₁ m₂ : LocallyFiniteSignedMeasure X}
    (h₁₂ : m₁.posPart ⟂ₘ m₂.negPart) (h₂₁ : m₂.posPart ⟂ₘ m₁.negPart) :
    (m₁ + m₂).posPart = m₁.posPart + m₂.posPart :=
  (parts_add_eq_of_mutuallySingular h₁₂ h₂₁).1

/-- Negative variation of `m₁ + m₂` is additive when cross-variations are mutually singular. -/
theorem negPart_add_eq_of_mutuallySingular {m₁ m₂ : LocallyFiniteSignedMeasure X}
    (h₁₂ : m₁.posPart ⟂ₘ m₂.negPart) (h₂₁ : m₂.posPart ⟂ₘ m₁.negPart) :
    (m₁ + m₂).negPart = m₁.negPart + m₂.negPart :=
  (parts_add_eq_of_mutuallySingular h₁₂ h₂₁).2

/-- Total variation of `m₁ + m₂` is additive when `m₁` and `m₂` have mutually singular total
variations. -/
theorem totalVariation_add_of_mutuallySingular {m₁ m₂ : LocallyFiniteSignedMeasure X}
    (h : m₁.totalVariation ⟂ₘ m₂.totalVariation) :
    (m₁ + m₂).totalVariation = m₁.totalVariation + m₂.totalVariation := by
  have h₁₂ := h.mono_ac (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous
  have h₂₁ := h.symm.mono_ac (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous
  simp only [totalVariation_def, posPart_add_eq_of_mutuallySingular h₁₂ h₂₁,
    negPart_add_eq_of_mutuallySingular h₁₂ h₂₁]; abel

end SigmaCompact
end Basic

/-! ### 2. Signed density measures for locally integrable real weights -/

section WithDensity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Signed measure `g · ν` associated to a locally integrable real density `g` with respect to an
`s`-finite measure `ν`. -/
@[expose]
def withDensity (ν : Measure X) [SFinite ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) : LocallyFiniteSignedMeasure X where
  posPart := ν.withDensity fun x ↦ ENNReal.ofReal (g x)
  negPart := ν.withDensity fun x ↦ ENNReal.ofReal (-g x)
  isFinite_pos := ⟨fun K hK ↦ by
    rw [withDensity_apply' _ K]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hg.integrableOn_isCompact hK).2
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_mono (le_abs_self (g x))⟩
  isFinite_neg := ⟨fun K hK ↦ by
    rw [withDensity_apply' _ K]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hg.integrableOn_isCompact hK).2
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_mono (neg_le_abs (g x))⟩
  mutuallySingular := by
    obtain ⟨m₁, hm₁_meas, hm₁_le, hm₁_eq⟩ :=
      exists_measurable_le_withDensity_eq ν fun x ↦ ENNReal.ofReal (g x)
    obtain ⟨m₂, hm₂_meas, hm₂_le, hm₂_eq⟩ :=
      exists_measurable_le_withDensity_eq ν fun x ↦ ENNReal.ofReal (-g x)
    rw [← hm₁_eq, ← hm₂_eq]
    have hS : MeasurableSet {x | m₁ x = 0} := hm₁_meas (measurableSet_singleton 0)
    refine ⟨{x | m₁ x = 0}, hS, ?_, ?_⟩
    · rw [withDensity_apply _ hS, lintegral_eq_zero_iff hm₁_meas]
      exact (ae_restrict_mem hS).mono fun _ hx ↦ hx
    · rw [withDensity_apply _ hS.compl, lintegral_eq_zero_iff hm₂_meas]
      refine (ae_restrict_mem hS.compl).mono fun x hx ↦ nonpos_iff_eq_zero.mp ((hm₂_le x).trans ?_)
      have hg_pos : 0 < g x := ENNReal.ofReal_pos.mp ((pos_iff_ne_zero.mpr hx).trans_le (hm₁_le x))
      simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hg_pos.le)]

@[simp, grind =] theorem posPart_withDensity (ν : Measure X) [SFinite ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) :
    (withDensity ν g hg).posPart = ν.withDensity fun x ↦ ENNReal.ofReal (g x) := rfl

@[simp, grind =] theorem negPart_withDensity (ν : Measure X) [SFinite ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) :
    (withDensity ν g hg).negPart = ν.withDensity fun x ↦ ENNReal.ofReal (-g x) := rfl

@[simp] theorem neg_withDensity (ν : Measure X) [SFinite ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) : -withDensity ν g hg = withDensity ν (-g) hg.neg :=
  LocallyFiniteSignedMeasure.ext (by simp) (by simp)

@[simp] theorem withDensity_zero (ν : Measure X) [SFinite ν] :
    withDensity ν (0 : X → ℝ) locallyIntegrable_zero = 0 :=
  LocallyFiniteSignedMeasure.ext (by simp) (by simp)

private lemma aemeasurable_of_locallyIntegrable_sigmaCompact [SigmaCompactSpace X]
    {ν : Measure X} {g : X → ℝ} (hg : LocallyIntegrable g ν) : AEMeasurable g ν := by
  refine AEStronglyMeasurable.aemeasurable ?_
  rw [← Measure.restrict_univ (μ := ν), ← iUnion_compactCovering X, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ (hg.integrableOn_isCompact (isCompact_compactCovering X n)).aestronglyMeasurable

private lemma posPart_withDensity_eq_mk (ν : Measure X) [SFinite ν] {g : X → ℝ}
    (hg : LocallyIntegrable g ν) (hgm : AEMeasurable g ν) :
    (withDensity ν g hg).posPart = ν.withDensity fun x ↦ ENNReal.ofReal (hgm.mk g x) :=
  withDensity_congr_ae (hgm.ae_eq_mk.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

private lemma negPart_withDensity_eq_mk (ν : Measure X) [SFinite ν] {g : X → ℝ}
    (hg : LocallyIntegrable g ν) (hgm : AEMeasurable g ν) :
    (withDensity ν g hg).negPart = ν.withDensity fun x ↦ ENNReal.ofReal (-hgm.mk g x) :=
  withDensity_congr_ae (hgm.ae_eq_mk.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (-t)) hx)

end WithDensity

/-! ### 3. Integration, absolute continuity, and Radon–Nikodym derivatives -/

section IntegrationAndRN

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A real test function `φ` is integrable with respect to `m` if it is integrable with respect to
both variations `m.posPart` and `m.negPart`. -/
@[expose]
def Integrable (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) : Prop :=
  MeasureTheory.Integrable φ m.posPart ∧ MeasureTheory.Integrable φ m.negPart

/-- Definitional characterization of `m.Integrable φ`. -/
theorem integrable_def (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    m.Integrable φ =
      (MeasureTheory.Integrable φ m.posPart ∧ MeasureTheory.Integrable φ m.negPart) := rfl

@[simp, grind =] theorem integrable_iff (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    m.Integrable φ ↔ MeasureTheory.Integrable φ m.posPart ∧ MeasureTheory.Integrable φ m.negPart :=
  Iff.rfl

/-- Integrability with respect to `m` is equivalent to integrability with respect to `|m|`. -/
theorem integrable_iff_totalVariation (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    m.Integrable φ ↔ MeasureTheory.Integrable φ m.totalVariation := integrable_add_measure.symm

/-- Every continuous function with compact support is integrable against any locally finite signed
measure on an opens-measurable space. -/
theorem integrable_of_hasCompactSupport [OpensMeasurableSpace X] {φ : X → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (m : LocallyFiniteSignedMeasure X) : m.Integrable φ :=
  ⟨hφ.integrable_of_hasCompactSupport hφc, hφ.integrable_of_hasCompactSupport hφc⟩

/-- Integral of `φ : X → ℝ` against a locally finite signed measure `m`, defined as the difference
of Bochner integrals against `m.posPart` and `m.negPart`. -/
@[expose]
def integral (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) : ℝ :=
  ∫ x, φ x ∂m.posPart - ∫ x, φ x ∂m.negPart

/-- Definitional characterization of `m.integral φ`. -/
theorem integral_def (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    m.integral φ = ∫ x, φ x ∂m.posPart - ∫ x, φ x ∂m.negPart := rfl

@[simp, grind =] theorem integral_zero (φ : X → ℝ) :
    (0 : LocallyFiniteSignedMeasure X).integral φ = 0 := by simp [integral_def]

@[simp, grind =] theorem integral_neg (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    (-m).integral φ = -m.integral φ := by simp [integral_def]

@[simp, grind =] theorem integral_ofMeasure (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (φ : X → ℝ) : (ofMeasure μ).integral φ = ∫ x, φ x ∂μ := by simp [integral_def]

@[simp] theorem integral_const_mul (m : LocallyFiniteSignedMeasure X) (c : ℝ) (φ : X → ℝ) :
    m.integral (fun x ↦ c * φ x) = c * m.integral φ := by
  simp [integral_def, MeasureTheory.integral_const_mul, mul_sub]

@[simp] theorem integral_smul_measure (c : ℝ) (m : LocallyFiniteSignedMeasure X) (φ : X → ℝ) :
    (c • m).integral φ = c * m.integral φ := by
  rcases le_total 0 c with hc | hc
  · simp [integral_def, posPart_smul_of_nonneg hc, negPart_smul_of_nonneg hc,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hc, mul_sub]
  · simp [integral_def, posPart_smul_of_nonpos hc, negPart_smul_of_nonpos hc,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (neg_nonneg.mpr hc)]; ring

/-- Linearity of `integral` in the integrand for `m`-integrable functions. -/
theorem integral_add {m : LocallyFiniteSignedMeasure X} {φ ψ : X → ℝ}
    (hφ : m.Integrable φ) (hψ : m.Integrable ψ) :
    m.integral (fun x ↦ φ x + ψ x) = m.integral φ + m.integral ψ := by
  simp only [integral_def, MeasureTheory.integral_add hφ.1 hψ.1,
    MeasureTheory.integral_add hφ.2 hψ.2]; ring

/-- Integral against `ofMeasureSub μ ν` equals the difference of Bochner integrals against `μ` and
`ν` whenever `φ` is integrable with respect to both. -/
theorem integral_ofMeasureSub [SigmaCompactSpace X] {μ ν : Measure X}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] {φ : X → ℝ}
    (hμ : MeasureTheory.Integrable φ μ) (hν : MeasureTheory.Integrable φ ν) :
    (ofMeasureSub μ ν).integral φ = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν := by
  have hp := hμ.mono_measure (posPart_ofMeasureSub_le μ ν)
  have hn := hν.mono_measure (negPart_ofMeasureSub_le μ ν)
  have heq := congrArg (fun ρ : Measure X ↦ ∫ x, φ x ∂ρ) (posPart_ofMeasureSub_add μ ν)
  simp only [MeasureTheory.integral_add_measure hp hν,
    MeasureTheory.integral_add_measure hn hμ] at heq
  rw [integral_def]; linarith

/-- Additivity of `integral` in the signed measure argument on `σ`-compact spaces. -/
theorem integral_add_measure [SigmaCompactSpace X] {m₁ m₂ : LocallyFiniteSignedMeasure X}
    {φ : X → ℝ} (h₁ : m₁.Integrable φ) (h₂ : m₂.Integrable φ) :
    (m₁ + m₂).integral φ = m₁.integral φ + m₂.integral φ := by
  change (ofMeasureSub (m₁.posPart + m₂.posPart) (m₁.negPart + m₂.negPart)).integral φ = _
  rw [integral_ofMeasureSub (h₁.1.add_measure h₂.1) (h₁.2.add_measure h₂.2),
    MeasureTheory.integral_add_measure h₁.1 h₂.1, MeasureTheory.integral_add_measure h₁.2 h₂.2,
    integral_def, integral_def]; ring

omit [TopologicalSpace X] in
private lemma setIntegral_withDensity_ofReal {ν : Measure X} {g φ : X → ℝ} {K : Set X}
    (hKm : MeasurableSet K) (hcompl : ∀ x, x ∉ K → φ x = 0)
    (hgm : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) (ν.restrict K)) :
    ∫ x, φ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x in K, (ENNReal.ofReal (g x)).toReal * φ x ∂ν := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, restrict_withDensity hKm,
    integral_withDensity_eq_integral_toReal_smul₀ hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

omit [TopologicalSpace X] in
private lemma integrableOn_ofReal_mul_of_le_abs {ν : Measure X} {f g φ : X → ℝ} {K : Set X}
    {C : ℝ} (hfK : IntegrableOn f K ν)
    (hgm : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) (ν.restrict K))
    (hle : ∀ x, (ENNReal.ofReal (g x)).toReal ≤ |f x|)
    (hφ : AEStronglyMeasurable φ (ν.restrict K)) (hbdd : ∀ᵐ x ∂ν.restrict K, ‖φ x‖ ≤ C) :
    IntegrableOn (fun x ↦ (ENNReal.ofReal (g x)).toReal * φ x) K ν :=
  (hfK.norm.mono hgm.ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hle x)).mul_bdd hφ hbdd

/-- Integration against `withDensity ν g hg` of a compactly supported continuous test function `φ`
equals the Bochner integral `∫ x, g x * φ x ∂ν`. -/
theorem integral_withDensity [OpensMeasurableSpace X] (ν : Measure X) [SFinite ν]
    {g φ : X → ℝ} (hg : LocallyIntegrable g ν) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (withDensity ν g hg).integral φ = ∫ x, g x * φ x ∂ν := by
  set K := tsupport φ
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have hcompl : ∀ x, x ∉ K → φ x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgK : IntegrableOn g K ν := hg.integrableOn_isCompact hφc
  have hgm : AEMeasurable g (ν.restrict K) := hgK.aemeasurable
  have hgmp : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) (ν.restrict K) := hgm.ennreal_ofReal
  have hgmn : AEMeasurable (fun x ↦ ENNReal.ofReal (-g x)) (ν.restrict K) := hgm.neg.ennreal_ofReal
  have hp := setIntegral_withDensity_ofReal hKm hcompl hgmp
  have hn := setIntegral_withDensity_ofReal hKm hcompl hgmn
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  have hbdd : ∀ᵐ x ∂ν.restrict K, ‖φ x‖ ≤ C := ae_restrict_of_forall_mem hKm fun x hx ↦ hC x hx
  have hip : IntegrableOn (fun x ↦ (ENNReal.ofReal (g x)).toReal * φ x) K ν :=
    integrableOn_ofReal_mul_of_le_abs hgK hgmp (fun x ↦ by
      rcases le_total 0 (g x) with hx | hx <;>
        simp [ENNReal.toReal_ofReal, ENNReal.ofReal_eq_zero.mpr, hx, abs_of_nonneg])
      hφ.aestronglyMeasurable hbdd
  have hin : IntegrableOn (fun x ↦ (ENNReal.ofReal (-g x)).toReal * φ x) K ν :=
    integrableOn_ofReal_mul_of_le_abs hgK hgmn (fun x ↦ by
      rcases le_total 0 (g x) with hx | hx <;>
        simp [ENNReal.toReal_ofReal, ENNReal.ofReal_eq_zero.mpr, hx, neg_nonpos.mpr,
          neg_nonneg.mpr, abs_of_nonpos])
      hφ.aestronglyMeasurable hbdd
  rw [integral_def, posPart_withDensity, negPart_withDensity, hp, hn,
    ← MeasureTheory.integral_sub hip hin]
  have hsub (x : X) : (ENNReal.ofReal (g x)).toReal * φ x -
      (ENNReal.ofReal (-g x)).toReal * φ x = g x * φ x := by
    rcases le_total 0 (g x) with hx | hx
    · simp [ENNReal.toReal_ofReal hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
    · simp [ENNReal.ofReal_eq_zero.mpr hx, ENNReal.toReal_ofReal (neg_nonneg.mpr hx)]
  simp_rw [hsub]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hcompl x hx]

/-- Absolute continuity of a locally finite signed measure with respect to a positive measure. -/
@[expose]
def AbsolutelyContinuous (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) : Prop :=
  m.posPart ≪ ρ ∧ m.negPart ≪ ρ

/-- Definitional characterization of `m.AbsolutelyContinuous ρ`. -/
theorem absolutelyContinuous_def (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) :
    m.AbsolutelyContinuous ρ = (m.posPart ≪ ρ ∧ m.negPart ≪ ρ) := rfl

@[simp, grind =] theorem absolutelyContinuous_iff (m : LocallyFiniteSignedMeasure X)
    (ρ : Measure X) : m.AbsolutelyContinuous ρ ↔ m.posPart ≪ ρ ∧ m.negPart ≪ ρ := Iff.rfl

/-- Absolute continuity of `m` with respect to `ρ` is equivalent to `m.totalVariation ≪ ρ`. -/
theorem absolutelyContinuous_iff_totalVariation (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) :
    m.AbsolutelyContinuous ρ ↔ m.totalVariation ≪ ρ :=
  ⟨fun ⟨hp, hn⟩ s hs ↦ by simp [totalVariation_def, hp hs, hn hs], fun h ↦
    ⟨(Measure.le_add_right le_rfl).absolutelyContinuous.trans h,
      (Measure.le_add_left le_rfl).absolutelyContinuous.trans h⟩⟩

/-- Embedding a positive measure `μ ≪ ρ` yields an absolutely continuous signed measure. -/
theorem absolutelyContinuous_ofMeasure {μ ρ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (h : μ ≪ ρ) : (ofMeasure μ).AbsolutelyContinuous ρ := ⟨h, Measure.AbsolutelyContinuous.zero _⟩

/-- Every signed density measure `withDensity ν g hg` is absolutely continuous wrt `ν`. -/
theorem absolutelyContinuous_withDensity (ν : Measure X) [SFinite ν] (g : X → ℝ)
    (hg : LocallyIntegrable g ν) : (withDensity ν g hg).AbsolutelyContinuous ν :=
  ⟨MeasureTheory.withDensity_absolutelyContinuous _ _,
    MeasureTheory.withDensity_absolutelyContinuous _ _⟩

/-- Absolute continuity is preserved under negation. -/
protected theorem AbsolutelyContinuous.neg {m : LocallyFiniteSignedMeasure X} {ρ : Measure X}
    (h : m.AbsolutelyContinuous ρ) : (-m).AbsolutelyContinuous ρ := ⟨h.2, h.1⟩

/-- Absolute continuity is preserved under real scalar multiplication. -/
protected theorem AbsolutelyContinuous.smul {m : LocallyFiniteSignedMeasure X} {ρ : Measure X}
    (h : m.AbsolutelyContinuous ρ) (c : ℝ) : (c • m).AbsolutelyContinuous ρ := by
  rcases le_total 0 c with hc | hc
  · exact ⟨posPart_smul_of_nonneg hc m ▸ h.1.smul_left _,
      negPart_smul_of_nonneg hc m ▸ h.2.smul_left _⟩
  · exact ⟨posPart_smul_of_nonpos hc m ▸ h.2.smul_left _,
      negPart_smul_of_nonpos hc m ▸ h.1.smul_left _⟩

/-- Absolute continuity is preserved under addition on `σ`-compact spaces. -/
protected theorem AbsolutelyContinuous.add [SigmaCompactSpace X]
    {m₁ m₂ : LocallyFiniteSignedMeasure X} {ρ : Measure X}
    (h₁ : m₁.AbsolutelyContinuous ρ) (h₂ : m₂.AbsolutelyContinuous ρ) :
    (m₁ + m₂).AbsolutelyContinuous ρ :=
  ⟨(posPart_ofMeasureSub_le _ _).absolutelyContinuous.trans fun s hs ↦ by simp [h₁.1 hs, h₂.1 hs],
    (negPart_ofMeasureSub_le _ _).absolutelyContinuous.trans fun s hs ↦ by simp [h₁.2 hs, h₂.2 hs]⟩

/-- Real Radon–Nikodym derivative of a locally finite signed measure `m` with respect to `ρ`. -/
@[expose]
def rnDeriv (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) (x : X) : ℝ :=
  (m.posPart.rnDeriv ρ x).toReal - (m.negPart.rnDeriv ρ x).toReal

/-- Definitional characterization of `m.rnDeriv ρ x`. -/
theorem rnDeriv_def (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) (x : X) :
    m.rnDeriv ρ x = (m.posPart.rnDeriv ρ x).toReal - (m.negPart.rnDeriv ρ x).toReal := rfl

/-- The real Radon–Nikodym derivative `m.rnDeriv ρ` is always measurable. -/
@[fun_prop]
theorem measurable_rnDeriv (m : LocallyFiniteSignedMeasure X) (ρ : Measure X) :
    Measurable (m.rnDeriv ρ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
    (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Radon–Nikodym derivative of an embedded positive measure agrees `ρ`-a.e. with its unsigned
Radon–Nikodym derivative cast to `ℝ`. -/
theorem rnDeriv_ofMeasure (μ ρ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (ofMeasure μ).rnDeriv ρ =ᵐ[ρ] fun x ↦ (μ.rnDeriv ρ x).toReal := by
  filter_upwards [Measure.rnDeriv_zero ρ] with x hx; simp [rnDeriv_def, hx]

/-- Radon–Nikodym derivative of `withDensity ν g hg` recovers `g` almost everywhere when `g` is
almost everywhere measurable. -/
theorem rnDeriv_withDensity_of_aemeasurable (ν : Measure X) [SigmaFinite ν] {g : X → ℝ}
    (hg : LocallyIntegrable g ν) (hgm : AEMeasurable g ν) :
    (withDensity ν g hg).rnDeriv ν =ᵐ[ν] g := by
  have hp_eq := posPart_withDensity_eq_mk ν hg hgm
  have hn_eq := negPart_withDensity_eq_mk ν hg hgm
  have hp := hp_eq ▸ Measure.rnDeriv_withDensity ν hgm.measurable_mk.ennreal_ofReal
  have hn := hn_eq ▸ Measure.rnDeriv_withDensity ν
    (hgm.measurable_mk.neg.ennreal_ofReal : Measurable fun x ↦ ENNReal.ofReal (-hgm.mk g x))
  filter_upwards [hp, hn, hgm.ae_eq_mk] with x hpx hnx hgx
  rw [rnDeriv_def, hpx, hnx, hgx]
  rcases le_total 0 (hgm.mk g x) with hx | hx
  · simp [ENNReal.toReal_ofReal hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
  · simp [ENNReal.ofReal_eq_zero.mpr hx, ENNReal.toReal_ofReal (neg_nonneg.mpr hx)]

/-- On a `σ`-compact space, `(withDensity ν g hg).rnDeriv ν =ᵐ[ν] g` holds for every locally
integrable weight `g`. -/
theorem rnDeriv_withDensity [SigmaCompactSpace X] (ν : Measure X) [SigmaFinite ν] {g : X → ℝ}
    (hg : LocallyIntegrable g ν) : (withDensity ν g hg).rnDeriv ν =ᵐ[ν] g :=
  rnDeriv_withDensity_of_aemeasurable ν hg (aemeasurable_of_locallyIntegrable_sigmaCompact hg)

/-- Characterization of `m = withDensity ρ g hg` via `m.rnDeriv ρ =ᵐ[ρ] g` for an absolutely
continuous signed measure with `σ`-finite variations and a.e.-measurable weight `g`. -/
theorem eq_withDensity_iff_rnDeriv_of_aemeasurable {m : LocallyFiniteSignedMeasure X}
    {ρ : Measure X} [SigmaFinite m.posPart] [SigmaFinite m.negPart] [SigmaFinite ρ]
    (hm : m.AbsolutelyContinuous ρ) {g : X → ℝ} (hg : LocallyIntegrable g ρ)
    (hgm : AEMeasurable g ρ) : m = withDensity ρ g hg ↔ m.rnDeriv ρ =ᵐ[ρ] g := by
  refine ⟨fun h ↦ h ▸ rnDeriv_withDensity_of_aemeasurable ρ hg hgm, fun hrn ↦ eq_iff_add_eq.mpr ?_⟩
  have hp_eq := posPart_withDensity_eq_mk ρ hg hgm
  have hn_eq := negPart_withDensity_eq_mk ρ hg hgm
  rw [hp_eq, hn_eq, ← Measure.withDensity_rnDeriv_eq m.posPart ρ hm.1,
    ← Measure.withDensity_rnDeriv_eq m.negPart ρ hm.2,
    ← withDensity_add_left (Measure.measurable_rnDeriv _ _),
    ← withDensity_add_left hgm.measurable_mk.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top m.posPart ρ, Measure.rnDeriv_lt_top m.negPart ρ,
    hrn, hgm.ae_eq_mk] with x hxp hxn hxrn hxg
  simp only [Pi.add_apply, ← hxg, ← hxrn, rnDeriv_def]
  have h := ofReal_sub_add_eq (a := (m.posPart.rnDeriv ρ x).toReal)
    (b := (m.negPart.rnDeriv ρ x).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hxp.ne, ENNReal.ofReal_toReal hxn.ne, ← neg_sub] at h
  simpa [add_comm] using h.symm

/-- On a `σ`-compact space, an absolutely continuous signed measure `m` equals
`withDensity ρ g hg` if and only if `m.rnDeriv ρ =ᵐ[ρ] g`. -/
theorem eq_withDensity_iff_rnDeriv [SigmaCompactSpace X] {m : LocallyFiniteSignedMeasure X}
    {ρ : Measure X} [SigmaFinite ρ] (hm : m.AbsolutelyContinuous ρ) {g : X → ℝ}
    (hg : LocallyIntegrable g ρ) : m = withDensity ρ g hg ↔ m.rnDeriv ρ =ᵐ[ρ] g :=
  eq_withDensity_iff_rnDeriv_of_aemeasurable hm hg
    (aemeasurable_of_locallyIntegrable_sigmaCompact hg)

/-- Change-of-measure formula `∫ x, m.rnDeriv ρ x * φ x ∂ρ = m.integral φ` for absolutely
continuous locally finite signed measures. -/
theorem integral_mul_rnDeriv {m : LocallyFiniteSignedMeasure X} {ρ : Measure X}
    [SigmaFinite m.posPart] [SigmaFinite m.negPart] [SigmaFinite ρ]
    (hm : m.AbsolutelyContinuous ρ) {φ : X → ℝ} (hφ : m.Integrable φ) :
    MeasureTheory.Integrable (fun x ↦ m.rnDeriv ρ x * φ x) ρ ∧
      ∫ x, m.rnDeriv ρ x * φ x ∂ρ = m.integral φ := by
  have hip := (integrable_toReal_rnDeriv_mul_iff hm.1).mpr hφ.1
  have hin := (integrable_toReal_rnDeriv_mul_iff hm.2).mpr hφ.2
  have hsub : (fun x ↦ m.rnDeriv ρ x * φ x) =
      fun x ↦ (m.posPart.rnDeriv ρ x).toReal * φ x - (m.negPart.rnDeriv ρ x).toReal * φ x := by
    ext x; simp [rnDeriv_def, sub_mul]
  rw [hsub]
  exact ⟨hip.sub hin, by rw [MeasureTheory.integral_sub hip hin, integral_toReal_rnDeriv_mul hm.1,
    integral_toReal_rnDeriv_mul hm.2, integral_def]⟩

end IntegrationAndRN

/-! ### 4. Riesz–Markov–Kakutani correspondence and infinite-variation witness -/

section RieszMarkovKakutani

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Linear functional on `C_c(X, ℝ)` induced by integration against `m`. -/
@[expose]
def toCcLinear [OpensMeasurableSpace X] (m : LocallyFiniteSignedMeasure X) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := m.integral f
  map_add' f g :=
    integral_add (integrable_of_hasCompactSupport f.continuous f.hasCompactSupport m)
      (integrable_of_hasCompactSupport g.continuous g.hasCompactSupport m)
  map_smul' c f := integral_const_mul m c f

@[simp, grind =] theorem toCcLinear_apply [OpensMeasurableSpace X]
    (m : LocallyFiniteSignedMeasure X) (f : C_c(X, ℝ)) : m.toCcLinear f = m.integral f := rfl

/-- Explicit upper bound for order-boundedness on `C_c(X, ℝ)`: whenever `0 ≤ g ≤ f`,
`m.toCcLinear g ≤ ∫ x, f x ∂m.posPart`. -/
theorem toCcLinear_le_integral_posPart [OpensMeasurableSpace X]
    (m : LocallyFiniteSignedMeasure X) {f g : C_c(X, ℝ)} (hg0 : 0 ≤ g) (hgf : g ≤ f) :
    m.toCcLinear g ≤ ∫ x, f x ∂m.posPart := by
  rw [toCcLinear_apply, integral_def, sub_le_iff_le_add]
  exact (integral_mono (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) (le_def.mp hgf)).trans
    (le_add_of_nonneg_right (integral_nonneg (le_def.mp hg0)))

/-- Integration against a locally finite signed measure defines an order-bounded linear functional
on `C_c(X, ℝ)`. -/
theorem bddAbove_image_Icc_toCcLinear [OpensMeasurableSpace X]
    (m : LocallyFiniteSignedMeasure X) (f : C_c(X, ℝ)) :
    BddAbove (m.toCcLinear '' Icc 0 f) :=
  ⟨∫ x, f x ∂m.posPart, by
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    exact m.toCcLinear_le_integral_posPart hg0 hgf⟩

/-- **Signed Riesz–Markov–Kakutani correspondence** on locally compact `σ`-compact Hausdorff Borel
spaces: a linear functional `Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ` is order bounded on order intervals if and only
if it arises as `m.toCcLinear` for some `m : LocallyFiniteSignedMeasure X`. -/
theorem forall_bddAbove_image_Icc_iff_exists [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [BorelSpace X] (Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    (∀ f : C_c(X, ℝ), BddAbove (Λ '' Icc 0 f)) ↔
      ∃ m : LocallyFiniteSignedMeasure X, m.toCcLinear = Λ := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ bddAbove_image_Icc_toCcLinear m⟩
  obtain ⟨μ, ν, hμ, hν, hrepr⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λ).mp hΛ
  have := hμ; have := hν
  refine ⟨ofMeasureSub μ ν, LinearMap.ext fun f ↦ ?_⟩
  rw [toCcLinear_apply, integral_ofMeasureSub f.integrable f.integrable, hrepr f]

/-- Positive variation of `x dx` on `ℝ` has infinite total mass `∞` on `Set.univ`. -/
theorem realId_posPart_univ_eq_top :
    (withDensity (volume : Measure ℝ) id continuous_id.locallyIntegrable).posPart univ = ∞ := by
  rw [← top_le_iff, ← Real.volume_Ici (a := (1 : ℝ))]
  exact (by simp : volume (Ici (1 : ℝ)) = ∫⁻ _ in Ici (1 : ℝ), (1 : ℝ≥0∞)).trans_le <|
    (setLIntegral_mono' measurableSet_Ici fun _ hx ↦ by
      simpa using ENNReal.ofReal_mono (mem_Ici.mp hx)).trans <|
      (withDensity_apply _ measurableSet_Ici).symm.le.trans (measure_mono (subset_univ _))

/-- Negative variation of `x dx` on `ℝ` has infinite total mass `∞` on `Set.univ`. -/
theorem realId_negPart_univ_eq_top :
    (withDensity (volume : Measure ℝ) id continuous_id.locallyIntegrable).negPart univ = ∞ := by
  rw [← top_le_iff, ← Real.volume_Iic (a := (-1 : ℝ))]
  exact (by simp : volume (Iic (-1 : ℝ)) = ∫⁻ _ in Iic (-1 : ℝ), (1 : ℝ≥0∞)).trans_le <|
    (setLIntegral_mono' measurableSet_Iic fun x hx ↦ by
      have hx' : (1 : ℝ) ≤ -x := by linarith [mem_Iic.mp hx]
      simpa using ENNReal.ofReal_mono hx').trans <|
      (withDensity_apply _ measurableSet_Iic).symm.le.trans (measure_mono (subset_univ _))

/-- Integration against `x dx` on `ℝ` evaluates `φ ∈ C_c(ℝ, ℝ)` to `∫ x, x * φ x`. -/
theorem realId_integral_eq {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (withDensity (volume : Measure ℝ) id continuous_id.locallyIntegrable).integral φ =
      ∫ x : ℝ, x * φ x :=
  integral_withDensity (volume : Measure ℝ) continuous_id.locallyIntegrable hφ hφc

end RieszMarkovKakutani

end LocallyFiniteSignedMeasure

end MeasureTheory
