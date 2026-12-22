module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Bounded-Support Information Projections and Honda–Takemura Duality

This module develops one-sided, equality-constrained, and set-constrained Kullback–Leibler
information projections for probability measures supported on `[0, 1]`, proves the Honda–Takemura
dual variational representation of the right-sided and left-sided information projections, and
derives the Pinsker mean lower bound for bounded-support measures.

## Main declarations

* Primal projections: `InformationTheory.klInfGe`, `InformationTheory.klInfLe`,
  `InformationTheory.klInfEq`, `InformationTheory.klInfSet` together with their `_def` lemmas,
  monotonicity (`klInfGe_mono`, `klInfLe_anti`, `klInfSet_anti`), comparisons
  (`klInfGe_le_klInfEq`, `klInfLe_le_klInfEq`, `klInfGe_le_klInfSet`, `klInfLe_le_klInfSet`),
  reflection duality (`klInfLe_eq_klInfGe_map_one_sub`, `klInfEq_eq_klInfEq_map_one_sub`),
  vanishing (`klInfGe_eq_zero_of_le_integral`, `klInfLe_eq_zero_of_integral_le`), and finiteness
  (`klInfGe_ne_top_of_lt_one`, `klInfEq_ne_top_of_mem_Ioo`).
* Honda–Takemura dual objective and supremum: `InformationTheory.klDualObj`,
  `InformationTheory.klDualObj_def`, `InformationTheory.klDualSup`,
  `InformationTheory.klDualSup_def`.
* Weak and strong duality: `InformationTheory.ofReal_klDualObj_le_klDiv`,
  `InformationTheory.ofReal_klDualObj_le_klInfGe`,
  `InformationTheory.ofReal_klDualSup_le_klInfGe`,
  `InformationTheory.klInfGe_eq_ofReal_klDualSup`,
  `InformationTheory.klInfEq_eq_ofReal_klDualSup`,
  `InformationTheory.klInfGe_eq_klInfEq`,
  `InformationTheory.toReal_klInfGe_eq_klDualSup`,
  `InformationTheory.klDualSup_nonneg`,
  `InformationTheory.exists_mem_Ioo_klDualObj_gt`,
  `InformationTheory.klInfLe_eq_ofReal_klDualSup_neg`.
* Pinsker mean lower bounds on `[0, 1]`:
  `InformationTheory.ofReal_two_mul_sq_integral_sub_le_klDiv`,
  `InformationTheory.ofReal_two_mul_sq_sub_le_klInfGe`,
  `InformationTheory.ofReal_two_mul_sq_sub_le_klInfLe`,
  `InformationTheory.ofReal_two_mul_sq_le_klInfSet`,
  `InformationTheory.two_mul_sq_sub_le_klDualSup`,
  `InformationTheory.klDualSup_pos_of_integral_lt`.
* Concrete witnesses: `InformationTheory.bernoulliQuarterMeasure`,
  `InformationTheory.klInfGe_bernoulliQuarter_half`,
  `InformationTheory.klDualSup_bernoulliQuarter_half_pos`,
  `InformationTheory.two_mul_sq_le_klDualSup_bernoulliQuarter_half`,
  `InformationTheory.klInfGe_bernoulliQuarter_quarter`.

## References

* Shubhanshu Shekhar, Aaditya Ramdas, *Reducing sequential change detection to sequential
  estimation*, arXiv:2309.09111 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Primal bounded-support information projections -/

section PrimalDefs

/-- The right-sided Kullback–Leibler information projection `K_{\inf}^+(p, m)` of a measure `p` on
`ℝ` onto probability measures supported on `[0, 1]` with mean at least `m`. -/
noncomputable def klInfGe (p : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
    (_ : m ≤ ∫ x, x ∂q), klDiv p q

/-- Definitional unfolding of `InformationTheory.klInfGe`. -/
theorem klInfGe_def (p : Measure ℝ) (m : ℝ) :
    klInfGe p m =
      ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
        (_ : m ≤ ∫ x, x ∂q), klDiv p q := by rfl

/-- The left-sided Kullback–Leibler information projection `K_{\inf}^-(p, m)` of a measure `p` on
`ℝ` onto probability measures supported on `[0, 1]` with mean at most `m`. -/
noncomputable def klInfLe (p : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
    (_ : ∫ x, x ∂q ≤ m), klDiv p q

/-- Definitional unfolding of `InformationTheory.klInfLe`. -/
theorem klInfLe_def (p : Measure ℝ) (m : ℝ) :
    klInfLe p m =
      ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
        (_ : ∫ x, x ∂q ≤ m), klDiv p q := by rfl

/-- The equality-constrained Kullback–Leibler information projection `K_{\inf}^=(p, m)` of a measure
`p` on `ℝ` onto probability measures supported on `[0, 1]` with mean equal to `m`. -/
noncomputable def klInfEq (p : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
    (_ : ∫ x, x ∂q = m), klDiv p q

/-- Definitional unfolding of `InformationTheory.klInfEq`. -/
theorem klInfEq_def (p : Measure ℝ) (m : ℝ) :
    klInfEq p m =
      ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
        (_ : ∫ x, x ∂q = m), klDiv p q := by rfl

/-- The set-constrained Kullback–Leibler information projection of a measure `p` on `ℝ` onto
probability measures supported on `[0, 1]` whose mean lies in `S`. -/
noncomputable def klInfSet (p : Measure ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
    (_ : ∫ x, x ∂q ∈ S), klDiv p q

/-- Definitional unfolding of `InformationTheory.klInfSet`. -/
theorem klInfSet_def (p : Measure ℝ) (S : Set ℝ) :
    klInfSet p S =
      ⨅ (q : Measure ℝ) (_ : IsProbabilityMeasure q) (_ : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1)
        (_ : ∫ x, x ∂q ∈ S), klDiv p q := by rfl

end PrimalDefs

/-! ### Helper lemmas for bounded-support measures on `[0, 1]` -/

section BoundedSupportHelpers

private lemma integrable_id_of_ae_mem_Icc {p : Measure ℝ} [IsFiniteMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ x) p := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private lemma integral_mem_Icc_of_ae_mem_Icc {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂p ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := integrable_id_of_ae_mem_Icc hp
  refine ⟨integral_nonneg_of_ae (hp.mono fun x hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂p ≤ ∫ _x, (1 : ℝ) ∂p :=
        integral_mono_ae hint (integrable_const 1) (hp.mono fun x hx ↦ hx.2)
    _ = 1 := by simp

private lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

private lemma isProbabilityMeasure_map_one_sub (p : Measure ℝ) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (p.map (fun t : ℝ ↦ 1 - t)) := by
  constructor
  rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma ae_mem_Icc_map_one_sub {p : Measure ℝ} (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂p.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hp] with x hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integral_map_one_sub {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂p.map (fun t : ℝ ↦ 1 - t) = 1 - ∫ x, x ∂p := by
  have h := integral_map (μ := p) (φ := fun t : ℝ ↦ 1 - t) (f := fun x : ℝ ↦ x)
    measurable_one_sub.aemeasurable aestronglyMeasurable_id
  rw [h, integral_sub (integrable_const 1) (integrable_id_of_ae_mem_Icc hp),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma map_one_sub_map_one_sub (p : Measure ℝ) :
    (p.map (fun t : ℝ ↦ 1 - t)).map (fun t : ℝ ↦ 1 - t) = p := by
  rw [Measure.map_map measurable_one_sub measurable_one_sub]
  have hcomp : ((fun t : ℝ ↦ 1 - t) ∘ (fun t : ℝ ↦ 1 - t)) = id := by
    ext t; simp
  rw [hcomp, Measure.map_id]

private lemma klDiv_map_one_sub (p q : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    klDiv (p.map (fun t : ℝ ↦ 1 - t)) (q.map (fun t : ℝ ↦ 1 - t)) = klDiv p q := by
  have hfp : IsFiniteMeasure (p.map (fun t : ℝ ↦ 1 - t)) :=
    ⟨by rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top p _⟩
  have hfq : IsFiniteMeasure (q.map (fun t : ℝ ↦ 1 - t)) :=
    ⟨by rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top q _⟩
  refine le_antisymm (klDiv_map_le p q measurable_one_sub) ?_
  calc klDiv p q
      = klDiv ((p.map (fun t : ℝ ↦ 1 - t)).map (fun t : ℝ ↦ 1 - t))
          ((q.map (fun t : ℝ ↦ 1 - t)).map (fun t : ℝ ↦ 1 - t)) := by
            rw [map_one_sub_map_one_sub, map_one_sub_map_one_sub]
    _ ≤ klDiv (p.map (fun t : ℝ ↦ 1 - t)) (q.map (fun t : ℝ ↦ 1 - t)) :=
        klDiv_map_le _ _ measurable_one_sub

end BoundedSupportHelpers

/-! ### Basic properties of primal information projections -/

section PrimalBasic

/-- `klInfGe p m` is bounded above by `klDiv p q` for any admissible probability measure `q` on
`[0, 1]` with mean at least `m`. -/
theorem klInfGe_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure q] {m : ℝ}
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) (hm : m ≤ ∫ x, x ∂q) :
    klInfGe p m ≤ klDiv p q := by
  rw [klInfGe_def]
  exact iInf_le_of_le q (iInf_le_of_le ‹_› (iInf_le_of_le hq (iInf_le_of_le hm le_rfl)))

/-- `klInfLe p m` is bounded above by `klDiv p q` for any admissible probability measure `q` on
`[0, 1]` with mean at most `m`. -/
theorem klInfLe_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure q] {m : ℝ}
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) (hm : ∫ x, x ∂q ≤ m) :
    klInfLe p m ≤ klDiv p q := by
  rw [klInfLe_def]
  exact iInf_le_of_le q (iInf_le_of_le ‹_› (iInf_le_of_le hq (iInf_le_of_le hm le_rfl)))

/-- `klInfEq p m` is bounded above by `klDiv p q` for any admissible probability measure `q` on
`[0, 1]` with mean equal to `m`. -/
theorem klInfEq_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure q] {m : ℝ}
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) (hm : ∫ x, x ∂q = m) :
    klInfEq p m ≤ klDiv p q := by
  rw [klInfEq_def]
  exact iInf_le_of_le q (iInf_le_of_le ‹_› (iInf_le_of_le hq (iInf_le_of_le hm le_rfl)))

/-- `klInfSet p S` is bounded above by `klDiv p q` for any admissible probability measure `q` on
`[0, 1]` with mean in `S`. -/
theorem klInfSet_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure q]
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} (hm : ∫ x, x ∂q ∈ S) :
    klInfSet p S ≤ klDiv p q := by
  rw [klInfSet_def]
  exact iInf_le_of_le q (iInf_le_of_le ‹_› (iInf_le_of_le hq (iInf_le_of_le hm le_rfl)))

/-- Monotonicity of `klInfGe p` in the mean threshold `m`. -/
theorem klInfGe_mono (p : Measure ℝ) : Monotone (klInfGe p) := by
  intro m₁ m₂ hm
  rw [klInfGe_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hq₂ ↦ ?_
  exact klInfGe_le_klDiv hq (hm.trans hq₂)

/-- Antitonicity of `klInfLe p` in the mean threshold `m`. -/
theorem klInfLe_anti (p : Measure ℝ) : Antitone (klInfLe p) := by
  intro m₁ m₂ hm
  rw [klInfLe_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hq₁ ↦ ?_
  exact klInfLe_le_klDiv hq (hq₁.trans hm)

/-- Antitonicity of `klInfSet p` with respect to set inclusion. -/
theorem klInfSet_anti (p : Measure ℝ) : Antitone (klInfSet p) := by
  intro S₁ S₂ hS
  rw [klInfSet_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hq₁ ↦ ?_
  exact klInfSet_le_klDiv hq (hS hq₁)

/-- `klInfGe p m ≤ klInfEq p m` for all measures `p` and thresholds `m`. -/
theorem klInfGe_le_klInfEq (p : Measure ℝ) (m : ℝ) : klInfGe p m ≤ klInfEq p m := by
  rw [klInfEq_def]
  exact le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦
    klInfGe_le_klDiv hq hqm.ge

/-- `klInfLe p m ≤ klInfEq p m` for all measures `p` and thresholds `m`. -/
theorem klInfLe_le_klInfEq (p : Measure ℝ) (m : ℝ) : klInfLe p m ≤ klInfEq p m := by
  rw [klInfEq_def]
  exact le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦
    klInfLe_le_klDiv hq hqm.le

/-- If every element of `S` is at least `m`, then `klInfGe p m ≤ klInfSet p S`. -/
theorem klInfGe_le_klInfSet (p : Measure ℝ) {m : ℝ} {S : Set ℝ} (hS : ∀ θ ∈ S, m ≤ θ) :
    klInfGe p m ≤ klInfSet p S := by
  rw [klInfSet_def]
  exact le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqS ↦
    klInfGe_le_klDiv hq (hS _ hqS)

/-- If every element of `S` is at most `m`, then `klInfLe p m ≤ klInfSet p S`. -/
theorem klInfLe_le_klInfSet (p : Measure ℝ) {m : ℝ} {S : Set ℝ} (hS : ∀ θ ∈ S, θ ≤ m) :
    klInfLe p m ≤ klInfSet p S := by
  rw [klInfSet_def]
  exact le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqS ↦
    klInfLe_le_klDiv hq (hS _ hqS)

/-- **Reflection duality**: for any finite measure `p`, reflecting `p` via `x ↦ 1 - x` converts
the left-sided projection at `m` into the right-sided projection at `1 - m`. -/
theorem klInfLe_eq_klInfGe_map_one_sub (p : Measure ℝ) [IsFiniteMeasure p] (m : ℝ) :
    klInfLe p m = klInfGe (p.map (fun x : ℝ ↦ 1 - x)) (1 - m) := by
  refine le_antisymm ?_ ?_
  · rw [klInfGe_def]
    refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
    let q' := q.map (fun t : ℝ ↦ 1 - t)
    have hq'p : IsProbabilityMeasure q' := isProbabilityMeasure_map_one_sub q
    have hq'Icc : ∀ᵐ x ∂q', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hq
    have hq'm : ∫ x, x ∂q' ≤ m := by
      rw [integral_map_one_sub hq]; linarith
    have hkl : klDiv p q' = klDiv (p.map (fun x : ℝ ↦ 1 - x)) q := by
      rw [← klDiv_map_one_sub p q', map_one_sub_map_one_sub]
    exact hkl ▸ klInfLe_le_klDiv hq'Icc hq'm
  · rw [klInfLe_def]
    refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
    let q' := q.map (fun t : ℝ ↦ 1 - t)
    have hq'p : IsProbabilityMeasure q' := isProbabilityMeasure_map_one_sub q
    have hq'Icc : ∀ᵐ x ∂q', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hq
    have hq'm : 1 - m ≤ ∫ x, x ∂q' := by
      rw [integral_map_one_sub hq]; linarith
    have hkl : klDiv (p.map (fun x : ℝ ↦ 1 - x)) q' = klDiv p q := klDiv_map_one_sub p q
    exact hkl ▸ klInfGe_le_klDiv hq'Icc hq'm

/-- **Reflection duality for equality projections**: for any finite measure `p`, reflecting `p`
via `x ↦ 1 - x` maps `klInfEq p m` to `klInfEq (p.map (1 - ·)) (1 - m)`. -/
theorem klInfEq_eq_klInfEq_map_one_sub (p : Measure ℝ) [IsFiniteMeasure p] (m : ℝ) :
    klInfEq p m = klInfEq (p.map (fun x : ℝ ↦ 1 - x)) (1 - m) := by
  refine le_antisymm ?_ ?_
  · rw [klInfEq_def]
    refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
    let q' := q.map (fun t : ℝ ↦ 1 - t)
    have hq'p : IsProbabilityMeasure q' := isProbabilityMeasure_map_one_sub q
    have hq'Icc : ∀ᵐ x ∂q', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hq
    have hq'm : ∫ x, x ∂q' = m := by rw [integral_map_one_sub hq]; linarith
    have hkl : klDiv p q' = klDiv (p.map (fun x : ℝ ↦ 1 - x)) q := by
      rw [← klDiv_map_one_sub p q', map_one_sub_map_one_sub]
    exact hkl ▸ klInfEq_le_klDiv hq'Icc hq'm
  · rw [klInfEq_def]
    refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
    let q' := q.map (fun t : ℝ ↦ 1 - t)
    have hq'p : IsProbabilityMeasure q' := isProbabilityMeasure_map_one_sub q
    have hq'Icc : ∀ᵐ x ∂q', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hq
    have hq'm : ∫ x, x ∂q' = 1 - m := by rw [integral_map_one_sub hq]; linarith
    have hkl : klDiv (p.map (fun x : ℝ ↦ 1 - x)) q' = klDiv p q := klDiv_map_one_sub p q
    exact hkl ▸ klInfEq_le_klDiv hq'Icc hq'm

/-- When `m ≤ ∫ x, x ∂p` for a probability measure `p` supported on `[0, 1]`, the right-sided
information projection vanishes. -/
theorem klInfGe_eq_zero_of_le_integral {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ≤ ∫ x, x ∂p) :
    klInfGe p m = 0 :=
  le_antisymm ((klInfGe_le_klDiv hp hm).trans_eq (klDiv_self p)) zero_le

/-- When `∫ x, x ∂p ≤ m` for a probability measure `p` supported on `[0, 1]`, the left-sided
information projection vanishes. -/
theorem klInfLe_eq_zero_of_integral_le {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ x, x ∂p ≤ m) :
    klInfLe p m = 0 :=
  le_antisymm ((klInfLe_le_klDiv hp hm).trans_eq (klDiv_self p)) zero_le

/-- A convex mixture `(1 - t) p + t δ_a` of a probability measure `p` with a point mass at `a`
satisfies `klDiv p ((1 - t) p + t δ_a) ≤ ENNReal.ofReal (-Real.log (1 - t))` for `0 ≤ t < 1`. -/
private lemma klDiv_le_neg_log_one_sub_of_mixture {p : Measure ℝ} [IsProbabilityMeasure p]
    {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    klDiv p (ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac a) ≤
      ENNReal.ofReal (-Real.log (1 - t)) := by
  let c : ℝ≥0 := ⟨1 - t, by linarith⟩
  have hc_pos : (0 : ℝ) < c := by change 0 < 1 - t; linarith
  have hc_ne : c ≠ 0 := by exact_mod_cast hc_pos.ne'
  let q : Measure ℝ := (c : ℝ≥0∞) • p + ENNReal.ofReal t • Measure.dirac a
  have hq_eq : ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac a = q := by
    have h1 : ENNReal.ofReal (1 - t) = (c : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
    rw [h1]
  rw [hq_eq]
  have hq_prob : IsProbabilityMeasure q := by
    constructor
    have h1 : (c : ℝ≥0∞) = ENNReal.ofReal (1 - t) :=
      (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
    simp only [q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, h1, ← ENNReal.ofReal_add (show 0 ≤ 1 - t by linarith) ht0,
      sub_add_cancel, ENNReal.ofReal_one]
  have hcp_le : (c : ℝ≥0∞) • p ≤ q := Measure.le_add_right le_rfl
  have hp_ac : p ≪ q :=
    (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc_ne)).trans
      (Measure.absolutelyContinuous_of_le hcp_le)
  have hrn_le_c_inv : p.rnDeriv q ≤ᵐ[q] fun _ ↦ (c : ℝ≥0∞)⁻¹ := by
    have h1 : ((c : ℝ≥0∞) • p).rnDeriv q ≤ᵐ[q] 1 := Measure.rnDeriv_le_one_of_le hcp_le
    have h2 : ((c : ℝ≥0∞) • p).rnDeriv q =ᵐ[q] (c : ℝ≥0∞) • p.rnDeriv q :=
      Measure.rnDeriv_smul_left_of_ne_top p q ENNReal.coe_ne_top
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx2, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hx1
    have hle' : (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * p.rnDeriv q x) ≤ (c : ℝ≥0∞)⁻¹ * 1 := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top,
      one_mul, mul_one] at hle'
    exact hle'
  -- For any `u ∈ [0, M]` with `M ≥ 1`, `klFun u ≤ max 1 (M * log M + 1)`
  have hkl_int : Integrable (fun x ↦ klFun (p.rnDeriv q x).toReal) q := by
    set M := (c : ℝ)⁻¹
    have hM1 : 1 ≤ M := (one_le_inv₀ hc_pos).mpr (show (c : ℝ) ≤ 1 by change 1 - t ≤ 1; linarith)
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (1 + M * Real.log M) ?_
    filter_upwards [hrn_le_c_inv] with x hx
    have h0 : 0 ≤ (p.rnDeriv q x).toReal := ENNReal.toReal_nonneg
    have hle : (p.rnDeriv q x).toReal ≤ M := by
      calc (p.rnDeriv q x).toReal ≤ ((c : ℝ≥0∞)⁻¹).toReal :=
            ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc_ne)) hx
        _ = M := by rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
    rw [Real.norm_of_nonneg (klFun_nonneg h0), klFun_apply]
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
    rcases h0.eq_or_lt with h0eq | hpos
    · rw [← h0eq]
      simp only [log_zero, mul_zero, zero_add, sub_zero, le_add_iff_nonneg_right]
      exact mul_nonneg (by linarith) hlogM
    · have hlog_le : Real.log (p.rnDeriv q x).toReal ≤ Real.log M := Real.log_le_log hpos hle
      have hmul : (p.rnDeriv q x).toReal * Real.log (p.rnDeriv q x).toReal ≤ M * Real.log M :=
        calc (p.rnDeriv q x).toReal * Real.log (p.rnDeriv q x).toReal
            ≤ (p.rnDeriv q x).toReal * Real.log M := mul_le_mul_of_nonneg_left hlog_le h0
          _ ≤ M * Real.log M := mul_le_mul_of_nonneg_right hle hlogM
      linarith
  have hllr_int : Integrable (llr p q) p := (integrable_klFun_rnDeriv_iff hp_ac).mp hkl_int
  have hle_rn_p : ∀ᵐ x ∂p, (p.rnDeriv q x).toReal ≤ (c : ℝ)⁻¹ := by
    filter_upwards [hp_ac.ae_le hrn_le_c_inv] with x hx
    calc (p.rnDeriv q x).toReal ≤ ((c : ℝ≥0∞)⁻¹).toReal :=
          ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc_ne)) hx
      _ = (c : ℝ)⁻¹ := by rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hrn_ne_zero_p : ∀ᵐ x ∂p, p.rnDeriv q x ≠ 0 := by
    have hzero : p {x | p.rnDeriv q x = 0} = 0 := by
      let s : Set ℝ := {x | p.rnDeriv q x = 0}
      have hmeas : MeasurableSet s :=
        measurableSet_eq_fun (p.measurable_rnDeriv q) measurable_const
      calc p s = (q.withDensity (p.rnDeriv q)) s := by
              rw [Measure.withDensity_rnDeriv_eq p q hp_ac]
        _ = ∫⁻ x in s, p.rnDeriv q x ∂q := withDensity_apply _ hmeas
        _ = 0 := by
          refine (lintegral_eq_zero_iff (p.measurable_rnDeriv q)).mpr ?_
          filter_upwards [ae_restrict_mem hmeas] with x hx
          exact hx
    simpa [ae_iff] using hzero
  have hrn_pos_p : ∀ᵐ x ∂p, 0 < (p.rnDeriv q x).toReal := by
    filter_upwards [hrn_ne_zero_p, hp_ac.ae_le (p.rnDeriv_ne_top q)] with x hx0 hxt
    exact ENNReal.toReal_pos hx0 hxt
  rw [klDiv_of_ac_of_integrable hp_ac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ x, llr p q x ∂p
      ≤ ∫ _x, -Real.log (1 - t) ∂p := by
        refine integral_mono_ae hllr_int (integrable_const _) ?_
        filter_upwards [hrn_pos_p, hle_rn_p] with x hpos hle
        rw [llr_def, show -Real.log (1 - t) = Real.log (c : ℝ)⁻¹ by rw [Real.log_inv]; rfl]
        exact Real.log_le_log hpos hle
    _ = -Real.log (1 - t) := by simp

private lemma ae_smul_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂μ, P x) (c : ℝ≥0∞) : ∀ᵐ x ∂(c • μ), P x := by
  rw [ae_iff] at h ⊢
  simp [h]

private lemma ae_mem_Icc_convex_mixture_dirac {p : Measure ℝ}
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac a),
      x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_add_measure_iff]
  refine ⟨ae_smul_of_ae hp _, ae_smul_of_ae ?_ _⟩
  exact (ae_dirac_iff measurableSet_Icc).mpr ha

private lemma isProbabilityMeasure_convex_mixture_dirac {p : Measure ℝ} [IsProbabilityMeasure p]
    {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac a) := by
  constructor
  simp [← ENNReal.ofReal_add (show 0 ≤ 1 - t by linarith) ht0]

private lemma integral_convex_mixture_dirac {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x, x ∂(ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac a) =
      (1 - t) * ∫ x, x ∂p + t * a := by
  have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 - t) • p) :=
    (integrable_id_of_ae_mem_Icc hp).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal t • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0, integral_dirac,
    smul_eq_mul, smul_eq_mul]

/-- For any probability measure `p` supported on `[0, 1]` and any `m < 1`, the right-sided
information projection `klInfGe p m` is finite. -/
theorem klInfGe_ne_top_of_lt_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    klInfGe p m ≠ ∞ := by
  by_cases hle : m ≤ ∫ x, x ∂p
  · rw [klInfGe_eq_zero_of_le_integral hp hle]; simp
  push Not at hle
  set μ := ∫ x, x ∂p
  have hμ1 : 0 < 1 - μ := by linarith
  set t := (m - μ) / (1 - μ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hμ1.le
  have ht1 : t < 1 := (div_lt_one hμ1).mpr (by linarith)
  let q : Measure ℝ := ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac 1
  have hq_prob := isProbabilityMeasure_convex_mixture_dirac (p := p) (a := 1) ht0 ht1.le
  have hq_Icc := ae_mem_Icc_convex_mixture_dirac hp (t := t) ⟨zero_le_one, le_rfl⟩
  have hq_mean : ∫ x, x ∂q = m := by
    rw [integral_convex_mixture_dirac hp ht0 ht1.le]
    have hne : 1 - μ ≠ 0 := hμ1.ne'
    change (1 - (m - μ) / (1 - μ)) * μ + (m - μ) / (1 - μ) * 1 = m
    field_simp [hne]; ring
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((klInfGe_le_klDiv hq_Icc hq_mean.ge).trans (klDiv_le_neg_log_one_sub_of_mixture ht0 ht1))

/-- For any probability measure `p` supported on `[0, 1]` and any `m ∈ (0, 1)`, the
equality-constrained information projection `klInfEq p m` is finite. -/
theorem klInfEq_ne_top_of_mem_Ioo {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    klInfEq p m ≠ ∞ := by
  rcases lt_trichotomy (∫ x, x ∂p) m with hlt | heq | hgt
  · set μ := ∫ x, x ∂p
    have hμ1 : 0 < 1 - μ := by linarith [hm.2]
    set t := (m - μ) / (1 - μ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hμ1.le
    have ht1 : t < 1 := (div_lt_one hμ1).mpr (by linarith [hm.2])
    let q : Measure ℝ := ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac 1
    have hq_prob := isProbabilityMeasure_convex_mixture_dirac (p := p) (a := 1) ht0 ht1.le
    have hq_Icc := ae_mem_Icc_convex_mixture_dirac hp (t := t) ⟨zero_le_one, le_rfl⟩
    have hq_mean : ∫ x, x ∂q = m := by
      rw [integral_convex_mixture_dirac hp ht0 ht1.le]
      have hne : 1 - μ ≠ 0 := hμ1.ne'
      change (1 - (m - μ) / (1 - μ)) * μ + (m - μ) / (1 - μ) * 1 = m
      field_simp [hne]; ring
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((klInfEq_le_klDiv hq_Icc hq_mean).trans (klDiv_le_neg_log_one_sub_of_mixture ht0 ht1))
  · refine ne_top_of_le_ne_top (by simp : (0 : ℝ≥0∞) ≠ ∞) ?_
    exact (klInfEq_le_klDiv hp heq).trans_eq (klDiv_self p)
  · set μ := ∫ x, x ∂p
    have hμ0 : 0 < μ := lt_trans hm.1 hgt
    set t := (μ - m) / μ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hμ0.le
    have ht1 : t < 1 := (div_lt_one hμ0).mpr (by linarith [hm.1])
    let q : Measure ℝ := ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • Measure.dirac 0
    have hq_prob := isProbabilityMeasure_convex_mixture_dirac (p := p) (a := 0) ht0 ht1.le
    have hq_Icc := ae_mem_Icc_convex_mixture_dirac hp (t := t) ⟨le_rfl, zero_le_one⟩
    have hq_mean : ∫ x, x ∂q = m := by
      rw [integral_convex_mixture_dirac hp ht0 ht1.le]
      have hne : μ ≠ 0 := hμ0.ne'
      change (1 - (μ - m) / μ) * μ + (μ - m) / μ * 0 = m
      field_simp [hne]; ring
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((klInfEq_le_klDiv hq_Icc hq_mean).trans (klDiv_le_neg_log_one_sub_of_mixture ht0 ht1))

end PrimalBasic

/-! ### Honda–Takemura dual objective, weak duality, and strong duality -/

section DualDefs

/-- The Honda–Takemura dual objective at betting parameter `lam` for threshold `m`:
`∫ x, Real.log (1 + lam * (m - x)) ∂p`. -/
noncomputable def klDualObj (p : Measure ℝ) (m lam : ℝ) : ℝ :=
  ∫ x, Real.log (1 + lam * (m - x)) ∂p

/-- Definitional unfolding of `InformationTheory.klDualObj`. -/
theorem klDualObj_def (p : Measure ℝ) (m lam : ℝ) :
    klDualObj p m lam = ∫ x, Real.log (1 + lam * (m - x)) ∂p := by rfl

/-- The Honda–Takemura dual supremum for threshold `m < 1`:
`sSup (klDualObj p m '' Set.Ico 0 (1 / (1 - m)))`. -/
noncomputable def klDualSup (p : Measure ℝ) (m : ℝ) : ℝ :=
  sSup (klDualObj p m '' Set.Ico 0 (1 / (1 - m)))

/-- Definitional unfolding of `InformationTheory.klDualSup`. -/
theorem klDualSup_def (p : Measure ℝ) (m : ℝ) :
    klDualSup p m = sSup (klDualObj p m '' Set.Ico 0 (1 / (1 - m))) := by rfl

/-- At `lam = 0`, the dual objective vanishes. -/
@[simp, grind =]
theorem klDualObj_zero (p : Measure ℝ) (m : ℝ) : klDualObj p m 0 = 0 := by
  simp [klDualObj_def]

end DualDefs

section WeakDuality

private lemma one_add_mul_sub_bounds {m lam x : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ico 0 (1 / (1 - m))) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - lam * (1 - m) ≤ 1 + lam * (m - x) ∧ 1 + lam * (m - x) ≤ 1 + lam * m ∧
      0 < 1 - lam * (1 - m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hpos : 0 < 1 - lam * (1 - m) := by
    have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam.2
    linarith
  refine ⟨by nlinarith [hlam.1, hx.2], by nlinarith [hlam.1, hx.1], hpos⟩

private lemma one_add_mul_sub_pos {m lam x : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ico 0 (1 / (1 - m))) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + lam * (m - x) := by
  have ⟨h1, _, hpos⟩ := one_add_mul_sub_bounds hm hlam hx
  linarith

/-- **Weak duality for the Honda–Takemura dual objective**: for any probability measures `p, q`
supported on `[0, 1]` with `m < 1`, `lam ∈ [0, 1 / (1 - m))`, and `m ≤ ∫ x, x ∂q`, we have
`ENNReal.ofReal (klDualObj p m lam) ≤ klDiv p q`. -/
theorem ofReal_klDualObj_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ico 0 (1 / (1 - m))) (hmq : m ≤ ∫ x, x ∂q) :
    ENNReal.ofReal (klDualObj p m lam) ≤ klDiv p q := by
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then Real.log (1 + lam * (m - x)) else 0
  set c_lo := 1 - lam * (1 - m)
  set c_hi := 1 + lam * max m 0
  have hlo_pos : 0 < c_lo := (one_add_mul_sub_bounds hm hlam ⟨le_rfl, zero_le_one⟩).2.2
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hf_bdd : ∀ x, |f x| ≤ max |Real.log c_lo| |Real.log c_hi| := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [show f x = Real.log (1 + lam * (m - x)) from ite_eq_left hx]
      have ⟨h1, h2, _⟩ := one_add_mul_sub_bounds hm hlam hx
      have h2' : 1 + lam * (m - x) ≤ c_hi := by
        have : lam * m ≤ lam * max m 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.1
        linarith
      have hlog_lo : Real.log c_lo ≤ Real.log (1 + lam * (m - x)) :=
        Real.log_le_log hlo_pos h1
      have hlog_hi : Real.log (1 + lam * (m - x)) ≤ Real.log c_hi :=
        Real.log_le_log (lt_of_lt_of_le hlo_pos h1) h2'
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log c_lo), le_max_left |Real.log c_lo| |Real.log c_hi|],
        by linarith [le_abs_self (Real.log c_hi), le_max_right |Real.log c_lo| |Real.log c_hi|]⟩
    · rw [show f x = 0 from ite_eq_right hx, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
  have hf_int_p : Integrable f p :=
    Integrable.of_bound hf_meas.aestronglyMeasurable _ (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hexp_int_q : Integrable (fun x ↦ Real.exp (f x)) q := by
    refine Integrable.of_bound hf_meas.exp.aestronglyMeasurable (max c_hi 1)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [show f x = Real.log (1 + lam * (m - x)) from ite_eq_left hx]
      have ⟨h1, h2, _⟩ := one_add_mul_sub_bounds hm hlam hx
      rw [Real.exp_log (lt_of_lt_of_le hlo_pos h1)]
      have h2' : 1 + lam * (m - x) ≤ c_hi := by
        have : lam * m ≤ lam * max m 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.1
        linarith
      exact h2'.trans (le_max_left _ _)
    · rw [show f x = 0 from ite_eq_right hx, Real.exp_zero]
      exact le_max_right _ _
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int_p hexp_int_q
  have hp_eq : ∫ x, f x ∂p = klDualObj p m lam := by
    rw [klDualObj_def]
    exact integral_congr_ae (hp.mono fun x hx ↦ ite_eq_left hx)
  have hq_exp_eq : ∫ x, Real.exp (f x) ∂q = 1 + lam * (m - ∫ x, x ∂q) := by
    have hae : (fun x ↦ Real.exp (f x)) =ᵐ[q] fun x ↦ 1 + lam * (m - x) := by
      filter_upwards [hq] with x hx
      rw [show f x = Real.log (1 + lam * (m - x)) from ite_eq_left hx]
      exact Real.exp_log (one_add_mul_sub_pos hm hlam hx)
    rw [integral_congr_ae hae]
    have hqx := integrable_id_of_ae_mem_Icc hq
    have hsub : Integrable (fun x : ℝ ↦ m - x) q := (integrable_const m).sub hqx
    rw [integral_add (integrable_const 1) (hsub.const_mul lam),
      integral_const_mul, integral_sub (integrable_const m) hqx, integral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  have hq_le_one : ∫ x, Real.exp (f x) ∂q ≤ 1 := by
    rw [hq_exp_eq]
    have : lam * (m - ∫ x, x ∂q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.1 (by linarith)
    linarith
  have hq_pos : 0 < ∫ x, Real.exp (f x) ∂q := by
    rw [hq_exp_eq]
    exact one_add_mul_sub_pos hm hlam (integral_mem_Icc_of_ae_mem_Icc hq)
  have hlog_le : Real.log (∫ x, Real.exp (f x) ∂q) ≤ 0 := Real.log_nonpos hq_pos.le hq_le_one
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  rw [hp_eq]
  linarith

/-- **Weak duality for `klInfGe` at a single dual multiplier**: for a probability measure `p` on
`[0, 1]`, `m < 1`, and `lam ∈ [0, 1 / (1 - m))`, `ENNReal.ofReal (klDualObj p m lam) ≤ klInfGe p m`.
-/
theorem ofReal_klDualObj_le_klInfGe {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ico 0 (1 / (1 - m))) :
    ENNReal.ofReal (klDualObj p m lam) ≤ klInfGe p m := by
  rw [klInfGe_def]
  exact le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hmq ↦
    ofReal_klDualObj_le_klDiv hp hq hm hlam hmq

private lemma bddAbove_klDualObj_image {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    BddAbove (klDualObj p m '' Set.Ico 0 (1 / (1 - m))) := by
  have hfin := klInfGe_ne_top_of_lt_one hp hm
  refine ⟨(klInfGe p m).toReal, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_klDualObj_le_klInfGe hp hm hlam)

private lemma nonempty_klDualObj_image (p : Measure ℝ) {m : ℝ} (hm : m < 1) :
    (klDualObj p m '' Set.Ico 0 (1 / (1 - m))).Nonempty :=
  ⟨klDualObj p m 0, 0, ⟨le_rfl, div_pos zero_lt_one (sub_pos.mpr hm)⟩, rfl⟩

/-- **Weak duality for `klDualSup`**: for any probability measure `p` supported on `[0, 1]` and
`m < 1`, `ENNReal.ofReal (klDualSup p m) ≤ klInfGe p m`. -/
theorem ofReal_klDualSup_le_klInfGe {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    ENNReal.ofReal (klDualSup p m) ≤ klInfGe p m := by
  have hfin := klInfGe_ne_top_of_lt_one hp hm
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, klDualSup_def]
  refine csSup_le (nonempty_klDualObj_image p hm) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_klDualObj_le_klInfGe hp hm hlam)

/-- For `m < 1`, the dual supremum `klDualSup p m` is nonnegative. -/
theorem klDualSup_nonneg {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    0 ≤ klDualSup p m := by
  have hmem : (0 : ℝ) ∈ klDualObj p m '' Set.Ico 0 (1 / (1 - m)) :=
    ⟨0, ⟨le_rfl, div_pos zero_lt_one (sub_pos.mpr hm)⟩, klDualObj_zero p m⟩
  rw [klDualSup_def]
  exact le_csSup (bddAbove_klDualObj_image hp hm) hmem

end WeakDuality

/-! ### Strong duality (Honda–Takemura theorem) -/

section StrongDuality

private lemma integrable_inv_one_add_mul_sub {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ico 0 (1 / (1 - m))) :
    Integrable (fun x : ℝ ↦ (1 + lam * (m - x))⁻¹) p := by
  have hlo : 0 < 1 - lam * (1 - m) :=
    (one_add_mul_sub_bounds hm hlam ⟨le_rfl, zero_le_one⟩).2.2
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (1 - lam * (1 - m))⁻¹ ?_
  filter_upwards [hp] with x hx
  have ⟨h1, _, _⟩ := one_add_mul_sub_bounds hm hlam hx
  have hpos : 0 < 1 + lam * (m - x) := lt_of_lt_of_le hlo h1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_le_inv₀ hpos hlo).mpr h1

private lemma continuousOn_integral_inv_one_add {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    ContinuousOn (fun lam : ℝ ↦ ∫ x, (1 + lam * (m - x))⁻¹ ∂p) (Set.Ico 0 (1 / (1 - m))) := by
  intro lam₀ hlam₀
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r, lam₀ < r ∧ r < 1 / (1 - m) := exists_between hlam₀.2
  have hr_pos : 0 < 1 - r * (1 - m) := by
    have : r * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hr_lt
    linarith
  have hnhds : Set.Ico 0 r ∈ 𝓝[Set.Ico 0 (1 / (1 - m))] lam₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio r, isOpen_Iio, hr_gt, ?_⟩
    intro t ⟨ht1, ht2⟩
    exact ⟨ht2.1, ht1⟩
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ (1 - r * (1 - m))⁻¹) ?_ ?_
    (integrable_const _) ?_
  · exact Filter.eventually_of_mem hnhds fun lam _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  · refine Filter.eventually_of_mem hnhds fun lam hlam ↦ ?_
    filter_upwards [hp] with x hx
    have hlam' : lam ∈ Set.Ico 0 (1 / (1 - m)) := ⟨hlam.1, hlam.2.trans hr_lt⟩
    have h1 : 1 - r * (1 - m) ≤ 1 + lam * (m - x) := by
      have : lam * (1 - m) ≤ r * (1 - m) := mul_le_mul_of_nonneg_right hlam.2.le h1m.le
      have ⟨hlow, _, _⟩ := one_add_mul_sub_bounds hm hlam' hx
      linarith
    have hpos : 0 < 1 + lam * (m - x) := lt_of_lt_of_le hr_pos h1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_le_inv₀ hpos hr_pos).mpr h1
  · filter_upwards [hp] with x hx
    have hpos : 0 < 1 + lam₀ * (m - x) := one_add_mul_sub_pos hm hlam₀ hx
    have hcont : ContinuousAt (fun lam : ℝ ↦ (1 + lam * (m - x))⁻¹) lam₀ :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpos.ne'
    exact hcont.continuousWithinAt

private lemma exists_small_lam_integral_inv_lt_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)), ∫ x, (1 + lam * (m - x))⁻¹ ∂p < 1 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hgap : 0 < m - ∫ x, x ∂p := sub_pos.mpr hμm
  have hμ_mem := integral_mem_Icc_of_ae_mem_Icc hp
  have hm0 : 0 < m := lt_of_le_of_lt hμ_mem.1 hμm
  set lam := min (1 / (2 * (1 - m))) ((m - ∫ x, x ∂p) / 4)
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_le1 : lam ≤ 1 / (2 * (1 - m)) := min_le_left _ _
  have hlam_le2 : lam ≤ (m - ∫ x, x ∂p) / 4 := min_le_right _ _
  have hlam_lt : lam < 1 / (1 - m) := by
    calc lam ≤ 1 / (2 * (1 - m)) := hlam_le1
      _ < 1 / (1 - m) := by rw [div_lt_div_iff₀ (by positivity) h1m]; linarith
  refine ⟨lam, ⟨hlam_pos, hlam_lt⟩, ?_⟩
  have hlam_mem : lam ∈ Set.Ico 0 (1 / (1 - m)) := ⟨hlam_pos.le, hlam_lt⟩
  have hpoint : ∀ᵐ x ∂p, (1 + lam * (m - x))⁻¹ ≤ 1 - lam * (m - x) + 2 * lam ^ 2 := by
    filter_upwards [hp] with x hx
    have hlow : (1 : ℝ) / 2 ≤ 1 + lam * (m - x) := by
      have h1 : lam * (1 - m) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hlam_le1 h1m.le
        have hEq : 1 / (2 * (1 - m)) * (1 - m) = 1 / 2 := by field_simp [h1m.ne']
        linarith
      have ⟨h2, _, _⟩ := one_add_mul_sub_bounds hm hlam_mem hx
      linarith
    have hpos : 0 < 1 + lam * (m - x) := by linarith
    have hsq : (m - x) ^ 2 ≤ 1 := by
      have habs : |m - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1, hm]⟩
      nlinarith [sq_abs (m - x), abs_nonneg (m - x)]
    have hid : (1 + lam * (m - x))⁻¹ =
        1 - lam * (m - x) + lam ^ 2 * (m - x) ^ 2 / (1 + lam * (m - x)) := by
      field_simp [hpos.ne']; ring
    rw [hid]
    have hdiv : lam ^ 2 * (m - x) ^ 2 / (1 + lam * (m - x)) ≤ 2 * lam ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg lam]
    linarith
  have hpx := integrable_id_of_ae_mem_Icc hp
  have hlin : Integrable (fun x : ℝ ↦ lam * (m - x)) p :=
    ((integrable_const m).sub hpx).const_mul lam
  have h1sub : Integrable (fun x : ℝ ↦ 1 - lam * (m - x)) p :=
    (integrable_const 1).sub hlin
  have hrhs_int : Integrable (fun x : ℝ ↦ (1 - lam * (m - x)) + 2 * lam ^ 2) p :=
    h1sub.add (integrable_const _)
  have hint_le : ∫ x, (1 + lam * (m - x))⁻¹ ∂p ≤
      ∫ x, ((1 - lam * (m - x)) + 2 * lam ^ 2) ∂p :=
    integral_mono_ae (integrable_inv_one_add_mul_sub hp hm hlam_mem) hrhs_int hpoint
  have hrhs_val : ∫ x, ((1 - lam * (m - x)) + 2 * lam ^ 2) ∂p =
      1 - lam * (m - ∫ x, x ∂p) + 2 * lam ^ 2 := by
    rw [integral_add h1sub (integrable_const (2 * lam ^ 2)),
      integral_sub (integrable_const 1) hlin,
      integral_const_mul, integral_sub (integrable_const m) hpx,
      integral_const, integral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, one_mul, one_mul, one_mul]
  rw [hrhs_val] at hint_le
  nlinarith

/-- Case A of Honda–Takemura strong duality: if there is an interior root `lam* ∈ (0, 1/(1 - m))`
with `∫ (1 + lam* (m - x))⁻¹ dp = 1`, then the tilted measure `q` attains
`klDiv p q = ENNReal.ofReal (klDualObj p m lam*)`. -/
private lemma klInfEq_le_ofReal_klDualSup_of_exists_root {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)))
    (hroot : ∫ x, (1 + lam * (m - x))⁻¹ ∂p = 1) :
    klInfEq p m ≤ ENNReal.ofReal (klDualSup p m) := by
  have hlam_mem : lam ∈ Set.Ico 0 (1 / (1 - m)) := ⟨hlam.1.le, hlam.2⟩
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then (1 + lam * (m - x))⁻¹ else 1
  have hg_meas : Measurable g := Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hg_pos : ∀ x, 0 < g x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [show g x = (1 + lam * (m - x))⁻¹ from ite_eq_left hx]
      exact inv_pos.mpr (one_add_mul_sub_pos hm hlam_mem hx)
    · rw [show g x = 1 from ite_eq_right hx]
      exact zero_lt_one
  have hg_ae : g =ᵐ[p] fun x ↦ (1 + lam * (m - x))⁻¹ :=
    hp.mono fun x hx ↦ ite_eq_left hx
  have hg_int : Integrable g p := (integrable_inv_one_add_mul_sub hp hm hlam_mem).congr hg_ae.symm
  have hg_int_eq : ∫ x, g x ∂p = 1 := (integral_congr_ae hg_ae).trans hroot
  let q : Measure ℝ := p.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hq_prob : IsProbabilityMeasure q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hg_pos x).le),
      hg_int_eq, ENNReal.ofReal_one]
  have hq_Icc : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous p _).ae_le hp
  have hq_mean : ∫ x, x ∂q = m := by
    have hq_id : ∫ x, x ∂q = ∫ x, g x * x ∂p := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg_pos x).le, smul_eq_mul]
    rw [hq_id]
    have hdiff : ∫ x, g x * (m - x) ∂p = 0 := by
      have hae : (fun x ↦ g x * (m - x)) =ᵐ[p]
          fun x ↦ lam⁻¹ * (1 - (1 + lam * (m - x))⁻¹) := by
        filter_upwards [hp] with x hx
        have hpos := one_add_mul_sub_pos hm hlam_mem hx
        rw [show g x = (1 + lam * (m - x))⁻¹ from ite_eq_left hx]
        field_simp [hlam.1.ne', hpos.ne']
        ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_sub (integrable_const 1) (integrable_inv_one_add_mul_sub hp hm hlam_mem),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hroot, sub_self, mul_zero]
    have hg_x_int : Integrable (fun x ↦ g x * x) p := by
      have hlo : 0 < 1 - lam * (1 - m) :=
        (one_add_mul_sub_bounds hm hlam_mem ⟨le_rfl, zero_le_one⟩).2.2
      refine Integrable.of_bound (hg_meas.mul measurable_id).aestronglyMeasurable
        (1 - lam * (1 - m))⁻¹ ?_
      filter_upwards [hp] with x hx
      rw [show g x = (1 + lam * (m - x))⁻¹ from ite_eq_left hx]
      have ⟨h1, _, _⟩ := one_add_mul_sub_bounds hm hlam_mem hx
      have hpos := lt_of_lt_of_le hlo h1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hx.1)]
      calc (1 + lam * (m - x))⁻¹ * x ≤ (1 + lam * (m - x))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hpos.le)
        _ = (1 + lam * (m - x))⁻¹ := mul_one _
        _ ≤ (1 - lam * (1 - m))⁻¹ := (inv_le_inv₀ hpos hlo).mpr h1
    have hsplit : (fun x ↦ g x * (m - x)) = fun x ↦ m * g x - g x * x := by ext x; ring
    rw [hsplit, integral_sub (hg_int.const_mul m) hg_x_int, integral_const_mul, hg_int_eq,
      mul_one] at hdiff
    linarith
  have hp_ac_q : p ≪ q :=
    withDensity_absolutelyContinuous' hg_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
  have hrn : p.rnDeriv q =ᵐ[p] fun x ↦ ENNReal.ofReal (1 + lam * (m - x)) := by
    have h1 := Measure.rnDeriv_withDensity_right p p hg_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    filter_upwards [h1, p.rnDeriv_self, hp] with x hx1 hx2 hx
    rw [hx1, hx2, mul_one, show g x = (1 + lam * (m - x))⁻¹ from ite_eq_left hx]
    have hpos := one_add_mul_sub_pos hm hlam_mem hx
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hpos), inv_inv]
  have hllr_ae : llr p q =ᵐ[p] fun x ↦ Real.log (1 + lam * (m - x)) := by
    filter_upwards [hrn, hp] with x hxr hx
    change Real.log (p.rnDeriv q x).toReal = Real.log (1 + lam * (m - x))
    rw [hxr, ENNReal.toReal_ofReal (one_add_mul_sub_pos hm hlam_mem hx).le]
  have hlog_int : Integrable (fun x ↦ Real.log (1 + lam * (m - x))) p := by
    have hlo : 0 < 1 - lam * (1 - m) :=
      (one_add_mul_sub_bounds hm hlam_mem ⟨le_rfl, zero_le_one⟩).2.2
    set c_hi := 1 + lam * max m 0
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (max |Real.log (1 - lam * (1 - m))| |Real.log c_hi|) ?_
    filter_upwards [hp] with x hx
    have ⟨h1, h2, _⟩ := one_add_mul_sub_bounds hm hlam_mem hx
    have h2' : 1 + lam * (m - x) ≤ c_hi := by
      have : lam * m ≤ lam * max m 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.1.le
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have hlog_lo := Real.log_le_log hlo h1
    have hlog_hi := Real.log_le_log (lt_of_lt_of_le hlo h1) h2'
    exact ⟨by linarith [neg_abs_le (Real.log (1 - lam * (1 - m))),
          le_max_left |Real.log (1 - lam * (1 - m))| |Real.log c_hi|],
      by linarith [le_abs_self (Real.log c_hi),
          le_max_right |Real.log (1 - lam * (1 - m))| |Real.log c_hi|]⟩
  have hllr_int : Integrable (llr p q) p := hlog_int.congr hllr_ae.symm
  have hkl_eq : klDiv p q = ENNReal.ofReal (klDualObj p m lam) := by
    rw [klDiv_of_ac_of_integrable hp_ac_q hllr_int, probReal_univ, probReal_univ,
      add_sub_cancel_right, integral_congr_ae hllr_ae, ← klDualObj_def]
  calc klInfEq p m ≤ klDiv p q := klInfEq_le_klDiv hq_Icc hq_mean
    _ = ENNReal.ofReal (klDualObj p m lam) := hkl_eq
    _ ≤ ENNReal.ofReal (klDualSup p m) :=
      ENNReal.ofReal_le_ofReal (le_csSup (bddAbove_klDualObj_image hp hm) ⟨lam, hlam_mem, rfl⟩)

/-- Helper for Case B: if `∫ (1 + lam * (m - x))⁻¹ dp ≤ 1` for all `lam ∈ (0, 1 / (1 - m))`,
then `p {1} = 0`. -/
private lemma measure_singleton_one_eq_zero_of_forall_le_one {p : Measure ℝ}
    [IsProbabilityMeasure p] (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hle : ∀ lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)), ∫ x, (1 + lam * (m - x))⁻¹ ∂p ≤ 1) :
    p {1} = 0 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  by_contra hne
  have hpos : 0 < p.real {1} := ENNReal.toReal_pos hne (measure_ne_top p _)
  set δ := min (p.real {1} / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set lam := (1 - δ) / (1 - m)
  have hlam_pos : 0 < lam := div_pos (by linarith) h1m
  have hlam_lt : lam < 1 / (1 - m) := (div_lt_div_iff_of_pos_right h1m).mpr (by linarith)
  have hlam_mem : lam ∈ Set.Ico 0 (1 / (1 - m)) := ⟨hlam_pos.le, hlam_lt⟩
  have hval1 : 1 + lam * (m - 1) = δ := by dsimp [lam]; field_simp [h1m.ne']; ring
  have hind : p.real {1} * δ⁻¹ ≤ ∫ x, (1 + lam * (m - x))⁻¹ ∂p := by
    have hint := integrable_inv_one_add_mul_sub hp hm hlam_mem
    have hsub := integral_mono_ae
      ((integrable_const (δ⁻¹)).indicator (measurableSet_singleton 1)) hint
      (hp.mono fun x hx ↦ by
        by_cases h1 : x ∈ ({1} : Set ℝ)
        · rw [Set.indicator_of_mem h1]
          have hx1 : x = 1 := Set.mem_singleton_iff.mp h1
          dsimp only
          rw [hx1, hval1]
        · rw [Set.indicator_of_notMem h1]
          exact inv_nonneg.mpr (one_add_mul_sub_pos hm hlam_mem hx).le)
    rw [integral_indicator_const _ (measurableSet_singleton 1), smul_eq_mul] at hsub
    exact hsub
  have hle1 := hle lam ⟨hlam_pos, hlam_lt⟩
  have hgt1 : 1 < p.real {1} * δ⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  linarith

/-- Helper for Case B: dominated convergence for `klDualObj p m (lamSeq n)` along
`lamSeq n ↑ 1 / (1 - m)`. -/
private lemma tendsto_klDualObj_of_boundary {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp_Ico : ∀ᵐ x ∂p, x ∈ Set.Ico (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    {g : ℝ → ℝ} (hg_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, g x = (1 - m) / (1 - x))
    (hg_pos : ∀ x, 0 < g x) (hg_int : Integrable g p)
    {lamSeq : ℕ → ℝ} (hlamSeq_mem : ∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)))
    (hlamSeq_tendsto : Tendsto lamSeq atTop (𝓝 (1 / (1 - m)))) :
    Tendsto (fun n ↦ klDualObj p m (lamSeq n)) atTop
      (𝓝 (∫ x, Real.log ((1 - x) / (1 - m)) ∂p)) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  simp only [klDualObj_def]
  set M := 1 + max m 0 / (1 - m)
  let B : ℝ → ℝ := fun x ↦ g x + |Real.log M|
  have hB_int : Integrable B p := hg_int.add (integrable_const _)
  refine tendsto_integral_of_dominated_convergence B
    (fun n ↦ Measurable.aestronglyMeasurable (by fun_prop)) hB_int (fun n ↦ ?_) ?_
  · filter_upwards [hp_Ico] with x hx
    have hlam_n := hlamSeq_mem n
    have hlam_mem : lamSeq n ∈ Set.Ico 0 (1 / (1 - m)) := ⟨hlam_n.1.le, hlam_n.2⟩
    have hpos := one_add_mul_sub_pos hm hlam_mem ⟨hx.1, hx.2.le⟩
    have hup : 1 + lamSeq n * (m - x) ≤ M := by
      have h1 : lamSeq n * (m - x) ≤ lamSeq n * max m 0 :=
        mul_le_mul_of_nonneg_left (le_trans (by linarith [hx.1]) (le_max_left m 0)) hlam_n.1.le
      have h2 : lamSeq n * max m 0 ≤ (1 / (1 - m)) * max m 0 :=
        mul_le_mul_of_nonneg_right hlam_n.2.le (le_max_right m 0)
      dsimp [M]; ring_nf at h2 ⊢; linarith
    have hlog_up : Real.log (1 + lamSeq n * (m - x)) ≤ Real.log M :=
      Real.log_le_log hpos hup
    have hlog_lo : -g x ≤ Real.log (1 + lamSeq n * (m - x)) := by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rcases le_total x m with hxm | hmx
      · have hge1 : 1 ≤ 1 + lamSeq n * (m - x) := by
          have : 0 ≤ lamSeq n * (m - x) := mul_nonneg hlam_n.1.le (by linarith)
          linarith
        have hlog0 : 0 ≤ Real.log (1 + lamSeq n * (m - x)) := Real.log_nonneg hge1
        linarith [(hg_pos x).le]
      · have hge_lim : (1 - x) / (1 - m) ≤ 1 + lamSeq n * (m - x) := by
          have h1 : 1 / (1 - m) * (m - x) ≤ lamSeq n * (m - x) :=
            mul_le_mul_of_nonpos_right hlam_n.2.le (by linarith)
          have h2 : 1 + 1 / (1 - m) * (m - x) = (1 - x) / (1 - m) := by
            field_simp [h1m.ne']; ring
          linarith
        have hu : 0 < (1 - x) / (1 - m) := div_pos h1x h1m
        have h1 := Real.one_sub_inv_le_log_of_pos hu
        have h2 := Real.log_le_log hu hge_lim
        rw [hg_eq x hx]
        rw [inv_div] at h1
        linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [B]; linarith [abs_nonneg (Real.log M)],
      by dsimp [B]; linarith [le_abs_self (Real.log M), (hg_pos x).le]⟩
  · filter_upwards [hp_Ico] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hlim_den : Tendsto (fun n ↦ 1 + lamSeq n * (m - x)) atTop
        (𝓝 ((1 - x) / (1 - m))) := by
      have h : Tendsto (fun n ↦ (1 : ℝ) + lamSeq n * (m - x)) atTop
          (𝓝 (1 + 1 / (1 - m) * (m - x))) :=
        tendsto_const_nhds.add (hlamSeq_tendsto.mul_const (m - x))
      have hden_eq : 1 + 1 / (1 - m) * (m - x) = (1 - x) / (1 - m) := by
        field_simp [h1m.ne']; ring
      rwa [hden_eq] at h
    exact (Real.continuousAt_log (div_pos h1x h1m).ne').tendsto.comp hlim_den

/-- Helper for Case B: Fatou's lemma shows that the boundary tilt `g(x) = (1 - m) / (1 - x)`
on `[0, 1)` is `p`-integrable with `∫ g dp ≤ 1`. -/
private lemma boundary_density_integrable_and_le_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) (hp_Ico : ∀ᵐ x ∂p, x ∈ Set.Ico (0 : ℝ) 1)
    {m : ℝ} (hm : m < 1)
    (hle : ∀ lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)), ∫ x, (1 + lam * (m - x))⁻¹ ∂p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, g x = (1 - m) / (1 - x))
    (hg_pos : ∀ x, 0 < g x)
    {lamSeq : ℕ → ℝ} (hlamSeq_mem : ∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)))
    (hlamSeq_tendsto : Tendsto lamSeq atTop (𝓝 (1 / (1 - m)))) :
    Integrable g p ∧ ∫ x, g x ∂p ≤ 1 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hfn_lim : ∀ᵐ x ∂p, Tendsto (fun n ↦ ENNReal.ofReal (1 + lamSeq n * (m - x))⁻¹) atTop
      (𝓝 (ENNReal.ofReal (g x))) := by
    filter_upwards [hp_Ico] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hlim_den : Tendsto (fun n ↦ 1 + lamSeq n * (m - x)) atTop
        (𝓝 ((1 - x) / (1 - m))) := by
      have h : Tendsto (fun n ↦ (1 : ℝ) + lamSeq n * (m - x)) atTop
          (𝓝 (1 + 1 / (1 - m) * (m - x))) :=
        tendsto_const_nhds.add (hlamSeq_tendsto.mul_const (m - x))
      have hden_eq : 1 + 1 / (1 - m) * (m - x) = (1 - x) / (1 - m) := by
        field_simp [h1m.ne']; ring
      rwa [hden_eq] at h
    have hinv_eq : ((1 - x) / (1 - m))⁻¹ = g x := by rw [hg_eq x hx, inv_div]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hinv_eq ▸ hlim_den.inv₀ (div_pos h1x h1m).ne')
  have hlint_g_le_one : ∫⁻ x, ENNReal.ofReal (g x) ∂p ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂p
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (1 + lamSeq n * (m - x))⁻¹) atTop ∂p :=
          lintegral_congr_ae (hfn_lim.mono fun x hx ↦ hx.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 + lamSeq n * (m - x))⁻¹ ∂p) atTop :=
          lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
      _ ≤ liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          have hmem : lamSeq n ∈ Set.Ico 0 (1 / (1 - m)) :=
            ⟨(hlamSeq_mem n).1.le, (hlamSeq_mem n).2⟩
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_mul_sub hp hm hmem)
            (hp.mono fun x hx ↦ inv_nonneg.mpr (one_add_mul_sub_pos hm hmem hx).le),
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hle (lamSeq n) (hlamSeq_mem n))
      _ = 1 := liminf_const 1
  have hg_int : Integrable g p := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) := by
      ext x; rw [Real.eNorm_eq_ofReal (hg_pos x).le]
    rw [heq]
    exact hlint_g_le_one.trans_lt ENNReal.one_lt_top
  refine ⟨hg_int, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hg_pos x).le)
  rw [← h, ← ENNReal.ofReal_one] at hlint_g_le_one
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hlint_g_le_one

/-- Case B of Honda–Takemura strong duality: when `∫ (1 + lam * (m - x))⁻¹ dp ≤ 1` for all
`lam ∈ (0, 1 / (1 - m))`, the limiting tilt plus a point mass at `1` attains
`klDiv p q ≤ ENNReal.ofReal (klDualSup p m)`. -/
private lemma klInfEq_le_ofReal_klDualSup_of_forall_le_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hle : ∀ lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)), ∫ x, (1 + lam * (m - x))⁻¹ ∂p ≤ 1) :
    klInfEq p m ≤ ENNReal.ofReal (klDualSup p m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hp1_zero : p {1} = 0 := measure_singleton_one_eq_zero_of_forall_le_one hp hm hle
  have hp_Ico : ∀ᵐ x ∂p, x ∈ Set.Ico (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ x ∂p, x ≠ 1 := by simpa [ae_iff] using hp1_zero
    filter_upwards [hp, hne1] with x hx h1
    exact ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
  let lamSeq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) / (1 - m)
  have hlamSeq_mem : ∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith)
    refine ⟨div_pos (by linarith) h1m, (div_lt_div_iff_of_pos_right h1m).mpr ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hlamSeq_tendsto : Tendsto lamSeq atTop (𝓝 (1 / (1 - m))) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) / (1 - m)) atTop
        (𝓝 ((1 - 0) / (1 - m))) :=
      (tendsto_const_nhds.sub hinv).div_const (1 - m)
    simpa [lamSeq, sub_zero] using h1
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ico (0 : ℝ) 1 then (1 - m) / (1 - x) else 1
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ico (by fun_prop) measurable_const
  have hg_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, g x = (1 - m) / (1 - x) := fun _ hx ↦ ite_eq_left hx
  have hg_pos : ∀ x, 0 < g x := fun x ↦ by
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [hg_eq x hx]; exact div_pos h1m (sub_pos.mpr hx.2)
    · rw [show g x = 1 from ite_eq_right hx]; exact zero_lt_one
  obtain ⟨hg_int, hα0_le_one⟩ := boundary_density_integrable_and_le_one hp hp_Ico hm hle
    hg_meas hg_eq hg_pos hlamSeq_mem hlamSeq_tendsto
  set α₀ := ∫ x, g x ∂p
  have hα0_nonneg : 0 ≤ α₀ := integral_nonneg fun x ↦ (hg_pos x).le
  let q₁ : Measure ℝ := p.withDensity (fun x ↦ ENNReal.ofReal (g x))
  let q₂ : Measure ℝ := ENNReal.ofReal (1 - α₀) • Measure.dirac 1
  let q : Measure ℝ := q₁ + q₂
  have hq₁_univ : q₁ univ = ENNReal.ofReal α₀ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hg_pos x).le)]
  have hq₁_fin : IsFiniteMeasure q₁ := ⟨hq₁_univ ▸ ENNReal.ofReal_lt_top⟩
  have hq₂_fin : IsFiniteMeasure q₂ :=
    ⟨by simp only [q₂, FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.ofReal_lt_top⟩
  have hq_prob : IsProbabilityMeasure q := by
    constructor
    simp [q, q₂, hq₁_univ, ← ENNReal.ofReal_add hα0_nonneg (sub_nonneg.mpr hα0_le_one)]
  have hq_Icc : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_add_measure_iff]
    refine ⟨(withDensity_absolutelyContinuous p _).ae_le hp, ae_smul_of_ae (by simp) _⟩
  have hq_mean : ∫ x, x ∂q = m := by
    have hq₁_id : Integrable (fun x : ℝ ↦ x) q₁ :=
      integrable_id_of_ae_mem_Icc (hp := (withDensity_absolutelyContinuous p _).ae_le hp)
    have hq₂_id : Integrable (fun x : ℝ ↦ x) q₂ :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hq₁_id hq₂_id, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα0_le_one), integral_dirac, smul_eq_mul, mul_one]
    have h1 : ∫ x, x ∂q₁ = ∫ x, g x * x ∂p := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg_pos x).le, smul_eq_mul]
    rw [h1]
    have hgx_eq : (fun x ↦ g x * x) =ᵐ[p] fun x ↦ g x - (1 - m) := by
      filter_upwards [hp_Ico] with x hx
      rw [hg_eq x hx]
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      field_simp [h1x]; ring
    rw [integral_congr_ae hgx_eq, integral_sub hg_int (integrable_const (1 - m)),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp [α₀]; ring
  have hq₁_ac_p : p ≪ q₁ :=
    withDensity_absolutelyContinuous' hg_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
  have hp_ac_q : p ≪ q := hq₁_ac_p.add_right q₂
  have hmut : q₁ ⟂ₘ q₂ := by
    refine ⟨{1}, measurableSet_singleton 1, ?_, ?_⟩
    · exact withDensity_absolutelyContinuous p _ hp1_zero
    · simp [q₂]
  have hrn_add : p.rnDeriv q =ᵐ[q₁] p.rnDeriv q₁ :=
    Measure.rnDeriv_add_right_of_mutuallySingular hmut
  have hrn_q₁ : p.rnDeriv q₁ =ᵐ[p] fun x ↦ ENNReal.ofReal ((g x)⁻¹) := by
    have h1 := Measure.rnDeriv_withDensity_right p p hg_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    filter_upwards [h1, p.rnDeriv_self] with x hx1 hx2
    rw [hx1, hx2, mul_one, ← ENNReal.ofReal_inv_of_pos (hg_pos x)]
  have hrn_p : p.rnDeriv q =ᵐ[p] fun x ↦ ENNReal.ofReal ((1 - x) / (1 - m)) := by
    filter_upwards [hq₁_ac_p.ae_le hrn_add, hrn_q₁, hp_Ico] with x h1 h2 hx
    rw [h1, h2, hg_eq x hx, inv_div]
  have hllr_ae : llr p q =ᵐ[p] fun x ↦ Real.log ((1 - x) / (1 - m)) := by
    filter_upwards [hrn_p, hp_Ico] with x hx hIco
    change Real.log (p.rnDeriv q x).toReal = Real.log ((1 - x) / (1 - m))
    rw [hx, ENNReal.toReal_ofReal (div_pos (sub_pos.mpr hIco.2) h1m).le]
  have hlog_int : Integrable (fun x ↦ Real.log ((1 - x) / (1 - m))) p := by
    have hbound : Integrable (fun x ↦ g x + |Real.log (1 / (1 - m))|) p :=
      hg_int.add (integrable_const _)
    refine hbound.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hp_Ico] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hu : 0 < (1 - x) / (1 - m) := div_pos h1x h1m
    have hup : Real.log ((1 - x) / (1 - m)) ≤ Real.log (1 / (1 - m)) :=
      Real.log_le_log hu (div_le_div_of_nonneg_right (by linarith [hx.1]) h1m.le)
    have hlo : -g x ≤ Real.log ((1 - x) / (1 - m)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hu
      rw [hg_eq x hx]
      rw [inv_div] at h1
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [abs_nonneg (Real.log (1 / (1 - m)))],
      by linarith [le_abs_self (Real.log (1 / (1 - m))), (hg_pos x).le]⟩
  have hllr_int : Integrable (llr p q) p := hlog_int.congr hllr_ae.symm
  have hkl_eq : klDiv p q = ENNReal.ofReal (∫ x, Real.log ((1 - x) / (1 - m)) ∂p) := by
    rw [klDiv_of_ac_of_integrable hp_ac_q hllr_int, probReal_univ, probReal_univ,
      add_sub_cancel_right, integral_congr_ae hllr_ae]
  have hlim_obj := tendsto_klDualObj_of_boundary hp_Ico hm hg_eq hg_pos hg_int hlamSeq_mem
    hlamSeq_tendsto
  have hle_sup : ∫ x, Real.log ((1 - x) / (1 - m)) ∂p ≤ klDualSup p m := by
    refine le_of_tendsto hlim_obj (Eventually.of_forall fun n ↦ ?_)
    have hmem : lamSeq n ∈ Set.Ico 0 (1 / (1 - m)) := ⟨(hlamSeq_mem n).1.le, (hlamSeq_mem n).2⟩
    exact le_csSup (bddAbove_klDualObj_image hp hm) ⟨lamSeq n, hmem, rfl⟩
  calc klInfEq p m ≤ klDiv p q := klInfEq_le_klDiv hq_Icc hq_mean
    _ = ENNReal.ofReal (∫ x, Real.log ((1 - x) / (1 - m)) ∂p) := hkl_eq
    _ ≤ ENNReal.ofReal (klDualSup p m) := ENNReal.ofReal_le_ofReal hle_sup

/-- **Honda–Takemura Strong Duality (equality projection)**: for any probability measure `p`
supported on `[0, 1]` and any `m` with `∫ x, x ∂p < m` and `m < 1`,
`klInfEq p m = ENNReal.ofReal (klDualSup p m)`. -/
theorem klInfEq_eq_ofReal_klDualSup {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    klInfEq p m = ENNReal.ofReal (klDualSup p m) := by
  refine le_antisymm ?_ ((ofReal_klDualSup_le_klInfGe hp hm).trans (klInfGe_le_klInfEq p m))
  by_cases hgt : ∃ lam₁ ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)),
      1 < ∫ x, (1 + lam₁ * (m - x))⁻¹ ∂p
  · obtain ⟨lam₀, hlam₀, hlt₀⟩ := exists_small_lam_integral_inv_lt_one hp hμm hm
    obtain ⟨lam₁, hlam₁, hgt₁⟩ := hgt
    let h : ℝ → ℝ := fun lam ↦ ∫ x, (1 + lam * (m - x))⁻¹ ∂p
    have hcont := continuousOn_integral_inv_one_add hp hm
    rcases le_total lam₀ lam₁ with h01 | h10
    · have hsub : Set.Icc lam₀ lam₁ ⊆ Set.Ico 0 (1 / (1 - m)) := fun t ht ↦
        ⟨hlam₀.1.le.trans ht.1, lt_of_le_of_lt ht.2 hlam₁.2⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (h lam₀) (h lam₁) := ⟨hlt₀.le, hgt₁.le⟩
      obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
        intermediate_value_Icc h01 (hcont.mono hsub) h1_mem
      have hlamStar_Ioo : lamStar ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)) :=
        ⟨lt_of_lt_of_le hlam₀.1 hlamStar_mem.1, lt_of_le_of_lt hlamStar_mem.2 hlam₁.2⟩
      exact klInfEq_le_ofReal_klDualSup_of_exists_root hp hm hlamStar_Ioo hlamStar_eq
    · have hsub : Set.Icc lam₁ lam₀ ⊆ Set.Ico 0 (1 / (1 - m)) := fun t ht ↦
        ⟨hlam₁.1.le.trans ht.1, lt_of_le_of_lt ht.2 hlam₀.2⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (h lam₀) (h lam₁) := ⟨hlt₀.le, hgt₁.le⟩
      obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
        intermediate_value_Icc' h10 (hcont.mono hsub) h1_mem
      have hlamStar_Ioo : lamStar ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)) :=
        ⟨lt_of_lt_of_le hlam₁.1 hlamStar_mem.1, lt_of_le_of_lt hlamStar_mem.2 hlam₀.2⟩
      exact klInfEq_le_ofReal_klDualSup_of_exists_root hp hm hlamStar_Ioo hlamStar_eq
  · push Not at hgt
    exact klInfEq_le_ofReal_klDualSup_of_forall_le_one hp hm hgt

/-- **Honda–Takemura Strong Duality (right-sided projection)**: for any probability measure `p`
supported on `[0, 1]` and any `m` with `∫ x, x ∂p < m` and `m < 1`,
`klInfGe p m = ENNReal.ofReal (klDualSup p m)`. -/
theorem klInfGe_eq_ofReal_klDualSup {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    klInfGe p m = ENNReal.ofReal (klDualSup p m) :=
  le_antisymm ((klInfGe_le_klInfEq p m).trans (klInfEq_eq_ofReal_klDualSup hp hμm hm).le)
    (ofReal_klDualSup_le_klInfGe hp hm)

/-- For any probability measure `p` supported on `[0, 1]` and any `m` with `∫ x, x ∂p < m` and
`m < 1`, the right-sided and equality-constrained projections coincide. -/
theorem klInfGe_eq_klInfEq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    klInfGe p m = klInfEq p m := by
  rw [klInfGe_eq_ofReal_klDualSup hp hμm hm, klInfEq_eq_ofReal_klDualSup hp hμm hm]

/-- Real-valued form of Honda–Takemura strong duality: `(klInfGe p m).toReal = klDualSup p m`
for `∫ x, x ∂p < m < 1`. -/
theorem toReal_klInfGe_eq_klDualSup {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    (klInfGe p m).toReal = klDualSup p m := by
  rw [klInfGe_eq_ofReal_klDualSup hp hμm hm, ENNReal.toReal_ofReal (klDualSup_nonneg hp hm)]

/-- **Symmetric left-sided Honda–Takemura duality**: for a probability measure `p` supported on
`[0, 1]` and `0 < m < ∫ x, x ∂p`, both `klInfLe p m` and `klInfEq p m` equal
`ENNReal.ofReal (sSup ((fun lam ↦ ∫ x, Real.log (1 + lam * (x - m)) ∂p) '' Set.Ico 0 (1 / m)))`. -/
theorem klInfLe_eq_ofReal_klDualSup_neg {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm0 : 0 < m) (hmμ : m < ∫ x, x ∂p) :
    klInfLe p m = ENNReal.ofReal
      (sSup ((fun lam ↦ ∫ x, Real.log (1 + lam * (x - m)) ∂p) '' Set.Ico 0 (1 / m))) ∧
    klInfEq p m = ENNReal.ofReal
      (sSup ((fun lam ↦ ∫ x, Real.log (1 + lam * (x - m)) ∂p) '' Set.Ico 0 (1 / m))) := by
  let p' := p.map (fun t : ℝ ↦ 1 - t)
  have hp'_prob : IsProbabilityMeasure p' := isProbabilityMeasure_map_one_sub p
  have hp'_Icc : ∀ᵐ x ∂p', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hp
  have hμ'_lt : ∫ x, x ∂p' < 1 - m := by rw [integral_map_one_sub hp]; linarith
  have hm'_lt : 1 - m < 1 := by linarith
  have hobj_eq : ∀ lam, klDualObj p' (1 - m) lam = ∫ x, Real.log (1 + lam * (x - m)) ∂p := by
    intro lam
    rw [klDualObj_def]
    have h := integral_map (μ := p) (φ := fun t : ℝ ↦ 1 - t)
      (f := fun x : ℝ ↦ Real.log (1 + lam * (1 - m - x)))
      measurable_one_sub.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))
    rw [h]
    congr 1; ext x; ring_nf
  have hsup_eq : klDualSup p' (1 - m) =
      sSup ((fun lam ↦ ∫ x, Real.log (1 + lam * (x - m)) ∂p) '' Set.Ico 0 (1 / m)) := by
    rw [klDualSup_def, show 1 - (1 - m) = m by ring]
    congr 1; ext y; simp [hobj_eq]
  rw [klInfLe_eq_klInfGe_map_one_sub, klInfEq_eq_klInfEq_map_one_sub]
  exact ⟨(klInfGe_eq_ofReal_klDualSup hp'_Icc hμ'_lt hm'_lt).trans
      (congrArg ENNReal.ofReal hsup_eq),
    (klInfEq_eq_ofReal_klDualSup hp'_Icc hμ'_lt hm'_lt).trans
      (congrArg ENNReal.ofReal hsup_eq)⟩

end StrongDuality

/-! ### Pinsker mean lower bound on `[0, 1]` and interior `ε`-optimality -/

section PinskerAndOptimality

/-- **Pinsker mean lower bound on `[0, 1]`**: for any probability measures `p, q` supported on
`[0, 1]`, `ENNReal.ofReal (2 * (∫ x, x ∂p - ∫ x, x ∂q) ^ 2) ≤ klDiv p q`. -/
theorem ofReal_two_mul_sq_integral_sub_le_klDiv {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * (∫ x, x ∂p - ∫ x, x ∂q) ^ 2) ≤ klDiv p q := by
  have hp_id := integrable_id_of_ae_mem_Icc hp
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := q) (X := fun x : ℝ ↦ x)
    aemeasurable_id (a := 0) (b := 1) hq
  let t := 4 * (∫ x, x ∂p - ∫ x, x ∂q)
  have hcgf := hsg.cgf_le t
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := p) (ν := q)
    (((hp_id.sub (integrable_const (∫ x, x ∂q))).const_mul t))
    (hsg.integrable_exp_mul t)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub hp_id (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp only [cgf, mgf, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat] at hcgf
  dsimp [t] at *
  nlinarith

/-- Pinsker lower bound for the right-sided information projection `klInfGe`: when
`∫ x, x ∂p ≤ m`, `ENNReal.ofReal (2 * (m - ∫ x, x ∂p) ^ 2) ≤ klInfGe p m`. -/
theorem ofReal_two_mul_sq_sub_le_klInfGe {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ x, x ∂p ≤ m) :
    ENNReal.ofReal (2 * (m - ∫ x, x ∂p) ^ 2) ≤ klInfGe p m := by
  rw [klInfGe_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_two_mul_sq_integral_sub_le_klDiv hp hq)
  nlinarith

/-- Pinsker lower bound for the left-sided information projection `klInfLe`: when
`m ≤ ∫ x, x ∂p`, `ENNReal.ofReal (2 * (∫ x, x ∂p - m) ^ 2) ≤ klInfLe p m`. -/
theorem ofReal_two_mul_sq_sub_le_klInfLe {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ≤ ∫ x, x ∂p) :
    ENNReal.ofReal (2 * (∫ x, x ∂p - m) ^ 2) ≤ klInfLe p m := by
  rw [klInfLe_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqm ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_two_mul_sq_integral_sub_le_klDiv hp hq)
  nlinarith

/-- Pinsker lower bound for the set-constrained information projection `klInfSet`: if `0 ≤ Δ`
and every `θ ∈ S` satisfies `Δ ≤ |θ - ∫ x, x ∂p|`, then `ENNReal.ofReal (2 * Δ ^ 2) ≤ klInfSet p S`.
-/
theorem ofReal_two_mul_sq_le_klInfSet {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hS : ∀ θ ∈ S, Δ ≤ |θ - ∫ x, x ∂p|) :
    ENNReal.ofReal (2 * Δ ^ 2) ≤ klInfSet p S := by
  rw [klInfSet_def]
  refine le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun hq ↦ le_iInf fun hqS ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_two_mul_sq_integral_sub_le_klDiv hp hq)
  have h1 : Δ ≤ |∫ x, x ∂p - ∫ x, x ∂q| := by
    rw [abs_sub_comm]; exact hS _ hqS
  have h2 : Δ ^ 2 ≤ (∫ x, x ∂p - ∫ x, x ∂q) ^ 2 := by
    rw [← sq_abs (∫ x, x ∂p - ∫ x, x ∂q)]
    exact pow_le_pow_left₀ hΔ h1 2
  linarith

/-- Pinsker lower bound for the Honda–Takemura dual supremum: when `∫ x, x ∂p < m < 1`,
`2 * (m - ∫ x, x ∂p) ^ 2 ≤ klDualSup p m`. -/
theorem two_mul_sq_sub_le_klDualSup {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    2 * (m - ∫ x, x ∂p) ^ 2 ≤ klDualSup p m := by
  have h := ofReal_two_mul_sq_sub_le_klInfGe hp hμm.le
  rw [klInfGe_eq_ofReal_klDualSup hp hμm hm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (klDualSup_nonneg hp hm)).mp h

/-- Strict positivity of the Honda–Takemura dual supremum whenever `∫ x, x ∂p < m < 1`. -/
theorem klDualSup_pos_of_integral_lt {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1) :
    0 < klDualSup p m :=
  lt_of_lt_of_le (by have : 0 < m - ∫ x, x ∂p := sub_pos.mpr hμm; positivity)
    (two_mul_sq_sub_le_klDualSup hp hμm hm)

/-- **Interior `ε`-optimality for Honda–Takemura duality**: for `∫ x, x ∂p < m < 1` and any
`ε > 0`, there exists a strictly interior betting fraction `lam ∈ (0, 1 / (1 - m))` such that
`klDualSup p m - ε < klDualObj p m lam`. -/
theorem exists_mem_Ioo_klDualObj_gt {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {m ε : ℝ} (hμm : ∫ x, x ∂p < m) (hm : m < 1)
    (hε : 0 < ε) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)), klDualSup p m - ε < klDualObj p m lam := by
  have hpos := klDualSup_pos_of_integral_lt hp hμm hm
  set c := max 0 (klDualSup p m - ε)
  have hc_lt : c < klDualSup p m := max_lt hpos (by linarith)
  rw [klDualSup_def] at hc_lt
  obtain ⟨y, ⟨lam, hlam_mem, rfl⟩, hylt⟩ :=
    exists_lt_of_lt_csSup (nonempty_klDualObj_image p hm) hc_lt
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun h0 ↦ by
    subst h0
    simp only [klDualObj_zero] at hylt
    exact not_lt_of_ge (le_max_left 0 (klDualSup p m - ε)) hylt
  exact ⟨lam, ⟨hlam_pos, hlam_mem.2⟩, lt_of_le_of_lt (le_max_right _ _) hylt⟩

end PinskerAndOptimality

/-! ### Concrete non-vacuity and boundary witnesses -/

section ConcreteWitnesses

/-- The non-degenerate Bernoulli(1/4) probability measure `(3 / 4) δ_0 + (1 / 4) δ_1` on `ℝ`. -/
noncomputable def bernoulliQuarterMeasure : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1

/-- Definitional unfolding of `InformationTheory.bernoulliQuarterMeasure`. -/
theorem bernoulliQuarterMeasure_def :
    bernoulliQuarterMeasure =
      ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1 := by rfl

/-- `bernoulliQuarterMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_bernoulliQuarterMeasure :
    IsProbabilityMeasure bernoulliQuarterMeasure := by
  constructor
  rw [bernoulliQuarterMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

private lemma ae_mem_Icc_bernoulliQuarterMeasure :
    ∀ᵐ x ∂bernoulliQuarterMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bernoulliQuarterMeasure_def, ae_add_measure_iff]
  exact ⟨ae_smul_of_ae (by simp) _, ae_smul_of_ae (by simp) _⟩

private lemma integral_bernoulliQuarterMeasure :
    ∫ x, x ∂bernoulliQuarterMeasure = 1 / 4 := by
  rw [bernoulliQuarterMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (3 / 4) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 4) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  norm_num

/-- Positive non-vacuity witness: on `bernoulliQuarterMeasure` at `m = 1 / 2`, the right-sided
and equality-constrained information projections both equal
`ENNReal.ofReal (klDualSup bernoulliQuarterMeasure (1 / 2))`. -/
theorem klInfGe_bernoulliQuarter_half :
    klInfGe bernoulliQuarterMeasure (1 / 2) =
      ENNReal.ofReal (klDualSup bernoulliQuarterMeasure (1 / 2)) ∧
    klInfEq bernoulliQuarterMeasure (1 / 2) =
      ENNReal.ofReal (klDualSup bernoulliQuarterMeasure (1 / 2)) := by
  have hlt : ∫ x, x ∂bernoulliQuarterMeasure < 1 / 2 := by
    rw [integral_bernoulliQuarterMeasure]; norm_num
  exact ⟨klInfGe_eq_ofReal_klDualSup ae_mem_Icc_bernoulliQuarterMeasure hlt (by norm_num),
    klInfEq_eq_ofReal_klDualSup ae_mem_Icc_bernoulliQuarterMeasure hlt (by norm_num)⟩

/-- Strict positivity witness: `0 < klDualSup bernoulliQuarterMeasure (1 / 2)`. -/
theorem klDualSup_bernoulliQuarter_half_pos :
    0 < klDualSup bernoulliQuarterMeasure (1 / 2) := by
  have hlt : ∫ x, x ∂bernoulliQuarterMeasure < 1 / 2 := by
    rw [integral_bernoulliQuarterMeasure]; norm_num
  exact klDualSup_pos_of_integral_lt ae_mem_Icc_bernoulliQuarterMeasure hlt (by norm_num)

/-- Quantitative Pinsker witness on `bernoulliQuarterMeasure`:
`2 * (1 / 4) ^ 2 ≤ klDualSup bernoulliQuarterMeasure (1 / 2)`. -/
theorem two_mul_sq_le_klDualSup_bernoulliQuarter_half :
    2 * (1 / 4 : ℝ) ^ 2 ≤ klDualSup bernoulliQuarterMeasure (1 / 2) := by
  have hlt : ∫ x, x ∂bernoulliQuarterMeasure < 1 / 2 := by
    rw [integral_bernoulliQuarterMeasure]; norm_num
  have h := two_mul_sq_sub_le_klDualSup ae_mem_Icc_bernoulliQuarterMeasure hlt (by norm_num)
  rwa [integral_bernoulliQuarterMeasure, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at h

/-- Boundary/zero witness: at the mean `m = 1 / 4`, `klInfGe bernoulliQuarterMeasure (1 / 4) = 0`.
-/
theorem klInfGe_bernoulliQuarter_quarter :
    klInfGe bernoulliQuarterMeasure (1 / 4) = 0 :=
  klInfGe_eq_zero_of_le_integral ae_mem_Icc_bernoulliQuarterMeasure
    (by rw [integral_bernoulliQuarterMeasure])

end ConcreteWitnesses

end InformationTheory
