module

public import PaperLib.Optimization.MomentDuality.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Weak Compactness of Moment Ambiguity Sets and Primal Attainment

This module establishes coercivity-based tightness, weak compactness of moment ambiguity sets
over closed supports, weak lower and upper semicontinuity of integral functionals under tail
domination, and primal attainment of upper semicontinuous expectations:

1. **Coercivity and tightness (`Optimization.isCompact_sublevel_of_tendsto_cocompact`,
   `Optimization.isTightMeasureSet_of_integral_le`,
   `Optimization.isClosed_and_isCompact_setOf_integral_le_of_nonneg`)**: cocompact coercivity of a
   lower semicontinuous Lyapunov function yields compact sublevels, uniform integral bounds yield
   tightness, and sublevel sets of nonnegative lower semicontinuous moment functionals are weakly
   closed and weakly compact in `MeasureTheory.ProbabilityMeasure`.
2. **Tail domination and weak semicontinuity (`Optimization.integrable_of_tail_domination`,
   `Optimization.forall_setIntegral_gt_le_of_tail_domination`,
   `Optimization.lowerSemicontinuousOn_integral_of_tail`,
   `Optimization.upperSemicontinuousOn_integral_of_tail`)**: tail domination by a coercive moment
   function gives uniform tail integrability and weak lower/upper semicontinuity of Bochner
   integral functionals on weakly bounded sets of probability measures.
3. **Moment ambiguity compactness and primal attainment
   (`Optimization.isCompact_momentAmbiguitySet_probabilityMeasure`,
   `Optimization.exists_isMaxOn_integral_momentAmbiguitySet`,
   `Optimization.exists_isMaxOn_integral_momentAmbiguitySet_of_bound`)**: transferring measures
   supported on a closed set `S` to `ProbabilityMeasure ↥S` yields weak compactness of
   `Optimization.momentAmbiguitySet S g c` and attainment of the worst-case expectation.
4. **Unbounded-support witnesses (`Optimization.attainment_witness_sqrt_nonneg`,
   `Optimization.non_attainment_sharpness_witness_nonneg`)**: positive attainment for `Real.sqrt` on
   `[0, ∞)` and sharpness failure when strict tail domination `f(a)/a → 0` fails.

## Main declarations

- `Optimization.isCompact_sublevel_of_tendsto_cocompact`,
  `Optimization.isCompact_sublevel_on_of_tendsto_cocompact`,
  `Optimization.isCompact_sublevel_on_of_isClosed`,
  `Optimization.isTightMeasureSet_of_integral_le`,
  `Optimization.isClosed_and_isCompact_setOf_integral_le_of_nonneg`.
- `Optimization.integrable_of_tail_domination`,
  `Optimization.forall_setIntegral_gt_le_of_tail_domination`,
  `Optimization.lowerSemicontinuousOn_integral_of_tail_subset`,
  `Optimization.lowerSemicontinuousOn_integral_of_tail`,
  `Optimization.upperSemicontinuousOn_integral_of_tail_subset`,
  `Optimization.upperSemicontinuousOn_integral_of_tail`.
- `Optimization.map_subtypeVal_compl_eq_zero`,
  `Optimization.exists_map_subtypeVal_eq_of_compl_eq_zero`,
  `Optimization.mem_momentAmbiguitySet_map_subtypeVal_iff`,
  `Optimization.forall_lt_imp_abs_le_mul_of_tendsto_div`,
  `Optimization.forall_lt_imp_le_mul_of_tendsto_div`,
  `Optimization.isCompact_momentAmbiguitySet_probabilityMeasure`,
  `Optimization.exists_isMaxOn_integral_momentAmbiguitySet`,
  `Optimization.bddAbove_and_exists_integral_eq_sSup_momentAmbiguitySet`,
  `Optimization.integrable_of_abs_le_add_sum`,
  `Optimization.exists_isMaxOn_integral_momentAmbiguitySet_of_bound`.
- `Optimization.attainment_witness_sqrt_nonneg`,
  `Optimization.non_attainment_sharpness_witness_nonneg`.

## References

* Yiqi Tian, Bo Zeng, *A Primal Perspective on Distributionally Robust Optimization: An
  Investigation on Modeling and Solution Strategies*, arXiv:2608.04123 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Optimization

/-! ### 1. Coercivity, Compact Sublevels, and Tightness -/

section CoercivityAndTightness

/-- If `g₀ : Ω → ℝ` is lower semicontinuous and tends to `+∞` along `Filter.cocompact Ω`, then
every sublevel set `{x : Ω | g₀ x ≤ R}` is compact. -/
theorem isCompact_sublevel_of_tendsto_cocompact {Ω : Type*} [TopologicalSpace Ω]
    {g₀ : Ω → ℝ} (hg₀ : LowerSemicontinuous g₀)
    (htend : Tendsto g₀ (cocompact Ω) atTop) (R : ℝ) :
    IsCompact {x : Ω | g₀ x ≤ R} := by
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp (htend (Ioi_mem_atTop R))
  refine hK.of_isClosed_subset (hg₀.isClosed_preimage R) fun x hx ↦ ?_
  by_contra hxK
  exact (not_le_of_gt (hKc hxK)) hx

/-- If `g₀ : E → ℝ` is lower semicontinuous on `S` and `S.domRestrict g₀` tends to `+∞` along
`Filter.cocompact ↥S`, then `{x ∈ S | g₀ x ≤ R}` is compact for every `R : ℝ`. -/
theorem isCompact_sublevel_on_of_tendsto_cocompact {E : Type*} [TopologicalSpace E]
    {S : Set E} {g₀ : E → ℝ} (hg₀ : LowerSemicontinuousOn g₀ S)
    (htend : Tendsto (S.domRestrict g₀) (cocompact ↥S) atTop) (R : ℝ) :
    IsCompact {x ∈ S | g₀ x ≤ R} := by
  have hc : IsCompact {x : ↥S | S.domRestrict g₀ x ≤ R} :=
    isCompact_sublevel_of_tendsto_cocompact (lowerSemicontinuous_restrict_iff.mpr hg₀) htend R
  have himg : ((↑) : ↥S → E) '' {x : ↥S | S.domRestrict g₀ x ≤ R} = {x ∈ S | g₀ x ≤ R} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, domRestrict_apply, exists_and_right,
      exists_eq_right, exists_prop]
  rw [← himg]
  exact hc.image continuous_subtypeVal

/-- For a closed subset `S : Set E`, if `g₀ : E → ℝ` is lower semicontinuous on `S` and tends to
`+∞` along `Filter.cocompact E`, then `{x ∈ S | g₀ x ≤ R}` is compact for every `R : ℝ`. -/
theorem isCompact_sublevel_on_of_isClosed {E : Type*} [TopologicalSpace E]
    {S : Set E} (hS : IsClosed S) {g₀ : E → ℝ} (hg₀ : LowerSemicontinuousOn g₀ S)
    (htend : Tendsto g₀ (cocompact E) atTop) (R : ℝ) :
    IsCompact {x ∈ S | g₀ x ≤ R} :=
  isCompact_sublevel_on_of_tendsto_cocompact hg₀
    (htend.comp hS.isClosedEmbedding_subtypeVal.tendsto_cocompact) R

/-- A set of probability measures on a `T2Space` with `OpensMeasurableSpace` is tight if a
nonnegative function `g₀` with compact sublevels has uniformly bounded integral across `P`. -/
theorem isTightMeasureSet_of_integral_le {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Set (Measure Ω)} {g₀ : Ω → ℝ}
    {γ₀ : ℝ} (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hcomp : ∀ R : ℝ, IsCompact {x : Ω | g₀ x ≤ R})
    (hP : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ Integrable g₀ μ ∧ ∫ x, g₀ x ∂μ ≤ γ₀) :
    IsTightMeasureSet P := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let R : ℝ := max 1 (max γ₀ 0 / ε.toReal)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨{x : Ω | g₀ x ≤ R}, hcomp R, fun μ hμ ↦ ?_⟩
  obtain ⟨hprob, hg₀_int, hle⟩ := hP μ hμ
  have hmeas : MeasurableSet ({x : Ω | g₀ x ≤ R}ᶜ) := (hcomp R).isClosed.isOpen_compl.measurableSet
  have hmarkov : R * μ.real {x : Ω | g₀ x ≤ R}ᶜ ≤ ∫ x, g₀ x ∂μ := by
    have hind : ∫ x, ({x : Ω | g₀ x ≤ R}ᶜ).indicator (fun _ ↦ R) x ∂μ ≤ ∫ x, g₀ x ∂μ := by
      refine integral_mono (Integrable.indicator (integrable_const R) hmeas) hg₀_int fun x ↦ ?_
      by_cases hx : x ∈ {x : Ω | g₀ x ≤ R}ᶜ
      · rw [indicator_of_mem hx]; exact le_of_lt (not_le.mp hx)
      · rw [indicator_of_notMem hx]; exact hg₀_nonneg x
    simpa [integral_indicator hmeas, smul_eq_mul, mul_comm] using hind
  have hreal_le : μ.real {x : Ω | g₀ x ≤ R}ᶜ ≤ ε.toReal := by
    have hdiv : μ.real {x : Ω | g₀ x ≤ R}ᶜ ≤ γ₀ / R := (le_div_iff₀' hR_pos).mpr (hmarkov.trans hle)
    have h1 : γ₀ / R ≤ max γ₀ 0 / R := div_le_div_of_nonneg_right (le_max_left _ _) hR_pos.le
    have h2 : max γ₀ 0 / R ≤ ε.toReal :=
      (div_le_iff₀ hR_pos).mpr
        (((div_le_iff₀ hε_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _))
    exact hdiv.trans (h1.trans h2)
  rw [← ofReal_measureReal (μ := μ) (s := {x : Ω | g₀ x ≤ R}ᶜ), ← ENNReal.ofReal_toReal hε_top]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- On a metric Borel space, if `g₀ : Ω → ℝ` is lower semicontinuous, nonnegative, and has
compact sublevels `{x | g₀ x ≤ R}`, then `{ν : ProbabilityMeasure Ω | Integrable g₀ ν ∧
∫ x, g₀ x ∂ν ≤ γ₀}` is both weakly closed and weakly compact. -/
theorem isClosed_and_isCompact_setOf_integral_le_of_nonneg {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {g₀ : Ω → ℝ} (hg₀ : LowerSemicontinuous g₀)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x) (hcomp : ∀ R : ℝ, IsCompact {x : Ω | g₀ x ≤ R}) (γ₀ : ℝ) :
    IsClosed {ν : ProbabilityMeasure Ω |
      Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀} ∧
    IsCompact {ν : ProbabilityMeasure Ω |
      Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀} := by
  let S₀ : Set (ProbabilityMeasure Ω) :=
    {ν | Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀}
  change IsClosed S₀ ∧ IsCompact S₀
  rcases lt_or_ge γ₀ 0 with hγ | hγ
  · have hS₀_empty : S₀ = ∅ := by
      ext ν
      simp only [S₀, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun _ ↦ lt_of_lt_of_le hγ (integral_nonneg hg₀_nonneg)
    rw [hS₀_empty]
    exact ⟨isClosed_empty, isCompact_empty⟩
  · have hlsc_enn : LowerSemicontinuous fun x ↦ ENNReal.ofReal (g₀ x) :=
      ENNReal.continuous_ofReal.comp_lowerSemicontinuous hg₀ fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
    have hS₀_eq : S₀ = {ν : ProbabilityMeasure Ω |
        ∫⁻ x, ENNReal.ofReal (g₀ x) ∂(ν : Measure Ω) ≤ ENNReal.ofReal γ₀} := by
      ext ν
      simp only [S₀, mem_ofPred_eq]
      constructor
      · rintro ⟨hint, hle⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg₀_nonneg)]
        exact ENNReal.ofReal_le_ofReal hle
      · intro hle
        have hfin : HasFiniteIntegral g₀ (ν : Measure Ω) := by
          rw [HasFiniteIntegral]
          have heq : (fun x ↦ (‖g₀ x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (g₀ x) :=
            funext fun x ↦ Real.eNorm_of_nonneg (hg₀_nonneg x)
          rw [heq]
          exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
        have hint : Integrable g₀ (ν : Measure Ω) := ⟨hg₀.measurable.aestronglyMeasurable, hfin⟩
        refine ⟨hint, ?_⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg₀_nonneg)] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hγ).mp hle
    have hclosed : IsClosed S₀ := by
      rw [hS₀_eq]
      exact TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure hlsc_enn (ENNReal.ofReal γ₀)
    have htight : IsTightMeasureSet {((ν : ProbabilityMeasure Ω) : Measure Ω) | ν ∈ S₀} := by
      refine isTightMeasureSet_of_integral_le (γ₀ := γ₀) hg₀_nonneg hcomp ?_
      rintro _ ⟨ν, hν, rfl⟩
      exact ⟨inferInstance, hν.1, hν.2⟩
    exact ⟨hclosed,
      by rw [← hclosed.closure_eq]; exact isCompact_closure_of_isTightMeasureSet htight⟩

end CoercivityAndTightness

/-! ### 2. Tail Domination, Uniform Integrability, and Weak Semicontinuity -/

section TailDominationAndSemicontinuity

/-- If `h : Ω → ℝ` is measurable, bounded on every sublevel `{x | g₀ x ≤ R}`, and dominated by
`g₀ ≥ 0` on `{x | R₀ < g₀ x}`, then `Integrable g₀ μ` implies `Integrable h μ` for every finite
measure `μ`. -/
theorem integrable_of_tail_domination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g₀ h : Ω → ℝ} (hh : Measurable h)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x) (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → |h x| ≤ M)
    (htail : ∃ R₀ : ℝ, ∀ x, R₀ < g₀ x → |h x| ≤ g₀ x) (hg₀_int : Integrable g₀ μ) :
    Integrable h μ := by
  obtain ⟨R₀, hR₀⟩ := htail
  obtain ⟨M, hM⟩ := hbdd R₀
  refine Integrable.mono ((integrable_const (max M 0)).add hg₀_int) hh.aestronglyMeasurable ?_
  filter_upwards with x
  have hnonneg : 0 ≤ max M 0 + g₀ x := add_nonneg (le_max_right M 0) (hg₀_nonneg x)
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg hnonneg]
  rcases le_or_gt (g₀ x) R₀ with hx | hx
  · exact (hM x hx).trans ((le_max_left M 0).trans (le_add_of_nonneg_right (hg₀_nonneg x)))
  · exact (hR₀ x hx).trans (le_add_of_nonneg_left (le_max_right M 0))

/-- Under strict tail domination `h x ≤ η * g₀ x` for large `g₀ x` and sublevel boundedness of
`h`, the tail integrals `∫ x in {x | K < h x}, h x ∂μ` are uniformly bounded by `η * γ₀` across
all measures with `Integrable g₀ μ`, `Integrable h μ`, and `∫ x, g₀ x ∂μ ≤ γ₀`. -/
theorem forall_setIntegral_gt_le_of_tail_domination {Ω : Type*} [MeasurableSpace Ω]
    {g₀ h : Ω → ℝ} (hh_meas : Measurable h) (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → h x ≤ M)
    (htail : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ x, R < g₀ x → h x ≤ η * g₀ x)
    (γ₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : Measure Ω,
      Integrable g₀ μ → Integrable h μ → ∫ x, g₀ x ∂μ ≤ γ₀ →
      ∫ x in {x | K < h x}, h x ∂μ ≤ η * γ₀ := by
  obtain ⟨R, hR⟩ := htail η hη
  obtain ⟨M, hM⟩ := hbdd R
  refine ⟨max M 0, le_max_right M 0, fun μ hg₀_int hh_int hle ↦ ?_⟩
  have hmeas_set : MeasurableSet {x : Ω | max M 0 < h x} :=
    measurableSet_lt measurable_const hh_meas
  have hmono_on : ∫ x in {x | max M 0 < h x}, h x ∂μ ≤
      ∫ x in {x | max M 0 < h x}, η * g₀ x ∂μ := by
    refine setIntegral_mono_on hh_int.integrableOn (hg₀_int.const_mul η).integrableOn
      hmeas_set fun x hx ↦ ?_
    have hgt : R < g₀ x := by
      by_contra hleR
      exact absurd (hM x (not_lt.mp hleR)) (not_le_of_gt ((le_max_left M 0).trans_lt hx))
    exact hR x hgt
  have hset_le : ∫ x in {x | max M 0 < h x}, η * g₀ x ∂μ ≤ ∫ x, η * g₀ x ∂μ :=
    setIntegral_le_integral (hg₀_int.const_mul η)
      (ae_of_all _ fun x ↦ mul_nonneg hη.le (hg₀_nonneg x))
  calc ∫ x in {x | max M 0 < h x}, h x ∂μ
      ≤ ∫ x, η * g₀ x ∂μ := hmono_on.trans hset_le
    _ = η * ∫ x, g₀ x ∂μ := integral_const_mul η g₀
    _ ≤ η * γ₀ := mul_le_mul_of_nonneg_left hle hη.le

private lemma max_neg_zero_trunc_identity (y L : ℝ) (hL : 0 ≤ L) :
    max y (-L) + L = y + L + max (max (-y) 0 - L) 0 := by
  rcases le_or_gt (-L) y with hy | hy
  · rw [max_eq_left hy]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [max_eq_left (neg_nonneg.mpr hy0), max_eq_right (sub_nonpos.mpr (neg_le.mp hy)), add_zero]
    · rw [max_eq_right (neg_nonpos.mpr hy0.le), max_eq_right (sub_nonpos.mpr hL), add_zero]
  · rw [max_eq_right hy.le, max_eq_left (neg_nonneg.mpr (hy.le.trans (neg_nonpos.mpr hL))),
      max_eq_left (sub_nonneg.mpr (le_neg.mp hy.le))]
    ring

/-- Weak lower semicontinuity of `ν ↦ ∫ x, l x ∂ν` on any set `K₀` of probability measures with
uniformly bounded `∫ g₀ ∂ν ≤ γ₀`, when `l` is lower semicontinuous and `max (-l) 0` is bounded on
sublevels of `g₀` and tail-dominated by `g₀`. -/
theorem lowerSemicontinuousOn_integral_of_tail_subset {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {g₀ l : Ω → ℝ} (hl : LowerSemicontinuous l)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → max (-l x) 0 ≤ M)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ x, R < g₀ x → max (-l x) 0 ≤ η * g₀ x)
    {γ₀ : ℝ} {K₀ : Set (ProbabilityMeasure Ω)}
    (hK₀ : ∀ ν ∈ K₀, Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀)
    (hl_int : ∀ ν ∈ K₀, Integrable l (ν : Measure Ω)) :
    LowerSemicontinuousOn (fun ν : ProbabilityMeasure Ω ↦ ∫ x, l x ∂(ν : Measure Ω)) K₀ := by
  intro ν₀ hν₀ c hc
  dsimp only at hc ⊢
  let ε : ℝ := ∫ x, l x ∂(ν₀ : Measure Ω) - c
  have hε : 0 < ε := sub_pos.mpr hc
  have hγ₀_nonneg : 0 ≤ γ₀ := (integral_nonneg hg₀_nonneg).trans (hK₀ ν₀ hν₀).2
  let η : ℝ := ε / (2 * (γ₀ + 1))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  have hηγ₀ : η * γ₀ < ε / 2 := by
    have hlt : γ₀ / (γ₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one γ₀)
    calc η * γ₀ = (ε / 2) * (γ₀ / (γ₀ + 1)) := by dsimp [η]; field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε)
      _ = ε / 2 := mul_one _
  have hneg_meas : Measurable fun x ↦ max (-l x) 0 := hl.measurable.neg.sup measurable_const
  obtain ⟨L, hL_nonneg, hL_tail⟩ := forall_setIntegral_gt_le_of_tail_domination hneg_meas
    hg₀_nonneg hbdd htail γ₀ hη_pos
  have htrunc_nn (x : Ω) : 0 ≤ max (l x) (-L) + L := neg_le_iff_add_nonneg.mp (le_max_right _ _)
  have hint_trunc (ν : ProbabilityMeasure Ω) (hν : ν ∈ K₀) :
      Integrable (fun x ↦ max (l x) (-L) + L) (ν : Measure Ω) := by
    have hb : Integrable (fun x ↦ max (l x) (-L)) (ν : Measure Ω) := by
      refine Integrable.mono ((hl_int ν hν).abs.add (integrable_const L))
        (hl.measurable.sup measurable_const).aestronglyMeasurable ?_
      filter_upwards with x
      have h1 : |max (l x) (-L)| ≤ max |l x| L := abs_le.mpr
        ⟨le_max_of_le_right (neg_le_neg (le_max_right _ _)),
          max_le ((le_abs_self _).trans (le_max_left _ _))
            ((neg_le_self hL_nonneg).trans (le_max_right _ _))⟩
      have h2 : max |l x| L ≤ |l x| + L :=
        max_le (le_add_of_nonneg_right hL_nonneg) (le_add_of_nonneg_left (abs_nonneg _))
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) hL_nonneg)]
      exact h1.trans h2
    exact hb.add (integrable_const L)
  have heventually_trunc : ∀ᶠ ν : ProbabilityMeasure Ω in 𝓝 ν₀,
      c + ε / 2 + L < ∫ x, (max (l x) (-L) + L) ∂(ν : Measure Ω) ∨ ν ∉ K₀ := by
    rcases lt_or_ge (c + ε / 2 + L) 0 with hneg | hnonneg
    · exact Filter.Eventually.of_forall fun ν ↦ Or.inl (hneg.trans_le (integral_nonneg htrunc_nn))
    · have hlsc_trunc : LowerSemicontinuous fun x ↦ ENNReal.ofReal (max (l x) (-L) + L) := by
        have hcont : Continuous fun y : ℝ ↦ ENNReal.ofReal (max y (-L) + L) :=
          ENNReal.continuous_ofReal.comp ((continuous_id.sup continuous_const).add continuous_const)
        exact hcont.comp_lowerSemicontinuous hl fun _ _ hy ↦
          ENNReal.ofReal_le_ofReal (by gcongr)
      have hlt_int : c + ε / 2 + L < ∫ x, (max (l x) (-L) + L) ∂(ν₀ : Measure Ω) := by
        calc c + ε / 2 + L < ∫ x, l x ∂(ν₀ : Measure Ω) + L := by dsimp [ε]; linarith
          _ = ∫ x, (l x + L) ∂(ν₀ : Measure Ω) := by
            rw [integral_add (hl_int ν₀ hν₀) (integrable_const L), integral_const, smul_eq_mul,
              probReal_univ, one_mul]
          _ ≤ ∫ x, (max (l x) (-L) + L) ∂(ν₀ : Measure Ω) :=
            integral_mono ((hl_int ν₀ hν₀).add (integrable_const L)) (hint_trunc ν₀ hν₀)
              fun x ↦ by gcongr; exact le_max_left _ _
      have hlt₀ : ENNReal.ofReal (c + ε / 2 + L) <
          ∫⁻ x, ENNReal.ofReal (max (l x) (-L) + L) ∂(ν₀ : Measure Ω) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_trunc ν₀ hν₀) (ae_of_all _ htrunc_nn)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnonneg hlt_int)).mpr hlt_int
      have hnhds := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hlsc_trunc) ν₀
        (ENNReal.ofReal (c + ε / 2 + L)) hlt₀
      filter_upwards [hnhds] with ν hν
      by_cases hνK : ν ∈ K₀
      · refine Or.inl ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_trunc ν hνK) (ae_of_all _ htrunc_nn)] at hν
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hν
      · exact Or.inr hνK
  filter_upwards [nhdsWithin_le_nhds heventually_trunc, self_mem_nhdsWithin] with ν hν_or hνK
  rcases hν_or with hν_lt | hnot
  · have hneg_int : Integrable (fun x ↦ max (-l x) 0) (ν : Measure Ω) :=
      (hl_int ν hνK).neg.sup (integrable_const 0)
    have hex_int : Integrable (fun x ↦ max (max (-l x) 0 - L) 0) (ν : Measure Ω) :=
      (hneg_int.sub (integrable_const L)).sup (integrable_const 0)
    have hadd_int : Integrable (fun x ↦ l x + L) (ν : Measure Ω) :=
      (hl_int ν hνK).add (integrable_const L)
    have hsplit : ∫ x, (max (l x) (-L) + L) ∂(ν : Measure Ω) =
        ∫ x, l x ∂(ν : Measure Ω) + L + ∫ x, max (max (-l x) 0 - L) 0 ∂(ν : Measure Ω) := by
      have hid : (fun x ↦ max (l x) (-L) + L) =
          fun x ↦ (l x + L) + max (max (-l x) 0 - L) 0 :=
        funext fun x ↦ max_neg_zero_trunc_identity (l x) L hL_nonneg
      rw [hid, integral_add hadd_int hex_int,
        integral_add (hl_int ν hνK) (integrable_const L), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    have htail_bound : ∫ x, max (max (-l x) 0 - L) 0 ∂(ν : Measure Ω) ≤ η * γ₀ := by
      have hset : ∫ x, max (max (-l x) 0 - L) 0 ∂(ν : Measure Ω) =
          ∫ x in {x | L < max (-l x) 0}, max (max (-l x) 0 - L) 0 ∂(ν : Measure Ω) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          max_eq_right (sub_nonpos.mpr (not_lt.mp hx))).symm
      have hle_set : ∫ x in {x | L < max (-l x) 0}, max (max (-l x) 0 - L) 0 ∂(ν : Measure Ω) ≤
          ∫ x in {x | L < max (-l x) 0}, max (-l x) 0 ∂(ν : Measure Ω) :=
        setIntegral_mono_on hex_int.integrableOn hneg_int.integrableOn
          (measurableSet_lt measurable_const hneg_meas) fun x _ ↦
          max_le (sub_le_self _ hL_nonneg) (le_max_right _ _)
      exact (hset.trans_le hle_set).trans
        (hL_tail (ν : Measure Ω) (hK₀ ν hνK).1 hneg_int (hK₀ ν hνK).2)
    linarith [hsplit, htail_bound, hηγ₀]
  · exact absurd hνK hnot

/-- Specialization of `Optimization.lowerSemicontinuousOn_integral_of_tail_subset` to the weakly
compact moment sublevel set `S₀ = {ν : ProbabilityMeasure Ω | Integrable g₀ ν ∧ ∫ x, g₀ x ∂ν ≤ γ₀}`.
-/
theorem lowerSemicontinuousOn_integral_of_tail {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {g₀ l : Ω → ℝ} (hl : LowerSemicontinuous l)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → max (-l x) 0 ≤ M)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ x, R < g₀ x → max (-l x) 0 ≤ η * g₀ x)
    (γ₀ : ℝ)
    (hl_int : ∀ ν ∈ {ν : ProbabilityMeasure Ω |
      Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀},
      Integrable l (ν : Measure Ω)) :
    LowerSemicontinuousOn (fun ν : ProbabilityMeasure Ω ↦ ∫ x, l x ∂(ν : Measure Ω))
      {ν : ProbabilityMeasure Ω |
        Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀} :=
  lowerSemicontinuousOn_integral_of_tail_subset hl hg₀_nonneg hbdd htail (fun _ h ↦ h) hl_int

/-- Weak upper semicontinuity of `ν ↦ ∫ x, u x ∂ν` on any set `K₀` of probability measures with
uniformly bounded `∫ g₀ ∂ν ≤ γ₀`, when `u` is upper semicontinuous and `max (u ·) 0` is bounded on
sublevels of `g₀` and tail-dominated by `g₀`. -/
theorem upperSemicontinuousOn_integral_of_tail_subset {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {g₀ u : Ω → ℝ} (hu : UpperSemicontinuous u)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → max (u x) 0 ≤ M)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ x, R < g₀ x → max (u x) 0 ≤ η * g₀ x)
    {γ₀ : ℝ} {K₀ : Set (ProbabilityMeasure Ω)}
    (hK₀ : ∀ ν ∈ K₀, Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀)
    (hu_int : ∀ ν ∈ K₀, Integrable u (ν : Measure Ω)) :
    UpperSemicontinuousOn (fun ν : ProbabilityMeasure Ω ↦ ∫ x, u x ∂(ν : Measure Ω)) K₀ := by
  have hbdd' : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → max (-((-u) x)) 0 ≤ M := by
    simpa [neg_neg] using hbdd
  have htail' : ∀ η > 0, ∃ R : ℝ, ∀ x, R < g₀ x → max (-((-u) x)) 0 ≤ η * g₀ x := by
    simpa [neg_neg] using htail
  have hlsc := lowerSemicontinuousOn_integral_of_tail_subset hu.neg hg₀_nonneg hbdd' htail' hK₀
    fun ν hν ↦ (hu_int ν hν).neg
  have heq : (fun ν : ProbabilityMeasure Ω ↦ ∫ x, (-u) x ∂(ν : Measure Ω)) =
      -(fun ν : ProbabilityMeasure Ω ↦ ∫ x, u x ∂(ν : Measure Ω)) :=
    funext fun _ ↦ integral_neg u
  rw [heq, lowerSemicontinuousOn_neg_iff] at hlsc
  exact hlsc

/-- Dual specialization of `Optimization.upperSemicontinuousOn_integral_of_tail_subset` to the
weakly compact moment sublevel set `S₀ = {ν : ProbabilityMeasure Ω | Integrable g₀ ν ∧
∫ x, g₀ x ∂ν ≤ γ₀}`. -/
theorem upperSemicontinuousOn_integral_of_tail {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {g₀ u : Ω → ℝ} (hu : UpperSemicontinuous u)
    (hg₀_nonneg : ∀ x, 0 ≤ g₀ x)
    (hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, g₀ x ≤ R → max (u x) 0 ≤ M)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ x, R < g₀ x → max (u x) 0 ≤ η * g₀ x)
    (γ₀ : ℝ)
    (hu_int : ∀ ν ∈ {ν : ProbabilityMeasure Ω |
      Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀},
      Integrable u (ν : Measure Ω)) :
    UpperSemicontinuousOn (fun ν : ProbabilityMeasure Ω ↦ ∫ x, u x ∂(ν : Measure Ω))
      {ν : ProbabilityMeasure Ω |
        Integrable g₀ (ν : Measure Ω) ∧ ∫ x, g₀ x ∂(ν : Measure Ω) ≤ γ₀} :=
  upperSemicontinuousOn_integral_of_tail_subset hu hg₀_nonneg hbdd htail (fun _ h ↦ h) hu_int

end TailDominationAndSemicontinuity

/-! ### 3. Closed-Support Bridge, Moment Ambiguity Compactness, and Primal Attainment -/

section MomentAmbiguityCompactness

/-- Pushing forward a probability measure `ρ : ProbabilityMeasure ↥S` along `Subtype.val` yields
a measure assigning zero mass to `Sᶜ` and transfers integrability and integrals to
`S.domRestrict`. -/
theorem map_subtypeVal_compl_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} (hS : IsClosed S) (ρ : ProbabilityMeasure ↥S) :
    ((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) Sᶜ = 0 ∧
      ∀ φ : E → ℝ,
        (Integrable φ ((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) ↔
          Integrable (S.domRestrict φ) (ρ : Measure ↥S)) ∧
        ∫ a, φ a ∂((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) =
          ∫ a : ↥S, S.domRestrict φ a ∂(ρ : Measure ↥S) := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → E) :=
    hS.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine ⟨?_, fun φ ↦ ⟨?_, ?_⟩⟩
  · rw [ProbabilityMeasure.toMeasure_map, hemb.map_apply]; simp
  · rw [ProbabilityMeasure.toMeasure_map, hemb.integrable_map_iff]; rfl
  · rw [ProbabilityMeasure.toMeasure_map, hemb.integral_map]; rfl

/-- Pulling back a probability measure `μ` on `E` with `μ Sᶜ = 0` along `Subtype.val` yields a
`ProbabilityMeasure ↥S` whose pushforward recovers `μ` and preserves integrability and integrals.
-/
theorem exists_map_subtypeVal_eq_of_compl_eq_zero {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S)
    {μ : Measure E} [IsProbabilityMeasure μ] (hsupp : μ Sᶜ = 0) :
    ∃ ρ : ProbabilityMeasure ↥S,
      ((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) = μ ∧
      ∀ φ : E → ℝ,
        (Integrable φ μ ↔ Integrable (S.domRestrict φ) (ρ : Measure ↥S)) ∧
        ∫ a, φ a ∂μ = ∫ a : ↥S, S.domRestrict φ a ∂(ρ : Measure ↥S) := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → E) :=
    hS.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hae : ∀ᵐ a ∂μ, a ∈ range (Subtype.val : ↥S → E) := by
    rw [Subtype.range_val]
    exact ae_iff.mpr hsupp
  let ρ : ProbabilityMeasure ↥S := ⟨μ.comap Subtype.val, hemb.isProbabilityMeasure_comap hae⟩
  have hmap : ((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) = μ := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk, hemb.map_comap,
      Subtype.range_val]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  refine ⟨ρ, hmap, fun φ ↦ ?_⟩
  have htr := (map_subtypeVal_compl_eq_zero hS ρ).2 φ
  rwa [hmap] at htr

/-- Characterization of `(ρ.map Subtype.val : Measure E) ∈ momentAmbiguitySet S g c` on `↥S`. -/
theorem mem_momentAmbiguitySet_map_subtypeVal_iff {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} (ρ : ProbabilityMeasure ↥S) :
    ((ρ.map Subtype.val : ProbabilityMeasure E) : Measure E) ∈ momentAmbiguitySet S g c ↔
      (∀ t, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S)) ∧
        ∀ t, ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t := by
  obtain ⟨hsupp, htr⟩ := map_subtypeVal_compl_eq_zero hS ρ
  rw [mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨_, _, hint, hle⟩ ↦ ⟨fun t ↦ (htr (g t)).1.mp (hint t), fun t ↦ ?_⟩,
    fun ⟨hint, hle⟩ ↦ ⟨inferInstance, hsupp, fun t ↦ (htr (g t)).1.mpr (hint t), fun t ↦ ?_⟩⟩
  · rw [← (htr (g t)).2]; exact hle t
  · rw [(htr (g t)).2]; exact hle t

/-- Convenience lemma: if `h a / g₀ a` tends to `0` as `g₀ a → +∞` on `↥S`, then for every
`η > 0` there is `R` such that `R < g₀ a → |h a| ≤ η * g₀ a` on `S`. -/
theorem forall_lt_imp_abs_le_mul_of_tendsto_div {E : Type*} {S : Set E} {g₀ h : E → ℝ}
    (htend : Tendsto (fun a : ↥S ↦ h a / g₀ a)
      (comap (fun a : ↥S ↦ g₀ a) atTop) (𝓝 0)) :
    ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g₀ a → |h a| ≤ η * g₀ a := by
  intro η hη
  have htend_abs : Tendsto (fun a : ↥S ↦ |h a / g₀ a|)
      (comap (fun a : ↥S ↦ g₀ a) atTop) (𝓝 0) := by
    simpa using htend.abs
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp (htend_abs (Iio_mem_nhds hη))
  obtain ⟨R₀, hR₀⟩ := mem_atTop_sets.mp hU
  refine ⟨max R₀ 0, fun a ha hgt ↦ ?_⟩
  have hg₀_pos : 0 < g₀ a := lt_of_le_of_lt (le_max_right R₀ 0) hgt
  have hmem : (⟨a, ha⟩ : ↥S) ∈ (fun x : ↥S ↦ g₀ x) ⁻¹' U :=
    hR₀ _ ((le_max_left R₀ 0).trans hgt.le)
  have hdiv : |h a / g₀ a| < η := hsub hmem
  rw [abs_div, abs_of_pos hg₀_pos, div_lt_iff₀ hg₀_pos] at hdiv
  exact hdiv.le

/-- Convenience lemma: if `h a / g₀ a → 0` as `g₀ a → +∞` on `↥S`, then for every `η > 0` there
is `R` such that `R < g₀ a → h a ≤ η * g₀ a` on `S`. -/
theorem forall_lt_imp_le_mul_of_tendsto_div {E : Type*} {S : Set E} {g₀ h : E → ℝ}
    (htend : Tendsto (fun a : ↥S ↦ h a / g₀ a)
      (comap (fun a : ↥S ↦ g₀ a) atTop) (𝓝 0)) :
    ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g₀ a → h a ≤ η * g₀ a := fun η hη ↦ by
  obtain ⟨R, hR⟩ := forall_lt_imp_abs_le_mul_of_tendsto_div htend η hη
  exact ⟨R, fun a ha hgt ↦ (le_abs_self (h a)).trans (hR a ha hgt)⟩

private lemma isCompact_subtype_sublevel_of_isCompact {E : Type*} [TopologicalSpace E]
    {S : Set E} {g₀ : E → ℝ} (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g₀ a ≤ R}) (R : ℝ) :
    IsCompact {a : ↥S | S.domRestrict g₀ a ≤ R} := by
  rw [Subtype.isCompact_iff]
  have himg : ((↑) : ↥S → E) '' {a : ↥S | S.domRestrict g₀ a ≤ R} = {a ∈ S | g₀ a ≤ R} := by
    ext a
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, domRestrict_apply, exists_and_right,
      exists_eq_right, exists_prop]
  rw [himg]
  exact hcomp R

private lemma bddAbove_on_sublevel_of_upperSemicontinuous {X : Type*} [TopologicalSpace X]
    {g₀ φ : X → ℝ} (hφ : UpperSemicontinuous φ)
    (hcomp : ∀ R : ℝ, IsCompact {a : X | g₀ a ≤ R}) (R : ℝ) :
    ∃ M : ℝ, ∀ a : X, g₀ a ≤ R → φ a ≤ M := by
  rcases ({a : X | g₀ a ≤ R}).eq_empty_or_nonempty with hEmpty | _
  · refine ⟨0, fun a ha ↦ ?_⟩
    have hmem : a ∈ (∅ : Set X) := hEmpty ▸ ha
    exact False.elim hmem
  · obtain ⟨M, hM⟩ := (hφ.upperSemicontinuousOn _).bddAbove_of_isCompact (hcomp R)
    exact ⟨M, fun a ha ↦ hM ⟨a, ha, rfl⟩⟩

private lemma isCompact_momentAmbiguitySet_subtype {E ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E}
    {g : ι → E → ℝ} {c : ι → ℝ} (t₀ : ι) (hg_cont : ∀ t, ContinuousOn (g t) S)
    (hg₀_nonneg : ∀ a ∈ S, 0 ≤ g t₀ a)
    (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g t₀ a ≤ R})
    (htail : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → |g t a| ≤ η * g t₀ a) :
    IsCompact {ρ : ProbabilityMeasure ↥S |
      (∀ t, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S)) ∧
        ∀ t, ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t} := by
  let g₀ : ↥S → ℝ := S.domRestrict (g t₀)
  have hg₀_cont : Continuous g₀ := continuousOn_iff_continuous_domRestrict.mp (hg_cont t₀)
  have hg₀_nn : ∀ a : ↥S, 0 ≤ g₀ a := fun a ↦ hg₀_nonneg a.val a.property
  have hcomp_sub : ∀ R : ℝ, IsCompact {a : ↥S | g₀ a ≤ R} :=
    isCompact_subtype_sublevel_of_isCompact hcomp
  let T₀ : Set (ProbabilityMeasure ↥S) :=
    {ρ | Integrable g₀ (ρ : Measure ↥S) ∧ ∫ a : ↥S, g₀ a ∂(ρ : Measure ↥S) ≤ c t₀}
  obtain ⟨hT₀_closed, hT₀_compact⟩ := isClosed_and_isCompact_setOf_integral_le_of_nonneg
    hg₀_cont.lowerSemicontinuous hg₀_nn hcomp_sub (c t₀)
  let C : ι → Set (ProbabilityMeasure ↥S) := fun t ↦
    {ρ | Integrable (S.domRestrict (g t)) (ρ : Measure ↥S) ∧
      ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t}
  have hC_closed (t : ι) : IsClosed (T₀ ∩ C t) := by
    by_cases ht : t = t₀
    · subst ht; simpa [T₀, C, g₀] using hT₀_closed
    · have hgt_cont : Continuous (S.domRestrict (g t)) :=
        continuousOn_iff_continuous_domRestrict.mp (hg_cont t)
      have hbdd_abs : ∀ R : ℝ, ∃ M : ℝ, ∀ a : ↥S, g₀ a ≤ R → |S.domRestrict (g t) a| ≤ M :=
        bddAbove_on_sublevel_of_upperSemicontinuous hgt_cont.abs.upperSemicontinuous hcomp_sub
      have htail_abs : ∀ η > 0, ∃ R : ℝ, ∀ a : ↥S, R < g₀ a →
          |S.domRestrict (g t) a| ≤ η * g₀ a :=
        fun η hη ↦ let ⟨R, hR⟩ := htail t ht η hη; ⟨R, fun a ha ↦ hR a.val a.property ha⟩
      have htail_one : ∃ R₀ : ℝ, ∀ a : ↥S, R₀ < g₀ a → |S.domRestrict (g t) a| ≤ g₀ a := by
        obtain ⟨R₀, hR₀⟩ := htail_abs 1 zero_lt_one
        exact ⟨R₀, fun a ha ↦ by simpa using hR₀ a ha⟩
      have hgt_int : ∀ ρ ∈ T₀, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S) := fun ρ hρ ↦
        integrable_of_tail_domination hgt_cont.measurable hg₀_nn hbdd_abs htail_one hρ.1
      have heq_inter : T₀ ∩ C t =
          T₀ ∩ {ρ : ProbabilityMeasure ↥S |
            ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t} := by
        ext ρ
        simp only [mem_inter_iff, mem_ofPred_eq, C]
        exact ⟨fun ⟨hρ0, _, hle⟩ ↦ ⟨hρ0, hle⟩, fun ⟨hρ0, hle⟩ ↦ ⟨hρ0, hgt_int ρ hρ0, hle⟩⟩
      have hbdd_neg : ∀ R : ℝ, ∃ M : ℝ, ∀ a : ↥S, g₀ a ≤ R →
          max (-S.domRestrict (g t) a) 0 ≤ M := fun R ↦ by
        obtain ⟨M, hM⟩ := hbdd_abs R
        exact ⟨max M 0, fun a ha ↦
          max_le (((neg_le_abs _).trans (hM a ha)).trans (le_max_left M 0)) (le_max_right _ _)⟩
      have htail_neg : ∀ η > 0, ∃ R : ℝ, ∀ a : ↥S, R < g₀ a →
          max (-S.domRestrict (g t) a) 0 ≤ η * g₀ a := fun η hη ↦ by
        obtain ⟨R, hR⟩ := htail_abs η hη
        exact ⟨R, fun a ha ↦
          max_le ((neg_le_abs _).trans (hR a ha)) (mul_nonneg hη.le (hg₀_nn a))⟩
      have hlsc_gt : LowerSemicontinuousOn
          (fun ρ : ProbabilityMeasure ↥S ↦ ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S))
          T₀ :=
        lowerSemicontinuousOn_integral_of_tail_subset hgt_cont.lowerSemicontinuous hg₀_nn
          hbdd_neg htail_neg (fun _ h ↦ h) hgt_int
      obtain ⟨V, hV_closed, hV_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc_gt (c t)
      have heq_set : T₀ ∩ {ρ : ProbabilityMeasure ↥S |
          ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t} = T₀ ∩ V := hV_eq
      rw [heq_inter, heq_set]
      exact hT₀_closed.inter hV_closed
  have hT_eq : {ρ : ProbabilityMeasure ↥S |
      (∀ t, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S)) ∧
        ∀ t, ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t} =
      ⋂ t : ι, (T₀ ∩ C t) := by
    ext ρ
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, C, T₀, g₀]
    exact ⟨fun ⟨hint, hle⟩ t ↦ ⟨⟨hint t₀, hle t₀⟩, hint t, hle t⟩,
      fun h ↦ ⟨fun t ↦ (h t).2.1, fun t ↦ (h t).2.2⟩⟩
  rw [hT_eq]
  exact hT₀_compact.of_isClosed_subset (isClosed_iInter hC_closed)
    (iInter_subset_of_subset t₀ inter_subset_left)

/-- **Weak compactness of moment ambiguity sets on closed supports**: under continuity of all
moment functions `g t` on closed `S`, nonnegativity and compact sublevels of a coercive reference
moment `g t₀`, and strict tail domination `|g t a| / g t₀ a → 0` for `t ≠ t₀`, the moment
ambiguity set is weakly compact in `ProbabilityMeasure E`. -/
theorem isCompact_momentAmbiguitySet_probabilityMeasure {E ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} (t₀ : ι) (hg_cont : ∀ t, ContinuousOn (g t) S)
    (hg₀_nonneg : ∀ a ∈ S, 0 ≤ g t₀ a)
    (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g t₀ a ≤ R})
    (htail : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → |g t a| ≤ η * g t₀ a) :
    IsCompact {ν : ProbabilityMeasure E | (ν : Measure E) ∈ momentAmbiguitySet S g c} := by
  let T : Set (ProbabilityMeasure ↥S) :=
    {ρ | (∀ t, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S)) ∧
      ∀ t, ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t}
  have hT_compact : IsCompact T :=
    isCompact_momentAmbiguitySet_subtype t₀ hg_cont hg₀_nonneg hcomp htail
  have himg_eq : (fun ρ : ProbabilityMeasure ↥S ↦ ρ.map Subtype.val) '' T =
      {ν : ProbabilityMeasure E | (ν : Measure E) ∈ momentAmbiguitySet S g c} := by
    ext ν
    simp only [mem_image, mem_ofPred_eq, T]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact (mem_momentAmbiguitySet_map_subtypeVal_iff hS ρ).mpr hρ
    · intro hν
      have hsupp : (ν : Measure E) Sᶜ = 0 := (mem_momentAmbiguitySet_iff.mp hν).2.1
      obtain ⟨ρ, hmap, _⟩ := exists_map_subtypeVal_eq_of_compl_eq_zero hS hsupp
      refine ⟨ρ, (mem_momentAmbiguitySet_map_subtypeVal_iff hS ρ).mp (hmap ▸ hν),
        ProbabilityMeasure.toMeasure_injective hmap⟩
  rw [← himg_eq]
  exact hT_compact.image (ProbabilityMeasure.continuous_map continuous_subtypeVal)

/-- **Primal attainment for moment optimization**: if `momentAmbiguitySet S g c` is nonempty,
coercively compact via `g t₀`, and `f` is upper semicontinuous on closed `S`, integrable against
every feasible measure, and strictly tail-dominated from above (`max (f a) 0 ≤ η * g t₀ a`), then
`μ ↦ ∫ a, f a ∂μ` attains its maximum on `momentAmbiguitySet S g c`. -/
theorem exists_isMaxOn_integral_momentAmbiguitySet {E ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} (t₀ : ι) (hg_cont : ∀ t, ContinuousOn (g t) S)
    (hg₀_nonneg : ∀ a ∈ S, 0 ≤ g t₀ a)
    (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g t₀ a ≤ R})
    (htail_g : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → |g t a| ≤ η * g t₀ a)
    (hne : (momentAmbiguitySet S g c).Nonempty) {f : E → ℝ}
    (hf_usc : UpperSemicontinuousOn f S)
    (hf_int : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ)
    (htail_f : ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → max (f a) 0 ≤ η * g t₀ a) :
    ∃ μStar ∈ momentAmbiguitySet S g c,
      ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ ∫ a, f a ∂μStar := by
  let T : Set (ProbabilityMeasure ↥S) :=
    {ρ | (∀ t, Integrable (S.domRestrict (g t)) (ρ : Measure ↥S)) ∧
      ∀ t, ∫ a : ↥S, S.domRestrict (g t) a ∂(ρ : Measure ↥S) ≤ c t}
  have hT_compact : IsCompact T :=
    isCompact_momentAmbiguitySet_subtype t₀ hg_cont hg₀_nonneg hcomp htail_g
  obtain ⟨μ₀, hμ₀⟩ := hne
  have : IsProbabilityMeasure μ₀ := (mem_momentAmbiguitySet_iff.mp hμ₀).1
  obtain ⟨ρ₀, hρ₀_map, _⟩ :=
    exists_map_subtypeVal_eq_of_compl_eq_zero hS (mem_momentAmbiguitySet_iff.mp hμ₀).2.1
  have hT_ne : T.Nonempty :=
    ⟨ρ₀, (mem_momentAmbiguitySet_map_subtypeVal_iff hS ρ₀).mp (hρ₀_map ▸ hμ₀)⟩
  let g₀ : ↥S → ℝ := S.domRestrict (g t₀)
  have hf_sub_usc : UpperSemicontinuous (S.domRestrict f) :=
    upperSemicontinuous_restrict_iff.mpr hf_usc
  have hcomp_sub : ∀ R : ℝ, IsCompact {a : ↥S | g₀ a ≤ R} :=
    isCompact_subtype_sublevel_of_isCompact hcomp
  have hbdd_f : ∀ R : ℝ, ∃ M : ℝ, ∀ a : ↥S, g₀ a ≤ R → max (S.domRestrict f a) 0 ≤ M := by
    intro R
    obtain ⟨M, hM⟩ := bddAbove_on_sublevel_of_upperSemicontinuous hf_sub_usc hcomp_sub R
    exact ⟨max M 0, fun a ha ↦ max_le ((hM a ha).trans (le_max_left M 0)) (le_max_right M 0)⟩
  have htail_f_sub : ∀ η > 0, ∃ R : ℝ, ∀ a : ↥S, R < g₀ a →
      max (S.domRestrict f a) 0 ≤ η * g₀ a :=
    fun η hη ↦ let ⟨R, hR⟩ := htail_f η hη; ⟨R, fun a ha ↦ hR a.val a.property ha⟩
  have hf_sub_int : ∀ ρ ∈ T, Integrable (S.domRestrict f) (ρ : Measure ↥S) := fun ρ hρ ↦
    ((map_subtypeVal_compl_eq_zero hS ρ).2 f).1.mp
      (hf_int _ ((mem_momentAmbiguitySet_map_subtypeVal_iff hS ρ).mpr hρ))
  have husc_int : UpperSemicontinuousOn
      (fun ρ : ProbabilityMeasure ↥S ↦ ∫ a : ↥S, S.domRestrict f a ∂(ρ : Measure ↥S)) T :=
    upperSemicontinuousOn_integral_of_tail_subset hf_sub_usc (fun a ↦ hg₀_nonneg a.val a.property)
      hbdd_f htail_f_sub (fun ρ hρ ↦ ⟨hρ.1 t₀, hρ.2 t₀⟩) hf_sub_int
  obtain ⟨ρStar, hρStar_mem, hρStar_max⟩ := husc_int.exists_isMaxOn hT_ne hT_compact
  refine ⟨((ρStar.map Subtype.val : ProbabilityMeasure E) : Measure E),
    (mem_momentAmbiguitySet_map_subtypeVal_iff hS ρStar).mpr hρStar_mem, fun μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := (mem_momentAmbiguitySet_iff.mp hμ).1
  obtain ⟨ρ, hρ_map, hρ_tr⟩ :=
    exists_map_subtypeVal_eq_of_compl_eq_zero hS (mem_momentAmbiguitySet_iff.mp hμ).2.1
  rw [(hρ_tr f).2, ((map_subtypeVal_compl_eq_zero hS ρStar).2 f).2]
  exact hρStar_max ((mem_momentAmbiguitySet_map_subtypeVal_iff hS ρ).mp (hρ_map ▸ hμ))

/-- Under the hypotheses of `Optimization.exists_isMaxOn_integral_momentAmbiguitySet`, the set
of primal objective values over `momentAmbiguitySet S g c` is bounded above and its supremum is
attained by some `μStar ∈ momentAmbiguitySet S g c`. -/
theorem bddAbove_and_exists_integral_eq_sSup_momentAmbiguitySet {E ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} (t₀ : ι) (hg_cont : ∀ t, ContinuousOn (g t) S)
    (hg₀_nonneg : ∀ a ∈ S, 0 ≤ g t₀ a)
    (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g t₀ a ≤ R})
    (htail_g : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → |g t a| ≤ η * g t₀ a)
    (hne : (momentAmbiguitySet S g c).Nonempty) {f : E → ℝ}
    (hf_usc : UpperSemicontinuousOn f S)
    (hf_int : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ)
    (htail_f : ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → max (f a) 0 ≤ η * g t₀ a) :
    BddAbove ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) ∧
      ∃ μStar ∈ momentAmbiguitySet S g c,
        sSup ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) = ∫ a, f a ∂μStar := by
  obtain ⟨μStar, hμStar, hmax⟩ := exists_isMaxOn_integral_momentAmbiguitySet hS t₀ hg_cont
    hg₀_nonneg hcomp htail_g hne hf_usc hf_int htail_f
  have hbdd : BddAbove ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) :=
    ⟨∫ a, f a ∂μStar, forall_mem_image.mpr hmax⟩
  refine ⟨hbdd, μStar, hμStar, le_antisymm ?_ (le_csSup hbdd ⟨μStar, hμStar, rfl⟩)⟩
  exact csSup_le (hne.image _) (forall_mem_image.mpr hmax)

/-- Any upper semicontinuous function `f` on a closed set `S` satisfying
`|f a| ≤ β₀ + ∑ t, β t * |g t a|` on `S` is `μ`-integrable for every `μ ∈ momentAmbiguitySet S g c`.
-/
theorem integrable_of_abs_le_add_sum {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Fintype ι] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} {f : E → ℝ} (hf_usc : UpperSemicontinuousOn f S)
    {β₀ : ℝ} {β : ι → ℝ} (hbound : ∀ a ∈ S, |f a| ≤ β₀ + ∑ t, β t * |g t a|)
    {μ : Measure E} (hμ : μ ∈ momentAmbiguitySet S g c) :
    Integrable f μ := by
  obtain ⟨hprob, hsupp, hg_int, _⟩ := mem_momentAmbiguitySet_iff.mp hμ
  obtain ⟨ρ, _, htr⟩ := exists_map_subtypeVal_eq_of_compl_eq_zero hS hsupp
  rw [(htr f).1]
  have hdom_int : Integrable (fun a : ↥S ↦ β₀ + ∑ t, β t * |S.domRestrict (g t) a|)
      (ρ : Measure ↥S) :=
    (integrable_const β₀).add (integrable_finsetSum _ fun t _ ↦
      (((htr (g t)).1.mp (hg_int t)).abs).const_mul (β t))
  have hf_meas : Measurable (S.domRestrict f) :=
    (upperSemicontinuous_restrict_iff.mpr hf_usc).measurable
  refine Integrable.mono hdom_int hf_meas.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hbound a.val a.property).trans (le_abs_self _)

/-- Variant of `Optimization.exists_isMaxOn_integral_momentAmbiguitySet` deducing `Integrable f μ`
from a linear growth bound `|f a| ≤ β₀ + ∑ t, β t * |g t a|` on `S`. -/
theorem exists_isMaxOn_integral_momentAmbiguitySet_of_bound {E ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {S : Set E} (hS : IsClosed S)
    {g : ι → E → ℝ} {c : ι → ℝ} (t₀ : ι) (hg_cont : ∀ t, ContinuousOn (g t) S)
    (hg₀_nonneg : ∀ a ∈ S, 0 ≤ g t₀ a)
    (hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g t₀ a ≤ R})
    (htail_g : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → |g t a| ≤ η * g t₀ a)
    (hne : (momentAmbiguitySet S g c).Nonempty) {f : E → ℝ}
    (hf_usc : UpperSemicontinuousOn f S) {β₀ : ℝ} {β : ι → ℝ}
    (hbound : ∀ a ∈ S, |f a| ≤ β₀ + ∑ t, β t * |g t a|)
    (htail_f : ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g t₀ a → max (f a) 0 ≤ η * g t₀ a) :
    ∃ μStar ∈ momentAmbiguitySet S g c,
      ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ ∫ a, f a ∂μStar :=
  exists_isMaxOn_integral_momentAmbiguitySet hS t₀ hg_cont hg₀_nonneg hcomp htail_g hne hf_usc
    (fun _ hμ ↦ integrable_of_abs_le_add_sum hS hf_usc hbound hμ) htail_f

end MomentAmbiguityCompactness

/-! ### 4. Concrete Attainment and Tail-Domination Sharpness Witnesses -/

section Witnesses

/-- Positive attainment witness on the unbounded support `[0, ∞)`: with `g _ a = a`, `c _ = 1`,
and `f a = Real.sqrt a`, all coercivity and strict tail-domination hypotheses hold,
`Measure.dirac 1` attains the primal supremum, and `sSup = 1`. -/
theorem attainment_witness_sqrt_nonneg :
    let S : Set ℝ := Set.Ici (0 : ℝ)
    let g : Unit → ℝ → ℝ := fun _ a ↦ a
    let c : Unit → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun a ↦ Real.sqrt a
    (∀ R : ℝ, IsCompact {a ∈ S | g () a ≤ R}) ∧
      (∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g () a → max (f a) 0 ≤ η * g () a) ∧
      Measure.dirac (1 : ℝ) ∈ momentAmbiguitySet S g c ∧
      (∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ ∫ a, f a ∂(Measure.dirac (1 : ℝ))) ∧
      sSup ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) = 1 := by
  intro S g c f
  have hcomp : ∀ R : ℝ, IsCompact {a ∈ S | g () a ≤ R} := fun R ↦ by
    simpa [S, g, Set.Icc_def] using (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) R))
  have htail : ∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g () a → max (f a) 0 ≤ η * g () a := by
    intro η hη
    refine ⟨η⁻¹ ^ 2, fun a _ ha ↦ ?_⟩
    have ha_pos : 0 < a := lt_of_le_of_lt (sq_nonneg η⁻¹) ha
    have hsqrt_gt : η⁻¹ < Real.sqrt a := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hη.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) ha
    have hmul : 1 < η * Real.sqrt a := by
      calc (1 : ℝ) = η * η⁻¹ := (mul_inv_cancel₀ hη.ne').symm
        _ < η * Real.sqrt a := mul_lt_mul_of_pos_left hsqrt_gt hη
    have hle : Real.sqrt a ≤ η * a := by
      calc Real.sqrt a = 1 * Real.sqrt a := (one_mul _).symm
        _ ≤ (η * Real.sqrt a) * Real.sqrt a :=
          mul_le_mul_of_nonneg_right hmul.le (Real.sqrt_nonneg a)
        _ = η * (Real.sqrt a * Real.sqrt a) := mul_assoc _ _ _
        _ = η * a := by rw [Real.mul_self_sqrt ha_pos.le]
    simpa [f, g, Real.sqrt_nonneg a] using hle
  have hdirac : Measure.dirac (1 : ℝ) ∈ momentAmbiguitySet S g c :=
    dirac_mem_momentAmbiguitySet_iff.mpr ⟨zero_le_one, fun _ ↦ le_rfl⟩
  have hdirac_val : ∫ a, f a ∂(Measure.dirac (1 : ℝ)) = 1 := by simp [f, integral_dirac]
  have hle_one : ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ 1 := by
    intro μ hμ
    obtain ⟨hprob, hsupp, hg_int, hle⟩ := mem_momentAmbiguitySet_iff.mp hμ
    have hlin : ∀ a ∈ S, |f a| ≤ (1 : ℝ) + ∑ t : Unit, (1 : ℝ) * |g t a| := fun a ha ↦ by
      rw [Fintype.sum_unique, abs_of_nonneg (Real.sqrt_nonneg a), one_mul, abs_of_nonneg ha]
      nlinarith [Real.sqrt_nonneg a, Real.sq_sqrt ha]
    have hf_int : Integrable f μ := integrable_of_abs_le_add_sum isClosed_Ici
      Real.continuous_sqrt.continuousOn.upperSemicontinuousOn hlin hμ
    have hint_rhs : Integrable (fun a : ℝ ↦ (a + 1) / 2) μ :=
      ((hg_int ()).add (integrable_const 1)).div_const 2
    have hae : ∀ᵐ a ∂μ, f a ≤ (a + 1) / 2 := (ae_iff.mpr hsupp).mono fun a ha ↦ by
      have hsq : 0 ≤ (Real.sqrt a - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt ha] at hsq
      dsimp [f]
      linarith
    calc ∫ a, f a ∂μ
        ≤ ∫ a, (a + 1) / 2 ∂μ := integral_mono_ae hf_int hint_rhs hae
      _ = (∫ a, g () a ∂μ + 1) / 2 := by
        rw [integral_div, integral_add (hg_int ()) (integrable_const 1), integral_const,
          smul_eq_mul, probReal_univ, one_mul]
      _ ≤ (1 + 1) / 2 := by linarith [hle ()]
      _ = 1 := by norm_num
  have hbdd : BddAbove ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) :=
    ⟨1, forall_mem_image.mpr hle_one⟩
  have hsSup : sSup ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) = 1 := by
    refine le_antisymm (csSup_le ⟨_, ⟨Measure.dirac 1, hdirac, rfl⟩⟩
      (forall_mem_image.mpr hle_one)) ?_
    simpa [hdirac_val] using le_csSup hbdd ⟨Measure.dirac 1, hdirac, rfl⟩
  exact ⟨hcomp, htail, hdirac, fun μ hμ ↦ (hle_one μ hμ).trans_eq hdirac_val.symm, hsSup⟩

private lemma integral_two_dirac {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (x₀ x₁ : ℝ) (φ : ℝ → ℝ) :
    ∫ a, φ a ∂(ENNReal.ofReal q • Measure.dirac x₀ + ENNReal.ofReal p • Measure.dirac x₁) =
      q * φ x₀ + p * φ x₁ := by
  rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal hp, smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]

/-- Sharpness witness showing strict tail domination `f(a)/a → 0` cannot be relaxed to linear
growth: on `[0, ∞)` with `g _ a = a`, `c _ = 1`, and `f a = a ^ 2 / (a + 1)`, every feasible
measure satisfies `∫ f dμ < 1`, yet the sequence
`(1 - 1/(n+2)) • δ_0 + (1/(n+2)) • δ_{n+2}` attains expectations `(n+2)/(n+3) → 1`, so `sSup = 1`
and no maximizer exists. -/
theorem non_attainment_sharpness_witness_nonneg :
    let S : Set ℝ := Set.Ici (0 : ℝ)
    let g : Unit → ℝ → ℝ := fun _ a ↦ a
    let c : Unit → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun a ↦ a ^ 2 / (a + 1)
    let μseq : ℕ → Measure ℝ := fun n ↦
      ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((n : ℝ) + 2)) • Measure.dirac ((n : ℝ) + 2)
    (∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ < 1) ∧
      (∀ n : ℕ, μseq n ∈ momentAmbiguitySet S g c) ∧
      Tendsto (fun n : ℕ ↦ ∫ a, f a ∂(μseq n)) atTop (𝓝 1) ∧
      sSup ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) = 1 ∧
      (¬ ∃ μStar ∈ momentAmbiguitySet S g c,
        ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ ∫ a, f a ∂μStar) ∧
      ¬ (∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g () a → max (f a) 0 ≤ η * g () a) := by
  intro S g c f μseq
  have hf_meas : Measurable f :=
    (measurable_id.pow_const 2).div (measurable_id.add measurable_const)
  have hf_lt : ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ < 1 := by
    intro μ hμ
    obtain ⟨_, hsupp, hg_int, hle⟩ := mem_momentAmbiguitySet_iff.mp hμ
    have hf_int : Integrable f μ := by
      refine Integrable.mono (hg_int ()) hf_meas.aestronglyMeasurable ?_
      refine (ae_iff.mpr hsupp).mono fun a ha ↦ ?_
      have ha0 : 0 ≤ a := ha
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg a) (by linarith)), Real.norm_of_nonneg ha0,
        div_le_iff₀ (by linarith)]
      nlinarith
    let d : ℝ → ℝ := fun a ↦ g () a - f a
    have hd_int : Integrable d μ := (hg_int ()).sub hf_int
    have hd_nn : 0 ≤ᵐ[μ] d := (ae_iff.mpr hsupp).mono fun a ha ↦ by
      have ha0 : 0 ≤ a := ha
      dsimp [d, g, f]
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      nlinarith
    rcases lt_or_eq_of_le (integral_nonneg_of_ae hd_nn) with hd_pos | hd_zero
    · have hsub : ∫ a, d a ∂μ = ∫ a, g () a ∂μ - ∫ a, f a ∂μ := integral_sub (hg_int ()) hf_int
      linarith [hle ()]
    · have hae_zero : d =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hd_nn hd_int).mp hd_zero.symm
      have hf_ae0 : ∀ᵐ a ∂μ, f a = 0 := by
        filter_upwards [hae_zero, ae_iff.mpr hsupp] with a had haS
        have ha0 : 0 ≤ a := haS
        have hda : a - a ^ 2 / (a + 1) = 0 := had
        have ha_eq0 : a = 0 := by
          have hmul : a * (a + 1) - a ^ 2 = 0 := by
            have hne : a + 1 ≠ 0 := by linarith
            calc a * (a + 1) - a ^ 2 = (a - a ^ 2 / (a + 1)) * (a + 1) := by field_simp
              _ = 0 := by rw [hda, zero_mul]
          linarith
        simp [f, ha_eq0]
      rw [integral_eq_zero_of_ae hf_ae0]
      exact zero_lt_one
  have hseq_mem : ∀ n : ℕ, μseq n ∈ momentAmbiguitySet S g c := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hp_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn_pos
    have hq_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hn_pos.le)
    have hprob : IsProbabilityMeasure (μseq n) := ⟨by
      dsimp [μseq]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hq_nn hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    have hsupp : μseq n Sᶜ = 0 := by
      have h0S : (0 : ℝ) ∈ S := le_rfl
      have hnS : (n : ℝ) + 2 ∈ S := by change (0 : ℝ) ≤ (n : ℝ) + 2; positivity
      dsimp [μseq]
      simp [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0S),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hnS)]
    have hint : ∀ i, Integrable (g i) (μseq n) := fun _ ↦
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hle : ∀ i, ∫ a, g i a ∂(μseq n) ≤ c i := fun _ ↦ by
      dsimp [μseq]
      rw [integral_two_dirac hq_nn hp_pos.le]
      simp only [g, mul_zero, zero_add]
      have hcancel : (1 / ((n : ℝ) + 2)) * ((n : ℝ) + 2) = 1 := one_div_mul_cancel hn_pos.ne'
      linarith
    exact mem_momentAmbiguitySet_iff.mpr ⟨hprob, hsupp, hint, hle⟩
  have hseq_eval (n : ℕ) : ∫ a, f a ∂(μseq n) = 1 - 1 / ((n : ℝ) + 3) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hp_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn_pos
    have hq_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hn_pos.le)
    dsimp [μseq]
    rw [integral_two_dirac hq_nn hp_pos.le]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, mul_zero, zero_add]
    dsimp [f]
    have hne2 : (n : ℝ) + 2 ≠ 0 := by linarith
    have hne3 : (n : ℝ) + 2 + 1 ≠ 0 := by linarith
    field_simp
    ring
  have htend : Tendsto (fun n : ℕ ↦ ∫ a, f a ∂(μseq n)) atTop (𝓝 1) := by
    simp_rw [hseq_eval]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hbdd : BddAbove ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) :=
    ⟨1, forall_mem_image.mpr fun μ hμ ↦ (hf_lt μ hμ).le⟩
  have hsSup : sSup ((fun μ ↦ ∫ a, f a ∂μ) '' momentAmbiguitySet S g c) = 1 := by
    refine le_antisymm (csSup_le ⟨_, ⟨μseq 0, hseq_mem 0, rfl⟩⟩
      (forall_mem_image.mpr fun μ hμ ↦ (hf_lt μ hμ).le)) ?_
    refine le_of_tendsto htend
      (Eventually.of_forall fun n ↦ le_csSup hbdd ⟨μseq n, hseq_mem n, rfl⟩)
  have hno_max : ¬ ∃ μStar ∈ momentAmbiguitySet S g c,
      ∀ μ ∈ momentAmbiguitySet S g c, ∫ a, f a ∂μ ≤ ∫ a, f a ∂μStar := by
    rintro ⟨μStar, hμStar, hmax⟩
    have h1 : (1 : ℝ) ≤ ∫ a, f a ∂μStar :=
      hsSup ▸ csSup_le ⟨_, ⟨μseq 0, hseq_mem 0, rfl⟩⟩ (forall_mem_image.mpr hmax)
    exact (hf_lt μStar hμStar).not_ge h1
  have hno_tail : ¬ (∀ η > 0, ∃ R : ℝ, ∀ a ∈ S, R < g () a → max (f a) 0 ≤ η * g () a) := by
    intro htail
    obtain ⟨R, hR⟩ := htail (1 / 2) (by norm_num)
    let a : ℝ := max R 2 + 1
    have ha2 : 2 ≤ a := by dsimp [a]; linarith [le_max_right R 2]
    have haS : a ∈ S := le_trans (by norm_num) ha2
    have hagt : R < g () a := by dsimp [g, a]; linarith [le_max_left R 2]
    have h1 : f a ≤ (1 / 2) * a := (le_max_left _ _).trans (hR a haS hagt)
    have hdiv : (1 / 2 : ℝ) * a < f a := by
      dsimp [f]
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    exact hdiv.not_ge h1
  exact ⟨hf_lt, hseq_mem, htend, hsSup, hno_max, hno_tail⟩

end Witnesses

end Optimization
