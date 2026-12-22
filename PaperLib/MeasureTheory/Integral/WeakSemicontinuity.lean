module

public import PaperLib.Topology.Semicontinuity.BaireApproximation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Sequences

/-!
# Weak Semicontinuity of Expected Payoffs, Dirac Embeddings, and Support Subtypes

This module develops weak-topology semicontinuity for Bochner integrals of semicontinuous
functions against Borel probability measures (`MeasureTheory.ProbabilityMeasure`), together with
Dirac measure APIs, compactness equivalence, finite-type convex representations, and measurable
equivalences for probability measures supported on measurable subsets.

## Main declarations

- **Weak semicontinuity of expected integrals**:
  `UpperSemicontinuous.integrable_probabilityMeasure`,
  `UpperSemicontinuous.integrable_probabilityMeasure_of_nonneg`,
  `LowerSemicontinuous.integrable_probabilityMeasure`,
  `Continuous.integrable_probabilityMeasure`,
  `UpperSemicontinuous.upperSemicontinuous_integral_probabilityMeasure`,
  `UpperSemicontinuous.upperSemicontinuous_integral_probabilityMeasure_of_nonneg`,
  `LowerSemicontinuous.lowerSemicontinuous_integral_probabilityMeasure`,
  `Continuous.continuous_integral_probabilityMeasure`,
  `UpperSemicontinuous.limsup_integral_le_of_tendsto`,
  `UpperSemicontinuous.limsup_integral_le_of_tendsto_of_nonneg`,
  `LowerSemicontinuous.le_liminf_integral_of_tendsto`.
- **Dirac measures, finite discrete representation, and compactness**:
  `MeasureTheory.ProbabilityMeasure.toMeasure_diracProba`,
  `MeasureTheory.ProbabilityMeasure.diracProba_apply_of_notMem`,
  `MeasureTheory.ProbabilityMeasure.diracProba_real_apply`,
  `MeasureTheory.ProbabilityMeasure.integral_diracProba'`,
  `MeasureTheory.ProbabilityMeasure.integral_diracProba`,
  `MeasureTheory.ProbabilityMeasure.diracProba_eq_diracProba_iff`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_eq_sum_dirac_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.sum_measureReal_singleton_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.eq_sum_dirac_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.unique_sum_dirac_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.eq_measureReal_singleton_of_eq_sum_dirac_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.integral_eq_sum_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.integral_eq_sum_measureReal_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.measureReal_finset_eq_sum_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.measureReal_set_eq_sum_of_fintype`,
  `MeasureTheory.ProbabilityMeasure.isSeqClosed_range_diracProba`,
  `MeasureTheory.ProbabilityMeasure.isClosed_range_diracProba`,
  `MeasureTheory.ProbabilityMeasure.isClosedEmbedding_diracProba`,
  `MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure`.
- **Probability measures supported on a measurable subset**:
  `MeasureTheory.ProbabilityMeasure.SupportedOn`,
  `MeasureTheory.ProbabilityMeasure.supportedOn_def`,
  `MeasureTheory.ProbabilityMeasure.mem_supportedOn_iff`,
  `MeasureTheory.ProbabilityMeasure.mem_supportedOn_iff_measure_eq_one`,
  `MeasureTheory.ProbabilityMeasure.mem_supportedOn_iff_coe_eq_one`,
  `MeasureTheory.ProbabilityMeasure.diracProba_mem_supportedOn_iff`,
  `MeasureTheory.ProbabilityMeasure.diracProba_mem_supportedOn_iff'`,
  `MeasureTheory.ProbabilityMeasure.supportedOn_univ`,
  `MeasureTheory.ProbabilityMeasure.supportedOn_empty`,
  `MeasureTheory.ProbabilityMeasure.supportedOn_mono`,
  `MeasureTheory.ProbabilityMeasure.supportedOn_iInter`,
  `MeasureTheory.ProbabilityMeasure.isClosed_supportedOn`,
  `MeasureTheory.ProbabilityMeasure.supportedOnEquiv`,
  `MeasureTheory.ProbabilityMeasure.supportedOnEquiv_apply_toMeasure`,
  `MeasureTheory.ProbabilityMeasure.supportedOnEquiv_symm_apply_toMeasure`,
  `MeasureTheory.ProbabilityMeasure.supportedOnEquiv_diracProba`,
  `MeasureTheory.ProbabilityMeasure.integral_subtype_eq`,
  `MeasureTheory.ProbabilityMeasure.integral_supportedOnEquiv_symm_eq`,
  `MeasureTheory.ProbabilityMeasure.integral_subtype_eq_of_mem_supportedOn`.
- **Concrete non-vacuity and sharpness witnesses**:
  `MeasureTheory.unitIccZero`, `MeasureTheory.unitIccZeroIndicator`,
  `MeasureTheory.unitIccDiracSeq`, `MeasureTheory.unitIccDiracZero`,
  `MeasureTheory.upperSemicontinuous_integral_unitIccZeroIndicator`,
  `MeasureTheory.tendsto_unitIccDiracSeq`,
  `MeasureTheory.integral_unitIccZeroIndicator_unitIccDiracSeq`,
  `MeasureTheory.integral_unitIccZeroIndicator_unitIccDiracZero`,
  `MeasureTheory.not_continuous_integral_unitIccZeroIndicator`,
  `MeasureTheory.isClosed_range_diracProba_unitIcc`,
  `MeasureTheory.exists_mem_supportedOn_unitIcc_and_notMem`,
  `MeasureTheory.boolHalfProbabilityMeasure`,
  `MeasureTheory.eq_sum_dirac_boolHalfProbabilityMeasure`.

## References

* Monica Patriche, *On the maximal reduction of games*, arXiv:1303.6991 (2013) (source licensed
  under CC BY 3.0).
-/

public section

/-! ### Part 1: Weak semicontinuity of expected integrals -/

section WeakSemicontinuity

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace UpperSemicontinuous

/-- Every bounded-below upper semicontinuous function on a compact space is Bochner integrable
against any Borel probability measure. -/
theorem integrable_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ}
    (husc : UpperSemicontinuous u) (hbelow : BddBelow (Set.range u))
    (μ : ProbabilityMeasure X) :
    Integrable u (μ : Measure X) :=
  husc.integrable_of_bddBelow hbelow

/-- Every nonnegative upper semicontinuous function on a compact space is Bochner integrable against
any Borel probability measure. -/
theorem integrable_probabilityMeasure_of_nonneg {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (husc : UpperSemicontinuous u) (h0 : ∀ x, 0 ≤ u x)
    (μ : ProbabilityMeasure X) :
    Integrable u (μ : Measure X) :=
  husc.integrable_probabilityMeasure ⟨0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩ μ

end UpperSemicontinuous

namespace LowerSemicontinuous

/-- Every bounded-above lower semicontinuous function on a compact space is Bochner integrable
against any Borel probability measure. -/
theorem integrable_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ}
    (hlsc : LowerSemicontinuous u) (habove : BddAbove (Set.range u))
    (μ : ProbabilityMeasure X) :
    Integrable u (μ : Measure X) :=
  hlsc.integrable_of_bddAbove habove

end LowerSemicontinuous

namespace Continuous

/-- Every continuous function on a compact space is Bochner integrable against any Borel
probability measure. -/
theorem integrable_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ}
    (hu : Continuous u) (μ : ProbabilityMeasure X) :
    Integrable u (μ : Measure X) :=
  (ContinuousMap.mk u hu).integrable_of_compactSpace

end Continuous

namespace UpperSemicontinuous

/-- **Robson expected-payoff semicontinuity**: on a compact pseudometric space with measurable open
sets, if $u : X \to \mathbb{R}$ is upper semicontinuous and bounded below, then the expectation
functional $\mu \mapsto \int_X u\,d\mu$ is upper semicontinuous on `ProbabilityMeasure X` with the
weak topology. -/
theorem upperSemicontinuous_integral_probabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (husc : UpperSemicontinuous u) (hbelow : BddBelow (Set.range u)) :
    UpperSemicontinuous fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X) := by
  have hS_ne : (continuousMajorantSet u).Nonempty :=
    continuousMajorantSet_nonempty_of_bddAbove husc.bddAbove_range
  let _ : Nonempty (continuousMajorantSet u) := hS_ne.to_subtype
  have h_eq :
      (fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X)) =
        fun μ : ProbabilityMeasure X ↦
          ⨅ φ : continuousMajorantSet u, ∫ x, (φ : C(X, ℝ)) x ∂(μ : Measure X) := by
    ext μ
    rw [husc.integral_eq_sInf_continuousMajorantSet (μ := (μ : Measure X)) hbelow]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_range, Subtype.exists, exists_prop]
  rw [h_eq]
  refine upperSemicontinuous_ciInf (fun μ ↦ ?_) fun φ ↦ ?_
  · have hbdd := bddBelow_image_integral_continuousMajorantSet (μ := (μ : Measure X)) hbelow husc
    convert hbdd using 1
    ext r
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, exists_prop]
  · exact (ProbabilityMeasure.continuous_integral_of_compactSpace
      (φ : C(X, ℝ))).upperSemicontinuous

/-- Nonnegative specialization of
`UpperSemicontinuous.upperSemicontinuous_integral_probabilityMeasure`: if $u : X \to \mathbb{R}$ is
nonnegative and upper semicontinuous on a compact pseudometric space, then
$\mu \mapsto \int_X u\,d\mu$ is upper semicontinuous on `ProbabilityMeasure X`. -/
theorem upperSemicontinuous_integral_probabilityMeasure_of_nonneg
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (husc : UpperSemicontinuous u) (h0 : ∀ x, 0 ≤ u x) :
    UpperSemicontinuous fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X) :=
  husc.upperSemicontinuous_integral_probabilityMeasure ⟨0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩

end UpperSemicontinuous

namespace LowerSemicontinuous

/-- Dual expected-payoff lower semicontinuity: on a compact pseudometric space with measurable open
sets, if $u : X \to \mathbb{R}$ is lower semicontinuous and bounded above, then
$\mu \mapsto \int_X u\,d\mu$ is lower semicontinuous on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_integral_probabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (hlsc : LowerSemicontinuous u) (habove : BddAbove (Set.range u)) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X) := by
  have hbelow_neg : BddBelow (Set.range (-u)) := by
    obtain ⟨M, hM⟩ := habove
    exact ⟨-M, by rintro _ ⟨x, rfl⟩; exact neg_le_neg (hM ⟨x, rfl⟩)⟩
  have husc_neg : UpperSemicontinuous
      fun μ : ProbabilityMeasure X ↦ ∫ x, (-u) x ∂(μ : Measure X) :=
    hlsc.neg.upperSemicontinuous_integral_probabilityMeasure hbelow_neg
  have hneg :
      (fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X)) =
        fun μ : ProbabilityMeasure X ↦ -(∫ x, (-u) x ∂(μ : Measure X)) := by
    ext μ
    simp only [Pi.neg_apply, integral_neg, neg_neg]
  rw [hneg]
  exact husc_neg.neg

end LowerSemicontinuous

namespace Continuous

/-- On a compact space with measurable open sets, expectation of any continuous real-valued
function is weakly continuous on `ProbabilityMeasure X`. -/
theorem continuous_integral_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ}
    (hu : Continuous u) :
    Continuous fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X) :=
  ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace hu

end Continuous

private lemma integral_probabilityMeasure_bounds {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → ℝ}
    (husc : UpperSemicontinuous u) (hbelow : BddBelow (Set.range u)) :
    ∃ m M : ℝ, ∀ μ : ProbabilityMeasure X,
      m ≤ ∫ x, u x ∂(μ : Measure X) ∧ ∫ x, u x ∂(μ : Measure X) ≤ M := by
  have ⟨m, hm⟩ := hbelow
  have ⟨M, hM⟩ := husc.bddAbove_range
  refine ⟨m, M, fun μ ↦ ⟨?_, ?_⟩⟩
  · have hint : Integrable u (μ : Measure X) := husc.integrable_probabilityMeasure hbelow μ
    calc
      m = ∫ _ : X, m ∂(μ : Measure X) := by simp
      _ ≤ ∫ x, u x ∂(μ : Measure X) :=
        integral_mono (integrable_const m) hint fun x ↦ hm ⟨x, rfl⟩
  · have hint : Integrable u (μ : Measure X) := husc.integrable_probabilityMeasure hbelow μ
    calc
      ∫ x, u x ∂(μ : Measure X) ≤ ∫ _ : X, M ∂(μ : Measure X) :=
        integral_mono hint (integrable_const M) fun x ↦ hM ⟨x, rfl⟩
      _ = M := by simp

namespace UpperSemicontinuous

/-- Filter/sequential limsup inequality for bounded-below upper semicontinuous integrands under weak
convergence of probability measures on a compact pseudometric space:
$\limsup_i \int_X u\,d\mu_i \le \int_X u\,d\mu$. -/
theorem limsup_integral_le_of_tendsto {X ι : Type*} {F : Filter ι}
    [F.NeBot] [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (husc : UpperSemicontinuous u) (hbelow : BddBelow (Set.range u))
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) :
    F.limsup (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) ≤ ∫ x, u x ∂(μ : Measure X) := by
  obtain ⟨m, _, hmM⟩ := integral_probabilityMeasure_bounds husc hbelow
  have hbdd_ge : F.IsBoundedUnder (· ≥ ·) (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) :=
    ⟨m, eventually_map.mpr (Eventually.of_forall fun i ↦ (hmM (μs i)).1)⟩
  have hcobdd : F.IsCoboundedUnder (· ≤ ·) (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) :=
    hbdd_ge.isCoboundedUnder_le
  have husc_fun := husc.upperSemicontinuous_integral_probabilityMeasure hbelow
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ i in F, ∫ x, u x ∂(μs i : Measure X) ≤ ∫ x, u x ∂(μ : Measure X) + ε := by
    have hnhds := husc_fun μ (∫ x, u x ∂(μ : Measure X) + ε) (lt_add_of_pos_right _ hε)
    exact (hμ.eventually hnhds).mono fun i hi ↦ hi.le
  exact limsup_le_of_le hcobdd hev

/-- Nonnegative specialization of `UpperSemicontinuous.limsup_integral_le_of_tendsto`. -/
theorem limsup_integral_le_of_tendsto_of_nonneg {X ι : Type*}
    {F : Filter ι} [F.NeBot] [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {u : X → ℝ} (husc : UpperSemicontinuous u) (h0 : ∀ x, 0 ≤ u x)
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) :
    F.limsup (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) ≤ ∫ x, u x ∂(μ : Measure X) :=
  husc.limsup_integral_le_of_tendsto ⟨0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩ hμ

end UpperSemicontinuous

namespace LowerSemicontinuous

/-- Dual filter/sequential liminf inequality for bounded-above lower semicontinuous integrands
under weak convergence of probability measures on a compact pseudometric space:
$\int_X u\,d\mu \le \liminf_i \int_X u\,d\mu_i$. -/
theorem le_liminf_integral_of_tendsto {X ι : Type*} {F : Filter ι}
    [F.NeBot] [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : X → ℝ} (hlsc : LowerSemicontinuous u) (habove : BddAbove (Set.range u))
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) :
    ∫ x, u x ∂(μ : Measure X) ≤ F.liminf (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) := by
  have ⟨M, hM⟩ := habove
  have hbdd_le : F.IsBoundedUnder (· ≤ ·) (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) := by
    refine ⟨M, eventually_map.mpr (Eventually.of_forall fun i ↦ ?_)⟩
    have hint : Integrable u (μs i : Measure X) := hlsc.integrable_probabilityMeasure habove (μs i)
    calc
      ∫ x, u x ∂(μs i : Measure X) ≤ ∫ _ : X, M ∂(μs i : Measure X) :=
        integral_mono hint (integrable_const M) fun x ↦ hM ⟨x, rfl⟩
      _ = M := by simp
  have hcobdd : F.IsCoboundedUnder (· ≥ ·) (fun i ↦ ∫ x, u x ∂(μs i : Measure X)) :=
    hbdd_le.isCoboundedUnder_ge
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlsc_fun := hlsc.lowerSemicontinuous_integral_probabilityMeasure habove
  have hev : ∀ᶠ i in F, ∫ x, u x ∂(μ : Measure X) - ε ≤ ∫ x, u x ∂(μs i : Measure X) := by
    have hnhds := hlsc_fun μ (∫ x, u x ∂(μ : Measure X) - ε) (sub_lt_self _ hε)
    exact (hμ.eventually hnhds).mono fun i hi ↦ hi.le
  linarith [le_liminf_of_le hcobdd hev]

end LowerSemicontinuous

end WeakSemicontinuity

/-! ### Part 2: Dirac measures, finite discrete representation, and compactness -/

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityMeasure

section DiracAPI

variable {X : Type*} [MeasurableSpace X]

/-- Underlying `MeasureTheory.Measure` of `MeasureTheory.diracProba x` is `Measure.dirac x`. -/
theorem toMeasure_diracProba (x : X) : (diracProba x : Measure X) = Measure.dirac x :=
  rfl

/-- If $x \notin s$ and singletons are measurable, then `diracProba x` assigns probability $0$ to
$s$. -/
theorem diracProba_apply_of_notMem [MeasurableSingletonClass X] {x : X} {s : Set X} (hx : x ∉ s) :
    (diracProba x) s = 0 := by
  change ((Measure.dirac x) s).toNNReal = 0
  rw [Measure.dirac_apply x s, Set.indicator_of_notMem hx, ENNReal.toNNReal_zero]

/-- Real-valued measure evaluation of `diracProba x` on a set $s$ when singletons are measurable. -/
theorem diracProba_real_apply [MeasurableSingletonClass X] (x : X) (s : Set X) :
    (diracProba x : Measure X).real s = s.indicator (1 : X → ℝ) x :=
  Measure.dirac_real_apply x s

/-- Bochner integral of a strongly measurable function against `diracProba x`. -/
theorem integral_diracProba' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : X → E) (x : X) (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(diracProba x : Measure X) = f x :=
  MeasureTheory.integral_dirac' f x hf

/-- Bochner integral of any function against `diracProba x` when singletons are measurable. -/
theorem integral_diracProba {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSingletonClass X] (f : X → E) (x : X) :
    ∫ y, f y ∂(diracProba x : Measure X) = f x :=
  MeasureTheory.integral_dirac f x

/-- Equality characterization for Dirac probability measures when measurable sets separate
points. -/
theorem diracProba_eq_diracProba_iff [MeasurableSpace.SeparatesPoints X] {x y : X} :
    diracProba x = diracProba y ↔ x = y :=
  injective_diracProba.eq_iff

end DiracAPI

section FintypeRepresentation

variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Explicit representation of any probability measure on a finite discrete measurable space as a
convex combination of Dirac measures with weights $c(x) = \mu(\{x\})$. -/
theorem toMeasure_eq_sum_dirac_of_fintype (μ : ProbabilityMeasure X) :
    (μ : Measure X) =
      ∑ x : X, ENNReal.ofReal ((μ : Measure X).real {x}) • Measure.dirac x := by
  have hsum :
      (Measure.sum fun x : X ↦ (μ : Measure X) {x} • Measure.dirac x) = (μ : Measure X) :=
    Measure.sum_smul_dirac (μ : Measure X)
  nth_rw 1 [← hsum]
  rw [Measure.sum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) {x})]

/-- The singleton probabilities $\mu(\{x\})$ of a probability measure on a finite discrete
measurable space sum to $1$. -/
theorem sum_measureReal_singleton_of_fintype (μ : ProbabilityMeasure X) :
    ∑ x : X, (μ : Measure X).real {x} = 1 := by
  have hsum := congrArg (fun ν : Measure X ↦ ν Set.univ) (toMeasure_eq_sum_dirac_of_fintype μ)
  simp only [measure_univ, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one] at hsum
  have htoReal := congrArg ENNReal.toReal hsum.symm
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_one] at htoReal
  simp only [ENNReal.toReal_ofReal measureReal_nonneg] at htoReal
  exact htoReal

/-- Existence of nonnegative normalized Dirac weights for any probability measure on a finite
discrete measurable space. -/
theorem eq_sum_dirac_of_fintype (μ : ProbabilityMeasure X) :
    ∃ c : X → ℝ, (∀ x, 0 ≤ c x) ∧ (∑ x : X, c x = 1) ∧
      (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x :=
  ⟨fun x ↦ (μ : Measure X).real {x}, fun _ ↦ measureReal_nonneg,
    sum_measureReal_singleton_of_fintype μ, toMeasure_eq_sum_dirac_of_fintype μ⟩

/-- Any nonnegative weights $c : X \to \mathbb{R}$ representing $\mu$ as a sum of weighted Dirac
measures must agree pointwise with $x \mapsto \mu(\{x\})$. -/
theorem eq_measureReal_singleton_of_eq_sum_dirac_of_fintype (μ : ProbabilityMeasure X)
    {c : X → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (x : X) :
    c x = (μ : Measure X).real {x} := by
  classical
  have hpt := congrArg (fun ν : Measure X ↦ ν {x}) hμ
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpt
  rw [Measure.real_def, hpt, ENNReal.toReal_ofReal (hc0 x)]

/-- Uniqueness (and existence) of nonnegative normalized Dirac weights for any probability measure
on a finite discrete measurable space. -/
theorem unique_sum_dirac_of_fintype (μ : ProbabilityMeasure X) :
    ∃! c : X → ℝ, (∀ x, 0 ≤ c x) ∧ (∑ x : X, c x = 1) ∧
      (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x := by
  refine ⟨fun x ↦ (μ : Measure X).real {x}, ⟨fun _ ↦ measureReal_nonneg,
    sum_measureReal_singleton_of_fintype μ, toMeasure_eq_sum_dirac_of_fintype μ⟩, ?_⟩
  rintro c ⟨hc0, -, hμ⟩
  ext x
  exact eq_measureReal_singleton_of_eq_sum_dirac_of_fintype μ hc0 hμ x

/-- Finite-sum expectation formula $\int_X f\,d\mu = \sum_{x \in X} c(x) f(x)$ on a finite discrete
measurable space. -/
theorem integral_eq_sum_of_fintype (μ : ProbabilityMeasure X) {c : X → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (f : X → ℝ) :
    ∫ x, f x ∂(μ : Measure X) = ∑ x : X, c x * f x := by
  rw [hμ, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (hc0 x),
      smul_eq_mul]
  · intro x _
    exact (Integrable.of_finite (μ := Measure.dirac x)).smul_measure ENNReal.ofReal_ne_top

/-- Canonical finite-sum expectation formula $\int_X f\,d\mu = \sum_{x \in X} \mu(\{x\}) f(x)$ on
a finite discrete measurable space. -/
theorem integral_eq_sum_measureReal_of_fintype (μ : ProbabilityMeasure X) (f : X → ℝ) :
    ∫ x, f x ∂(μ : Measure X) = ∑ x : X, (μ : Measure X).real {x} * f x :=
  integral_eq_sum_of_fintype μ (fun _ ↦ measureReal_nonneg) (toMeasure_eq_sum_dirac_of_fintype μ) f

/-- Finite-sum measure formula $\mu(E) = \sum_{x \in E} c(x)$ for any finset $E \subseteq X$ on a
finite discrete measurable space. -/
theorem measureReal_finset_eq_sum_of_fintype (μ : ProbabilityMeasure X) {c : X → ℝ}
    (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (E : Finset X) :
    (μ : Measure X).real (E : Set X) = ∑ x ∈ E, c x := by
  classical
  have hE : (μ : Measure X) (E : Set X) = ∑ x ∈ E, ENNReal.ofReal (c x) := by
    rw [hμ]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply,
      Set.indicator_apply, Finset.mem_coe, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [Measure.real_def, hE, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (hc0 x)

/-- Finite-sum measure formula $\mu(E) = \sum_{x \in E} c(x)$ for any subset $E \subseteq X$ on a
finite discrete measurable space. -/
theorem measureReal_set_eq_sum_of_fintype (μ : ProbabilityMeasure X) {c : X → ℝ}
    (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (E : Set X)
    [DecidablePred (· ∈ E)] :
    (μ : Measure X).real E = ∑ x ∈ Finset.univ.filter (· ∈ E), c x := by
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq] using
    measureReal_finset_eq_sum_of_fintype μ hc0 hμ (Finset.univ.filter (· ∈ E))

end FintypeRepresentation

section ClosedRangeAndCompactness

private lemma ae_eq_integral_of_mem_closure_range_diracProba {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ProbabilityMeasure X}
    (hμ : μ ∈ closure (Set.range (diracProba : X → ProbabilityMeasure X))) (f : X →ᵇ ℝ) :
    ∀ᵐ x ∂(μ : Measure X), f x = ∫ y, f y ∂(μ : Measure X) := by
  let c : ℝ := ∫ y, f y ∂(μ : Measure X)
  let Φ : ProbabilityMeasure X → ℝ := fun ν ↦
    ∫ x, ((f ^ 2 : X →ᵇ ℝ) x) ∂(ν : Measure X) - (∫ x, f x ∂(ν : Measure X)) ^ 2
  have hΦ_cont : Continuous Φ :=
    (continuous_integral (f ^ 2)).sub ((continuous_integral f).pow 2)
  have hΦ_zero_range : ∀ ν ∈ Set.range (diracProba : X → ProbabilityMeasure X), Φ ν = 0 := by
    rintro _ ⟨x, rfl⟩
    simp only [Φ, toMeasure_diracProba]
    rw [MeasureTheory.integral_dirac' (⇑(f ^ 2)) x (f ^ 2).continuous.stronglyMeasurable,
      MeasureTheory.integral_dirac' (⇑f) x f.continuous.stronglyMeasurable]
    simp
  have hΦ_μ : Φ μ = 0 := by
    have hclosed : IsClosed (Φ ⁻¹' {(0 : ℝ)}) := isClosed_singleton.preimage hΦ_cont
    exact hclosed.closure_subset_iff.mpr (fun ν hν ↦ hΦ_zero_range ν hν) hμ
  have hsq : ∫ x, (f x - c) ^ 2 ∂(μ : Measure X) = 0 := by
    have hint2 : Integrable (fun x ↦ (f ^ 2 : X →ᵇ ℝ) x) (μ : Measure X) :=
      (f ^ 2).integrable (μ : Measure X)
    have hint1 : Integrable (fun x ↦ (2 * c) * f x) (μ : Measure X) :=
      (f.integrable (μ : Measure X)).const_mul (2 * c)
    have hintc : Integrable (fun _ : X ↦ c ^ 2) (μ : Measure X) := integrable_const (c ^ 2)
    have hexpand :
        (fun x ↦ (f x - c) ^ 2) = fun x ↦ ((f ^ 2 : X →ᵇ ℝ) x - (2 * c) * f x) + c ^ 2 := by
      ext x
      simp only [pow_apply]
      ring
    rw [hexpand]
    rw [integral_add (f := fun x ↦ (f ^ 2 : X →ᵇ ℝ) x - (2 * c) * f x) (g := fun _ ↦ c ^ 2)
        (hint2.sub hint1) hintc,
      integral_sub (f := fun x ↦ (f ^ 2 : X →ᵇ ℝ) x) (g := fun x ↦ (2 * c) * f x) hint2 hint1,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hΦ_eq : ∫ x, (f ^ 2 : X →ᵇ ℝ) x ∂(μ : Measure X) = c ^ 2 := sub_eq_zero.mp hΦ_μ
    rw [hΦ_eq]
    change c ^ 2 - 2 * c * c + c ^ 2 = 0
    ring
  have hint_sq : Integrable (fun x ↦ (f x - c) ^ 2) (μ : Measure X) := by
    have hcont : Continuous fun x ↦ (f x - c) ^ 2 := (f.continuous.sub continuous_const).pow 2
    refine Integrable.of_bound hcont.stronglyMeasurable.aestronglyMeasurable ((‖f‖ + |c|) ^ 2)
      (Eventually.of_forall fun x ↦ ?_)
    have habs : |f x - c| ≤ ‖f‖ + |c| :=
      (abs_sub (f x) c).trans (add_le_add
        (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) le_rfl)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x - c)) hint_sq).mp hsq
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma exists_mem_diracProba_of_mem_closure_range_diracProba_of_isClosed {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS_closed : IsClosed S) [HereditarilyLindelofSpace S]
    {μ : ProbabilityMeasure X}
    (hμ_cl : μ ∈ closure (Set.range (diracProba : X → ProbabilityMeasure X)))
    (hμ_supp : (μ : Measure X) Sᶜ = 0) :
    ∃ x₀ ∈ S, μ = diracProba x₀ := by
  have hemb : MeasurableEmbedding ((↑) : S → X) :=
    MeasurableEmbedding.subtypeVal hS_closed.measurableSet
  have hae_range : ∀ᵐ a ∂(μ : Measure X), a ∈ Set.range ((↑) : S → X) := by
    rw [Subtype.range_val]
    exact mem_ae_iff.mpr hμ_supp
  have : IsProbabilityMeasure ((μ : Measure X).comap ((↑) : S → X)) :=
    hemb.isProbabilityMeasure_comap hae_range
  let ν : Measure S := (μ : Measure X).comap ((↑) : S → X)
  have hν_ne : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  have hν_supp_ne : ν.support.Nonempty := Measure.nonempty_support hν_ne
  have hν_supp_ae : ν.support ∈ ae ν := Measure.support_mem_ae
  have hν_sub : ν.support.Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    have hval_ne : (y₁ : X) ≠ (y₂ : X) := fun h ↦ hne (Subtype.ext h)
    obtain ⟨g, hg1, hg2⟩ := CompletelyRegularSpace.exists_BCNN
      (isClosed_singleton (x := (y₂ : X))) (x := (y₁ : X)) (by simpa using hval_ne)
    let f : X →ᵇ ℝ :=
      { toFun := fun x ↦ (g x : ℝ)
        continuous_toFun := NNReal.continuous_coe.comp g.continuous
        map_bounded' := by
          obtain ⟨C, hC⟩ := g.map_bounded'
          refine ⟨C, fun x y ↦ ?_⟩
          simpa [Real.dist_eq, NNReal.dist_eq] using hC x y }
    let U₁ : Set X := f ⁻¹' Set.Ioi (1 / 2)
    let U₂ : Set X := f ⁻¹' Set.Iio (1 / 2)
    have hU₁_open : IsOpen U₁ := isOpen_Ioi.preimage f.continuous
    have hU₂_open : IsOpen U₂ := isOpen_Iio.preimage f.continuous
    have hy₁U₁ : (y₁ : X) ∈ U₁ := by
      change (1 / 2 : ℝ) < (g (y₁ : X) : ℝ)
      rw [hg1]
      norm_num
    have hy₂U₂ : (y₂ : X) ∈ U₂ := by
      have h0 : g (y₂ : X) = 0 := hg2 (y₂ : X) rfl
      change (g (y₂ : X) : ℝ) < 1 / 2
      rw [h0]
      norm_num
    have hνU₁ : 0 < ν (((↑) : S → X) ⁻¹' U₁) :=
      (Measure.mem_support_iff_forall y₁).mp hy₁ _
        ((hU₁_open.preimage continuous_subtypeVal).mem_nhds hy₁U₁)
    have hνU₂ : 0 < ν (((↑) : S → X) ⁻¹' U₂) :=
      (Measure.mem_support_iff_forall y₂).mp hy₂ _
        ((hU₂_open.preimage continuous_subtypeVal).mem_nhds hy₂U₂)
    have hμU₁ : 0 < (μ : Measure X) U₁ := by
      refine hνU₁.trans_le ?_
      change ((μ : Measure X).comap ((↑) : S → X)) (((↑) : S → X) ⁻¹' U₁) ≤ (μ : Measure X) U₁
      rw [hemb.comap_apply]
      exact measure_mono (Set.image_preimage_subset _ _)
    have hμU₂ : 0 < (μ : Measure X) U₂ := by
      refine hνU₂.trans_le ?_
      change ((μ : Measure X).comap ((↑) : S → X)) (((↑) : S → X) ⁻¹' U₂) ≤ (μ : Measure X) U₂
      rw [hemb.comap_apply]
      exact measure_mono (Set.image_preimage_subset _ _)
    have hae_const := ae_eq_integral_of_mem_closure_range_diracProba hμ_cl f
    set c : ℝ := ∫ y, f y ∂(μ : Measure X)
    by_cases hc : c ≤ 1 / 2
    · have hsub : U₁ ⊆ {x | f x ≠ c} := fun x hx hfx ↦ by
        have hxgt : (1 / 2 : ℝ) < f x := hx
        linarith
      have hnull : (μ : Measure X) U₁ = 0 := measure_mono_null hsub hae_const
      exact hμU₁.ne' hnull
    · have hcgt : 1 / 2 < c := lt_of_not_ge hc
      have hsub : U₂ ⊆ {x | f x ≠ c} := fun x hx hfx ↦ by
        have hxlt : f x < (1 / 2 : ℝ) := hx
        linarith
      have hnull : (μ : Measure X) U₂ = 0 := measure_mono_null hsub hae_const
      exact hμU₂.ne' hnull
  obtain ⟨y₀, hy₀⟩ := hν_supp_ne
  have hsupp_eq : ν.support = {y₀} := Set.Subset.antisymm (fun y hy ↦ hν_sub hy hy₀)
    (Set.singleton_subset_iff.mpr hy₀)
  have hy₀_compl : ν {y₀}ᶜ = 0 := by
    rw [← hsupp_eq]
    exact hν_supp_ae
  have hν_dirac : ν = Measure.dirac y₀ := by
    ext t ht
    by_cases hy₀t : y₀ ∈ t
    · rw [Measure.dirac_apply_of_mem hy₀t]
      have ht_compl : tᶜ ⊆ {y₀}ᶜ := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy₀t)
      exact (prob_compl_eq_zero_iff ht).mp (measure_mono_null ht_compl hy₀_compl)
    · rw [Measure.dirac_apply' _ ht, Set.indicator_of_notMem hy₀t]
      have ht_sub : t ⊆ {y₀}ᶜ := Set.subset_compl_singleton_iff.mpr hy₀t
      exact measure_mono_null ht_sub hy₀_compl
  refine ⟨y₀, y₀.property, toMeasure_injective ?_⟩
  have hmap : ν.map ((↑) : S → X) = (μ : Measure X) := by
    rw [map_comap_subtypeVal hS_closed.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ_supp)
  rw [toMeasure_diracProba, ← hmap, hν_dirac,
    Measure.map_dirac' continuous_subtypeVal.measurable y₀]

/-- Sequential closedness of the range of `MeasureTheory.diracProba` in any metric space with its
Borel $\sigma$-algebra (without any separability assumption). -/
theorem isSeqClosed_range_diracProba {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] :
    IsSeqClosed (Set.range (diracProba : X → ProbabilityMeasure X)) := by
  intro μs μ hμs hlim
  choose x hx using hμs
  let S : Set X := closure (Set.range x)
  have hS_closed : IsClosed S := isClosed_closure
  have : TopologicalSpace.SeparableSpace S :=
    (Set.countable_range x).isSeparable.closure.separableSpace
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hμ_cl : μ ∈ closure (Set.range (diracProba : X → ProbabilityMeasure X)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨x n, hx n⟩)
  have hlimsup := limsup_measure_closed_le_of_tendsto hlim hS_closed
  have hev : ∀ᶠ n in atTop, (μs n : Measure X) S = 1 :=
    Eventually.of_forall fun n ↦ by
      rw [← hx n, toMeasure_diracProba]
      exact Measure.dirac_apply_of_mem (subset_closure (Set.mem_range_self n))
  have hlimsup_one : atTop.limsup (fun n ↦ (μs n : Measure X) S) = 1 := by
    rw [limsup_congr hev, limsup_const]
  rw [hlimsup_one] at hlimsup
  have hμS : (μ : Measure X) S = 1 := le_antisymm prob_le_one hlimsup
  have hμ_supp : (μ : Measure X) Sᶜ = 0 := (prob_compl_eq_zero_iff hS_closed.measurableSet).mpr hμS
  obtain ⟨x₀, -, rfl⟩ :=
    exists_mem_diracProba_of_mem_closure_range_diracProba_of_isClosed hS_closed hμ_cl hμ_supp
  exact ⟨x₀, rfl⟩

/-- Closedness of the range of `MeasureTheory.diracProba` in any hereditarily Lindelöf completely
regular $T_2$ Borel space (in particular, in any separable metric space). -/
theorem isClosed_range_diracProba {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompletelyRegularSpace X] [HereditarilyLindelofSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsClosed (Set.range (diracProba : X → ProbabilityMeasure X)) := by
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  obtain ⟨x₀, -, rfl⟩ :=
    exists_mem_diracProba_of_mem_closure_range_diracProba_of_isClosed isClosed_univ hμ (by simp)
  exact ⟨x₀, rfl⟩

/-- The Dirac map $x \mapsto \delta_x$ is a closed topological embedding whenever $X$ is a
hereditarily Lindelöf completely regular $T_2$ Borel space (in particular, a separable metric
space). -/
theorem isClosedEmbedding_diracProba {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompletelyRegularSpace X] [HereditarilyLindelofSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsClosedEmbedding (diracProba : X → ProbabilityMeasure X) :=
  ⟨isEmbedding_diracProba, isClosed_range_diracProba⟩

end ClosedRangeAndCompactness

end ProbabilityMeasure

section CompactnessEquivalence

open ProbabilityMeasure

/-- **Compactness equivalence for probability measures**: a metric space $X$ with its Borel
$\sigma$-algebra is compact if and only if its space of probability measures
`ProbabilityMeasure X` (with the weak topology) is compact. -/
theorem compactSpace_iff_compactSpace_probabilityMeasure {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompactSpace X ↔ CompactSpace (ProbabilityMeasure X) := by
  refine ⟨fun _ ↦ inferInstance, fun hcomp ↦ ?_⟩
  refine compactSpace_iff_seqCompactSpace.mpr ⟨fun x _ ↦ ?_⟩
  let μs : ℕ → ProbabilityMeasure X := fun n ↦ diracProba (x n)
  obtain ⟨μ, -, hμ_cluster⟩ :=
    isCompact_univ.exists_mapClusterPt (f := atTop) (u := μs)
      (tendsto_principal.mpr (Eventually.of_forall fun _ ↦ mem_univ _))
  let S : Set X := closure (Set.range x)
  have hS_closed : IsClosed S := isClosed_closure
  have : TopologicalSpace.SeparableSpace S :=
    (Set.countable_range x).isSeparable.closure.separableSpace
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  let F : Filter (ProbabilityMeasure X) := 𝓝 μ ⊓ Filter.map μs atTop
  have : F.NeBot := hμ_cluster
  have hF_lim : Tendsto id F (𝓝 μ) := tendsto_inf_left tendsto_id
  have hlimsup := limsup_measure_closed_le_of_tendsto hF_lim hS_closed
  have hev : ∀ᶠ ν : ProbabilityMeasure X in F, (ν : Measure X) S = 1 := by
    refine mem_inf_of_right (eventually_map.mpr (Eventually.of_forall fun n ↦ ?_))
    rw [toMeasure_diracProba]
    exact Measure.dirac_apply_of_mem (subset_closure (Set.mem_range_self n))
  have hlimsup_one : F.limsup (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) S) = 1 := by
    rw [limsup_congr hev, limsup_const]
  dsimp only [id] at hlimsup
  rw [hlimsup_one] at hlimsup
  have hμS : (μ : Measure X) S = 1 := le_antisymm prob_le_one hlimsup
  have hμ_supp : (μ : Measure X) Sᶜ = 0 := (prob_compl_eq_zero_iff hS_closed.measurableSet).mpr hμS
  have hμ_cl : μ ∈ closure (Set.range (diracProba : X → ProbabilityMeasure X)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hU_mem : U ∈ F := mem_inf_of_left hU
    have hrange_mem : Set.range μs ∈ F :=
      mem_inf_of_right (mem_map.mpr (Eventually.of_forall fun n ↦ ⟨n, rfl⟩))
    obtain ⟨ν, hνU, ⟨n, rfl⟩⟩ := Filter.nonempty_of_mem (inter_mem hU_mem hrange_mem)
    exact ⟨μs n, hνU, ⟨x n, rfl⟩⟩
  obtain ⟨y₀, -, rfl⟩ :=
    exists_mem_diracProba_of_mem_closure_range_diracProba_of_isClosed hS_closed hμ_cl hμ_supp
  have hy₀_cluster : MapClusterPt y₀ atTop x :=
    isEmbedding_diracProba.isInducing.mapClusterPt_iff.mp hμ_cluster
  exact ⟨y₀, mem_univ _, hy₀_cluster.tendsto_subseq⟩

end CompactnessEquivalence

/-! ### Part 3: Probability measures supported on a measurable subset -/

namespace ProbabilityMeasure

section SupportedOn

variable {X : Type*} [MeasurableSpace X]

/-- The set of probability measures supported on a subset $H \subseteq X$, meaning
$\mu(H^c) = 0$. -/
def SupportedOn (H : Set X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | (μ : Measure X) Hᶜ = 0}

/-- Definitional unfolding of `ProbabilityMeasure.SupportedOn`. -/
theorem supportedOn_def (H : Set X) :
    SupportedOn H = {μ : ProbabilityMeasure X | (μ : Measure X) Hᶜ = 0} := by
  rfl

/-- Membership characterization for `ProbabilityMeasure.SupportedOn`:
$\mu \in \mathrm{SupportedOn}(H) \iff \mu(H^c) = 0$. -/
@[simp, grind =]
theorem mem_supportedOn_iff {H : Set X} {μ : ProbabilityMeasure X} :
    μ ∈ SupportedOn H ↔ (μ : Measure X) Hᶜ = 0 :=
  Iff.rfl

/-- On a measurable subset $H \subseteq X$, $\mu \in \mathrm{SupportedOn}(H) \iff \mu(H) = 1$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem mem_supportedOn_iff_measure_eq_one {H : Set X} (hH : MeasurableSet H)
    {μ : ProbabilityMeasure X} :
    μ ∈ SupportedOn H ↔ (μ : Measure X) H = 1 :=
  prob_compl_eq_zero_iff hH

/-- On a measurable subset $H \subseteq X$, $\mu \in \mathrm{SupportedOn}(H) \iff \mu(H) = 1$ in
$\mathbb{R}_{\ge 0}$. -/
theorem mem_supportedOn_iff_coe_eq_one {H : Set X} (hH : MeasurableSet H)
    {μ : ProbabilityMeasure X} :
    μ ∈ SupportedOn H ↔ μ H = 1 := by
  rw [mem_supportedOn_iff_measure_eq_one hH, ← ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.coe_one, ENNReal.coe_inj]

/-- A Dirac probability measure $\delta_x$ is supported on a measurable set $H$ if and only if
$x \in H$. -/
theorem diracProba_mem_supportedOn_iff {H : Set X} (hH : MeasurableSet H) {x : X} :
    diracProba x ∈ SupportedOn H ↔ x ∈ H := by
  rw [mem_supportedOn_iff_measure_eq_one hH, toMeasure_diracProba, dirac_eq_one_iff_mem hH]

/-- A Dirac probability measure $\delta_x$ is supported on any set $H$ if and only if $x \in H$,
assuming singletons are measurable. -/
theorem diracProba_mem_supportedOn_iff' [MeasurableSingletonClass X] {H : Set X} {x : X} :
    diracProba x ∈ SupportedOn H ↔ x ∈ H := by
  rw [mem_supportedOn_iff, toMeasure_diracProba, Measure.dirac_apply, Set.indicator_apply_eq_zero]
  simp

/-- Every probability measure is supported on `Set.univ`. -/
@[simp]
theorem supportedOn_univ : SupportedOn (Set.univ : Set X) = Set.univ := by
  ext μ
  simp

/-- No probability measure is supported on the empty set. -/
@[simp]
theorem supportedOn_empty : SupportedOn (∅ : Set X) = ∅ := by
  ext μ
  simp

/-- Monotonicity of `ProbabilityMeasure.SupportedOn`: if $H_1 \subseteq H_2$, then
`SupportedOn H₁ ⊆ SupportedOn H₂`. -/
theorem supportedOn_mono {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    SupportedOn H₁ ⊆ SupportedOn H₂ := fun _ hμ ↦
  measure_mono_null (Set.compl_subset_compl.mpr h) hμ

/-- Countable intersection identity for `ProbabilityMeasure.SupportedOn`:
$\bigcap_t \mathrm{SupportedOn}(A_t) = \mathrm{SupportedOn}(\bigcap_t A_t)$. -/
theorem supportedOn_iInter {ι : Type*} [Countable ι] (A : ι → Set X) :
    (⋂ t : ι, SupportedOn (A t)) = SupportedOn (⋂ t : ι, A t) := by
  ext μ
  simp only [Set.mem_iInter, mem_supportedOn_iff, Set.compl_iInter]
  exact ⟨fun h ↦ measure_iUnion_null h,
    fun h t ↦ measure_mono_null (Set.subset_iUnion (fun i ↦ (A i)ᶜ) t) h⟩

/-- When $H \subseteq X$ is closed in a space with `HasOuterApproxClosed`, `SupportedOn H` is
closed in the weak topology on `ProbabilityMeasure X`. -/
theorem isClosed_supportedOn [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {H : Set X} (hH : IsClosed H) :
    IsClosed (SupportedOn H) := by
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  rw [mem_closure_iff_clusterPt] at hμ
  let F : Filter (ProbabilityMeasure X) := 𝓝 μ ⊓ 𝓟 (SupportedOn H)
  have : F.NeBot := hμ
  have hF_lim : Tendsto id F (𝓝 μ) := tendsto_inf_left tendsto_id
  have hlimsup := limsup_measure_closed_le_of_tendsto hF_lim hH
  have hev : ∀ᶠ ν : ProbabilityMeasure X in F, (ν : Measure X) H = 1 := by
    filter_upwards [mem_inf_of_right (mem_principal_self (SupportedOn H))] with ν hν
    exact (mem_supportedOn_iff_measure_eq_one hH.measurableSet).mp hν
  have hlimsup_one : F.limsup (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) H) = 1 := by
    rw [limsup_congr hev, limsup_const]
  dsimp only [id] at hlimsup
  rw [hlimsup_one] at hlimsup
  exact (mem_supportedOn_iff_measure_eq_one hH.measurableSet).mpr (le_antisymm prob_le_one hlimsup)

/-- Measurable equivalence between `ProbabilityMeasure H` and `ProbabilityMeasure.SupportedOn H`
for any measurable subset $H \subseteq X$, given by pushforward and comap along `Subtype.val`. -/
noncomputable def supportedOnEquiv (H : Set X) (hH : MeasurableSet H) :
    ProbabilityMeasure H ≃ᵐ SupportedOn H where
  toFun ν :=
    ⟨ν.map ((↑) : H → X), by
      rw [mem_supportedOn_iff, toMeasure_map,
        Measure.map_apply measurable_subtypeVal hH.compl]
      simp⟩
  invFun μ :=
    ⟨(μ.val : Measure X).comap ((↑) : H → X), by
      refine (MeasurableEmbedding.subtypeVal hH).isProbabilityMeasure_comap ?_
      rw [Subtype.range_val]
      exact mem_ae_iff.mpr μ.property⟩
  left_inv ν := by
    apply toMeasure_injective
    exact (MeasurableEmbedding.subtypeVal hH).comap_map (ν : Measure H)
  right_inv μ := by
    apply Subtype.ext
    apply toMeasure_injective
    change ((μ.val : Measure X).comap ((↑) : H → X)).map ((↑) : H → X) = (μ.val : Measure X)
    rw [map_comap_subtypeVal hH]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr μ.property)
  measurable_toFun := by
    refine Measurable.subtype_mk (Measurable.subtype_mk ?_)
    exact (Measure.measurable_map ((↑) : H → X) measurable_subtypeVal).comp
      measurable_subtypeVal
  measurable_invFun := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have hfun :
        (fun μ : SupportedOn H ↦ ((μ.val : Measure X).comap ((↑) : H → X)) s) =
          fun μ : SupportedOn H ↦ (μ.val : Measure X) (((↑) : H → X) '' s) :=
      funext fun μ ↦ (MeasurableEmbedding.subtypeVal hH).comap_apply (μ.val : Measure X) s
    rw [hfun]
    have hs_im : MeasurableSet (((↑) : H → X) '' s) :=
      (MeasurableEmbedding.subtypeVal hH).measurableSet_image' hs
    exact (Measure.measurable_coe hs_im).comp
      (measurable_subtypeVal.comp measurable_subtypeVal)

/-- The underlying measure of `supportedOnEquiv H hH ν` is the pushforward along `Subtype.val`. -/
@[simp, grind =]
theorem supportedOnEquiv_apply_toMeasure {H : Set X} (hH : MeasurableSet H)
    (ν : ProbabilityMeasure H) :
    ((supportedOnEquiv H hH ν : ProbabilityMeasure X) : Measure X) =
      (ν : Measure H).map ((↑) : H → X) := by
  change ((ν.map ((↑) : H → X) : ProbabilityMeasure X) : Measure X) =
    (ν : Measure H).map ((↑) : H → X)
  exact toMeasure_map ν

/-- The underlying measure of `(supportedOnEquiv H hH).symm μ` is the pullback along
`Subtype.val`. -/
@[simp, grind =]
theorem supportedOnEquiv_symm_apply_toMeasure {H : Set X} (hH : MeasurableSet H)
    (μ : SupportedOn H) :
    (((supportedOnEquiv H hH).symm μ : ProbabilityMeasure H) : Measure H) =
      (μ.val : Measure X).comap ((↑) : H → X) := by
  rfl

/-- `ProbabilityMeasure.supportedOnEquiv` sends a Dirac measure on `H` to the corresponding Dirac
measure on `X`. -/
@[simp, grind =]
theorem supportedOnEquiv_diracProba {H : Set X} (hH : MeasurableSet H) (x : H) :
    (supportedOnEquiv H hH (diracProba x) : ProbabilityMeasure X) = diracProba (x : X) := by
  apply toMeasure_injective
  rw [supportedOnEquiv_apply_toMeasure, toMeasure_diracProba, toMeasure_diracProba,
    Measure.map_dirac' measurable_subtypeVal x]

/-- Integral preservation for `ProbabilityMeasure.supportedOnEquiv`: integrating `f ∘ Subtype.val`
against `ν : ProbabilityMeasure H` equals integrating `f` against `supportedOnEquiv H hH ν`. -/
theorem integral_subtype_eq {H : Set X} (hH : MeasurableSet H) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ProbabilityMeasure H) (f : X → E) :
    ∫ x : H, f (x : X) ∂(ν : Measure H) =
      ∫ x : X, f x ∂((supportedOnEquiv H hH ν : ProbabilityMeasure X) : Measure X) := by
  rw [supportedOnEquiv_apply_toMeasure]
  exact ((MeasurableEmbedding.subtypeVal hH).integral_map f).symm

/-- Inverse integral preservation for `ProbabilityMeasure.supportedOnEquiv`. -/
theorem integral_supportedOnEquiv_symm_eq {H : Set X} (hH : MeasurableSet H) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : SupportedOn H) (f : X → E) :
    ∫ x : H, f (x : X) ∂(((supportedOnEquiv H hH).symm μ : ProbabilityMeasure H) : Measure H) =
      ∫ x : X, f x ∂(μ.val : Measure X) := by
  calc
    ∫ x : H, f (x : X) ∂(((supportedOnEquiv H hH).symm μ : ProbabilityMeasure H) : Measure H)
        = ∫ x : X, f x ∂((supportedOnEquiv H hH ((supportedOnEquiv H hH).symm μ) :
            ProbabilityMeasure X) : Measure X) := integral_subtype_eq hH _ f
    _ = ∫ x : X, f x ∂(μ.val : Measure X) := by simp

/-- Integral preservation for any `μ ∈ SupportedOn H` along the subtype `comap` measure. -/
theorem integral_subtype_eq_of_mem_supportedOn {H : Set X} (hH : MeasurableSet H) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ProbabilityMeasure X}
    (hμ : μ ∈ SupportedOn H) (f : X → E) :
    ∫ x : H, f (x : X) ∂((μ : Measure X).comap ((↑) : H → X)) =
      ∫ x : X, f x ∂(μ : Measure X) := by
  rw [← supportedOnEquiv_symm_apply_toMeasure hH ⟨μ, hμ⟩]
  exact integral_supportedOnEquiv_symm_eq hH ⟨μ, hμ⟩ f

end SupportedOn

end ProbabilityMeasure

/-! ### Part 4: Concrete non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

/-- The origin `0` viewed in `[0, 1]`. -/
def unitIccZero : Set.Icc (0 : ℝ) 1 :=
  ⟨0, by norm_num⟩

/-- Underlying real value of `unitIccZero`. -/
theorem unitIccZero_def : (unitIccZero : ℝ) = 0 := by
  rfl

/-- Upper semicontinuous indicator $\mathbf{1}_{\{0\}} : [0, 1] \to \mathbb{R}$. -/
noncomputable def unitIccZeroIndicator : Set.Icc (0 : ℝ) 1 → ℝ :=
  Set.indicator {unitIccZero} 1

/-- Definitional unfolding of `unitIccZeroIndicator`. -/
theorem unitIccZeroIndicator_def :
    unitIccZeroIndicator = Set.indicator {unitIccZero} (1 : Set.Icc (0 : ℝ) 1 → ℝ) := by
  rfl

/-- Sequence of Dirac probability measures $\delta_{1 / (n + 2)}$ on $[0, 1]$. -/
noncomputable def unitIccDiracSeq (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  diracProba ⟨1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity]) hpos.le⟩

/-- Definitional unfolding of `unitIccDiracSeq`. -/
theorem unitIccDiracSeq_def (n : ℕ) :
    unitIccDiracSeq n = diracProba ⟨1 / ((n : ℝ) + 2), by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact ⟨by positivity, div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity])
        hpos.le⟩⟩ := by
  rfl

/-- The Dirac probability measure $\delta_0$ at `0 ∈ [0, 1]`. -/
noncomputable def unitIccDiracZero : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  diracProba unitIccZero

/-- Definitional unfolding of `unitIccDiracZero`. -/
theorem unitIccDiracZero_def : unitIccDiracZero = diracProba unitIccZero := by
  rfl

/-- Upper semicontinuity of $\mu \mapsto \int_{[0, 1]} \mathbf{1}_{\{0\}}\,d\mu$ on
`ProbabilityMeasure (Set.Icc 0 1)`. -/
theorem upperSemicontinuous_integral_unitIccZeroIndicator :
    UpperSemicontinuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ x, unitIccZeroIndicator x ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) := by
  have husc : UpperSemicontinuous unitIccZeroIndicator :=
    isClosed_singleton.upperSemicontinuous_indicator zero_le_one
  have h0 : ∀ x, 0 ≤ unitIccZeroIndicator x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  exact husc.upperSemicontinuous_integral_probabilityMeasure_of_nonneg h0

/-- Weak convergence $\delta_{1 / (n + 2)} \to \delta_0$ in `ProbabilityMeasure (Set.Icc 0 1)`. -/
theorem tendsto_unitIccDiracSeq :
    Tendsto unitIccDiracSeq atTop (𝓝 unitIccDiracZero) := by
  have hx : Tendsto
      (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 2), by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact ⟨by positivity, div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity])
          hpos.le⟩⟩ : Set.Icc (0 : ℝ) 1))
      atTop (𝓝 unitIccZero) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ))
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      using 2 with n
    simp [Nat.cast_add, Nat.cast_one]
    ring
  exact (continuous_diracProba.tendsto unitIccZero).comp hx

/-- For every $n \in \mathbb{N}$, $\int_{[0, 1]} \mathbf{1}_{\{0\}}\,d\delta_{1/(n+2)} = 0$. -/
@[simp]
theorem integral_unitIccZeroIndicator_unitIccDiracSeq (n : ℕ) :
    ∫ x, unitIccZeroIndicator x ∂(unitIccDiracSeq n : Measure (Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [unitIccDiracSeq, ProbabilityMeasure.integral_diracProba]
  refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
  have hval : (1 / ((n : ℝ) + 2) : ℝ) = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- At the limit $\delta_0$, $\int_{[0, 1]} \mathbf{1}_{\{0\}}\,d\delta_0 = 1$. -/
@[simp]
theorem integral_unitIccZeroIndicator_unitIccDiracZero :
    ∫ x, unitIccZeroIndicator x ∂(unitIccDiracZero : Measure (Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [unitIccDiracZero, ProbabilityMeasure.integral_diracProba]
  simp [unitIccZeroIndicator]

/-- Sharpness witness: $\mu \mapsto \int_{[0, 1]} \mathbf{1}_{\{0\}}\,d\mu$ is upper
semicontinuous (and strictly jumps from $0$ to $1$ at $\delta_0$) and therefore not continuous on
`ProbabilityMeasure (Set.Icc 0 1)`. -/
theorem not_continuous_integral_unitIccZeroIndicator :
    ¬ Continuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ x, unitIccZeroIndicator x ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) := by
  intro hcont
  have hlim := (hcont.tendsto unitIccDiracZero).comp tendsto_unitIccDiracSeq
  simp only [Function.comp_def, integral_unitIccZeroIndicator_unitIccDiracSeq,
    integral_unitIccZeroIndicator_unitIccDiracZero] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Non-vacuity witness for `ProbabilityMeasure.isClosed_range_diracProba` on $[0, 1]$: the set of
Dirac measures on $[0, 1]$ is closed in `ProbabilityMeasure (Set.Icc 0 1)`. -/
theorem isClosed_range_diracProba_unitIcc :
    IsClosed (Set.range (diracProba :
      Set.Icc (0 : ℝ) 1 → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))) :=
  ProbabilityMeasure.isClosed_range_diracProba

/-- Non-vacuity and non-triviality witness for `ProbabilityMeasure.SupportedOn`: $\delta_0$ is
supported on $[0, 1/2] \subseteq [0, 1]$ and not supported on $[1/2, 1] \subseteq [0, 1]$. -/
theorem exists_mem_supportedOn_unitIcc_and_notMem :
    unitIccDiracZero ∈
        ProbabilityMeasure.SupportedOn {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} ∧
      unitIccDiracZero ∉
        ProbabilityMeasure.SupportedOn {x : Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ (x : ℝ)} := by
  refine ⟨?_, ?_⟩
  · rw [unitIccDiracZero, ProbabilityMeasure.diracProba_mem_supportedOn_iff']
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  · rw [unitIccDiracZero, ProbabilityMeasure.diracProba_mem_supportedOn_iff']
    change ¬ ((1 / 2 : ℝ) ≤ 0)
    norm_num

/-- Fair coin probability measure on `Bool`, witnessing `eq_sum_dirac_of_fintype`. -/
noncomputable def boolHalfProbabilityMeasure : ProbabilityMeasure Bool :=
  ⟨(1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true, ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add]
    norm_num⟩⟩

/-- Underlying measure of `boolHalfProbabilityMeasure`. -/
theorem boolHalfProbabilityMeasure_toMeasure :
    (boolHalfProbabilityMeasure : Measure Bool) =
      (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true := by
  rfl

/-- Explicit representation of `boolHalfProbabilityMeasure` by uniform weights `1 / 2`. -/
theorem eq_sum_dirac_boolHalfProbabilityMeasure :
    (boolHalfProbabilityMeasure : Measure Bool) =
      ∑ b : Bool, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac b := by
  rw [Fintype.sum_bool]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  simp only [boolHalfProbabilityMeasure, ProbabilityMeasure.coe_mk, hhalf]
  rw [add_comm]
  rfl

end ConcreteWitnesses

end MeasureTheory
