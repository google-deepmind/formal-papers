module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Topology.MetricSpace.OpenCovering
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry

import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Compact-Interval Wasserstein Subspaces and Monotone Quantile $L^2$ Covering

Develops the compact-interval Wasserstein subspace `MeasureTheory.WassersteinIcc p a b` and
quantitative $L^2(0, 1)$ covering and metric-entropy integrability estimates for monotone quantiles
supported on a compact interval $[a, b]$:

1. **Compact-interval Wasserstein subspace**: `MeasureTheory.wassersteinIccSet`,
   `MeasureTheory.WassersteinIcc`, CDF and quantile characterizations on `Set.Ioc 0 1` and
   `Set.Ioo 0 1`, metric/CDF/quantile API, `WassersteinIcc.ofIsCdf`, `WassersteinIcc.dirac`, and
   `WassersteinIcc.uniform`.
2. **Quadratic Wasserstein `intervalIntegral` identity**:
   `WassersteinIcc.dist_sq_eq_intervalIntegral` equates `dist μ ν ^ 2` with
   `∫ t in (0 : ℝ)..1, (μ.quantile t - ν.quantile t) ^ 2`.
3. **Monotone quantile $L^2$ covering bounds, total boundedness, and entropy integrability**:
   step-CDF quantization with `K = Nat.floor (2 * (b - a) / r) + 1` gives
   `openCoveringNumber_univ_wassersteinIcc_le`, total boundedness,
   `internalOpenCoveringNumber_wassersteinIcc_subset_le` at `K = Nat.floor (4 * (b - a) / r) + 1`,
   and interval integrability of `ε ↦ Metric.localEntropyIntegrand S (δ * ε)` on `[0, 1]` for
   subsets, balls, and subspace subtypes.
4. **Concrete `[Nontrivial]` witnesses on $[0, 1]$**: Dirac masses at `0` and `1` at $W_2$-distance
   `1`, and the uniform law on $[0, 1]$ at $W_2$-distance `1 / √3` from $\delta_0$.

## Main declarations

* `MeasureTheory.wassersteinIccSet`, `MeasureTheory.wassersteinIccSet_def`,
  `MeasureTheory.mem_wassersteinIccSet_iff`, `MeasureTheory.mem_wassersteinIccSet_iff_ae`,
  `MeasureTheory.wassersteinIccSet_eq_empty_of_lt`, `MeasureTheory.mem_wassersteinIccSet_iff_cdf`,
  `MeasureTheory.mem_wassersteinIccSet_iff_quantile_Ioc`,
  `MeasureTheory.mem_wassersteinIccSet_iff_quantile_Ioo`.
* `MeasureTheory.WassersteinIcc`, `MeasureTheory.WassersteinIcc.mk`,
  `MeasureTheory.WassersteinIcc.toWassersteinSpace`, `MeasureTheory.WassersteinIcc.ext`,
  `MeasureTheory.WassersteinIcc.coe_mk`, `MeasureTheory.WassersteinIcc.mk_coe`,
  `MeasureTheory.WassersteinIcc.mem`, `MeasureTheory.WassersteinIcc.toProbabilityMeasure`,
  `MeasureTheory.WassersteinIcc.toMeasure`, `MeasureTheory.WassersteinIcc.cdf`,
  `MeasureTheory.WassersteinIcc.quantile`, `MeasureTheory.WassersteinIcc.isCdf_cdf`,
  `MeasureTheory.WassersteinIcc.quantile_mem_Icc`,
  `MeasureTheory.WassersteinIcc.cdf_eq_zero_of_lt`,
  `MeasureTheory.WassersteinIcc.cdf_right_eq_one`, `MeasureTheory.WassersteinIcc.dist_def`,
  `MeasureTheory.WassersteinIcc.edist_def`,
  `MeasureTheory.WassersteinIcc.isometry_toWassersteinSpace`,
  `MeasureTheory.WassersteinIcc.ofIsCdf`,
  `MeasureTheory.WassersteinIcc.cdf_ofIsCdf`, `MeasureTheory.WassersteinIcc.quantile_ofIsCdf`,
  `MeasureTheory.WassersteinIcc.dirac`, `MeasureTheory.WassersteinIcc.uniform`,
  `MeasureTheory.WassersteinIcc.cdf_uniform`, `MeasureTheory.WassersteinIcc.quantile_uniform`.
* `MeasureTheory.WassersteinIcc.intervalIntegrable_quantile_sub_sq`,
  `MeasureTheory.WassersteinIcc.dist_sq_eq_intervalIntegral`,
  `MeasureTheory.WassersteinIcc.dist_eq_sqrt_intervalIntegral`.
* `MeasureTheory.openCoveringNumber_univ_wassersteinIcc_le`,
  `MeasureTheory.totallyBounded_univ_wassersteinIcc`,
  `MeasureTheory.totallyBounded_wassersteinIccSet`,
  `MeasureTheory.totallyBounded_of_wassersteinIcc`,
  `MeasureTheory.internalOpenCoveringNumber_wassersteinIcc_subset_le`,
  `MeasureTheory.intervalIntegrable_localEntropyIntegrand_wassersteinIcc`,
  `MeasureTheory.intervalIntegrable_localEntropyIntegrand_ball_wassersteinIcc`,
  `MeasureTheory.intervalIntegrable_localEntropyIntegrand_subtype_wassersteinIcc`.
* `MeasureTheory.WassersteinIcc.nontrivial_of_lt`, `MeasureTheory.WassersteinIcc.dirac_zero_mem`,
  `MeasureTheory.WassersteinIcc.dirac_one_mem`, `MeasureTheory.WassersteinIcc.dist_dirac_zero_one`,
  `MeasureTheory.WassersteinIcc.uniform_zero_one_mem`,
  `MeasureTheory.WassersteinIcc.cdf_uniform_zero_one`,
  `MeasureTheory.WassersteinIcc.dist_sq_dirac_zero_uniform_zero_one`,
  `MeasureTheory.WassersteinIcc.dist_dirac_zero_uniform_zero_one`.

## References

* Chang Jun Im, Jeong Min Jeon, Byeong U. Park, *A note on a local entropy condition in the
  Wasserstein space*, arXiv:2609.08403 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Compact-interval Wasserstein subspace (`wassersteinIccSet`, `WassersteinIcc`) -/

section WassersteinIccSet

private lemma measure_compl_Icc_eq_zero_iff_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a b : ℝ) :
    ν (Set.Icc a b)ᶜ = 0 ↔
      (∀ u < a, ProbabilityTheory.cdf ν u = 0) ∧ ProbabilityTheory.cdf ν b = 1 := by
  have hcompl : (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b := by
    ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have h0 : ν (Set.Iio a) = 0 ↔ ∀ u < a, ProbabilityTheory.cdf ν u = 0 := by
    rw [← measureReal_eq_zero_iff]
    exact ⟨fun hIio u hu ↦ le_antisymm
      ((Measure.measureReal_Iio_le_iff_forall_cdf_le ν).mp hIio.le u hu)
      (ProbabilityTheory.cdf_nonneg ν u), fun h ↦ le_antisymm
      ((Measure.measureReal_Iio_le_iff_forall_cdf_le ν).mpr fun y hy ↦ (h y hy).le)
      measureReal_nonneg⟩
  have h1 : ν (Set.Ioi b) = 0 ↔ ProbabilityTheory.cdf ν b = 1 := by
    rw [← measureReal_eq_zero_iff, Measure.measureReal_Ioi_eq_one_sub_cdf, sub_eq_zero, eq_comm]
  rw [hcompl, measure_union_null_iff, h0, h1]

/-- The subset of `TauCeti.WassersteinSpace p ℝ` consisting of probability laws supported in
`Set.Icc a b`. -/
def wassersteinIccSet (p : ℝ≥0∞) (a b : ℝ) : Set (TauCeti.WassersteinSpace p ℝ) :=
  {μ | ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc a b)ᶜ = 0}

lemma wassersteinIccSet_def (p : ℝ≥0∞) (a b : ℝ) :
    wassersteinIccSet p a b =
      {μ : TauCeti.WassersteinSpace p ℝ |
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc a b)ᶜ = 0} := rfl

@[simp, grind =]
theorem mem_wassersteinIccSet_iff {p : ℝ≥0∞} {a b : ℝ} {μ : TauCeti.WassersteinSpace p ℝ} :
    μ ∈ wassersteinIccSet p a b ↔
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc a b)ᶜ = 0 := Iff.rfl

/-- Almost-everywhere membership characterization of `MeasureTheory.wassersteinIccSet`. -/
theorem mem_wassersteinIccSet_iff_ae {p : ℝ≥0∞} {a b : ℝ} {μ : TauCeti.WassersteinSpace p ℝ} :
    μ ∈ wassersteinIccSet p a b ↔
      ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), x ∈ Set.Icc a b := by
  rw [mem_wassersteinIccSet_iff, ae_iff]; rfl

/-- When `b < a`, `MeasureTheory.wassersteinIccSet p a b` is empty. -/
theorem wassersteinIccSet_eq_empty_of_lt (p : ℝ≥0∞) {a b : ℝ} (hba : b < a) :
    wassersteinIccSet p a b = ∅ := by
  ext μ; simp only [mem_wassersteinIccSet_iff, mem_empty_iff_false, iff_false]
  rw [Set.Icc_eq_empty (not_le.mpr hba), compl_empty, measure_univ]; exact one_ne_zero

/-- Cumulative distribution characterization of `MeasureTheory.wassersteinIccSet`. -/
theorem mem_wassersteinIccSet_iff_cdf {p : ℝ≥0∞} {a b : ℝ} {μ : TauCeti.WassersteinSpace p ℝ} :
    μ ∈ wassersteinIccSet p a b ↔
      (∀ u < a, ProbabilityTheory.cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) u = 0) ∧
        ProbabilityTheory.cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) b = 1 :=
  measure_compl_Icc_eq_zero_iff_cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) a b

/-- Quantile characterization of `MeasureTheory.wassersteinIccSet` on `Set.Ioc 0 1`, guarding
nonemptiness of `{u | t ≤ cdf μ u}` at `t = 1` against `Real.sInf ∅ = 0`. -/
theorem mem_wassersteinIccSet_iff_quantile_Ioc {p : ℝ≥0∞} {a b : ℝ}
    {μ : TauCeti.WassersteinSpace p ℝ} :
    μ ∈ wassersteinIccSet p a b ↔
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        {u : ℝ | t ≤ ProbabilityTheory.cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) u}.Nonempty ∧
          sInf {u : ℝ | t ≤ ProbabilityTheory.cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) u} ∈
            Set.Icc a b := by
  let ν : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  rw [mem_wassersteinIccSet_iff_cdf]
  constructor
  · rintro ⟨h0, h1⟩ t ⟨ht0, ht1⟩
    have hne : {u : ℝ | t ≤ ProbabilityTheory.cdf ν u}.Nonempty := ⟨b, ht1.trans_eq h1.symm⟩
    refine ⟨hne, le_csInf hne fun u hu ↦ by_contra fun hua ↦ ?_,
      csInf_le (Measure.bddBelow_setOf_le_cdf ν ht0) (ht1.trans_eq h1.symm)⟩
    change t ≤ ProbabilityTheory.cdf ν u at hu
    rw [h0 u (not_le.mp hua)] at hu; linarith
  · intro h
    refine ⟨fun u hu ↦ by_contra fun hne0 ↦ ?_, ?_⟩
    · have hpos : 0 < ProbabilityTheory.cdf ν u :=
        lt_of_le_of_ne (ProbabilityTheory.cdf_nonneg ν u) (Ne.symm hne0)
      have hmem := (h (ProbabilityTheory.cdf ν u) ⟨hpos, ProbabilityTheory.cdf_le_one ν u⟩).2
      have hle := csInf_le (Measure.bddBelow_setOf_le_cdf ν hpos) (Set.mem_ofPred_eq.mpr le_rfl)
      linarith [hmem.1]
    · obtain ⟨hne, _, hqb⟩ := h 1 ⟨zero_lt_one, le_rfl⟩
      have h1_le : 1 ≤ ProbabilityTheory.cdf ν
          (sInf {u : ℝ | (1 : ℝ) ≤ ProbabilityTheory.cdf ν u}) := by
        have hci := le_ciInf fun r : Set.Ioi (sInf {u : ℝ | (1 : ℝ) ≤ ProbabilityTheory.cdf ν u}) ↦
          let ⟨_, hy, hyr⟩ := exists_lt_of_csInf_lt hne r.property
          hy.trans (monotone_cdf ν hyr.le)
        rwa [StieltjesFunction.iInf_Ioi_eq] at hci
      exact le_antisymm (ProbabilityTheory.cdf_le_one ν b) (h1_le.trans (monotone_cdf ν hqb))

/-- Interior-quantile characterization of `MeasureTheory.wassersteinIccSet` on `Set.Ioo 0 1`. -/
theorem mem_wassersteinIccSet_iff_quantile_Ioo {p : ℝ≥0∞} {a b : ℝ}
    {μ : TauCeti.WassersteinSpace p ℝ} :
    μ ∈ wassersteinIccSet p a b ↔
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile t ∈ Set.Icc a b := by
  rw [mem_wassersteinIccSet_iff_ae]
  refine ⟨fun hae t ht ↦ Set.ordConnected_Icc.quantile_mem hae ht.1 ht.2, fun hq ↦ ?_⟩
  rw [← Measure.map_quantile_volume_Ioo ((μ : ProbabilityMeasure ℝ) : Measure ℝ)]
  exact (ae_map_iff (Measure.measurable_quantile _).aemeasurable measurableSet_Icc).mpr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hq t ht)

end WassersteinIccSet

/-! ### 2. The compact-interval Wasserstein space `WassersteinIcc` -/

/-- The subspace of `TauCeti.WassersteinSpace p ℝ` consisting of probability laws supported in
`Set.Icc a b`. -/
def WassersteinIcc (p : ℝ≥0∞) (a b : ℝ) : Type :=
  {μ : TauCeti.WassersteinSpace p ℝ // μ ∈ wassersteinIccSet p a b}

namespace WassersteinIcc

section Basic

variable {p : ℝ≥0∞} {a b : ℝ}

/-- Construct an element of `MeasureTheory.WassersteinIcc p a b`. -/
def mk (μ : TauCeti.WassersteinSpace p ℝ) (hμ : μ ∈ wassersteinIccSet p a b) :
    WassersteinIcc p a b := ⟨μ, hμ⟩

/-- Underlying element of `TauCeti.WassersteinSpace p ℝ`. -/
@[coe]
def toWassersteinSpace (μ : WassersteinIcc p a b) : TauCeti.WassersteinSpace p ℝ := μ.val

/-- Coercion from `MeasureTheory.WassersteinIcc p a b` to `TauCeti.WassersteinSpace p ℝ`. -/
instance : CoeOut (WassersteinIcc p a b) (TauCeti.WassersteinSpace p ℝ) := ⟨toWassersteinSpace⟩

/-- The coercion `WassersteinIcc.toWassersteinSpace` is injective. -/
theorem toWassersteinSpace_injective :
    Function.Injective (toWassersteinSpace : WassersteinIcc p a b → TauCeti.WassersteinSpace p ℝ) :=
  fun _ _ h ↦ Subtype.ext h

@[ext]
theorem ext {μ ν : WassersteinIcc p a b}
    (h : (μ : TauCeti.WassersteinSpace p ℝ) = (ν : TauCeti.WassersteinSpace p ℝ)) : μ = ν :=
  toWassersteinSpace_injective h

@[simp, grind =]
theorem coe_mk (μ : TauCeti.WassersteinSpace p ℝ) (hμ : μ ∈ wassersteinIccSet p a b) :
    ((mk μ hμ : WassersteinIcc p a b) : TauCeti.WassersteinSpace p ℝ) = μ := rfl

/-- Every element of `MeasureTheory.WassersteinIcc p a b` belongs to `wassersteinIccSet p a b`. -/
theorem mem (μ : WassersteinIcc p a b) :
    (μ : TauCeti.WassersteinSpace p ℝ) ∈ wassersteinIccSet p a b := μ.property

@[simp]
theorem mk_coe (μ : WassersteinIcc p a b) : mk (μ : TauCeti.WassersteinSpace p ℝ) μ.mem = μ := rfl

/-- Underlying probability measure on `ℝ`. -/
def toProbabilityMeasure (μ : WassersteinIcc p a b) : ProbabilityMeasure ℝ :=
  ((μ : TauCeti.WassersteinSpace p ℝ) : ProbabilityMeasure ℝ)

lemma toProbabilityMeasure_def (μ : WassersteinIcc p a b) :
    μ.toProbabilityMeasure = ((μ : TauCeti.WassersteinSpace p ℝ) : ProbabilityMeasure ℝ) := rfl

@[simp]
theorem toProbabilityMeasure_mk (μ : TauCeti.WassersteinSpace p ℝ)
    (hμ : μ ∈ wassersteinIccSet p a b) :
    (mk μ hμ).toProbabilityMeasure = (μ : ProbabilityMeasure ℝ) := rfl

/-- Extracting the underlying `ProbabilityMeasure ℝ` from `WassersteinIcc p a b` is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure : WassersteinIcc p a b → ProbabilityMeasure ℝ) :=
  fun _ _ h ↦ ext (TauCeti.WassersteinSpace.ext h)

/-- Underlying Borel measure on `ℝ`. -/
def toMeasure (μ : WassersteinIcc p a b) : Measure ℝ := (μ.toProbabilityMeasure : Measure ℝ)

lemma toMeasure_def (μ : WassersteinIcc p a b) :
    μ.toMeasure = ((μ.toProbabilityMeasure : ProbabilityMeasure ℝ) : Measure ℝ) := rfl

@[simp]
theorem toMeasure_mk (μ : TauCeti.WassersteinSpace p ℝ) (hμ : μ ∈ wassersteinIccSet p a b) :
    (mk μ hμ).toMeasure = ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := rfl

/-- Extracting the underlying Borel measure `Measure ℝ` from `WassersteinIcc p a b` is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : WassersteinIcc p a b → Measure ℝ) :=
  fun _ _ h ↦ toProbabilityMeasure_injective (ProbabilityMeasure.toMeasure_injective h)

/-- Every law in `MeasureTheory.WassersteinIcc p a b` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasure_toMeasure (μ : WassersteinIcc p a b) :
    IsProbabilityMeasure μ.toMeasure := μ.toProbabilityMeasure.prop

/-- Every law in `MeasureTheory.WassersteinIcc p a b` is carried almost everywhere by
`Set.Icc a b`. -/
theorem ae_mem_Icc (μ : WassersteinIcc p a b) : ∀ᵐ x ∂μ.toMeasure, x ∈ Set.Icc a b :=
  mem_wassersteinIccSet_iff_ae.mp μ.mem

/-- Any inhabited `MeasureTheory.WassersteinIcc p a b` forces `a ≤ b`. -/
theorem le (μ : WassersteinIcc p a b) : a ≤ b := by
  by_contra hlt
  have hmem := μ.mem
  rw [wassersteinIccSet_eq_empty_of_lt p (not_le.mp hlt)] at hmem
  exact hmem

/-- `MeasureTheory.WassersteinIcc p a b` is empty when `b < a`. -/
theorem isEmpty_of_lt (hba : b < a) : IsEmpty (WassersteinIcc p a b) :=
  ⟨fun μ ↦ not_lt_of_ge μ.le hba⟩

/-- Cumulative distribution function `ℝ → ℝ` of a law in `MeasureTheory.WassersteinIcc p a b`. -/
def cdf (μ : WassersteinIcc p a b) : ℝ → ℝ := ProbabilityTheory.cdf μ.toMeasure

lemma cdf_def (μ : WassersteinIcc p a b) : μ.cdf = ProbabilityTheory.cdf μ.toMeasure := rfl

@[grind =]
lemma cdf_apply (μ : WassersteinIcc p a b) (x : ℝ) :
    μ.cdf x = ProbabilityTheory.cdf μ.toMeasure x := rfl

/-- Lower quantile function of a law in `MeasureTheory.WassersteinIcc p a b`. -/
def quantile (μ : WassersteinIcc p a b) : ℝ → ℝ := μ.toMeasure.quantile

lemma quantile_def (μ : WassersteinIcc p a b) : μ.quantile = μ.toMeasure.quantile := rfl

@[grind =]
lemma quantile_apply (μ : WassersteinIcc p a b) (t : ℝ) :
    μ.quantile t = μ.toMeasure.quantile t := rfl

/-- The cumulative distribution function of `μ : WassersteinIcc p a b` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_cdf (μ : WassersteinIcc p a b) : ProbabilityTheory.IsCdf μ.cdf :=
  ProbabilityTheory.isCdf_cdf μ.toMeasure

/-- Every interior quantile of `μ : WassersteinIcc p a b` lies in `Set.Icc a b`. -/
theorem quantile_mem_Icc (μ : WassersteinIcc p a b) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    μ.quantile t ∈ Set.Icc a b := mem_wassersteinIccSet_iff_quantile_Ioo.mp μ.mem t ht

/-- For `μ : WassersteinIcc p a b` and `u < a`, `μ.cdf u = 0`. -/
theorem cdf_eq_zero_of_lt (μ : WassersteinIcc p a b) {u : ℝ} (hu : u < a) : μ.cdf u = 0 :=
  (mem_wassersteinIccSet_iff_cdf.mp μ.mem).1 u hu

/-- For `μ : WassersteinIcc p a b`, `μ.cdf b = 1`. -/
theorem cdf_right_eq_one (μ : WassersteinIcc p a b) : μ.cdf b = 1 :=
  (mem_wassersteinIccSet_iff_cdf.mp μ.mem).2

/-- Monotonicity of `μ.quantile` on `Set.Ioo 0 1`. -/
theorem monotoneOn_quantile (μ : WassersteinIcc p a b) : MonotoneOn μ.quantile (Set.Ioo 0 1) :=
  Measure.monotoneOn_quantile μ.toMeasure

/-- Measurability of `μ.quantile`. -/
@[fun_prop]
theorem measurable_quantile (μ : WassersteinIcc p a b) : Measurable μ.quantile :=
  Measure.measurable_quantile μ.toMeasure

end Basic

section Metric

variable {p : ℝ≥0∞} {a b : ℝ} [Fact (1 ≤ p)]

/-- Canonical Wasserstein metric on `MeasureTheory.WassersteinIcc p a b` inherited from
`TauCeti.WassersteinSpace p ℝ`. -/
@[instance_reducible]
noncomputable instance instMetricSpace : MetricSpace (WassersteinIcc p a b) :=
  inferInstanceAs (MetricSpace {μ : TauCeti.WassersteinSpace p ℝ // μ ∈ wassersteinIccSet p a b})

@[simp, grind =]
theorem dist_def (μ ν : WassersteinIcc p a b) :
    dist μ ν = dist (μ : TauCeti.WassersteinSpace p ℝ) (ν : TauCeti.WassersteinSpace p ℝ) := rfl

@[simp, grind =]
theorem edist_def (μ ν : WassersteinIcc p a b) :
    edist μ ν = edist (μ : TauCeti.WassersteinSpace p ℝ) (ν : TauCeti.WassersteinSpace p ℝ) := rfl

/-- The coercion `WassersteinIcc.toWassersteinSpace` is an isometric embedding. -/
theorem isometry_toWassersteinSpace :
    Isometry (toWassersteinSpace : WassersteinIcc p a b → TauCeti.WassersteinSpace p ℝ) :=
  isometry_subtypeVal

end Metric

section Constructors

variable {p : ℝ≥0∞} {a b : ℝ}

/-- Construct an element of `MeasureTheory.WassersteinIcc p a b` from a functional CDF `F`
satisfying `ProbabilityTheory.IsCdf F`, `F u = 0` for `u < a`, and `F b = 1`. -/
def ofIsCdf {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) (h0 : ∀ u < a, F u = 0)
    (h1 : F b = 1) : WassersteinIcc p a b :=
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have hcompl : hF.toStieltjesFunction.measure (Set.Icc a b)ᶜ = 0 := by
    refine (measure_compl_Icc_eq_zero_iff_cdf _ a b).mpr ?_
    rw [hF.cdf_measure]; exact ⟨h0, h1⟩
  have hmom : TauCeti.HasFiniteMoment p
      ((⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded a (Metric.isBounded_Icc a b)
      (ae_iff.mpr hcompl)
  mk (TauCeti.WassersteinSpace.mk
    (⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩ : ProbabilityMeasure ℝ)
    hmom) <| by
    rw [mem_wassersteinIccSet_iff,
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ hmom)]
    exact hcompl

private lemma toMeasure_ofIsCdf {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (h0 : ∀ u < a, F u = 0) (h1 : F b = 1) :
    (ofIsCdf (p := p) hF h0 h1).toMeasure = hF.toStieltjesFunction.measure :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk
    (⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩ : ProbabilityMeasure ℝ) _)

/-- The cumulative distribution function of `WassersteinIcc.ofIsCdf hF h0 h1` recovers `F`. -/
@[simp]
theorem cdf_ofIsCdf {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) (h0 : ∀ u < a, F u = 0)
    (h1 : F b = 1) : (ofIsCdf (p := p) hF h0 h1).cdf = F := by
  rw [cdf_def, toMeasure_ofIsCdf]; exact hF.cdf_measure

/-- The quantile function of `WassersteinIcc.ofIsCdf hF h0 h1` recovers
`ProbabilityTheory.genInvCdf F`. -/
@[simp]
theorem quantile_ofIsCdf {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) (h0 : ∀ u < a, F u = 0)
    (h1 : F b = 1) : (ofIsCdf (p := p) hF h0 h1).quantile = ProbabilityTheory.genInvCdf F := by
  ext u; rw [quantile_apply, toMeasure_ofIsCdf]; exact hF.quantile_measure u

/-- The Dirac point mass at `x ∈ Set.Icc a b` as an element of `MeasureTheory.WassersteinIcc p a b`.
-/
def dirac (x : ℝ) (hx : x ∈ Set.Icc a b) : WassersteinIcc p a b :=
  have hmom : TauCeti.HasFiniteMoment p ((diracProba x : ProbabilityMeasure ℝ) : Measure ℝ) := by
    simpa only [diracProba, ProbabilityMeasure.coe_mk] using TauCeti.hasFiniteMoment_dirac p x
  mk (TauCeti.WassersteinSpace.mk (diracProba x) hmom) <| by
    rw [mem_wassersteinIccSet_iff, TauCeti.WassersteinSpace.coe_mk]
    have hdir : ((diracProba x : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac x := rfl
    rw [hdir, Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hx]

@[simp]
theorem toMeasure_dirac (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (dirac (p := p) x hx).toMeasure = Measure.dirac x := by
  dsimp only [toMeasure, toProbabilityMeasure, toWassersteinSpace, dirac, mk]
  rw [TauCeti.WassersteinSpace.coe_mk]; rfl

@[simp]
theorem cdf_dirac (x : ℝ) (hx : x ∈ Set.Icc a b) (u : ℝ) :
    (dirac (p := p) x hx).cdf u = if x ≤ u then 1 else 0 := by
  rw [cdf_apply, toMeasure_dirac, TauCeti.Probability.cdf_dirac]

/-- Quantile function of `WassersteinIcc.dirac x hx` on `Set.Ioc 0 1`. -/
theorem quantile_dirac (x : ℝ) (hx : x ∈ Set.Icc a b) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (dirac (p := p) x hx).quantile t = x := by
  rw [quantile_apply, toMeasure_dirac, Measure.quantile_dirac x ht0 ht1]

/-- Whenever `a ≤ b`, `MeasureTheory.WassersteinIcc p a b` is nonempty. -/
theorem nonempty_of_le (hab : a ≤ b) : Nonempty (WassersteinIcc p a b) :=
  ⟨dirac a ⟨le_rfl, hab⟩⟩

private lemma cond_volume_Icc_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond volume (Set.Icc a b) = TauCeti.Probability.uniformMeasure a b := by
  refine Measure.ext fun s _ ↦ ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, TauCeti.Probability.uniformMeasure_apply,
    Real.volume_Icc, inter_comm]
  congr 1
  exact measure_congr (EventuallyEqSet.inter .rfl (Ioc_ae_eq_Icc (μ := volume)).symm)

/-- The normalized Lebesgue uniform probability measure on `Set.Icc a b` (`a < b`) as an element
of `MeasureTheory.WassersteinIcc p a b`. -/
def uniform (hab : a < b) : WassersteinIcc p a b :=
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc a b)) :=
    cond_isProbabilityMeasure_of_finite (by rw [Real.volume_Icc]; simpa using hab)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hae : ∀ᵐ x ∂ProbabilityTheory.cond volume (Set.Icc a b), x ∈ Set.Icc a b :=
    ae_cond_mem measurableSet_Icc
  have hmom : TauCeti.HasFiniteMoment p
      ((⟨ProbabilityTheory.cond volume (Set.Icc a b), hprob⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded a (Metric.isBounded_Icc a b) hae
  mk (TauCeti.WassersteinSpace.mk
    (⟨ProbabilityTheory.cond volume (Set.Icc a b), hprob⟩ : ProbabilityMeasure ℝ) hmom) <| by
    rw [mem_wassersteinIccSet_iff_ae,
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ hmom)]
    exact hae

/-- Underlying Borel measure of `WassersteinIcc.uniform` as `ProbabilityTheory.cond volume`. -/
theorem toMeasure_uniform (hab : a < b) :
    (uniform (p := p) hab).toMeasure = ProbabilityTheory.cond volume (Set.Icc a b) :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk
    (⟨ProbabilityTheory.cond volume (Set.Icc a b), _⟩ : ProbabilityMeasure ℝ) _)

private theorem toMeasure_uniform_eq_uniformMeasure (hab : a < b) :
    (uniform (p := p) hab).toMeasure = TauCeti.Probability.uniformMeasure a b :=
  (toMeasure_uniform hab).trans (cond_volume_Icc_eq_uniformMeasure a b)

/-- Cumulative distribution function of `WassersteinIcc.uniform`. -/
theorem cdf_uniform (hab : a < b) (x : ℝ) :
    (uniform (p := p) hab).cdf x =
      if x ≤ a then 0 else if b ≤ x then 1 else (x - a) / (b - a) := by
  rw [cdf_apply, toMeasure_uniform_eq_uniformMeasure, TauCeti.Probability.cdf_uniformMeasure hab]

/-- Interior quantile function of `WassersteinIcc.uniform`. -/
theorem quantile_uniform (hab : a < b) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (uniform (p := p) hab).quantile t = a + (b - a) * t := by
  rw [quantile_apply, toMeasure_uniform_eq_uniformMeasure,
    TauCeti.Probability.quantile_uniformMeasure hab ht]

end Constructors

/-! ### 3. Quadratic Wasserstein `intervalIntegral` identity on `(0, 1)` -/

section L2IntervalIntegral

variable {a b : ℝ}

/-- For any two laws `μ, ν : WassersteinIcc 2 a b`, `(μ.quantile t - ν.quantile t) ^ 2` is
interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_quantile_sub_sq (μ ν : WassersteinIcc 2 a b) :
    IntervalIntegrable (fun t ↦ (μ.quantile t - ν.quantile t) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := (b - a) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
    ((μ.measurable_quantile.sub ν.measurable_quantile).pow_const 2).aestronglyMeasurable ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
  have hμt := μ.quantile_mem_Icc ht
  have hνt := ν.quantile_mem_Icc ht
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (μ.quantile t - ν.quantile t)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_sub_le_iff.mpr ⟨by linarith [hμt.2, hνt.1], by linarith [hνt.2, hμt.1]⟩) 2

/-- Squared $W_2$ distance on `MeasureTheory.WassersteinIcc 2 a b` as the $L^2(0, 1)$ interval
integral of the difference of quantile functions. -/
theorem dist_sq_eq_intervalIntegral (μ ν : WassersteinIcc 2 a b) :
    dist μ ν ^ 2 = ∫ t in (0 : ℝ)..1, (μ.quantile t - ν.quantile t) ^ 2 := by
  have hne : TauCeti.wassersteinEDist 2 μ.toMeasure ν.toMeasure ≠ ⊤ :=
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (μ : TauCeti.WassersteinSpace 2 ℝ) (ν : TauCeti.WassersteinSpace 2 ℝ)
  have hdist_eq : ENNReal.ofReal (dist μ ν ^ 2) =
      TauCeti.wassersteinEDist 2 μ.toMeasure ν.toMeasure ^ (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.ofReal_pow dist_nonneg, dist_def, TauCeti.WassersteinSpace.dist_def,
      ← toProbabilityMeasure_def, ← toProbabilityMeasure_def, ← toMeasure_def, ← toMeasure_def,
      ENNReal.ofReal_toReal hne, ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)] at hdist_eq
  have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile t‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((μ.quantile t - ν.quantile t) ^ 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact lintegral_congr fun t ↦ by
      rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have hint_eq : ENNReal.ofReal (∫ t in (0 : ℝ)..1, (μ.quantile t - ν.quantile t) ^ 2) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((μ.quantile t - ν.quantile t) ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_quantile_sub_sq μ ν)) (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)).mp
    (hdist_eq.trans (hcongr.trans hint_eq.symm))

/-- $W_2$ distance on `MeasureTheory.WassersteinIcc 2 a b` as the square root of the $L^2(0, 1)$
interval integral of the difference of quantile functions. -/
theorem dist_eq_sqrt_intervalIntegral (μ ν : WassersteinIcc 2 a b) :
    dist μ ν = √(∫ t in (0 : ℝ)..1, (μ.quantile t - ν.quantile t) ^ 2) := by
  rw [← dist_sq_eq_intervalIntegral, Real.sqrt_sq dist_nonneg]

end L2IntervalIntegral

end WassersteinIcc

/-! ### 4. Monotone quantile $L^2$ covering bounds, total boundedness, and entropy integrability -/

section QuantileCovering

private def stepCdf (a b : ℝ) (K : ℕ) (hK : 0 < K) (m : Fin K → Fin (K ^ 2 + 1))
    (u : ℝ) : ℝ :=
  if u < a then 0 else if b ≤ u then 1 else
    let j : ℕ := min (Nat.floor ((u - a) / (b - a) * K)) (K - 1)
    (m ⟨j, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK one_pos)⟩ : ℝ) / (K : ℝ) ^ 2

private lemma stepCdf_of_lt (a b : ℝ) {K : ℕ} (hK : 0 < K) (m : Fin K → Fin (K ^ 2 + 1))
    {u : ℝ} (hu : u < a) : stepCdf a b K hK m u = 0 := by simp [stepCdf, hu]

private lemma stepCdf_of_le {a b : ℝ} (hab : a ≤ b) {K : ℕ} (hK : 0 < K)
    (m : Fin K → Fin (K ^ 2 + 1)) {u : ℝ} (hu : b ≤ u) : stepCdf a b K hK m u = 1 := by
  simp [stepCdf, not_lt.mpr (hab.trans hu), hu]

private lemma stepCdf_of_mem_Ico {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (m : Fin K → Fin (K ^ 2 + 1)) {u : ℝ} (hua : a ≤ u) (hub : u < b) :
    let j := Nat.floor ((u - a) / (b - a) * K)
    ∃ hj : j < K, stepCdf a b K hK m u = (m ⟨j, hj⟩ : ℝ) / (K : ℝ) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hj : Nat.floor ((u - a) / (b - a) * K) < K :=
    (Nat.floor_lt (mul_nonneg (div_nonneg (sub_nonneg.mpr hua) hba.le) hKpos.le)).mpr <| by
      have hfrac : (u - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
      nlinarith
  refine ⟨hj, ?_⟩
  have hfin : (⟨min (Nat.floor ((u - a) / (b - a) * K)) (K - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK one_pos)⟩ : Fin K) =
      ⟨Nat.floor ((u - a) / (b - a) * K), hj⟩ :=
    Fin.ext (min_eq_left (Nat.le_pred_of_lt hj))
  dsimp only [stepCdf]
  rw [ite_eq_right (not_lt.mpr hua), ite_eq_right (not_le.mpr hub), hfin]

private lemma stepCdf_grid {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    (m : Fin K → Fin (K ^ 2 + 1)) (j : Fin K) :
    stepCdf a b K hK m (a + (j : ℝ) / (K : ℝ) * (b - a)) = (m j : ℝ) / (K : ℝ) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hge : a ≤ a + (j : ℝ) / (K : ℝ) * (b - a) := by
    linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg j.val) hKpos.le) hba.le]
  have hlt : a + (j : ℝ) / (K : ℝ) * (b - a) < b := by
    have hj : (j : ℝ) / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (by exact_mod_cast j.isLt)
    nlinarith
  obtain ⟨_, heq⟩ := stepCdf_of_mem_Ico hab hK m hge hlt
  have hfl : Nat.floor ((a + (j : ℝ) / (K : ℝ) * (b - a) - a) / (b - a) * K) = j.val := by
    rw [show (a + (j : ℝ) / (K : ℝ) * (b - a) - a) / (b - a) * K = (j : ℝ) by
      field_simp [hba.ne', hKpos.ne']; ring, Nat.floor_natCast]
  rw [heq, congrArg m (Fin.ext hfl)]

private lemma stepCdf_nonneg {a b : ℝ} {K : ℕ} (hK : 0 < K) (m : Fin K → Fin (K ^ 2 + 1))
    (u : ℝ) : 0 ≤ stepCdf a b K hK m u := by
  dsimp only [stepCdf]; split_ifs <;> [exact le_rfl; exact zero_le_one; positivity]

private lemma stepCdf_le_one {a b : ℝ} {K : ℕ} (hK : 0 < K) (m : Fin K → Fin (K ^ 2 + 1))
    (u : ℝ) : stepCdf a b K hK m u ≤ 1 := by
  dsimp only [stepCdf]; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ (Fin.isLt _)) (by positivity)

private lemma isCdf_stepCdf {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {m : Fin K → Fin (K ^ 2 + 1)} (hm : Monotone m) :
    ProbabilityTheory.IsCdf (stepCdf a b K hK m) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · rcases lt_or_ge u₁ a with hu₁ | hu₁
    · rw [stepCdf_of_lt a b hK m hu₁]; exact stepCdf_nonneg hK m u₂
    · rcases le_or_gt b u₂ with hu₂ | hu₂
      · rw [stepCdf_of_le hab.le hK m hu₂]; exact stepCdf_le_one hK m u₁
      · obtain ⟨_, h1⟩ := stepCdf_of_mem_Ico hab hK m hu₁ (hu.trans_lt hu₂)
        obtain ⟨_, h2⟩ := stepCdf_of_mem_Ico hab hK m (hu₁.trans hu) hu₂
        rw [h1, h2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hm (Fin.mk_le_mk.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (sub_le_sub_right hu a) hba.le) hKpos.le)))
  · rcases lt_or_ge u a with hua | hua
    · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hua)] with v hv
      exact (stepCdf_of_lt a b hK m hv).trans (stepCdf_of_lt a b hK m hua).symm
    · rcases le_or_gt b u with hub | hub
      · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (stepCdf_of_le hab.le hK m (hub.trans hv)).trans (stepCdf_of_le hab.le hK m hub).symm
      · obtain ⟨hj, hu_eq⟩ := stepCdf_of_mem_Ico hab hK m hua hub
        let j : ℕ := Nat.floor ((u - a) / (b - a) * K)
        let u_hi : ℝ := a + ((j : ℝ) + 1) / (K : ℝ) * (b - a)
        have hu_lt_hi : u < u_hi := by
          have hlt := Nat.lt_floor_add_one ((u - a) / (b - a) * K)
          change (u - a) / (b - a) * K < (j : ℝ) + 1 at hlt
          linarith [(div_lt_iff₀ hba).mp ((lt_div_iff₀ hKpos).mpr hlt)]
        have hi_le_b : u_hi ≤ b := by
          have hjdiv : ((j : ℝ) + 1) / K ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast hj)
          dsimp only [u_hi]; nlinarith
        refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
        filter_upwards [Ico_mem_nhdsGE hu_lt_hi] with v hv
        obtain ⟨hjv, hv_eq⟩ := stepCdf_of_mem_Ico hab hK m (hua.trans hv.1) (hv.2.trans_le hi_le_b)
        have hv_fl : Nat.floor ((v - a) / (b - a) * K) = j :=
          (Nat.floor_eq_iff (mul_nonneg (div_nonneg (sub_nonneg.mpr (hua.trans hv.1))
            hba.le) hKpos.le)).mpr
            ⟨(Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hua) hba.le) hKpos.le)).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (sub_le_sub_right hv.1 a) hba.le) hKpos.le),
              (lt_div_iff₀ hKpos).mp ((div_lt_iff₀ hba).mpr
                (by dsimp only [u_hi] at hv; linarith [hv.2]))⟩
        rw [hv_eq, hu_eq, (Fin.ext hv_fl : (⟨Nat.floor ((v - a) / (b - a) * K), hjv⟩ : Fin K) =
          ⟨j, hj⟩)]
  · exact tendsto_const_nhds.congr' (eventually_lt_atBot a |>.mono fun u hu ↦
      (stepCdf_of_lt a b hK m hu).symm)
  · exact tendsto_const_nhds.congr' (eventually_ge_atTop b |>.mono fun u hu ↦
      (stepCdf_of_le hab.le hK m hu).symm)

private def stepCdfIndex (a b : ℝ) (K : ℕ) (μ : WassersteinIcc 2 a b) :
    Fin K → Fin (K ^ 2 + 1) := fun j ↦
  ⟨Nat.floor ((K : ℝ) ^ 2 * μ.cdf (a + (j : ℝ) / (K : ℝ) * (b - a))),
    Nat.lt_succ_of_le (Nat.floor_le_of_le <|
      (mul_le_of_le_one_right (by positivity) (μ.isCdf_cdf.le_one _)).trans_eq
        (Nat.cast_pow K 2).symm)⟩

private lemma monotone_stepCdfIndex {a b : ℝ} (hab : a < b) (K : ℕ) (μ : WassersteinIcc 2 a b) :
    Monotone (stepCdfIndex a b K μ) := fun j₁ j₂ hj ↦
  Fin.mk_le_mk.mpr <| Nat.floor_mono <| mul_le_mul_of_nonneg_left (μ.isCdf_cdf.monotone <| by
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hj' : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast Fin.le_iff_val_le_val.mp hj
    gcongr) (by positivity)

private lemma monotone_count_lt_iff {K : ℕ} {m : Fin K → Fin (K ^ 2 + 1)} (hm : Monotone m)
    (k : ℕ) (j : Fin K) :
    j.val < (Finset.univ.filter fun i : Fin K ↦ (m i : ℕ) < k).card ↔ (m j : ℕ) < k := by
  constructor
  · intro hlt; by_contra! hge
    have hsub : (Finset.univ.filter fun i : Fin K ↦ (m i : ℕ) < k) ⊆
        Finset.univ.filter fun i : Fin K ↦ i.val < j.val := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra! hij
      exact absurd (hge.trans (Fin.le_iff_val_le_val.mp (hm (Fin.mk_le_mk.mpr hij))))
        (not_le.mpr hi)
    have hcard : (Finset.univ.filter fun i : Fin K ↦ i.val < j.val).card = j.val := by
      rw [show (Finset.univ.filter fun i : Fin K ↦ i.val < j.val) = Finset.Iio j from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl]
      exact Fin.card_Iio j
    exact absurd ((Finset.card_le_card hsub).trans_eq hcard) (not_le.mpr hlt)
  · intro hlt
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin K ↦ (m i : ℕ) < k := fun i hi ↦ by
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Fin.le_iff_val_le_val.mp (hm hi)).trans_lt hlt
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega

private lemma l2_dist_stepCdf_lt {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (μ : WassersteinIcc 2 a b) :
    let K : ℕ := Nat.floor (2 * (b - a) / r) + 1
    have hK : 0 < K := Nat.succ_pos _
    let m : Fin K → Fin (K ^ 2 + 1) := stepCdfIndex a b K μ
    let ν : WassersteinIcc 2 a b :=
      WassersteinIcc.ofIsCdf (isCdf_stepCdf hab hK (monotone_stepCdfIndex hab K μ))
        (fun _ hu ↦ stepCdf_of_lt a b hK m hu) (stepCdf_of_le hab.le hK m le_rfl)
    dist μ ν < r := by
  intro K hK m ν
  let hm : Monotone m := monotone_stepCdfIndex hab K μ
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hcdf_le : ∀ u : ℝ, ν.cdf u ≤ μ.cdf u := fun u ↦ by
    rw [WassersteinIcc.cdf_ofIsCdf]
    rcases lt_or_ge u a with hua | hua
    · rw [stepCdf_of_lt a b hK m hua]; exact μ.isCdf_cdf.nonneg u
    · rcases le_or_gt b u with hub | hub
      · rw [stepCdf_of_le hab.le hK m hub, ← μ.cdf_right_eq_one]; exact μ.isCdf_cdf.monotone hub
      · obtain ⟨hj, heq⟩ := stepCdf_of_mem_Ico hab hK m hua hub
        rw [heq]
        let j : ℕ := Nat.floor ((u - a) / (b - a) * K)
        have hxj_le : a + (j : ℝ) / (K : ℝ) * (b - a) ≤ u := by
          have hfl := Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hua) hba.le) hKpos.le)
          change (j : ℝ) ≤ (u - a) / (b - a) * K at hfl
          linarith [(le_div_iff₀ hba).mp ((div_le_iff₀ hKpos).mpr hfl)]
        have hfl_le : (m ⟨j, hj⟩ : ℝ) ≤ (K : ℝ) ^ 2 * μ.cdf (a + (j : ℝ) / (K : ℝ) * (b - a)) :=
          Nat.floor_le (mul_nonneg hK2pos.le (μ.isCdf_cdf.nonneg _))
        exact (div_le_div_of_nonneg_right hfl_le hK2pos.le).trans_eq
          (mul_div_cancel_left₀ _ hK2pos.ne') |>.trans (μ.isCdf_cdf.monotone hxj_le)
  have hq_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ.quantile t ≤ ν.quantile t := fun t ht ↦
    (Measure.cdf_le_iff_quantile_le μ.toMeasure ν.toMeasure).mp hcdf_le t ht.1 ht.2
  let c : ℕ → ℕ := fun k ↦ (Finset.univ.filter fun j : Fin K ↦ (m j : ℕ) < k).card
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) / (K : ℝ) * (b - a)
  have hc0 : c 0 = 0 := by simp [c]
  have hcK : c (K ^ 2) ≤ K := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
  have hc_mono : Monotone c := fun _ _ hk ↦ Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans_le hk
  have hpt : ∀ s < K ^ 2, ∀ t ∈ Set.Ioo ((s : ℝ) / (K : ℝ) ^ 2) ((s + 1 : ℝ) / (K : ℝ) ^ 2),
      (μ.quantile t - ν.quantile t) ^ 2 ≤
        (((c (s + 1) - c s : ℕ) : ℝ) + 1) ^ 2 * ((b - a) / (K : ℝ)) ^ 2 := by
    intro s hs t ht
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
    have ht1 : t < 1 := ht.2.trans_le <| (div_le_one hK2pos).mpr <| by exact_mod_cast hs
    have hν_ub : ν.quantile t ≤ x (c (s + 1)) := by
      by_cases hj1 : c (s + 1) = K
      · rw [hj1, show x K = b by dsimp only [x]; field_simp [hKpos.ne']; ring]
        exact (ν.quantile_mem_Icc ⟨ht0, ht1⟩).2
      · have hj1_lt : c (s + 1) < K :=
          lt_of_le_of_ne ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)) hj1
        have hms : s + 1 ≤ (m ⟨c (s + 1), hj1_lt⟩ : ℕ) := by
          by_contra! hlt
          exact lt_irrefl (c (s + 1))
            ((monotone_count_lt_iff hm (s + 1) ⟨c (s + 1), hj1_lt⟩).mpr hlt)
        refine (Measure.quantile_le_iff ν.toMeasure ht0 ht1).mpr ?_
        rw [← WassersteinIcc.cdf_apply, WassersteinIcc.cdf_ofIsCdf]
        change t ≤ stepCdf a b K hK m (a + (c (s + 1) : ℝ) / (K : ℝ) * (b - a))
        rw [stepCdf_grid hab hK m ⟨c (s + 1), hj1_lt⟩]
        exact ht.2.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hms) hK2pos.le)
    have hμ_lb : (if c s = 0 then a else x (c s - 1)) ≤ μ.quantile t := by
      split_ifs with hcs0
      · exact (μ.quantile_mem_Icc ⟨ht0, ht1⟩).1
      · have hj0_lt : c s - 1 < K := lt_of_lt_of_le (Nat.pred_lt hcs0)
          ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin K))
        have hms : Nat.floor ((K : ℝ) ^ 2 * μ.cdf (x (c s - 1))) + 1 ≤ s :=
          (monotone_count_lt_iff hm s ⟨c s - 1, hj0_lt⟩).mp (Nat.pred_lt hcs0)
        exact ((Measure.lt_quantile_iff μ.toMeasure ht0 ht1).mpr
          (((lt_div_iff₀' hK2pos).mpr
            ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hms))).trans ht.1)).le
    have hdiff_le : ν.quantile t - μ.quantile t ≤
        (((c (s + 1) - c s : ℕ) : ℝ) + 1) * ((b - a) / (K : ℝ)) := by
      rw [Nat.cast_sub (hc_mono (Nat.le_succ s))]
      split_ifs at hμ_lb with hcs0
      · have hx0 : x (c (s + 1)) - a = (c (s + 1) : ℝ) * ((b - a) / (K : ℝ)) := by
          dsimp only [x]; ring
        have hcs0' : (c s : ℝ) = 0 := by exact_mod_cast hcs0
        exact (show ν.quantile t - μ.quantile t ≤ (c (s + 1) : ℝ) * ((b - a) / (K : ℝ)) by
          linarith).trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hba.le hKpos.le))
      · have hx_diff : x (c (s + 1)) - x (c s - 1) =
            ((c (s + 1) : ℝ) - (c s : ℝ) + 1) * ((b - a) / (K : ℝ)) := by
          dsimp only [x]; rw [Nat.cast_sub (Nat.pos_of_ne_zero hcs0), Nat.cast_one]; ring
        linarith
    rw [← neg_sub (ν.quantile t) (μ.quantile t), neg_sq, ← sq_abs (ν.quantile t - μ.quantile t)]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_of_nonneg (sub_nonneg.mpr (hq_le t ⟨ht0, ht1⟩))).trans_le hdiff_le) 2).trans_eq
      (mul_pow _ _ _)
  let f : ℕ → ℝ := fun s ↦ (s : ℝ) / (K : ℝ) ^ 2
  have hint_step : ∀ s < K ^ 2, IntervalIntegrable
      (fun t ↦ (μ.quantile t - ν.quantile t) ^ 2) volume (f s) (f (s + 1)) := fun s hs ↦
    (WassersteinIcc.intervalIntegrable_quantile_sub_sq μ ν).mono_set <| by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (div_le_div_of_nonneg_right (by norm_num) hK2pos.le)]
      exact Set.Icc_subset_Icc (by positivity) ((div_le_one hK2pos).mpr (by exact_mod_cast hs))
  have hsum_int : dist μ ν ^ 2 = ∑ s ∈ Finset.range (K ^ 2),
      ∫ t in (f s)..(f (s + 1)), (μ.quantile t - ν.quantile t) ^ 2 := by
    rw [WassersteinIcc.dist_sq_eq_intervalIntegral, ← show f 0 = 0 by simp [f],
      ← show f (K ^ 2) = 1 by dsimp only [f]; rw [Nat.cast_pow, div_self hK2pos.ne'],
      ← intervalIntegral.sum_integral_adjacent_intervals hint_step]
  have hbin_le : ∀ s ∈ Finset.range (K ^ 2),
      ∫ t in (f s)..(f (s + 1)), (μ.quantile t - ν.quantile t) ^ 2 ≤
        (1 / (K : ℝ) ^ 2) *
          ((((c (s + 1) - c s : ℕ) : ℝ) + 1) ^ 2 * ((b - a) / (K : ℝ)) ^ 2) := fun s hs ↦ by
    have hs' : s < K ^ 2 := Finset.mem_range.mp hs
    have hle : f s ≤ f (s + 1) := div_le_div_of_nonneg_right (by norm_num) hK2pos.le
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc ∫ t in Set.Ioo (f s) (f (s + 1)), (μ.quantile t - ν.quantile t) ^ 2
      _ ≤ ∫ _ in Set.Ioo (f s) (f (s + 1)),
            (((c (s + 1) - c s : ℕ) : ℝ) + 1) ^ 2 * ((b - a) / (K : ℝ)) ^ 2 :=
          MeasureTheory.setIntegral_mono_on
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
              (hint_step s hs')).mono_set Ioo_subset_Ioc_self)
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
            fun t ht ↦ hpt s hs' t (by simpa [f] using ht)
      _ = (1 / (K : ℝ) ^ 2) *
            ((((c (s + 1) - c s : ℕ) : ℝ) + 1) ^ 2 * ((b - a) / (K : ℝ)) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
            show f (s + 1) - f s = 1 / (K : ℝ) ^ 2 by dsimp only [f]; push_cast; ring,
            ENNReal.toReal_ofReal (by positivity)]
  let d : ℕ → ℝ := fun s ↦ ((c (s + 1) - c s : ℕ) : ℝ)
  have hd_sum : ∑ s ∈ Finset.range (K ^ 2), d s ≤ (K : ℝ) := by
    simp_rw [show ∀ s, d s = (c (s + 1) : ℝ) - (c s : ℝ) from fun s ↦
      Nat.cast_sub (hc_mono (Nat.le_succ s))]
    rw [Finset.sum_range_sub (fun k ↦ (c k : ℝ)) (K ^ 2), hc0, Nat.cast_zero, sub_zero]
    exact_mod_cast hcK
  have hd_sq_sum : ∑ s ∈ Finset.range (K ^ 2), d s ^ 2 ≤ (K : ℝ) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ Nat.cast_nonneg _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ Nat.cast_nonneg _) hd_sum 2)
  have hcomb : ∑ s ∈ Finset.range (K ^ 2), (d s + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
    simp_rw [show ∀ s, (d s + 1) ^ 2 = d s ^ 2 + 2 * d s + 1 from fun s ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith [show (K : ℝ) ≤ (K : ℝ) ^ 2 by nlinarith]
  have hsq_le : dist μ ν ^ 2 ≤ (2 * (b - a) / (K : ℝ)) ^ 2 := by
    rw [hsum_int]
    calc ∑ s ∈ Finset.range (K ^ 2),
            ∫ t in (f s)..(f (s + 1)), (μ.quantile t - ν.quantile t) ^ 2
      _ ≤ ((1 / (K : ℝ) ^ 2) * ((b - a) / (K : ℝ)) ^ 2) *
            ∑ s ∈ Finset.range (K ^ 2), (d s + 1) ^ 2 := by
          rw [Finset.mul_sum]; refine (Finset.sum_le_sum hbin_le).trans_eq ?_
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ((1 / (K : ℝ) ^ 2) * ((b - a) / (K : ℝ)) ^ 2) * (4 * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (2 * (b - a) / (K : ℝ)) ^ 2 := by field_simp [hKpos.ne']; ring
  have hlt_r : 2 * (b - a) / (K : ℝ) < r :=
    (div_lt_iff₀ hKpos).mpr (((div_lt_iff₀ hr).mp (by
      simpa [K] using Nat.lt_floor_add_one (2 * (b - a) / r))).trans_eq (mul_comm (K : ℝ) r))
  exact lt_of_pow_lt_pow_left₀ 2 hr.le
    (hsq_le.trans_lt (pow_lt_pow_left₀ hlt_r (by positivity) two_ne_zero))

/-- **Monotone quantile $L^2$ open-ball covering bound.** On `WassersteinIcc 2 a b`, the open
`r`-ball covering number (`0 < r`) is at most `(K ^ 2 + 1) ^ K` with
`K = Nat.floor (2 * (b - a) / r) + 1`. -/
theorem openCoveringNumber_univ_wassersteinIcc_le (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.openCoveringNumber (Set.univ : Set (WassersteinIcc 2 a b)) r ≤
      ((((Nat.floor (2 * (b - a) / r) + 1) ^ 2 + 1) ^
        (Nat.floor (2 * (b - a) / r) + 1) : ℕ) : ℕ∞) := by
  classical
  rcases lt_or_ge b a with hba | hab
  · rw [Set.univ_eq_empty_iff.mpr (WassersteinIcc.isEmpty_of_lt hba),
      Metric.openCoveringNumber_empty]
    exact bot_le
  let K : ℕ := Nat.floor (2 * (b - a) / r) + 1
  have hK : 0 < K := Nat.succ_pos _
  rcases eq_or_lt_of_le hab with rfl | hab'
  · let s : Finset (WassersteinIcc 2 a a) :=
      {WassersteinIcc.dirac a (Set.left_mem_Icc.mpr le_rfl)}
    have hcov : (Set.univ : Set (WassersteinIcc 2 a a)) ⊆ ⋃ μ ∈ s, Metric.ball μ r := fun μ _ ↦ by
      refine mem_iUnion₂.mpr ⟨WassersteinIcc.dirac a (Set.left_mem_Icc.mpr le_rfl),
        Finset.mem_singleton_self _, ?_⟩
      have hdist : dist μ (WassersteinIcc.dirac a (Set.left_mem_Icc.mpr le_rfl)) = 0 := by
        rw [WassersteinIcc.dist_eq_sqrt_intervalIntegral]
        have hzero : ∫ t in (0 : ℝ)..1,
            (μ.quantile t -
              (WassersteinIcc.dirac (p := 2) a
                (Set.left_mem_Icc.mpr le_rfl)).quantile t) ^ 2 = 0 := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          have hμt := μ.quantile_mem_Icc ht
          rw [le_antisymm hμt.2 hμt.1, WassersteinIcc.quantile_dirac _ _ ht.1 ht.2.le,
            sub_self, zero_pow two_ne_zero]
        rw [hzero, Real.sqrt_zero]
      simpa [Metric.mem_ball, hdist] using hr
    refine (Metric.openCoveringNumber_le_card_of_cover hcov).trans ?_
    have hs : s.card = 1 := Finset.card_singleton _
    exact_mod_cast hs ▸ Nat.one_le_pow K (K ^ 2 + 1) (Nat.succ_pos _)
  · let monFuns : Finset (Fin K → Fin (K ^ 2 + 1)) :=
      Finset.univ.filter fun m : Fin K → Fin (K ^ 2 + 1) ↦ Monotone m
    let center : (Fin K → Fin (K ^ 2 + 1)) → WassersteinIcc 2 a b := fun m ↦
      if hm : Monotone m then
        WassersteinIcc.ofIsCdf (isCdf_stepCdf hab' hK hm)
          (fun _ hu ↦ stepCdf_of_lt a b hK m hu) (stepCdf_of_le hab'.le hK m le_rfl)
      else WassersteinIcc.dirac a ⟨le_rfl, hab'.le⟩
    let s : Finset (WassersteinIcc 2 a b) := monFuns.image center
    have hcov : (Set.univ : Set (WassersteinIcc 2 a b)) ⊆ ⋃ ν ∈ s, Metric.ball ν r := fun μ _ ↦ by
      let m := stepCdfIndex a b K μ
      have hm : Monotone m := monotone_stepCdfIndex hab' K μ
      have hc_eq : center m =
          WassersteinIcc.ofIsCdf (isCdf_stepCdf hab' hK hm)
            (fun _ hu ↦ stepCdf_of_lt a b hK m hu) (stepCdf_of_le hab'.le hK m le_rfl) := by
        simp only [center, hm, ↓reduceDIte]
      refine mem_iUnion₂.mpr ⟨center m, Finset.mem_image_of_mem center
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩), ?_⟩
      rw [Metric.mem_ball, hc_eq]
      exact l2_dist_stepCdf_lt hab' hr μ
    have hcard : s.card ≤ (K ^ 2 + 1) ^ K :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact (Metric.openCoveringNumber_le_card_of_cover hcov).trans (by exact_mod_cast hcard)

/-- Every compact-interval quadratic Wasserstein space `MeasureTheory.WassersteinIcc 2 a b` is
totally bounded. -/
theorem totallyBounded_univ_wassersteinIcc (a b : ℝ) :
    TotallyBounded (Set.univ : Set (WassersteinIcc 2 a b)) :=
  Metric.totallyBounded_iff_forall_openCoveringNumber_lt_top.mpr fun _ hr ↦
    (openCoveringNumber_univ_wassersteinIcc_le a b hr).trans_lt (ENat.natCast_lt_top _)

/-- The subset `MeasureTheory.wassersteinIccSet 2 a b` of `TauCeti.WassersteinSpace 2 ℝ` is
totally bounded. -/
theorem totallyBounded_wassersteinIccSet (a b : ℝ) :
    TotallyBounded (wassersteinIccSet 2 a b) := by
  have himg : (WassersteinIcc.toWassersteinSpace ''
      (Set.univ : Set (WassersteinIcc 2 a b))) = wassersteinIccSet 2 a b := by
    ext μ; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨ν, hν⟩ ↦ hν ▸ ν.mem,
      fun hμ ↦ ⟨WassersteinIcc.mk μ hμ, WassersteinIcc.coe_mk μ hμ⟩⟩
  rw [← himg]
  exact (totallyBounded_univ_wassersteinIcc a b).image
    WassersteinIcc.isometry_toWassersteinSpace.uniformContinuous

/-- Every subset `S` of `MeasureTheory.WassersteinIcc 2 a b` is totally bounded. -/
theorem totallyBounded_of_wassersteinIcc {a b : ℝ} (S : Set (WassersteinIcc 2 a b)) :
    TotallyBounded S := (totallyBounded_univ_wassersteinIcc a b).subset (Set.subset_univ S)

/-- Quantitative internal open-ball covering bound for any subset `S : Set (WassersteinIcc 2 a b)`
at radius `0 < r`: `Metric.internalOpenCoveringNumber S r ≤ (K ^ 2 + 1) ^ K` with
`K = Nat.floor (4 * (b - a) / r) + 1`. -/
theorem internalOpenCoveringNumber_wassersteinIcc_subset_le {a b : ℝ}
    (S : Set (WassersteinIcc 2 a b)) {r : ℝ} (hr : 0 < r) :
    Metric.internalOpenCoveringNumber S r ≤
      ((((Nat.floor (4 * (b - a) / r) + 1) ^ 2 + 1) ^
        (Nat.floor (4 * (b - a) / r) + 1) : ℕ) : ℕ∞) := by
  have h3 := openCoveringNumber_univ_wassersteinIcc_le a b (half_pos hr)
  rw [show 2 * (b - a) / (r / 2) = 4 * (b - a) / r by ring] at h3
  exact ((Metric.internalOpenCoveringNumber_le_openCoveringNumber_half (A := S) (ρ := r)).trans
    (Metric.openCoveringNumber_mono_set (Set.subset_univ S) (ρ := r / 2))).trans h3

private lemma log_le_four_mul_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (1 / 4 : ℝ))
  rw [Real.log_rpow hy] at h1; linarith

private lemma localEntropyIntegrand_wassersteinIcc_le {a b δ ε : ℝ}
    {S : Set (WassersteinIcc 2 a b)} (hS : S.Nonempty) (hδ : 0 < δ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    let M : ℝ := 4 * (b - a) / δ + 1
    Metric.localEntropyIntegrand S (δ * ε) ≤
      √(1 + 4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ)) * ε ^ (-(3 / 4 : ℝ)) := by
  intro M
  have hba : 0 ≤ b - a := sub_nonneg.mpr hS.some.le
  have hM : 1 ≤ M := by
    dsimp only [M]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hba) hδ.le]
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hδε : 0 < δ * ε := mul_pos hδ hε.1
  have hcov := internalOpenCoveringNumber_wassersteinIcc_subset_le S hδε
  have hpos_cov : (0 : ℝ) < (Metric.internalOpenCoveringNumber S (δ * ε)).toNat :=
    Nat.cast_pos.mpr (ENat.toNat_pos (Metric.internalOpenCoveringNumber_pos_iff.mpr hS).ne'
      (hcov.trans_lt (ENat.natCast_lt_top _)).ne)
  let K : ℕ := Nat.floor (4 * (b - a) / (δ * ε)) + 1
  have htoNat : ((Metric.internalOpenCoveringNumber S (δ * ε)).toNat : ℝ) ≤
      ((K : ℝ) ^ 2 + 1) ^ K := by
    have hcov' : Metric.internalOpenCoveringNumber S (δ * ε) ≤ (((K ^ 2 + 1) ^ K : ℕ) : ℕ∞) :=
      hcov
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov'
  have hK_le : (K : ℝ) ≤ M / ε := by
    have hfl := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hba) hδε.le)
    have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε.1).mpr hε.2
    have hK_eq : (K : ℝ) = (Nat.floor (4 * (b - a) / (δ * ε)) : ℝ) + 1 := by
      dsimp only [K]; push_cast; rfl
    have hsplit : 4 * (b - a) / (δ * ε) = (4 * (b - a) / δ) / ε := by ring
    have hM_eq : M / ε = (4 * (b - a) / δ) / ε + 1 / ε := by dsimp only [M]; ring
    linarith
  have hK2_le : (K : ℝ) ^ 2 + 1 ≤ (2 * M ^ 2) / ε ^ 2 := by
    have h1_le_K2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      nlinarith
    have hK2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    calc (K : ℝ) ^ 2 + 1 ≤ 2 * (K : ℝ) ^ 2 := by linarith
      _ ≤ 2 * (M / ε) ^ 2 := mul_le_mul_of_nonneg_left hK2 zero_le_two
      _ = (2 * M ^ 2) / ε ^ 2 := by ring
  have hlogK : Real.log ((K : ℝ) ^ 2 + 1) ≤
      4 * (2 * M ^ 2) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
    calc Real.log ((K : ℝ) ^ 2 + 1)
      _ ≤ Real.log ((2 * M ^ 2) / ε ^ 2) := Real.log_le_log (by positivity) hK2_le
      _ ≤ 4 * ((2 * M ^ 2) / ε ^ 2) ^ (1 / 4 : ℝ) :=
          log_le_four_mul_rpow_quarter (div_pos (mul_pos two_pos (sq_pos_of_pos hMpos))
            (sq_pos_of_pos hε.1))
      _ = 4 * ((2 * M ^ 2) ^ (1 / 4 : ℝ) / (ε ^ 2) ^ (1 / 4 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (sq_nonneg ε)]
      _ = 4 * (2 * M ^ 2) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.1.le,
            show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.rpow_neg hε.1.le,
            div_eq_mul_inv]; ring
  have h1_le_rpow : (1 : ℝ) ≤ ε ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hε.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε.1 _)).mpr
      (by simpa using Real.rpow_le_rpow hε.1.le hε.2 (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have hlogN : 1 + Real.log ((Metric.internalOpenCoveringNumber S (δ * ε)).toNat : ℝ) ≤
      (1 + 4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ)) * ε ^ (-(3 / 2 : ℝ)) := by
    have hlog_pow : Real.log ((Metric.internalOpenCoveringNumber S (δ * ε)).toNat : ℝ) ≤
        (K : ℝ) * Real.log ((K : ℝ) ^ 2 + 1) :=
      (Real.log_le_log hpos_cov htoNat).trans_eq (Real.log_pow _ K)
    have hmul : (K : ℝ) * Real.log ((K : ℝ) ^ 2 + 1) ≤
        4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
      calc (K : ℝ) * Real.log ((K : ℝ) ^ 2 + 1)
        _ ≤ (M / ε) * (4 * (2 * M ^ 2) ^ (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hK_le hlogK (Real.log_nonneg (by linarith [sq_nonneg (K : ℝ)]))
              (div_nonneg hMpos.le hε.1.le)
        _ = 4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ) * (ε ^ (-1 : ℝ) * ε ^ (-(1 / 2 : ℝ))) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = 4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hε.1]; norm_num
    linarith [hlog_pow, hmul, h1_le_rpow]
  rw [Metric.localEntropyIntegrand_apply]
  refine (Real.sqrt_le_sqrt hlogN).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ε ^ (-(3 / 2 : ℝ))),
    ← Real.rpow_mul hε.1.le, show -(3 / 2 : ℝ) * (1 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num]

/-- **Entropy integrability on compact-interval Wasserstein spaces.** For every subset
`S : Set (WassersteinIcc 2 a b)` and `δ > 0`, the local metric entropy integrand
`ε ↦ Metric.localEntropyIntegrand S (δ * ε)` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_localEntropyIntegrand_wassersteinIcc {a b : ℝ}
    (S : Set (WassersteinIcc 2 a b)) {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun ε ↦ Metric.localEntropyIntegrand S (δ * ε)) volume 0 1 := by
  rcases Set.eq_empty_or_nonempty S with rfl | hS
  · have hconst :
        (fun ε ↦ Metric.localEntropyIntegrand (∅ : Set (WassersteinIcc 2 a b)) (δ * ε)) =
          fun _ ↦ (1 : ℝ) := by ext ε; simp [Metric.localEntropyIntegrand_apply]
    rw [hconst]; exact intervalIntegrable_const
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    let M : ℝ := 4 * (b - a) / δ + 1
    let C : ℝ := √(1 + 4 * M * (2 * M ^ 2) ^ (1 / 4 : ℝ))
    have hdom : IntervalIntegrable (fun ε : ℝ ↦ C * ε ^ (-(3 / 4 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).const_mul C
    have hanti : AntitoneOn (fun ε ↦ Metric.localEntropyIntegrand S (δ * ε)) (Set.Ioc (0 : ℝ) 1) :=
      fun _ h₁ _ _ h₁₂ ↦
        (Metric.localEntropyIntegrand_antiOn_Ioi (totallyBounded_of_wassersteinIcc S))
          (mul_pos hδ h₁.1) (mul_pos hδ (h₁.1.trans_le h₁₂)) (mul_le_mul_of_nonneg_left h₁₂ hδ.le)
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hdom).mono'
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
    rw [Real.norm_of_nonneg (Metric.localEntropyIntegrand_nonneg S (δ * ε))]
    exact localEntropyIntegrand_wassersteinIcc_le hS hδ hε

/-- Entropy integrability for open balls `Metric.ball F δ` in `MeasureTheory.WassersteinIcc 2 a b`.
-/
theorem intervalIntegrable_localEntropyIntegrand_ball_wassersteinIcc {a b : ℝ}
    (F : WassersteinIcc 2 a b) {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε))
      volume 0 1 :=
  intervalIntegrable_localEntropyIntegrand_wassersteinIcc (Metric.ball F δ) hδ

/-- Entropy integrability for open balls inside any subspace subtype
`T : Set (WassersteinIcc 2 a b)`. -/
theorem intervalIntegrable_localEntropyIntegrand_subtype_wassersteinIcc {a b : ℝ}
    {T : Set (WassersteinIcc 2 a b)} (F : T) {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε))
      volume 0 1 := by
  have hcongr : (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε)) =
      fun ε ↦ Metric.localEntropyIntegrand (Subtype.val '' Metric.ball F δ) (δ * ε) := by
    ext ε
    simp only [Metric.localEntropyIntegrand_apply, Metric.internalOpenCoveringNumber_subtype_image]
  rw [hcongr]
  exact intervalIntegrable_localEntropyIntegrand_wassersteinIcc (Subtype.val '' Metric.ball F δ) hδ

end QuantileCovering

/-! ### 5. Concrete `[Nontrivial]` witnesses on `[0, 1]` -/

namespace WassersteinIcc

/-- Whenever `a < b`, `MeasureTheory.WassersteinIcc p a b` is nontrivial (witnessed by `δ_a ≠ δ_b`).
-/
theorem nontrivial_of_lt (p : ℝ≥0∞) {a b : ℝ} (hab : a < b) :
    Nontrivial (WassersteinIcc p a b) := by
  refine ⟨⟨dirac a (Set.left_mem_Icc.mpr hab.le), dirac b (Set.right_mem_Icc.mpr hab.le),
    fun h ↦ ?_⟩⟩
  have hcdf := congrArg (fun μ : WassersteinIcc p a b ↦ μ.cdf a) h
  simp only [cdf_dirac, le_rfl, ↓reduceIte, hab.not_ge] at hcdf
  exact one_ne_zero hcdf

private lemma dirac_mem_zero_one (p : ℝ≥0∞) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.WassersteinSpace.mk (diracProba x)
        (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
          TauCeti.hasFiniteMoment_dirac p x) ∈
      wassersteinIccSet p 0 1 := by
  rw [mem_wassersteinIccSet_iff, TauCeti.WassersteinSpace.coe_mk]
  have hdir : ((diracProba x : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac x := rfl
  rw [hdir, Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hx]

/-- The Dirac measure at `0` lies in `MeasureTheory.wassersteinIccSet p 0 1`. -/
theorem dirac_zero_mem (p : ℝ≥0∞) :
    TauCeti.WassersteinSpace.mk (diracProba (0 : ℝ))
        (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
          TauCeti.hasFiniteMoment_dirac p 0) ∈
      wassersteinIccSet p 0 1 :=
  dirac_mem_zero_one p (Set.left_mem_Icc.mpr zero_le_one)

/-- The Dirac measure at `1` lies in `MeasureTheory.wassersteinIccSet p 0 1`. -/
theorem dirac_one_mem (p : ℝ≥0∞) :
    TauCeti.WassersteinSpace.mk (diracProba (1 : ℝ))
        (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
          TauCeti.hasFiniteMoment_dirac p 1) ∈
      wassersteinIccSet p 0 1 :=
  dirac_mem_zero_one p (Set.right_mem_Icc.mpr zero_le_one)

/-- The $W_2$ distance between `δ_0` and `δ_1` in `MeasureTheory.WassersteinIcc 2 0 1` equals `1`.
-/
theorem dist_dirac_zero_one :
    dist (dirac (p := 2) (a := 0) (b := 1) (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one))
      (dirac (p := 2) (a := 0) (b := 1) (1 : ℝ) (Set.right_mem_Icc.mpr zero_le_one)) = 1 := by
  rw [dist_def, TauCeti.WassersteinSpace.dist_def, ← toProbabilityMeasure_def,
    ← toProbabilityMeasure_def, ← toMeasure_def, ← toMeasure_def, toMeasure_dirac,
    toMeasure_dirac, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
  norm_num

/-- The normalized Lebesgue uniform measure on `[0, 1]` lies in
`MeasureTheory.wassersteinIccSet p 0 1`. -/
theorem uniform_zero_one_mem (p : ℝ≥0∞) :
    ∃ μ : TauCeti.WassersteinSpace p ℝ,
      μ ∈ wassersteinIccSet p 0 1 ∧
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = ProbabilityTheory.cond volume (Set.Icc 0 1) :=
  ⟨(uniform (p := p) zero_lt_one : TauCeti.WassersteinSpace p ℝ),
    (uniform (p := p) zero_lt_one).mem, toMeasure_uniform zero_lt_one⟩

/-- Exact cumulative distribution function of the uniform law on `[0, 1]`. -/
theorem cdf_uniform_zero_one (p : ℝ≥0∞) (x : ℝ) :
    (uniform (p := p) (a := 0) (b := 1) zero_lt_one).cdf x =
      if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
  rw [cdf_uniform zero_lt_one x, sub_zero, sub_zero, div_one]

/-- The squared $W_2$ distance between `δ_0` and the uniform law on `[0, 1]` equals `1 / 3`. -/
theorem dist_sq_dirac_zero_uniform_zero_one :
    dist (dirac (p := 2) (a := 0) (b := 1) (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one))
      (uniform (p := 2) (a := 0) (b := 1) zero_lt_one) ^ 2 = 1 / 3 := by
  rw [dist_sq_eq_intervalIntegral]
  have hcongr : ∫ t in (0 : ℝ)..1,
      ((dirac (p := 2) (a := 0) (b := 1) (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one)).quantile t -
        (uniform (p := 2) (a := 0) (b := 1) zero_lt_one).quantile t) ^ 2 =
      ∫ t in (0 : ℝ)..1, t ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [quantile_dirac _ _ ht.1 ht.2.le, quantile_uniform zero_lt_one ht]; ring
  rw [hcongr, integral_pow]; norm_num

/-- The $W_2$ distance between `δ_0` and the uniform law on `[0, 1]` equals `1 / √3`. -/
theorem dist_dirac_zero_uniform_zero_one :
    dist (dirac (p := 2) (a := 0) (b := 1) (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one))
      (uniform (p := 2) (a := 0) (b := 1) zero_lt_one) = 1 / √3 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_dirac_zero_uniform_zero_one,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

end WassersteinIcc

end MeasureTheory
