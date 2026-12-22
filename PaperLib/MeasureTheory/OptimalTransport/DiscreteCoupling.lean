module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Finite Probability Measures and Discrete Optimal Transport Couplings

This module develops finite weighted probability measures, discrete coupling matrices, and the
exact representation and attainment theory connecting `TauCeti.IsCoupling` and
`TauCeti.wassersteinEDist` over finitely supported probability measures on general measurable,
extended distance, and pseudometric spaces to finite transportation polytopes.

Given arbitrary finite index types `ι` and `κ` (without restricting to `Fin N` or Euclidean
ambient spaces):

1. **Weight vectors and finite probability measures**: `MeasureTheory.IsWeightVec`,
   `MeasureTheory.finiteProbMeasure`, and `MeasureTheory.uniformProbMeasure`, with evaluation,
   probability, Lebesgue/Bochner integration, integrability, finite `p`-moment
   (`TauCeti.HasFiniteMoment`), pushforward, and grouped-atom Dirac-sum APIs.
2. **Discrete coupling matrices and coupling measures**: `MeasureTheory.IsDiscreteCoupling`
   (including product, diagonal, transposition, and compactness of the transportation polytope)
   and `MeasureTheory.discreteCouplingMeasure` (with `TauCeti.IsCoupling` and integration APIs).
3. **Exact coupling representation, Wasserstein attainment, and uniform approximation**:
   `MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq` represents every coupling
   between two `finiteProbMeasure`s by a discrete coupling matrix (without injectivity on support
   maps), yielding upper bounds, diagonal bounds, attainment of `TauCeti.wassersteinEDist p` for
   `0 < p < ∞` (and quadratic `p = 2`), and uniform-measure approximation via weight rounding.
4. **Non-vacuity and non-tautology witnesses**: explicit positive and negative `Fin 2` witnesses.

## Main declarations

- `MeasureTheory.IsWeightVec`, `MeasureTheory.isWeightVec_def`, `MeasureTheory.isWeightVec_iff`,
  `MeasureTheory.IsWeightVec.nonneg`, `MeasureTheory.IsWeightVec.sum_eq_one`,
  `MeasureTheory.IsWeightVec.le_one`, `MeasureTheory.isWeightVec_uniform`.
- `MeasureTheory.finiteProbMeasure`, `MeasureTheory.finiteProbMeasure_def`,
  `MeasureTheory.finiteProbMeasure_apply`, `MeasureTheory.isProbabilityMeasure_finiteProbMeasure`,
  `MeasureTheory.lintegral_finiteProbMeasure`, `MeasureTheory.integral_finiteProbMeasure`,
  `MeasureTheory.integrable_finiteProbMeasure`, `MeasureTheory.hasFiniteMoment_finiteProbMeasure`,
  `MeasureTheory.map_finiteProbMeasure`, `MeasureTheory.finiteProbMeasure_eq_sum_dirac`.
- `MeasureTheory.uniformProbMeasure`, `MeasureTheory.uniformProbMeasure_def`,
  `MeasureTheory.isProbabilityMeasure_uniformProbMeasure`,
  `MeasureTheory.integral_uniformProbMeasure`, `MeasureTheory.map_uniformProbMeasure`.
- `MeasureTheory.IsDiscreteCoupling`, `MeasureTheory.isDiscreteCoupling_def`,
  `MeasureTheory.isDiscreteCoupling_iff`, `MeasureTheory.IsDiscreteCoupling.nonneg`,
  `MeasureTheory.IsDiscreteCoupling.sum_snd`, `MeasureTheory.IsDiscreteCoupling.sum_fst`,
  `MeasureTheory.IsDiscreteCoupling.sum_sum_eq_one`, `MeasureTheory.isDiscreteCoupling_mul`,
  `MeasureTheory.isDiscreteCoupling_diag`, `MeasureTheory.isDiscreteCoupling_symm`,
  `MeasureTheory.isCompact_setOf_isDiscreteCoupling`.
- `MeasureTheory.discreteCouplingMeasure`, `MeasureTheory.discreteCouplingMeasure_def`,
  `MeasureTheory.isCoupling_discreteCouplingMeasure`,
  `MeasureTheory.lintegral_discreteCouplingMeasure`,
  `MeasureTheory.integral_discreteCouplingMeasure`,
  `MeasureTheory.integrable_discreteCouplingMeasure`.
- `MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq`,
  `MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling`,
  `MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling`,
  `MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_sum`,
  `MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq`,
  `MeasureTheory.exists_isDiscreteCoupling_wassersteinDist_two_sq_eq`,
  `MeasureTheory.exists_uniformProbMeasure_wassersteinEDist_le`.
- `MeasureTheory.exists_isWeightVec_finTwo`,
  `MeasureTheory.exists_not_isWeightVec_finTwo_of_nonneg`,
  `MeasureTheory.exists_not_isWeightVec_finTwo_of_sum_eq_one`,
  `MeasureTheory.exists_isDiscreteCoupling_finTwo`,
  `MeasureTheory.exists_not_isDiscreteCoupling_finTwo_of_hasMarginals`,
  `MeasureTheory.exists_not_isDiscreteCoupling_finTwo_of_nonneg`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Weight vectors and finite probability measures -/

section WeightVec

variable {ι : Type*} [Fintype ι]

/-- A real-valued function `w : ι → ℝ` on a finite index type is a **weight vector** if its
entries are nonnegative and sum to `1`. -/
def IsWeightVec (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Definitional equation for `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_def (w : ι → ℝ) :
    IsWeightVec w = ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) :=
  rfl

/-- Characterization of `MeasureTheory.IsWeightVec`. -/
@[simp, grind =]
theorem isWeightVec_iff (w : ι → ℝ) :
    IsWeightVec w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- Every entry of a weight vector is nonnegative. -/
theorem IsWeightVec.nonneg {w : ι → ℝ} (hw : IsWeightVec w) (i : ι) : 0 ≤ w i :=
  hw.1 i

/-- The entries of a weight vector sum to `1`. -/
theorem IsWeightVec.sum_eq_one {w : ι → ℝ} (hw : IsWeightVec w) : ∑ i, w i = 1 :=
  hw.2

/-- Every entry of a weight vector is at most `1`. -/
theorem IsWeightVec.le_one {w : ι → ℝ} (hw : IsWeightVec w) (i : ι) : w i ≤ 1 := by
  calc
    w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hw.nonneg j) (Finset.mem_univ i)
    _ = 1 := hw.sum_eq_one

/-- Any index type admitting a weight vector is nonempty. -/
theorem IsWeightVec.nonempty {w : ι → ℝ} (hw : IsWeightVec w) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ i, w i = 0 := by simp
  linarith [hw.sum_eq_one]

/-- The uniform vector `(Fintype.card ι : ℝ)⁻¹` on a nonempty finite index type is a weight
vector. -/
theorem isWeightVec_uniform [Nonempty ι] :
    IsWeightVec (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul]

end WeightVec

section FiniteProbMeasure

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The finite weighted measure on `X` supported on points `x : ι → X` with real weights
`w : ι → ℝ`, defined as `∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)`. Negative entries of
`w` are clamped to `0` by `ENNReal.ofReal`; see `MeasureTheory.IsWeightVec` for normalized
nonnegative weights. -/
def finiteProbMeasure (x : ι → X) (w : ι → ℝ) : Measure X :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

/-- Definitional equation for `MeasureTheory.finiteProbMeasure`. -/
theorem finiteProbMeasure_def (x : ι → X) (w : ι → ℝ) :
    finiteProbMeasure x w = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) :=
  rfl

/-- Evaluation of `MeasureTheory.finiteProbMeasure` on a measurable set. -/
theorem finiteProbMeasure_apply (x : ι → X) (w : ι → ℝ) {s : Set X} (hs : MeasurableSet s) :
    finiteProbMeasure x w s = ∑ i, ENNReal.ofReal (w i) * s.indicator 1 (x i) := by
  rw [finiteProbMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Evaluation of `MeasureTheory.finiteProbMeasure` on any set when singletons are measurable. -/
theorem finiteProbMeasure_apply_of_measurableSingletonClass [MeasurableSingletonClass X]
    (x : ι → X) (w : ι → ℝ) (s : Set X) :
    finiteProbMeasure x w s = ∑ i, ENNReal.ofReal (w i) * s.indicator 1 (x i) := by
  rw [finiteProbMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- Every `MeasureTheory.finiteProbMeasure` is a finite measure. -/
instance instIsFiniteMeasureFiniteProbMeasure (x : ι → X) (w : ι → ℝ) :
    IsFiniteMeasure (finiteProbMeasure x w) := by
  refine ⟨?_⟩
  rw [finiteProbMeasure_apply x w MeasurableSet.univ]
  simp [ENNReal.sum_lt_top]

/-- Under `MeasureTheory.IsWeightVec w`, `MeasureTheory.finiteProbMeasure x w` is a probability
measure. -/
theorem isProbabilityMeasure_finiteProbMeasure (x : ι → X) {w : ι → ℝ} (hw : IsWeightVec w) :
    IsProbabilityMeasure (finiteProbMeasure x w) := by
  refine ⟨?_⟩
  rw [finiteProbMeasure_apply x w MeasurableSet.univ]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one]

/-- Lebesgue integration against `MeasureTheory.finiteProbMeasure` for measurable functions. -/
theorem lintegral_finiteProbMeasure_of_measurable (x : ι → X) (w : ι → ℝ) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂finiteProbMeasure x w = ∑ i, ENNReal.ofReal (w i) * f (x i) := by
  rw [finiteProbMeasure_def, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

/-- Lebesgue integration against `MeasureTheory.finiteProbMeasure` when singletons are
measurable. -/
@[simp, grind =]
theorem lintegral_finiteProbMeasure [MeasurableSingletonClass X] (x : ι → X) (w : ι → ℝ)
    (f : X → ℝ≥0∞) :
    ∫⁻ z, f z ∂finiteProbMeasure x w = ∑ i, ENNReal.ofReal (w i) * f (x i) := by
  rw [finiteProbMeasure_def, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Every function into a measurable space is almost-everywhere measurable with respect to
`MeasureTheory.finiteProbMeasure` when singletons are measurable. -/
@[fun_prop]
theorem aemeasurable_finiteProbMeasure [MeasurableSingletonClass X] {β : Type*}
    [MeasurableSpace β] (x : ι → X) (w : ι → ℝ) (f : X → β) :
    AEMeasurable f (finiteProbMeasure x w) := by
  classical
  rw [finiteProbMeasure_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [aemeasurable_zero_measure]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, aemeasurable_add_measure_iff]
      refine ⟨?_, ih⟩
      by_cases hwi : ENNReal.ofReal (w i) = 0
      · rw [hwi, zero_smul]; exact aemeasurable_zero_measure
      · rw [aemeasurable_smul_measure_iff hwi]; exact aemeasurable_dirac

/-- Every function into a seminormed additive group is integrable against
`MeasureTheory.finiteProbMeasure` when singletons are measurable. -/
@[simp, fun_prop]
theorem integrable_finiteProbMeasure [MeasurableSingletonClass X] {E : Type*}
    [SeminormedAddCommGroup E] (x : ι → X) (w : ι → ℝ) (f : X → E) :
    Integrable f (finiteProbMeasure x w) := by
  rw [finiteProbMeasure_def, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integration against `MeasureTheory.finiteProbMeasure` when singletons are measurable
and weights are expressed via `ENNReal.ofReal`. -/
theorem integral_finiteProbMeasure_ofReal [MeasurableSingletonClass X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : ι → X) (w : ι → ℝ)
    (f : X → E) :
    ∫ z, f z ∂finiteProbMeasure x w = ∑ i, (ENNReal.ofReal (w i)).toReal • f (x i) := by
  rw [finiteProbMeasure_def, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac]
  · intro i _
    exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integration against `MeasureTheory.finiteProbMeasure` with nonnegative weights when
singletons are measurable. -/
theorem integral_finiteProbMeasure [MeasurableSingletonClass X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : ι → X) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (f : X → E) :
    ∫ z, f z ∂finiteProbMeasure x w = ∑ i, w i • f (x i) := by
  rw [integral_finiteProbMeasure_ofReal]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_ofReal (hw i)]

/-- Every `MeasureTheory.finiteProbMeasure` on a nonempty pseudometric space with open sets
measurable has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_finiteProbMeasure [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [Nonempty X] (p : ℝ≥0∞) (x : ι → X) (w : ι → ℝ) :
    TauCeti.HasFiniteMoment p (finiteProbMeasure x w) := by
  classical
  rw [finiteProbMeasure_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact TauCeti.hasFiniteMoment_def.2 ⟨Classical.arbitrary X, memLp_measure_zero⟩
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hterm : TauCeti.HasFiniteMoment p (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
        (TauCeti.hasFiniteMoment_dirac p (x i)).smul_measure ENNReal.ofReal_ne_top
      have hfin_s : IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      exact hterm.add_measure ih

/-- Every `MeasureTheory.finiteProbMeasure` with a valid weight vector on a pseudometric space
with open sets measurable has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem IsWeightVec.hasFiniteMoment_finiteProbMeasure [PseudoMetricSpace X]
    [OpensMeasurableSpace X] (x : ι → X) {w : ι → ℝ} (hw : IsWeightVec w) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (finiteProbMeasure x w) := by
  have hne : Nonempty X := ⟨x hw.nonempty.some⟩
  exact MeasureTheory.hasFiniteMoment_finiteProbMeasure p x w

/-- Pushforward of `MeasureTheory.finiteProbMeasure` along a measurable map. -/
@[simp, grind =]
theorem map_finiteProbMeasure {Y : Type*} [MeasurableSpace Y] (x : ι → X) (w : ι → ℝ)
    {f : X → Y} (hf : Measurable f) :
    (finiteProbMeasure x w).map f = finiteProbMeasure (f ∘ x) w := by
  classical
  rw [finiteProbMeasure_def, finiteProbMeasure_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hfin_s : IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf,
        Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, ih]
      rfl

/-- A `MeasureTheory.finiteProbMeasure` is supported almost surely on the finite image of `x`. -/
theorem finiteProbMeasure_ae_mem_image [MeasurableSingletonClass X] [DecidableEq X]
    (x : ι → X) (w : ι → ℝ) :
    ∀ᵐ a ∂finiteProbMeasure x w, a ∈ Finset.univ.image x := by
  refine mem_ae_iff.2 ?_
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

/-- Grouped Dirac-measure representation of `MeasureTheory.finiteProbMeasure` over distinct
support points `Finset.univ.image x`. -/
theorem finiteProbMeasure_eq_sum_dirac [MeasurableSingletonClass X] [DecidableEq X]
    (x : ι → X) (w : ι → ℝ) :
    finiteProbMeasure x w =
      ∑ a ∈ Finset.univ.image x, finiteProbMeasure x w {a} • Measure.dirac a :=
  Measure.ae_mem_finset_iff.1 (finiteProbMeasure_ae_mem_image x w)

end FiniteProbMeasure

section UniformProbMeasure

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The uniform finite probability measure supported on points `x : ι → X`, assigning equal weight
`(Fintype.card ι : ℝ)⁻¹` to each index `i : ι`. -/
def uniformProbMeasure (x : ι → X) : Measure X :=
  finiteProbMeasure x (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)

/-- Definitional equation for `MeasureTheory.uniformProbMeasure`. -/
theorem uniformProbMeasure_def (x : ι → X) :
    uniformProbMeasure x = finiteProbMeasure x (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) :=
  rfl

/-- Every `MeasureTheory.uniformProbMeasure` is a finite measure. -/
instance instIsFiniteMeasureUniformProbMeasure (x : ι → X) :
    IsFiniteMeasure (uniformProbMeasure x) := by
  rw [uniformProbMeasure_def]
  infer_instance

/-- On a nonempty finite index type, `MeasureTheory.uniformProbMeasure x` is a probability
measure. -/
theorem isProbabilityMeasure_uniformProbMeasure [Nonempty ι] (x : ι → X) :
    IsProbabilityMeasure (uniformProbMeasure x) :=
  isProbabilityMeasure_finiteProbMeasure x isWeightVec_uniform

/-- Bochner integration against `MeasureTheory.uniformProbMeasure` when singletons are
measurable. -/
theorem integral_uniformProbMeasure [MeasurableSingletonClass X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : ι → X) (f : X → E) :
    ∫ z, f z ∂uniformProbMeasure x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [uniformProbMeasure_def, integral_finiteProbMeasure x (fun _ ↦ by positivity) f,
    ← Finset.smul_sum]

/-- Pushforward of `MeasureTheory.uniformProbMeasure` along a measurable map. -/
@[simp, grind =]
theorem map_uniformProbMeasure {Y : Type*} [MeasurableSpace Y] (x : ι → X) {f : X → Y}
    (hf : Measurable f) :
    (uniformProbMeasure x).map f = uniformProbMeasure (f ∘ x) :=
  map_finiteProbMeasure x _ hf

end UniformProbMeasure

/-! ### 2. Discrete coupling matrices and coupling measures -/

section DiscreteCouplingPred

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real matrix `W : ι → κ → ℝ` is a **discrete coupling** of `w : ι → ℝ` and `v : κ → ℝ` if all
its entries are nonnegative, its row sums equal `w`, and its column sums equal `v`. -/
def IsDiscreteCoupling (w : ι → ℝ) (v : κ → ℝ) (W : ι → κ → ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = w i) ∧ (∀ j, ∑ i, W i j = v j)

/-- Definitional equation for `MeasureTheory.IsDiscreteCoupling`. -/
theorem isDiscreteCoupling_def (w : ι → ℝ) (v : κ → ℝ) (W : ι → κ → ℝ) :
    IsDiscreteCoupling w v W =
      ((∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = w i) ∧ (∀ j, ∑ i, W i j = v j)) :=
  rfl

/-- Characterization of `MeasureTheory.IsDiscreteCoupling`. -/
@[simp, grind =]
theorem isDiscreteCoupling_iff (w : ι → ℝ) (v : κ → ℝ) (W : ι → κ → ℝ) :
    IsDiscreteCoupling w v W ↔
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = w i) ∧ (∀ j, ∑ i, W i j = v j) :=
  Iff.rfl

/-- Every entry of a discrete coupling matrix is nonnegative. -/
theorem IsDiscreteCoupling.nonneg {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (i : ι) (j : κ) : 0 ≤ W i j :=
  hW.1 i j

/-- Each row sum of a discrete coupling matrix equals the corresponding entry of `w`. -/
theorem IsDiscreteCoupling.sum_snd {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (i : ι) : ∑ j, W i j = w i :=
  hW.2.1 i

/-- Each column sum of a discrete coupling matrix equals the corresponding entry of `v`. -/
theorem IsDiscreteCoupling.sum_fst {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (j : κ) : ∑ i, W i j = v j :=
  hW.2.2 j

/-- The total sum of a discrete coupling matrix equals the sum of its first marginal. -/
theorem IsDiscreteCoupling.sum_sum_eq_sum_left {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) : ∑ i, ∑ j, W i j = ∑ i, w i :=
  Finset.sum_congr rfl fun i _ ↦ hW.sum_snd i

/-- The total sum of a discrete coupling matrix equals the sum of its second marginal. -/
theorem IsDiscreteCoupling.sum_sum_eq_sum_right {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) : ∑ i, ∑ j, W i j = ∑ j, v j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hW.sum_fst j

/-- The total sum of a discrete coupling matrix of a weight vector equals `1`. -/
theorem IsDiscreteCoupling.sum_sum_eq_one {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (hw : IsWeightVec w) : ∑ i, ∑ j, W i j = 1 :=
  hW.sum_sum_eq_sum_left.trans hw.sum_eq_one

/-- Every entry of a discrete coupling matrix is bounded above by its row marginal. -/
theorem IsDiscreteCoupling.le_left {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (i : ι) (j : κ) : W i j ≤ w i :=
  hW.sum_snd i ▸ Finset.single_le_sum (fun j' _ ↦ hW.nonneg i j') (Finset.mem_univ j)

/-- Every entry of a discrete coupling matrix is bounded above by its column marginal. -/
theorem IsDiscreteCoupling.le_right {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) (i : ι) (j : κ) : W i j ≤ v j :=
  hW.sum_fst j ▸ Finset.single_le_sum (fun i' _ ↦ hW.nonneg i' j) (Finset.mem_univ i)

/-- The independent product coupling matrix `fun i j ↦ w i * v j` is a discrete coupling of two
weight vectors `w` and `v`. -/
theorem isDiscreteCoupling_mul {w : ι → ℝ} {v : κ → ℝ}
    (hw : IsWeightVec w) (hv : IsWeightVec v) :
    IsDiscreteCoupling w v (fun i j ↦ w i * v j) := by
  refine ⟨fun i j ↦ mul_nonneg (hw.nonneg i) (hv.nonneg j), fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← Finset.mul_sum, hv.sum_eq_one, mul_one]
  · rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- The diagonal matrix `fun i j ↦ if i = j then w i else 0` is a discrete self-coupling of any
nonnegative vector `w`. -/
theorem isDiscreteCoupling_diag [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsDiscreteCoupling w w (fun i j ↦ if i = j then w i else 0) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp, fun j ↦ by simp⟩
  dsimp only
  split_ifs
  · exact hw i
  · exact le_rfl

/-- Transposing a discrete coupling matrix exchanges its marginals. -/
theorem isDiscreteCoupling_symm {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ}
    (hW : IsDiscreteCoupling w v W) :
    IsDiscreteCoupling v w (fun j i ↦ W i j) :=
  ⟨fun j i ↦ hW.nonneg i j, hW.sum_fst, hW.sum_snd⟩

/-- The transportation polytope `{W : ι → κ → ℝ | IsDiscreteCoupling w v W}` is compact. -/
theorem isCompact_setOf_isDiscreteCoupling (w : ι → ℝ) (v : κ → ℝ) :
    IsCompact {W : ι → κ → ℝ | IsDiscreteCoupling w v W} := by
  have hnonneg : IsClosed {W : ι → κ → ℝ | ∀ i j, 0 ≤ W i j} := by
    rw [show {W : ι → κ → ℝ | ∀ i j, 0 ≤ W i j} = ⋂ i, ⋂ j, {W | 0 ≤ W i j} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have hrows : IsClosed {W : ι → κ → ℝ | ∀ i, ∑ j, W i j = w i} := by
    rw [show {W : ι → κ → ℝ | ∀ i, ∑ j, W i j = w i} = ⋂ i, {W | ∑ j, W i j = w i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_apply i)) continuous_const
  have hcols : IsClosed {W : ι → κ → ℝ | ∀ j, ∑ i, W i j = v j} := by
    rw [show {W : ι → κ → ℝ | ∀ j, ∑ i, W i j = v j} = ⋂ j, {W | ∑ i, W i j = v j} by ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply j).comp (continuous_apply i)) continuous_const
  have hclosed : IsClosed {W : ι → κ → ℝ | IsDiscreteCoupling w v W} := by
    rw [show {W : ι → κ → ℝ | IsDiscreteCoupling w v W} =
        {W | ∀ i j, 0 ≤ W i j} ∩ ({W | ∀ i, ∑ j, W i j = w i} ∩ {W | ∀ j, ∑ i, W i j = v j}) by
      ext; simp [IsDiscreteCoupling]]
    exact hnonneg.inter (hrows.inter hcols)
  have hbox : IsCompact
      (Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) (∑ i, w i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun W hW i _ j _ ↦ ⟨hW.nonneg i j, ?_⟩
  exact (hW.le_left i j).trans (Finset.single_le_sum
    (fun i' _ ↦ hW.sum_snd i' ▸ Finset.sum_nonneg fun j' _ ↦ hW.nonneg i' j') (Finset.mem_univ i))

end DiscreteCouplingPred

section DiscreteCouplingMeasure

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]

/-- The discrete coupling measure on `X × Y` associated with support points `x : ι → X`,
`y : κ → Y` and coupling matrix `W : ι → κ → ℝ`, defined as
`∑ i, ∑ j, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)`. -/
def discreteCouplingMeasure (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) : Measure (X × Y) :=
  ∑ i, ∑ j, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)

/-- Definitional equation for `MeasureTheory.discreteCouplingMeasure`. -/
theorem discreteCouplingMeasure_def (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) :
    discreteCouplingMeasure x y W =
      ∑ i, ∑ j, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j) :=
  rfl

/-- Rewrites `MeasureTheory.discreteCouplingMeasure` as a `MeasureTheory.finiteProbMeasure` on
the product index type `ι × κ`. -/
theorem discreteCouplingMeasure_eq_finiteProbMeasure (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) :
    discreteCouplingMeasure x y W =
      finiteProbMeasure (fun p : ι × κ ↦ (x p.1, y p.2)) (fun p : ι × κ ↦ W p.1 p.2) := by
  rw [discreteCouplingMeasure_def, finiteProbMeasure_def, Fintype.sum_prod_type]

/-- Every `MeasureTheory.discreteCouplingMeasure` is a finite measure. -/
instance instIsFiniteMeasureDiscreteCouplingMeasure (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) :
    IsFiniteMeasure (discreteCouplingMeasure x y W) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure]
  infer_instance

private lemma map_finset_sum_measure {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (s : Finset α) (μ : α → Measure β) {f : β → γ} (hf : Measurable f)
    (hfin : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      have htfin : ∀ j ∈ t, IsFiniteMeasure (μ j) := fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj)
      have hfin_t : IsFiniteMeasure (∑ j ∈ t, μ j) :=
        ⟨by
          rw [sum_apply]
          exact ENNReal.sum_lt_top.2 fun j hj ↦ (htfin j hj).measure_univ_lt_top⟩
      have hfin_i : IsFiniteMeasure (μ i) := hfin i (Finset.mem_insert_self i t)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih htfin]

/-- A discrete coupling matrix `IsDiscreteCoupling w v W` induces a `TauCeti.IsCoupling` between
`finiteProbMeasure x w` and `finiteProbMeasure y v`. -/
theorem isCoupling_discreteCouplingMeasure (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ} (hW : IsDiscreteCoupling w v W) :
    TauCeti.IsCoupling (discreteCouplingMeasure x y W)
      (finiteProbMeasure x w) (finiteProbMeasure y v) := by
  have hfin_row : ∀ i ∈ (Finset.univ : Finset ι),
      IsFiniteMeasure (∑ j : κ, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)) :=
    fun i _ ↦ ⟨by simp [ENNReal.sum_lt_top]⟩
  have hfin_cell : ∀ (i : ι) (j : κ), j ∈ (Finset.univ : Finset κ) →
      IsFiniteMeasure (ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)) :=
    fun i j _ ↦ ⟨by simp⟩
  constructor
  · rw [Measure.fst, discreteCouplingMeasure_def,
      map_finset_sum_measure Finset.univ _ measurable_fst hfin_row, finiteProbMeasure_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_finset_sum_measure Finset.univ _ measurable_fst (hfin_cell i)]
    simp only [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hW.nonneg i j),
      hW.sum_snd i]
  · rw [Measure.snd, discreteCouplingMeasure_def, Finset.sum_comm,
      map_finset_sum_measure Finset.univ _ measurable_snd
        (fun j _ ↦ ⟨by simp [ENNReal.sum_lt_top]⟩),
      finiteProbMeasure_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_finset_sum_measure Finset.univ _ measurable_snd
      (fun i _ ↦ hfin_cell i j (Finset.mem_univ j))]
    simp only [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hW.nonneg i j),
      hW.sum_fst j]

/-- Lebesgue integration against `MeasureTheory.discreteCouplingMeasure` for measurable
functions. -/
theorem lintegral_discreteCouplingMeasure_of_measurable (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂discreteCouplingMeasure x y W =
      ∑ i, ∑ j, ENNReal.ofReal (W i j) * f (x i, y j) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure,
    lintegral_finiteProbMeasure_of_measurable _ _ hf, Fintype.sum_prod_type]

/-- Lebesgue integration against `MeasureTheory.discreteCouplingMeasure` when singletons are
measurable. -/
@[simp, grind =]
theorem lintegral_discreteCouplingMeasure [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) (f : X × Y → ℝ≥0∞) :
    ∫⁻ z, f z ∂discreteCouplingMeasure x y W =
      ∑ i, ∑ j, ENNReal.ofReal (W i j) * f (x i, y j) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure, lintegral_finiteProbMeasure,
    Fintype.sum_prod_type]

/-- Every function on `X × Y` is almost-everywhere measurable against
`MeasureTheory.discreteCouplingMeasure` when singletons are measurable. -/
@[fun_prop]
theorem aemeasurable_discreteCouplingMeasure [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {β : Type*} [MeasurableSpace β] (x : ι → X) (y : κ → Y)
    (W : ι → κ → ℝ) (f : X × Y → β) :
    AEMeasurable f (discreteCouplingMeasure x y W) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure]
  exact aemeasurable_finiteProbMeasure _ _ f

/-- Every function into a seminormed additive group is integrable against
`MeasureTheory.discreteCouplingMeasure` when singletons are measurable. -/
@[simp, fun_prop]
theorem integrable_discreteCouplingMeasure [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {E : Type*} [SeminormedAddCommGroup E] (x : ι → X) (y : κ → Y)
    (W : ι → κ → ℝ) (f : X × Y → E) :
    Integrable f (discreteCouplingMeasure x y W) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure]
  exact integrable_finiteProbMeasure _ _ f

/-- Bochner integration against `MeasureTheory.discreteCouplingMeasure` when singletons are
measurable and weights are expressed via `ENNReal.ofReal`. -/
theorem integral_discreteCouplingMeasure_ofReal [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : ι → X) (y : κ → Y) (W : ι → κ → ℝ) (f : X × Y → E) :
    ∫ z, f z ∂discreteCouplingMeasure x y W =
      ∑ i, ∑ j, (ENNReal.ofReal (W i j)).toReal • f (x i, y j) := by
  rw [discreteCouplingMeasure_eq_finiteProbMeasure, integral_finiteProbMeasure_ofReal,
    Fintype.sum_prod_type]

/-- Bochner integration against `MeasureTheory.discreteCouplingMeasure` with nonnegative entries
when singletons are measurable. -/
theorem integral_discreteCouplingMeasure [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : ι → X) (y : κ → Y) {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (f : X × Y → E) :
    ∫ z, f z ∂discreteCouplingMeasure x y W = ∑ i, ∑ j, W i j • f (x i, y j) := by
  rw [integral_discreteCouplingMeasure_ofReal]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.toReal_ofReal (hW i j)]

end DiscreteCouplingMeasure

/-! ### 3. Exact coupling representation and Wasserstein attainment -/

section Representation

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma finiteProbMeasure_singleton_eq {α γ : Type*} [Fintype α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [DecidableEq γ] (z : α → γ) {u : α → ℝ} (hu : ∀ i, 0 ≤ u i)
    (a : γ) :
    finiteProbMeasure z u {a} =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i ↦ z i = a), u i) := by
  rw [finiteProbMeasure_apply_of_measurableSingletonClass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hu i), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : z i = a <;> simp [hi]

private lemma finiteProbMeasure_compl_image_eq_zero {α γ : Type*} [Fintype α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [DecidableEq γ] (z : α → γ) (u : α → ℝ) :
    finiteProbMeasure z u ((Finset.univ.image z : Finset γ)ᶜ) = 0 :=
  mem_ae_iff.1 (finiteProbMeasure_ae_mem_image z u)

/-- **Exact discrete representation of arbitrary couplings.** Every coupling `π` of two finitely
supported probability measures `finiteProbMeasure x w` and `finiteProbMeasure y v` (with
`IsWeightVec w` and `IsWeightVec v`) is realized as `discreteCouplingMeasure x y W` for some
discrete coupling matrix `IsDiscreteCoupling w v W`, without assuming `x` or `y` is injective. -/
theorem exists_isDiscreteCoupling_discreteCouplingMeasure_eq (x : ι → X) (y : κ → Y)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) {π : Measure (X × Y)}
    (hπ : TauCeti.IsCoupling π (finiteProbMeasure x w) (finiteProbMeasure y v)) :
    ∃ W : ι → κ → ℝ, IsDiscreteCoupling w v W ∧ discreteCouplingMeasure x y W = π := by
  classical
  let SX : X → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a), w i
  let SY : Y → ℝ := fun b ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), v j
  let imgX : Finset X := Finset.univ.image x
  let imgY : Finset Y := Finset.univ.image y
  have := isProbabilityMeasure_finiteProbMeasure x hw
  have := isProbabilityMeasure_finiteProbMeasure y hv
  have := hπ.isProbabilityMeasure
  have hSX_nonneg : ∀ a, 0 ≤ SX a := fun a ↦ Finset.sum_nonneg fun i _ ↦ hw.nonneg i
  have hSY_nonneg : ∀ b, 0 ≤ SY b := fun b ↦ Finset.sum_nonneg fun j _ ↦ hv.nonneg j
  have hSX_le : ∀ i, w i ≤ SX (x i) := fun i ↦
    Finset.single_le_sum (fun i' _ ↦ hw.nonneg i') (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
  have hSY_le : ∀ j, v j ≤ SY (y j) := fun j ↦
    Finset.single_le_sum (fun j' _ ↦ hv.nonneg j') (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)
  have hfst_sing : ∀ a, finiteProbMeasure x w {a} = ENNReal.ofReal (SX a) :=
    finiteProbMeasure_singleton_eq x hw.nonneg
  have hsnd_sing : ∀ b, finiteProbMeasure y v {b} = ENNReal.ofReal (SY b) :=
    finiteProbMeasure_singleton_eq y hv.nonneg
  have hπ_zero_of_SX : ∀ a b, SX a = 0 → (π {(a, b)}).toReal = 0 := fun a b ha ↦ by
    have hle : π {(a, b)} ≤ ENNReal.ofReal (SX a) :=
      (measure_mono (by intro z hz; simp_all)).trans
        ((hπ.measure_prod_univ (measurableSet_singleton a)).trans (hfst_sing a)).le
    have h0 : π {(a, b)} = 0 := by simpa [ha] using hle
    simp [h0]
  have hπ_zero_of_SY : ∀ a b, SY b = 0 → (π {(a, b)}).toReal = 0 := fun a b hb ↦ by
    have hle : π {(a, b)} ≤ ENNReal.ofReal (SY b) :=
      (measure_mono (by intro z hz; simp_all)).trans
        ((hπ.measure_univ_prod (measurableSet_singleton b)).trans (hsnd_sing b)).le
    have h0 : π {(a, b)} = 0 := by simpa [hb] using hle
    simp [h0]
  have hπ_supp : ∀ᵐ z ∂π, z ∈ imgX ×ˢ imgY := by
    refine mem_ae_iff.2 (nonpos_iff_eq_zero.1 ?_)
    have hsub : ((imgX ×ˢ imgY : Finset (X × Y)) : Set (X × Y))ᶜ ⊆
        ((imgX : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (imgY : Set Y)ᶜ) := by
      rintro ⟨a, b⟩ hab
      simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, Finset.mem_coe,
        not_and_or] at hab ⊢
      exact hab.imp (fun ha ↦ ⟨ha, Set.mem_univ _⟩) (fun hb ↦ ⟨Set.mem_univ _, hb⟩)
    calc
      π ((imgX ×ˢ imgY : Finset (X × Y)) : Set (X × Y))ᶜ
          ≤ π (((imgX : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (imgY : Set Y)ᶜ)) := measure_mono hsub
      _ ≤ π ((imgX : Set X)ᶜ ×ˢ Set.univ) + π (Set.univ ×ˢ (imgY : Set Y)ᶜ) :=
            measure_union_le _ _
      _ = finiteProbMeasure x w (imgX : Set X)ᶜ + finiteProbMeasure y v (imgY : Set Y)ᶜ := by
            rw [hπ.measure_prod_univ imgX.measurableSet.compl,
              hπ.measure_univ_prod imgY.measurableSet.compl]
      _ = 0 := by
            rw [finiteProbMeasure_compl_image_eq_zero, finiteProbMeasure_compl_image_eq_zero,
              add_zero]
  have hrow_mass : ∀ a : X, ∑ b ∈ imgY, (π {(a, b)}).toReal = SX a := fun a ↦ by
    have hdisj : PairwiseDisjoint (imgY : Set Y) (fun b ↦ ({(a, b)} : Set (X × Y))) :=
      fun _ _ _ _ hne ↦ by simp [hne]
    have hunion : (⋃ b ∈ imgY, ({(a, b)} : Set (X × Y))) = {a} ×ˢ (imgY : Set Y) := by
      ext ⟨a', b'⟩; simp [eq_comm]
    have hdiff_null : π (({a} ×ˢ Set.univ) \ ({a} ×ˢ (imgY : Set Y))) = 0 :=
      measure_mono_null (t := Set.univ ×ˢ (imgY : Set Y)ᶜ)
        (fun z hz ↦ ⟨Set.mem_univ z.1, fun hb ↦ hz.2 ⟨hz.1.1, hb⟩⟩)
        (by rw [hπ.measure_univ_prod imgY.measurableSet.compl,
          finiteProbMeasure_compl_image_eq_zero])
    have hprod_eq : π ({a} ×ˢ (imgY : Set Y)) = π ({a} ×ˢ Set.univ) :=
      measure_eq_measure_of_null_sdiff (Set.prod_mono Subset.rfl (Set.subset_univ _)) hdiff_null
    have hsum_enn : ∑ b ∈ imgY, π {(a, b)} = ENNReal.ofReal (SX a) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion, hprod_eq,
        hπ.measure_prod_univ (measurableSet_singleton a), hfst_sing a]
    rw [← ENNReal.toReal_sum (fun b _ ↦ measure_ne_top π _), hsum_enn,
      ENNReal.toReal_ofReal (hSX_nonneg a)]
  have hcol_mass : ∀ b : Y, ∑ a ∈ imgX, (π {(a, b)}).toReal = SY b := fun b ↦ by
    have hdisj : PairwiseDisjoint (imgX : Set X) (fun a ↦ ({(a, b)} : Set (X × Y))) :=
      fun _ _ _ _ hne ↦ by simp [hne]
    have hunion : (⋃ a ∈ imgX, ({(a, b)} : Set (X × Y))) = (imgX : Set X) ×ˢ {b} := by
      ext ⟨a', b'⟩; simp [eq_comm]
    have hdiff_null : π ((Set.univ ×ˢ {b}) \ ((imgX : Set X) ×ˢ {b})) = 0 :=
      measure_mono_null (t := (imgX : Set X)ᶜ ×ˢ Set.univ)
        (fun z hz ↦ ⟨fun ha ↦ hz.2 ⟨ha, hz.1.2⟩, Set.mem_univ z.2⟩)
        (by rw [hπ.measure_prod_univ imgX.measurableSet.compl,
          finiteProbMeasure_compl_image_eq_zero])
    have hprod_eq : π ((imgX : Set X) ×ˢ {b}) = π (Set.univ ×ˢ {b}) :=
      measure_eq_measure_of_null_sdiff (Set.prod_mono (Set.subset_univ _) Subset.rfl) hdiff_null
    have hsum_enn : ∑ a ∈ imgX, π {(a, b)} = ENNReal.ofReal (SY b) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion, hprod_eq,
        hπ.measure_univ_prod (measurableSet_singleton b), hsnd_sing b]
    rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top π _), hsum_enn,
      ENNReal.toReal_ofReal (hSY_nonneg b)]
  let W : ι → κ → ℝ := fun i j ↦ (w i / SX (x i)) * (v j / SY (y j)) * (π {(x i, y j)}).toReal
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun i j ↦ mul_nonneg
    (mul_nonneg (div_nonneg (hw.nonneg i) (hSX_nonneg _))
      (div_nonneg (hv.nonneg j) (hSY_nonneg _))) ENNReal.toReal_nonneg
  refine ⟨W, ⟨hW_nonneg, ?_, ?_⟩, ?_⟩
  · intro i
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := imgY)
      (fun j _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ j))]
    have hfib : ∀ b ∈ imgY, (∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), W i j) =
        (w i / SX (x i)) * (π {(x i, b)}).toReal := fun b _ ↦ by
      have hterm : ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), W i j =
          ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b),
            (w i / SX (x i)) * ((v j / SY b) * (π {(x i, b)}).toReal) :=
        Finset.sum_congr rfl fun j hj ↦ by simp only [W, (Finset.mem_filter.1 hj).2, mul_assoc]
      rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      by_cases hSY0 : SY b = 0
      · simp [hπ_zero_of_SY (x i) b hSY0]
      · rw [div_self hSY0, one_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, hrow_mass (x i)]
    by_cases hSX0 : SX (x i) = 0
    · simp [le_antisymm (hSX0 ▸ hSX_le i) (hw.nonneg i), hSX0]
    · exact div_mul_cancel₀ (w i) hSX0
  · intro j
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := imgX)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
    have hfib : ∀ a ∈ imgX, (∑ i ∈ Finset.univ.filter (fun i ↦ x i = a), W i j) =
        (v j / SY (y j)) * (π {(a, y j)}).toReal := fun a _ ↦ by
      have hterm : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a), W i j =
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
            (v j / SY (y j)) * ((w i / SX a) * (π {(a, y j)}).toReal) :=
        Finset.sum_congr rfl fun i hi ↦ by simp only [W, (Finset.mem_filter.1 hi).2]; ring
      rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      by_cases hSX0 : SX a = 0
      · simp [hπ_zero_of_SX a (y j) hSX0]
      · rw [div_self hSX0, one_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, hcol_mass (y j)]
    by_cases hSY0 : SY (y j) = 0
    · simp [le_antisymm (hSY0 ▸ hSY_le j) (hv.nonneg j), hSY0]
    · exact div_mul_cancel₀ (v j) hSY0
  · have hπ_eq : π = ∑ p ∈ imgX ×ˢ imgY, π {p} • Measure.dirac p :=
      Measure.ae_mem_finset_iff.1 hπ_supp
    rw [discreteCouplingMeasure_def, ← Finset.sum_fiberwise_of_maps_to (g := x) (t := imgX)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
    have houter : (∑ a ∈ imgX, ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
        ∑ j : κ, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)) =
        ∑ a ∈ imgX, ∑ b ∈ imgY, π {(a, b)} • Measure.dirac (a, b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner1 : (∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
          ∑ j : κ, ENNReal.ofReal (W i j) • Measure.dirac (x i, y j)) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
            ∑ b ∈ imgY, ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b),
              ENNReal.ofReal (W i j) • Measure.dirac (a, b) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := imgY)
          (fun j _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ j))]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j hj ↦ by
          rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
      rw [hinner1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [← Finset.sum_smul]
      have hblock_real :
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
            ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), W i j = (π {(a, b)}).toReal := by
        have hterm : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
            ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), W i j =
            ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
              ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b),
                (w i / SX a) * (v j / SY b) * (π {(a, b)}).toReal :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
            simp only [W, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
        rw [hterm]
        simp only [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
        by_cases hSX0 : SX a = 0
        · simp [hπ_zero_of_SX a b hSX0]
        · by_cases hSY0 : SY b = 0
          · simp [hπ_zero_of_SY a b hSY0]
          · rw [div_self hSX0, div_self hSY0, one_mul, one_mul]
      have hblock :
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = a),
            ∑ j ∈ Finset.univ.filter (fun j ↦ y j = b), ENNReal.ofReal (W i j) =
            π {(a, b)} := by
        simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hW_nonneg _ j)]
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW_nonneg i j),
          hblock_real, ENNReal.ofReal_toReal (measure_ne_top π _)]
      rw [hblock]
    exact houter.trans ((Finset.sum_product (s := imgX) (t := imgY)
      (f := fun p ↦ π {p} • Measure.dirac p)).symm.trans hπ_eq.symm)

end Representation

section Wasserstein

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Discrete coupling Wasserstein upper bound.** For `0 < p < ∞`, every discrete coupling
`W` between `w` and `v` bounds `W_p(finiteProbMeasure x w, finiteProbMeasure y v) ^ p.toReal`
from above by `∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p.toReal`. -/
theorem wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling [EDist X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : ι → X) (y : κ → X)
    {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ} (hW : IsDiscreteCoupling w v W) :
    TauCeti.wassersteinEDist p (finiteProbMeasure x w) (finiteProbMeasure y v) ^ p.toReal ≤
      ∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p.toReal := by
  have hπ := isCoupling_discreteCouplingMeasure x y hW
  have hae : AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (discreteCouplingMeasure x y W) :=
    aemeasurable_discreteCouplingMeasure x y W _
  calc
    TauCeti.wassersteinEDist p (finiteProbMeasure x w) (finiteProbMeasure y v) ^ p.toReal
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (discreteCouplingMeasure x y W) ^ p.toReal :=
          ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_le hπ p) ENNReal.toReal_nonneg
    _ = ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂discreteCouplingMeasure x y W :=
          TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hae
    _ = ∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p.toReal :=
          lintegral_discreteCouplingMeasure x y W (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_ofReal_mul_edist_sq [PseudoMetricSpace X] (x : ι → X) (y : κ → X)
    {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    (∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (∑ i, ∑ j, W i j * dist (x i) (y j) ^ 2) := by
  simp only [ENNReal.toReal_ofNat, edist_dist]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW i j) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg 2, ← ENNReal.ofReal_mul (hW i j)]

/-- **Real quadratic discrete-coupling Wasserstein upper bound.** Every discrete coupling `W`
between `w` and `v` bounds `W₂(finiteProbMeasure x w, finiteProbMeasure y v).toReal ^ 2` from
above by `∑ i, ∑ j, W i j * dist (x i) (y j) ^ 2`. -/
theorem wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling
    [PseudoMetricSpace X] (x : ι → X) (y : κ → X)
    {w : ι → ℝ} {v : κ → ℝ} {W : ι → κ → ℝ} (hW : IsDiscreteCoupling w v W) :
    (TauCeti.wassersteinEDist 2 (finiteProbMeasure x w) (finiteProbMeasure y v)).toReal ^ 2 ≤
      ∑ i, ∑ j, W i j * dist (x i) (y j) ^ 2 := by
  have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    two_ne_zero ENNReal.ofNat_ne_top x y hW
  rw [sum_ofReal_mul_edist_sq x y hW.nonneg, ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _))] at hreal
  exact hreal

/-- **Diagonal quadratic Wasserstein upper bound.** Coupling `finiteProbMeasure x w` and
`finiteProbMeasure y w` along the same index `i : ι` bounds `W₂.toReal ^ 2` by
`∑ i, w i * dist (x i) (y i) ^ 2`. -/
theorem wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_sum [PseudoMetricSpace X]
    (x y : ι → X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (TauCeti.wassersteinEDist 2 (finiteProbMeasure x w) (finiteProbMeasure y w)).toReal ^ 2 ≤
      ∑ i, w i * dist (x i) (y i) ^ 2 := by
  classical
  have hle := wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling x y
    (isDiscreteCoupling_diag hw)
  simpa using hle

private lemma lowerSemicontinuous_ofReal_mul (c : ℝ≥0∞) :
    LowerSemicontinuous fun r : ℝ ↦ ENNReal.ofReal r * c := by
  by_cases hc : c = ⊤
  · subst hc
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦ ?_
    by_cases ha : a = ⊤
    · subst ha; simp [isOpen_empty]
    · have hpre : (fun r : ℝ ↦ ENNReal.ofReal r * ⊤) ⁻¹' Set.Ioi a = Set.Ioi (0 : ℝ) := by
        ext r; simp only [Set.mem_preimage, Set.mem_Ioi]
        by_cases hr : 0 < r
        · simp [hr, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne', Ne.lt_top ha]
        · simp [hr, ENNReal.ofReal_eq_zero.2 (not_lt.1 hr)]
      rw [hpre]; exact isOpen_Ioi
  · exact ((ENNReal.continuous_mul_const hc).comp ENNReal.continuous_ofReal).lowerSemicontinuous

/-- **Discrete attainment of the `p`-Wasserstein distance.** For `0 < p < ∞` and any two weight
vectors `w` and `v`, the `p`-th power `W_p(finiteProbMeasure x w, finiteProbMeasure y v) ^ p.toReal`
is attained by a discrete coupling matrix `W` satisfying `IsDiscreteCoupling w v W`. -/
theorem exists_isDiscreteCoupling_wassersteinEDist_rpow_eq [EDist X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : ι → X) (y : κ → X)
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) :
    ∃ W : ι → κ → ℝ, IsDiscreteCoupling w v W ∧
      TauCeti.wassersteinEDist p (finiteProbMeasure x w) (finiteProbMeasure y v) ^ p.toReal =
        ∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p.toReal := by
  let F : (ι → κ → ℝ) → ℝ≥0∞ :=
    fun W ↦ ∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ p.toReal
  have hFlsc : LowerSemicontinuous F := by
    refine lowerSemicontinuous_sum fun i _ ↦ ?_
    refine lowerSemicontinuous_sum fun j _ ↦ ?_
    exact (lowerSemicontinuous_ofReal_mul (edist (x i) (y j) ^ p.toReal)).comp
      ((continuous_apply j).comp (continuous_apply i))
  have hne : {W : ι → κ → ℝ | IsDiscreteCoupling w v W}.Nonempty :=
    ⟨fun i j ↦ w i * v j, isDiscreteCoupling_mul hw hv⟩
  obtain ⟨W₀, hW₀, hW₀min⟩ :=
    (hFlsc.lowerSemicontinuousOn _).exists_isMinOn hne (isCompact_setOf_isDiscreteCoupling w v)
  refine ⟨W₀, hW₀, le_antisymm
    (wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling hp0 hp x y hW₀) ?_⟩
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hroot : F W₀ ^ (1 / p.toReal) ≤
      TauCeti.wassersteinEDist p (finiteProbMeasure x w) (finiteProbMeasure y v) := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    obtain ⟨W, hW, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hw hv hπ
    have hpow : F W₀ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p
        (discreteCouplingMeasure x y W) ^ p.toReal := by
      rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp (aemeasurable_discreteCouplingMeasure x y W _),
        lintegral_discreteCouplingMeasure]
      exact isMinOn_iff.1 hW₀min W hW
    calc
      F W₀ ^ (1 / p.toReal)
          ≤ (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p
              (discreteCouplingMeasure x y W) ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow hpow (by positivity)
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (discreteCouplingMeasure x y W) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  calc
    F W₀ = (F W₀ ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
    _ ≤ TauCeti.wassersteinEDist p (finiteProbMeasure x w) (finiteProbMeasure y v) ^ p.toReal :=
          ENNReal.rpow_le_rpow hroot hr.le

/-- **Real quadratic discrete attainment of `W₂²`.** For any two weight vectors `w` and `v` on
a pseudometric space with measurable singletons, there exists a discrete coupling `W` attaining
`W₂(finiteProbMeasure x w, finiteProbMeasure y v).toReal ^ 2 =
∑ i, ∑ j, W i j * dist (x i) (y j) ^ 2`. -/
theorem exists_isDiscreteCoupling_wassersteinDist_two_sq_eq [PseudoMetricSpace X]
    (x : ι → X) (y : κ → X) {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v) :
    ∃ W : ι → κ → ℝ, IsDiscreteCoupling w v W ∧
      (TauCeti.wassersteinEDist 2 (finiteProbMeasure x w) (finiteProbMeasure y v)).toReal ^ 2 =
        ∑ i, ∑ j, W i j * dist (x i) (y j) ^ 2 := by
  obtain ⟨W, hW, heq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    two_ne_zero ENNReal.ofNat_ne_top x y hw hv
  refine ⟨W, hW, ?_⟩
  have hreal := congrArg ENNReal.toReal heq
  rw [sum_ofReal_mul_edist_sq x y hW.nonneg, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.nonneg i j) (sq_nonneg _))] at hreal
  exact hreal

/-- **Uniform-measure approximation of finite probability measures.** For `0 < p < ∞` and any
`ε ≠ 0`, every `finiteProbMeasure x w` (with `IsWeightVec w`) is within `ε` in `p`-Wasserstein
distance of a `uniformProbMeasure y` supported on a nonempty finite family `y : Fin N → X` taking
values in `Set.range x`. -/
theorem exists_uniformProbMeasure_wassersteinEDist_le [PseudoMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (x : ι → X) {w : ι → ℝ} (hw : IsWeightVec w) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (N : ℕ) (_ : 0 < N) (y : Fin N → X), (∀ k, y k ∈ Set.range x) ∧
      TauCeti.wassersteinEDist p (finiteProbMeasure x w) (uniformProbMeasure y) ≤ ε := by
  classical
  let _ : IsProbabilityMeasure (finiteProbMeasure x w) :=
    isProbabilityMeasure_finiteProbMeasure x hw
  set s : Finset X := Finset.univ.image x
  obtain ⟨m, hm_pos, hm_le⟩ := TauCeti.exists_nat_weights_wassersteinEDist_le hd hp0 hp
    (finiteProbMeasure_compl_image_eq_zero x w) hε
  set N : ℕ := ∑ a ∈ s, m a
  let P := Σ a : s, Fin (m a.val)
  have hcard : Fintype.card P = N := by
    simp only [P, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach, N]
    exact Finset.sum_attach s m
  let e : Fin N ≃ P := (Fintype.equivFinOfCardEq hcard).symm
  let y : Fin N → X := fun k ↦ (e k).1.val
  refine ⟨N, hm_pos, y, fun k ↦ ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (e k).1.property
    exact ⟨i, hi⟩
  · have hmeas : uniformProbMeasure y =
        (∑ a ∈ s, (m a : ℝ≥0∞))⁻¹ • ∑ a ∈ s, (m a : ℝ≥0∞) • Measure.dirac a := by
      have hN_cast : (N : ℝ≥0∞) = ∑ a ∈ s, (m a : ℝ≥0∞) := by
        simp [N, Nat.cast_sum]
      have hinv : ENNReal.ofReal ((Fintype.card (Fin N) : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
        rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hm_pos),
          ENNReal.ofReal_natCast]
      rw [uniformProbMeasure_def, finiteProbMeasure_def, ← hN_cast]
      simp_rw [hinv, ← Finset.smul_sum]
      congr 1
      calc
        ∑ k : Fin N, Measure.dirac (y k)
            = ∑ q : P, Measure.dirac q.1.val := e.sum_comp (fun q : P ↦ Measure.dirac q.1.val)
        _ = ∑ a : s, ∑ _ : Fin (m a.val), Measure.dirac a.val := Fintype.sum_sigma _
        _ = ∑ a : s, (m a.val : ℝ≥0∞) • Measure.dirac a.val := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
        _ = ∑ a ∈ s, (m a : ℝ≥0∞) • Measure.dirac a := by
              rw [Finset.univ_eq_attach]
              exact Finset.sum_attach s (fun a ↦ (m a : ℝ≥0∞) • Measure.dirac a)
    rw [hmeas]
    exact hm_le

end Wasserstein

/-! ### 4. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-trivial positive witness for `MeasureTheory.IsWeightVec` on `Fin 2`. -/
theorem exists_isWeightVec_finTwo :
    ∃ w : Fin 2 → ℝ, w 0 ≠ w 1 ∧ IsWeightVec w := by
  refine ⟨fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3, by norm_num, ?_⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

/-- Negative witness on `Fin 2` showing that nonnegativity alone does not imply
`MeasureTheory.IsWeightVec`. -/
theorem exists_not_isWeightVec_finTwo_of_nonneg :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ ¬ IsWeightVec w := by
  refine ⟨fun _ ↦ (1 : ℝ), fun _ ↦ zero_le_one, fun h ↦ ?_⟩
  have hs := h.sum_eq_one
  simp at hs

/-- Negative witness on `Fin 2` showing that summing to `1` alone does not imply
`MeasureTheory.IsWeightVec`. -/
theorem exists_not_isWeightVec_finTwo_of_sum_eq_one :
    ∃ w : Fin 2 → ℝ, ∑ i, w i = 1 ∧ ¬ IsWeightVec w := by
  refine ⟨fun i ↦ if i = 0 then (2 : ℝ) else -1, ?_, fun h ↦ ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · have h1 := h.nonneg 1; norm_num at h1

/-- Non-trivial positive witness for `MeasureTheory.IsDiscreteCoupling` on `Fin 2` distinct
from the independent product coupling. -/
theorem exists_isDiscreteCoupling_finTwo :
    ∃ (w v : Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ),
      IsWeightVec w ∧ IsWeightVec v ∧ IsDiscreteCoupling w v W ∧ W ≠ fun i j ↦ w i * v j := by
  let w : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 2⁻¹ else 0
  have hw : IsWeightVec w := isWeightVec_uniform
  refine ⟨w, w, W, hw, hw, ⟨?_, fun i ↦ by fin_cases i <;> simp [W, w],
    fun j ↦ by fin_cases j <;> simp [W, w]⟩, fun heq ↦ ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [W]
  · have h01 := congrFun (congrFun heq 0) 1; norm_num [W, w] at h01

/-- Negative witness on `Fin 2` showing that matching row and column sums without entrywise
nonnegativity fails `MeasureTheory.IsDiscreteCoupling`. -/
theorem exists_not_isDiscreteCoupling_finTwo_of_hasMarginals :
    ∃ (w v : Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ),
      IsWeightVec w ∧ IsWeightVec v ∧ (∀ i, ∑ j, W i j = w i) ∧ (∀ j, ∑ i, W i j = v j) ∧
        ¬ IsDiscreteCoupling w v W := by
  let w : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then -2⁻¹ else 1
  have hw : IsWeightVec w := isWeightVec_uniform
  refine ⟨w, w, W, hw, hw, fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, W, w],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, W, w], fun h ↦ ?_⟩
  have h00 := h.nonneg 0 0; norm_num [W] at h00

/-- Negative witness on `Fin 2` showing that entrywise nonnegativity and unit total sum without
matching marginals fails `MeasureTheory.IsDiscreteCoupling`. -/
theorem exists_not_isDiscreteCoupling_finTwo_of_nonneg :
    ∃ (w v : Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ),
      IsWeightVec w ∧ IsWeightVec v ∧ (∀ i j, 0 ≤ W i j) ∧ (∑ i, ∑ j, W i j = 1) ∧
        ¬ IsDiscreteCoupling w v W := by
  let w : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hw : IsWeightVec w := isWeightVec_uniform
  refine ⟨w, w, W, hw, hw, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W], ?_,
    fun h ↦ ?_⟩
  · simp only [Fin.sum_univ_two, W]; norm_num
  · have h0 := h.sum_snd 0; norm_num [Fin.sum_univ_two, W, w] at h0

end Witnesses

end MeasureTheory
