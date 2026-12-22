module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Compactly Supported Borel Measures and Wasserstein Geometry

Reusable infrastructure for compactly supported finite, nonzero finite, and probability Borel
measures, their polar decomposition, and their canonical `p`-Wasserstein metric and geodesic
geometry on Polish and separable real Banach spaces:

1. **Compactly supported measure spaces**: `CompactSupportMeasure`, `PosCompactSupportMeasure`,
   and `CompactSupportProbabilityMeasure`, with mass, scaling, Diracs, symmetric two-point
   averages, and functorial continuous pushforwards.
2. **Polar decomposition**: positive scaling `smulPos`, normalization `normalize`, `polarEquiv`,
   `optionEquiv`, and `optionPolarEquiv`.
3. **Wasserstein metric and two-point bounds**: finite `p`-moments (`hasFiniteMoment`), injective
   embedding `toWassersteinSpace`, the canonical `p`-Wasserstein metric `wassersteinMetricSpace`
   for `1 ≤ p ≤ ∞`, Dirac formulas, and two-point lower bounds `dist a b / 4 ≤ dist a b / 2 ≤ W_p`.
4. **Geodesic geometry on separable Banach spaces**: linear displacement interpolation preserves
   compact support (`isCompact_support_map_lineMap`), yielding `isGeodesicSpace_wasserstein` for
   all `1 ≤ p ≤ ∞`.
5. **Non-vacuity witnesses on `ℝ`**: Dirac distance, two-point separation, polar evaluation, and
   `W₂`-geodesic witnesses on `ℝ`.

## Main declarations

- `CompactSupportMeasure` (`ext`, `mass`, `smulNNReal`, `dirac`, `map`, `optionEquiv`,
  `optionPolarEquiv`).
- `PosCompactSupportMeasure` (`ext`, `toMeasure`, `mass`, `posMass`, `map`, `normalize`,
  `polarEquiv`).
- `CompactSupportProbabilityMeasure` (`ext`, `toMeasure`, `toCompactSupportMeasure`,
  `toPosCompactSupportMeasure`, `dirac`, `twoPointHalf`, `map`, `smulPos`, `smulPos_injective`,
  `hasFiniteMoment`, `toWassersteinSpace`, `toWassersteinSpace_injective`, `wassersteinDist`,
  `wassersteinMetricSpace`, `wassersteinMetricSpace_dist`, `wassersteinDist_dirac_dirac`,
  `wassersteinDist_dirac_right`, `half_dist_le_wassersteinDist_twoPointHalf_dirac`,
  `quarter_dist_le_wassersteinDist_twoPointHalf_dirac`, `isCompact_support_map_lineMap`,
  `isGeodesicSpace_wasserstein`).

## References

* Luca Lombardini, Francesco Rossi, *Obstructions to extension of Wasserstein distances for
  variable masses*, arXiv:2112.04763 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private support helpers -/

private theorem support_dirac_of_t1 {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    (Measure.dirac x).support = {x} := by
  ext y
  rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    have hpos := hy {x}ᶜ (isOpen_compl_singleton.mem_nhds hne)
    simp at hpos
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

private theorem isCompact_support_dirac {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    IsCompact (Measure.dirac x).support := by
  rw [support_dirac_of_t1]; exact isCompact_singleton

private theorem isCompact_support_smul_measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCompact μ.support) (c : ℝ≥0∞) :
    IsCompact (c • μ).support := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Measure.support_smul_measure c μ hc]; exact hμ

private theorem isCompact_support_map_continuous {X Y : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} (hμ : IsCompact μ.support) {f : X → Y} (hf : Continuous f) :
    IsCompact (μ.map f).support := by
  have hK : IsCompact (f '' μ.support) := hμ.image hf
  have hae : f '' μ.support ∈ ae (μ.map f) :=
    (ae_map_iff hf.measurable.aemeasurable hK.isClosed.measurableSet).2 <|
      (Filter.eventually_mem_set.mpr Measure.support_mem_ae).mono fun x hx ↦
        Set.mem_image_of_mem f hx
  exact hK.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hK.isClosed hae)

/-! ### 1. Compactly supported finite measures -/

/-- A finite measure on a topological measurable space whose topological support is compact. -/
structure CompactSupportMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The underlying measure on `X`. -/
  toMeasure : Measure X
  /-- Finiteness of the underlying measure. -/
  isFiniteMeasure : IsFiniteMeasure toMeasure
  /-- Compactness of the topological support of the underlying measure. -/
  isCompact_support : IsCompact toMeasure.support

namespace CompactSupportMeasure

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Coercion from a compactly supported finite measure to its underlying measure. -/
instance : CoeOut (CompactSupportMeasure X) (Measure X) := ⟨toMeasure⟩

/-- Every compactly supported finite measure has a finite underlying measure. -/
instance instIsFiniteMeasure (μ : CompactSupportMeasure X) : IsFiniteMeasure μ.toMeasure :=
  μ.isFiniteMeasure

/-- The forgetful map `CompactSupportMeasure X → Measure X` is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : CompactSupportMeasure X → Measure X) := by
  intro μ ν h; cases μ; cases ν; congr

/-- Two compactly supported finite measures are equal when their underlying measures agree. -/
@[ext] theorem ext {μ ν : CompactSupportMeasure X} (h : μ.toMeasure = ν.toMeasure) : μ = ν :=
  toMeasure_injective h

/-- The zero measure as a compactly supported finite measure. -/
instance : Zero (CompactSupportMeasure X) := ⟨⟨0, inferInstance, by simp⟩⟩

@[simp] theorem toMeasure_zero : (0 : CompactSupportMeasure X).toMeasure = 0 := (rfl)

/-- The finite real total mass `μ(X)` of a compactly supported finite measure. -/
def mass (μ : CompactSupportMeasure X) : ℝ := μ.toMeasure.real Set.univ

theorem mass_def (μ : CompactSupportMeasure X) : μ.mass = μ.toMeasure.real Set.univ := (rfl)

/-- The total mass of a compactly supported finite measure is nonnegative. -/
theorem mass_nonneg (μ : CompactSupportMeasure X) : 0 ≤ μ.mass := measureReal_nonneg

@[simp] theorem mass_zero : (0 : CompactSupportMeasure X).mass = 0 := by simp [mass]

/-- A compactly supported finite measure has zero total mass if and only if it is zero. -/
theorem mass_eq_zero_iff (μ : CompactSupportMeasure X) : μ.mass = 0 ↔ μ = 0 := by
  rw [mass_def, Measure.real, ENNReal.toReal_eq_zero_iff]
  simp [measure_ne_top, Measure.measure_univ_eq_zero, CompactSupportMeasure.ext_iff]

/-- A compactly supported finite measure has strictly positive mass if and only if it is nonzero. -/
theorem mass_pos_iff (μ : CompactSupportMeasure X) : 0 < μ.mass ↔ μ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right μ.mass_nonneg, not_iff_not, mass_eq_zero_iff]

/-- Nonnegative real scalar multiplication on compactly supported finite measures. -/
def smulNNReal (c : ℝ≥0) (μ : CompactSupportMeasure X) : CompactSupportMeasure X where
  toMeasure := (c : ℝ≥0∞) • μ.toMeasure
  isFiniteMeasure := Measure.smul_finite _ ENNReal.coe_ne_top
  isCompact_support := isCompact_support_smul_measure μ.isCompact_support (c : ℝ≥0∞)

@[simp] theorem toMeasure_smulNNReal (c : ℝ≥0) (μ : CompactSupportMeasure X) :
    (smulNNReal c μ).toMeasure = (c : ℝ≥0∞) • μ.toMeasure := (rfl)

@[simp] theorem mass_smulNNReal (c : ℝ≥0) (μ : CompactSupportMeasure X) :
    (smulNNReal c μ).mass = c * μ.mass := by simp [mass, Measure.real, ENNReal.toReal_mul]

@[simp] theorem smulNNReal_zero_left (μ : CompactSupportMeasure X) : smulNNReal 0 μ = 0 := by
  ext; simp

@[simp] theorem smulNNReal_zero_right (c : ℝ≥0) :
    smulNNReal c (0 : CompactSupportMeasure X) = 0 := by ext; simp

@[simp] theorem smulNNReal_one (μ : CompactSupportMeasure X) : smulNNReal 1 μ = μ := by
  ext; simp

/-- Scaling twice by nonnegative reals multiplies the scalars. -/
theorem smulNNReal_smulNNReal (c d : ℝ≥0) (μ : CompactSupportMeasure X) :
    smulNNReal c (smulNNReal d μ) = smulNNReal (c * d) μ := by ext; simp [smul_smul]

end Basic

section Dirac

variable {X : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

/-- The Dirac measure at `x` as a compactly supported finite measure. -/
def dirac (x : X) : CompactSupportMeasure X where
  toMeasure := Measure.dirac x
  isFiniteMeasure := inferInstance
  isCompact_support := isCompact_support_dirac x

@[simp] theorem toMeasure_dirac (x : X) : (dirac x).toMeasure = Measure.dirac x := (rfl)

@[simp] theorem mass_dirac (x : X) : (dirac x).mass = 1 := by simp [mass]

end Dirac

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward of a compactly supported finite measure along a continuous map. -/
def map (μ : CompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    CompactSupportMeasure Y where
  toMeasure := μ.toMeasure.map f
  isFiniteMeasure := inferInstance
  isCompact_support := isCompact_support_map_continuous μ.isCompact_support hf

@[simp] theorem toMeasure_map (μ : CompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).toMeasure = μ.toMeasure.map f := (rfl)

@[simp] theorem map_zero (f : X → Y) (hf : Continuous f) :
    (0 : CompactSupportMeasure X).map f hf = 0 := by ext; simp

@[simp] theorem mass_map (μ : CompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).mass = μ.mass := by
  simp only [mass, toMeasure_map, Measure.real,
    Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ]

@[simp] theorem map_dirac [T1Space X] (x : X) (f : X → Y) (hf : Continuous f) :
    (dirac x).map f hf = dirac (f x) := by ext; simp [Measure.map_dirac' hf.measurable]

@[simp] theorem map_smulNNReal (c : ℝ≥0) (μ : CompactSupportMeasure X) (f : X → Y)
    (hf : Continuous f) : (smulNNReal c μ).map f hf = smulNNReal c (μ.map f hf) := by
  apply ext
  rw [toMeasure_map, toMeasure_smulNNReal, toMeasure_smulNNReal, toMeasure_map,
    Measure.map_smul _ hf.measurable.aemeasurable]

@[simp] theorem map_id {W : Type*} [TopologicalSpace W] [HereditarilyLindelofSpace W] [T2Space W]
    [MeasurableSpace W] [BorelSpace W] (μ : CompactSupportMeasure W) :
    μ.map id continuous_id = μ := by ext; simp

/-- Continuous pushforward on compactly supported finite measures is functorial. -/
theorem map_comp [HereditarilyLindelofSpace Y] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : CompactSupportMeasure X)
    {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g) :
    (μ.map f hf).map g hg = μ.map (g ∘ f) (hg.comp hf) := by
  ext; simp [Measure.map_map hg.measurable hf.measurable]

end Map

end CompactSupportMeasure

/-! ### 2. Nonzero compactly supported finite measures -/

/-- A nonzero compactly supported finite measure on a topological measurable space. -/
structure PosCompactSupportMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The underlying compactly supported finite measure. -/
  toCompactSupportMeasure : CompactSupportMeasure X
  /-- Witness that the measure is nonzero. -/
  ne_zero : toCompactSupportMeasure ≠ 0

namespace PosCompactSupportMeasure

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Coercion from a nonzero compactly supported measure to a compactly supported finite measure. -/
instance : CoeOut (PosCompactSupportMeasure X) (CompactSupportMeasure X) :=
  ⟨toCompactSupportMeasure⟩

/-- The underlying `Measure X` of a nonzero compactly supported finite measure. -/
def toMeasure (μ : PosCompactSupportMeasure X) : Measure X := μ.toCompactSupportMeasure.toMeasure

theorem toMeasure_def (μ : PosCompactSupportMeasure X) :
    μ.toMeasure = μ.toCompactSupportMeasure.toMeasure := (rfl)

/-- Every nonzero compactly supported measure has a finite underlying measure. -/
instance instIsFiniteMeasure (μ : PosCompactSupportMeasure X) : IsFiniteMeasure μ.toMeasure :=
  μ.toCompactSupportMeasure.isFiniteMeasure

/-- The forgetful map into `CompactSupportMeasure X` is injective. -/
theorem toCompactSupportMeasure_injective :
    Function.Injective (toCompactSupportMeasure :
      PosCompactSupportMeasure X → CompactSupportMeasure X) := by
  intro μ ν h; cases μ; cases ν; congr

/-- The forgetful map into `Measure X` is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : PosCompactSupportMeasure X → Measure X) :=
  CompactSupportMeasure.toMeasure_injective.comp toCompactSupportMeasure_injective

/-- Two nonzero compactly supported measures are equal when their underlying measures agree. -/
@[ext] theorem ext {μ ν : PosCompactSupportMeasure X}
    (h : μ.toCompactSupportMeasure = ν.toCompactSupportMeasure) : μ = ν :=
  toCompactSupportMeasure_injective h

/-- The total mass `μ(X)` of a nonzero compactly supported measure. -/
def mass (μ : PosCompactSupportMeasure X) : ℝ := μ.toCompactSupportMeasure.mass

theorem mass_def (μ : PosCompactSupportMeasure X) :
    μ.mass = μ.toCompactSupportMeasure.mass := (rfl)

/-- The total mass of a nonzero compactly supported measure is strictly positive. -/
theorem mass_pos (μ : PosCompactSupportMeasure X) : 0 < μ.mass :=
  (CompactSupportMeasure.mass_pos_iff _).2 μ.ne_zero

theorem mass_ne_zero (μ : PosCompactSupportMeasure X) : μ.mass ≠ 0 := μ.mass_pos.ne'

/-- The total mass bundled as an element of `Set.Ioi (0 : ℝ)`. -/
def posMass (μ : PosCompactSupportMeasure X) : Set.Ioi (0 : ℝ) := ⟨μ.mass, μ.mass_pos⟩

theorem posMass_def (μ : PosCompactSupportMeasure X) : μ.posMass = ⟨μ.mass, μ.mass_pos⟩ := (rfl)

@[simp] theorem coe_posMass (μ : PosCompactSupportMeasure X) : (μ.posMass : ℝ) = μ.mass := (rfl)

end Basic

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward of a nonzero compactly supported measure along a continuous map. -/
def map (μ : PosCompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    PosCompactSupportMeasure Y where
  toCompactSupportMeasure := μ.toCompactSupportMeasure.map f hf
  ne_zero := by
    intro h
    have hmass : (μ.toCompactSupportMeasure.map f hf).mass = 0 := by
      rw [h, CompactSupportMeasure.mass_zero]
    rw [CompactSupportMeasure.mass_map] at hmass
    exact μ.mass_ne_zero hmass

@[simp] theorem toCompactSupportMeasure_map (μ : PosCompactSupportMeasure X) (f : X → Y)
    (hf : Continuous f) :
    (μ.map f hf).toCompactSupportMeasure = μ.toCompactSupportMeasure.map f hf := (rfl)

@[simp] theorem toMeasure_map (μ : PosCompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).toMeasure = μ.toMeasure.map f := (rfl)

@[simp] theorem mass_map (μ : PosCompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).mass = μ.mass := CompactSupportMeasure.mass_map _ f hf

@[simp] theorem posMass_map (μ : PosCompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).posMass = μ.posMass := Subtype.ext (mass_map μ f hf)

@[simp] theorem map_id {W : Type*} [TopologicalSpace W] [HereditarilyLindelofSpace W] [T2Space W]
    [MeasurableSpace W] [BorelSpace W] (μ : PosCompactSupportMeasure W) :
    μ.map id continuous_id = μ := by ext; simp

/-- Continuous pushforward on nonzero compactly supported measures is functorial. -/
theorem map_comp [HereditarilyLindelofSpace Y] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : PosCompactSupportMeasure X)
    {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g) :
    (μ.map f hf).map g hg = μ.map (g ∘ f) (hg.comp hf) := by
  ext; simp [CompactSupportMeasure.map_comp]

end Map

end PosCompactSupportMeasure

/-! ### 3. Compactly supported probability measures -/

/-- A probability measure on a topological measurable space whose topological support is compact. -/
structure CompactSupportProbabilityMeasure (X : Type*) [TopologicalSpace X]
    [MeasurableSpace X] where
  /-- The underlying probability measure on `X`. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Compactness of the topological support of the underlying measure. -/
  isCompact_support : IsCompact (toProbabilityMeasure : Measure X).support

namespace CompactSupportProbabilityMeasure

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Coercion from a compactly supported probability measure to `ProbabilityMeasure X`. -/
instance : CoeOut (CompactSupportProbabilityMeasure X) (ProbabilityMeasure X) :=
  ⟨toProbabilityMeasure⟩

/-- The underlying `Measure X` of a compactly supported probability measure. -/
def toMeasure (μ : CompactSupportProbabilityMeasure X) : Measure X :=
  (μ.toProbabilityMeasure : Measure X)

/-- Definitional characterization of `CompactSupportProbabilityMeasure.toMeasure`. -/
theorem toMeasure_def (μ : CompactSupportProbabilityMeasure X) :
    μ.toMeasure = (μ.toProbabilityMeasure : Measure X) := (rfl)

/-- The underlying measure of a compactly supported probability measure is a probability measure. -/
instance instIsProbabilityMeasure (μ : CompactSupportProbabilityMeasure X) :
    IsProbabilityMeasure μ.toMeasure := μ.toProbabilityMeasure.prop

/-- The forgetful map into `ProbabilityMeasure X` is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure :
      CompactSupportProbabilityMeasure X → ProbabilityMeasure X) := by
  intro μ ν h; cases μ; cases ν; congr

/-- The forgetful map into `Measure X` is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : CompactSupportProbabilityMeasure X → Measure X) :=
  ProbabilityMeasure.toMeasure_injective.comp toProbabilityMeasure_injective

/-- Two compactly supported probability measures are equal when their probability measures agree. -/
@[ext] theorem ext {μ ν : CompactSupportProbabilityMeasure X}
    (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν :=
  toProbabilityMeasure_injective h

/-- View a compactly supported probability measure as a compactly supported finite measure. -/
def toCompactSupportMeasure (μ : CompactSupportProbabilityMeasure X) :
    CompactSupportMeasure X where
  toMeasure := μ.toMeasure
  isFiniteMeasure := inferInstance
  isCompact_support := μ.isCompact_support

@[simp] theorem toCompactSupportMeasure_toMeasure (μ : CompactSupportProbabilityMeasure X) :
    μ.toCompactSupportMeasure.toMeasure = μ.toMeasure := (rfl)

@[simp] theorem toCompactSupportMeasure_mass (μ : CompactSupportProbabilityMeasure X) :
    μ.toCompactSupportMeasure.mass = 1 := by
  simp [CompactSupportMeasure.mass, toCompactSupportMeasure]

/-- Every compactly supported probability measure is nonzero as a compactly supported measure. -/
theorem toCompactSupportMeasure_ne_zero (μ : CompactSupportProbabilityMeasure X) :
    μ.toCompactSupportMeasure ≠ 0 := by
  rw [← CompactSupportMeasure.mass_pos_iff, toCompactSupportMeasure_mass]; exact zero_lt_one

/-- View a compactly supported probability measure as a nonzero compactly supported measure. -/
def toPosCompactSupportMeasure (μ : CompactSupportProbabilityMeasure X) :
    PosCompactSupportMeasure X where
  toCompactSupportMeasure := μ.toCompactSupportMeasure
  ne_zero := μ.toCompactSupportMeasure_ne_zero

@[simp] theorem toPosCompactSupportMeasure_toCompactSupportMeasure
    (μ : CompactSupportProbabilityMeasure X) :
    μ.toPosCompactSupportMeasure.toCompactSupportMeasure = μ.toCompactSupportMeasure := (rfl)

@[simp] theorem toPosCompactSupportMeasure_toMeasure (μ : CompactSupportProbabilityMeasure X) :
    μ.toPosCompactSupportMeasure.toMeasure = μ.toMeasure := (rfl)

@[simp] theorem toPosCompactSupportMeasure_mass (μ : CompactSupportProbabilityMeasure X) :
    μ.toPosCompactSupportMeasure.mass = 1 := μ.toCompactSupportMeasure_mass

end Basic

section Atomic

variable {X : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

/-- The Dirac probability measure at `x` as a compactly supported probability measure. -/
def dirac (x : X) : CompactSupportProbabilityMeasure X where
  toProbabilityMeasure := diracProba x
  isCompact_support := isCompact_support_dirac x

@[simp] theorem toProbabilityMeasure_dirac (x : X) :
    (dirac x).toProbabilityMeasure = diracProba x := (rfl)

@[simp] theorem toMeasure_dirac (x : X) : (dirac x).toMeasure = Measure.dirac x := (rfl)

/-- The symmetric two-point average `½ δ_a + ½ δ_b` as a compactly supported probability measure. -/
def twoPointHalf (a b : X) : CompactSupportProbabilityMeasure X where
  toProbabilityMeasure :=
    ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b,
      ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩
  isCompact_support := by
    have hne : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
    change IsCompact ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b).support
    rw [Measure.support_add, Measure.support_smul_measure _ _ hne,
      Measure.support_smul_measure _ _ hne]
    exact (isCompact_support_dirac a).union (isCompact_support_dirac b)

@[simp] theorem toMeasure_twoPointHalf (a b : X) :
    (twoPointHalf a b).toMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b := (rfl)

@[simp] theorem twoPointHalf_self (a : X) : twoPointHalf a a = dirac a :=
  toMeasure_injective <| by simp [← add_smul, ENNReal.inv_two_add_inv_two]

/-- The symmetric two-point average is commutative in its two atoms. -/
theorem twoPointHalf_comm (a b : X) : twoPointHalf a b = twoPointHalf b a :=
  toMeasure_injective <| by simp [add_comm]

end Atomic

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward of a compactly supported probability measure along a continuous map. -/
def map (μ : CompactSupportProbabilityMeasure X) (f : X → Y) (hf : Continuous f) :
    CompactSupportProbabilityMeasure Y where
  toProbabilityMeasure := μ.toProbabilityMeasure.map f
  isCompact_support := isCompact_support_map_continuous μ.isCompact_support hf

@[simp] theorem toProbabilityMeasure_map (μ : CompactSupportProbabilityMeasure X) (f : X → Y)
    (hf : Continuous f) :
    (μ.map f hf).toProbabilityMeasure = μ.toProbabilityMeasure.map f := (rfl)

@[simp] theorem toMeasure_map (μ : CompactSupportProbabilityMeasure X) (f : X → Y)
    (hf : Continuous f) : (μ.map f hf).toMeasure = μ.toMeasure.map f := (rfl)

@[simp] theorem map_dirac [T1Space X] (x : X) (f : X → Y) (hf : Continuous f) :
    (dirac x).map f hf = dirac (f x) :=
  toMeasure_injective <| by simp [Measure.map_dirac' hf.measurable]

@[simp] theorem map_id {W : Type*} [TopologicalSpace W] [HereditarilyLindelofSpace W] [T2Space W]
    [MeasurableSpace W] [BorelSpace W] (μ : CompactSupportProbabilityMeasure W) :
    μ.map id continuous_id = μ := toMeasure_injective <| by simp

/-- Continuous pushforward on compactly supported probability measures is functorial. -/
theorem map_comp [HereditarilyLindelofSpace Y] [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : CompactSupportProbabilityMeasure X)
    {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g) :
    (μ.map f hf).map g hg = μ.map (g ∘ f) (hg.comp hf) :=
  toMeasure_injective <| by simp [Measure.map_map hg.measurable hf.measurable]

end Map

/-! ### 4. Polar decomposition -/

section Polar

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Scale a compactly supported probability measure by a strictly positive real mass to obtain a
nonzero compactly supported finite measure. -/
def smulPos (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    PosCompactSupportMeasure X where
  toCompactSupportMeasure :=
    { toMeasure := ENNReal.ofReal (m : ℝ) • μ.toMeasure
      isFiniteMeasure := Measure.smul_finite _ ENNReal.ofReal_ne_top
      isCompact_support := isCompact_support_smul_measure μ.isCompact_support _ }
  ne_zero := by
    rw [← CompactSupportMeasure.mass_pos_iff]
    change 0 < (ENNReal.ofReal (m : ℝ) • μ.toMeasure).real Set.univ
    have hm : 0 < (m : ℝ) := m.property
    simp [Measure.real, ENNReal.toReal_ofReal hm.le, hm]

@[simp] theorem smulPos_toMeasure (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (smulPos m μ).toMeasure = ENNReal.ofReal (m : ℝ) • μ.toMeasure := (rfl)

@[simp] theorem smulPos_mass (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (smulPos m μ).mass = m := by
  have hm : 0 ≤ (m : ℝ) := le_of_lt m.property
  simp [PosCompactSupportMeasure.mass, CompactSupportMeasure.mass,
    ← PosCompactSupportMeasure.toMeasure_def, Measure.real, ENNReal.toReal_ofReal hm]

@[simp] theorem smulPos_posMass (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (smulPos m μ).posMass = m := Subtype.ext (smulPos_mass m μ)

@[simp] theorem map_smulPos [HereditarilyLindelofSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X)
    (f : X → Y) (hf : Continuous f) :
    (smulPos m μ).map f hf = smulPos m (μ.map f hf) :=
  PosCompactSupportMeasure.toMeasure_injective <| by
    rw [PosCompactSupportMeasure.toMeasure_map, smulPos_toMeasure, smulPos_toMeasure,
      toMeasure_map, Measure.map_smul _ hf.measurable.aemeasurable]

/-- Joint injectivity of `(m, μ) ↦ smulPos m μ`: equal scaled probability measures have the same
positive mass and the same normalized probability measure. -/
theorem smulPos_injective :
    Function.Injective
      (fun p : Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X ↦ smulPos p.1 p.2) := by
  rintro ⟨m₁, μ₁⟩ ⟨m₂, μ₂⟩ h
  have hm : m₁ = m₂ := by simpa using congrArg PosCompactSupportMeasure.posMass h
  subst hm
  have hmeas : ENNReal.ofReal (m₁ : ℝ) • μ₁.toMeasure = ENNReal.ofReal (m₁ : ℝ) • μ₂.toMeasure :=
    congrArg PosCompactSupportMeasure.toMeasure h
  have hm0 : ENNReal.ofReal (m₁ : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 m₁.property).ne'
  have hμ : μ₁ = μ₂ := toMeasure_injective <| by
    have hinv := congrArg ((ENNReal.ofReal (m₁ : ℝ))⁻¹ • ·) hmeas
    simpa [smul_smul, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top] using hinv
  exact Prod.ext rfl hμ

@[simp] theorem smulPos_inj {m₁ m₂ : Set.Ioi (0 : ℝ)} {μ₁ μ₂ : CompactSupportProbabilityMeasure X} :
    smulPos m₁ μ₁ = smulPos m₂ μ₂ ↔ m₁ = m₂ ∧ μ₁ = μ₂ :=
  ⟨fun h ↦ Prod.mk.inj (smulPos_injective h), fun ⟨hm, hμ⟩ ↦ hm ▸ hμ ▸ rfl⟩

/-- For a fixed positive mass `m`, `smulPos m` is injective on compactly supported probabilities. -/
theorem smulPos_right_injective (m : Set.Ioi (0 : ℝ)) :
    Function.Injective (smulPos (X := X) m) := fun _ _ h ↦ (smulPos_inj.1 h).2

end Polar

end CompactSupportProbabilityMeasure

namespace PosCompactSupportMeasure

section Polar

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]

private theorem measure_univ_ne_zero (μ : PosCompactSupportMeasure X) :
    μ.toMeasure Set.univ ≠ 0 := fun h ↦
  μ.ne_zero (CompactSupportMeasure.ext (Measure.measure_univ_eq_zero.1 h))

/-- Normalize a nonzero compactly supported measure to a compactly supported probability measure
by dividing by its total mass. -/
def normalize (μ : PosCompactSupportMeasure X) : CompactSupportProbabilityMeasure X where
  toProbabilityMeasure :=
    ⟨(μ.toMeasure Set.univ)⁻¹ • μ.toMeasure,
      ⟨by
        rw [smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel (measure_univ_ne_zero μ) (measure_ne_top _ _)]⟩⟩
  isCompact_support :=
    isCompact_support_smul_measure μ.toCompactSupportMeasure.isCompact_support _

@[simp] theorem toMeasure_normalize (μ : PosCompactSupportMeasure X) :
    μ.normalize.toMeasure = (μ.toMeasure Set.univ)⁻¹ • μ.toMeasure := (rfl)

@[simp] theorem normalize_smulPos (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (CompactSupportProbabilityMeasure.smulPos m μ).normalize = μ :=
  CompactSupportProbabilityMeasure.toMeasure_injective <| by
    have hm0 : ENNReal.ofReal (m : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 m.property).ne'
    simp [smul_smul, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top]

@[simp] theorem smulPos_normalize (μ : PosCompactSupportMeasure X) :
    CompactSupportProbabilityMeasure.smulPos μ.posMass μ.normalize = μ :=
  toMeasure_injective <| by
    rw [CompactSupportProbabilityMeasure.smulPos_toMeasure, toMeasure_normalize, coe_posMass,
      mass_def, CompactSupportMeasure.mass_def, ← toMeasure_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _), smul_smul,
      ENNReal.mul_inv_cancel (measure_univ_ne_zero μ) (measure_ne_top _ _), one_smul]

@[simp] theorem map_normalize [HereditarilyLindelofSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : PosCompactSupportMeasure X) (f : X → Y) (hf : Continuous f) :
    (μ.map f hf).normalize = μ.normalize.map f hf :=
  CompactSupportProbabilityMeasure.toMeasure_injective <| by
    rw [toMeasure_normalize, CompactSupportProbabilityMeasure.toMeasure_map, toMeasure_normalize,
      toMeasure_map, Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.map_smul _ hf.measurable.aemeasurable]

/-- Polar decomposition identifying nonzero compactly supported finite measures with pairs of a
strictly positive real mass and a compactly supported probability measure. -/
def polarEquiv :
    PosCompactSupportMeasure X ≃ Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X where
  toFun μ := (μ.posMass, μ.normalize)
  invFun p := CompactSupportProbabilityMeasure.smulPos p.1 p.2
  left_inv μ := smulPos_normalize μ
  right_inv p := Prod.ext (CompactSupportProbabilityMeasure.smulPos_posMass p.1 p.2)
    (normalize_smulPos p.1 p.2)

@[simp] theorem polarEquiv_apply (μ : PosCompactSupportMeasure X) :
    polarEquiv μ = (μ.posMass, μ.normalize) := (rfl)

@[simp] theorem polarEquiv_symm_apply (p : Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X) :
    polarEquiv.symm p = CompactSupportProbabilityMeasure.smulPos p.1 p.2 := (rfl)

end Polar

end PosCompactSupportMeasure

namespace CompactSupportMeasure

section OptionPolar

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Canonical splitting of compactly supported finite measures into the zero measure and nonzero
compactly supported measures. -/
def optionEquiv : CompactSupportMeasure X ≃ Option (PosCompactSupportMeasure X) where
  toFun μ :=
    have := Classical.propDecidable (μ = 0)
    if h : μ = 0 then none else some ⟨μ, h⟩
  invFun := Option.elim' 0 PosCompactSupportMeasure.toCompactSupportMeasure
  left_inv μ := by
    classical
    by_cases h : μ = 0 <;> simp [h]
  right_inv x := by
    classical
    cases x with
    | none => simp
    | some μ => simp [μ.ne_zero]

@[simp] theorem optionEquiv_zero : optionEquiv (0 : CompactSupportMeasure X) = none := by
  classical
  simp [optionEquiv]

@[simp] theorem optionEquiv_coe (μ : PosCompactSupportMeasure X) :
    optionEquiv (μ : CompactSupportMeasure X) = some μ := by
  classical
  simp [optionEquiv, μ.ne_zero]

@[simp] theorem optionEquiv_symm_none :
    optionEquiv.symm (none : Option (PosCompactSupportMeasure X)) = 0 := (rfl)

@[simp] theorem optionEquiv_symm_some (μ : PosCompactSupportMeasure X) :
    optionEquiv.symm (some μ) = μ := (rfl)

/-- Canonical decomposition of compactly supported finite measures into `{0}` together with polar
coordinates `Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X`. -/
def optionPolarEquiv :
    CompactSupportMeasure X ≃
      Option (Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X) :=
  optionEquiv.trans (Equiv.optionCongr PosCompactSupportMeasure.polarEquiv)

@[simp] theorem optionPolarEquiv_zero : optionPolarEquiv (0 : CompactSupportMeasure X) = none := by
  simp [optionPolarEquiv]

@[simp] theorem optionPolarEquiv_smulPos (m : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure X) :
    optionPolarEquiv
      (CompactSupportProbabilityMeasure.smulPos m μ : CompactSupportMeasure X) =
      some (m, μ) := by simp [optionPolarEquiv]

@[simp] theorem optionPolarEquiv_symm_none :
    optionPolarEquiv.symm
      (none : Option (Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X)) = 0 := (rfl)

@[simp] theorem optionPolarEquiv_symm_some
    (p : Set.Ioi (0 : ℝ) × CompactSupportProbabilityMeasure X) :
    optionPolarEquiv.symm (some p) =
      (CompactSupportProbabilityMeasure.smulPos p.1 p.2 : CompactSupportMeasure X) := (rfl)

end OptionPolar

end CompactSupportMeasure

/-! ### 5. Wasserstein metric geometry on compactly supported probability measures -/

namespace CompactSupportProbabilityMeasure

section WassersteinBasic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The real-valued `p`-Wasserstein distance between compactly supported probability measures. -/
def wassersteinDist (p : ℝ≥0∞) (μ ν : CompactSupportProbabilityMeasure X) : ℝ :=
  (TauCeti.wassersteinEDist p
    ((μ : ProbabilityMeasure X) : Measure X)
    ((ν : ProbabilityMeasure X) : Measure X)).toReal

/-- Definitional characterization of `CompactSupportProbabilityMeasure.wassersteinDist`. -/
theorem wassersteinDist_def (p : ℝ≥0∞) (μ ν : CompactSupportProbabilityMeasure X) :
    wassersteinDist p μ ν =
      (TauCeti.wassersteinEDist p
        ((μ : ProbabilityMeasure X) : Measure X)
        ((ν : ProbabilityMeasure X) : Measure X)).toReal := (rfl)

/-- The real-valued `p`-Wasserstein distance is always nonnegative. -/
theorem wassersteinDist_nonneg (p : ℝ≥0∞) (μ ν : CompactSupportProbabilityMeasure X) :
    0 ≤ wassersteinDist p μ ν := ENNReal.toReal_nonneg

variable [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]

/-- Every compactly supported probability measure on a hereditarily Lindelöf pseudometric space
has finite `p`-th moment for every exponent `p ∈ [0, ∞]`. -/
theorem hasFiniteMoment (p : ℝ≥0∞) (μ : CompactSupportProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p ((μ : ProbabilityMeasure X) : Measure X) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ((μ : ProbabilityMeasure X) : Measure X)
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ μ.isCompact_support.isBounded
    Measure.support_mem_ae

/-- Canonical inclusion of compactly supported probability measures into
`TauCeti.WassersteinSpace p X`. -/
def toWassersteinSpace (p : ℝ≥0∞) (μ : CompactSupportProbabilityMeasure X) :
    TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (μ : ProbabilityMeasure X) (μ.hasFiniteMoment p)

@[simp] theorem toProbabilityMeasure_toWassersteinSpace (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure X) :
    (μ.toWassersteinSpace p : ProbabilityMeasure X) = (μ : ProbabilityMeasure X) :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- The canonical inclusion `CompactSupportProbabilityMeasure X → TauCeti.WassersteinSpace p X`
is injective. -/
theorem toWassersteinSpace_injective (p : ℝ≥0∞) :
    Function.Injective (toWassersteinSpace (X := X) p) := by
  intro μ ν h
  have hp := congrArg TauCeti.WassersteinSpace.toProbabilityMeasure h
  rw [toProbabilityMeasure_toWassersteinSpace, toProbabilityMeasure_toWassersteinSpace] at hp
  exact ext hp

end WassersteinBasic

section WassersteinBorel

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Any two compactly supported probability measures lie at finite extended `p`-Wasserstein
distance. -/
theorem wassersteinEDist_ne_top (p : ℝ≥0∞) (μ ν : CompactSupportProbabilityMeasure X) :
    TauCeti.wassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X)
      ((ν : ProbabilityMeasure X) : Measure X) ≠ ∞ := by
  simpa only [toProbabilityMeasure_toWassersteinSpace] using
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (μ.toWassersteinSpace p) (ν.toWassersteinSpace p)

@[simp] theorem wassersteinDist_self (p : ℝ≥0∞) (μ : CompactSupportProbabilityMeasure X) :
    wassersteinDist p μ μ = 0 := by
  simp [wassersteinDist, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]

/-- The `p`-Wasserstein distance on compactly supported probability measures is symmetric. -/
theorem wassersteinDist_comm (p : ℝ≥0∞) (μ ν : CompactSupportProbabilityMeasure X) :
    wassersteinDist p μ ν = wassersteinDist p ν μ := by
  rw [wassersteinDist_def, wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist]

end WassersteinBorel

section WassersteinMetric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

@[simp] theorem wassersteinDist_dirac_dirac [MeasurableSingletonClass X] {p : ℝ≥0∞} (hp : p ≠ 0)
    (x y : X) : wassersteinDist p (dirac x) (dirac y) = dist x y := by
  rw [wassersteinDist_def]
  change (TauCeti.wassersteinEDist p (Measure.dirac x) (Measure.dirac y)).toReal = dist x y
  rw [TauCeti.wassersteinEDist_dirac_dirac hp x y, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

variable [BorelSpace X] [SecondCountableTopology X]

/-- The `p`-Wasserstein distance from `μ` to `δ_x` equals the real `L^p(μ)` seminorm of
`y ↦ edist y x`. -/
theorem wassersteinDist_dirac_right (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure X) (x : X) :
    wassersteinDist p μ (dirac x) =
      (eLpNorm (fun y ↦ edist y x) p ((μ : ProbabilityMeasure X) : Measure X)).toReal := by
  rw [wassersteinDist_def]
  change (TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
    (Measure.dirac x)).toReal = _
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]

/-- The `p`-Wasserstein distance from `δ_x` to `μ` equals the real `L^p(μ)` seminorm of
`y ↦ edist x y`. -/
theorem wassersteinDist_dirac_left (p : ℝ≥0∞)
    (x : X) (μ : CompactSupportProbabilityMeasure X) :
    wassersteinDist p (dirac x) μ =
      (eLpNorm (fun y ↦ edist x y) p ((μ : ProbabilityMeasure X) : Measure X)).toReal := by
  rw [wassersteinDist_def]
  change (TauCeti.wassersteinEDist p (Measure.dirac x)
    ((μ : ProbabilityMeasure X) : Measure X)).toReal = _
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist]

/-- Sharp midpoint lower bound: for every `1 ≤ p ≤ ∞` and all `a, b, x : X`,
`dist a b / 2 ≤ wassersteinDist p (twoPointHalf a b) (dirac x)`. -/
theorem half_dist_le_wassersteinDist_twoPointHalf_dirac {p : ℝ≥0∞} (hp : 1 ≤ p) (a b x : X) :
    dist a b / 2 ≤ wassersteinDist p (twoPointHalf a b) (dirac x) := by
  let μ : Measure X := ((twoPointHalf a b : ProbabilityMeasure X) : Measure X)
  have h1 : ENNReal.ofReal (dist a b / 2) ≤ TauCeti.wassersteinEDist 1 μ (Measure.dirac x) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [show μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b from rfl,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ measurable_edist_left, lintegral_dirac' _ measurable_edist_left,
      smul_eq_mul, smul_eq_mul, ← mul_add, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← edist_dist]
    gcongr
    simpa only [edist_comm b x] using edist_triangle a x b
  have hmono : TauCeti.wassersteinEDist 1 μ (Measure.dirac x) ≤
      TauCeti.wassersteinEDist p μ (Measure.dirac x) :=
    TauCeti.wassersteinEDist_mono_exponent hp _ _
  have htoReal := ENNReal.toReal_mono (wassersteinEDist_ne_top p (twoPointHalf a b) (dirac x))
    (h1.trans hmono)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Two-point separation lower bound: for every `1 ≤ p ≤ ∞` and all `a, b, x : X`,
`dist a b / 4 ≤ wassersteinDist p (twoPointHalf a b) (dirac x)`. -/
theorem quarter_dist_le_wassersteinDist_twoPointHalf_dirac {p : ℝ≥0∞} (hp : 1 ≤ p) (a b x : X) :
    dist a b / 4 ≤ wassersteinDist p (twoPointHalf a b) (dirac x) := by
  have hhalf := half_dist_le_wassersteinDist_twoPointHalf_dirac hp a b x
  have h0 : 0 ≤ dist a b := dist_nonneg
  linarith

variable [CompleteSpace X]

/-- The canonical `p`-Wasserstein metric space structure on `CompactSupportProbabilityMeasure X`
over a Polish metric space `X` for `1 ≤ p ≤ ∞`, induced by `toWassersteinSpace p`. -/
@[instance_reducible]
def wassersteinMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p) :
    MetricSpace (CompactSupportProbabilityMeasure X) :=
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  MetricSpace.induced (toWassersteinSpace p) (toWassersteinSpace_injective p) inferInstance

@[simp] theorem wassersteinMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p)
    (μ ν : CompactSupportProbabilityMeasure X) :
    @dist (CompactSupportProbabilityMeasure X)
      (wassersteinMetricSpace (X := X) p hp).toDist μ ν =
      wassersteinDist p μ ν := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  change dist (μ.toWassersteinSpace p) (ν.toWassersteinSpace p) = wassersteinDist p μ ν
  rw [TauCeti.WassersteinSpace.dist_def, toProbabilityMeasure_toWassersteinSpace,
    toProbabilityMeasure_toWassersteinSpace, wassersteinDist_def]

end WassersteinMetric

/-! ### 6. Geodesic geometry on separable real Banach spaces -/

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear displacement interpolation along any coupling of compactly supported probability
measures preserves compactness of support. -/
theorem isCompact_support_map_lineMap (μ ν : CompactSupportProbabilityMeasure E)
    {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    (t : ℝ) :
    IsCompact (π.map fun z : E × E ↦ (1 - t) • z.1 + t • z.2).support := by
  let φ : E × E → E := fun z ↦ (1 - t) • z.1 + t • z.2
  have hφ : Continuous φ := by fun_prop
  have hKt : IsCompact (φ '' (μ.toMeasure.support ×ˢ ν.toMeasure.support)) :=
    (μ.isCompact_support.prod ν.isCompact_support).image hφ
  have hcompl : (μ.toMeasure.support ×ˢ ν.toMeasure.support)ᶜ =
      Prod.fst ⁻¹' μ.toMeasure.supportᶜ ∪ Prod.snd ⁻¹' ν.toMeasure.supportᶜ := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_preimage]; tauto
  have hfst0 : π (Prod.fst ⁻¹' μ.toMeasure.supportᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst Measure.isOpen_compl_support.measurableSet,
      ← Measure.fst, hπ.fst_eq]
    exact Measure.measure_compl_support
  have hsnd0 : π (Prod.snd ⁻¹' ν.toMeasure.supportᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd Measure.isOpen_compl_support.measurableSet,
      ← Measure.snd, hπ.snd_eq]
    exact Measure.measure_compl_support
  have hprod_ae : μ.toMeasure.support ×ˢ ν.toMeasure.support ∈ ae π := by
    rw [mem_ae_iff, hcompl]; exact measure_union_null hfst0 hsnd0
  have hKt_ae : φ '' (μ.toMeasure.support ×ˢ ν.toMeasure.support) ∈ ae (π.map φ) :=
    (ae_map_iff hφ.measurable.aemeasurable hKt.isClosed.measurableSet).2 <|
      (Filter.eventually_mem_set.mpr hprod_ae).mono fun z hz ↦ Set.mem_image_of_mem φ hz
  exact hKt.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hKt.isClosed hKt_ae)

/-- On any separable real Banach space `E` and for every `1 ≤ p ≤ ∞`, the space of compactly
supported probability measures with the `p`-Wasserstein metric is a geodesic metric space via
linear displacement interpolation of optimal couplings. -/
theorem isGeodesicSpace_wasserstein [CompleteSpace E] (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @TauCeti.IsGeodesicSpace (CompactSupportProbabilityMeasure E)
      (wassersteinMetricSpace (X := E) p hp).toPseudoMetricSpace := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  refine @TauCeti.IsGeodesicSpace.mk (CompactSupportProbabilityMeasure E)
    (wassersteinMetricSpace (X := E) p hp).toPseudoMetricSpace fun μ ν ↦ ?_
  let μ' : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let ν' : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  have hcoup : ∃ π, TauCeti.IsCoupling π μ' ν' := ⟨μ'.prod ν', TauCeti.isCoupling_prod _ _⟩
  obtain ⟨π, hπ, hπopt⟩ : ∃ π, TauCeti.IsCoupling π μ' ν' ∧
      eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π = TauCeti.wassersteinEDist p μ' ν' := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · exact TauCeti.exists_isCoupling_eLpNorm_top_eq_wassersteinEDist _ _ hcoup
    · exact TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
        (zero_lt_one.trans_le hp).ne' hp' _ _ hcoup
  have hπW : TauCeti.IsCoupling π
      ((μ.toWassersteinSpace p : ProbabilityMeasure E) : Measure E)
      ((ν.toWassersteinSpace p : ProbabilityMeasure E) : Measure E) := by
    simpa only [toProbabilityMeasure_toWassersteinSpace] using hπ
  have hoptW : eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π =
      TauCeti.wassersteinEDist p
        ((μ.toWassersteinSpace p : ProbabilityMeasure E) : Measure E)
        ((ν.toWassersteinSpace p : ProbabilityMeasure E) : Measure E) := by
    simpa only [toProbabilityMeasure_toWassersteinSpace] using hπopt
  obtain ⟨γ, hγ, hγt⟩ := TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul
    (μ := μ.toWassersteinSpace p) (ν := ν.toWassersteinSpace p) hπW hoptW
  have hcomp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IsCompact ((γ t : ProbabilityMeasure E) : Measure E).support := by
    rw [hγt t ht]; exact isCompact_support_map_lineMap μ ν hπ t
  classical
  let γ' : ℝ → CompactSupportProbabilityMeasure E := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨(γ t : ProbabilityMeasure E), hcomp t ht⟩ else μ
  have hγ'W (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (γ' t).toWassersteinSpace p = γ t := by
    apply TauCeti.WassersteinSpace.ext
    rw [toProbabilityMeasure_toWassersteinSpace]
    dsimp only [γ']; rw [dite_eq_left ht]
  refine ⟨γ', @TauCeti.IsGeodesicSegment.mk (CompactSupportProbabilityMeasure E)
    (wassersteinMetricSpace (X := E) p hp).toPseudoMetricSpace γ' μ ν ?_ ?_ ?_⟩
  · apply toWassersteinSpace_injective p
    rw [hγ'W 0 (left_mem_Icc.2 zero_le_one), hγ.source]
  · apply toWassersteinSpace_injective p
    rw [hγ'W 1 (right_mem_Icc.2 zero_le_one), hγ.target]
  · intro s hs t ht
    change dist ((γ' s).toWassersteinSpace p) ((γ' t).toWassersteinSpace p) =
      |s - t| * dist (μ.toWassersteinSpace p) (ν.toWassersteinSpace p)
    rw [hγ'W s hs, hγ'W t ht]; exact hγ.dist_eq s hs t ht

end Geodesic

/-! ### 7. Concrete non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- Concrete witness on `ℝ`: the `p`-Wasserstein distance between `δ_0` and `δ_1` is `1` for every
nonzero exponent `p`. -/
theorem wassersteinDist_dirac_zero_one_real {p : ℝ≥0∞} (hp : p ≠ 0) :
    wassersteinDist p (dirac (0 : ℝ)) (dirac (1 : ℝ)) = 1 := by
  rw [wassersteinDist_dirac_dirac hp]; norm_num

/-- Concrete witness on `ℝ`: for every `1 ≤ p ≤ ∞` and every `x : ℝ`, the `p`-Wasserstein
distance from `½ δ_0 + ½ δ_4` to `δ_x` is at least `1`. -/
theorem one_le_wassersteinDist_twoPointHalf_zero_four_dirac_real {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : ℝ) : 1 ≤ wassersteinDist p (twoPointHalf (0 : ℝ) 4) (dirac x) := by
  have h := quarter_dist_le_wassersteinDist_twoPointHalf_dirac hp (0 : ℝ) 4 x
  have hd : dist (0 : ℝ) 4 / 4 = 1 := by norm_num
  rwa [hd] at h

/-- Concrete polar-decomposition witness on `ℝ`: the positive-mass measure `2 • δ_0` maps to
`(2, δ_0)` under `PosCompactSupportMeasure.polarEquiv`. -/
theorem polarEquiv_two_dirac_zero_real :
    PosCompactSupportMeasure.polarEquiv
      (smulPos ⟨(2 : ℝ), by norm_num⟩ (dirac (0 : ℝ))) =
      (⟨(2 : ℝ), by norm_num⟩, dirac (0 : ℝ)) := by simp

/-- Concrete geodesic-space witness on `ℝ`: `(CompactSupportProbabilityMeasure ℝ, W₂)` is a
geodesic metric space. -/
theorem isGeodesicSpace_wasserstein_two_real :
    @TauCeti.IsGeodesicSpace (CompactSupportProbabilityMeasure ℝ)
      (wassersteinMetricSpace (X := ℝ) 2 one_le_two).toPseudoMetricSpace :=
  isGeodesicSpace_wasserstein (E := ℝ) 2 one_le_two

end Witnesses

end CompactSupportProbabilityMeasure

end MeasureTheory
