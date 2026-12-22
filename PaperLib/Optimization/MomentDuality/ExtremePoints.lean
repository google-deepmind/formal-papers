module

public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.VonNeumannAlgebra.Kuratowski
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Equality-Constrained Moment Sets: Bauer, Douglas, and Karr Extreme-Point Theorems

This module develops equality-constrained moment sets of finite and probability Borel measures on
compact metric spaces and proves the classical extreme-point theorems of Bauer, Douglas, and Karr:

1. **Equality-constrained moment sets and Bauer attainment**:
   `MeasureTheory.momentMeasureSet` and `MeasureTheory.probMomentSet`, unconditional
   `ℝ≥0`-convexity, automatic probability normalization under a unit constant constraint, weak
   closedness and Prokhorov compactness of `probMomentSet`, extreme-point correspondence under
   `MeasureTheory.ProbabilityMeasure.toWeakDualBCF`, and Bauer attainment of weakly continuous
   `ℝ≥0`-convex functionals at extreme points
   (`MeasureTheory.exists_mem_extremePoints_momentMeasureSet_isMaxOn` and
   `MeasureTheory.exists_mem_extremePoints_momentMeasureSet`).
2. **Douglas's extreme-point theorem**:
   for a feasible measure `μ ∈ momentMeasureSet f c` on a compact metric Borel space with finitely
   many continuous moment functions `f : ι → C(Ω, ℝ)`, `μ` is an `ℝ≥0`-extreme point of
   `momentMeasureSet f c` if and only if `Submodule.span ℝ {ContinuousMap.toLp 1 μ ℝ (f i)}` equals
   `⊤` in `Lp ℝ 1 μ` (`MeasureTheory.mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top`),
   equivalently is dense in `Lp ℝ 1 μ`
   (`MeasureTheory.mem_extremePoints_momentMeasureSet_iff_dense_span_toLp`).
3. **Karr's extreme-point theorem and `(n + 1)`-point probability realization**:
   `μ ∈ momentMeasureSet f c` is an `ℝ≥0`-extreme point if and only if `μ.support` is finite with
   `μ.support.ncard ≤ Fintype.card ι` and the point-evaluation vectors
   `fun (x : μ.support) (i : ι) ↦ f i x` are `ℝ`-linearly independent
   (`MeasureTheory.mem_extremePoints_momentMeasureSet_iff`), yielding sparse `(n + 1)`-point
   probability realizations
   (`MeasureTheory.exists_isProbabilityMeasure_support_ncard_le_succ_moment_eq` and
   `MeasureTheory.exists_mem_extremePoints_momentMeasureSet_fin_succ`).
4. **Concrete witnesses on `[0, 1]`**:
   explicit two-point extreme witness `(1 / 2) • δ_0 + (1 / 2) • δ_1` and three-point non-extreme
   witness `(1 / 4) • δ_0 + (1 / 2) • δ_{1/2} + (1 / 4) • δ_1` on `Set.Icc (0 : ℝ) 1`.

## Main declarations

- `MeasureTheory.momentMeasureSet`, `MeasureTheory.probMomentSet`,
  `MeasureTheory.convex_momentMeasureSet`,
  `MeasureTheory.isProbabilityMeasure_of_mem_momentMeasureSet`,
  `MeasureTheory.image_coe_probMomentSet_eq_momentMeasureSet`,
  `MeasureTheory.isClosed_probMomentSet`, `MeasureTheory.isCompact_probMomentSet`.
- `MeasureTheory.toWeakDualBCF_mem_extremePoints_image_probMomentSet_iff`,
  `MeasureTheory.exists_mem_extremePoints_momentMeasureSet_isMaxOn`,
  `MeasureTheory.exists_mem_extremePoints_momentMeasureSet_integral_ge`,
  `MeasureTheory.exists_mem_extremePoints_momentMeasureSet`.
- `MeasureTheory.mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top`,
  `MeasureTheory.mem_extremePoints_momentMeasureSet_iff_dense_span_toLp`.
- `MeasureTheory.mem_extremePoints_momentMeasureSet_iff`,
  `MeasureTheory.exists_isProbabilityMeasure_support_ncard_le_succ_moment_eq`,
  `MeasureTheory.exists_mem_extremePoints_momentMeasureSet_fin_succ`.
- `MeasureTheory.twoPoint_mem_extremePoints_momentMeasureSet_unitInterval`,
  `MeasureTheory.threePoint_notMem_extremePoints_momentMeasureSet_unitInterval`.

## References

* Dmitriy Bilyk, Alexey Glazyrin, Ryan Matzke, Josiah Park, Oleksandr Vlasiuk, *Energy on
  spheres and discreteness of minimizing measures*, arXiv:1908.10354 (2019) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal ENNReal BigOperators symmDiff

namespace MeasureTheory

/-! ### 1. Equality-Constrained Moment Sets, Compactness, and Bauer Attainment -/

section DefinitionsAndConvexity

variable {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- The equality-constrained moment set of finite measures `μ` on `Ω` for which every `f i` is
`μ`-integrable and satisfies `∫ x, f i x ∂μ = c i`. -/
@[expose]
def momentMeasureSet (f : ι → C(Ω, ℝ)) (c : ι → ℝ) : Set (Measure Ω) :=
  {μ : Measure Ω | IsFiniteMeasure μ ∧ (∀ i, Integrable (f i) μ) ∧ ∀ i, ∫ x, f i x ∂μ = c i}

/-- Definitional unfolding of `MeasureTheory.momentMeasureSet`. -/
lemma momentMeasureSet_def (f : ι → C(Ω, ℝ)) (c : ι → ℝ) :
    momentMeasureSet f c =
      {μ : Measure Ω |
        IsFiniteMeasure μ ∧ (∀ i, Integrable (f i) μ) ∧ ∀ i, ∫ x, f i x ∂μ = c i} := rfl

@[grind =]
lemma mem_momentMeasureSet_iff {f : ι → C(Ω, ℝ)} {c : ι → ℝ} {μ : Measure Ω} :
    μ ∈ momentMeasureSet f c ↔
      IsFiniteMeasure μ ∧ (∀ i, Integrable (f i) μ) ∧ ∀ i, ∫ x, f i x ∂μ = c i := .rfl

/-- The equality-constrained moment set of Borel probability measures `μ` on `Ω` for which every
`f i` is `μ`-integrable and satisfies `∫ x, f i x ∂(μ : Measure Ω) = c i`. -/
@[expose]
def probMomentSet (f : ι → C(Ω, ℝ)) (c : ι → ℝ) : Set (ProbabilityMeasure Ω) :=
  {μ : ProbabilityMeasure Ω |
    (∀ i, Integrable (f i) (μ : Measure Ω)) ∧ ∀ i, ∫ x, f i x ∂(μ : Measure Ω) = c i}

/-- Definitional unfolding of `MeasureTheory.probMomentSet`. -/
lemma probMomentSet_def (f : ι → C(Ω, ℝ)) (c : ι → ℝ) :
    probMomentSet f c =
      {μ : ProbabilityMeasure Ω |
        (∀ i, Integrable (f i) (μ : Measure Ω)) ∧ ∀ i, ∫ x, f i x ∂(μ : Measure Ω) = c i} := rfl

@[grind =]
lemma mem_probMomentSet_iff {f : ι → C(Ω, ℝ)} {c : ι → ℝ} {μ : ProbabilityMeasure Ω} :
    μ ∈ probMomentSet f c ↔
      (∀ i, Integrable (f i) (μ : Measure Ω)) ∧ ∀ i, ∫ x, f i x ∂(μ : Measure Ω) = c i := .rfl

@[grind =]
lemma coe_mem_momentMeasureSet_iff {f : ι → C(Ω, ℝ)} {c : ι → ℝ} {μ : ProbabilityMeasure Ω} :
    (μ : Measure Ω) ∈ momentMeasureSet f c ↔ μ ∈ probMomentSet f c :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- `MeasureTheory.momentMeasureSet f c` is convex over `ℝ≥0`. -/
theorem convex_momentMeasureSet (f : ι → C(Ω, ℝ)) (c : ι → ℝ) :
    Convex ℝ≥0 (momentMeasureSet f c) := by
  rintro μ₁ ⟨hfin₁, hint₁, h₁⟩ μ₂ ⟨hfin₂, hint₂, h₂⟩ a b - - hab
  have hintA (i : ι) : Integrable (f i) (a • μ₁) := by
    rw [← Measure.coe_nnreal_smul]; exact (hint₁ i).smul_measure ENNReal.coe_ne_top
  have hintB (i : ι) : Integrable (f i) (b • μ₂) := by
    rw [← Measure.coe_nnreal_smul]; exact (hint₂ i).smul_measure ENNReal.coe_ne_top
  refine ⟨inferInstance, fun i ↦ (hintA i).add_measure (hintB i), fun i ↦ ?_⟩
  rw [integral_add_measure (hintA i) (hintB i),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, h₁ i, h₂ i, NNReal.smul_def,
    NNReal.smul_def, smul_eq_mul, smul_eq_mul, ← add_mul, ← NNReal.coe_add, hab,
    NNReal.coe_one, one_mul]

/-- If one constraint enforces `f i₀ = 1` and `c i₀ = 1`, then every measure in
`momentMeasureSet f c` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_momentMeasureSet {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c) :
    IsProbabilityMeasure μ := by
  have : IsFiniteMeasure μ := hμ.1
  obtain ⟨i₀, hfi₀, hci₀⟩ := h1
  have hreal : μ.real Set.univ = 1 := by
    have key := hμ.2.2 i₀; rw [hfi₀] at key; simpa [hci₀] using key
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def, hreal,
    ENNReal.ofReal_one]⟩

/-- When one constraint enforces `f i₀ = 1` and `c i₀ = 1`, the coercion from
`ProbabilityMeasure Ω` to `Measure Ω` maps `probMomentSet f c` onto `momentMeasureSet f c`. -/
theorem image_coe_probMomentSet_eq_momentMeasureSet {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) :
    ((↑) : ProbabilityMeasure Ω → Measure Ω) '' probMomentSet f c = momentMeasureSet f c := by
  ext μ
  exact ⟨fun ⟨_, hp, hpeq⟩ ↦ hpeq ▸ coe_mem_momentMeasureSet_iff.mpr hp,
    fun hμ ↦ ⟨⟨μ, isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ⟩, hμ.2, rfl⟩⟩

end DefinitionsAndConvexity

section CompactnessAndBauer

private lemma integrable_nnreal_smul {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ} {μ : Measure Ω}
    (hg : Integrable g μ) (a : ℝ≥0) : Integrable g (a • μ) := by
  rw [← Measure.coe_nnreal_smul]; exact hg.smul_measure ENNReal.coe_ne_top

private lemma integrable_continuousMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (g : C(Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Integrable g μ :=
  BoundedContinuousFunction.integrable μ (BoundedContinuousFunction.mkOfCompact g)

/-- On a compact space with measurable open sets, `MeasureTheory.probMomentSet f c` is closed in
the topology of weak convergence on `ProbabilityMeasure Ω`. -/
theorem isClosed_probMomentSet {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (f : ι → C(Ω, ℝ)) (c : ι → ℝ) :
    IsClosed (probMomentSet f c) := by
  have heq : probMomentSet f c = ⋂ i : ι, (fun μ : ProbabilityMeasure Ω ↦
      ∫ x, BoundedContinuousFunction.mkOfCompact (f i) x ∂(μ : Measure Ω)) ⁻¹' {c i} := by
    ext μ
    simp [probMomentSet, integrable_continuousMap]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage
    (ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (f i)))

/-- On a compact metric Borel space, `MeasureTheory.probMomentSet f c` is compact in the topology
of weak convergence on `ProbabilityMeasure Ω`. -/
theorem isCompact_probMomentSet {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (f : ι → C(Ω, ℝ)) (c : ι → ℝ) :
    IsCompact (probMomentSet f c) :=
  (isClosed_probMomentSet f c).isCompact

private def nnrealComboProb {Ω : Type*} [MeasurableSpace Ω] (p₁ p₂ : ProbabilityMeasure Ω)
    {a b : ℝ≥0} (hab : a + b = 1) : ProbabilityMeasure Ω :=
  ⟨a • (p₁ : Measure Ω) + b • (p₂ : Measure Ω), ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩

private lemma toWeakDualBCF_nnrealComboProb {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (p₁ p₂ : ProbabilityMeasure Ω) {a b : ℝ≥0} (hab : a + b = 1) :
    (nnrealComboProb p₁ p₂ hab).toWeakDualBCF =
      (a : ℝ) • p₁.toWeakDualBCF + (b : ℝ) • p₂.toWeakDualBCF := by
  refine WeakDual.toStrongDual.injective ?_
  ext g
  simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
    ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
  change ∫ ω, g ω ∂(a • (p₁ : Measure Ω) + b • (p₂ : Measure Ω)) = _
  rw [integral_add_measure
      (integrable_nnreal_smul (BoundedContinuousFunction.integrable (p₁ : Measure Ω) g) a)
      (integrable_nnreal_smul (BoundedContinuousFunction.integrable (p₂ : Measure Ω) g) b),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]

/-- Under a constraint enforcing `f i₀ = 1` and `c i₀ = 1` on a metric Borel space `Ω`,
a probability measure `μ` maps under `ProbabilityMeasure.toWeakDualBCF` to an `ℝ`-extreme point of
`ProbabilityMeasure.toWeakDualBCF '' probMomentSet f c` if and only if `(μ : Measure Ω)` is an
`ℝ≥0`-extreme point of `momentMeasureSet f c`. -/
theorem toWeakDualBCF_mem_extremePoints_image_probMomentSet_iff {Ω ι : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) {μ : ProbabilityMeasure Ω} :
    μ.toWeakDualBCF ∈ (ProbabilityMeasure.toWeakDualBCF '' probMomentSet f c).extremePoints ℝ ↔
      (μ : Measure Ω) ∈ (momentMeasureSet f c).extremePoints ℝ≥0 := by
  refine ⟨fun hext ↦ ?_, fun hext ↦ ?_⟩
  · rcases hext.1 with ⟨μ', hμ', hμ'eq⟩
    have hμ_mem : μ ∈ probMomentSet f c := injective_toWeakDualBCF hμ'eq ▸ hμ'
    refine ⟨coe_mem_momentMeasureSet_iff.mpr hμ_mem, fun ν₁ hν₁ ν₂ hν₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    let p₁ : ProbabilityMeasure Ω := ⟨ν₁, isProbabilityMeasure_of_mem_momentMeasureSet h1 hν₁⟩
    let p₂ : ProbabilityMeasure Ω := ⟨ν₂, isProbabilityMeasure_of_mem_momentMeasureSet h1 hν₂⟩
    have hpmix_eq : nnrealComboProb p₁ p₂ hab = μ := Subtype.ext hc
    have hseg_dual : μ.toWeakDualBCF ∈ openSegment ℝ p₁.toWeakDualBCF p₂.toWeakDualBCF :=
      ⟨a, b, NNReal.coe_pos.mpr ha, NNReal.coe_pos.mpr hb, by exact_mod_cast hab,
        (congrArg ProbabilityMeasure.toWeakDualBCF hpmix_eq ▸
          toWeakDualBCF_nnrealComboProb p₁ p₂ hab).symm⟩
    exact congrArg Subtype.val
      (injective_toWeakDualBCF (hext.2 ⟨p₁, hν₁.2, rfl⟩ ⟨p₂, hν₂.2, rfl⟩ hseg_dual))
  · have hμ_mem : μ ∈ probMomentSet f c := coe_mem_momentMeasureSet_iff.mp hext.1
    refine ⟨⟨μ, hμ_mem, rfl⟩, ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    let a' : ℝ≥0 := ⟨a, ha.le⟩
    let b' : ℝ≥0 := ⟨b, hb.le⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    have hpMix_eq : nnrealComboProb p₁ p₂ hab' = μ :=
      injective_toWeakDualBCF ((toWeakDualBCF_nnrealComboProb p₁ p₂ hab').trans hcomb)
    have hseg_meas : (μ : Measure Ω) ∈ openSegment ℝ≥0 (p₁ : Measure Ω) (p₂ : Measure Ω) :=
      ⟨a', b', NNReal.coe_pos.mp ha, NNReal.coe_pos.mp hb, hab', congrArg Subtype.val hpMix_eq⟩
    have hp₁_eq : (p₁ : Measure Ω) = (μ : Measure Ω) :=
      hext.2 (coe_mem_momentMeasureSet_iff.mpr hp₁) (coe_mem_momentMeasureSet_iff.mpr hp₂) hseg_meas
    exact congrArg ProbabilityMeasure.toWeakDualBCF (Subtype.ext hp₁_eq)

/-- **Bauer's Maximum Principle on equality-constrained moment sets**: on a compact metric Borel
space `Ω` with a unit constant constraint (`f i₀ = 1` and `c i₀ = 1`), if `momentMeasureSet f c`
contains `μ` and `Φ : Measure Ω → ℝ` is `ℝ≥0`-convex on `momentMeasureSet f c` and weakly
continuous along `probMomentSet f c`, then `Φ` attains its maximum over `momentMeasureSet f c` at
an `ℝ≥0`-extreme point `ν` of `momentMeasureSet f c` which is a probability measure. -/
theorem exists_mem_extremePoints_momentMeasureSet_isMaxOn {Ω ι : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c)
    {Φ : Measure Ω → ℝ}
    (hΦ_cont : ContinuousOn (fun p : ProbabilityMeasure Ω ↦ Φ (p : Measure Ω))
      (probMomentSet f c))
    (hΦ_conv : ConvexOn ℝ≥0 (momentMeasureSet f c) Φ) :
    ∃ ν ∈ (momentMeasureSet f c).extremePoints ℝ≥0,
      IsProbabilityMeasure ν ∧ IsMaxOn Φ (momentMeasureSet f c) ν := by
  classical
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω →ᵇ ℝ)
  let P : Set (ProbabilityMeasure Ω) := probMomentSet f c
  let K : Set (WeakDual ℝ (Ω →ᵇ ℝ)) := ProbabilityMeasure.toWeakDualBCF '' P
  have hP_comp : IsCompact P := isCompact_probMomentSet f c
  have hK_comp : IsCompact K := hP_comp.image continuous_toWeakDualBCF
  let p₀ : ProbabilityMeasure Ω := ⟨μ, isProbabilityMeasure_of_mem_momentMeasureSet h1 hμ⟩
  have hK_ne : K.Nonempty := ⟨p₀.toWeakDualBCF, p₀, hμ.2, rfl⟩
  have hK_conv : Convex ℝ K := by
    apply convex_image_toWeakDualBCF_of_convex_toMeasure
    rw [image_coe_probMomentSet_eq_momentMeasureSet h1]
    exact convex_momentMeasureSet f c
  let Ψ : WeakDual ℝ (Ω →ᵇ ℝ) → ℝ := fun w ↦
    if hw : w ∈ K then Φ (hw.choose : Measure Ω) else 0
  have hΨ_eval : ∀ p ∈ P, Ψ p.toWeakDualBCF = Φ (p : Measure Ω) := fun p hp ↦ by
    have hw : p.toWeakDualBCF ∈ K := ⟨p, hp, rfl⟩
    simp only [Ψ, hw, ↓reduceDIte]
    rw [injective_toWeakDualBCF hw.choose_spec.2]
  have hΨ_cont : ContinuousOn Ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
    let J : P → K := fun q ↦ ⟨q.val.toWeakDualBCF, q.val, q.property, rfl⟩
    have hJ_cont : Continuous J :=
      (continuous_toWeakDualBCF.comp continuous_subtypeVal).subtype_mk _
    have hJ_surj : Function.Surjective J := fun ⟨_, p, hp, rfl⟩ ↦ ⟨⟨p, hp⟩, rfl⟩
    let φP : P → ℝ := fun q ↦ Φ (q.val : Measure Ω)
    have hφP_cont : Continuous φP := continuousOn_iff_continuous_domRestrict.mp hΦ_cont
    have hcomp : K.domRestrict Ψ ∘ J = φP := funext fun q ↦ hΨ_eval q.val q.property
    rw [continuous_iff_isClosed]
    intro F hF
    have himg : K.domRestrict Ψ ⁻¹' F = J '' (φP ⁻¹' F) := by
      ext y
      obtain ⟨q, rfl⟩ := hJ_surj y
      refine ⟨fun hy ↦ ⟨q, ?_, rfl⟩, fun ⟨q', hq'F, hJq'⟩ ↦ ?_⟩
      · change (K.domRestrict Ψ ∘ J) q ∈ F at hy; rwa [hcomp] at hy
      · have hqq' : q' = q := Subtype.ext (injective_toWeakDualBCF (congrArg Subtype.val hJq'))
        subst hqq'
        change (K.domRestrict Ψ ∘ J) q' ∈ F; rwa [hcomp]
    rw [himg]
    exact ((hF.preimage hφP_cont).isCompact.image hJ_cont).isClosed
  have hΨ_conv : ConvexOn ℝ K Ψ := by
    refine ⟨hK_conv, ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    let pMix := nnrealComboProb p₁ p₂ hab'
    have hpMix_mem : (pMix : Measure Ω) ∈ momentMeasureSet f c :=
      convex_momentMeasureSet f c (coe_mem_momentMeasureSet_iff.mpr hp₁)
        (coe_mem_momentMeasureSet_iff.mpr hp₂) (zero_le : 0 ≤ a') (zero_le : 0 ≤ b') hab'
    have hmix_dual : pMix.toWeakDualBCF = a • p₁.toWeakDualBCF + b • p₂.toWeakDualBCF :=
      toWeakDualBCF_nnrealComboProb p₁ p₂ hab'
    rw [← hmix_dual, hΨ_eval pMix (coe_mem_momentMeasureSet_iff.mp hpMix_mem),
      hΨ_eval p₁ hp₁, hΨ_eval p₂ hp₂]
    exact hΦ_conv.2 (coe_mem_momentMeasureSet_iff.mpr hp₁)
      (coe_mem_momentMeasureSet_iff.mpr hp₂) (zero_le : 0 ≤ a') (zero_le : 0 ≤ b') hab'
  obtain ⟨e, he_ext, he_max⟩ :=
    Convex.exists_extremePoint_isMaxOn_of_isCompact_convexOn hK_comp hK_ne hΨ_cont hΨ_conv
  rcases he_ext.1 with ⟨pStar, hpStar, rfl⟩
  refine ⟨(pStar : Measure Ω),
    (toWeakDualBCF_mem_extremePoints_image_probMomentSet_iff h1).mp he_ext,
    inferInstance, fun η hη ↦ ?_⟩
  let pη : ProbabilityMeasure Ω := ⟨η, isProbabilityMeasure_of_mem_momentMeasureSet h1 hη⟩
  have hle := he_max pη.toWeakDualBCF ⟨pη, hη.2, rfl⟩
  rwa [hΨ_eval pη hη.2, hΨ_eval pStar hpStar] at hle

/-- **Linear objective attainment at an extreme point**: for any continuous objective `g : C(Ω, ℝ)`
on a compact metric Borel space `Ω` with a unit constant constraint (`f i₀ = 1` and `c i₀ = 1`) and
any `μ ∈ momentMeasureSet f c`, there exists a probability measure `ν` in the `ℝ≥0`-extreme points
of `momentMeasureSet f c` maximizing `η ↦ ∫ x, g x ∂η` over `momentMeasureSet f c`. -/
theorem exists_mem_extremePoints_momentMeasureSet_integral_ge {Ω ι : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c)
    (g : C(Ω, ℝ)) :
    ∃ ν ∈ (momentMeasureSet f c).extremePoints ℝ≥0,
      IsProbabilityMeasure ν ∧ ∀ η ∈ momentMeasureSet f c, ∫ x, g x ∂η ≤ ∫ x, g x ∂ν := by
  refine exists_mem_extremePoints_momentMeasureSet_isMaxOn h1 hμ (Φ := fun η ↦ ∫ x, g x ∂η) ?_ ?_
  · exact (ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact g)).continuousOn
  · refine ⟨convex_momentMeasureSet f c, fun η₁ hη₁ η₂ hη₂ a b _ _ _ ↦ ?_⟩
    have : IsFiniteMeasure η₁ := hη₁.1
    have : IsFiniteMeasure η₂ := hη₂.1
    dsimp only
    rw [integral_add_measure (integrable_nnreal_smul (integrable_continuousMap g η₁) a)
        (integrable_nnreal_smul (integrable_continuousMap g η₂) b),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]

/-- **Nonemptiness of extreme points of equality-constrained moment sets**: on a compact metric
Borel space `Ω` with a unit constant constraint (`f i₀ = 1` and `c i₀ = 1`), if
`momentMeasureSet f c` contains a measure `μ`, then `(momentMeasureSet f c).extremePoints ℝ≥0`
contains a probability measure `ν` matching every moment `∫ x, f i x ∂ν = c i`. -/
theorem exists_mem_extremePoints_momentMeasureSet {Ω ι : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    (h1 : ∃ i₀, f i₀ = 1 ∧ c i₀ = 1) {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c) :
    ∃ ν ∈ (momentMeasureSet f c).extremePoints ℝ≥0,
      IsProbabilityMeasure ν ∧ ∀ i, ∫ x, f i x ∂ν = c i := by
  obtain ⟨ν, hν_ext, hν_prob, -⟩ :=
    exists_mem_extremePoints_momentMeasureSet_integral_ge h1 hμ 0
  exact ⟨ν, hν_ext, hν_prob, hν_ext.1.2.2⟩

end CompactnessAndBauer

/-! ### 2. Douglas's Extreme-Point Theorem -/

section PerturbedMeasureHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_strongDual_vanishing_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Submodule ℝ E} (hS_closed : IsClosed (S : Set E)) (hS_ne : S ≠ ⊤) :
    ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 / 2 ∧ φ ≠ 0 ∧ ∀ y ∈ S, φ y = 0 := by
  have hex : ∃ v₀ : E, v₀ ∉ S := by
    by_contra hall; push Not at hall; exact hS_ne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v₀, hv₀⟩ := hex
  obtain ⟨φ₀, u, hφ₀S, hu_lt⟩ := geometric_hahn_banach_closed_point S.convex hS_closed hv₀
  have hu_pos : 0 < u := by simpa using hφ₀S 0 S.zero_mem
  have hvanish : ∀ y ∈ S, φ₀ y = 0 := fun y hy ↦ by
    by_contra hy0
    have hlt := hφ₀S _ (S.smul_mem (u / φ₀ y) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hy0] at hlt
    exact lt_irrefl u hlt
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_apply] at hu_lt; linarith
  have hnorm_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  let φ : StrongDual ℝ E := ((2 * ‖φ₀‖)⁻¹ : ℝ) • φ₀
  refine ⟨φ, ?_, ?_, fun y hy ↦ by simp [φ, hvanish y hy]⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      mul_inv, mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one, one_div]
  · intro h0
    have hv : φ v₀ = 0 := by rw [h0]; rfl
    have hv_pos : 0 < φ v₀ := mul_pos (inv_pos.mpr (by positivity)) (hu_pos.trans hu_lt)
    linarith

private lemma indicatorConstLp_smul_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (r : ℝ) :
    indicatorConstLp 1 hs hμs r = r • indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) := by
  ext1
  refine indicatorConstLp_coeFn.trans (((Lp.coeFn_smul r _).trans ?_).symm)
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx
  rw [Pi.smul_apply, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma exists_measurableSet_apply_indicatorConstLp_ne_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : φ ≠ 0) :
    ∃ (E : Set Ω) (hE : MeasurableSet E),
      φ (indicatorConstLp 1 hE (measure_ne_top μ E) (1 : ℝ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hφ
  ext w
  rw [zero_apply]
  refine Lp.induction (p := 1) ENNReal.one_ne_top (motive := fun w ↦ φ w = 0) ?_ ?_
    (isClosed_singleton.preimage φ.continuous) w
  · intro r s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst hs hμs.ne r, indicatorConstLp_smul_one hs hμs.ne r,
      map_smul, hall s hs, smul_zero]
  · intro _ _ _ _ _ h₁ h₂
    rw [map_add, h₁, h₂, add_zero]

private def perturbedSetFun (μ : Measure Ω) [IsFiniteMeasure μ] (φ : StrongDual ℝ (Lp ℝ 1 μ))
    (σ : ℝ) (s : Set Ω) (hs : MeasurableSet s) : ℝ :=
  μ.real s + σ * φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))

private lemma perturbedSetFun_bounds {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : ‖φ‖ ≤ 1 / 2) {σ : ℝ} (hσ : |σ| ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    0 ≤ perturbedSetFun μ φ σ s hs ∧ perturbedSetFun μ φ σ s hs ≤ 2 * μ.real s := by
  have hind : ‖indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)‖ ≤ μ.real s := by
    simpa using norm_indicatorConstLp_le (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
      (c := (1 : ℝ))
  have hval : |σ * φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))| ≤
      (1 / 2) * μ.real s := by
    rw [abs_mul, ← Real.norm_eq_abs (φ _)]
    calc |σ| * ‖φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))‖
        ≤ 1 * (‖φ‖ * ‖indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)‖) :=
          mul_le_mul hσ (φ.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ (1 / 2) * μ.real s := by
          rw [one_mul]; exact mul_le_mul hφ hind (norm_nonneg _) (by positivity)
  have habs := abs_le.mp hval
  have hreal_nonneg : 0 ≤ μ.real s := measureReal_nonneg
  exact ⟨by dsimp [perturbedSetFun]; linarith, by dsimp [perturbedSetFun]; linarith⟩

private lemma indicatorConstLp_biUnion_finset {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) (N : ℕ) :
    indicatorConstLp 1 ((Finset.range N).measurableSet_biUnion fun n _ ↦ hA n)
        (measure_ne_top μ _) (1 : ℝ) =
      ∑ n ∈ Finset.range N, indicatorConstLp 1 (hA n) (measure_ne_top μ (A n)) (1 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hP_meas : MeasurableSet (⋃ n ∈ Finset.range N, A n) :=
      (Finset.range N).measurableSet_biUnion fun n _ ↦ hA n
    have hdisj : Disjoint (⋃ n ∈ Finset.range N, A n) (A N) :=
      Set.disjoint_iUnion₂_left.mpr fun k hk ↦ hd (Nat.ne_of_lt (Finset.mem_range.mp hk))
    rw [Finset.sum_range_succ, ← ih]
    ext1
    refine indicatorConstLp_coeFn.trans (((Lp.coeFn_add _ _).trans ?_).symm)
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hP_meas)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hA N)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hx₁ hx₂
    rw [Pi.add_apply, hx₁, hx₂]
    have hunion : (⋃ n ∈ Finset.range (N + 1), A n) = (⋃ n ∈ Finset.range N, A n) ∪ A N := by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
    rw [hunion, Set.indicator_union_of_disjoint hdisj]

private def perturbedMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (φ : StrongDual ℝ (Lp ℝ 1 μ))
    (hφ : ‖φ‖ ≤ 1 / 2) (σ : ℝ) (hσ : |σ| ≤ 1) : Measure Ω :=
  Measure.ofMeasurable
    (fun s hs ↦ ENNReal.ofReal (perturbedSetFun μ φ σ s hs))
    (by simp [perturbedSetFun])
    (fun A hA hd ↦ by
      let U : Set Ω := ⋃ n, A n
      have hU : MeasurableSet U := MeasurableSet.iUnion hA
      let P : ℕ → Set Ω := fun N ↦ ⋃ n ∈ Finset.range N, A n
      have hP : ∀ N, MeasurableSet (P N) := fun N ↦
        (Finset.range N).measurableSet_biUnion fun n _ ↦ hA n
      have hP_mono : Monotone P := fun _ _ hmn ↦
        Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
      have hP_union : (⋃ N, P N) = U := by
        ext x
        simp only [P, U, mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨_, n, _, hx⟩ ↦ ⟨n, hx⟩, fun ⟨n, hx⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
      have hμ_tendsto : Tendsto (fun N ↦ μ (P N)) atTop (𝓝 (μ U)) :=
        hP_union ▸ tendsto_measure_iUnion_atTop hP_mono
      have hsymm_tendsto : Tendsto (fun N ↦ μ (P N ∆ U)) atTop (𝓝 0) := by
        have hdiff : ∀ N, μ (P N ∆ U) = μ U - μ (P N) := fun N ↦ by
          have hsub : P N ⊆ U := hP_union ▸ Set.subset_iUnion P N
          rw [symmDiff_of_le hsub,
            measure_sdiff hsub (hP N).nullMeasurableSet (measure_ne_top μ _)]
        simp_rw [hdiff]
        simpa [tsub_self] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ U)) hμ_tendsto
          (.inl (measure_ne_top μ U))
      have hind_tendsto : Tendsto
          (fun N ↦ indicatorConstLp 1 (hP N) (measure_ne_top μ (P N)) (1 : ℝ)) atTop
          (𝓝 (indicatorConstLp 1 hU (measure_ne_top μ U) (1 : ℝ))) :=
        tendsto_indicatorConstLp_set ENNReal.one_ne_top hsymm_tendsto
      have hreal_tendsto : Tendsto (fun N ↦ μ.real (P N)) atTop (𝓝 (μ.real U)) :=
        (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp hμ_tendsto
      have hm_tendsto : Tendsto (fun N ↦ perturbedSetFun μ φ σ (P N) (hP N)) atTop
          (𝓝 (perturbedSetFun μ φ σ U hU)) :=
        hreal_tendsto.add (((φ.continuous.tendsto _).comp hind_tendsto).const_smul σ)
      have hm_sum_eq : ∀ N, perturbedSetFun μ φ σ (P N) (hP N) =
          ∑ n ∈ Finset.range N, perturbedSetFun μ φ σ (A n) (hA n) := fun N ↦ by
        have hμ_fin : μ.real (P N) = ∑ n ∈ Finset.range N, μ.real (A n) :=
          measureReal_biUnion_finset (hd.set_pairwise _) (fun n _ ↦ hA n)
            (fun _ _ ↦ measure_ne_top μ _)
        dsimp [perturbedSetFun]
        rw [hμ_fin, indicatorConstLp_biUnion_finset A hA hd N, map_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      simp_rw [hm_sum_eq] at hm_tendsto
      have hnonneg : ∀ n, 0 ≤ perturbedSetFun μ φ σ (A n) (hA n) := fun n ↦
        (perturbedSetFun_bounds hφ hσ (hA n)).1
      have hhasSum : HasSum (fun n ↦ perturbedSetFun μ φ σ (A n) (hA n))
          (perturbedSetFun μ φ σ U hU) :=
        (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr hm_tendsto
      rw [← hhasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hhasSum.summable])

private lemma perturbedMeasure_apply {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : ‖φ‖ ≤ 1 / 2) {σ : ℝ} (hσ : |σ| ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    perturbedMeasure μ φ hφ σ hσ s = ENNReal.ofReal (perturbedSetFun μ φ σ s hs) :=
  Measure.ofMeasurable_apply s hs

private lemma perturbedMeasure_le_two_smul {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : ‖φ‖ ≤ 1 / 2) {σ : ℝ} (hσ : |σ| ≤ 1) :
    perturbedMeasure μ φ hφ σ hσ ≤ (2 : ℝ≥0∞) • μ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [perturbedMeasure_apply hφ hσ hs, smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (perturbedSetFun μ φ σ s hs)
      ≤ ENNReal.ofReal (2 * μ.real s) :=
        ENNReal.ofReal_le_ofReal (perturbedSetFun_bounds hφ hσ hs).2
    _ = 2 * μ s := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma isFiniteMeasure_perturbedMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : ‖φ‖ ≤ 1 / 2) {σ : ℝ} (hσ : |σ| ≤ 1) :
    IsFiniteMeasure (perturbedMeasure μ φ hφ σ hσ) :=
  ⟨lt_of_le_of_lt (perturbedMeasure_le_two_smul hφ hσ Set.univ)
    (ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ Set.univ))⟩

end PerturbedMeasureHelpers

section DouglasTheorem

variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma integral_continuousMap_perturbedMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : StrongDual ℝ (Lp ℝ 1 μ)} (hφ : ‖φ‖ ≤ 1 / 2) {σ : ℝ} (hσ : |σ| ≤ 1) (g : C(Ω, ℝ)) :
    ∫ x, g x ∂(perturbedMeasure μ φ hφ σ hσ) =
      ∫ x, g x ∂μ + σ * φ (ContinuousMap.toLp 1 μ ℝ g) := by
  let ν := perturbedMeasure μ φ hφ σ hσ
  have : IsFiniteMeasure ν := isFiniteMeasure_perturbedMeasure hφ hσ
  have hle : ν ≤ (2 : ℝ≥0∞) • μ := perturbedMeasure_le_two_smul hφ hσ
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
  let T₁ : Lp ℝ 1 μ →L[ℝ] ℝ :=
    L1.integralCLM.comp (Lp.LpToLpOfMeasureLeSMul (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hle)
  let T₂ : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM + σ • φ
  have hT_eq : ∀ w : Lp ℝ 1 μ, T₁ w = T₂ w := by
    refine Lp.induction (p := 1) ENNReal.one_ne_top (motive := fun w ↦ T₁ w = T₂ w) ?_ ?_
      (isClosed_eq T₁.continuous T₂.continuous)
    · intro r s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst hs hμs.ne r]
      have hae_μ : ⇑(indicatorConstLp 1 hs hμs.ne r) =ᵐ[μ] s.indicator (fun _ ↦ r) :=
        indicatorConstLp_coeFn
      have hae_ν : ⇑(Lp.LpToLpOfMeasureLeSMul (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hle
          (indicatorConstLp 1 hs hμs.ne r)) =ᵐ[ν] s.indicator (fun _ ↦ r) :=
        (Lp.coeFn_LpToLpOfMeasureLeSMul _ hle _).trans (hac.ae_eq hae_μ)
      have hT₁_val : T₁ (indicatorConstLp 1 hs hμs.ne r) = ν.real s * r := by
        change L1.integralCLM _ = _
        rw [← L1.integral_eq, L1.integral_eq_integral]
        refine (integral_congr_ae hae_ν).trans ?_
        rw [integral_indicator hs, integral_const, smul_eq_mul]
        simp [measureReal_def]
      have hν_real : ν.real s = perturbedSetFun μ φ σ s hs := by
        rw [measureReal_def, perturbedMeasure_apply hφ hσ hs,
          ENNReal.toReal_ofReal (perturbedSetFun_bounds hφ hσ hs).1]
      have hT₂_val : T₂ (indicatorConstLp 1 hs hμs.ne r) =
          μ.real s * r + σ * φ (indicatorConstLp 1 hs hμs.ne r) := by
        change L1.integralCLM _ + σ * φ _ = _
        rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae hae_μ,
          integral_indicator hs, integral_const, smul_eq_mul]
        simp [measureReal_def]
      rw [hT₁_val, hT₂_val, hν_real, indicatorConstLp_smul_one hs hμs.ne r, map_smul, smul_eq_mul]
      dsimp [perturbedSetFun]
      ring
    · intro _ _ _ _ _ h₁ h₂
      rw [map_add, map_add, h₁, h₂]
  have key := hT_eq (ContinuousMap.toLp 1 μ ℝ g)
  have hae_μ : ⇑(ContinuousMap.toLp 1 μ ℝ g) =ᵐ[μ] g :=
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ g
  have hae_ν : ⇑(Lp.LpToLpOfMeasureLeSMul (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hle
      (ContinuousMap.toLp 1 μ ℝ g)) =ᵐ[ν] g :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul _ hle _).trans (hac.ae_eq hae_μ)
  have hLHS : T₁ (ContinuousMap.toLp 1 μ ℝ g) = ∫ x, g x ∂ν := by
    change L1.integralCLM _ = _
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae hae_ν
  have hRHS : T₂ (ContinuousMap.toLp 1 μ ℝ g) =
      ∫ x, g x ∂μ + σ * φ (ContinuousMap.toLp 1 μ ℝ g) := by
    change L1.integralCLM _ + σ * φ _ = _
    rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae hae_μ]
  rwa [hLHS, hRHS] at key

/-- **Douglas's Extreme-Point Theorem (equality form)**: on a compact metric Borel space `Ω` with
finite constraint index `ι`, a feasible finite measure `μ ∈ momentMeasureSet f c` is an
`ℝ≥0`-extreme point of `momentMeasureSet f c` if and only if the `ℝ`-span of
`{ContinuousMap.toLp 1 μ ℝ (f i) | i : ι}` equals `⊤` in `Lp ℝ 1 μ`. -/
theorem mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top [Finite ι]
    {f : ι → C(Ω, ℝ)} {c : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ∈ momentMeasureSet f c) :
    μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 ↔
      Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i)) = ⊤ := by
  let S : Submodule ℝ (Lp ℝ 1 μ) :=
    Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i))
  refine ⟨fun hext ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne_top
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    obtain ⟨φ, hφ_norm, hφ_ne, hφ_vanish⟩ :=
      exists_strongDual_vanishing_of_ne_top S.isClosed_of_finiteDimensional hne_top
    obtain ⟨E₀, hE₀, hφE₀⟩ := exists_measurableSet_apply_indicatorConstLp_ne_zero hφ_ne
    have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
    have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
    let μPos := perturbedMeasure μ φ hφ_norm 1 h1
    let μNeg := perturbedMeasure μ φ hφ_norm (-1) hm1
    have hμPos_mem : μPos ∈ momentMeasureSet f c := by
      have : IsFiniteMeasure μPos := isFiniteMeasure_perturbedMeasure hφ_norm h1
      refine ⟨this, fun i ↦ integrable_continuousMap (f i) μPos, fun i ↦ ?_⟩
      rw [integral_continuousMap_perturbedMeasure hφ_norm h1 (f i),
        hφ_vanish _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero, add_zero, hμ.2.2 i]
    have hμNeg_mem : μNeg ∈ momentMeasureSet f c := by
      have : IsFiniteMeasure μNeg := isFiniteMeasure_perturbedMeasure hφ_norm hm1
      refine ⟨this, fun i ↦ integrable_continuousMap (f i) μNeg, fun i ↦ ?_⟩
      rw [integral_continuousMap_perturbedMeasure hφ_norm hm1 (f i),
        hφ_vanish _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero, add_zero, hμ.2.2 i]
    have hmid : (1 / 2 : ℝ≥0) • μPos + (1 / 2 : ℝ≥0) • μNeg = μ := by
      ext s hs
      rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
        perturbedMeasure_apply hφ_norm h1 hs, perturbedMeasure_apply hφ_norm hm1 hs,
        ← mul_add, ← ENNReal.ofReal_add (perturbedSetFun_bounds hφ_norm h1 hs).1
          (perturbedSetFun_bounds hφ_norm hm1 hs).1]
      have hsum : perturbedSetFun μ φ 1 s hs + perturbedSetFun μ φ (-1) s hs = 2 * μ.real s := by
        dsimp [perturbedSetFun]; ring
      rw [hsum, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ s), ← mul_assoc]
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 2 = 1 := by norm_cast; norm_num
      rw [hhalf, one_mul]
    have heq : μPos = μ := hext.2 hμPos_mem hμNeg_mem
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
    have hreal_eq : μPos.real E₀ = μ.real E₀ := congrArg (fun ν : Measure Ω ↦ ν.real E₀) heq
    rw [measureReal_def, perturbedMeasure_apply hφ_norm h1 hE₀,
      ENNReal.toReal_ofReal (perturbedSetFun_bounds hφ_norm h1 hE₀).1] at hreal_eq
    dsimp [perturbedSetFun] at hreal_eq
    exact hφE₀ (by linarith)
  · refine ⟨hμ, fun μ₁ hμ₁ μ₂ hμ₂ ⟨a, _, ha, _, _, hcomb⟩ ↦ ?_⟩
    have : IsFiniteMeasure μ₁ := hμ₁.1
    have : IsFiniteMeasure μ₂ := hμ₂.1
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g₀ ↦ ?_
    let g : C(Ω, ℝ) := g₀.toContinuousMap
    have hg_mem : ContinuousMap.toLp 1 μ ℝ g ∈
        Submodule.map (ContinuousMap.toLp 1 μ ℝ).toLinearMap (Submodule.span ℝ (Set.range f)) := by
      rw [LinearMap.map_span]
      have hrange : (ContinuousMap.toLp 1 μ ℝ).toLinearMap '' Set.range f =
          Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i) := by ext w; simp
      rw [hrange, htop]; trivial
    rcases hg_mem with ⟨h, hh_span, h_toLp_eq⟩
    have hint_span : ∫ x, h x ∂μ₁ = ∫ x, h x ∂μ := by
      clear h_toLp_eq
      induction hh_span using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨i, rfl⟩; rw [hμ₁.2.2 i, hμ.2.2 i]
      | zero => simp
      | add k₁ k₂ _ _ hk₁ hk₂ =>
        change ∫ x, (k₁ x + k₂ x) ∂μ₁ = ∫ x, (k₁ x + k₂ x) ∂μ
        rw [integral_add (integrable_continuousMap k₁ μ₁) (integrable_continuousMap k₂ μ₁),
          integral_add (integrable_continuousMap k₁ μ) (integrable_continuousMap k₂ μ), hk₁, hk₂]
      | smul r k _ hk =>
        change ∫ x, r • k x ∂μ₁ = ∫ x, r • k x ∂μ
        rw [integral_smul, integral_smul, hk]
    have hae_μ : (h : Ω → ℝ) =ᵐ[μ] (g : Ω → ℝ) :=
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ h).symm.trans
        (h_toLp_eq ▸ ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ g)
    have hae_μ₁ : (h : Ω → ℝ) =ᵐ[μ₁] (g : Ω → ℝ) := by
      rw [Filter.EventuallyEq, ae_iff] at hae_μ ⊢
      have hle : (a : ℝ≥0∞) * μ₁ {x | ¬ h x = g x} ≤ μ {x | ¬ h x = g x} := by
        rw [← hcomb, add_apply, Measure.coe_nnreal_smul_apply]; exact le_self_add
      rw [hae_μ, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.coe_ne_zero.mpr ha.ne')
    change ∫ x, g x ∂μ₁ = ∫ x, g x ∂μ
    rw [← integral_congr_ae hae_μ₁, hint_span, integral_congr_ae hae_μ]

/-- **Douglas's Extreme-Point Theorem (density form)**: on a compact metric Borel space `Ω` with
finite constraint index `ι`, a feasible finite measure `μ ∈ momentMeasureSet f c` is an
`ℝ≥0`-extreme point of `momentMeasureSet f c` if and only if the `ℝ`-span of
`{ContinuousMap.toLp 1 μ ℝ (f i) | i : ι}` is dense in `Lp ℝ 1 μ`. -/
theorem mem_extremePoints_momentMeasureSet_iff_dense_span_toLp [Finite ι]
    {f : ι → C(Ω, ℝ)} {c : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ∈ momentMeasureSet f c) :
    μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 ↔
      Dense (Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i)) :
        Set (Lp ℝ 1 μ)) := by
  let S : Submodule ℝ (Lp ℝ 1 μ) :=
    Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i))
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hclosed : IsClosed (S : Set (Lp ℝ 1 μ)) := S.isClosed_of_finiteDimensional
  rw [mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top hμ]
  exact ⟨fun htop ↦ by rw [htop, Submodule.top_coe]; exact dense_univ,
    fun hdense ↦ SetLike.ext' (by rw [Submodule.top_coe, ← hclosed.closure_eq, hdense.closure_eq])⟩

end DouglasTheorem

/-! ### 3. Karr's Extreme-Point Theorem and `(n + 1)`-Point Probability Realization -/

section KarrAtomicHelpers

variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma eq_sum_dirac_of_measure_compl_eq_zero {ν : Measure Ω} {F : Finset Ω}
    (hν : ν (F : Set Ω)ᶜ = 0) :
    ν = ∑ x ∈ F, ν {x} • Measure.dirac x := by
  ext s hs
  classical
  have hdiff : ν (s \ F) = 0 := measure_mono_null (Set.sdiff_subset_compl s (F : Set Ω)) hν
  have hsplit : ν s = ν (s ∩ F) := by
    conv_lhs => rw [← Set.inter_union_sdiff s (F : Set Ω)]
    rw [measure_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
        (hs.diff F.measurableSet),
      hdiff, add_zero]
  have hfin_union : s ∩ (F : Set Ω) = ⋃ x ∈ F.filter (· ∈ s), ({x} : Set Ω) := by
    ext z; simp [and_comm]
  rw [hsplit, hfin_union, measure_biUnion_finset
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x), sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_filter]

private lemma measure_singleton_pos_of_mem_support {μ : Measure Ω} (hfin : μ.support.Finite)
    {x : Ω} (hx : x ∈ μ.support) : 0 < μ {x} := by
  classical
  let F : Finset Ω := hfin.toFinset
  have hxF : x ∈ F := hfin.mem_toFinset.mpr hx
  have hclosed : IsClosed ((F.erase x : Finset Ω) : Set Ω) := (F.erase x).finite_toSet.isClosed
  let U : Set Ω := ((F.erase x : Finset Ω) : Set Ω)ᶜ
  have hxU : x ∈ U := by simp [U]
  have hU_pos : 0 < μ U :=
    (Measure.mem_support_iff_forall x).mp hx U (hclosed.isOpen_compl.mem_nhds hxU)
  have hμ_eq : μ = ∑ y ∈ F, μ {y} • Measure.dirac y :=
    eq_sum_dirac_of_measure_compl_eq_zero
      (by rw [hfin.coe_toFinset]; exact Measure.measure_compl_support)
  have hμU : μ U = μ {x} := by
    conv_lhs => rw [hμ_eq]
    rw [sum_apply]
    have hsingle : ∀ y ∈ F, y ≠ x → (μ {y} • Measure.dirac y) U = 0 := fun y hy hyx ↦ by
      have hyU : y ∉ U := by simp [U, hy, hyx]
      rw [smul_apply, Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet,
        Set.indicator_of_notMem hyU, smul_zero]
    rw [Finset.sum_eq_single x hsingle (fun hnot ↦ (hnot hxF).elim), smul_apply,
      Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet, Set.indicator_of_mem hxU,
      Pi.one_apply, smul_eq_mul, mul_one]
  rwa [← hμU]

private lemma integral_finset_sum_nnreal_dirac (F : Finset Ω) (m : Ω → ℝ≥0) (g : C(Ω, ℝ)) :
    ∫ z, g z ∂(∑ z ∈ F, m z • Measure.dirac z) = ∑ z ∈ F, (m z : ℝ) * g z := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have : IsFiniteMeasure (∑ z ∈ s, m z • Measure.dirac z) := ⟨by
      rw [sum_apply]
      exact ENNReal.sum_lt_top.mpr fun z _ ↦
        ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    rw [Finset.sum_cons, integral_add_measure
      (integrable_nnreal_smul (integrable_dirac (by simp)) (m a))
      (integrable_continuousMap g _), integral_smul_nnreal_measure, integral_dirac,
      NNReal.smul_def, smul_eq_mul, Finset.sum_cons, ih]

private lemma integral_eq_sum_of_measure_compl_eq_zero {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : Finset Ω} (hν : ν (F : Set Ω)ᶜ = 0) (g : C(Ω, ℝ)) :
    ∫ x, g x ∂ν = ∑ x ∈ F, ν.real {x} * g x := by
  have hν_eq : ν = ∑ x ∈ F, (ν {x}).toNNReal • Measure.dirac x := by
    conv_lhs => rw [eq_sum_dirac_of_measure_compl_eq_zero hν]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (measure_ne_top ν {x})]
  conv_lhs => rw [hν_eq]
  rw [integral_finset_sum_nnreal_dirac]
  rfl

end KarrAtomicHelpers

section KarrDimensionBound

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma card_finset_le_finrank_Lp_of_subset_support {μ : Measure Ω} [IsFiniteMeasure μ]
    [FiniteDimensional ℝ (Lp ℝ 1 μ)] {K : Finset Ω} (hK : (K : Set Ω) ⊆ μ.support) :
    K.card ≤ Module.finrank ℝ (Lp ℝ 1 μ) := by
  classical
  let r : K → ℝ := fun x ↦
    if h : (K.erase x.val).Nonempty then (Finset.inf'
        (K.erase x.val) h fun y ↦ dist x.val y) / 2 else 1
  have hr_pos : ∀ x : K, 0 < r x := fun x ↦ by
    dsimp [r]; split_ifs with h
    · exact half_pos ((Finset.lt_inf'_iff _).mpr fun y hy ↦
        dist_pos.mpr (Finset.ne_of_mem_erase hy).symm)
    · exact zero_lt_one
  let U : K → Set Ω := fun x ↦ Metric.ball x.val (r x)
  have hU_disj : Pairwise (Disjoint on U) := fun x y hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ by
    rw [Metric.mem_ball] at hzx hzy
    have hy_mem : y.val ∈ K.erase x.val :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hxy.symm, y.property⟩
    have hx_mem : x.val ∈ K.erase y.val :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hxy, x.property⟩
    have hrx : r x ≤ dist x.val y.val / 2 := by
      dsimp [r]; simp only [show (K.erase x.val).Nonempty from ⟨y.val, hy_mem⟩, ↓reduceDIte]
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ hy_mem) zero_le_two
    have hry : r y ≤ dist x.val y.val / 2 := by
      dsimp [r]; simp only [show (K.erase y.val).Nonempty from ⟨x.val, hx_mem⟩, ↓reduceDIte]
      have hle := Finset.inf'_le (fun w ↦ dist y.val w) hx_mem
      rw [dist_comm y.val x.val] at hle
      exact div_le_div_of_nonneg_right hle zero_le_two
    have htri : dist x.val y.val ≤ dist z x.val + dist z y.val := dist_triangle_left x.val y.val z
    linarith
  have hU_pos : ∀ x : K, 0 < μ (U x) := fun x ↦
    (Measure.mem_support_iff_forall x.val).mp (hK x.property) (U x) (Metric.ball_mem_nhds x.val
        (hr_pos x))
  let v : K → Lp ℝ 1 μ := fun x ↦
    indicatorConstLp 1 Metric.isOpen_ball.measurableSet (measure_ne_top μ (U x)) (1 : ℝ)
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun a ha x₀ ↦ by
    have hae_sum : (∑ x : K, a x • v x : Lp ℝ 1 μ) =ᵐ[μ]
        fun z ↦ ∑ x : K, a x * (U x).indicator (fun _ ↦ (1 : ℝ)) z := by
      have hfin_ae : ∀ S : Finset K, (∑ x ∈ S, a x • v x : Lp ℝ 1 μ) =ᵐ[μ]
          fun z ↦ ∑ x ∈ S, a x * (U x).indicator (fun _ ↦ (1 : ℝ)) z := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 1 μ] with z hz
          rw [hz, Pi.zero_apply, Finset.sum_empty]
        | cons x s hx ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (a x • v x) (∑ y ∈ s, a y • v y),
            Lp.coeFn_smul (a x) (v x),
            indicatorConstLp_coeFn (p := 1) (hs := Metric.isOpen_ball.measurableSet)
              (hμs := measure_ne_top μ (U x)) (c := (1 : ℝ)),
            ih] with z hz_add hz_smul hz_ind hz_ih
          rw [hz_add, Pi.add_apply, hz_smul, Pi.smul_apply, hz_ind, smul_eq_mul, hz_ih,
            Finset.sum_cons]
      exact hfin_ae Finset.univ
    have hae_zero : ∀ᵐ z ∂μ, ∑ x : K, a x * (U x).indicator (fun _ ↦ (1 : ℝ)) z = 0 := by
      filter_upwards [hae_sum, ha ▸ Lp.coeFn_zero ℝ 1 μ] with z hz₁ hz₂
      rw [← hz₁, hz₂, Pi.zero_apply]
    obtain ⟨z₀, hz₀U, hz₀_eq⟩ :
        (U x₀ ∩ {z | ∑ x : K, a x * (U x).indicator (fun _ ↦ (1 : ℝ)) z = 0}).Nonempty := by
      apply nonempty_of_measure_ne_zero
      rw [measure_inter_conull hae_zero]; exact (hU_pos x₀).ne'
    have hval : (∑ x : K, a x * (U x).indicator (fun _ ↦ (1 : ℝ)) z₀) = a x₀ := by
      rw [Finset.sum_eq_single x₀]
      · simp [Set.indicator_of_mem hz₀U]
      · intro x _ hxx₀
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hU_disj hxx₀.symm) hz₀U)]
      · exact fun hnot ↦ (hnot (Finset.mem_univ x₀)).elim
    exact hval ▸ hz₀_eq
  simpa using hli.fintype_card_le_finrank

end KarrDimensionBound

section KarrTheorem

variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma linearIndependent_eval_of_mem_extremePoints {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    {μ : Measure Ω} (hext : μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0)
    (hfin : μ.support.Finite) :
    LinearIndependent ℝ (fun (x : μ.support) (i : ι) ↦ f i x) := by
  have : IsFiniteMeasure μ := hext.1.1
  let _ : Fintype μ.support := hfin.fintype
  rw [Fintype.linearIndependent_iff]
  intro w hw x₀
  by_contra hx₀
  classical
  let F : Finset Ω := hfin.toFinset
  have hF_compl : μ (F : Set Ω)ᶜ = 0 := by
    rw [hfin.coe_toFinset]; exact Measure.measure_compl_support
  let wF : Ω → ℝ := fun z ↦ if hz : z ∈ μ.support then w ⟨z, hz⟩ else 0
  have hpos : ∀ x : μ.support, 0 < μ.real {x.val} := fun x ↦
    ENNReal.toReal_pos (measure_singleton_pos_of_mem_support hfin x.property).ne'
        (measure_ne_top μ _)
  let S_pos : Finset μ.support := Finset.univ.filter fun x ↦ w x ≠ 0
  have hx₀_mem : x₀ ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
  let ε : ℝ := Finset.inf' S_pos ⟨x₀, hx₀_mem⟩ fun x ↦ μ.real {x.val} / (2 * |w x|)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun x hx ↦
    div_pos (hpos x) (mul_pos two_pos (abs_pos.mpr (Finset.mem_filter.mp hx).2))
  have hε_bound : ∀ z ∈ F, |ε * wF z| ≤ μ.real {z} / 2 := fun z hzF ↦ by
    have hz : z ∈ μ.support := hfin.mem_toFinset.mp hzF
    rw [abs_mul, abs_of_pos hε_pos]
    simp only [wF, hz, ↓reduceDIte]
    by_cases hzw : w ⟨z, hz⟩ = 0
    · rw [hzw, abs_zero, mul_zero]; positivity
    · have hmem : (⟨z, hz⟩ : μ.support) ∈ S_pos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩
      have hle := Finset.inf'_le (fun x ↦ μ.real {x.val} / (2 * |w x|)) hmem
      have hmul := (le_div_iff₀ (mul_pos two_pos (abs_pos.mpr hzw))).mp hle
      linarith
  let mPlus : Ω → ℝ≥0 := fun z ↦ (μ.real {z} + ε * wF z).toNNReal
  let mMinus : Ω → ℝ≥0 := fun z ↦ (μ.real {z} - ε * wF z).toNNReal
  have hmPlus_coe : ∀ z ∈ F, (mPlus z : ℝ) = μ.real {z} + ε * wF z := fun z hzF ↦ by
    have hb := abs_le.mp (hε_bound z hzF)
    have hnn : 0 ≤ μ.real {z} := measureReal_nonneg
    exact Real.coe_toNNReal _ (by linarith)
  have hmMinus_coe : ∀ z ∈ F, (mMinus z : ℝ) = μ.real {z} - ε * wF z := fun z hzF ↦ by
    have hb := abs_le.mp (hε_bound z hzF)
    have hnn : 0 ≤ μ.real {z} := measureReal_nonneg
    exact Real.coe_toNNReal _ (by linarith)
  let μPos : Measure Ω := ∑ z ∈ F, mPlus z • Measure.dirac z
  let μNeg : Measure Ω := ∑ z ∈ F, mMinus z • Measure.dirac z
  have hfin_sum (m : Ω → ℝ≥0) : IsFiniteMeasure (∑ z ∈ F, m z • Measure.dirac z) := ⟨by
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun z _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  have hw_sum : ∀ i : ι, ∑ z ∈ F, wF z * f i z = 0 := fun i ↦ by
    have hbij : ∑ z ∈ F, wF z * f i z = ∑ x : μ.support, w x * f i x.val :=
      Finset.sum_bij (fun z hz ↦ ⟨z, hfin.mem_toFinset.mp hz⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.val, hfin.mem_toFinset.mpr x.property, Subtype.ext rfl⟩)
        fun z hz ↦ by simp [wF, hfin.mem_toFinset.mp hz]
    rw [hbij]; simpa using congrFun hw i
  have hμPos_mem : μPos ∈ momentMeasureSet f c := by
    have : IsFiniteMeasure μPos := hfin_sum mPlus
    refine ⟨this, fun i ↦ integrable_continuousMap (f i) μPos, fun i ↦ ?_⟩
    rw [integral_finset_sum_nnreal_dirac]
    have hcongr : ∑ z ∈ F, (mPlus z : ℝ) * f i z =
        (∑ z ∈ F, μ.real {z} * f i z) + ε * ∑ z ∈ F, wF z * f i z := by
      calc ∑ z ∈ F, (mPlus z : ℝ) * f i z
          = ∑ z ∈ F, (μ.real {z} * f i z + ε * (wF z * f i z)) :=
            Finset.sum_congr rfl fun z hz ↦ by rw [hmPlus_coe z hz]; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hcongr, hw_sum i, mul_zero, add_zero,
      ← integral_eq_sum_of_measure_compl_eq_zero hF_compl (f i), hext.1.2.2 i]
  have hμNeg_mem : μNeg ∈ momentMeasureSet f c := by
    have : IsFiniteMeasure μNeg := hfin_sum mMinus
    refine ⟨this, fun i ↦ integrable_continuousMap (f i) μNeg, fun i ↦ ?_⟩
    rw [integral_finset_sum_nnreal_dirac]
    have hcongr : ∑ z ∈ F, (mMinus z : ℝ) * f i z =
        (∑ z ∈ F, μ.real {z} * f i z) - ε * ∑ z ∈ F, wF z * f i z := by
      calc ∑ z ∈ F, (mMinus z : ℝ) * f i z
          = ∑ z ∈ F, (μ.real {z} * f i z - ε * (wF z * f i z)) :=
            Finset.sum_congr rfl fun z hz ↦ by rw [hmMinus_coe z hz]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hcongr, hw_sum i, mul_zero, sub_zero,
      ← integral_eq_sum_of_measure_compl_eq_zero hF_compl (f i), hext.1.2.2 i]
  have hmid : (1 / 2 : ℝ≥0) • μPos + (1 / 2 : ℝ≥0) • μNeg = μ := by
    conv_rhs => rw [eq_sum_dirac_of_measure_compl_eq_zero hF_compl]
    dsimp [μPos, μNeg]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul, ← Measure.coe_nnreal_smul]
    congr 1
    have hnn : (1 / 2 : ℝ≥0) * mPlus z + (1 / 2 : ℝ≥0) * mMinus z = (μ {z}).toNNReal := by
      apply NNReal.eq; push_cast
      rw [hmPlus_coe z hz, hmMinus_coe z hz]; change _ = μ.real {z}; ring
    rw [hnn, ENNReal.coe_toNNReal (measure_ne_top μ {z})]
  have heq : μPos = μ := hext.2 hμPos_mem hμNeg_mem
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have hx₀F : x₀.val ∈ F := hfin.mem_toFinset.mpr x₀.property
  have hval_plus : μPos {x₀.val} = mPlus x₀.val := by
    dsimp [μPos]
    rw [sum_apply, Finset.sum_eq_single x₀.val]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton x₀.val)]
    · intro z _ hzx₀; simp [Measure.dirac_apply' _ (measurableSet_singleton x₀.val), hzx₀.symm]
    · exact fun hnot ↦ (hnot hx₀F).elim
  have hreal_eq : μPos.real {x₀.val} = μ.real {x₀.val} :=
    congrArg (fun ν : Measure Ω ↦ ν.real {x₀.val}) heq
  rw [measureReal_def, hval_plus, ENNReal.coe_toReal, hmPlus_coe x₀.val hx₀F] at hreal_eq
  have hwx₀ : wF x₀.val = w x₀ := by simp [wF, x₀.property]
  rw [hwx₀] at hreal_eq
  exact mul_ne_zero hε_pos.ne' hx₀ (by linarith)

/-- **Karr's Extreme-Point Theorem**: on a compact metric Borel space `Ω` with finite constraint
index `ι`, a feasible finite measure `μ ∈ momentMeasureSet f c` is an `ℝ≥0`-extreme point of
`momentMeasureSet f c` if and only if `μ.support` is finite with
`μ.support.ncard ≤ Fintype.card ι` and the point-evaluation vectors
`fun (x : μ.support) (i : ι) ↦ f i x` are linearly independent over `ℝ`. -/
theorem mem_extremePoints_momentMeasureSet_iff [Fintype ι] {f : ι → C(Ω, ℝ)} {c : ι → ℝ}
    {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c) :
    μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 ↔
      μ.support.Finite ∧ μ.support.ncard ≤ Fintype.card ι ∧
        LinearIndependent ℝ (fun (x : μ.support) (i : ι) ↦ f i x) := by
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨fun hext ↦ ?_, fun ⟨hfin, _, hli⟩ ↦ ?_⟩
  · have htop : Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i)) = ⊤ :=
      (mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top hμ).mp hext
    have hfg : (⊤ : Submodule ℝ (Lp ℝ 1 μ)).FG := htop ▸ Submodule.fg_span (Set.finite_range _)
    have : FiniteDimensional ℝ (Lp ℝ 1 μ) := ⟨hfg⟩
    have hfinrank_le : Module.finrank ℝ (Lp ℝ 1 μ) ≤ Fintype.card ι := by
      rw [← finrank_top, ← htop]
      exact finrank_range_le_card _
    have hfin : μ.support.Finite := by
      by_contra hinf
      obtain ⟨K, hKsub, hKcard⟩ :=
        (Set.not_finite.mp hinf).exists_subset_card_eq (Fintype.card ι + 1)
      have hle := (card_finset_le_finrank_Lp_of_subset_support hKsub).trans hfinrank_le
      omega
    let _ : Fintype μ.support := hfin.fintype
    have hli := linearIndependent_eval_of_mem_extremePoints hext hfin
    have hcard : μ.support.ncard ≤ Fintype.card ι := by
      rw [Set.ncard_eq_toFinset_card _ hfin, Set.Finite.card_toFinset]
      simpa using hli.fintype_card_le_finrank
    exact ⟨hfin, hcard, hli⟩
  · refine ⟨hμ, fun μ₁ hμ₁ μ₂ _ ⟨a, _, ha, _, _, hcomb⟩ ↦ ?_⟩
    have : IsFiniteMeasure μ₁ := hμ₁.1
    let F : Finset Ω := hfin.toFinset
    have hμ_compl : μ (F : Set Ω)ᶜ = 0 := by
      rw [hfin.coe_toFinset]; exact Measure.measure_compl_support
    have hμ₁_compl : μ₁ (F : Set Ω)ᶜ = 0 := by
      have hle : (a : ℝ≥0∞) * μ₁ (F : Set Ω)ᶜ ≤ μ (F : Set Ω)ᶜ := by
        rw [← hcomb, add_apply, Measure.coe_nnreal_smul_apply]; exact le_self_add
      rw [hμ_compl, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.coe_ne_zero.mpr ha.ne')
    let _ : Fintype μ.support := hfin.fintype
    have hdiff_zero : ∑ x : μ.support,
        (μ₁.real {x.val} - μ.real {x.val}) • (fun i : ι ↦ f i x.val) = 0 := by
      ext i
      rw [Finset.sum_apply, Pi.zero_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hbij : ∑ x : μ.support, (μ₁.real {x.val} - μ.real {x.val}) * f i x.val =
          (∑ z ∈ F, μ₁.real {z} * f i z) - ∑ z ∈ F, μ.real {z} * f i z := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ hfin.mem_toFinset.mpr x.property)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ⟨⟨z, hfin.mem_toFinset.mp hz⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by ring
      rw [hbij, ← integral_eq_sum_of_measure_compl_eq_zero hμ₁_compl (f i),
        ← integral_eq_sum_of_measure_compl_eq_zero hμ_compl (f i), hμ₁.2.2 i, hμ.2.2 i, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hdiff_zero
    rw [eq_sum_dirac_of_measure_compl_eq_zero hμ₁_compl,
      eq_sum_dirac_of_measure_compl_eq_zero hμ_compl]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_eq : μ₁.real {z} = μ.real {z} :=
      sub_eq_zero.mp (hcoeff ⟨z, hfin.mem_toFinset.mp hz⟩)
    have hmeas_eq : μ₁ {z} = μ {z} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {z}),
        ← ENNReal.ofReal_toReal (measure_ne_top μ {z}), ← measureReal_def, ← measureReal_def, hz_eq]
    rw [hmeas_eq]

/-- **Sparse `(n + 1)`-point probability realization (Richter–Rogosinski / Karr corollary)**:
for any finite family `f : ι → C(Ω, ℝ)` on a compact metric Borel space `Ω` and any Borel
probability measure `μ` on `Ω`, there exists a Borel probability measure `ν` on `Ω` whose support
is finite of cardinality at most `Fintype.card ι + 1`, with `ℝ`-linearly independent augmented
evaluation vectors over `Option ι`, matching every expectation `∫ x, f i x ∂ν = ∫ x, f i x ∂μ`. -/
theorem exists_isProbabilityMeasure_support_ncard_le_succ_moment_eq [Fintype ι]
    (f : ι → C(Ω, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ν.support.Finite ∧
      ν.support.ncard ≤ Fintype.card ι + 1 ∧
      LinearIndependent ℝ
        (fun (x : ν.support) (o : Option ι) ↦ Option.elim o (1 : ℝ) fun i ↦ f i x) ∧
      ∀ i, ∫ x, f i x ∂ν = ∫ x, f i x ∂μ := by
  let f' : Option ι → C(Ω, ℝ) := fun o ↦ Option.elim o 1 f
  let c' : Option ι → ℝ := fun o ↦ ∫ x, f' o x ∂μ
  have h1 : ∃ o₀ : Option ι, f' o₀ = 1 ∧ c' o₀ = 1 := ⟨none, rfl, by simp [c', f']⟩
  obtain ⟨ν, hν_ext, hν_prob, hν_mom⟩ :=
    exists_mem_extremePoints_momentMeasureSet h1
      ⟨inferInstance, fun o ↦ integrable_continuousMap (f' o) μ, fun _ ↦ rfl⟩
  obtain ⟨hfin, hcard, hli⟩ := (mem_extremePoints_momentMeasureSet_iff hν_ext.1).mp hν_ext
  rw [Fintype.card_option] at hcard
  refine ⟨ν, hν_prob, hfin, hcard, ?_, fun i ↦ hν_mom (some i)⟩
  convert hli using 1
  ext x o; cases o <;> rfl

/-- **`Fin (n + 1)` probability specialization of Bauer–Karr**: if `f : Fin (n + 1) → C(Ω, ℝ)` and
`c : Fin (n + 1) → ℝ` satisfy `f 0 = 1` and `c 0 = 1` and `μ ∈ momentMeasureSet f c` on a compact
metric Borel space `Ω`, then there exists an extreme probability measure `ν` of
`momentMeasureSet f c` with `ν.support.Finite`, `ν.support.ncard ≤ n + 1`, and
`∀ i, ∫ x, f i x ∂ν = c i`. -/
theorem exists_mem_extremePoints_momentMeasureSet_fin_succ {n : ℕ}
    {f : Fin (n + 1) → C(Ω, ℝ)} {c : Fin (n + 1) → ℝ} (hf0 : f 0 = 1) (hc0 : c 0 = 1)
    {μ : Measure Ω} (hμ : μ ∈ momentMeasureSet f c) :
    ∃ ν ∈ (momentMeasureSet f c).extremePoints ℝ≥0,
      IsProbabilityMeasure ν ∧ ν.support.Finite ∧ ν.support.ncard ≤ n + 1 ∧
      ∀ i, ∫ x, f i x ∂ν = c i := by
  obtain ⟨ν, hν_ext, hν_prob, hν_mom⟩ :=
    exists_mem_extremePoints_momentMeasureSet ⟨0, hf0, hc0⟩ hμ
  obtain ⟨hfin, hcard, -⟩ := (mem_extremePoints_momentMeasureSet_iff hν_ext.1).mp hν_ext
  rw [Fintype.card_fin] at hcard
  exact ⟨ν, hν_ext, hν_prob, hfin, hcard, hν_mom⟩

end KarrTheorem

/-! ### 4. Concrete Positive and Negative Witnesses on `[0, 1]` -/

section UnitIntervalWitnesses

private lemma support_nnreal_smul_dirac {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {a : ℝ≥0} (ha : a ≠ 0) (x : Ω) :
    (a • Measure.dirac x).support = {x} := by
  ext y
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun hy ↦ ?_, fun hy U hU ↦ ?_⟩
  · by_contra hyx
    have hopen : IsOpen ({x}ᶜ : Set Ω) := isClosed_singleton.isOpen_compl
    have hpos := hy {x}ᶜ (hopen.mem_nhds hyx)
    rw [Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ hopen.measurableSet,
      Set.indicator_of_notMem (by simp), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [Set.mem_singleton_iff] at hy; subst hy
    obtain ⟨V, hVU, hVopen, hyV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ hVopen.measurableSet,
      Set.indicator_of_mem hyV, Pi.one_apply, mul_one, ENNReal.coe_pos]
    exact pos_iff_ne_zero.mpr ha

/-- **Positive extreme-point witness on `[0, 1]`**: for `Ω = Set.Icc (0 : ℝ) 1`, `f 0 = 1`,
`f 1 x = x`, `c 0 = 1`, and `c 1 = 1 / 2`, the two-point measure
`μ = (1 / 2) • δ_0 + (1 / 2) • δ_1` belongs to `(momentMeasureSet f c).extremePoints ℝ≥0`, has
finite support of cardinality `2`, and spans `Lp ℝ 1 μ` via `{f 0, f 1}`. -/
theorem twoPoint_mem_extremePoints_momentMeasureSet_unitInterval :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let f : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ) := ![1, ⟨Subtype.val, continuous_subtypeVal⟩]
    let c : Fin 2 → ℝ := ![1, 1 / 2]
    let μ : Measure (Set.Icc (0 : ℝ) 1) :=
      (1 / 2 : ℝ≥0) • Measure.dirac x₀ + (1 / 2 : ℝ≥0) • Measure.dirac x₁
    μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 ∧
      μ.support.Finite ∧ μ.support.ncard = 2 ∧
      Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i)) = ⊤ := by
  intro x₀ x₁ f c μ
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hμ_mem : μ ∈ momentMeasureSet f c := by
    refine ⟨inferInstance, fun i ↦ integrable_continuousMap (f i) μ, fun i ↦ ?_⟩
    dsimp [μ]
    rw [integral_add_measure (integrable_nnreal_smul (integrable_dirac (by simp)) (1 / 2))
        (integrable_nnreal_smul (integrable_dirac (by simp)) (1 / 2)),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> norm_num [f, c, x₀, x₁]
  have hsupp : μ.support = {x₀, x₁} := by
    dsimp [μ]
    rw [Measure.support_add, support_nnreal_smul_dirac (by norm_num) x₀,
      support_nnreal_smul_dirac (by norm_num) x₁, Set.singleton_union]
  have hsupp_fin : μ.support.Finite := hsupp ▸ Set.toFinite {x₀, x₁}
  have hncard : μ.support.ncard = 2 := by rw [hsupp, Set.ncard_pair hx_ne]
  have hli : LinearIndependent ℝ (fun (x : μ.support) (i : Fin 2) ↦ f i x) := by
    let _ : Fintype μ.support := hsupp_fin.fintype
    rw [Fintype.linearIndependent_iff]
    intro w hw z
    have h0 : ∑ x : μ.support, w x * f 0 x = 0 := by simpa using congrFun hw 0
    have h1 : ∑ x : μ.support, w x * f 1 x = 0 := by simpa using congrFun hw 1
    let p₀ : μ.support := ⟨x₀, hsupp ▸ Set.mem_insert x₀ {x₁}⟩
    let p₁ : μ.support := ⟨x₁, hsupp ▸ Set.mem_insert_of_mem x₀ rfl⟩
    have hp_ne : p₀ ≠ p₁ := fun h ↦ hx_ne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset μ.support) = {p₀, p₁} := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (hsupp ▸ q.property : q.val ∈ ({x₀, x₁} : Set (Set.Icc (0 : ℝ) 1))) with hq₀ | hq₁
      · exact Or.inl (Subtype.ext hq₀)
      · exact Or.inr (Subtype.ext hq₁)
    rw [huniv, Finset.sum_pair hp_ne] at h0 h1
    simp only [f, Matrix.cons_val_zero, one_apply, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousMap.coe_mk] at h0 h1
    have hp₀_val : (p₀.val : ℝ) = 0 := rfl
    have hp₁_val : (p₁.val : ℝ) = 1 := rfl
    rw [hp₀_val, hp₁_val] at h1
    have hq : z = p₀ ∨ z = p₁ := by
      have := Finset.mem_univ z; rwa [huniv, Finset.mem_insert, Finset.mem_singleton] at this
    rcases hq with rfl | rfl <;> linarith
  have hext : μ ∈ (momentMeasureSet f c).extremePoints ℝ≥0 :=
    (mem_extremePoints_momentMeasureSet_iff hμ_mem).mpr ⟨hsupp_fin, by simp [hncard], hli⟩
  exact ⟨hext, hsupp_fin, hncard,
    (mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top hμ_mem).mp hext⟩

/-- **Negative non-extreme witness on `[0, 1]`**: for `Ω = Set.Icc (0 : ℝ) 1`, `f 0 = 1`,
`f 1 x = x`, `c 0 = 1`, and `c 1 = 1 / 2`, the three-point measure
`μ = (1 / 4) • δ_0 + (1 / 2) • δ_{1/2} + (1 / 4) • δ_1` belongs to `momentMeasureSet f c`, has
finite support of cardinality `3 > 2`, is not an extreme point of `momentMeasureSet f c`, and
`{f 0, f 1}` does not span `Lp ℝ 1 μ`. -/
theorem threePoint_notMem_extremePoints_momentMeasureSet_unitInterval :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let xHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let f : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ) := ![1, ⟨Subtype.val, continuous_subtypeVal⟩]
    let c : Fin 2 → ℝ := ![1, 1 / 2]
    let μ : Measure (Set.Icc (0 : ℝ) 1) :=
      (1 / 4 : ℝ≥0) • Measure.dirac x₀ + (1 / 2 : ℝ≥0) • Measure.dirac xHalf +
        (1 / 4 : ℝ≥0) • Measure.dirac x₁
    μ ∈ momentMeasureSet f c ∧
      μ.support.Finite ∧ μ.support.ncard = 3 ∧
      μ ∉ (momentMeasureSet f c).extremePoints ℝ≥0 ∧
      Submodule.span ℝ (Set.range fun i ↦ ContinuousMap.toLp 1 μ ℝ (f i)) ≠ ⊤ := by
  intro x₀ xHalf x₁ f c μ
  have hx0h : x₀ ≠ xHalf := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hx01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hxh1 : xHalf ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hμ_mem : μ ∈ momentMeasureSet f c := by
    refine ⟨inferInstance, fun i ↦ integrable_continuousMap (f i) μ, fun i ↦ ?_⟩
    have hint₀ : Integrable (f i) ((1 / 4 : ℝ≥0) • Measure.dirac x₀) :=
      integrable_nnreal_smul (integrable_dirac (by simp)) (1 / 4)
    have hinth : Integrable (f i) ((1 / 2 : ℝ≥0) • Measure.dirac xHalf) :=
      integrable_nnreal_smul (integrable_dirac (by simp)) (1 / 2)
    have hint₁ : Integrable (f i) ((1 / 4 : ℝ≥0) • Measure.dirac x₁) :=
      integrable_nnreal_smul (integrable_dirac (by simp)) (1 / 4)
    dsimp [μ]
    rw [integral_add_measure (hint₀.add_measure hinth) hint₁, integral_add_measure hint₀ hinth,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> norm_num [f, c, x₀, xHalf, x₁]
  have hsupp : μ.support = {x₀, xHalf, x₁} := by
    dsimp [μ]
    rw [Measure.support_add, Measure.support_add,
      support_nnreal_smul_dirac (by norm_num) x₀,
      support_nnreal_smul_dirac (by norm_num) xHalf,
      support_nnreal_smul_dirac (by norm_num) x₁]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have hsupp_fin : μ.support.Finite := hsupp ▸ Set.toFinite {x₀, xHalf, x₁}
  have hncard : μ.support.ncard = 3 := by
    rw [hsupp, Set.ncard_insert_of_notMem (by simp [hx0h, hx01]), Set.ncard_pair hxh1]
  have hnot_ext : μ ∉ (momentMeasureSet f c).extremePoints ℝ≥0 := fun hext ↦ by
    have hcard := ((mem_extremePoints_momentMeasureSet_iff hμ_mem).mp hext).2.1
    rw [hncard, Fintype.card_fin] at hcard
    omega
  exact ⟨hμ_mem, hsupp_fin, hncard, hnot_ext,
    fun htop ↦ hnot_ext ((mem_extremePoints_momentMeasureSet_iff_span_toLp_eq_top hμ_mem).mpr htop)⟩

end UnitIntervalWitnesses

end MeasureTheory
