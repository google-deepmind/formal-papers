module

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Regular Borel Probability Measures on Compact Hausdorff Spaces

This submodule defines `MeasureTheory.RegularProbabilityMeasure G`, the bundled space of regular
Borel probability measures on a topological measurable space `G`, together with extensionality,
topological supports, Dirac point masses, finite convex combinations, and the normalized Haar
probability measure on compact Hausdorff topological groups.

## Main declarations

* `MeasureTheory.RegularProbabilityMeasure`: bundled regular Borel probability measures on `G`.
* `MeasureTheory.RegularProbabilityMeasure.ext_of_integral_eq`: characterization by integrals on
  `C(G, ℝ)`.
* `MeasureTheory.RegularProbabilityMeasure.support`,
  `MeasureTheory.RegularProbabilityMeasure.mem_support_iff`,
  `MeasureTheory.RegularProbabilityMeasure.isCompact_support`,
  `MeasureTheory.RegularProbabilityMeasure.measure_support`,
  `MeasureTheory.RegularProbabilityMeasure.support_nonempty`,
  `MeasureTheory.RegularProbabilityMeasure.support_subset_of_isClosed`: support API.
* `MeasureTheory.RegularProbabilityMeasure.dirac`,
  `MeasureTheory.RegularProbabilityMeasure.dirac_injective`,
  `MeasureTheory.RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton`: Dirac masses.
* `MeasureTheory.RegularProbabilityMeasure.finsetSum`,
  `MeasureTheory.RegularProbabilityMeasure.integral_finsetSum`,
  `MeasureTheory.RegularProbabilityMeasure.support_finsetSum`,
  `MeasureTheory.RegularProbabilityMeasure.exists_eq_finsetSum_of_support_subset`: finite convex
  combinations and finite-support characterization.
* `MeasureTheory.RegularProbabilityMeasure.haarProb`,
  `MeasureTheory.RegularProbabilityMeasure.support_haarProb`: normalized Haar probability measure.

## References

* M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact
  Hausdorff Topological Groups*, arXiv:2204.09478 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- A regular Borel probability measure on a topological measurable space `G`. -/
@[ext]
structure RegularProbabilityMeasure (G : Type*) [TopologicalSpace G] [MeasurableSpace G] where
  /-- The underlying `Measure G`. -/
  toMeasure : Measure G
  /-- Probability normalization of `toMeasure`. -/
  isProbabilityMeasure : IsProbabilityMeasure toMeasure
  /-- Borel regularity of `toMeasure`. -/
  regular : toMeasure.Regular

namespace RegularProbabilityMeasure

attribute [instance] isProbabilityMeasure regular

section Topological

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

instance : Coe (RegularProbabilityMeasure G) (Measure G) := ⟨toMeasure⟩

/-- Total mass of a regular probability measure is `1`. -/
theorem measure_univ (μ : RegularProbabilityMeasure G) : μ.toMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Real-valued total mass of a regular probability measure is `1`. -/
theorem measureReal_univ (μ : RegularProbabilityMeasure G) : μ.toMeasure.real Set.univ = 1 := by
  simp [measureReal_def]

/-- Injectivity of `toMeasure : RegularProbabilityMeasure G → Measure G`. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : RegularProbabilityMeasure G → Measure G) :=
  fun _ _ h ↦ RegularProbabilityMeasure.ext h

/-- Two regular probability measures coincide iff they agree on all real continuous functions. -/
theorem ext_of_integral_eq [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
    {μ ν : RegularProbabilityMeasure G}
    (h : ∀ f : C(G, ℝ), ∫ x, f x ∂μ.toMeasure = ∫ x, f x ∂ν.toMeasure) :
    μ = ν :=
  RegularProbabilityMeasure.ext
    (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap)

/-- The topological support of a regular probability measure `μ`. -/
def support (μ : RegularProbabilityMeasure G) : Set G := μ.toMeasure.support

/-- Definitional unfolding of `RegularProbabilityMeasure.support`. -/
theorem support_def (μ : RegularProbabilityMeasure G) : μ.support = μ.toMeasure.support := rfl

/-- Characterization of membership in `μ.support` via positive measure on open neighborhoods. -/
@[simp, grind =]
theorem mem_support_iff (μ : RegularProbabilityMeasure G) {x : G} :
    x ∈ μ.support ↔ ∀ U : Set G, x ∈ U → IsOpen U → 0 < μ.toMeasure U := by
  rw [support_def, Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq]

/-- The support of a regular probability measure is closed. -/
theorem isClosed_support (μ : RegularProbabilityMeasure G) : IsClosed μ.support :=
  Measure.isClosed_support

/-- The support of a regular probability measure on a compact space is compact. -/
theorem isCompact_support [CompactSpace G] (μ : RegularProbabilityMeasure G) :
    IsCompact μ.support :=
  μ.isClosed_support.isCompact

/-- The support of a regular probability measure has full measure `1`. -/
@[simp]
theorem measure_support [OpensMeasurableSpace G] (μ : RegularProbabilityMeasure G) :
    μ.toMeasure μ.support = 1 := by
  rw [← prob_compl_eq_zero_iff μ.isClosed_support.measurableSet, support_def,
    Measure.measure_compl_support_of_regular]

/-- The complement of the support of a regular probability measure has measure `0`. -/
@[simp]
theorem measure_compl_support (μ : RegularProbabilityMeasure G) : μ.toMeasure μ.supportᶜ = 0 :=
  Measure.measure_compl_support_of_regular

/-- The support of a regular probability measure is nonempty. -/
theorem support_nonempty [OpensMeasurableSpace G] (μ : RegularProbabilityMeasure G) :
    μ.support.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 := μ.measure_support
  rw [h, MeasureTheory.measure_empty] at h1
  exact zero_ne_one h1

/-- If `K` is closed and `μ K = 1`, then `μ.support ⊆ K`. -/
theorem support_subset_of_isClosed [OpensMeasurableSpace G] {μ : RegularProbabilityMeasure G}
    {K : Set G} (hK : IsClosed K) (hμK : μ.toMeasure K = 1) : μ.support ⊆ K :=
  Measure.support_subset_of_isClosed hK
    (mem_ae_iff.mpr ((prob_compl_eq_zero_iff hK.measurableSet).mpr hμK))

end Topological

section Dirac

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- Underlying measure of `RegularProbabilityMeasure.dirac x`. -/
@[simp, grind =]
theorem toMeasure_dirac [R1Space G] [BorelSpace G] (x : G) :
    (⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure, inferInstance⟩ :
      RegularProbabilityMeasure G).toMeasure = Measure.dirac x := rfl

end Dirac

section Constructors

variable {G : Type*} [TopologicalSpace G] [R1Space G] [MeasurableSpace G] [BorelSpace G]

/-- The Dirac point mass at `x : G` as a regular Borel probability measure. -/
noncomputable def dirac (x : G) : RegularProbabilityMeasure G where
  toMeasure := Measure.dirac x
  isProbabilityMeasure := Measure.dirac.isProbabilityMeasure
  regular := inferInstance

/-- Underlying measure of `RegularProbabilityMeasure.dirac x`. -/
@[simp, grind =]
theorem toMeasure_dirac' (x : G) : (dirac x).toMeasure = Measure.dirac x := rfl

/-- The support of `dirac x` in a `T1Space` is `{x}`. -/
@[simp]
theorem support_dirac [T1Space G] (x : G) : (dirac x).support = {x} := by
  rw [support_def, toMeasure_dirac', Measure.support_dirac, closure_singleton]

/-- `dirac : G → RegularProbabilityMeasure G` is injective on a `T1Space`. -/
theorem dirac_injective [T1Space G] :
    Function.Injective (dirac : G → RegularProbabilityMeasure G) := by
  intro x y h
  by_contra hne
  have h1 : (dirac x).toMeasure {x} = (dirac y).toMeasure {x} :=
    congrArg (fun ρ ↦ ρ.toMeasure {x}) h
  rw [toMeasure_dirac', toMeasure_dirac', Measure.dirac_apply_of_mem (Set.mem_singleton x),
    Measure.dirac_apply' y (measurableSet_singleton x),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))] at h1
  exact one_ne_zero h1

/-- A regular probability measure whose support is contained in `{x}` equals `dirac x`. -/
theorem eq_dirac_of_support_subset_singleton {μ : RegularProbabilityMeasure G} {x : G}
    (h : μ.support ⊆ {x}) : μ = dirac x := by
  refine RegularProbabilityMeasure.ext ?_
  have hsmul : μ.toMeasure = μ.toMeasure Set.univ • Measure.dirac x := by
    refine Measure.eq_smul_dirac_of_forall_notMem μ.toMeasure x fun s _ hxs ↦ ?_
    refine measure_mono_null (t := μ.supportᶜ) ?_ μ.measure_compl_support
    exact fun y hy hy_supp ↦ hxs (Set.mem_singleton_iff.mp (h hy_supp) ▸ hy)
  rwa [μ.measure_univ, one_smul] at hsmul

/-- Finite convex combination `∑ i, w i • δ_{x i}` as a regular probability measure. -/
noncomputable def finsetSum {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (x : ι → G) : RegularProbabilityMeasure G where
  toMeasure := ∑ i, w i • Measure.dirac (x i)
  isProbabilityMeasure := TauCeti.isProbabilityMeasure_sum_smul_dirac hw x
  regular := by
    let _ := TauCeti.isProbabilityMeasure_sum_smul_dirac hw x
    have hinner : (∑ i, w i • Measure.dirac (x i)).InnerRegular := by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => rw [Finset.sum_empty]; infer_instance
      | insert a s ha ih => rw [Finset.sum_insert ha]; let _ := ih; infer_instance
    exact {
      innerRegular := fun _ hU r hr ↦ hinner.innerRegular hU.measurableSet r hr
      outerRegular := fun s hs r hr ↦
        (Measure.OuterRegular.finsetSum Finset.univ).outerRegular hs r hr }

/-- Underlying measure of `RegularProbabilityMeasure.finsetSum`. -/
@[simp, grind =]
theorem toMeasure_finsetSum {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (x : ι → G) : (finsetSum w hw x).toMeasure = ∑ i, w i • Measure.dirac (x i) := rfl

end Constructors

section FiniteSupportCompact

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma integral_finset_sum_smul_dirac {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ≥0) (x : ι → G) (f : C(G, E)) :
    ∫ y, f y ∂(∑ i ∈ s, w i • Measure.dirac (x i)) =
      ∑ i ∈ s, (w i : ℝ) • f (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have hint1 : Integrable f (w a • Measure.dirac (x a)) :=
        (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.coe_ne_top
      have hint2 : Integrable f (∑ i ∈ s, w i • Measure.dirac (x i)) := by
        let _ : IsFiniteMeasure (∑ i ∈ s, w i • Measure.dirac (x i)) := by
          clear ih
          induction s using Finset.induction with
          | empty => rw [Finset.sum_empty]; infer_instance
          | insert b t hb iht => rw [Finset.sum_insert hb]; let _ := iht; infer_instance
        exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_insert ha, integral_add_measure hint1 hint2, integral_smul_nnreal_measure,
        integral_dirac, ih, Finset.sum_insert ha]
      simp only [NNReal.smul_def]

/-- Integral of a continuous function against `finsetSum w hw x`. -/
theorem integral_finsetSum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (x : ι → G)
    (f : C(G, E)) :
    ∫ y, f y ∂(finsetSum w hw x).toMeasure = ∑ i, (w i : ℝ) • f (x i) := by
  rw [toMeasure_finsetSum]
  exact integral_finset_sum_smul_dirac Finset.univ w x f

end FiniteSupportCompact

section FiniteSupport

variable {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Support of `finsetSum w hw x` consists of the points `x i` carrying strictly positive weight. -/
theorem support_finsetSum {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (x : ι → G) :
    (finsetSum w hw x).support = {y : G | ∃ i : ι, 0 < w i ∧ x i = y} := by
  classical
  ext y
  rw [mem_support_iff]
  constructor
  · intro hy
    by_contra hnone
    have hnone' : ∀ i : ι, 0 < w i → x i ≠ y := by simpa using hnone
    let S : Set G := Set.image x {i : ι | 0 < w i}
    have hS_closed : IsClosed S :=
      ((Set.finite_range x).subset (Set.image_subset_range _ _)).isClosed
    have hyS : y ∈ Sᶜ := fun ⟨i, hi, hix⟩ ↦ hnone' i hi hix
    have hpos := hy Sᶜ hyS hS_closed.isOpen_compl
    have hzero : (finsetSum w hw x).toMeasure Sᶜ = 0 := by
      rw [toMeasure_finsetSum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : 0 < w i
      · have hxi : x i ∉ Sᶜ := fun h ↦ h ⟨i, hi, rfl⟩
        rw [smul_apply, Measure.dirac_apply' _ hS_closed.isOpen_compl.measurableSet,
          Set.indicator_of_notMem hxi, smul_zero]
      · have hi0 : w i = 0 := le_antisymm (not_lt.mp hi) bot_le
        rw [hi0, zero_smul, FunLike.coe_zero, Pi.zero_apply]
    exact hpos.ne' hzero
  · rintro ⟨i, hi, rfl⟩ U hU _
    have hle : (w i : ℝ≥0∞) ≤ (finsetSum w hw x).toMeasure U := by
      rw [toMeasure_finsetSum, FunLike.coe_sum, Finset.sum_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i))
      rw [smul_apply, Measure.dirac_apply_of_mem hU, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hi) hle

/-- A regular probability measure supported inside a finset `s` is a convex combination of Dirac
measures at points of `s`. -/
theorem exists_eq_finsetSum_of_support_subset {μ : RegularProbabilityMeasure G} {s : Finset G}
    (hs : μ.support ⊆ s) :
    ∃ w : s → ℝ≥0, ∃ hw : ∑ x, w x = 1, μ = finsetSum w hw Subtype.val := by
  have hae : ∀ᵐ x ∂μ.toMeasure, x ∈ (s : Set G) := by
    rw [ae_iff]
    refine measure_mono_null (t := μ.supportᶜ) ?_ μ.measure_compl_support
    exact fun x hx hx_supp ↦ hx (hs hx_supp)
  obtain ⟨w, hw1, hμ⟩ := TauCeti.exists_eq_sum_smul_dirac_of_ae_mem_finset hae
  exact ⟨w, hw1, RegularProbabilityMeasure.ext hμ⟩

end FiniteSupport

section Haar

/-- Normalized Haar probability measure on a compact Hausdorff group as a
`RegularProbabilityMeasure G`. -/
noncomputable def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : RegularProbabilityMeasure G where
  toMeasure := Measure.haarProbMeasure G
  isProbabilityMeasure := Measure.isProbabilityMeasure_haarProbMeasure G
  regular := Measure.regular_haarProbMeasure G

/-- Underlying measure of `RegularProbabilityMeasure.haarProb G`. -/
@[simp, grind =]
theorem toMeasure_haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (haarProb G).toMeasure = Measure.haarProbMeasure G := rfl

/-- The support of `haarProb G` is the entire group `G`. -/
@[simp]
theorem support_haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : (haarProb G).support = Set.univ := by
  rw [support_def, toMeasure_haarProb, Measure.support_eq_univ]

end Haar

end RegularProbabilityMeasure

end MeasureTheory
