module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.ErgodicDualityPrinciple.ErgodicOptimization
import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Unique Ergodicity, Strict Ergodicity, and Furstenberg–Oxtoby Uniform Convergence

This module develops uniquely ergodic and strictly ergodic dynamical systems on measurable and
topological spaces, connecting invariance-simplex collapse, topological support minimality,
Furstenberg–Oxtoby uniform and pointwise Birkhoff convergence, and Kronecker–Weyl equidistribution:

1. **Unique ergodicity and strict ergodicity**: `MeasureTheory.IsUniquelyErgodic` characterizes maps
   admitting a unique invariant probability measure
   `MeasureTheory.IsUniquelyErgodic.uniqueErgodicMeasure`, and `MeasureTheory.IsStrictlyErgodic`
   combines continuity, topological minimality (`Dynamics.IsMinimalSubset`), and unique ergodicity.
2. **Ergodicity, conjugacy, factor descent, and support minimality**: nonemptiness, automatic
   ergodicity of the unique invariant measure, topological conjugacy invariance, factor descent onto
   compact metrizable spaces, uniqueness of `μ.support` as the minimal closed forward-invariant
   subset, and strict-positivity characterizations (`Measure.IsOpenPosMeasure`, full support).
3. **Furstenberg–Oxtoby characterizations**: four-way `List.TFAE` and pairwise equivalences on
   nonempty compact metrizable spaces across uniform and pointwise convergence on `C(X, ℝ)` and
   dense subsets, plus limit identification and the dense-orbit / minimal criterion.
4. **Kronecker–Weyl circle rotations and `[Nontrivial]` witnesses**: four-way `List.TFAE` for left
   rotations `(a + ·)` on `AddCircle p` (`p > 0`), uniform Cesàro equidistribution against
   `AddCircle.haarAddCircle`, and `[Nontrivial]` separation witnesses on `AddCircle (1 : ℝ)` and
   `Bool`.

## Main declarations

* `MeasureTheory.IsUniquelyErgodic`, `MeasureTheory.IsUniquelyErgodic.uniqueErgodicMeasure`,
  `MeasureTheory.IsStrictlyErgodic`, `MeasureTheory.isStrictlyErgodic_iff_forall_isClosed`:
  unique and strict ergodicity predicates and unique invariant probability measure API.
* `MeasureTheory.IsUniquelyErgodic.ergodic_uniqueErgodicMeasure`,
  `Homeomorph.isUniquelyErgodic_iff_of_semiconj`, `Homeomorph.isStrictlyErgodic_iff_of_semiconj`,
  `MeasureTheory.IsUniquelyErgodic.of_surjective_semiconj`,
  `MeasureTheory.IsUniquelyErgodic.isMinimalSubset_support`,
  `MeasureTheory.IsUniquelyErgodic.eq_support_of_isMinimalSubset`,
  `MeasureTheory.isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure`: ergodicity,
  conjugacy, factor descent, and support minimality.
* `MeasureTheory.isUniquelyErgodic_furstenberg_oxtoby_tfae`,
  `MeasureTheory.IsUniquelyErgodic.tendstoUniformly_birkhoffAverage_integral`,
  `MeasureTheory.isUniquelyErgodic_iff_exists_continuous_tendsto_of_dense_orbit`,
  `MeasureTheory.isUniquelyErgodic_iff_exists_continuous_tendsto_of_minimal`:
  Furstenberg–Oxtoby uniform, pointwise, dense-observable, and dense-orbit characterizations.
* `AddCircle.isUniquelyErgodic_add_left_tfae`, `AddCircle.uniqueErgodicMeasure_add_left`,
  `AddCircle.tendstoUniformly_birkhoffAverage_add_left`,
  `AddCircle.tendstoUniformly_cesaro_add_left`,
  `MeasureTheory.exists_nontrivial_isStrictlyErgodic`,
  `MeasureTheory.exists_nontrivial_not_isUniquelyErgodic`,
  `MeasureTheory.exists_nontrivial_not_isStrictlyErgodic`: Kronecker–Weyl circle rotations and
  `[Nontrivial]` separation witnesses.

## References

* Krzysztof Frączek, Adam Kanigowski, Mariusz Lemańczyk, *Prime number theorem for regular
  Toeplitz subshifts*, arXiv:2004.10418 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory

/-! ### Unique ergodicity and strict ergodicity -/

section Definitions

/-- A transformation `T : X → X` on a measurable space `X` is uniquely ergodic if there exists a
unique `T`-invariant probability measure `μ` on `X`. -/
def IsUniquelyErgodic {X : Type*} [MeasurableSpace X] (T : X → X) : Prop :=
  ∃! μ : Measure X, MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ

/-- Definitional equality unfolding `MeasureTheory.IsUniquelyErgodic`. -/
lemma isUniquelyErgodic_def {X : Type*} [MeasurableSpace X] (T : X → X) :
    IsUniquelyErgodic T = (∃! μ : Measure X, MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsUniquelyErgodic`. -/
@[simp, grind =]
lemma isUniquelyErgodic_iff {X : Type*} [MeasurableSpace X] {T : X → X} :
    IsUniquelyErgodic T ↔ ∃! μ : Measure X, MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

/-- The unique `T`-invariant probability measure on `X` associated to a uniquely ergodic
transformation `T : X → X`. -/
noncomputable def IsUniquelyErgodic.uniqueErgodicMeasure {X : Type*} [MeasurableSpace X]
    {T : X → X} (h : IsUniquelyErgodic T) : Measure X :=
  h.choose

/-- The unique ergodic measure of a uniquely ergodic map `T` is preserved by `T`. -/
theorem IsUniquelyErgodic.measurePreserving_uniqueErgodicMeasure {X : Type*} [MeasurableSpace X]
    {T : X → X} (h : IsUniquelyErgodic T) :
    MeasurePreserving T h.uniqueErgodicMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.1

/-- The unique ergodic measure of a uniquely ergodic map `T` is a probability measure. -/
theorem IsUniquelyErgodic.isProbabilityMeasure_uniqueErgodicMeasure {X : Type*}
    [MeasurableSpace X] {T : X → X} (h : IsUniquelyErgodic T) :
    IsProbabilityMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.2

/-- Every `T`-invariant probability measure on `X` coincides with `h.uniqueErgodicMeasure`. -/
theorem IsUniquelyErgodic.eq_uniqueErgodicMeasure {X : Type*} [MeasurableSpace X] {T : X → X}
    (h : IsUniquelyErgodic T) {μ : Measure X} (hmp : MeasurePreserving T μ μ)
    (hprob : IsProbabilityMeasure μ) : μ = h.uniqueErgodicMeasure :=
  h.choose_spec.2 μ ⟨hmp, hprob⟩

/-- Any two `T`-invariant probability measures for a uniquely ergodic map `T` are equal. -/
theorem IsUniquelyErgodic.measure_eq {X : Type*} [MeasurableSpace X] {T : X → X}
    (h : IsUniquelyErgodic T) {μ ν : Measure X} (hμ : MeasurePreserving T μ μ)
    (hμp : IsProbabilityMeasure μ) (hν : MeasurePreserving T ν ν) (hνp : IsProbabilityMeasure ν) :
    μ = ν :=
  (h.eq_uniqueErgodicMeasure hμ hμp).trans (h.eq_uniqueErgodicMeasure hν hνp).symm

/-- A transformation `T : X → X` on a topological measurable space `X` is strictly ergodic if `T`
is continuous, the ambient space `Set.univ` is a minimal subset for `T`, and `T` is uniquely
ergodic. -/
def IsStrictlyErgodic {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X) : Prop :=
  Continuous T ∧ Dynamics.IsMinimalSubset T Set.univ ∧ IsUniquelyErgodic T

/-- Definitional equality unfolding `MeasureTheory.IsStrictlyErgodic`. -/
lemma isStrictlyErgodic_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X) :
    IsStrictlyErgodic T =
      (Continuous T ∧ Dynamics.IsMinimalSubset T Set.univ ∧ IsUniquelyErgodic T) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsStrictlyErgodic`. -/
@[simp, grind =]
lemma isStrictlyErgodic_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {T : X → X} :
    IsStrictlyErgodic T ↔
      Continuous T ∧ Dynamics.IsMinimalSubset T Set.univ ∧ IsUniquelyErgodic T :=
  Iff.rfl

/-- Every strictly ergodic transformation is continuous. -/
theorem IsStrictlyErgodic.continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {T : X → X} (h : IsStrictlyErgodic T) : Continuous T :=
  h.1

/-- For a strictly ergodic transformation `T`, the ambient space `Set.univ` is minimal for `T`. -/
theorem IsStrictlyErgodic.isMinimalSubset_univ {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {T : X → X} (h : IsStrictlyErgodic T) :
    Dynamics.IsMinimalSubset T (Set.univ : Set X) :=
  h.2.1

/-- Every strictly ergodic transformation is uniquely ergodic. -/
theorem IsStrictlyErgodic.isUniquelyErgodic {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {T : X → X} (h : IsStrictlyErgodic T) : IsUniquelyErgodic T :=
  h.2.2

/-- Closed-proper-subset characterization of `MeasureTheory.IsStrictlyErgodic`: `T` is strictly
ergodic if and only if `T` is continuous, `X` is nonempty, every nonempty closed forward-invariant
subset of `X` equals `Set.univ`, and `T` is uniquely ergodic. -/
theorem isStrictlyErgodic_iff_forall_isClosed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {T : X → X} :
    IsStrictlyErgodic T ↔
      Continuous T ∧
        (Nonempty X ∧ ∀ K : Set X, IsClosed K → K.Nonempty → Set.MapsTo T K K → K = Set.univ) ∧
        IsUniquelyErgodic T := by
  rw [isStrictlyErgodic_iff, Dynamics.isMinimalSubset_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp only [nonempty_iff_univ_nonempty, isClosed_univ, mapsTo_univ, subset_univ, true_imp_iff,
    true_and]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by tauto

end Definitions

/-! ### Automatic ergodicity, conjugacy invariance, factor descent, and support minimality -/

section Ergodicity

variable {X : Type*} [MeasurableSpace X] {T : X → X}

/-- If `T : X → X` is uniquely ergodic, then the underlying space `X` is nonempty. -/
theorem IsUniquelyErgodic.nonempty (h : IsUniquelyErgodic T) : Nonempty X := by
  have : IsProbabilityMeasure h.uniqueErgodicMeasure := h.isProbabilityMeasure_uniqueErgodicMeasure
  exact nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure

/-- If `T : X → X` is uniquely ergodic, then `T` is ergodic with respect to its unique invariant
probability measure `h.uniqueErgodicMeasure`. -/
theorem IsUniquelyErgodic.ergodic_uniqueErgodicMeasure (h : IsUniquelyErgodic T) :
    Ergodic T h.uniqueErgodicMeasure := by
  refine Ergodic.of_mem_extremePoints (mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩)
  · exact ⟨h.measurePreserving_uniqueErgodicMeasure, h.isProbabilityMeasure_uniqueErgodicMeasure⟩
  · rintro ν₁ ⟨hmp₁, hprob₁⟩ _ _ _
    exact h.eq_uniqueErgodicMeasure hmp₁ hprob₁

/-- For a uniquely ergodic map `T : X → X`, every `T`-invariant probability measure `μ` is
ergodic. -/
theorem IsUniquelyErgodic.ergodic_of_measurePreserving (h : IsUniquelyErgodic T) {μ : Measure X}
    (hmp : MeasurePreserving T μ μ) [hprob : IsProbabilityMeasure μ] : Ergodic T μ :=
  h.eq_uniqueErgodicMeasure hmp hprob ▸ h.ergodic_uniqueErgodicMeasure

end Ergodicity

section MeasurableConjugacy

private lemma isUniquelyErgodic_of_measurableEquiv_semiconj {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → X} {S : Y → Y} (e : X ≃ᵐ Y) (hconj : Semiconj e T S)
    (hT : IsUniquelyErgodic T) : IsUniquelyErgodic S := by
  have hS_meas : Measurable S := by
    have heq : S = e ∘ T ∘ e.symm := funext fun y ↦ by
      simpa [Function.comp_apply, e.apply_symm_apply] using (hconj (e.symm y)).symm
    rw [heq]
    exact e.measurable.comp
      (hT.measurePreserving_uniqueErgodicMeasure.measurable.comp e.symm.measurable)
  have : IsProbabilityMeasure hT.uniqueErgodicMeasure :=
    hT.isProbabilityMeasure_uniqueErgodicMeasure
  have hmap_mp : MeasurePreserving e hT.uniqueErgodicMeasure (hT.uniqueErgodicMeasure.map e) :=
    ⟨e.measurable, rfl⟩
  have hmap_S : MeasurePreserving S (hT.uniqueErgodicMeasure.map e)
      (hT.uniqueErgodicMeasure.map e) :=
    hmap_mp.of_semiconj hT.measurePreserving_uniqueErgodicMeasure hconj hS_meas
  refine ⟨hT.uniqueErgodicMeasure.map e, ⟨hmap_S, inferInstance⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩
  have : IsProbabilityMeasure ν := hν_prob
  have hsymm_conj : Semiconj e.symm S T := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply])
  have hmap_symm : MeasurePreserving e.symm ν (ν.map e.symm) := ⟨e.symm.measurable, rfl⟩
  have hpre_T : MeasurePreserving T (ν.map e.symm) (ν.map e.symm) :=
    hmap_symm.of_semiconj hν_mp hsymm_conj hT.measurePreserving_uniqueErgodicMeasure.measurable
  have heq : ν.map e.symm = hT.uniqueErgodicMeasure :=
    hT.eq_uniqueErgodicMeasure hpre_T inferInstance
  calc
    ν = (ν.map e.symm).map e := by rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ = hT.uniqueErgodicMeasure.map e := by rw [heq]

end MeasurableConjugacy

end MeasureTheory

namespace Homeomorph

section TopologicalConjugacy

private lemma isMinimalSubset_univ_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → X} {S : Y → Y} (h : X ≃ₜ Y) (hconj : Semiconj h T S)
    (hmin : Dynamics.IsMinimalSubset T (_root_.Set.univ : Set X)) :
    Dynamics.IsMinimalSubset S (_root_.Set.univ : Set Y) := by
  rw [Dynamics.isMinimalSubset_iff]
  refine ⟨(hmin.nonempty.image h).mono (subset_univ _), isClosed_univ,
    mapsTo_univ S (_root_.Set.univ : Set Y), fun K _ hKne hKcl hKinv ↦ ?_⟩
  have hpre_ne : (h ⁻¹' K).Nonempty := hKne.preimage h.surjective
  have hpre_cl : IsClosed (h ⁻¹' K) := hKcl.preimage h.continuous
  have hpre_inv : _root_.Set.MapsTo T (h ⁻¹' K) (h ⁻¹' K) := fun x hx ↦ by
    change h (T x) ∈ K; rw [hconj x]; exact hKinv hx
  have hpre_eq : h ⁻¹' K = _root_.Set.univ :=
    hmin.eq_of_subset (subset_univ _) hpre_ne hpre_cl hpre_inv
  simpa [h.surjective.image_preimage] using congr_arg (h '' ·) hpre_eq

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Topological conjugacy invariance of unique ergodicity: if a homeomorphism `h : X ≃ₜ Y`
conjugates `T : X → X` to `S : Y → Y`, then `T` is uniquely ergodic if and only if `S` is uniquely
ergodic. -/
theorem isUniquelyErgodic_iff_of_semiconj {T : X → X} {S : Y → Y} (h : X ≃ₜ Y)
    (hconj : Semiconj h T S) :
    MeasureTheory.IsUniquelyErgodic T ↔ MeasureTheory.IsUniquelyErgodic S := by
  have hsymm : Semiconj h.symm S T := fun y ↦
    h.injective (by rw [h.apply_symm_apply, hconj (h.symm y), h.apply_symm_apply])
  exact ⟨MeasureTheory.isUniquelyErgodic_of_measurableEquiv_semiconj h.toMeasurableEquiv hconj,
    MeasureTheory.isUniquelyErgodic_of_measurableEquiv_semiconj h.symm.toMeasurableEquiv hsymm⟩

/-- Under a homeomorphism `h : X ≃ₜ Y` conjugating `T` to `S`, the pushforward of the unique
invariant probability measure of `T` equals the unique invariant probability measure of `S`. -/
theorem map_uniqueErgodicMeasure_of_semiconj {T : X → X} {S : Y → Y} (h : X ≃ₜ Y)
    (hconj : Semiconj h T S) (hT : MeasureTheory.IsUniquelyErgodic T) :
    hT.uniqueErgodicMeasure.map h =
      ((h.isUniquelyErgodic_iff_of_semiconj hconj).mp hT).uniqueErgodicMeasure := by
  let hS := (h.isUniquelyErgodic_iff_of_semiconj hconj).mp hT
  have : MeasureTheory.IsProbabilityMeasure hT.uniqueErgodicMeasure :=
    hT.isProbabilityMeasure_uniqueErgodicMeasure
  have hmap_mp : MeasureTheory.MeasurePreserving h hT.uniqueErgodicMeasure
      (hT.uniqueErgodicMeasure.map h) := ⟨h.continuous.measurable, rfl⟩
  have hS_mp : MeasureTheory.MeasurePreserving S (hT.uniqueErgodicMeasure.map h)
      (hT.uniqueErgodicMeasure.map h) :=
    hmap_mp.of_semiconj hT.measurePreserving_uniqueErgodicMeasure hconj
      hS.measurePreserving_uniqueErgodicMeasure.measurable
  exact hS.eq_uniqueErgodicMeasure hS_mp inferInstance

/-- Topological conjugacy invariance of strict ergodicity: if a homeomorphism `h : X ≃ₜ Y`
conjugates `T : X → X` to `S : Y → Y`, then `T` is strictly ergodic if and only if `S` is strictly
ergodic. -/
theorem isStrictlyErgodic_iff_of_semiconj {T : X → X} {S : Y → Y} (h : X ≃ₜ Y)
    (hconj : Semiconj h T S) :
    MeasureTheory.IsStrictlyErgodic T ↔ MeasureTheory.IsStrictlyErgodic S := by
  have hsymm : Semiconj h.symm S T := fun y ↦
    h.injective (by rw [h.apply_symm_apply, hconj (h.symm y), h.apply_symm_apply])
  have hcont : Continuous T ↔ Continuous S := by
    refine ⟨fun hT ↦ ?_, fun hS ↦ ?_⟩
    · have heq : S = h ∘ T ∘ h.symm := funext fun y ↦ by
        simpa [Function.comp_apply, h.apply_symm_apply] using (hconj (h.symm y)).symm
      exact heq ▸ h.continuous.comp (hT.comp h.symm.continuous)
    · have heq : T = h.symm ∘ S ∘ h := funext fun x ↦ by
        simpa [Function.comp_apply, h.symm_apply_apply] using (hsymm (h x)).symm
      exact heq ▸ h.symm.continuous.comp (hS.comp h.continuous)
  have hmin : Dynamics.IsMinimalSubset T (_root_.Set.univ : Set X) ↔
      Dynamics.IsMinimalSubset S (_root_.Set.univ : Set Y) :=
    ⟨isMinimalSubset_univ_of_semiconj h hconj, isMinimalSubset_univ_of_semiconj h.symm hsymm⟩
  rw [MeasureTheory.isStrictlyErgodic_iff, MeasureTheory.isStrictlyErgodic_iff, hcont, hmin,
    h.isUniquelyErgodic_iff_of_semiconj hconj]

end TopologicalConjugacy

end Homeomorph

namespace MeasureTheory

private lemma forall_tendsto_birkhoffAverage_iff_integral_eq
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    (∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x) atTop (𝓝 c)) ↔
      ∀ μ : Measure X, MeasurePreserving τ μ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c :=
  (tendstoUniformly_birkhoffAverage_tfae τ f c).out 2 3

section FactorDescent

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Factor descent of unique ergodicity**: if `X` is compact Hausdorff, `Y` is compact
metrizable, `T : X → X` and `S : Y → Y` are continuous, and `π : X → Y` is a continuous surjective
factor map (`π ∘ T = S ∘ π`), then unique ergodicity of `T` implies unique ergodicity of `S`. -/
theorem IsUniquelyErgodic.of_surjective_semiconj {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : Semiconj π T S) (h : IsUniquelyErgodic T) : IsUniquelyErgodic S := by
  have : Nonempty X := h.nonempty
  have : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have : IsProbabilityMeasure h.uniqueErgodicMeasure := h.isProbabilityMeasure_uniqueErgodicMeasure
  let ν₀ : Measure Y := h.uniqueErgodicMeasure.map π
  have hπ_mp : MeasurePreserving π h.uniqueErgodicMeasure ν₀ := ⟨hπ.measurable, rfl⟩
  have hν₀_mp : MeasurePreserving S ν₀ ν₀ :=
    hπ_mp.of_semiconj h.measurePreserving_uniqueErgodicMeasure hconj hS.measurable
  have hν₀_prob : IsProbabilityMeasure ν₀ := inferInstance
  refine ⟨ν₀, ⟨hν₀_mp, hν₀_prob⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩
  have : IsProbabilityMeasure ν := hν_prob
  refine eq_of_regular_forall_integral_continuousMap_eq fun g ↦ ?_
  let f : C(X, ℝ) := g.comp ⟨π, hπ⟩
  let c : ℝ := ∫ x, f x ∂h.uniqueErgodicMeasure
  have hconst_X : ∀ μ : Measure X, MeasurePreserving (⟨T, hT⟩ : C(X, X)) μ μ →
      IsProbabilityMeasure μ → ∫ x, f x ∂μ = c := fun μ hμ_mp hμ_prob ↦ by
    rw [h.eq_uniqueErgodicMeasure hμ_mp hμ_prob]
  have hpt_X : ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c) :=
    (forall_tendsto_birkhoffAverage_iff_integral_eq
      ⟨T, hT⟩ f c).mpr hconst_X
  have hpt_Y : ∀ y : Y, Tendsto (fun n ↦ birkhoffAverage ℝ S g n y) atTop (𝓝 c) := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    refine (hpt_X x).congr fun n ↦ ?_
    simp only [birkhoffAverage, birkhoffSum, f, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hconj.iterate_right k x])
  have hint_ν : ∫ y, g y ∂ν = c :=
    (forall_tendsto_birkhoffAverage_iff_integral_eq
      ⟨S, hS⟩ g c).mp hpt_Y ν hν_mp hν_prob
  have hint_ν₀ : ∫ y, g y ∂ν₀ = c :=
    (forall_tendsto_birkhoffAverage_iff_integral_eq
      ⟨S, hS⟩ g c).mp hpt_Y ν₀ hν₀_mp hν₀_prob
  exact hint_ν.trans hint_ν₀.symm

/-- Along a continuous surjective factor map `π : X → Y` from a compact Hausdorff space `X` onto a
compact metrizable space `Y`, the unique invariant probability measure of `S` equals the
pushforward `h.uniqueErgodicMeasure.map π`. -/
theorem IsUniquelyErgodic.map_uniqueErgodicMeasure_of_surjective_semiconj {T : X → X} {S : Y → Y}
    {π : X → Y} (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π)
    (hsurj : Surjective π) (hconj : Semiconj π T S) (h : IsUniquelyErgodic T) :
    h.uniqueErgodicMeasure.map π =
      (h.of_surjective_semiconj hT hS hπ hsurj hconj).uniqueErgodicMeasure := by
  have : IsProbabilityMeasure h.uniqueErgodicMeasure := h.isProbabilityMeasure_uniqueErgodicMeasure
  have hπ_mp : MeasurePreserving π h.uniqueErgodicMeasure (h.uniqueErgodicMeasure.map π) :=
    ⟨hπ.measurable, rfl⟩
  exact (h.of_surjective_semiconj hT hS hπ hsurj hconj).eq_uniqueErgodicMeasure
    (hπ_mp.of_semiconj h.measurePreserving_uniqueErgodicMeasure hconj hS.measurable) inferInstance

end FactorDescent

/-- For any continuous map `T : X → X` on a Borel topological space, the support of the unique
invariant probability measure is forward invariant under `T`. -/
theorem IsUniquelyErgodic.mapsTo_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (hT : Continuous T) (h : IsUniquelyErgodic T) :
    Set.MapsTo T h.uniqueErgodicMeasure.support h.uniqueErgodicMeasure.support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx ⊢
  intro V hxV hVo
  rw [← h.measurePreserving_uniqueErgodicMeasure.measure_preimage
    hVo.measurableSet.nullMeasurableSet]
  exact hx (T ⁻¹' V) hxV (hVo.preimage hT)

section SupportMinimality

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : X → X}

private lemma support_subset_of_isMinimalSubset_aux (hT : Continuous T) (h : IsUniquelyErgodic T)
    {M : Set X} (hM : Dynamics.IsMinimalSubset T M) :
    h.uniqueErgodicMeasure.support ⊆ M := by
  obtain ⟨ν, hνmp, _, hνprob, hνsupp⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      hM.isClosed.isCompact hM.nonempty hT.continuousOn hM.mapsTo hT.measurable
  rwa [h.eq_uniqueErgodicMeasure hνmp hνprob] at hνsupp

/-- On a compact metrizable Borel space `X`, the support of the unique invariant probability
measure of a continuous uniquely ergodic map `T : X → X` is a minimal closed `T`-forward-invariant
subset. -/
theorem IsUniquelyErgodic.isMinimalSubset_support (hT : Continuous T) (h : IsUniquelyErgodic T) :
    Dynamics.IsMinimalSubset T h.uniqueErgodicMeasure.support := by
  have : IsProbabilityMeasure h.uniqueErgodicMeasure := h.isProbabilityMeasure_uniqueErgodicMeasure
  have hne : h.uniqueErgodicMeasure.support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero h.uniqueErgodicMeasure)
  have hcl : IsClosed h.uniqueErgodicMeasure.support := Measure.isClosed_support
  obtain ⟨M₀, hM₀sub, hM₀min⟩ := Dynamics.exists_isMinimalSubset_of_isCompact_isClosed
    hcl.isCompact hcl hne (h.mapsTo_support hT)
  have heq : h.uniqueErgodicMeasure.support = M₀ :=
    Subset.antisymm (support_subset_of_isMinimalSubset_aux hT h hM₀min) hM₀sub
  exact heq ▸ hM₀min

/-- On a compact metrizable Borel space `X`, `h.uniqueErgodicMeasure.support` is the unique minimal
closed `T`-forward-invariant subset: every minimal subset `M` coincides with
`h.uniqueErgodicMeasure.support`. -/
theorem IsUniquelyErgodic.eq_support_of_isMinimalSubset (hT : Continuous T)
    (h : IsUniquelyErgodic T) {M : Set X} (hM : Dynamics.IsMinimalSubset T M) :
    M = h.uniqueErgodicMeasure.support := by
  have hsub : h.uniqueErgodicMeasure.support ⊆ M := support_subset_of_isMinimalSubset_aux hT h hM
  have hsupp_min := h.isMinimalSubset_support hT
  exact (hM.eq_of_subset hsub hsupp_min.nonempty hsupp_min.isClosed hsupp_min.mapsTo).symm

/-- On a compact metrizable Borel space `X`, a continuous map `T : X → X` is strictly ergodic if
and only if `T` is uniquely ergodic and its unique invariant probability measure has full support
`Set.univ`. -/
theorem isStrictlyErgodic_iff_isUniquelyErgodic_and_support_eq_univ (hT : Continuous T) :
    IsStrictlyErgodic T ↔
      ∃ h : IsUniquelyErgodic T, h.uniqueErgodicMeasure.support = Set.univ := by
  refine ⟨fun hse ↦ ⟨hse.isUniquelyErgodic,
      (hse.isUniquelyErgodic.eq_support_of_isMinimalSubset hT hse.isMinimalSubset_univ).symm⟩, ?_⟩
  rintro ⟨hue, hsupp⟩
  exact ⟨hT, hsupp ▸ hue.isMinimalSubset_support hT, hue⟩

/-- On a compact metrizable Borel space `X`, a continuous map `T : X → X` is strictly ergodic if
and only if `T` is uniquely ergodic and its unique invariant probability measure assigns strictly
positive measure to every nonempty open set (`Measure.IsOpenPosMeasure`). -/
theorem isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure (hT : Continuous T) :
    IsStrictlyErgodic T ↔
      ∃ h : IsUniquelyErgodic T, h.uniqueErgodicMeasure.IsOpenPosMeasure := by
  rw [isStrictlyErgodic_iff_isUniquelyErgodic_and_support_eq_univ hT]
  refine exists_congr fun hue ↦ ⟨fun hsupp ↦ ⟨fun U hUo hUne ↦ ?_⟩, fun hpos ↦ ?_⟩
  · rcases hUne with ⟨x, hxU⟩
    have hx : x ∈ hue.uniqueErgodicMeasure.support := hsupp.symm ▸ mem_univ x
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hx
    exact (hx U hxU hUo).ne'
  · exact @Measure.support_eq_univ X _ _ hue.uniqueErgodicMeasure hpos

end SupportMinimality

/-! ### Furstenberg–Oxtoby characterizations of unique ergodicity -/

section LimitIdentification

/-- If a continuous map `T : X → X` on a nonempty compact Hausdorff Borel space is uniquely
ergodic, then for every `f : C(X, ℝ)` the Birkhoff averages `birkhoffAverage ℝ T f n` converge
uniformly on `X` to `∫ x, f x ∂h.uniqueErgodicMeasure`. -/
theorem IsUniquelyErgodic.tendstoUniformly_birkhoffAverage_integral
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {T : X → X} (hT : Continuous T) (h : IsUniquelyErgodic T)
    (f : C(X, ℝ)) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x)
      (fun _ ↦ ∫ x, f x ∂h.uniqueErgodicMeasure) atTop := by
  refine (tendstoUniformly_birkhoffAverage_iff_forall_measurePreserving_integral_eq
    ⟨T, hT⟩ f (∫ x, f x ∂h.uniqueErgodicMeasure)).mpr fun μ hμ_mp hμ_prob ↦ ?_
  rw [h.eq_uniqueErgodicMeasure hμ_mp hμ_prob]

private lemma integral_eq_of_dense_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {D : Set C(X, ℝ)} (hD : Dense D)
    (h : ∀ g ∈ D, ∫ x, g x ∂μ = ∫ x, g x ∂ν) (f : C(X, ℝ)) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨g, hgD, hfg⟩ := Metric.mem_closure_iff.mp (hD f) (ε / 2) (half_pos hε)
  have hbound : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
      |∫ x, f x ∂ρ - ∫ x, g x ∂ρ| ≤ ‖f - g‖ := fun ρ _ ↦ by
    rw [← integral_sub (integrable_continuousMap f) (integrable_continuousMap g),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ x, ‖(f - g) x‖ ∂ρ ≤ ∫ _, ‖f - g‖ ∂ρ :=
        integral_mono (integrable_continuousMap _).norm (integrable_const _) fun x ↦
          (f - g).norm_coe_le_norm x
      _ = ‖f - g‖ := by simp
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hfg
  linarith [hbound μ, hbound ν, abs_sub_le (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, f x ∂ν),
    show |∫ x, g x ∂μ - ∫ x, f x ∂ν| = |∫ x, f x ∂ν - ∫ x, g x ∂ν| by rw [h g hgD, abs_sub_comm]]

end LimitIdentification

section FurstenbergOxtoby

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] [Nonempty X] {T : X → X}

/-- **Furstenberg–Oxtoby four-way characterization of unique ergodicity**: for a continuous map
`T : X → X` on a nonempty compact metrizable Borel space `X`, the following four assertions are
equivalent:
1. `T` is uniquely ergodic;
2. for every `f : C(X, ℝ)`, there exists `c : ℝ` such that `birkhoffAverage ℝ T f n` converges
   uniformly on `X` to `c` as `n → ∞`;
3. for every `f : C(X, ℝ)`, there exists `c : ℝ` such that `birkhoffAverage ℝ T f n x → c` as
   `n → ∞` for every `x : X`;
4. there exists a supremum-norm dense subset `D ⊆ C(X, ℝ)` such that for every `g ∈ D`, there
   exists `c : ℝ` with `birkhoffAverage ℝ T g n x → c` as `n → ∞` for every `x : X`. -/
theorem isUniquelyErgodic_furstenberg_oxtoby_tfae (hT : Continuous T) :
    List.TFAE
      [IsUniquelyErgodic T,
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) (fun _ ↦ c) atTop,
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c),
        ∃ D : Set C(X, ℝ), Dense D ∧ ∀ g ∈ D, ∃ c : ℝ,
          ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 c)] := by
  tfae_have 1 → 2 := fun h f ↦ ⟨∫ x, f x ∂h.uniqueErgodicMeasure,
    h.tendstoUniformly_birkhoffAverage_integral hT f⟩
  tfae_have 2 → 3 := fun h f ↦ let ⟨c, hc⟩ := h f; ⟨c, fun x ↦ hc.tendsto_at x⟩
  tfae_have 3 → 4 := fun h ↦ ⟨Set.univ, dense_univ, fun g _ ↦ h g⟩
  tfae_have 4 → 1 := by
    rintro ⟨D, hD, hpt⟩
    obtain ⟨μ₀, hμ₀_mp, _, hμ₀_prob⟩ := exists_measurePreserving_probabilityMeasure hT
    have : IsProbabilityMeasure μ₀ := hμ₀_prob
    refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, ?_⟩
    rintro μ ⟨hμ_mp, hμ_prob⟩
    have : IsProbabilityMeasure μ := hμ_prob
    refine eq_of_regular_forall_integral_continuousMap_eq
      (integral_eq_of_dense_continuousMap hD fun g hgD ↦ ?_)
    rcases hpt g hgD with ⟨c, hc⟩
    have h1 : ∫ x, g x ∂μ = c :=
      (forall_tendsto_birkhoffAverage_iff_integral_eq
        ⟨T, hT⟩ g c).mp hc μ hμ_mp hμ_prob
    have h2 : ∫ x, g x ∂μ₀ = c :=
      (forall_tendsto_birkhoffAverage_iff_integral_eq
        ⟨T, hT⟩ g c).mp hc μ₀ hμ₀_mp hμ₀_prob
    exact h1.trans h2.symm
  tfae_finish

/-- Unique ergodicity on a nonempty compact metrizable Borel space is equivalent to uniform
convergence of Birkhoff averages to constants for every `f : C(X, ℝ)`. -/
theorem isUniquelyErgodic_iff_forall_tendstoUniformly_birkhoffAverage (hT : Continuous T) :
    IsUniquelyErgodic T ↔
      ∀ f : C(X, ℝ), ∃ c : ℝ,
        TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) (fun _ ↦ c) atTop :=
  (isUniquelyErgodic_furstenberg_oxtoby_tfae hT).out 1 2

/-- Unique ergodicity on a nonempty compact metrizable Borel space is equivalent to pointwise
convergence of Birkhoff averages to a constant everywhere on `X` for every `f : C(X, ℝ)`. -/
theorem isUniquelyErgodic_iff_forall_tendsto_birkhoffAverage (hT : Continuous T) :
    IsUniquelyErgodic T ↔
      ∀ f : C(X, ℝ), ∃ c : ℝ,
        ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c) :=
  (isUniquelyErgodic_furstenberg_oxtoby_tfae hT).out 1 3

/-- Unique ergodicity on a nonempty compact metrizable Borel space is equivalent to pointwise
convergence of Birkhoff averages to constants for every observable in a dense subset of
`C(X, ℝ)`. -/
theorem isUniquelyErgodic_iff_exists_dense_tendsto_birkhoffAverage (hT : Continuous T) :
    IsUniquelyErgodic T ↔
      ∃ D : Set C(X, ℝ), Dense D ∧ ∀ g ∈ D, ∃ c : ℝ,
        ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 c) :=
  (isUniquelyErgodic_furstenberg_oxtoby_tfae hT).out 1 4

/-- **Furstenberg–Oxtoby dense-orbit criterion**: if a continuous map `T : X → X` on a nonempty
compact metrizable Borel space admits a dense forward orbit `{T^[n] x₀ | n : ℕ}`, then `T` is
uniquely ergodic if and only if for every `f : C(X, ℝ)` the Birkhoff averages converge pointwise on
`X` to some continuous function `g : C(X, ℝ)`. -/
theorem isUniquelyErgodic_iff_exists_continuous_tendsto_of_dense_orbit (hT : Continuous T)
    (hdense : ∃ x₀ : X, Dense (Set.range fun n : ℕ ↦ T^[n] x₀)) :
    IsUniquelyErgodic T ↔
      ∀ f : C(X, ℝ), ∃ g : C(X, ℝ),
        ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (g x)) := by
  rw [isUniquelyErgodic_iff_forall_tendsto_birkhoffAverage hT]
  refine ⟨fun h f ↦ let ⟨c, hc⟩ := h f; ⟨ContinuousMap.const X c, hc⟩, fun h f ↦ ?_⟩
  rcases hdense with ⟨x₀, hx₀⟩
  rcases h f with ⟨g, hg⟩
  have hinv : ∀ x : X, g (T x) = g x := fun x ↦ by
    have hbdd : Bornology.IsBounded (Set.range (f : X → ℝ)) :=
      (isCompact_range f.continuous).isBounded
    have hdiff := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbdd T x
    have hTx := (hdiff.add (hg x)).congr fun _ ↦ sub_add_cancel _ _
    rw [zero_add] at hTx
    exact tendsto_nhds_unique (hg (T x)) hTx
  have horb : ∀ n : ℕ, g (T^[n] x₀) = g x₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hd : DenseRange (fun n : ℕ ↦ T^[n] x₀) := hx₀
  have hconst : (g : X → ℝ) = fun _ ↦ g x₀ :=
    hd.equalizer g.continuous continuous_const (funext horb)
  exact ⟨g x₀, fun x ↦ congr_fun hconst x ▸ hg x⟩

end FurstenbergOxtoby

section MinimalFurstenbergOxtoby

/-- **Furstenberg–Oxtoby criterion for minimal systems**: if `T : X → X` is continuous and minimal
on a compact metrizable Borel space `X` (`Dynamics.IsMinimalSubset T Set.univ`), then `T` is
uniquely ergodic if and only if for every `f : C(X, ℝ)` the Birkhoff averages converge pointwise on
`X` to some continuous function `g : C(X, ℝ)`. -/
theorem isUniquelyErgodic_iff_exists_continuous_tendsto_of_minimal
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hmin : Dynamics.IsMinimalSubset T (Set.univ : Set X)) :
    IsUniquelyErgodic T ↔
      ∀ f : C(X, ℝ), ∃ g : C(X, ℝ),
        ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (g x)) := by
  obtain ⟨hne, horb⟩ := (Dynamics.isMinimalSubset_univ_iff hT).mp hmin
  exact isUniquelyErgodic_iff_exists_continuous_tendsto_of_dense_orbit hT
    ⟨hne.some, horb hne.some⟩

end MinimalFurstenbergOxtoby

end MeasureTheory

/-! ### Irrational circle rotations and Kronecker–Weyl uniform equidistribution -/

namespace AddCircle

section KroneckerWeyl

variable {p : ℝ} [hp : Fact (0 < p)] {a : AddCircle p}

/-- Ergodicity of left rotation `(a + ·)` on `AddCircle p` with respect to the normalized Haar
probability measure `AddCircle.haarAddCircle` holds if and only if `a` has infinite additive order
(`addOrderOf a = 0`). -/
theorem ergodic_add_left_haarAddCircle :
    Ergodic (a + ·) (@haarAddCircle p _) ↔ addOrderOf a = 0 := by
  rw [← ergodic_add_left]
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp.out]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [volume_eq_smul_haarAddCircle]
    exact h.smul_measure (ENNReal.ofReal p)
  · have h2 := h.smul_measure (ENNReal.ofReal p)⁻¹
    rwa [volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel hp0 ENNReal.ofReal_ne_top, one_smul] at h2

private lemma eq_haarAddCircle_of_measurePreserving_of_addOrderOf_eq_zero
    (ha : addOrderOf a = 0) {μ : MeasureTheory.Measure (AddCircle p)}
    (hmp : MeasureTheory.MeasurePreserving (a + ·) μ μ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    μ = @haarAddCircle p _ := by
  have hd : DenseRange (· • a : ℤ → AddCircle p) := denseRange_zsmul_iff.mpr ha
  have hmp_neg : MeasureTheory.MeasurePreserving (-a + ·) μ μ :=
    hmp.symm (Homeomorph.addLeft a).toMeasurableEquiv
  have hmp_zsmul : ∀ k : ℤ, MeasureTheory.MeasurePreserving (k • a + ·) μ μ := fun k ↦ by
    induction k with
    | zero => convert MeasureTheory.MeasurePreserving.id μ; simp
    | succ n ih =>
      have hcomp : (((n : ℤ) + 1) • a + ·) = (a + ·) ∘ ((n : ℤ) • a + ·) := by
        ext x; simp [add_smul, add_assoc, add_comm a]
      exact hcomp ▸ hmp.comp ih
    | pred n ih =>
      have hcomp : ((-(n : ℤ) - 1) • a + ·) = (-a + ·) ∘ (-(n : ℤ) • a + ·) := by
        ext x; simp [sub_eq_add_neg, add_smul, add_assoc, add_comm (-a)]
      exact hcomp ▸ hmp_neg.comp ih
  have hcont_int : ∀ f : C(AddCircle p, ℝ),
      Continuous (fun y : AddCircle p ↦ ∫ x, f (y + x) ∂μ) := fun f ↦ by
    have hcont2 : Continuous (fun q : AddCircle p × AddCircle p ↦ f (q.1 + q.2)) :=
      f.continuous.comp continuous_add
    have hc := continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
      (s := Set.univ) (μ := μ) (f := fun y x ↦ f (y + x))
      hcont2.continuousOn (fun _ _ _ hx ↦ False.elim (hx trivial))
    rwa [continuousOn_univ] at hc
  have hint_eq : ∀ (y : AddCircle p) (f : C(AddCircle p, ℝ)),
      ∫ x, f (y + x) ∂μ = ∫ x, f x ∂μ := fun y f ↦ by
    have hfun : (fun z : AddCircle p ↦ ∫ x, f (z + x) ∂μ) = fun _ ↦ ∫ x, f x ∂μ :=
      hd.equalizer (hcont_int f) continuous_const <| funext fun k ↦ by
        calc
          ∫ x, f (k • a + x) ∂μ = ∫ x, f x ∂(μ.map (k • a + ·)) :=
            (MeasureTheory.integral_map (measurable_const_add _).aemeasurable
              f.continuous.aestronglyMeasurable).symm
          _ = ∫ x, f x ∂μ := by rw [(hmp_zsmul k).map_eq]
    exact congr_fun hfun y
  have hleft : μ.IsAddLeftInvariant := ⟨fun y ↦ by
    have : (μ.map (y + ·)).Regular := MeasureTheory.Measure.Regular.map (Homeomorph.addLeft y)
    refine MeasureTheory.eq_of_regular_forall_integral_continuousMap_eq fun f ↦ ?_
    rw [MeasureTheory.integral_map (measurable_const_add y).aemeasurable
      f.continuous.aestronglyMeasurable]
    exact hint_eq y f⟩
  let lam : MeasureTheory.Measure (AddCircle p) := @haarAddCircle p _
  have hsmul : μ = MeasureTheory.Measure.addHaarScalarFactor μ lam • lam :=
    MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ lam
  have h1 : (MeasureTheory.Measure.addHaarScalarFactor μ lam : ℝ≥0∞) = 1 := by
    have huniv := congr_arg (fun ν : MeasureTheory.Measure (AddCircle p) ↦ ν Set.univ) hsmul
    simpa [lam] using huniv.symm
  calc
    μ = (MeasureTheory.Measure.addHaarScalarFactor μ lam : ℝ≥0∞) • lam := by
      rwa [ENNReal.smul_def] at hsmul
    _ = lam := by rw [h1, one_smul]

/-- **Strict ergodicity of irrational circle rotations**: for a period `p > 0` and an element
`a : AddCircle p`, the following four assertions are equivalent:
1. `(a + ·)` is uniquely ergodic on `AddCircle p`;
2. `a` has infinite additive order (`addOrderOf a = 0`);
3. `(a + ·)` is ergodic with respect to `AddCircle.haarAddCircle`;
4. `(a + ·)` is strictly ergodic on `AddCircle p`. -/
theorem isUniquelyErgodic_add_left_tfae (a : AddCircle p) :
    List.TFAE
      [MeasureTheory.IsUniquelyErgodic (a + ·),
        addOrderOf a = 0,
        Ergodic (a + ·) (@haarAddCircle p _),
        MeasureTheory.IsStrictlyErgodic (a + ·)] := by
  tfae_have 1 → 3 := fun h ↦
    h.ergodic_of_measurePreserving (MeasureTheory.measurePreserving_add_left (@haarAddCircle p _) a)
  tfae_have 3 ↔ 2 := ergodic_add_left_haarAddCircle
  tfae_have 2 → 1 := fun ha ↦ by
    let lam : MeasureTheory.Measure (AddCircle p) := @haarAddCircle p _
    refine ⟨lam, ⟨MeasureTheory.measurePreserving_add_left lam a, inferInstance⟩, ?_⟩
    rintro μ ⟨hμ_mp, hμ_prob⟩
    have : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
    exact eq_haarAddCircle_of_measurePreserving_of_addOrderOf_eq_zero ha hμ_mp
  tfae_have 4 → 1 := MeasureTheory.IsStrictlyErgodic.isUniquelyErgodic
  tfae_have 1 → 4 := fun hue ↦ by
    rw [MeasureTheory.isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure
      (continuous_const_add a)]
    have heq : (@haarAddCircle p _) = hue.uniqueErgodicMeasure :=
      hue.eq_uniqueErgodicMeasure
        (MeasureTheory.measurePreserving_add_left (@haarAddCircle p _) a) inferInstance
    exact ⟨hue, heq ▸ inferInstance⟩
  tfae_finish

/-- Left rotation `(a + ·)` on `AddCircle p` (`p > 0`) is uniquely ergodic if and only if
`addOrderOf a = 0`. -/
theorem isUniquelyErgodic_add_left_iff :
    MeasureTheory.IsUniquelyErgodic (a + ·) ↔ addOrderOf a = 0 :=
  (isUniquelyErgodic_add_left_tfae a).out 1 2

/-- Left rotation `(a + ·)` on `AddCircle p` (`p > 0`) is strictly ergodic if and only if
`addOrderOf a = 0`. -/
theorem isStrictlyErgodic_add_left_iff :
    MeasureTheory.IsStrictlyErgodic (a + ·) ↔ addOrderOf a = 0 :=
  (isUniquelyErgodic_add_left_tfae a).out 4 2

/-- Left rotation `(a + ·)` on `AddCircle p` (`p > 0`) is strictly ergodic if and only if it is
uniquely ergodic. -/
theorem isStrictlyErgodic_add_left_iff_isUniquelyErgodic :
    MeasureTheory.IsStrictlyErgodic (a + ·) ↔ MeasureTheory.IsUniquelyErgodic (a + ·) :=
  (isUniquelyErgodic_add_left_tfae a).out 4 1

/-- When `a : AddCircle p` has infinite additive order (equivalently,
`h : IsUniquelyErgodic (a + ·)`), the unique `(a + ·)`-invariant Borel probability measure on
`AddCircle p` is the normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem uniqueErgodicMeasure_add_left (h : MeasureTheory.IsUniquelyErgodic (a + ·)) :
    h.uniqueErgodicMeasure = @haarAddCircle p _ :=
  (h.eq_uniqueErgodicMeasure
    (MeasureTheory.measurePreserving_add_left (@haarAddCircle p _) a) inferInstance).symm

/-- **Kronecker–Weyl uniform equidistribution** (`birkhoffAverage` form): if `a : AddCircle p`
(`p > 0`) has infinite additive order, then for every `f : C(AddCircle p, ℝ)` the Birkhoff averages
`birkhoffAverage ℝ (a + ·) f n` converge uniformly on `AddCircle p` to
`∫ x, f x ∂AddCircle.haarAddCircle`. -/
theorem tendstoUniformly_birkhoffAverage_add_left (ha : addOrderOf a = 0)
    (f : C(AddCircle p, ℝ)) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ (a + ·) f n x)
      (fun _ ↦ ∫ x, f x ∂(@haarAddCircle p _)) atTop := by
  have hue : MeasureTheory.IsUniquelyErgodic (a + ·) := isUniquelyErgodic_add_left_iff.mpr ha
  simpa [uniqueErgodicMeasure_add_left hue] using
    hue.tendstoUniformly_birkhoffAverage_integral (continuous_const_add a) f

/-- **Kronecker–Weyl uniform equidistribution** (explicit Cesàro sum form): if `a : AddCircle p`
(`p > 0`) has infinite additive order, then for every `f : C(AddCircle p, ℝ)` the Cesàro sums
`(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x + k • a)` converge uniformly in `x : AddCircle p` as
`n → ∞` to `∫ x, f x ∂AddCircle.haarAddCircle`. -/
theorem tendstoUniformly_cesaro_add_left (ha : addOrderOf a = 0) (f : C(AddCircle p, ℝ)) :
    TendstoUniformly (fun (n : ℕ) (x : AddCircle p) ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x + k • a))
      (fun _ ↦ ∫ x, f x ∂(@haarAddCircle p _)) atTop := by
  have heq : (fun (n : ℕ) (x : AddCircle p) ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x + k • a)) =
      fun n x ↦ birkhoffAverage ℝ (a + ·) f n x := by
    ext n x
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hit : ∀ m : ℕ, ((a + ·)^[m] x) = x + m • a := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_comm a, add_assoc]
    exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hit k])
  exact heq ▸ tendstoUniformly_birkhoffAverage_add_left ha f

end KroneckerWeyl

end AddCircle

namespace MeasureTheory

/-! ### Domain-authentic `[Nontrivial]` separation witnesses -/

section Witnesses

private lemma nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

private lemma isStrictlyErgodic_irrational_rotation_unit :
    IsStrictlyErgodic ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·) := by
  rw [AddCircle.isStrictlyErgodic_add_left_iff, ← AddCircle.denseRange_zsmul_iff,
    AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- There exists a `[Nontrivial]` topological Borel space and a transformation that is strictly
ergodic (realized by an irrational rotation on `AddCircle (1 : ℝ)`). -/
theorem exists_nontrivial_isStrictlyErgodic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : Nontrivial X) (T : X → X), IsStrictlyErgodic T :=
  ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance, nontrivial_addCircle_one,
    ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·), isStrictlyErgodic_irrational_rotation_unit⟩

/-- There exists a `[Nontrivial]` measurable space and a transformation that is uniquely ergodic
(realized by an irrational rotation on `AddCircle (1 : ℝ)`). -/
theorem exists_nontrivial_isUniquelyErgodic :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (T : X → X), IsUniquelyErgodic T :=
  ⟨AddCircle (1 : ℝ), inferInstance, nontrivial_addCircle_one,
    ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·),
    isStrictlyErgodic_irrational_rotation_unit.isUniquelyErgodic⟩

/-- There exists a `[Nontrivial]` compact metrizable Borel space and a continuous map that is not
uniquely ergodic (realized by the identity rotation `(0 + ·)` on `AddCircle (1 : ℝ)`). -/
theorem exists_nontrivial_not_isUniquelyErgodic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : Nontrivial X) (T : X → X), Continuous T ∧ ¬ IsUniquelyErgodic T := by
  refine ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance,
    nontrivial_addCircle_one, ((0 : AddCircle (1 : ℝ)) + ·), continuous_const_add 0, ?_⟩
  rw [AddCircle.isUniquelyErgodic_add_left_iff]
  simp

/-- There exists a `[Nontrivial]` topological Borel space and a uniquely ergodic continuous map
that is not strictly ergodic (realized by the constant map `fun _ : Bool ↦ true`, whose unique
invariant probability measure `Measure.dirac true` has proper support `{true}`). -/
theorem exists_nontrivial_not_isStrictlyErgodic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : Nontrivial X) (T : X → X),
      Continuous T ∧ IsUniquelyErgodic T ∧ ¬ IsStrictlyErgodic T := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ true,
    continuous_const, ?_, ?_⟩
  · refine ⟨Measure.dirac true, ⟨⟨measurable_const, by simp⟩, inferInstance⟩, ?_⟩
    rintro μ ⟨hμ_mp, hμ_prob⟩
    have : IsProbabilityMeasure μ := hμ_prob
    ext s hs
    rw [← hμ_mp.map_eq, Measure.map_apply measurable_const hs, Measure.dirac_apply' true hs]
    by_cases htrue : true ∈ s
    · have hpre : (fun _ : Bool ↦ true) ⁻¹' s = Set.univ := eq_univ_of_forall fun _ ↦ htrue
      rw [hpre, Set.indicator_of_mem htrue, Pi.one_apply, measure_univ]
    · have hpre : (fun _ : Bool ↦ true) ⁻¹' s = ∅ := eq_empty_of_forall_notMem fun _ ↦ htrue
      rw [hpre, Set.indicator_of_notMem htrue, measure_empty]
  · rw [isStrictlyErgodic_iff_forall_isClosed]
    rintro ⟨_, ⟨_, hmin⟩, _⟩
    have hsingleton : ({true} : Set Bool) = Set.univ :=
      hmin {true} (isClosed_discrete {true}) ⟨true, rfl⟩ (fun _ _ ↦ rfl)
    have hfalse : false ∈ ({true} : Set Bool) := hsingleton.symm ▸ mem_univ false
    simp at hfalse

end Witnesses

end MeasureTheory

end
