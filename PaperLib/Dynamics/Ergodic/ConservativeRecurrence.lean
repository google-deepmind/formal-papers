/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Conservative Recurrence, Dense Orbits, and Unit-Circle Lebesgue Density

This module develops four reusable foundational components of infinite and non-singular ergodic
theory together with Lebesgue density on the unit circle:

1. **Nonsingular transformations (`MeasureTheory.IsNonsingular`)**: measurable self-maps
   preserving null sets in both directions ($\mu(T^{-1}(A)) = 0 \iff \mu(A) = 0$), with
   quasi-measure-preserving bridges, almost-everywhere transfer, composition/iteration closure,
   and almost-everywhere orbit invariance on full-measure sets.
2. **Aaronson's dense-orbit / frequent-visit characterization**: for any quasi-measure-preserving
   (in particular, nonsingular) map `T`, `Conservative T μ ∧ QuasiErgodic T μ` holds if and only
   if every measurable set of positive measure is visited infinitely often by $\mu$-almost every
   orbit; the measure-preserving specialization uses `Ergodic T μ`, and on a second-countable
   space with `IsOpenPosMeasure`, almost every orbit is topologically dense.
3. **Iterate invariance of conservativity and ergodicity**: for every $k \ge 1$, `T^[k]` is
   conservative if and only if `T` is conservative, and quasi-ergodicity (resp. ergodicity) of
   `T^[k]` implies quasi-ergodicity (resp. ergodicity) of `T` (under `QuasiMeasurePreserving` /
   `MeasurePreserving`), while the converse fails as witnessed by `x ↦ x + 1` on
   $(\mathbb{Z}, \mu_{\mathrm{cnt}})$.
4. **Lebesgue density points on the unit circle (`Complex.IsUnitCircleDensityPoint`)**: built on
   `Complex.unitCircleMeasure` and `Complex.unitCircleSet`, proving positivity and finiteness of
   circle-ball measures, vanishing of singletons, almost-everywhere density of measurable sets via
   the Euclidean Lebesgue differentiation theorem, positive local intersection measure at density
   points, and absence of isolated points in subsets consisting of density points.

## Main declarations

- `MeasureTheory.IsNonsingular`, `MeasureTheory.isNonsingular_def`,
  `MeasureTheory.isNonsingular_iff`, `MeasureTheory.IsNonsingular.quasiMeasurePreserving`,
  `MeasureTheory.IsNonsingular.measure_preimage_eq_zero_iff`,
  `MeasureTheory.IsNonsingular.ae_iff_preimage`, `MeasureTheory.IsNonsingular.comp`,
  `MeasureTheory.IsNonsingular.iterate`, `MeasureTheory.MeasurePreserving.isNonsingular`,
  `MeasureTheory.IsNonsingular.ae_mem_iInter_preimage_iterate`.
- `MeasureTheory.QuasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem`,
  `MeasureTheory.IsNonsingular.conservative_and_quasiErgodic_iff_ae_frequently_mem`,
  `MeasureTheory.MeasurePreserving.conservative_and_ergodic_iff_ae_frequently_mem`,
  `MeasureTheory.Conservative.ae_dense_range_iterate_of_quasiErgodic`,
  `MeasureTheory.Conservative.ae_dense_range_iterate_of_ergodic`.
- `MeasureTheory.QuasiMeasurePreserving.conservative_iterate_iff`,
  `MeasureTheory.IsNonsingular.conservative_iterate_iff`,
  `MeasureTheory.QuasiMeasurePreserving.quasiErgodic_of_iterate`,
  `MeasureTheory.IsNonsingular.quasiErgodic_of_iterate`,
  `MeasureTheory.MeasurePreserving.ergodic_of_iterate`,
  `MeasureTheory.ergodic_add_one_int_count`,
  `MeasureTheory.not_ergodic_add_two_int_count`.
- `Complex.IsUnitCircleDensityPoint`, `Complex.isUnitCircleDensityPoint_def`,
  `Complex.isUnitCircleDensityPoint_iff`, `Complex.unitCircleMeasure_ball_pos`,
  `Complex.unitCircleMeasure_ball_ne_top`, `Complex.unitCircleMeasure_singleton`,
  `Complex.ae_isUnitCircleDensityPoint_of_measurableSet`,
  `Complex.IsUnitCircleDensityPoint.pos_unitCircleMeasure_inter_ball`,
  `Complex.unitCircleMeasure_diff_densityPoints_eq_zero`,
  `Complex.no_isolated_points_of_subset_densityPoints`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal Real Topology

namespace MeasureTheory

/-! ### Nonsingular Transformations -/

section Nonsingular

variable {X : Type*} [MeasurableSpace X]

/-- A self-map `T : X → X` is *nonsingular* with respect to a measure `μ` if it is measurable and
preserves measurable null sets in both directions: `μ (T ⁻¹' s) = 0 ↔ μ s = 0` for every
measurable set `s`. -/
@[expose]
def IsNonsingular (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  Measurable T ∧ ∀ s : Set X, MeasurableSet s → (μ (T ⁻¹' s) = 0 ↔ μ s = 0)

/-- Definitional equality unfolding `MeasureTheory.IsNonsingular`. -/
lemma isNonsingular_def (T : X → X) (μ : Measure X) :
    IsNonsingular T μ =
      (Measurable T ∧ ∀ s : Set X, MeasurableSet s → (μ (T ⁻¹' s) = 0 ↔ μ s = 0)) := rfl

/-- Logical characterization of `MeasureTheory.IsNonsingular`. -/
@[simp, grind =]
lemma isNonsingular_iff {T : X → X} {μ : Measure X} :
    IsNonsingular T μ ↔
      Measurable T ∧ ∀ s : Set X, MeasurableSet s → (μ (T ⁻¹' s) = 0 ↔ μ s = 0) := Iff.rfl

/-- A nonsingular self-map is measurable. -/
theorem IsNonsingular.measurable {T : X → X} {μ : Measure X} (hT : IsNonsingular T μ) :
    Measurable T := hT.1

/-- A nonsingular self-map is quasi-measure-preserving. -/
theorem IsNonsingular.quasiMeasurePreserving {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) : QuasiMeasurePreserving T μ μ :=
  ⟨hT.1.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    rw [Measure.map_apply hT.1 hs]
    exact (hT.2 s hs).mpr hμs⟩

/-- A nonsingular self-map preserves zero measure of measurable sets under preimage. -/
theorem IsNonsingular.measure_preimage_eq_zero_iff {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) {s : Set X} (hs : MeasurableSet s) :
    μ (T ⁻¹' s) = 0 ↔ μ s = 0 :=
  hT.2 s hs

/-- A nonsingular self-map preserves zero measure of null-measurable sets under preimage. -/
theorem IsNonsingular.measure_preimage_eq_zero_iff₀ {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    μ (T ⁻¹' s) = 0 ↔ μ s = 0 := by
  refine ⟨fun hpre ↦ ?_, hT.quasiMeasurePreserving.preimage_null⟩
  rcases hs.exists_measurable_subset_ae_eq with ⟨t, hts, htm, hteq⟩
  have ht0 : μ (T ⁻¹' t) = 0 := measure_mono_null (preimage_mono hts) hpre
  rw [← measure_congr hteq]
  exact (hT.2 t htm).mp ht0

/-- For a nonsingular self-map `T` and a measurable predicate `P`, `P (T x)` holds almost everywhere
if and only if `P x` holds almost everywhere. -/
theorem IsNonsingular.ae_iff_preimage {T : X → X} {μ : Measure X} (hT : IsNonsingular T μ)
    {P : X → Prop} (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂μ, P (T x)) ↔ ∀ᵐ x ∂μ, P x := by
  rw [ae_iff, ae_iff]
  exact hT.measure_preimage_eq_zero_iff hP.compl

/-- The identity map is nonsingular with respect to any measure. -/
theorem IsNonsingular.id (μ : Measure X) : IsNonsingular (id : X → X) μ :=
  ⟨measurable_id, fun _ _ ↦ Iff.rfl⟩

/-- The composition of two nonsingular self-maps is nonsingular. -/
theorem IsNonsingular.comp {S T : X → X} {μ : Measure X} (hS : IsNonsingular S μ)
    (hT : IsNonsingular T μ) : IsNonsingular (S ∘ T) μ :=
  ⟨hS.1.comp hT.1, fun s hs ↦ by
    rw [preimage_comp, hT.2 (S ⁻¹' s) (hS.1 hs), hS.2 s hs]⟩

/-- Every iterate of a nonsingular self-map is nonsingular. -/
theorem IsNonsingular.iterate {T : X → X} {μ : Measure X} (hT : IsNonsingular T μ) :
    ∀ n : ℕ, IsNonsingular (T^[n]) μ
  | 0 => IsNonsingular.id μ
  | n + 1 => by
    rw [iterate_succ]
    exact (hT.iterate n).comp hT

/-- Every measure-preserving self-map is nonsingular. -/
theorem MeasurePreserving.isNonsingular {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) : IsNonsingular T μ :=
  ⟨hT.measurable, fun s hs ↦ by rw [hT.measure_preimage hs.nullMeasurableSet]⟩

/-- If `T` is nonsingular and `s` has full `μ`-measure (`μ sᶜ = 0`), then for `μ`-almost every `x`,
the entire forward orbit `{T^[n] x}_{n ∈ ℕ}` stays in `s`. -/
theorem IsNonsingular.ae_mem_iInter_preimage_iterate {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) {s : Set X} (hs : μ sᶜ = 0) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, T^[n] x ∈ s :=
  ae_all_iff.mpr fun n ↦ (hT.quasiMeasurePreserving.iterate n).ae (ae_iff.mpr hs)

end Nonsingular

/-! ### Aaronson's Frequent-Visit Characterization and Dense Orbits -/

section AaronsonFrequentVisit

private lemma preimage_frequently_iterate_mem {X : Type*} (T : X → X) (s : Set X) :
    T ⁻¹' {x : X | ∃ᶠ n in atTop, T^[n] x ∈ s} = {x : X | ∃ᶠ n in atTop, T^[n] x ∈ s} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  conv_rhs => rw [← map_add_atTop_eq_nat 1]
  rw [frequently_map]
  simp only [iterate_succ_apply]

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_frequently_iterate_mem {T : X → X} (hTm : Measurable T) {s : Set X}
    (hs : MeasurableSet s) : MeasurableSet {x : X | ∃ᶠ n in atTop, T^[n] x ∈ s} := by
  have heq : {x : X | ∃ᶠ n in atTop, T^[n] x ∈ s} = ⋂ N : ℕ, ⋃ n ≥ N, T^[n] ⁻¹' s := by
    ext x
    simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion, mem_preimage, exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hTm.iterate n hs

/-- **Aaronson's frequent-visit characterization (quasi-measure-preserving form).** For any
quasi-measure-preserving self-map `T : X → X`, `T` is conservative and quasi-ergodic if and only if
every measurable set of positive measure is visited infinitely often by `μ`-almost every orbit. -/
theorem QuasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem
    {T : X → X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) :
    (Conservative T μ ∧ QuasiErgodic T μ) ↔
      ∀ s : Set X, MeasurableSet s → 0 < μ s → ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ s := by
  constructor
  · rintro ⟨hC, hE⟩ s hs hμs
    set B : Set X := {x : X | ∃ᶠ n in atTop, T^[n] x ∈ s}
    have hBm : NullMeasurableSet B μ := by
      have hBeq : B = ⋂ N : ℕ, ⋃ n ≥ N, T^[n] ⁻¹' s := by
        ext x; simp [B, frequently_atTop]
      rw [hBeq]
      exact NullMeasurableSet.iInter fun N ↦
        NullMeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
          hs.nullMeasurableSet.preimage (hT.iterate n)
    have hBinv : T ⁻¹' B = B := preimage_frequently_iterate_mem T s
    have hμB_ne : μ B ≠ 0 := by
      have hpos : 0 < μ (s ∩ B) := by
        rwa [hC.measure_inter_frequently_image_mem_eq hs.nullMeasurableSet]
      exact (hpos.trans_le (measure_mono inter_subset_right)).ne'
    have hBc0 : μ Bᶜ = 0 :=
      (hE.measure_self_or_compl_eq_zero hBm
        (by rw [hBinv])).resolve_left hμB_ne
    exact ae_iff.mpr hBc0
  · intro hfreq
    refine ⟨⟨hT, fun s hs hμs ↦ ?_⟩, QuasiErgodic.of_preimage_eq hT fun s hs hinv ↦ ?_⟩
    · have hB := hfreq s hs (pos_iff_ne_zero.mpr hμs)
      have hpos : μ (s ∩ {x | ∃ᶠ n in atTop, T^[n] x ∈ s}) ≠ 0 := by
        rwa [measure_congr (inter_eventuallyEqSet_left.mpr (hB.mono fun _ hx _ ↦ hx))]
      obtain ⟨x, hx_s, hx_freq⟩ := nonempty_of_measure_ne_zero hpos
      obtain ⟨m, hm1, hxm⟩ := frequently_atTop.mp hx_freq 1
      exact ⟨x, hx_s, m, Nat.one_le_iff_ne_zero.mp hm1, hxm⟩
    · rw [eventuallyEmptyOrUniv_iff']
      by_cases hμs : μ s = 0
      · exact Or.inl (ae_eq_empty.mpr hμs)
      · right
        have hiter : ∀ n : ℕ, T^[n] ⁻¹' s = s := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih => rw [iterate_succ, preimage_comp, ih, hinv]
        obtain ⟨t, hts, htm, htae⟩ := hs.exists_measurable_subset_ae_eq
        have hμt : 0 < μ t := pos_iff_ne_zero.mpr (by rwa [measure_congr htae])
        have hae : ∀ᵐ x ∂μ, x ∈ s := (hfreq t htm hμt).mono fun x hx ↦ by
          obtain ⟨n, -, hxn⟩ := frequently_atTop.mp hx 0
          have hmem : x ∈ T^[n] ⁻¹' s := hts hxn
          rwa [hiter n] at hmem
        exact ae_eq_univ.mpr (ae_iff.mp hae)

/-- **Aaronson's frequent-visit characterization (nonsingular form).** For any nonsingular self-map
`T : X → X`, `T` is conservative and quasi-ergodic if and only if every measurable set of positive
measure is visited infinitely often by `μ`-almost every orbit. -/
theorem IsNonsingular.conservative_and_quasiErgodic_iff_ae_frequently_mem
    {T : X → X} {μ : Measure X} (hT : IsNonsingular T μ) :
    (Conservative T μ ∧ QuasiErgodic T μ) ↔
      ∀ s : Set X, MeasurableSet s → 0 < μ s → ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ s :=
  hT.quasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem

/-- **Aaronson's frequent-visit characterization (measure-preserving form).** For any
measure-preserving self-map `T : X → X`, `T` is conservative and ergodic if and only if every
measurable set of positive measure is visited infinitely often by `μ`-almost every orbit. -/
theorem MeasurePreserving.conservative_and_ergodic_iff_ae_frequently_mem
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ) :
    (Conservative T μ ∧ Ergodic T μ) ↔
      ∀ s : Set X, MeasurableSet s → 0 < μ s → ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ s := by
  rw [← hT.quasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem]
  exact ⟨fun ⟨hC, hE⟩ ↦ ⟨hC, hE.quasiErgodic⟩,
    fun ⟨hC, hQE⟩ ↦ ⟨hC, ⟨hT, hQE.toPreErgodic⟩⟩⟩

/-- **Almost every orbit is dense (quasi-ergodic form).** If `X` is a second-countable topological
space with measurable open sets and `μ` assigns positive measure to every nonempty open set, then
for any conservative quasi-ergodic self-map `T`, `μ`-almost every forward orbit is dense in `X`. -/
theorem Conservative.ae_dense_range_iterate_of_quasiErgodic
    [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    {T : X → X} {μ : Measure X} [μ.IsOpenPosMeasure]
    (hC : Conservative T μ) (hE : QuasiErgodic T μ) :
    ∀ᵐ x ∂μ, Dense (Set.range fun n : ℕ ↦ T^[n] x) := by
  have hfreq :=
    (hC.toQuasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem).mp ⟨hC, hE⟩
  have hbasis : ∀ U ∈ countableBasis X,
      ∀ᵐ x ∂μ, U.Nonempty → ∃ᶠ n in atTop, T^[n] x ∈ U := fun U hU ↦ by
    by_cases hne : U.Nonempty
    · have hUo : IsOpen U := isOpen_of_mem_countableBasis hU
      exact (hfreq U hUo.measurableSet (hUo.measure_pos μ hne)).mono fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ hne' ↦ absurd hne' hne
  refine ((ae_ball_iff (countable_countableBasis X)).mpr hbasis).mono fun x hx ↦ ?_
  rw [dense_iff_inter_open]
  intro V hVo hVne
  obtain ⟨y, hyV⟩ := hVne
  obtain ⟨U, hU_mem, hyU, hUV⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (hVo.mem_nhds hyV)
  obtain ⟨n, -, hxn⟩ := frequently_atTop.mp (hx U hU_mem ⟨y, hyU⟩) 0
  exact ⟨T^[n] x, hUV hxn, n, rfl⟩

/-- **Almost every orbit is dense (ergodic form).** If `X` is a second-countable topological space
with measurable open sets and `μ` assigns positive measure to every nonempty open set, then for any
conservative ergodic self-map `T`, `μ`-almost every forward orbit is dense in `X`. -/
theorem Conservative.ae_dense_range_iterate_of_ergodic
    [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    {T : X → X} {μ : Measure X} [μ.IsOpenPosMeasure]
    (hC : Conservative T μ) (hE : Ergodic T μ) :
    ∀ᵐ x ∂μ, Dense (Set.range fun n : ℕ ↦ T^[n] x) :=
  hC.ae_dense_range_iterate_of_quasiErgodic hE.quasiErgodic

end AaronsonFrequentVisit

/-! ### Iterate Invariance of Conservativity and Ergodicity -/

section IterateInvariance

variable {X : Type*} [MeasurableSpace X]

/-- For a quasi-measure-preserving self-map `T` and any positive integer `k`, the iterate `T^[k]`
is conservative with respect to `μ` if and only if `T` is conservative with respect to `μ`. -/
theorem QuasiMeasurePreserving.conservative_iterate_iff {T : X → X} {μ : Measure X}
    (hT : QuasiMeasurePreserving T μ μ) {k : ℕ} (hk : 0 < k) :
    Conservative (T^[k]) μ ↔ Conservative T μ := by
  refine ⟨fun hCk ↦ ⟨hT, fun s hs hμs ↦ ?_⟩, fun hC ↦ hC.iterate k⟩
  obtain ⟨x, hx, m, hm0, hxm⟩ := hCk.exists_mem_iterate_mem' hs hμs
  refine ⟨x, hx, k * m, mul_ne_zero hk.ne' hm0, ?_⟩
  rwa [iterate_mul]

/-- For a nonsingular self-map `T` and any positive integer `k`, the iterate `T^[k]` is
conservative with respect to `μ` if and only if `T` is conservative with respect to `μ`. -/
theorem IsNonsingular.conservative_iterate_iff {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) {k : ℕ} (hk : 0 < k) :
    Conservative (T^[k]) μ ↔ Conservative T μ :=
  hT.quasiMeasurePreserving.conservative_iterate_iff hk

/-- If `T` is quasi-measure-preserving and some iterate `T^[k]` is quasi-ergodic, then `T` is
quasi-ergodic. -/
theorem QuasiMeasurePreserving.quasiErgodic_of_iterate {T : X → X} {μ : Measure X}
    (hT : QuasiMeasurePreserving T μ μ) {k : ℕ} (h : QuasiErgodic (T^[k]) μ) :
    QuasiErgodic T μ :=
  ⟨hT, h.toPreErgodic.of_iterate k hT⟩

/-- If `T` is nonsingular and some iterate `T^[k]` is quasi-ergodic, then `T` is quasi-ergodic. -/
theorem IsNonsingular.quasiErgodic_of_iterate {T : X → X} {μ : Measure X}
    (hT : IsNonsingular T μ) {k : ℕ} (h : QuasiErgodic (T^[k]) μ) :
    QuasiErgodic T μ :=
  hT.quasiMeasurePreserving.quasiErgodic_of_iterate h

/-- If `T` preserves `μ` and some iterate `T^[k]` is ergodic, then `T` is ergodic. -/
theorem MeasurePreserving.ergodic_of_iterate {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {k : ℕ} (h : Ergodic (T^[k]) μ) :
    Ergodic T μ :=
  ⟨hT, h.toPreErgodic.of_iterate k hT.quasiMeasurePreserving⟩

/-- The unit shift `x ↦ x + 1` on `ℤ` is nonsingular with respect to the counting measure. -/
theorem isNonsingular_add_one_int_count :
    IsNonsingular (· + 1 : ℤ → ℤ) (Measure.count : Measure ℤ) :=
  (measurePreserving_add_right Measure.count (1 : ℤ)).isNonsingular

/-- The unit shift `x ↦ x + 1` on `ℤ` is ergodic with respect to the counting measure. -/
theorem ergodic_add_one_int_count :
    Ergodic (· + 1 : ℤ → ℤ) (Measure.count : Measure ℤ) := by
  refine Ergodic.of_preimage_eq (measurePreserving_add_right Measure.count (1 : ℤ))
    fun s _ hinv ↦ ?_
  have hstep : ∀ x : ℤ, x + 1 ∈ s ↔ x ∈ s := fun x ↦ by
    change x ∈ (· + 1 : ℤ → ℤ) ⁻¹' s ↔ x ∈ s
    rw [hinv]
  have hall : ∀ x : ℤ, x ∈ s ↔ (0 : ℤ) ∈ s := fun x ↦ by
    induction x using Int.induction_on with
    | zero => exact Iff.rfl
    | succ n ih => exact (hstep (n : ℤ)).trans ih
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
      have h2 : (-(n : ℤ) - 1) ∈ s ↔ -(n : ℤ) ∈ s := by
        simpa only [h1] using (hstep (-(n : ℤ) - 1)).symm
      exact h2.trans ih
  by_cases h0 : (0 : ℤ) ∈ s
  · have hs : s = univ := eq_univ_of_forall fun x ↦ (hall x).mpr h0
    rw [hs, eventuallyEmptyOrUniv_iff']
    exact Or.inr EventuallyEqSet.rfl
  · have hs : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h0 ((hall x).mp hx)
    rw [hs, eventuallyEmptyOrUniv_iff']
    exact Or.inl EventuallyEqSet.rfl

/-- The second iterate `(· + 1)^[2]` on `(ℤ, Measure.count)` is not pre-ergodic, witnessed by the
invariant set of even integers. -/
theorem not_preErgodic_add_two_int_count :
    ¬ PreErgodic ((· + 1 : ℤ → ℤ)^[2]) (Measure.count : Measure ℤ) := by
  intro hE
  set E : Set ℤ := {n : ℤ | Even n}
  have hinv : ((· + 1 : ℤ → ℤ)^[2]) ⁻¹' E = E := by
    ext n
    simp only [E, mem_preimage, mem_ofPred_eq, iterate_succ_apply, iterate_zero_apply]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hE0 : (Measure.count : Measure ℤ) E ≠ 0 := by
    have hsub : ({0} : Set ℤ) ⊆ E := by simp [E]
    exact ((show (0 : ℝ≥0∞) < Measure.count ({0} : Set ℤ) by simp).trans_le
      (measure_mono hsub)).ne'
  have hEc0 : (Measure.count : Measure ℤ) Eᶜ ≠ 0 := by
    have hsub : ({1} : Set ℤ) ⊆ Eᶜ := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      simp [E]
    exact ((show (0 : ℝ≥0∞) < Measure.count ({1} : Set ℤ) by simp).trans_le
      (measure_mono hsub)).ne'
  rcases hE.measure_self_or_compl_eq_zero MeasurableSet.of_discrete.nullMeasurableSet
      (by rw [hinv]) with h1 | h2
  · exact hE0 h1
  · exact hEc0 h2

/-- The second iterate `(· + 1)^[2]` on `(ℤ, Measure.count)` is not ergodic. -/
theorem not_ergodic_add_two_int_count :
    ¬ Ergodic ((· + 1 : ℤ → ℤ)^[2]) (Measure.count : Measure ℤ) :=
  fun h ↦ not_preErgodic_add_two_int_count h.toPreErgodic

/-- The second iterate `(· + 1)^[2]` on `(ℤ, Measure.count)` is not quasi-ergodic. -/
theorem not_quasiErgodic_add_two_int_count :
    ¬ QuasiErgodic ((· + 1 : ℤ → ℤ)^[2]) (Measure.count : Measure ℤ) :=
  fun h ↦ not_preErgodic_add_two_int_count h.toPreErgodic

end IterateInvariance

/-! ### Non-Vacuity and Sharpness Witnesses for Nonsingularity -/

section NonsingularWitnesses

/-- Non-vacuity witness: there exists a nontrivial measurable space with a nonzero measure and a
nonsingular transformation. -/
theorem exists_nontrivial_isNonsingular :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X),
      Nontrivial X ∧ μ ≠ 0 ∧ IsNonsingular T μ :=
  ⟨ℤ, inferInstance, Measure.count, (· + 1), inferInstance,
    fun h0 ↦ by have h1 := congrArg (fun m : Measure ℤ ↦ m {0}) h0; simp at h1,
    isNonsingular_add_one_int_count⟩

/-- Sharpness witness: on a nontrivial finite measure space (`Bool` with weights `1` and `2`),
there exists a nonsingular, conservative, quasi-ergodic map that is not measure-preserving (and
hence not `Ergodic`). -/
theorem exists_nontrivial_isNonsingular_not_measurePreserving :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X),
      Nontrivial X ∧ IsFiniteMeasure μ ∧ IsNonsingular T μ ∧ Conservative T μ ∧
        QuasiErgodic T μ ∧ ¬ MeasurePreserving T μ μ := by
  let μ : Measure Bool := Measure.dirac false + (2 : ℝ≥0∞) • Measure.dirac true
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ]
  have hnull : ∀ s : Set Bool, μ s = 0 ↔ s = ∅ := fun s ↦ by
    constructor
    · intro h0
      ext b
      simp only [mem_empty_iff_false, iff_false]
      intro hb
      cases b with
      | false =>
        have hpos : (0 : ℝ≥0∞) < μ s := by
          have : (1 : ℝ≥0∞) ≤ μ s := by simp [μ, hb]
          exact zero_lt_one.trans_le this
        exact hpos.ne' h0
      | true =>
        have hpos : (0 : ℝ≥0∞) < μ s := by
          have : (2 : ℝ≥0∞) ≤ μ s := by simp [μ, hb]
          exact (by norm_num : (0 : ℝ≥0∞) < 2).trans_le this
        exact hpos.ne' h0
    · rintro rfl; simp
  have hns : IsNonsingular Bool.not μ := by
    refine ⟨measurable_of_countable Bool.not, fun s _ ↦ ?_⟩
    rw [hnull, hnull]
    constructor
    · intro hpre
      ext b
      simp only [mem_empty_iff_false, iff_false]
      intro hb
      have hmem : (!b) ∈ Bool.not ⁻¹' s := by simpa using hb
      rw [hpre] at hmem
      exact hmem
    · rintro rfl; rfl
  have hC : Conservative Bool.not μ := by
    refine ⟨hns.quasiMeasurePreserving, fun s _ hμs ↦ ?_⟩
    have hne : s.Nonempty := ne_empty_iff_nonempty.mp (mt (hnull s).mpr hμs)
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, hb, 2, by decide, by cases b <;> simpa using hb⟩
  have hQE : QuasiErgodic Bool.not μ := by
    refine QuasiErgodic.of_preimage_eq hns.quasiMeasurePreserving fun s _ hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hf : false ∈ s
    · have ht : true ∈ s := by
        have : true ∈ Bool.not ⁻¹' s := by simpa using hf
        rwa [hinv] at this
      have hs : s = univ := eq_univ_of_forall fun b ↦ by cases b <;> assumption
      exact Or.inr (hs ▸ EventuallyEqSet.rfl)
    · have ht : true ∉ s := fun ht ↦ hf <| by
        have : false ∈ Bool.not ⁻¹' s := by simpa using ht
        rwa [hinv] at this
      have hs : s = ∅ := eq_empty_of_forall_notMem fun b ↦ by cases b <;> assumption
      exact Or.inl (hs ▸ EventuallyEqSet.rfl)
  have hnotmp : ¬ MeasurePreserving Bool.not μ μ := fun hmp ↦ by
    have h0 := hmp.measure_preimage (MeasurableSet.singleton false).nullMeasurableSet
    have hpre : Bool.not ⁻¹' ({false} : Set Bool) = {true} := by ext b; cases b <;> simp
    rw [hpre] at h0
    simp [μ] at h0
  exact ⟨Bool, inferInstance, μ, Bool.not, inferInstance, hfin, hns, hC, hQE, hnotmp⟩

/-- Non-tautology and sharpness witness: on `(ℤ, Measure.count)`, the constant map `x ↦ 0` is
quasi-measure-preserving yet *not* nonsingular. -/
theorem exists_nontrivial_not_isNonsingular :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X),
      Nontrivial X ∧ μ ≠ 0 ∧ QuasiMeasurePreserving T μ μ ∧ ¬ IsNonsingular T μ := by
  let T : ℤ → ℤ := fun _ ↦ 0
  have hqmp : QuasiMeasurePreserving T (Measure.count : Measure ℤ) Measure.count :=
    ⟨aemeasurable_const, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply measurable_const hs]
      have hs_empty : s = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne
        have hpos : (0 : ℝ≥0∞) < Measure.count s :=
          (show (0 : ℝ≥0∞) < Measure.count ({x} : Set ℤ) by simp).trans_le
            (measure_mono (singleton_subset_iff.mpr hx))
        exact hpos.ne' h0
      rw [hs_empty, preimage_empty, measure_empty]⟩
  have hnot : ¬ IsNonsingular T (Measure.count : Measure ℤ) := fun hns ↦ by
    have h1 := (hns.measure_preimage_eq_zero_iff (MeasurableSet.singleton (1 : ℤ))).mp
      (by
        have hpre : T ⁻¹' ({1} : Set ℤ) = ∅ := by ext x; simp [T]
        rw [hpre, measure_empty])
    simp at h1
  exact ⟨ℤ, inferInstance, Measure.count, T, inferInstance,
    fun h0 ↦ by have h1 := congrArg (fun m : Measure ℤ ↦ m {0}) h0; simp at h1,
    hqmp, hnot⟩

end NonsingularWitnesses

end MeasureTheory

/-! ### Lebesgue Density Points on the Unit Circle -/

namespace Complex

section UnitCircleDensity

open MeasureTheory

/-- A point `ξ ∈ ℂ` is a *Lebesgue density point* of `A ⊆ ℂ` on the unit circle if
`ξ ∈ unitCircleSet` and the normalized arc-length density
`unitCircleMeasure (A ∩ Metric.ball ξ ρ) / unitCircleMeasure (Metric.ball ξ ρ)`
tends to `1` as `ρ → 0⁺`. -/
@[expose]
def IsUnitCircleDensityPoint (A : Set ℂ) (ξ : ℂ) : Prop :=
  ξ ∈ unitCircleSet ∧
    Tendsto
      (fun ρ : ℝ ↦ unitCircleMeasure (A ∩ Metric.ball ξ ρ) / unitCircleMeasure (Metric.ball ξ ρ))
      (𝓝[>] 0) (𝓝 1)

/-- Definitional equality unfolding `Complex.IsUnitCircleDensityPoint`. -/
lemma isUnitCircleDensityPoint_def (A : Set ℂ) (ξ : ℂ) :
    IsUnitCircleDensityPoint A ξ =
      (ξ ∈ unitCircleSet ∧
        Tendsto
          (fun ρ : ℝ ↦
            unitCircleMeasure (A ∩ Metric.ball ξ ρ) / unitCircleMeasure (Metric.ball ξ ρ))
          (𝓝[>] 0) (𝓝 1)) := rfl

/-- Logical characterization of `Complex.IsUnitCircleDensityPoint`. -/
@[simp, grind =]
lemma isUnitCircleDensityPoint_iff {A : Set ℂ} {ξ : ℂ} :
    IsUnitCircleDensityPoint A ξ ↔
      ξ ∈ unitCircleSet ∧
        Tendsto
          (fun ρ : ℝ ↦
            unitCircleMeasure (A ∩ Metric.ball ξ ρ) / unitCircleMeasure (Metric.ball ξ ρ))
          (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- Every unit-circle Lebesgue density point belongs to `unitCircleSet`. -/
theorem IsUnitCircleDensityPoint.mem_unitCircleSet {A : Set ℂ} {ξ : ℂ}
    (h : IsUnitCircleDensityPoint A ξ) : ξ ∈ unitCircleSet := h.1

/-- The density ratio at a unit-circle Lebesgue density point converges to `1` as `ρ → 0⁺`. -/
theorem IsUnitCircleDensityPoint.tendsto {A : Set ℂ} {ξ : ℂ}
    (h : IsUnitCircleDensityPoint A ξ) :
    Tendsto
      (fun ρ : ℝ ↦ unitCircleMeasure (A ∩ Metric.ball ξ ρ) / unitCircleMeasure (Metric.ball ξ ρ))
      (𝓝[>] 0) (𝓝 1) := h.2

private noncomputable def unitCircleArgAux (z : ℂ) : ℝ :=
  if arg z ≤ 0 then arg z + 2 * π else arg z

private lemma measurable_unitCircleArgAux : Measurable unitCircleArgAux :=
  Measurable.ite (measurableSet_le measurable_arg measurable_const)
    (measurable_arg.add measurable_const) measurable_arg

private lemma unitCircleArgAux_param {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (2 * π)) :
    unitCircleArgAux (unitCircleParam θ) = θ := by
  rcases le_or_gt θ π with hle | hgt
  · have harg : arg (unitCircleParam θ) = θ := by
      rw [unitCircleParam_def, mul_comm, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
    simp [unitCircleArgAux, harg, not_le.mpr hθ.1]
  · have harg : arg (unitCircleParam θ) = θ - 2 * π := by
      rw [unitCircleParam_def, mul_comm,
        show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
        exp_add, exp_two_pi_mul_I, mul_one, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2]⟩]
    simp [unitCircleArgAux, harg, show θ - 2 * π ≤ 0 by linarith [hθ.2]]

private lemma exists_mem_Ioc_unitCircleParam_eq {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) :
    ∃ θ ∈ Ioc (0 : ℝ) (2 * π), unitCircleParam θ = ξ := by
  have hmem : ξ ∈ circleMap 0 1 '' Ioc (0 : ℝ) (2 * π) := by
    rw [image_circleMap_Ioc, abs_one]
    exact hξ
  rcases hmem with ⟨θ, hθ, rfl⟩
  exact ⟨θ, hθ, unitCircleParam_eq_circleMap θ⟩

private lemma injOn_unitCircleParam_Ioc : InjOn unitCircleParam (Ioc (0 : ℝ) (2 * π)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  rw [← unitCircleArgAux_param hθ₁, ← unitCircleArgAux_param hθ₂, hEq]

/-- Every Euclidean open ball centered at a point of `unitCircleSet` with positive radius has
strictly positive `unitCircleMeasure`. -/
theorem unitCircleMeasure_ball_pos {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < unitCircleMeasure (Metric.ball ξ ρ) := by
  obtain ⟨θ₀, hθ₀, rfl⟩ := exists_mem_Ioc_unitCircleParam_eq hξ
  have hopen : IsOpen (unitCircleParam ⁻¹' Metric.ball (unitCircleParam θ₀) ρ) :=
    isOpen_ball.preimage continuous_unitCircleParam
  have hmem : θ₀ ∈ unitCircleParam ⁻¹' Metric.ball (unitCircleParam θ₀) ρ := by
    simp [Metric.mem_ball, hρ]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θ₀ hmem
  set a : ℝ := max (θ₀ - ε) 0
  set b : ℝ := min (θ₀ + ε) (2 * π)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith [hθ₀.1]⟩, ⟨by linarith [hθ₀.2], Real.two_pi_pos⟩⟩
  have hsub : Ioo a b ⊆ (unitCircleParam ⁻¹' Metric.ball (unitCircleParam θ₀) ρ) ∩ Ioc 0 (2 * π) :=
    fun θ hθ ↦ by
      have ha1 : θ₀ - ε < θ := (le_max_left _ _).trans_lt hθ.1
      have ha2 : 0 < θ := (le_max_right _ _).trans_lt hθ.1
      have hb1 : θ < θ₀ + ε := hθ.2.trans_le (min_le_left _ _)
      have hb2 : θ ≤ 2 * π := hθ.2.le.trans (min_le_right _ _)
      refine ⟨hball ?_, ha2, hb2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam measurableSet_ball,
    Measure.restrict_apply (measurable_unitCircleParam measurableSet_ball)]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne' ?_
  have hvol : (0 : ℝ≥0∞) < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (hvol.trans_le (measure_mono hsub)).ne'

/-- Every Euclidean open ball has finite `unitCircleMeasure`. -/
theorem unitCircleMeasure_ball_ne_top (ξ : ℂ) (ρ : ℝ) :
    unitCircleMeasure (Metric.ball ξ ρ) ≠ ⊤ := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  exact measure_ne_top unitCircleMeasure (Metric.ball ξ ρ)

/-- Every singleton has `unitCircleMeasure` equal to zero. -/
theorem unitCircleMeasure_singleton (ξ : ℂ) : unitCircleMeasure ({ξ} : Set ℂ) = 0 := by
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam (MeasurableSet.singleton ξ),
    Measure.restrict_apply (measurable_unitCircleParam (MeasurableSet.singleton ξ))]
  have hsub : (unitCircleParam ⁻¹' {ξ} ∩ Ioc (0 : ℝ) (2 * π)).Subsingleton := by
    intro θ₁ h₁ θ₂ h₂
    exact injOn_unitCircleParam_Ioc h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
  rw [hsub.measure_zero, mul_zero]

private lemma dist_unitCircleParam (θ θ₀ : ℝ) :
    dist (unitCircleParam θ) (unitCircleParam θ₀) = 2 * |Real.sin ((θ - θ₀) / 2)| := by
  rw [dist_eq_norm, unitCircleParam_def, unitCircleParam_def]
  have h1 : exp (I * (θ : ℂ)) - exp (I * (θ₀ : ℂ)) =
      exp ((((θ + θ₀) / 2 : ℝ) : ℂ) * I) *
        (exp ((((θ - θ₀) / 2 : ℝ) : ℂ) * I) - exp (-((((θ - θ₀) / 2 : ℝ) : ℂ) * I))) := by
    rw [mul_sub, ← exp_add, ← exp_add]
    congr 2 <;> push_cast <;> ring
  have h2 (x : ℝ) : exp ((x : ℂ) * I) - exp (-((x : ℂ) * I)) = 2 * (Real.sin x : ℂ) * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I]
    simp only [ofReal_neg, cos_neg, sin_neg]
    push_cast
    ring
  rw [h1, h2, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_I, mul_one,
    norm_real, Real.norm_eq_abs, Complex.norm_ofNat]

private lemma abs_sin_eq_sin_abs_of_abs_le_pi {x : ℝ} (hx : |x| ≤ π) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hx))]
  · have hsin : 0 ≤ Real.sin (-x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hx)
    rw [abs_of_nonpos h, ← neg_neg (Real.sin x), ← Real.sin_neg, abs_neg, abs_of_nonneg hsin]

private lemma preimage_ball_unitCircleParam_inter_Ioc {θ₀ ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (hsmall : 2 * Real.arcsin (ρ / 2) < min θ₀ (2 * π - θ₀)) :
    unitCircleParam ⁻¹' Metric.ball (unitCircleParam θ₀) ρ ∩ Ioc 0 (2 * π) =
      Metric.ball θ₀ (2 * Real.arcsin (ρ / 2)) := by
  set r : ℝ := 2 * Real.arcsin (ρ / 2)
  have hρ_half_pos : 0 < ρ / 2 := half_pos hρ0
  have hρ_half_lt : ρ / 2 < 1 := by linarith
  have harc_pos : 0 < Real.arcsin (ρ / 2) := Real.arcsin_pos.mpr hρ_half_pos
  have harc_lt : Real.arcsin (ρ / 2) < π / 2 := by
    calc Real.arcsin (ρ / 2) < Real.arcsin 1 :=
          Real.arcsin_lt_arcsin (by linarith) hρ_half_lt le_rfl
      _ = π / 2 := Real.arcsin_one
  have hr_sin : Real.sin (r / 2) = ρ / 2 := by
    have : r / 2 = Real.arcsin (ρ / 2) := by simp [r]
    rw [this, Real.sin_arcsin (by linarith) hρ_half_lt.le]
  have hr_lt_θ₀ : r < θ₀ := hsmall.trans_le (min_le_left _ _)
  have hr_lt_rem : r < 2 * π - θ₀ := hsmall.trans_le (min_le_right _ _)
  ext θ
  simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, mem_Ioc, dist_unitCircleParam,
    Real.dist_eq]
  constructor
  · rintro ⟨hdist, hθ_pos, hθ_le⟩
    have hsin_lt : |Real.sin ((θ - θ₀) / 2)| < Real.sin (r / 2) := by linarith
    by_cases hle : |θ - θ₀| ≤ π
    · have habs_le : |(θ - θ₀) / 2| ≤ π / 2 := by
        rw [abs_div, Nat.abs_ofNat]; linarith
      rw [abs_sin_eq_sin_abs_of_abs_le_pi (habs_le.trans (by linarith [Real.pi_pos]))] at hsin_lt
      have hlt : |(θ - θ₀) / 2| < r / 2 := by
        by_contra hge
        push Not at hge
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [harc_lt]⟩
          ⟨by linarith [abs_nonneg ((θ - θ₀) / 2), Real.pi_pos], habs_le⟩ hge
        exact hsin_lt.not_ge hmono
      rw [abs_div, Nat.abs_ofNat] at hlt
      linarith
    · push Not at hle
      have hne : θ - θ₀ ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hle
        linarith [Real.pi_pos]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hlt_neg : θ - θ₀ < -π := by
          rw [abs_of_neg hneg] at hle; linarith
        have hu_pos : 0 < (2 * π + (θ - θ₀)) / 2 := by linarith [hθ_pos]
        have hu_lt : (2 * π + (θ - θ₀)) / 2 < π / 2 := by linarith
        have hsin_eq : |Real.sin ((θ - θ₀) / 2)| = Real.sin ((2 * π + (θ - θ₀)) / 2) := by
          have heq : (2 * π + (θ - θ₀)) / 2 = (θ - θ₀) / 2 + π := by ring
          rw [heq, Real.sin_add_pi,
            abs_of_nonpos (by
              have : 0 ≤ Real.sin ((2 * π + (θ - θ₀)) / 2) :=
                Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos])
              rw [heq, Real.sin_add_pi] at this
              linarith)]
        rw [hsin_eq] at hsin_lt
        have hlt : (2 * π + (θ - θ₀)) / 2 < r / 2 := by
          by_contra hge
          push Not at hge
          have hmono := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [harc_lt]⟩
            ⟨by linarith [Real.pi_pos], hu_lt.le⟩ hge
          exact hsin_lt.not_ge hmono
        linarith
      · have hgt_pos : π < θ - θ₀ := by
          rw [abs_of_pos hpos] at hle; linarith
        have hu_pos : 0 < (2 * π - (θ - θ₀)) / 2 := by linarith [hθ_le]
        have hu_lt : (2 * π - (θ - θ₀)) / 2 < π / 2 := by linarith
        have hsin_eq : |Real.sin ((θ - θ₀) / 2)| = Real.sin ((2 * π - (θ - θ₀)) / 2) := by
          have heq : (2 * π - (θ - θ₀)) / 2 = π - (θ - θ₀) / 2 := by ring
          rw [heq, Real.sin_pi_sub,
            abs_of_nonneg (by
              have : 0 ≤ Real.sin ((2 * π - (θ - θ₀)) / 2) :=
                Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos])
              rwa [heq, Real.sin_pi_sub] at this)]
        rw [hsin_eq] at hsin_lt
        have hlt : (2 * π - (θ - θ₀)) / 2 < r / 2 := by
          by_contra hge
          push Not at hge
          have hmono := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [harc_lt]⟩
            ⟨by linarith [Real.pi_pos], hu_lt.le⟩ hge
          exact hsin_lt.not_ge hmono
        linarith
  · intro hlt
    have habs : |(θ - θ₀) / 2| < r / 2 := by
      rw [abs_div, Nat.abs_ofNat]; linarith
    have habs_le : |(θ - θ₀) / 2| ≤ π / 2 := by linarith [harc_lt]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_sin_eq_sin_abs_of_abs_le_pi (habs_le.trans (by linarith [Real.pi_pos]))]
      have hstrict : Real.sin |(θ - θ₀) / 2| < Real.sin (r / 2) :=
        Real.strictMonoOn_sin
          ⟨by linarith [abs_nonneg ((θ - θ₀) / 2), Real.pi_pos], habs_le⟩
          ⟨by linarith [Real.pi_pos], by linarith [harc_lt]⟩ habs
      linarith
    · linarith [(abs_lt.mp hlt).1]
    · linarith [(abs_lt.mp hlt).2]

private lemma ae_unitCircleMeasure_of_ae_Ioo {P : ℂ → Prop}
    (hP : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) (2 * π))), P (unitCircleParam θ)) :
    ∀ᵐ ξ ∂unitCircleMeasure, P ξ := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hP)
  set M : Set ℂ :=
    unitCircleArgAux ⁻¹' (N ∩ Ioo (0 : ℝ) (2 * π)) ∪ ({1} : Set ℂ) ∪ unitCircleSetᶜ
  have hM_meas : MeasurableSet M :=
    ((measurable_unitCircleArgAux (hN_meas.inter measurableSet_Ioo)).union
      (MeasurableSet.singleton 1)).union measurableSet_unitCircleSet.compl
  have hsub : {ξ : ℂ | ¬ P ξ} ⊆ M := fun ξ hξ ↦ by
    by_cases hmem : ξ ∈ unitCircleSet
    · by_cases h1 : ξ = 1
      · exact Or.inl (Or.inr h1)
      · obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ioc_unitCircleParam_eq hmem
        have hθ_lt : θ < 2 * π := lt_of_le_of_ne hθ.2 fun hEq ↦ h1 <| by
          rw [hEq, unitCircleParam_def, mul_comm, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I]
        have hθ_oo : θ ∈ Ioo (0 : ℝ) (2 * π) := ⟨hθ.1, hθ_lt⟩
        refine Or.inl (Or.inl ?_)
        rw [mem_preimage, unitCircleArgAux_param hθ]
        exact ⟨hN_sub hξ, hθ_oo⟩
    · exact Or.inr hmem
  have hM0 : unitCircleMeasure M = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hM_meas,
      Measure.restrict_apply (measurable_unitCircleParam hM_meas)]
    have hpre_sub :
        unitCircleParam ⁻¹' M ∩ Ioc (0 : ℝ) (2 * π) ⊆
          (N ∩ Ioo (0 : ℝ) (2 * π)) ∪ ({2 * π} : Set ℝ) := by
      rintro θ ⟨hMθ, hθ⟩
      rcases hMθ with (harg | h1) | hnot
      · rw [mem_preimage, unitCircleArgAux_param hθ] at harg
        exact Or.inl harg
      · right
        have h2pi : unitCircleParam (2 * π) = 1 := by
          rw [unitCircleParam_def, mul_comm, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I]
        exact injOn_unitCircleParam_Ioc hθ ⟨Real.two_pi_pos, le_rfl⟩ (h1.trans h2pi.symm)
      · exact absurd (unitCircleParam_mem_unitCircleSet θ) hnot
    have hN_oo : volume (N ∩ Ioo (0 : ℝ) (2 * π)) = 0 := by
      rwa [Measure.restrict_apply hN_meas] at hN_zero
    have hvol0 : volume (unitCircleParam ⁻¹' M ∩ Ioc (0 : ℝ) (2 * π)) = 0 :=
      measure_mono_null hpre_sub (measure_union_null hN_oo (measure_singleton (2 * π)))
    rw [hvol0, mul_zero]
  exact ae_iff.mpr (measure_mono_null hsub hM0)

/-- **Lebesgue density theorem on the unit circle.** For every measurable subset `A ⊆ ℂ`,
`unitCircleMeasure`-almost every point of `A` is a Lebesgue density point of `A` on the unit
circle. -/
theorem ae_isUnitCircleDensityPoint_of_measurableSet {A : Set ℂ} (hA : MeasurableSet A) :
    ∀ᵐ ξ ∂unitCircleMeasure, ξ ∈ A → IsUnitCircleDensityPoint A ξ := by
  set E : Set ℝ := unitCircleParam ⁻¹' A ∩ Ioc (0 : ℝ) (2 * π)
  have hEm : MeasurableSet E := (measurable_unitCircleParam hA).inter measurableSet_Ioc
  let f : ℝ → ℝ≥0∞ := E.indicator 1
  have hf_meas : AEMeasurable f volume := aemeasurable_const.indicator hEm
  have hf_fin : ∫⁻ θ, f θ ∂volume ≠ ⊤ := by
    rw [show ∫⁻ θ, f θ ∂volume = volume E from lintegral_indicator_one hEm]
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have : IsFiniteMeasure ((volume : Measure ℝ).withDensity f) :=
    isFiniteMeasure_withDensity hf_fin
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball (volume : Measure ℝ) hf_meas
  have hdiff_oo :
      ∀ᵐ θ₀ ∂(volume.restrict (Ioo (0 : ℝ) (2 * π))),
        Tendsto (fun r : ℝ ↦ ⨍⁻ y in Metric.ball θ₀ r, f y ∂volume) (𝓝[>] 0) (𝓝 (f θ₀)) :=
    ae_restrict_of_ae hdiff
  have harc_tendsto : Tendsto (fun ρ : ℝ ↦ 2 * Real.arcsin (ρ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ρ : ℝ ↦ 2 * Real.arcsin (ρ / 2)) :=
        continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const 2))
      have h0 : 2 * Real.arcsin ((0 : ℝ) / 2) = 0 := by simp
      simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mul_pos two_pos (Real.arcsin_pos.mpr (half_pos hρ))
  refine ae_unitCircleMeasure_of_ae_Ioo ?_
  filter_upwards [hdiff_oo, ae_restrict_mem measurableSet_Ioo] with θ₀ hθ₀_tend hθ₀_oo hmemA
  refine isUnitCircleDensityPoint_iff.mpr ⟨unitCircleParam_mem_unitCircleSet θ₀, ?_⟩
  have hθ₀_E : θ₀ ∈ E := ⟨hmemA, hθ₀_oo.1, hθ₀_oo.2.le⟩
  have hfθ₀ : f θ₀ = 1 := Set.indicator_of_mem hθ₀_E (1 : ℝ → ℝ≥0∞)
  rw [hfθ₀] at hθ₀_tend
  refine (hθ₀_tend.comp harc_tendsto).congr' ?_
  have hmin_pos : 0 < min θ₀ (2 * π - θ₀) := lt_min hθ₀_oo.1 (sub_pos.mpr hθ₀_oo.2)
  have hev_small : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      2 * Real.arcsin (ρ / 2) < min θ₀ (2 * π - θ₀) :=
    (harc_tendsto.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hmin_pos)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2), hev_small] with ρ hρ hsmall
  set r : ℝ := 2 * Real.arcsin (ρ / 2)
  have hball_eq := preimage_ball_unitCircleParam_inter_Ioc hρ.1 hρ.2 hsmall
  have hball_sub : Metric.ball θ₀ r ⊆ Ioc (0 : ℝ) (2 * π) :=
    hball_eq ▸ inter_subset_right
  have hc0 : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  have hctop : ENNReal.ofReal (2 * π)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden :
      unitCircleMeasure (Metric.ball (unitCircleParam θ₀) ρ) =
        ENNReal.ofReal (2 * π)⁻¹ * volume (Metric.ball θ₀ r) := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam measurableSet_ball,
      Measure.restrict_apply (measurable_unitCircleParam measurableSet_ball), hball_eq]
  have hnum :
      unitCircleMeasure (A ∩ Metric.ball (unitCircleParam θ₀) ρ) =
        ENNReal.ofReal (2 * π)⁻¹ * volume (E ∩ Metric.ball θ₀ r) := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam (hA.inter measurableSet_ball),
      Measure.restrict_apply (measurable_unitCircleParam (hA.inter measurableSet_ball)),
      preimage_inter, inter_assoc, hball_eq]
    congr 2
    ext θ
    simp only [E, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hball_sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  simp only [Function.comp_apply, setLAverage_eq]
  rw [hnum, hden, ENNReal.mul_div_mul_left _ _ hc0 hctop,
    show ∫⁻ y in Metric.ball θ₀ r, f y ∂volume = (volume.restrict (Metric.ball θ₀ r)) E from
      lintegral_indicator_one hEm,
    Measure.restrict_apply hEm, ENNReal.div_eq_inv_mul]

/-- At any Lebesgue density point `ξ` of `A` on the unit circle, every open ball around `ξ` of
positive radius intersects `A` in a set of strictly positive `unitCircleMeasure`. -/
theorem IsUnitCircleDensityPoint.pos_unitCircleMeasure_inter_ball {A : Set ℂ} {ξ : ℂ}
    (h : IsUnitCircleDensityPoint A ξ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < unitCircleMeasure (A ∩ Metric.ball ξ ρ) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (0 : ℝ≥0∞) < unitCircleMeasure (A ∩ Metric.ball ξ r) / unitCircleMeasure (Metric.ball ξ r) :=
    h.tendsto.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨r, hratio, _, hr_lt⟩ := (hev.and (Ioo_mem_nhdsGT hρ)).exists
  have hnum_ne : unitCircleMeasure (A ∩ Metric.ball ξ r) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.zero_div] at hratio
    exact lt_irrefl 0 hratio
  exact (pos_iff_ne_zero.mpr hnum_ne).trans_le
    (measure_mono (inter_subset_inter_right A (Metric.ball_subset_ball hr_lt.le)))

/-- The points of a measurable set `A ⊆ ℂ` that fail to be unit-circle Lebesgue density points of
`A` form a `unitCircleMeasure`-null set. -/
theorem unitCircleMeasure_diff_densityPoints_eq_zero {A : Set ℂ} (hA : MeasurableSet A) :
    unitCircleMeasure (A \ {ξ : ℂ | IsUnitCircleDensityPoint A ξ}) = 0 := by
  have hae := ae_iff.mp (ae_isUnitCircleDensityPoint_of_measurableSet hA)
  convert hae using 2
  ext ξ
  simp

/-- Any subset `K ⊆ ℂ` consisting entirely of unit-circle Lebesgue density points of `K` has no
isolated points. -/
theorem no_isolated_points_of_subset_densityPoints {K : Set ℂ}
    (hK : K ⊆ {ξ : ℂ | IsUnitCircleDensityPoint K ξ}) {ξ : ℂ} (hξ : ξ ∈ K)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η ∈ K, η ≠ ξ ∧ dist η ξ < ρ := by
  have hpos : 0 < unitCircleMeasure (K ∩ Metric.ball ξ ρ) :=
    (hK hξ).pos_unitCircleMeasure_inter_ball hρ
  have hne : ((K ∩ Metric.ball ξ ρ) \ ({ξ} : Set ℂ)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : unitCircleMeasure (K ∩ Metric.ball ξ ρ) ≤ unitCircleMeasure ({ξ} : Set ℂ) :=
      measure_mono hempty
    rw [unitCircleMeasure_singleton] at hle
    exact hpos.not_ge hle
  obtain ⟨η, ⟨hηK, hηball⟩, hηne⟩ := hne
  exact ⟨η, hηK, hηne, Metric.mem_ball.mp hηball⟩

/-! ### Non-Vacuity and Sharpness Witnesses for Unit-Circle Density Points -/

/-- Every point of `unitCircleSet` is a Lebesgue density point of `unitCircleSet`. -/
theorem isUnitCircleDensityPoint_unitCircleSet {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) :
    IsUnitCircleDensityPoint unitCircleSet ξ := by
  refine ⟨hξ, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hnum : unitCircleMeasure (unitCircleSet ∩ Metric.ball ξ ρ) =
      unitCircleMeasure (Metric.ball ξ ρ) :=
    measure_congr (inter_eventuallyEqSet_right.mpr
      (ae_mem_unitCircleSet.mono fun _ hz _ ↦ hz))
  rw [hnum, ENNReal.div_self (unitCircleMeasure_ball_pos hξ hρ).ne'
    (unitCircleMeasure_ball_ne_top ξ ρ)]

/-- No point is a Lebesgue density point of a singleton `{ξ}` on the unit circle. -/
theorem not_isUnitCircleDensityPoint_singleton (ξ : ℂ) :
    ¬ IsUnitCircleDensityPoint ({ξ} : Set ℂ) ξ := fun h ↦ by
  have hpos := h.pos_unitCircleMeasure_inter_ball zero_lt_one
  have hle : unitCircleMeasure ({ξ} ∩ Metric.ball ξ 1) ≤ unitCircleMeasure ({ξ} : Set ℂ) :=
    measure_mono inter_subset_left
  rw [unitCircleMeasure_singleton] at hle
  exact hpos.not_ge hle

/-- Non-vacuity witness for `Complex.IsUnitCircleDensityPoint`. -/
theorem exists_isUnitCircleDensityPoint :
    ∃ (A : Set ℂ) (ξ : ℂ), MeasurableSet A ∧ ξ ∈ A ∧ IsUnitCircleDensityPoint A ξ :=
  ⟨unitCircleSet, 1, measurableSet_unitCircleSet, by simp,
    isUnitCircleDensityPoint_unitCircleSet (by simp)⟩

/-- Non-tautology witness for `Complex.IsUnitCircleDensityPoint`: a nonempty measurable subset of
`unitCircleSet` containing `1` for which `1` is not a density point. -/
theorem exists_not_isUnitCircleDensityPoint :
    ∃ (A : Set ℂ) (ξ : ℂ), MeasurableSet A ∧ A ⊆ unitCircleSet ∧ ξ ∈ A ∧
      ¬ IsUnitCircleDensityPoint A ξ :=
  ⟨{1}, 1, MeasurableSet.singleton 1, by simp, mem_singleton 1,
    not_isUnitCircleDensityPoint_singleton 1⟩

end UnitCircleDensity

end Complex
