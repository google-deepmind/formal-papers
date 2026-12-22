module

public import PaperLib.Geometry.SmoothBoundary.Basic

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Outer-Minimizing and Strictly Outer-Minimizing Domains

This module develops the variational and geometric-measure-theoretic theory of outer-minimizing and
strictly outer-minimizing subsets `Ω` of a finite-dimensional real inner product space `E` with
respect to De Giorgi's distributional perimeter `TauCeti.perimeter volume ⊤`:

1. **Definitions, null-measurable upgrades, and almost-everywhere invariance**:
   `IsOuterMinimizing Ω` requires `P(Ω) ≤ P(F)` for every measurable competitor `F ⊇ Ω` with
   `volume (F \ Ω) ≠ ⊤`; `IsStrictlyOuterMinimizing Ω` additionally forces `volume (F \ Ω) = 0`
   whenever `P(F) ≤ P(Ω)`. Both properties extend automatically to `NullMeasurableSet` competitors
   (`IsOuterMinimizing.perimeter_le_of_nullMeasurableSet`,
   `IsStrictlyOuterMinimizing.measure_diff_eq_zero_of_nullMeasurableSet`), are invariant under
   almost-everywhere set equality (`isOuterMinimizing_congr_ae`,
   `isStrictlyOuterMinimizing_congr_ae`), and satisfy sharp characterizations on `∅` and `univ`
   (`isOuterMinimizing_empty`, `isStrictlyOuterMinimizing_empty`,
   `not_isStrictlyOuterMinimizing_empty_of_subsingleton`).
2. **Bounded-competitor equivalence, symmetries, submodular closure, and `univ` sharpness**:
   for bounded `Ω`, testing against finite-excess competitors `volume (F \ Ω) ≠ ⊤` is equivalent to
   testing against bounded-excess competitors (`isOuterMinimizing_iff_isBounded`,
   `isStrictlyOuterMinimizing_iff_isBounded`), via convex ball truncation. Both predicates are
   preserved under affine isometries (`isOuterMinimizing_affineIsometryEquiv_image_iff`,
   `isStrictlyOuterMinimizing_affineIsometryEquiv_image_iff`), positive dilations
   (`isOuterMinimizing_smul_iff`, `isStrictlyOuterMinimizing_smul_iff`), and finite-perimeter
   intersections (`IsOuterMinimizing.inter`, `IsStrictlyOuterMinimizing.inter`). By contrast, the
   finiteness condition `volume (F \ Ω) ≠ ⊤` cannot be dropped (`perimeter_univ_lt_perimeter_ball`,
   `perimeter_univ_lt_perimeter_closedBall`).
3. **Convex sets, Euclidean balls, 1D sharpness, and non-outer-minimizing spherical shells**:
   every finite-volume convex set is outer-minimizing (`Convex.isOuterMinimizing`,
   `IsCompactSmoothDomain.isOuterMinimizing_of_convex`), every Euclidean ball `ball c r` and
   `closedBall c r` (`r > 0`) in dimension `≥ 2` is strictly outer-minimizing via the sharp De
   Giorgi isoperimetric inequality (`isStrictlyOuterMinimizing_ball`,
   `isStrictlyOuterMinimizing_closedBall`) whereas 1D balls fail strict outer-minimality
   (`not_isStrictlyOuterMinimizing_ball_of_finrank_eq_one`,
   `not_isStrictlyOuterMinimizing_ball_euclideanSpace_one`), and every concentric spherical shell
   `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`, `n ≥ 2`) is a compact smooth-boundary domain that
   is not outer-minimizing (`perimeter_annulus`, `not_isOuterMinimizing_annulus`).

## Main declarations

* `TauCeti.PDE.IsOuterMinimizing`
* `TauCeti.PDE.IsStrictlyOuterMinimizing`
* `TauCeti.PDE.IsOuterMinimizing.perimeter_le_of_nullMeasurableSet`
* `TauCeti.PDE.IsStrictlyOuterMinimizing.measure_diff_eq_zero_of_nullMeasurableSet`
* `TauCeti.PDE.isOuterMinimizing_congr_ae`
* `TauCeti.PDE.isStrictlyOuterMinimizing_congr_ae`
* `TauCeti.PDE.isOuterMinimizing_iff_isBounded`
* `TauCeti.PDE.isStrictlyOuterMinimizing_iff_isBounded`
* `TauCeti.PDE.IsOuterMinimizing.inter`
* `TauCeti.PDE.IsStrictlyOuterMinimizing.inter`
* `TauCeti.PDE.isOuterMinimizing_affineIsometryEquiv_image_iff`
* `TauCeti.PDE.isStrictlyOuterMinimizing_affineIsometryEquiv_image_iff`
* `TauCeti.PDE.isOuterMinimizing_smul_iff`
* `TauCeti.PDE.isStrictlyOuterMinimizing_smul_iff`
* `TauCeti.PDE.perimeter_univ_lt_perimeter_ball`
* `TauCeti.PDE.perimeter_univ_lt_perimeter_closedBall`
* `Convex.isOuterMinimizing`
* `TauCeti.PDE.IsCompactSmoothDomain.isOuterMinimizing_of_convex`
* `TauCeti.PDE.isStrictlyOuterMinimizing_ball`
* `TauCeti.PDE.isStrictlyOuterMinimizing_closedBall`
* `TauCeti.PDE.not_isStrictlyOuterMinimizing_ball_of_finrank_eq_one`
* `TauCeti.PDE.not_isStrictlyOuterMinimizing_ball_euclideanSpace_one`
* `TauCeti.PDE.perimeter_annulus`
* `TauCeti.PDE.not_isOuterMinimizing_annulus`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace TauCeti.PDE

/-! ### Definitions, Null-Measurable Competitors, and Almost-Everywhere Invariance -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A subset `Ω` of a finite-dimensional real inner product space `E` is **outer-minimizing** if
`TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F` for every measurable set `F ⊆ E`
satisfying `Ω ⊆ F` and `volume (F \ Ω) ≠ ⊤`. -/
def IsOuterMinimizing (Ω : Set E) : Prop :=
  ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
    TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F

theorem isOuterMinimizing_def {Ω : Set E} :
    IsOuterMinimizing Ω ↔
      ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
        TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F := by
  rw [IsOuterMinimizing]

@[grind =]
theorem isOuterMinimizing_iff {Ω : Set E} :
    IsOuterMinimizing Ω ↔
      ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
        TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F :=
  isOuterMinimizing_def

/-- Perimeter inequality for measurable finite-excess outer competitors of an outer-minimizing
set `Ω`. -/
theorem IsOuterMinimizing.perimeter_le {Ω F : Set E} (hΩ : IsOuterMinimizing Ω)
    (hF : MeasurableSet F) (hsub : Ω ⊆ F) (hvol : volume (F \ Ω) ≠ ⊤) :
    TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F :=
  isOuterMinimizing_def.mp hΩ hF hsub hvol

/-- A subset `Ω` of a finite-dimensional real inner product space `E` is **strictly
outer-minimizing** if it is outer-minimizing and every measurable competitor `F ⊇ Ω` with
`volume (F \ Ω) ≠ ⊤` and `TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω` satisfies
`volume (F \ Ω) = 0`. -/
def IsStrictlyOuterMinimizing (Ω : Set E) : Prop :=
  IsOuterMinimizing Ω ∧
    ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
      TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω → volume (F \ Ω) = 0

theorem isStrictlyOuterMinimizing_def {Ω : Set E} :
    IsStrictlyOuterMinimizing Ω ↔
      IsOuterMinimizing Ω ∧
        ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
          TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω → volume (F \ Ω) = 0 := by
  rw [IsStrictlyOuterMinimizing]

@[grind =]
theorem isStrictlyOuterMinimizing_iff {Ω : Set E} :
    IsStrictlyOuterMinimizing Ω ↔
      IsOuterMinimizing Ω ∧
        ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → volume (F \ Ω) ≠ ⊤ →
          TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω → volume (F \ Ω) = 0 :=
  isStrictlyOuterMinimizing_def

/-- Every strictly outer-minimizing set is outer-minimizing. -/
theorem IsStrictlyOuterMinimizing.isOuterMinimizing {Ω : Set E}
    (hΩ : IsStrictlyOuterMinimizing Ω) : IsOuterMinimizing Ω :=
  (isStrictlyOuterMinimizing_def.mp hΩ).1

/-- Zero-excess rigidity for measurable finite-excess outer competitors of a strictly
outer-minimizing set `Ω`. -/
theorem IsStrictlyOuterMinimizing.measure_diff_eq_zero {Ω F : Set E}
    (hΩ : IsStrictlyOuterMinimizing Ω) (hF : MeasurableSet F) (hsub : Ω ⊆ F)
    (hvol : volume (F \ Ω) ≠ ⊤)
    (hperim : TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω) :
    volume (F \ Ω) = 0 :=
  (isStrictlyOuterMinimizing_def.mp hΩ).2 hF hsub hvol hperim

/-- Every measurable competitor `F ⊇ Ω` with `volume (F \ Ω) ≠ ⊤` and `P(F) ≤ P(Ω)` agrees with
a strictly outer-minimizing set `Ω` almost everywhere. -/
theorem IsStrictlyOuterMinimizing.ae_eq_of_perimeter_le {Ω F : Set E}
    (hΩ : IsStrictlyOuterMinimizing Ω) (hF : MeasurableSet F) (hsub : Ω ⊆ F)
    (hvol : volume (F \ Ω) ≠ ⊤)
    (hperim : TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω) :
    F =ᵐ[volume] Ω :=
  ae_eq_set.mpr ⟨hΩ.measure_diff_eq_zero hF hsub hvol hperim,
    by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩

private theorem measure_toMeasurable_diff_eq {Ω F : Set E} (hF : NullMeasurableSet F volume) :
    volume (toMeasurable volume F \ Ω) = volume (F \ Ω) := by
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null ?_ (ae_eq_set.mp hF.toMeasurable_ae_eq).1
    rintro x ⟨⟨hxt, hxΩ⟩, hxFΩ⟩
    exact ⟨hxt, fun hxF ↦ hxFΩ ⟨hxF, hxΩ⟩⟩
  · have hsub : F \ Ω ⊆ toMeasurable volume F \ Ω :=
      fun _ hx ↦ ⟨subset_toMeasurable volume F hx.1, hx.2⟩
    rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-- Outer-minimality extends from measurable competitors to all `NullMeasurableSet` competitors. -/
theorem IsOuterMinimizing.perimeter_le_of_nullMeasurableSet {Ω F : Set E}
    (hΩ : IsOuterMinimizing Ω) (hF : NullMeasurableSet F volume) (hsub : Ω ⊆ F)
    (hvol : volume (F \ Ω) ≠ ⊤) :
    TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F := by
  have hvol' : volume (toMeasurable volume F \ Ω) ≠ ⊤ := by
    rwa [measure_toMeasurable_diff_eq hF]
  calc TauCeti.perimeter volume ⊤ Ω
      ≤ TauCeti.perimeter volume ⊤ (toMeasurable volume F) :=
        hΩ.perimeter_le (measurableSet_toMeasurable volume F)
          (hsub.trans (subset_toMeasurable volume F)) hvol'
    _ = TauCeti.perimeter volume ⊤ F :=
        TauCeti.perimeter_congr_ae (ae_restrict_of_ae hF.toMeasurable_ae_eq)

/-- Strict outer-minimality extends from measurable competitors to all `NullMeasurableSet`
competitors. -/
theorem IsStrictlyOuterMinimizing.measure_diff_eq_zero_of_nullMeasurableSet {Ω F : Set E}
    (hΩ : IsStrictlyOuterMinimizing Ω) (hF : NullMeasurableSet F volume) (hsub : Ω ⊆ F)
    (hvol : volume (F \ Ω) ≠ ⊤)
    (hperim : TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω) :
    volume (F \ Ω) = 0 := by
  rw [← measure_toMeasurable_diff_eq hF]
  refine hΩ.measure_diff_eq_zero (measurableSet_toMeasurable volume F)
    (hsub.trans (subset_toMeasurable volume F)) ?_ ?_
  · rwa [measure_toMeasurable_diff_eq hF]
  · rwa [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hF.toMeasurable_ae_eq)]

private theorem exists_measurable_competitor_of_ae_eq {Ω₁ Ω₂ F : Set E}
    (hae : Ω₁ =ᵐ[volume] Ω₂) (hF : MeasurableSet F) (hsub : Ω₂ ⊆ F)
    (hvol : volume (F \ Ω₂) ≠ ⊤) :
    ∃ F' : Set E, MeasurableSet F' ∧ Ω₁ ⊆ F' ∧ F' =ᵐ[volume] F ∧ volume (F' \ Ω₁) ≠ ⊤ ∧
      (volume (F' \ Ω₁) = 0 → volume (F \ Ω₂) = 0) := by
  rcases ae_eq_set.mp hae with ⟨h12, h21⟩
  let N : Set E := toMeasurable volume (Ω₁ \ Ω₂)
  have hN0 : volume N = 0 := by rw [measure_toMeasurable, h12]
  let F' : Set E := F ∪ N
  have hF'm : MeasurableSet F' := hF.union (measurableSet_toMeasurable volume _)
  have hsub' : Ω₁ ⊆ F' := fun x hx ↦ by
    by_cases hx₂ : x ∈ Ω₂
    · exact Or.inl (hsub hx₂)
    · exact Or.inr (subset_toMeasurable volume (Ω₁ \ Ω₂) ⟨hx, hx₂⟩)
  have hFF' : F' =ᵐ[volume] F :=
    ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hxF', hxF⟩ ↦ hxF'.resolve_left hxF) hN0,
      by rw [sdiff_eq_empty.mpr subset_union_left, measure_empty]⟩
  have hdiff_sub : F' \ Ω₁ ⊆ (F \ Ω₂) ∪ (Ω₂ \ Ω₁) ∪ N := fun x ⟨hxF', hx₁⟩ ↦ by
    rcases hxF' with hxF | hxN
    · by_cases hx₂ : x ∈ Ω₂
      · exact Or.inl (Or.inr ⟨hx₂, hx₁⟩)
      · exact Or.inl (Or.inl ⟨hxF, hx₂⟩)
    · exact Or.inr hxN
  have hvol' : volume (F' \ Ω₁) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hdiff_sub)
    refine ((measure_union_le _ _).trans_lt ?_).ne
    rw [hN0, add_zero]
    exact (measure_union_le _ _).trans_lt (by rw [h21, add_zero]; exact hvol.lt_top)
  refine ⟨F', hF'm, hsub', hFF', hvol', fun hzero' ↦ ?_⟩
  have hback : F \ Ω₂ ⊆ (F' \ Ω₁) ∪ (Ω₁ \ Ω₂) := fun x ⟨hxF, hx₂⟩ ↦ by
    by_cases hx₁ : x ∈ Ω₁
    · exact Or.inr ⟨hx₁, hx₂⟩
    · exact Or.inl ⟨Or.inl hxF, hx₁⟩
  exact measure_mono_null hback (measure_union_null hzero' h12)

/-- Outer-minimality is invariant under modifying a set on a `volume`-null set. -/
theorem IsOuterMinimizing.congr_ae {Ω₁ Ω₂ : Set E} (h₁ : IsOuterMinimizing Ω₁)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : IsOuterMinimizing Ω₂ := by
  refine isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_
  obtain ⟨F', hF'm, hsub', hFF', hvol', _⟩ :=
    exists_measurable_competitor_of_ae_eq hae hF hsub hvol
  calc TauCeti.perimeter volume ⊤ Ω₂
      = TauCeti.perimeter volume ⊤ Ω₁ :=
        (TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae)).symm
    _ ≤ TauCeti.perimeter volume ⊤ F' := h₁.perimeter_le hF'm hsub' hvol'
    _ = TauCeti.perimeter volume ⊤ F :=
        TauCeti.perimeter_congr_ae (ae_restrict_of_ae hFF')

/-- Almost-everywhere equal sets are simultaneously outer-minimizing or non-outer-minimizing. -/
theorem isOuterMinimizing_congr_ae {Ω₁ Ω₂ : Set E} (hae : Ω₁ =ᵐ[volume] Ω₂) :
    IsOuterMinimizing Ω₁ ↔ IsOuterMinimizing Ω₂ :=
  ⟨fun h ↦ h.congr_ae hae, fun h ↦ h.congr_ae hae.symm⟩

/-- Strict outer-minimality is invariant under modifying a set on a `volume`-null set. -/
theorem IsStrictlyOuterMinimizing.congr_ae {Ω₁ Ω₂ : Set E} (h₁ : IsStrictlyOuterMinimizing Ω₁)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : IsStrictlyOuterMinimizing Ω₂ := by
  refine isStrictlyOuterMinimizing_def.mpr ⟨h₁.isOuterMinimizing.congr_ae hae,
    fun F hF hsub hvol hperim ↦ ?_⟩
  obtain ⟨F', hF'm, hsub', hFF', hvol', hzero_imp⟩ :=
    exists_measurable_competitor_of_ae_eq hae hF hsub hvol
  refine hzero_imp (h₁.measure_diff_eq_zero hF'm hsub' hvol' ?_)
  rwa [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hFF'),
    TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae)]

/-- Almost-everywhere equal sets are simultaneously strictly outer-minimizing or not. -/
theorem isStrictlyOuterMinimizing_congr_ae {Ω₁ Ω₂ : Set E} (hae : Ω₁ =ᵐ[volume] Ω₂) :
    IsStrictlyOuterMinimizing Ω₁ ↔ IsStrictlyOuterMinimizing Ω₂ :=
  ⟨fun h ↦ h.congr_ae hae, fun h ↦ h.congr_ae hae.symm⟩

/-- The empty set is outer-minimizing in every finite-dimensional real inner product space. -/
@[simp]
theorem isOuterMinimizing_empty : IsOuterMinimizing (∅ : Set E) := by
  refine isOuterMinimizing_def.mpr fun F _ _ _ ↦ ?_
  simp [TauCeti.perimeter_empty]

/-- In any nontrivial finite-dimensional real inner product space, the empty set is strictly
outer-minimizing: by the sharp isoperimetric inequality, no measurable set of positive finite
volume has zero perimeter. -/
@[simp]
theorem isStrictlyOuterMinimizing_empty [Nontrivial E] :
    IsStrictlyOuterMinimizing (∅ : Set E) := by
  refine isStrictlyOuterMinimizing_def.mpr ⟨isOuterMinimizing_empty,
    fun F hF _ hvol hperim ↦ ?_⟩
  rw [sdiff_empty] at hvol ⊢
  rw [TauCeti.perimeter_empty, nonpos_iff_eq_zero] at hperim
  by_contra hF0
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  have hiso := hF.nullMeasurableSet.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow
    hvol hF0
  rw [hperim, zero_pow hn, nonpos_iff_eq_zero] at hiso
  have hd0 : (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  have hω0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hFpow : volume F ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hF0
  exact mul_ne_zero (mul_ne_zero hd0 hω0) hFpow hiso

/-- Sharpness of `[Nontrivial E]` in `isStrictlyOuterMinimizing_empty`: in a zero-dimensional
space, `univ` has volume `1` and perimeter `0`, so `∅` is not strictly outer-minimizing. -/
theorem not_isStrictlyOuterMinimizing_empty_of_subsingleton [Subsingleton E] :
    ¬ IsStrictlyOuterMinimizing (∅ : Set E) := by
  intro h
  have hvol1 : volume (univ : Set E) = 1 :=
    TauCeti.volume_eq_one_of_subsingleton univ_nonempty
  have h0 := h.measure_diff_eq_zero MeasurableSet.univ (empty_subset _)
    (by rw [sdiff_empty, hvol1]; exact ENNReal.one_ne_top)
    (by rw [TauCeti.perimeter_univ, TauCeti.perimeter_empty])
  rw [sdiff_empty, hvol1] at h0
  exact one_ne_zero h0

/-- The ambient space `univ` is outer-minimizing. -/
@[simp]
theorem isOuterMinimizing_univ : IsOuterMinimizing (univ : Set E) := by
  refine isOuterMinimizing_def.mpr fun F _ hsub _ ↦ ?_
  rw [eq_univ_of_univ_subset hsub]

/-- The ambient space `univ` is strictly outer-minimizing. -/
@[simp]
theorem isStrictlyOuterMinimizing_univ : IsStrictlyOuterMinimizing (univ : Set E) := by
  refine isStrictlyOuterMinimizing_def.mpr ⟨isOuterMinimizing_univ, fun F _ hsub _ _ ↦ ?_⟩
  rw [eq_univ_of_univ_subset hsub, Set.sdiff_self, measure_empty]

end Definitions

/-! ### Bounded-Competitor Equivalence, Symmetries, Submodularity, and `univ` Sharpness -/

section BoundedAndSymmetries

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

private theorem measure_ne_top_of_sdiff_ne_top {Ω F : Set E} (hΩ : volume Ω ≠ ⊤)
    (hdiff : volume (F \ Ω) ≠ ⊤) : volume F ≠ ⊤ := by
  have hcov : F ⊆ Ω ∪ (F \ Ω) := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · exact Or.inr ⟨hx, hxΩ⟩
  exact ne_top_of_le_ne_top
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hΩ.lt_top, hdiff.lt_top⟩)).ne
    (measure_mono hcov)

/-- Every bounded outer-minimizing set has finite De Giorgi perimeter. -/
theorem IsOuterMinimizing.perimeter_lt_top_of_isBounded {Ω : Set E}
    (hΩ : IsOuterMinimizing Ω) (hΩb : IsBounded Ω) :
    TauCeti.perimeter volume ⊤ Ω < ⊤ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩb
  refine (hΩ.perimeter_le measurableSet_closedBall hR ?_).trans_lt
    ((convex_closedBall (0 : E) R).perimeter_lt_top isBounded_closedBall)
  exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset)

/-- For a bounded set `Ω ⊆ E`, outer-minimality against finite-excess competitors
(`volume (F \ Ω) ≠ ⊤`) is equivalent to outer-minimality against bounded-excess competitors
(`IsBounded (F \ Ω)`), via convex ball truncation. -/
theorem isOuterMinimizing_iff_isBounded {Ω : Set E} (hΩb : IsBounded Ω) :
    IsOuterMinimizing Ω ↔
      ∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → IsBounded (F \ Ω) →
        TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F := by
  refine ⟨fun hΩ F hF hsub hFb ↦ ?_, fun hbdd ↦ isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hFb
    exact hΩ.perimeter_le hF hsub
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR))
  · obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩb
    have hΩvol : volume Ω ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR₀)
    have hFvol : volume F ≠ ⊤ := measure_ne_top_of_sdiff_ne_top hΩvol hvol
    let F₀ : Set E := F ∩ closedBall (0 : E) R₀
    have hF₀b : IsBounded (F₀ \ Ω) :=
      (isBounded_closedBall.subset inter_subset_right).subset sdiff_subset
    calc TauCeti.perimeter volume ⊤ Ω
        ≤ TauCeti.perimeter volume ⊤ F₀ :=
          hbdd (hF.inter measurableSet_closedBall) (subset_inter hsub hR₀) hF₀b
      _ ≤ TauCeti.perimeter volume ⊤ F :=
          (convex_closedBall (0 : E) R₀).perimeter_inter_le hF.nullMeasurableSet hFvol

/-- For a bounded set `Ω ⊆ E`, strict outer-minimality against finite-excess competitors is
equivalent to strict outer-minimality against bounded-excess competitors (`IsBounded (F \ Ω)`). -/
theorem isStrictlyOuterMinimizing_iff_isBounded {Ω : Set E} (hΩb : IsBounded Ω) :
    IsStrictlyOuterMinimizing Ω ↔
      (∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → IsBounded (F \ Ω) →
        TauCeti.perimeter volume ⊤ Ω ≤ TauCeti.perimeter volume ⊤ F) ∧
      (∀ ⦃F : Set E⦄, MeasurableSet F → Ω ⊆ F → IsBounded (F \ Ω) →
        TauCeti.perimeter volume ⊤ F ≤ TauCeti.perimeter volume ⊤ Ω → volume (F \ Ω) = 0) := by
  rw [isStrictlyOuterMinimizing_def, isOuterMinimizing_iff_isBounded hΩb]
  refine and_congr_right fun _ ↦ ⟨fun hstrict F hF hsub hFb hperim ↦ ?_,
    fun hstrict F hF hsub hvol hperim ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hFb
    exact hstrict hF hsub
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR)) hperim
  · obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩb
    have hΩvol : volume Ω ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR₀)
    have hFvol : volume F ≠ ⊤ := measure_ne_top_of_sdiff_ne_top hΩvol hvol
    let G : ℕ → Set E := fun k ↦ F ∩ closedBall (0 : E) (R₀ + k)
    have hGzero : ∀ k : ℕ, volume (G k \ Ω) = 0 := fun k ↦ by
      have hRk : R₀ ≤ R₀ + (k : ℝ) := le_add_of_nonneg_right k.cast_nonneg
      have hGm : MeasurableSet (G k) := hF.inter measurableSet_closedBall
      have hGsub : Ω ⊆ G k := subset_inter hsub (hR₀.trans (closedBall_subset_closedBall hRk))
      have hGb : IsBounded (G k \ Ω) :=
        (isBounded_closedBall.subset inter_subset_right).subset sdiff_subset
      have hGperim : TauCeti.perimeter volume ⊤ (G k) ≤ TauCeti.perimeter volume ⊤ Ω :=
        ((convex_closedBall (0 : E) (R₀ + k)).perimeter_inter_le
          hF.nullMeasurableSet hFvol).trans hperim
      exact hstrict hGm hGsub hGb hGperim
    have hcov : F \ Ω ⊆ ⋃ k : ℕ, (G k \ Ω) := fun x ⟨hxF, hxΩ⟩ ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge (‖x‖ - R₀)
      refine mem_iUnion.mpr ⟨k, ⟨hxF, ?_⟩, hxΩ⟩
      rw [mem_closedBall_zero_iff]
      linarith
    exact measure_mono_null hcov (measure_iUnion_null hGzero)

private theorem perimeter_inter_le_of_outerMinimizing {Ω S : Set E}
    (hΩ : IsOuterMinimizing Ω) (hmΩ : NullMeasurableSet Ω volume)
    (hPΩ : TauCeti.perimeter volume ⊤ Ω ≠ ⊤) (hmS : NullMeasurableSet S volume)
    (hvol : volume ((S ∪ Ω) \ Ω) ≠ ⊤) :
    TauCeti.perimeter volume ⊤ (S ∩ Ω) ≤ TauCeti.perimeter volume ⊤ S := by
  have hle := hΩ.perimeter_le_of_nullMeasurableSet (hmS.union hmΩ) subset_union_right hvol
  have hsubm := TauCeti.perimeter_union_add_perimeter_inter_le (Ω := (⊤ : Opens E))
    (hmS.mono Measure.restrict_le_self) (hmΩ.mono Measure.restrict_le_self)
  refine (ENNReal.add_le_add_iff_left hPΩ).mp ?_
  calc TauCeti.perimeter volume ⊤ Ω + TauCeti.perimeter volume ⊤ (S ∩ Ω)
      ≤ TauCeti.perimeter volume ⊤ (S ∪ Ω) + TauCeti.perimeter volume ⊤ (S ∩ Ω) :=
        add_le_add_left hle _
    _ ≤ TauCeti.perimeter volume ⊤ S + TauCeti.perimeter volume ⊤ Ω := hsubm
    _ = TauCeti.perimeter volume ⊤ Ω + TauCeti.perimeter volume ⊤ S := add_comm _ _

/-- Submodular intersection closure: the intersection of two null-measurable outer-minimizing sets
of finite perimeter is outer-minimizing. -/
theorem IsOuterMinimizing.inter {Ω₁ Ω₂ : Set E} (h₁ : IsOuterMinimizing Ω₁)
    (h₂ : IsOuterMinimizing Ω₂) (hm₁ : NullMeasurableSet Ω₁ volume)
    (hm₂ : NullMeasurableSet Ω₂ volume) (hP₁ : TauCeti.perimeter volume ⊤ Ω₁ ≠ ⊤)
    (hP₂ : TauCeti.perimeter volume ⊤ Ω₂ ≠ ⊤) :
    IsOuterMinimizing (Ω₁ ∩ Ω₂) := by
  refine isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_
  have hvol₁ : volume ((F ∪ Ω₁) \ Ω₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol
      (measure_mono fun _ ⟨hxU, hx₁⟩ ↦ ⟨hxU.resolve_right hx₁, fun h ↦ hx₁ h.1⟩)
  have hvol₂ : volume (((F ∩ Ω₁) ∪ Ω₂) \ Ω₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol
      (measure_mono fun _ ⟨hxU, hx₂⟩ ↦ ⟨(hxU.resolve_right hx₂).1, fun h ↦ hx₂ h.2⟩)
  have heq_inter : (F ∩ Ω₁) ∩ Ω₂ = Ω₁ ∩ Ω₂ :=
    Set.ext fun _ ↦ ⟨fun hx ↦ ⟨hx.1.2, hx.2⟩, fun hx ↦ ⟨⟨hsub hx, hx.1⟩, hx.2⟩⟩
  have hstep1 := perimeter_inter_le_of_outerMinimizing h₁ hm₁ hP₁ hF.nullMeasurableSet hvol₁
  have hstep2 := perimeter_inter_le_of_outerMinimizing h₂ hm₂ hP₂
    (hF.nullMeasurableSet.inter hm₁) hvol₂
  rw [heq_inter] at hstep2
  exact hstep2.trans hstep1

/-- Submodular intersection closure for strict outer-minimality: the intersection of two
null-measurable strictly outer-minimizing sets of finite perimeter is strictly outer-minimizing. -/
theorem IsStrictlyOuterMinimizing.inter {Ω₁ Ω₂ : Set E} (h₁ : IsStrictlyOuterMinimizing Ω₁)
    (h₂ : IsStrictlyOuterMinimizing Ω₂) (hm₁ : NullMeasurableSet Ω₁ volume)
    (hm₂ : NullMeasurableSet Ω₂ volume) (hP₁ : TauCeti.perimeter volume ⊤ Ω₁ ≠ ⊤)
    (hP₂ : TauCeti.perimeter volume ⊤ Ω₂ ≠ ⊤) :
    IsStrictlyOuterMinimizing (Ω₁ ∩ Ω₂) := by
  refine isStrictlyOuterMinimizing_def.mpr
    ⟨h₁.isOuterMinimizing.inter h₂.isOuterMinimizing hm₁ hm₂ hP₁ hP₂,
      fun F hF hsub hvol hperim ↦ ?_⟩
  have hP12_lt : TauCeti.perimeter volume ⊤ (Ω₁ ∩ Ω₂) < ⊤ :=
    (TauCeti.perimeter_inter_le (hm₁.mono Measure.restrict_le_self)
      (hm₂.mono Measure.restrict_le_self)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hP₁.lt_top, hP₂.lt_top⟩)
  have hvol₁ : volume ((F ∪ Ω₁) \ Ω₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol
      (measure_mono fun _ ⟨hxU, hx₁⟩ ↦ ⟨hxU.resolve_right hx₁, fun h ↦ hx₁ h.1⟩)
  have hvol₂ : volume (((F ∩ Ω₁) ∪ Ω₂) \ Ω₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol
      (measure_mono fun _ ⟨hxU, hx₂⟩ ↦ ⟨(hxU.resolve_right hx₂).1, fun h ↦ hx₂ h.2⟩)
  have heq_inter : (F ∩ Ω₁) ∩ Ω₂ = Ω₁ ∩ Ω₂ :=
    Set.ext fun _ ↦ ⟨fun hx ↦ ⟨hx.1.2, hx.2⟩, fun hx ↦ ⟨⟨hsub hx, hx.1⟩, hx.2⟩⟩
  have hPF₁_le := perimeter_inter_le_of_outerMinimizing h₁.isOuterMinimizing hm₁ hP₁
    hF.nullMeasurableSet hvol₁
  have hP12_le := perimeter_inter_le_of_outerMinimizing h₂.isOuterMinimizing hm₂ hP₂
    (hF.nullMeasurableSet.inter hm₁) hvol₂
  rw [heq_inter] at hP12_le
  have hPF₁_eq : TauCeti.perimeter volume ⊤ (F ∩ Ω₁) = TauCeti.perimeter volume ⊤ (Ω₁ ∩ Ω₂) :=
    le_antisymm (hPF₁_le.trans hperim) hP12_le
  have hPF_eq : TauCeti.perimeter volume ⊤ F = TauCeti.perimeter volume ⊤ (F ∩ Ω₁) :=
    le_antisymm (hperim.trans hP12_le) hPF₁_le
  have hPF₁_ne_top : TauCeti.perimeter volume ⊤ (F ∩ Ω₁) ≠ ⊤ := by
    rw [hPF₁_eq]; exact hP12_lt.ne
  have hsubm₁ := TauCeti.perimeter_union_add_perimeter_inter_le (Ω := (⊤ : Opens E))
    (hF.nullMeasurableSet.mono Measure.restrict_le_self) (hm₁.mono Measure.restrict_le_self)
  have hsubm₂ := TauCeti.perimeter_union_add_perimeter_inter_le (Ω := (⊤ : Opens E))
    ((hF.nullMeasurableSet.inter hm₁).mono Measure.restrict_le_self)
    (hm₂.mono Measure.restrict_le_self)
  rw [heq_inter] at hsubm₂
  have hPU₁ : TauCeti.perimeter volume ⊤ (F ∪ Ω₁) ≤ TauCeti.perimeter volume ⊤ Ω₁ :=
    (ENNReal.add_le_add_iff_right hPF₁_ne_top).mp
      (hsubm₁.trans_eq (by rw [hPF_eq, add_comm]))
  have hPU₂ : TauCeti.perimeter volume ⊤ ((F ∩ Ω₁) ∪ Ω₂) ≤ TauCeti.perimeter volume ⊤ Ω₂ :=
    (ENNReal.add_le_add_iff_right hP12_lt.ne).mp
      (hsubm₂.trans_eq (by rw [hPF₁_eq, add_comm]))
  have hz₁ := h₁.measure_diff_eq_zero_of_nullMeasurableSet (hF.nullMeasurableSet.union hm₁)
    subset_union_right hvol₁ hPU₁
  have hz₂ := h₂.measure_diff_eq_zero_of_nullMeasurableSet
    ((hF.nullMeasurableSet.inter hm₁).union hm₂) subset_union_right hvol₂ hPU₂
  have hcov : F \ (Ω₁ ∩ Ω₂) ⊆ ((F ∪ Ω₁) \ Ω₁) ∪ (((F ∩ Ω₁) ∪ Ω₂) \ Ω₂) := fun x ⟨hxF, hx12⟩ ↦ by
    by_cases hx₁ : x ∈ Ω₁
    · exact Or.inr ⟨Or.inl ⟨hxF, hx₁⟩, fun hx₂ ↦ hx12 ⟨hx₁, hx₂⟩⟩
    · exact Or.inl ⟨Or.inl hxF, hx₁⟩
  exact measure_mono_null hcov (measure_union_null hz₁ hz₂)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
private theorem affineIsometryEquiv_image_eq_preimage_symm (e : E ≃ᵃⁱ[ℝ] E') (s : Set E) :
    e '' s = e.symm ⁻¹' s := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
private theorem affineIsometryEquiv_image_preimage_sdiff (e : E ≃ᵃⁱ[ℝ] E') (F : Set E')
    (Ω : Set E) :
    e '' ((e ⁻¹' F) \ Ω) = F \ (e '' Ω) := by
  ext y
  exact ⟨fun ⟨x, ⟨hxF, hxΩ⟩, hxy⟩ ↦
      ⟨hxy ▸ hxF, fun ⟨z, hzΩ, hzy⟩ ↦ hxΩ (e.injective (hzy.trans hxy.symm) ▸ hzΩ)⟩,
    fun ⟨hyF, hyΩ⟩ ↦ ⟨e.symm y, ⟨by simpa using hyF,
      fun hxΩ ↦ hyΩ ⟨e.symm y, hxΩ, e.apply_symm_apply y⟩⟩, e.apply_symm_apply y⟩⟩

private theorem perimeter_affineIsometryEquiv_image (e : E ≃ᵃⁱ[ℝ] E') (s : Set E) :
    TauCeti.perimeter volume ⊤ (e '' s) = TauCeti.perimeter volume ⊤ s := by
  have hdom : Opens.comap ⟨e.symm, e.symm.continuous⟩ (⊤ : Opens E) = (⊤ : Opens E') := by
    ext x
    simp
  rw [affineIsometryEquiv_image_eq_preimage_symm, ← hdom]
  exact e.symm.perimeter_comap e.symm.measurePreserving e.symm.symm.continuous.measurable

private theorem volume_affineIsometryEquiv_image (e : E ≃ᵃⁱ[ℝ] E') (s : Set E) :
    volume (e '' s) = volume s := by
  have hemb : MeasurableEmbedding (e.symm : E' → E) := by
    simpa using e.symm.toHomeomorph.measurableEmbedding
  rw [affineIsometryEquiv_image_eq_preimage_symm, ← hemb.map_apply volume s,
    e.symm.measurePreserving.map_eq]

/-- Affine isometries between finite-dimensional real inner product spaces preserve
outer-minimality. -/
theorem IsOuterMinimizing.affineIsometryEquiv_image {Ω : Set E}
    (hΩ : IsOuterMinimizing Ω) (e : E ≃ᵃⁱ[ℝ] E') :
    IsOuterMinimizing (e '' Ω) := by
  refine isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_
  have hvol₀ : volume ((e ⁻¹' F) \ Ω) ≠ ⊤ := by
    rwa [← volume_affineIsometryEquiv_image e, affineIsometryEquiv_image_preimage_sdiff]
  have hle := hΩ.perimeter_le (e.continuous.measurable hF) (image_subset_iff.mp hsub) hvol₀
  rw [perimeter_affineIsometryEquiv_image e Ω]
  calc TauCeti.perimeter volume ⊤ Ω
      ≤ TauCeti.perimeter volume ⊤ (e ⁻¹' F) := hle
    _ = TauCeti.perimeter volume ⊤ (e '' (e ⁻¹' F)) :=
        (perimeter_affineIsometryEquiv_image e (e ⁻¹' F)).symm
    _ = TauCeti.perimeter volume ⊤ F := by rw [e.surjective.image_preimage F]

@[simp, grind =]
theorem isOuterMinimizing_affineIsometryEquiv_image_iff {Ω : Set E} (e : E ≃ᵃⁱ[ℝ] E') :
    IsOuterMinimizing (e '' Ω) ↔ IsOuterMinimizing Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affineIsometryEquiv_image e⟩
  convert h.affineIsometryEquiv_image e.symm using 1
  ext x
  simp

/-- Affine isometries between finite-dimensional real inner product spaces preserve strict
outer-minimality. -/
theorem IsStrictlyOuterMinimizing.affineIsometryEquiv_image {Ω : Set E}
    (hΩ : IsStrictlyOuterMinimizing Ω) (e : E ≃ᵃⁱ[ℝ] E') :
    IsStrictlyOuterMinimizing (e '' Ω) := by
  refine isStrictlyOuterMinimizing_def.mpr
    ⟨hΩ.isOuterMinimizing.affineIsometryEquiv_image e, fun F hF hsub hvol hperim ↦ ?_⟩
  have hvol₀ : volume ((e ⁻¹' F) \ Ω) ≠ ⊤ := by
    rwa [← volume_affineIsometryEquiv_image e, affineIsometryEquiv_image_preimage_sdiff]
  have hperim₀ : TauCeti.perimeter volume ⊤ (e ⁻¹' F) ≤ TauCeti.perimeter volume ⊤ Ω := by
    rw [← perimeter_affineIsometryEquiv_image e (e ⁻¹' F), e.surjective.image_preimage F,
      ← perimeter_affineIsometryEquiv_image e Ω]
    exact hperim
  rw [← affineIsometryEquiv_image_preimage_sdiff e F Ω, volume_affineIsometryEquiv_image]
  exact hΩ.measure_diff_eq_zero (e.continuous.measurable hF) (image_subset_iff.mp hsub) hvol₀
    hperim₀

@[simp, grind =]
theorem isStrictlyOuterMinimizing_affineIsometryEquiv_image_iff {Ω : Set E}
    (e : E ≃ᵃⁱ[ℝ] E') :
    IsStrictlyOuterMinimizing (e '' Ω) ↔ IsStrictlyOuterMinimizing Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affineIsometryEquiv_image e⟩
  convert h.affineIsometryEquiv_image e.symm using 1
  ext x
  simp

private theorem perimeter_smul_eq {r : ℝ} (hr : 0 < r) (s : Set E) :
    TauCeti.perimeter volume ⊤ (r • s) =
      ENNReal.ofReal (r⁻¹ / (r⁻¹) ^ finrank ℝ E) * TauCeti.perimeter volume ⊤ s := by
  rw [← preimage_smul_inv₀ hr.ne']
  have h := TauCeti.perimeter_preimage_smul (E := E) (μ := volume) (V := ⊤) (Ω := ⊤)
    (r := r⁻¹) (s := s) (mapsTo_univ _ _) (mapsTo_univ _ _)
  rwa [abs_of_pos (inv_pos.mpr hr)] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_preimage_smul_eq {r : ℝ} (hr : r ≠ 0) (F : Set E) :
    r • ((r • ·) ⁻¹' F) = F :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨r⁻¹ • y, by simpa [smul_inv_smul₀ hr] using hy, smul_inv_smul₀ hr y⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_preimage_sdiff_eq {r : ℝ} (hr : r ≠ 0) (F Ω : Set E) :
    r • (((r • ·) ⁻¹' F) \ Ω) = F \ (r • Ω) :=
  Set.ext fun y ↦
    ⟨fun ⟨x, ⟨hxF, hxΩ⟩, hxy⟩ ↦
        ⟨hxy ▸ hxF, fun ⟨z, hzΩ, hzy⟩ ↦
          hxΩ (smul_right_injective E hr (hzy.trans hxy.symm) ▸ hzΩ)⟩,
      fun ⟨hyF, hyΩ⟩ ↦ ⟨r⁻¹ • y, ⟨by simpa [smul_inv_smul₀ hr] using hyF,
        fun hxΩ ↦ hyΩ ⟨r⁻¹ • y, hxΩ, smul_inv_smul₀ hr y⟩⟩, smul_inv_smul₀ hr y⟩⟩

/-- Positive dilations preserve outer-minimality. -/
theorem IsOuterMinimizing.smul {Ω : Set E} (hΩ : IsOuterMinimizing Ω) {r : ℝ} (hr : 0 < r) :
    IsOuterMinimizing (r • Ω) := by
  refine isOuterMinimizing_def.mpr fun F hF hsub hvol ↦ ?_
  let F₀ : Set E := (r • ·) ⁻¹' F
  have hfac0 : ENNReal.ofReal |r ^ finrank ℝ E| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hr.ne'))).ne'
  have hvol₀ : volume (F₀ \ Ω) ≠ ⊤ := fun htop ↦ hvol <| by
    rw [← smul_preimage_sdiff_eq hr.ne' F Ω, volume.addHaar_smul, htop, ENNReal.mul_top hfac0]
  rw [perimeter_smul_eq hr Ω, ← smul_preimage_smul_eq hr.ne' F, perimeter_smul_eq hr F₀]
  exact mul_le_mul_right
    (hΩ.perimeter_le ((measurable_const_smul r) hF) (fun x hx ↦ hsub ⟨x, hx, rfl⟩) hvol₀) _

/-- Positive dilation invariance of outer-minimality. -/
theorem isOuterMinimizing_smul_iff {Ω : Set E} {r : ℝ} (hr : 0 < r) :
    IsOuterMinimizing (r • Ω) ↔ IsOuterMinimizing Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hr⟩
  convert h.smul (inv_pos.mpr hr) using 1
  rw [inv_smul_smul₀ hr.ne']

/-- Positive dilations preserve strict outer-minimality. -/
theorem IsStrictlyOuterMinimizing.smul {Ω : Set E} (hΩ : IsStrictlyOuterMinimizing Ω) {r : ℝ}
    (hr : 0 < r) :
    IsStrictlyOuterMinimizing (r • Ω) := by
  refine isStrictlyOuterMinimizing_def.mpr ⟨hΩ.isOuterMinimizing.smul hr,
    fun F hF hsub hvol hperim ↦ ?_⟩
  let F₀ : Set E := (r • ·) ⁻¹' F
  have hfac0 : ENNReal.ofReal |r ^ finrank ℝ E| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero _ hr.ne'))).ne'
  have hvol₀ : volume (F₀ \ Ω) ≠ ⊤ := fun htop ↦ hvol <| by
    rw [← smul_preimage_sdiff_eq hr.ne' F Ω, volume.addHaar_smul, htop, ENNReal.mul_top hfac0]
  have hc0 : ENNReal.ofReal (r⁻¹ / (r⁻¹) ^ finrank ℝ E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hperim₀ : TauCeti.perimeter volume ⊤ F₀ ≤ TauCeti.perimeter volume ⊤ Ω := by
    rw [← smul_preimage_smul_eq hr.ne' F, perimeter_smul_eq hr F₀, perimeter_smul_eq hr Ω]
      at hperim
    exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp hperim
  rw [← smul_preimage_sdiff_eq hr.ne' F Ω, volume.addHaar_smul,
    hΩ.measure_diff_eq_zero ((measurable_const_smul r) hF)
      (fun x hx ↦ hsub ⟨x, hx, rfl⟩) hvol₀ hperim₀,
    mul_zero]

/-- Positive dilation invariance of strict outer-minimality. -/
theorem isStrictlyOuterMinimizing_smul_iff {Ω : Set E} {r : ℝ} (hr : 0 < r) :
    IsStrictlyOuterMinimizing (r • Ω) ↔ IsStrictlyOuterMinimizing Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hr⟩
  convert h.smul (inv_pos.mpr hr) using 1
  rw [inv_smul_smul₀ hr.ne']

/-- In positive dimension, every open ball of positive radius has strictly positive perimeter, so
the measurable ambient competitor `univ ⊇ ball c r` has strictly smaller perimeter `0 < P(ball c r)`
— witnessing that the finiteness condition `volume (F \ Ω) ≠ ⊤` in `IsOuterMinimizing` cannot be
dropped. -/
theorem perimeter_univ_lt_perimeter_ball (hn : 1 ≤ finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    TauCeti.perimeter volume ⊤ (univ : Set E) < TauCeti.perimeter volume ⊤ (ball c r) := by
  rw [TauCeti.perimeter_univ, TauCeti.perimeter_ball hr, pos_iff_ne_zero]
  have hd0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hω0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume (0 : E) zero_lt_one).ne'
  exact mul_ne_zero (mul_ne_zero hd0 hr0) hω0

/-- In positive dimension, `univ ⊇ closedBall c r` (`r > 0`) is measurable with strictly smaller
perimeter `P(univ) = 0 < P(closedBall c r)`, showing that `volume (F \ Ω) ≠ ⊤` cannot be dropped
from `IsOuterMinimizing`. -/
theorem perimeter_univ_lt_perimeter_closedBall (hn : 1 ≤ finrank ℝ E) (c : E) {r : ℝ}
    (hr : 0 < r) :
    TauCeti.perimeter volume ⊤ (univ : Set E) < TauCeti.perimeter volume ⊤ (closedBall c r) := by
  rw [TauCeti.perimeter_closedBall hr, ← TauCeti.perimeter_ball (c := c) hr]
  exact perimeter_univ_lt_perimeter_ball hn c hr

end BoundedAndSymmetries

/-! ### Convex Sets, Euclidean Balls, 1D Sharpness, and Non-Outer-Minimizing Spherical Shells -/

section ConvexBallsAndShells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite-volume convex sets are outer-minimizing**: every convex subset `Ω ⊆ E` with
`volume Ω ≠ ⊤` satisfies `IsOuterMinimizing Ω`. -/
theorem _root_.Convex.isOuterMinimizing {Ω : Set E} (hΩ : Convex ℝ Ω) (hvol : volume Ω ≠ ⊤) :
    TauCeti.PDE.IsOuterMinimizing Ω :=
  TauCeti.PDE.isOuterMinimizing_def.mpr fun _ hF hsub hdiff ↦
    hΩ.perimeter_le_of_subset hsub hF.nullMeasurableSet
      (TauCeti.PDE.measure_ne_top_of_sdiff_ne_top hvol hdiff)

/-- Every bounded convex subset of a finite-dimensional real inner product space is
outer-minimizing. -/
theorem _root_.Convex.isOuterMinimizing_of_isBounded {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hΩb : IsBounded Ω) : TauCeti.PDE.IsOuterMinimizing Ω := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩb
  exact hΩ.isOuterMinimizing (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR))

/-- Every convex compact smooth-boundary domain `Ω ⊆ ℝⁿ` is outer-minimizing. -/
theorem IsCompactSmoothDomain.isOuterMinimizing_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hconv : Convex ℝ Ω) :
    IsOuterMinimizing Ω :=
  hconv.isOuterMinimizing_of_isBounded hΩ.isBounded

/-- Every open Euclidean ball in a finite-dimensional real inner product space is
outer-minimizing (in all dimensions, and for all radii). -/
theorem isOuterMinimizing_ball (c : E) (r : ℝ) : IsOuterMinimizing (ball c r) :=
  (convex_ball c r).isOuterMinimizing measure_ball_lt_top.ne

/-- Every closed Euclidean ball in a finite-dimensional real inner product space is
outer-minimizing (in all dimensions, and for all radii). -/
theorem isOuterMinimizing_closedBall (c : E) (r : ℝ) : IsOuterMinimizing (closedBall c r) :=
  (convex_closedBall c r).isOuterMinimizing measure_closedBall_lt_top.ne

/-- **Strict outer-minimality of open Euclidean balls** (`dim E ≥ 2`): for every `c : E` and
`r > 0`, `ball c r` is strictly outer-minimizing, by equality characterization in the sharp
Euclidean De Giorgi isoperimetric inequality. -/
theorem isStrictlyOuterMinimizing_ball (hn : 2 ≤ finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsStrictlyOuterMinimizing (ball c r) := by
  refine isStrictlyOuterMinimizing_def.mpr ⟨isOuterMinimizing_ball c r,
    fun F hF hsub hdiff hperim ↦ ?_⟩
  set d := finrank ℝ E
  have hd0 : d ≠ 0 := by omega
  have hF_eq : volume F = volume (ball c r) + volume (F \ ball c r) := by
    have hunion : ball c r ∪ (F \ ball c r) = F := union_sdiff_cancel hsub
    conv_lhs => rw [← hunion]
    exact measure_union disjoint_sdiff_self_right (hF.diff measurableSet_ball)
  have hF_ne_top : volume F ≠ ⊤ := by
    rw [hF_eq]
    exact (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hdiff.lt_top⟩).ne
  have hB_pos : 0 < volume (ball c r) := measure_ball_pos volume c hr
  have hF_ne_zero : volume F ≠ 0 := (hB_pos.trans_le (measure_mono hsub)).ne'
  have hiso : (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) * volume F ^ (d - 1) ≤
      (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) * volume (ball c r) ^ (d - 1) := by
    calc (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) * volume F ^ (d - 1)
        ≤ TauCeti.perimeter volume ⊤ F ^ d :=
          hF.nullMeasurableSet.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow
            hF_ne_top hF_ne_zero
      _ ≤ TauCeti.perimeter volume ⊤ (ball c r) ^ d := pow_le_pow_left₀ zero_le hperim d
      _ = (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) * volume (ball c r) ^ (d - 1) :=
          TauCeti.perimeter_ball_pow hd0 hr
  by_contra hne
  have hlt_vol : volume (ball c r) < volume F := by
    rw [hF_eq]
    exact ENNReal.lt_add_right measure_ball_lt_top.ne hne
  have hlt_real : (volume (ball c r)).toReal < (volume F).toReal :=
    (ENNReal.toReal_lt_toReal measure_ball_lt_top.ne hF_ne_top).mpr hlt_vol
  have hlt_pow_real : (volume (ball c r)).toReal ^ (d - 1) < (volume F).toReal ^ (d - 1) :=
    pow_lt_pow_left₀ hlt_real ENNReal.toReal_nonneg (by omega)
  have hlt_pow : volume (ball c r) ^ (d - 1) < volume F ^ (d - 1) := by
    rw [← ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top measure_ball_lt_top.ne)
      (ENNReal.pow_ne_top hF_ne_top), ENNReal.toReal_pow, ENNReal.toReal_pow]
    exact hlt_pow_real
  have hC0 : (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd0))
      (measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hCtop : (d : ℝ≥0∞) ^ d * volume (ball (0 : E) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)) measure_ball_lt_top.ne
  exact hlt_pow.not_ge ((ENNReal.mul_le_mul_iff_right hC0 hCtop).mp hiso)

/-- **Strict outer-minimality of closed Euclidean balls** (`dim E ≥ 2`): for every `c : E` and
`r > 0`, `closedBall c r` is strictly outer-minimizing. -/
theorem isStrictlyOuterMinimizing_closedBall (hn : 2 ≤ finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsStrictlyOuterMinimizing (closedBall c r) :=
  (isStrictlyOuterMinimizing_ball hn c hr).congr_ae
    (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr.ne').symm

/-- **1D sharpness for strict outer-minimality of balls**: in a `1`-dimensional real inner product
space, every nonempty bounded open interval `ball c r` (`r > 0`) has constant perimeter independent
of `r`, so `F := ball c (2 * r)` has the same perimeter and positive excess measure. -/
theorem not_isStrictlyOuterMinimizing_ball_of_finrank_eq_one (hn : finrank ℝ E = 1) (c : E)
    {r : ℝ} (hr : 0 < r) :
    ¬ IsStrictlyOuterMinimizing (ball c r) := by
  intro h
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by rw [hn]; exact zero_lt_one)
  have h2r : 0 < 2 * r := by positivity
  have hsub : ball c r ⊆ ball c (2 * r) := ball_subset_ball (by linarith)
  have hperim_eq : TauCeti.perimeter volume ⊤ (ball c (2 * r)) =
      TauCeti.perimeter volume ⊤ (ball c r) := by
    rw [TauCeti.perimeter_ball h2r, TauCeti.perimeter_ball hr, hn]
    simp
  have hzero := h.measure_diff_eq_zero measurableSet_ball hsub
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)) hperim_eq.le
  have hlt : volume (ball c r) < volume (ball c (2 * r)) :=
    (volume.addHaar_ball_lt_addHaar_ball_iff c hr.le).mpr (by linarith)
  have hunion : ball c r ∪ (ball c (2 * r) \ ball c r) = ball c (2 * r) :=
    union_sdiff_cancel hsub
  have hvol_le : volume (ball c (2 * r)) ≤ volume (ball c r) := by
    calc volume (ball c (2 * r))
        = volume (ball c r ∪ (ball c (2 * r) \ ball c r)) := by rw [hunion]
      _ ≤ volume (ball c r) + volume (ball c (2 * r) \ ball c r) := measure_union_le _ _
      _ = volume (ball c r) := by rw [hzero, add_zero]
  exact hlt.not_ge hvol_le

/-- In a `1`-dimensional real inner product space, every closed ball `closedBall c r` of positive
radius `r > 0` is outer-minimizing yet not strictly outer-minimizing. -/
theorem not_isStrictlyOuterMinimizing_closedBall_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (c : E) {r : ℝ} (hr : 0 < r) :
    ¬ IsStrictlyOuterMinimizing (closedBall c r) :=
  fun h ↦ not_isStrictlyOuterMinimizing_ball_of_finrank_eq_one hn c hr
    (h.congr_ae (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr.ne'))

/-- Concrete 1D sharpness witness: the unit open ball in `EuclideanSpace ℝ (Fin 1)` is
outer-minimizing (`isOuterMinimizing_ball`) yet not strictly outer-minimizing. -/
theorem not_isStrictlyOuterMinimizing_ball_euclideanSpace_one :
    ¬ IsStrictlyOuterMinimizing (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  not_isStrictlyOuterMinimizing_ball_of_finrank_eq_one (finrank_euclideanSpace_fin (n := 1))
    0 zero_lt_one

/-- De Giorgi perimeter of the concentric spherical shell `closedBall c r₂ \ ball c r₁`
(`n ≥ 2`, `0 < r₁ < r₂`): its perimeter equals the sum of the perimeters of the outer and inner
balls. -/
theorem perimeter_annulus {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    TauCeti.perimeter volume ⊤ (closedBall c r₂ \ ball c r₁) =
      TauCeti.perimeter volume ⊤ (closedBall c r₂) +
        TauCeti.perimeter volume ⊤ (closedBall c r₁) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hB₁ := isCompactSmoothDomain_closedBall c hr₁
  have hB₂ := isCompactSmoothDomain_closedBall c hr₂
  rw [perimeter_eq_surfaceMeasure hn (isCompactSmoothDomain_annulus c hr₁ hr),
    surfaceMeasure_annulus c hr₁ hr, FunLike.coe_add, Pi.add_apply,
    ← interior_closedBall_eq_ball (by omega) c hr₂,
    ← interior_closedBall_eq_ball (by omega) c hr₁,
    ← perimeter_eq_surfaceMeasure hn hB₂, ← perimeter_eq_surfaceMeasure hn hB₁]

/-- **Spherical shells are not outer-minimizing** (`n ≥ 2`, `0 < r₁ < r₂`): filling the inner
cavity via `F := closedBall c r₂` strictly decreases perimeter while adding finite volume
`volume (ball c r₁) < ⊤`. -/
theorem not_isOuterMinimizing_annulus {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsOuterMinimizing (closedBall c r₂ \ ball c r₁) := by
  intro h
  have hle := h.perimeter_le measurableSet_closedBall sdiff_subset
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset))
  rw [perimeter_annulus hn c hr₁ hr] at hle
  have hP₂_ne_top : TauCeti.perimeter volume ⊤ (closedBall c r₂) ≠ ⊤ :=
    ((convex_closedBall c r₂).perimeter_lt_top isBounded_closedBall).ne
  have hP₁_ne_zero : TauCeti.perimeter volume ⊤ (closedBall c r₁) ≠ 0 := by
    have hpos := perimeter_univ_lt_perimeter_closedBall
      (by rw [finrank_euclideanSpace_fin]; omega) c hr₁
    rw [TauCeti.perimeter_univ] at hpos
    exact hpos.ne'
  exact (ENNReal.lt_add_right hP₂_ne_top hP₁_ne_zero).not_ge hle

/-- Spherical shells are not strictly outer-minimizing (`n ≥ 2`, `0 < r₁ < r₂`). -/
theorem not_isStrictlyOuterMinimizing_annulus {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ¬ IsStrictlyOuterMinimizing (closedBall c r₂ \ ball c r₁) :=
  fun h ↦ not_isOuterMinimizing_annulus hn c hr₁ hr h.isOuterMinimizing

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`): there exists a nonempty compact
smooth-boundary domain that is strictly outer-minimizing, and there exists a nonempty compact
smooth-boundary domain that is not outer-minimizing. -/
theorem exists_isCompactSmoothDomain_strictly_and_not_outerMinimizing {n : ℕ} (hn : 2 ≤ n) :
    (∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ IsStrictlyOuterMinimizing Ω) ∧
    (∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ ¬ IsOuterMinimizing Ω) := by
  refine ⟨⟨closedBall 0 1, nonempty_closedBall.mpr zero_le_one,
      isCompactSmoothDomain_closedBall 0 zero_lt_one,
      isStrictlyOuterMinimizing_closedBall (by rw [finrank_euclideanSpace_fin]; exact hn)
        0 zero_lt_one⟩,
    ⟨closedBall 0 2 \ ball 0 1, ?_,
      isCompactSmoothDomain_annulus 0 zero_lt_one one_lt_two,
      not_isOuterMinimizing_annulus hn 0 zero_lt_one one_lt_two⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 2
  have he₀ : ‖e₀‖ = 2 := by simp [e₀]
  exact ⟨e₀, by rw [mem_closedBall_zero_iff, he₀], by rw [mem_ball_zero_iff, he₀]; norm_num⟩

end ConvexBallsAndShells

end TauCeti.PDE
