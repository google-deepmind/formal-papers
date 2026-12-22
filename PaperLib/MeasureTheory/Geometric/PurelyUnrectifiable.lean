module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Purely Unrectifiable Sets, Federer Decomposition, and Rectifiable Measures

A subset `U` of an extended metric Borel space `X` is purely `k`-unrectifiable
(`MeasureTheory.PurelyUnrectifiable k U`) if every countably `k`-rectifiable subset `R` of `X`
intersects `U` in a `μHE[k]`-null set (`μHE[k] (U ∩ R) = 0`). Dually, a Borel measure `μ` on `X` is
countably `k`-rectifiable (`MeasureTheory.IsRectifiableMeasure k μ`) if `μ ≪ μHE[k]` and `μ`
concentrates on a countably `k`-rectifiable set `M` (`μ Mᶜ = 0`).

This module establishes single-patch and global Lipschitz characterizations of pure
`k`-unrectifiability, set-theoretic and bi-Lipschitz/isometric invariance, endpoint dimension
characterizations (`k = 0` and `k = finrank ℝ E`), Borel measurable rectifiable hulls in complete
spaces, Federer's canonical rectifiable–unrectifiable decomposition and its essential uniqueness,
and closure properties and planar Euclidean witnesses for countably `k`-rectifiable measures.

## Main declarations

- `MeasureTheory.PurelyUnrectifiable`, `MeasureTheory.IsRectifiableMeasure`: purely
  `k`-unrectifiable sets and countably `k`-rectifiable Borel measures.
- `MeasureTheory.purelyUnrectifiable_iff_forall_lipschitzWith`,
  `MeasureTheory.purelyUnrectifiable_iff_forall_lipschitzOnWith`,
  `MeasureTheory.purelyUnrectifiable_iff_forall_lipschitzWith_univ`: single-patch and global
  Lipschitz characterizations of pure `k`-unrectifiability.
- `MeasureTheory.PurelyUnrectifiable.of_null`, `MeasureTheory.PurelyUnrectifiable.empty`,
  `MeasureTheory.PurelyUnrectifiable.measure_eq_zero_of_countablyRectifiable`,
  `MeasureTheory.PurelyUnrectifiable.mono`, `MeasureTheory.PurelyUnrectifiable.congr`,
  `MeasureTheory.PurelyUnrectifiable.iUnion`, `BiLipschitzOnWith.purelyUnrectifiable_image_iff`,
  `BiLipschitzWith.purelyUnrectifiable_image_iff`, `Isometry.purelyUnrectifiable_image_iff`,
  `MeasureTheory.purelyUnrectifiable_zero_iff`, `MeasureTheory.purelyUnrectifiable_finrank_iff`:
  orthogonality, closure, bi-Lipschitz invariance, and endpoint dimensions.
- `MeasureTheory.exists_measurableSet_countablyRectifiable_superset`: Borel measurable countably
  `k`-rectifiable hulls in complete extended metric spaces.
- `MeasureTheory.exists_measurableSet_rectifiable_unrectifiable_sdiff`,
  `MeasureTheory.exists_measurableSet_rectifiable_unrectifiable_sdiff_of_iUnion`,
  `MeasureTheory.exists_rectifiable_purelyUnrectifiable_union`,
  `MeasureTheory.exists_rectifiable_purelyUnrectifiable_of_iUnion`,
  `MeasureTheory.measure_symmDiff_eq_zero_of_rectifiable_purelyUnrectifiable`: Federer's canonical
  rectifiable–unrectifiable decomposition and its essential uniqueness.
- `MeasureTheory.IsRectifiableMeasure.zero`, `MeasureTheory.IsRectifiableMeasure.smul`,
  `MeasureTheory.IsRectifiableMeasure.restrict`, `MeasureTheory.IsRectifiableMeasure.sum`,
  `MeasureTheory.isRectifiableMeasure_restrict_euclideanHausdorffMeasure`,
  `MeasureTheory.planarUnitSegment`,
  `MeasureTheory.isRectifiableMeasure_restrict_planarUnitSegment`,
  `MeasureTheory.not_isRectifiableMeasure_volume_euclideanSpace_fin_two`: closure properties and
  Euclidean witnesses for countably `k`-rectifiable measures.

## References

* Michael Dymond, Olga Maleva, *Extreme non-differentiability of typical Lipschitz mappings*,
  arXiv:2504.04117 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology MeasureTheory Measure Module
open scoped NNReal ENNReal

namespace MeasureTheory

section Defs

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subset `U` of an extended metric Borel space `X` is purely `k`-unrectifiable if every
countably `k`-rectifiable subset `R` of `X` meets `U` in a `μHE[k]`-null set. -/
def PurelyUnrectifiable (k : ℕ) (U : Set X) : Prop :=
  ∀ ⦃R : Set X⦄, TauCeti.CountablyRectifiable k R → μHE[k] (U ∩ R) = 0

/-- A Borel measure `μ` on an extended metric Borel space `X` is countably `k`-rectifiable if `μ`
is absolutely continuous with respect to `μHE[k]` and concentrates on a countably `k`-rectifiable
subset `M` (`μ Mᶜ = 0`). -/
def IsRectifiableMeasure (k : ℕ) (μ : Measure X) : Prop :=
  μ ≪ μHE[k] ∧ ∃ M : Set X, TauCeti.CountablyRectifiable k M ∧ μ Mᶜ = 0

section BasicAPI

variable {k : ℕ} {U R : Set X} {μ : Measure X}

/-- Definitional unfolding of `MeasureTheory.PurelyUnrectifiable`. -/
theorem purelyUnrectifiable_def :
    PurelyUnrectifiable k U =
      (∀ ⦃R : Set X⦄, TauCeti.CountablyRectifiable k R → μHE[k] (U ∩ R) = 0) := rfl

/-- Characterization of `MeasureTheory.PurelyUnrectifiable` by `μHE[k]`-null intersections with all
countably `k`-rectifiable sets. -/
@[grind =]
theorem purelyUnrectifiable_iff :
    PurelyUnrectifiable k U ↔
      ∀ ⦃R : Set X⦄, TauCeti.CountablyRectifiable k R → μHE[k] (U ∩ R) = 0 := Iff.rfl

/-- A purely `k`-unrectifiable set meets every countably `k`-rectifiable set in a `μHE[k]`-null
set. -/
theorem PurelyUnrectifiable.measure_inter_eq_zero (hU : PurelyUnrectifiable k U)
    (hR : TauCeti.CountablyRectifiable k R) : μHE[k] (U ∩ R) = 0 := hU hR

/-- Symmetric intersection form of `MeasureTheory.PurelyUnrectifiable.measure_inter_eq_zero`. -/
theorem PurelyUnrectifiable.measure_inter_eq_zero' (hU : PurelyUnrectifiable k U)
    (hR : TauCeti.CountablyRectifiable k R) : μHE[k] (R ∩ U) = 0 :=
  inter_comm R U ▸ hU hR

/-- Definitional unfolding of `MeasureTheory.IsRectifiableMeasure`. -/
theorem isRectifiableMeasure_def :
    IsRectifiableMeasure k μ =
      (μ ≪ μHE[k] ∧ ∃ M : Set X, TauCeti.CountablyRectifiable k M ∧ μ Mᶜ = 0) := rfl

/-- Characterization of `MeasureTheory.IsRectifiableMeasure` by absolute continuity with respect to
`μHE[k]` and concentration on a countably `k`-rectifiable set. -/
@[grind =]
theorem isRectifiableMeasure_iff :
    IsRectifiableMeasure k μ ↔
      μ ≪ μHE[k] ∧ ∃ M : Set X, TauCeti.CountablyRectifiable k M ∧ μ Mᶜ = 0 := Iff.rfl

/-- Every countably `k`-rectifiable measure is absolutely continuous with respect to `μHE[k]`. -/
theorem IsRectifiableMeasure.absolutelyContinuous_euclideanHausdorffMeasure
    (hμ : IsRectifiableMeasure k μ) : μ ≪ μHE[k] := hμ.1

/-- Every countably `k`-rectifiable measure concentrates on a countably `k`-rectifiable set. -/
theorem IsRectifiableMeasure.exists_countablyRectifiable (hμ : IsRectifiableMeasure k μ) :
    ∃ M : Set X, TauCeti.CountablyRectifiable k M ∧ μ Mᶜ = 0 := hμ.2

end BasicAPI

end Defs

/-! ### Lipschitz Characterizations, Closure Properties, and Endpoint Dimensions -/

section Characterizations

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {k : ℕ} {U V S : Set X}

/-- Single Lipschitz-patch characterization: `U` is purely `k`-unrectifiable if and only if
`μHE[k] (U ∩ range f) = 0` for every subset `A` of `EuclideanSpace ℝ (Fin k)` and every Lipschitz
map `f : A → X`. -/
theorem purelyUnrectifiable_iff_forall_lipschitzWith :
    PurelyUnrectifiable k U ↔
      ∀ (A : Set (EuclideanSpace ℝ (Fin k))) (f : A → X) (K : ℝ≥0),
        LipschitzWith K f → μHE[k] (U ∩ range f) = 0 := by
  refine ⟨fun hU A f _ hf ↦ hU (.of_lipschitzWith hf), fun h R hR ↦ ?_⟩
  obtain ⟨A, f, hf, hcover⟩ := TauCeti.countablyRectifiable_iff.mp hR
  choose K hK using hf
  have hsub : U ∩ R ⊆ (R \ ⋃ i, range (f i)) ∪ ⋃ i, (U ∩ range (f i)) := by
    rintro x ⟨hxU, hxR⟩
    by_cases hx : x ∈ ⋃ i, range (f i)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx; exact Or.inr (mem_iUnion.mpr ⟨i, hxU, hxi⟩)
    · exact Or.inl ⟨hxR, hx⟩
  exact measure_mono_null hsub
    (measure_union_null hcover (measure_iUnion_null fun i ↦ h (A i) (f i) (K i) (hK i)))

/-- Subset-Lipschitz characterization: `U` is purely `k`-unrectifiable if and only if
`μHE[k] (U ∩ f '' A) = 0` for every `A ⊆ EuclideanSpace ℝ (Fin k)` and every map
`f : EuclideanSpace ℝ (Fin k) → X` that is Lipschitz on `A`. -/
theorem purelyUnrectifiable_iff_forall_lipschitzOnWith :
    PurelyUnrectifiable k U ↔
      ∀ (A : Set (EuclideanSpace ℝ (Fin k))) (f : EuclideanSpace ℝ (Fin k) → X) (K : ℝ≥0),
        LipschitzOnWith K f A → μHE[k] (U ∩ f '' A) = 0 := by
  refine ⟨fun hU A f _ hf ↦ hU (.of_lipschitzOnWith hf), fun h ↦ ?_⟩
  refine purelyUnrectifiable_iff_forall_lipschitzWith.mpr fun A f K hf ↦ ?_
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [eq_empty_of_isEmpty (U ∩ range f), measure_empty]
  · obtain ⟨x₀⟩ := hX
    let g : EuclideanSpace ℝ (Fin k) → X := Function.extend Subtype.val f fun _ ↦ x₀
    have hg (x : A) : g x = f x := Subtype.val_injective.extend_apply _ _ x
    have hlip : LipschitzOnWith K g A := fun x hx y hy ↦ by
      simpa only [hg ⟨x, hx⟩, hg ⟨y, hy⟩, Subtype.edist_eq] using hf ⟨x, hx⟩ ⟨y, hy⟩
    have himg : g '' A = range f := Set.ext fun _ ↦
      ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (hg ⟨x, hx⟩).symm⟩,
        by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, hg x⟩⟩
    simpa only [himg] using h A g K hlip

/-- Every `μHE[k]`-null set is purely `k`-unrectifiable. -/
theorem PurelyUnrectifiable.of_null (hU : μHE[k] U = 0) : PurelyUnrectifiable k U :=
  fun _ _ ↦ measure_mono_null inter_subset_left hU

/-- The empty set is purely `k`-unrectifiable for every `k`. -/
@[simp, grind .]
theorem PurelyUnrectifiable.empty : PurelyUnrectifiable k (∅ : Set X) :=
  PurelyUnrectifiable.of_null measure_empty

/-- Any subset that is simultaneously countably `k`-rectifiable and purely `k`-unrectifiable has
`k`-dimensional Euclidean Hausdorff measure zero. -/
theorem PurelyUnrectifiable.measure_eq_zero_of_countablyRectifiable (hU : PurelyUnrectifiable k S)
    (hR : TauCeti.CountablyRectifiable k S) : μHE[k] S = 0 := by
  simpa only [inter_self] using hU hR

/-- Orthogonality equivalence: a subset `S` is both countably `k`-rectifiable and purely
`k`-unrectifiable if and only if `μHE[k] S = 0`. -/
theorem countablyRectifiable_and_purelyUnrectifiable_iff :
    TauCeti.CountablyRectifiable k S ∧ PurelyUnrectifiable k S ↔ μHE[k] S = 0 :=
  ⟨fun ⟨hR, hU⟩ ↦ hU.measure_eq_zero_of_countablyRectifiable hR,
    fun h0 ↦ ⟨.of_null h0, .of_null h0⟩⟩

/-- An almost-everywhere subset (for `μHE[k]`) of a purely `k`-unrectifiable set is purely
`k`-unrectifiable. -/
theorem PurelyUnrectifiable.mono_ae (hU : PurelyUnrectifiable k U) (hVU : V ≤ᵐ[μHE[k]] U) :
    PurelyUnrectifiable k V := fun R hR ↦ by
  have hsub : V ∩ R ⊆ (V \ U) ∪ (U ∩ R) := fun x ⟨hxV, hxR⟩ ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inr ⟨hxU, hxR⟩
    · exact Or.inl ⟨hxV, hxU⟩
  exact measure_mono_null hsub (measure_union_null (ae_subset.mp hVU) (hU hR))

/-- Every subset of a purely `k`-unrectifiable set is purely `k`-unrectifiable. -/
theorem PurelyUnrectifiable.mono (hU : PurelyUnrectifiable k U) (hVU : V ⊆ U) :
    PurelyUnrectifiable k V := hU.mono_ae hVU.eventuallySubset

/-- Pure `k`-unrectifiability is preserved under `μHE[k]`-almost-everywhere set equality. -/
theorem PurelyUnrectifiable.congr (hU : PurelyUnrectifiable k U) (hUV : U =ᵐ[μHE[k]] V) :
    PurelyUnrectifiable k V := hU.mono_ae hUV.superset

/-- Equivalence of `MeasureTheory.PurelyUnrectifiable` across `μHE[k]`-almost-everywhere equal
representatives. -/
theorem purelyUnrectifiable_congr (hUV : U =ᵐ[μHE[k]] V) :
    PurelyUnrectifiable k U ↔ PurelyUnrectifiable k V :=
  ⟨fun h ↦ h.congr hUV, fun h ↦ h.congr hUV.symm⟩

/-- Countable indexed unions of purely `k`-unrectifiable sets are purely `k`-unrectifiable. -/
theorem PurelyUnrectifiable.iUnion {ι : Type*} [Countable ι] {U : ι → Set X}
    (hU : ∀ i, PurelyUnrectifiable k (U i)) : PurelyUnrectifiable k (⋃ i, U i) := fun R hR ↦ by
  rw [iUnion_inter]; exact measure_iUnion_null fun i ↦ hU i hR

/-- The union of a countable collection of purely `k`-unrectifiable sets is purely
`k`-unrectifiable. -/
theorem PurelyUnrectifiable.sUnion {𝒞 : Set (Set X)} (h𝒞 : 𝒞.Countable)
    (hU : ∀ U ∈ 𝒞, PurelyUnrectifiable k U) : PurelyUnrectifiable k (⋃₀ 𝒞) := by
  have : Countable 𝒞 := h𝒞.to_subtype
  rw [sUnion_eq_iUnion]; exact PurelyUnrectifiable.iUnion fun U ↦ hU U.val U.property

/-- Binary unions of purely `k`-unrectifiable sets are purely `k`-unrectifiable. -/
theorem PurelyUnrectifiable.union (hU : PurelyUnrectifiable k U) (hV : PurelyUnrectifiable k V) :
    PurelyUnrectifiable k (U ∪ V) := fun R hR ↦ by
  rw [union_inter_distrib_right]; exact measure_union_null (hU hR) (hV hR)

/-- Subset-localized bi-Lipschitz invariance: if `g : X → Y` is `(K₁, K₂)`-bi-Lipschitz on `U`,
then `g '' U` is purely `k`-unrectifiable in `Y` if and only if `U` is purely `k`-unrectifiable in
`X`. -/
theorem _root_.BiLipschitzOnWith.purelyUnrectifiable_image_iff {K₁ K₂ : ℝ≥0} {g : X → Y}
    (hg : BiLipschitzOnWith K₁ K₂ g U) :
    PurelyUnrectifiable k (g '' U) ↔ PurelyUnrectifiable k U := by
  classical
  rcases eq_empty_or_nonempty U with rfl | ⟨u₀, hu₀⟩
  · simp
  · let inv : Y → X := fun y ↦ if hy : y ∈ g '' U then hy.choose else u₀
    have hinv_mem {y : Y} (hy : y ∈ g '' U) : inv y ∈ U := by
      dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hy.choose_spec.1
    have hginv {y : Y} (hy : y ∈ g '' U) : g (inv y) = y := by
      dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hy)]; exact hy.choose_spec.2
    have hinvg {x : X} (hx : x ∈ U) : inv (g x) = x :=
      hg.injOn (hinv_mem (mem_image_of_mem g hx)) hx (hginv (mem_image_of_mem g hx))
    have hinv_lip : LipschitzOnWith K₁ inv (g '' U) := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hanti := antilipschitzOnWith_iff.mp hg.antilipschitzOnWith (hinv_mem hy₁) (hinv_mem hy₂)
      simpa only [hginv hy₁, hginv hy₂] using hanti
    refine ⟨fun himg R hR ↦ ?_, fun hU R hR ↦ ?_⟩
    · have hS_rect : TauCeti.CountablyRectifiable k (g '' (U ∩ R)) :=
        (hR.mono inter_subset_right).image (hg.lipschitzOnWith.mono inter_subset_left)
      have hS_sub : g '' (U ∩ R) ⊆ g '' U := image_mono inter_subset_left
      have hS_zero : μHE[k] (g '' (U ∩ R)) = 0 := by
        simpa only [inter_eq_right.mpr hS_sub] using himg hS_rect
      have himg_inv : inv '' (g '' (U ∩ R)) = U ∩ R := Set.ext fun x ↦
        ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hinvg hz.1],
          fun hx ↦ ⟨g x, mem_image_of_mem g hx, hinvg hx.1⟩⟩
      have hle := (hinv_lip.mono hS_sub).euclideanHausdorffMeasure_image_le k
      simpa only [himg_inv, hS_zero, mul_zero, nonpos_iff_eq_zero] using hle
    · let R₀ : Set Y := g '' U ∩ R
      have hR₀_sub : R₀ ⊆ g '' U := inter_subset_left
      have hinvR₀_rect : TauCeti.CountablyRectifiable k (inv '' R₀) :=
        (hR.mono inter_subset_right).image (hinv_lip.mono hR₀_sub)
      have hinvR₀_sub : inv '' R₀ ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hinv_mem (hR₀_sub hy)
      have hinvR₀_zero : μHE[k] (inv '' R₀) = 0 := by
        simpa only [inter_eq_right.mpr hinvR₀_sub] using hU hinvR₀_rect
      have himg_g : g '' (inv '' R₀) = R₀ := Set.ext fun y ↦
        ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hginv (hR₀_sub hz)],
          fun hy ↦ ⟨inv y, mem_image_of_mem inv hy, hginv (hR₀_sub hy)⟩⟩
      have hle := (hg.lipschitzOnWith.mono hinvR₀_sub).euclideanHausdorffMeasure_image_le k
      simpa only [himg_g, hinvR₀_zero, mul_zero, nonpos_iff_eq_zero] using hle

/-- Global bi-Lipschitz embeddings preserve and reflect pure `k`-unrectifiability. -/
theorem _root_.BiLipschitzWith.purelyUnrectifiable_image_iff {K₁ K₂ : ℝ≥0} {g : X → Y}
    (hg : BiLipschitzWith K₁ K₂ g) :
    PurelyUnrectifiable k (g '' U) ↔ PurelyUnrectifiable k U :=
  hg.biLipschitzOnWith.purelyUnrectifiable_image_iff

/-- Isometric embeddings preserve and reflect pure `k`-unrectifiability without requiring
surjectivity or nonemptiness. -/
theorem _root_.Isometry.purelyUnrectifiable_image_iff {g : X → Y} (hg : Isometry g) :
    PurelyUnrectifiable k (g '' U) ↔ PurelyUnrectifiable k U :=
  hg.biLipschitzWith.purelyUnrectifiable_image_iff

/-- Isometric equivalences preserve and reflect pure `k`-unrectifiability. -/
@[simp]
theorem _root_.IsometryEquiv.purelyUnrectifiable_image_iff (e : X ≃ᵢ Y) :
    PurelyUnrectifiable k (e '' U) ↔ PurelyUnrectifiable k U :=
  e.isometry.purelyUnrectifiable_image_iff

/-- Endpoint dimension `k = 0`: a subset `U` is purely `0`-unrectifiable if and only if `U = ∅`. -/
@[simp, grind =]
theorem purelyUnrectifiable_zero_iff : PurelyUnrectifiable 0 U ↔ U = ∅ := by
  refine ⟨fun hU ↦ eq_empty_iff_forall_notMem.mpr fun x hxU ↦ ?_, fun h ↦ h ▸ .empty⟩
  let A₀ : Set (EuclideanSpace ℝ (Fin 0)) := univ
  let f : A₀ → X := fun _ ↦ x
  have hrange : range f = {x} := Set.ext fun y ↦ by
    simp only [mem_range, mem_singleton_iff, f]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(⟨0, mem_univ _⟩ : A₀), hy.symm⟩⟩
  have hrect : TauCeti.CountablyRectifiable 0 ({x} : Set X) :=
    hrange ▸ TauCeti.CountablyRectifiable.of_lipschitzWith (A := A₀) (f := f)
      (LipschitzWith.const x)
  have hzero : μHE[0] ({x} : Set X) = 0 := by
    simpa only [inter_eq_right.mpr (singleton_subset_iff.mpr hxU)] using hU hrect
  rw [Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_singleton] at hzero
  exact one_ne_zero hzero

end Characterizations

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In a finite-dimensional real normed space `V`, a subset `U` is purely `k`-unrectifiable if and
only if `μHE[k] (U ∩ range f) = 0` for every globally Lipschitz map
`f : EuclideanSpace ℝ (Fin k) → V`. -/
theorem purelyUnrectifiable_iff_forall_lipschitzWith_univ {k : ℕ} {U : Set V} :
    PurelyUnrectifiable k U ↔
      ∀ (f : EuclideanSpace ℝ (Fin k) → V) (K : ℝ≥0),
        LipschitzWith K f → μHE[k] (U ∩ range f) = 0 := by
  refine ⟨fun hU f _ hf ↦ hU ?_, fun h R hR ↦ ?_⟩
  · simpa only [image_univ] using
      TauCeti.CountablyRectifiable.of_lipschitzOnWith (A := univ) hf.lipschitzOnWith
  · obtain ⟨F, hF, hcover⟩ := hR.exists_lipschitzWith_cover
    choose K hK using hF
    have hsub : U ∩ R ⊆ (R \ ⋃ n, range (F n)) ∪ ⋃ n, (U ∩ range (F n)) := fun x ⟨hxU, hxR⟩ ↦ by
      by_cases hx : x ∈ ⋃ n, range (F n)
      · obtain ⟨n, hxn⟩ := mem_iUnion.mp hx; exact Or.inr (mem_iUnion.mpr ⟨n, hxU, hxn⟩)
      · exact Or.inl ⟨hxR, hx⟩
    exact measure_mono_null hsub
      (measure_union_null hcover (measure_iUnion_null fun n ↦ h (F n) (K n) (hK n)))

end FiniteDimensional

section InnerProductEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every finite-dimensional real inner product space `E` is countably `(finrank ℝ E)`-rectifiable
as a subset of itself. -/
theorem countablyRectifiable_univ_finrank :
    TauCeti.CountablyRectifiable (finrank ℝ E) (univ : Set E) := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ᵢ E :=
    (stdOrthonormalBasis ℝ E).repr.symm.toIsometryEquiv
  rw [← image_univ_of_surjective e.surjective]
  exact TauCeti.CountablyRectifiable.isometryEquiv_image_iff.mpr (.euclidean univ)

/-- Top-dimension characterization on a finite-dimensional real inner product space `E`: a subset
`U ⊆ E` is purely `(finrank ℝ E)`-unrectifiable if and only if `volume U = 0`. -/
theorem purelyUnrectifiable_finrank_iff {U : Set E} :
    PurelyUnrectifiable (finrank ℝ E) U ↔ volume U = 0 := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact ⟨fun hU ↦ by simpa only [inter_univ] using hU countablyRectifiable_univ_finrank, .of_null⟩

/-- Top-dimension characterization on `EuclideanSpace ℝ (Fin k)`: a subset `U` is purely
`k`-unrectifiable if and only if `volume U = 0`. -/
theorem purelyUnrectifiable_euclideanSpace_iff {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} :
    PurelyUnrectifiable k U ↔ volume U = 0 := by
  simpa only [finrank_euclideanSpace_fin] using purelyUnrectifiable_finrank_iff (U := U)

end InnerProductEndpoint

/-! ### Borel Measurable Countably Rectifiable Hulls in Complete Spaces -/

section MeasurableHull

variable {X : Type*} [EMetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma exists_closure_lipschitzWith_extension {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} {f : A → X} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ g : closure A → X, LipschitzWith K g ∧ range f ⊆ range g ∧ MeasurableSet (range g) := by
  let ι : A → closure A := inclusion subset_closure
  have hι_iso : Isometry ι := fun _ _ ↦ rfl
  have hι_ui : IsUniformInducing ι := hι_iso.isUniformInducing
  have hι_dense : DenseRange ι := fun x ↦ mem_closure_iff.mpr fun V hV hxV ↦ by
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.mp x.property W hW_open hxV
    exact ⟨⟨y, subset_closure hyA⟩, hyW, ⟨⟨y, hyA⟩, rfl⟩⟩
  obtain ⟨g, hg_uc, hg_eq⟩ :
      ∃ g : closure A → X, UniformContinuous g ∧ ∀ x : A, g (ι x) = f x :=
    ⟨(hι_ui.isDenseInducing hι_dense).extend f,
      uniformContinuous_uniformly_extend hι_ui hι_dense hf.uniformContinuous,
      uniformly_extend_of_ind hι_ui hι_dense hf.uniformContinuous⟩
  have hg_cont : Continuous g := hg_uc.continuous
  have hg_lip : LipschitzWith K g := fun x y ↦ by
    have hmul : Continuous fun r : ℝ≥0∞ ↦ (K : ℝ≥0∞) * r :=
      ENNReal.continuous_const_mul ENNReal.coe_ne_top
    let P : Set (closure A × closure A) := {p | edist (g p.1) (g p.2) ≤ K * edist p.1 p.2}
    have hclosed : IsClosed P :=
      isClosed_le (continuous_edist.comp (hg_cont.prodMap hg_cont)) (hmul.comp continuous_edist)
    have hsub : range (Prod.map ι ι) ⊆ P := by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      change edist (g (ι a)) (g (ι b)) ≤ K * edist (ι a) (ι b)
      simpa only [hg_eq, hι_iso.edist_eq] using hf a b
    have hd_prod : DenseRange (Prod.map ι ι) := hι_dense.prodMap hι_dense
    exact closure_minimal hsub hclosed (by rw [hd_prod.closure_eq]; exact mem_univ (x, y))
  have hrange : range f ⊆ range g := by rintro _ ⟨x, rfl⟩; exact ⟨ι x, hg_eq x⟩
  have hmeas : MeasurableSet (range g) := by
    let C : ℕ → Set (closure A) := fun m ↦ Subtype.val ⁻¹' Metric.closedBall 0 m
    have hC_comp (m : ℕ) : IsCompact (C m) := by
      have himg : Subtype.val '' C m = closure A ∩ Metric.closedBall 0 m := by
        ext z
        simp only [C, mem_image, Subtype.exists, mem_preimage, exists_and_right, exists_eq_right,
          exists_prop, mem_inter_iff]
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) m).inter_left isClosed_closure
    have huniv : (univ : Set (closure A)) = ⋃ m : ℕ, C m := Set.ext fun x ↦ by
      simp only [mem_univ, mem_iUnion, C, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        true_iff]
      exact exists_nat_ge ‖x.val‖
    rw [← image_univ, huniv, image_iUnion]
    exact MeasurableSet.iUnion fun m ↦ ((hC_comp m).image hg_cont).isClosed.measurableSet
  exact ⟨g, hg_lip, hrange, hmeas⟩

/-- In any complete extended metric Borel space `X`, every countably `k`-rectifiable subset `R` is
contained in a Borel measurable countably `k`-rectifiable subset `M`. -/
theorem exists_measurableSet_countablyRectifiable_superset {k : ℕ} {R : Set X}
    (hR : TauCeti.CountablyRectifiable k R) :
    ∃ M : Set X, MeasurableSet M ∧ R ⊆ M ∧ TauCeti.CountablyRectifiable k M := by
  classical
  obtain ⟨A, f, hf, hcover⟩ := TauCeti.countablyRectifiable_iff.mp hR
  choose K hK using hf
  choose g hg_lip hg_sub hg_meas using fun i ↦ exists_closure_lipschitzWith_extension (hK i)
  let S : Set X := ⋃ i, range (g i)
  have hS_rect : TauCeti.CountablyRectifiable k S :=
    TauCeti.CountablyRectifiable.iUnion fun i ↦ .of_lipschitzWith (hg_lip i)
  have hdiff_null : μHE[k] (R \ S) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right (iUnion_mono hg_sub)) hcover
  let N : Set X := toMeasurable μHE[k] (R \ S)
  have hN_null : μHE[k] N = 0 := by rw [measure_toMeasurable, hdiff_null]
  refine ⟨S ∪ N, (MeasurableSet.iUnion hg_meas).union (measurableSet_toMeasurable μHE[k] (R \ S)),
    fun x hxR ↦ ?_, hS_rect.union (.of_null hN_null)⟩
  by_cases hxS : x ∈ S
  · exact Or.inl hxS
  · exact Or.inr (subset_toMeasurable μHE[k] (R \ S) ⟨hxR, hxS⟩)

end MeasurableHull

/-! ### Federer's Canonical Rectifiable–Unrectifiable Decomposition -/

section FedererDecomposition

section CompleteSpace

variable {X : Type*} [EMetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite-measure Borel separator: in a complete extended metric Borel space `X`, for every set
`E` with `μHE[k] E ≠ ⊤` there exists a Borel measurable countably `k`-rectifiable set `M` such that
`E \ M` is purely `k`-unrectifiable. -/
theorem exists_measurableSet_rectifiable_unrectifiable_sdiff {k : ℕ} {E : Set X}
    (hE : μHE[k] E ≠ ⊤) :
    ∃ M : Set X, MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧
      PurelyUnrectifiable k (E \ M) := by
  classical
  let 𝒞 : Set (Set X) := {M | MeasurableSet M ∧ TauCeti.CountablyRectifiable k M}
  let α : ℝ≥0∞ := ⨆ M ∈ 𝒞, μHE[k] (E ∩ M)
  have hα_top : α ≠ ⊤ := ne_top_of_le_ne_top hE (iSup₂_le fun M _ ↦ measure_mono inter_subset_left)
  have hex_max : ∃ M₀ ∈ 𝒞, μHE[k] (E ∩ M₀) = α := by
    rcases eq_or_ne α 0 with hα0 | hα0
    · exact ⟨∅, ⟨MeasurableSet.empty, .empty⟩, by simp [hα0]⟩
    · have hstep (m : ℕ) : ∃ M ∈ 𝒞, α - ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ < μHE[k] (E ∩ M) := by
        have hinv_ne : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≠ 0 :=
          ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (m + 1))
        simpa only [α, lt_iSup_iff, exists_prop] using ENNReal.sub_lt_self hα_top hα0 hinv_ne
      choose Mseq hMseq_mem hMseq_lt using hstep
      let M₀ : Set X := ⋃ m, Mseq m
      have hM₀_mem : M₀ ∈ 𝒞 := ⟨MeasurableSet.iUnion fun m ↦ (hMseq_mem m).1,
        TauCeti.CountablyRectifiable.iUnion fun m ↦ (hMseq_mem m).2⟩
      refine ⟨M₀, hM₀_mem, le_antisymm (le_iSup₂ (f := fun M _ ↦ μHE[k] (E ∩ M)) M₀ hM₀_mem) ?_⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹ : ℝ≥0)
      have hm_le : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ ε := by
        rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.coe_inv hε.ne']
        exact (ENNReal.coe_le_coe.mpr hm.le).trans (by exact_mod_cast Nat.le_succ m)
      have hsub_le : α - ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μHE[k] (E ∩ M₀) :=
        (hMseq_lt m).le.trans (measure_mono (inter_subset_inter_right E (subset_iUnion Mseq m)))
      exact (tsub_le_iff_right.mp hsub_le).trans (by gcongr)
  obtain ⟨M₀, ⟨hM₀_meas, hM₀_rect⟩, hM₀_eq⟩ := hex_max
  refine ⟨M₀, hM₀_meas, hM₀_rect, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'_meas, hTT', hT'_rect⟩ := exists_measurableSet_countablyRectifiable_superset hT
  let T'' : Set X := T' \ M₀
  have hunion_mem : M₀ ∪ T'' ∈ 𝒞 :=
    ⟨hM₀_meas.union (hT'_meas.diff hM₀_meas), hM₀_rect.union (hT'_rect.mono sdiff_subset)⟩
  have hunion_le : μHE[k] (E ∩ (M₀ ∪ T'')) ≤ α :=
    le_iSup₂ (f := fun M _ ↦ μHE[k] (E ∩ M)) (M₀ ∪ T'') hunion_mem
  have hinter_left : E ∩ (M₀ ∪ T'') ∩ M₀ = E ∩ M₀ := by
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  have hsdiff_right : (E ∩ (M₀ ∪ T'')) \ M₀ = E ∩ T'' := by
    ext x; simp only [T'', mem_sdiff, mem_inter_iff, mem_union]; tauto
  have hadd : α + μHE[k] (E ∩ T'') ≤ α + 0 := calc
    α + μHE[k] (E ∩ T'') = μHE[k] (E ∩ (M₀ ∪ T'') ∩ M₀) + μHE[k] ((E ∩ (M₀ ∪ T'')) \ M₀) := by
      rw [hinter_left, hsdiff_right, hM₀_eq]
    _ = μHE[k] (E ∩ (M₀ ∪ T'')) := measure_inter_add_sdiff (E ∩ (M₀ ∪ T'')) hM₀_meas
    _ ≤ α + 0 := by simpa only [add_zero] using hunion_le
  have hT''_zero : μHE[k] (E ∩ T'') = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hα_top).mp hadd)
  refine measure_mono_null ?_ hT''_zero
  rintro _ ⟨⟨hxE, hxM₀⟩, hxT⟩; exact ⟨hxE, hTT' hxT, hxM₀⟩

/-- `σ`-finite cover Borel separator: if `E` is covered by a countable family `F` of `μHE[k]`-finite
sets in a complete extended metric Borel space `X`, then there exists a Borel measurable countably
`k`-rectifiable set `M` such that `E \ M` is purely `k`-unrectifiable. -/
theorem exists_measurableSet_rectifiable_unrectifiable_sdiff_of_subset_iUnion
    {ι : Type*} [Countable ι] {k : ℕ} {E : Set X} {F : ι → Set X}
    (hcov : E ⊆ ⋃ j, F j) (hfin : ∀ j, μHE[k] (F j) ≠ ⊤) :
    ∃ M : Set X, MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧
      PurelyUnrectifiable k (E \ M) := by
  classical
  choose M hM_meas hM_rect hM_unrect using
    fun j ↦ exists_measurableSet_rectifiable_unrectifiable_sdiff (hfin j)
  refine ⟨⋃ j, M j, MeasurableSet.iUnion hM_meas, TauCeti.CountablyRectifiable.iUnion hM_rect, ?_⟩
  refine (PurelyUnrectifiable.iUnion hM_unrect).mono fun x ⟨hxE, hxM⟩ ↦ ?_
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov hxE)
  exact mem_iUnion.mpr ⟨j, hxj, fun hxmj ↦ hxM (mem_iUnion.mpr ⟨j, hxmj⟩)⟩

/-- Sequence-union Borel separator: if `E = ⋃ j : ℕ, F j` with `μHE[k] (F j) ≠ ⊤` for every `j`,
then there exists a Borel measurable countably `k`-rectifiable set `M` such that `E \ M` is purely
`k`-unrectifiable. -/
theorem exists_measurableSet_rectifiable_unrectifiable_sdiff_of_iUnion
    {k : ℕ} {E : Set X} {F : ℕ → Set X}
    (hcov : E = ⋃ j, F j) (hfin : ∀ j, μHE[k] (F j) ≠ ⊤) :
    ∃ M : Set X, MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧
      PurelyUnrectifiable k (E \ M) :=
  exists_measurableSet_rectifiable_unrectifiable_sdiff_of_subset_iUnion hcov.subset hfin

/-- Federer's decomposition for `μHE[k]`-finite sets: every set `E` with `μHE[k] E ≠ ⊤` in a
complete extended metric Borel space splits disjointly as `E = R ∪ U` with `R` countably
`k`-rectifiable and `U` purely `k`-unrectifiable. -/
theorem exists_rectifiable_purelyUnrectifiable_union {k : ℕ} {E : Set X} (hE : μHE[k] E ≠ ⊤) :
    ∃ R U : Set X, E = R ∪ U ∧ Disjoint R U ∧ TauCeti.CountablyRectifiable k R ∧
      PurelyUnrectifiable k U := by
  obtain ⟨M, _, hM_rect, hU⟩ := exists_measurableSet_rectifiable_unrectifiable_sdiff hE
  exact ⟨E ∩ M, E \ M, (inter_union_sdiff E M).symm,
    disjoint_sdiff_self_right.mono_left inter_subset_right, hM_rect.mono inter_subset_right, hU⟩

/-- Measurable Federer decomposition for `μHE[k]`-finite Borel sets: if `E` is Borel measurable
with `μHE[k] E ≠ ⊤`, both parts `R` and `U` in `E = R ∪ U` can be chosen Borel measurable. -/
theorem exists_measurableSet_rectifiable_purelyUnrectifiable_union {k : ℕ} {E : Set X}
    (hEm : MeasurableSet E) (hE : μHE[k] E ≠ ⊤) :
    ∃ R U : Set X, E = R ∪ U ∧ Disjoint R U ∧ MeasurableSet R ∧ MeasurableSet U ∧
      TauCeti.CountablyRectifiable k R ∧ PurelyUnrectifiable k U := by
  obtain ⟨M, hM_meas, hM_rect, hU⟩ := exists_measurableSet_rectifiable_unrectifiable_sdiff hE
  exact ⟨E ∩ M, E \ M, (inter_union_sdiff E M).symm,
    disjoint_sdiff_self_right.mono_left inter_subset_right, hEm.inter hM_meas, hEm.diff hM_meas,
    hM_rect.mono inter_subset_right, hU⟩

/-- Federer's decomposition for `μHE[k]`-`σ`-finite sets: every set `E = ⋃ j : ℕ, F j` with
`μHE[k] (F j) ≠ ⊤` in a complete extended metric Borel space splits disjointly as `E = R ∪ U` with
`R` countably `k`-rectifiable and `U` purely `k`-unrectifiable. -/
theorem exists_rectifiable_purelyUnrectifiable_of_iUnion {k : ℕ} {E : Set X} {F : ℕ → Set X}
    (hcov : E = ⋃ j, F j) (hfin : ∀ j, μHE[k] (F j) ≠ ⊤) :
    ∃ R U : Set X, E = R ∪ U ∧ Disjoint R U ∧ TauCeti.CountablyRectifiable k R ∧
      PurelyUnrectifiable k U := by
  obtain ⟨M, _, hM_rect, hU⟩ :=
    exists_measurableSet_rectifiable_unrectifiable_sdiff_of_iUnion hcov hfin
  exact ⟨E ∩ M, E \ M, (inter_union_sdiff E M).symm,
    disjoint_sdiff_self_right.mono_left inter_subset_right, hM_rect.mono inter_subset_right, hU⟩

/-- Measurable Federer decomposition for `μHE[k]`-`σ`-finite Borel sets: if `E` is Borel measurable
and `E = ⋃ j : ℕ, F j` with `μHE[k] (F j) ≠ ⊤`, both parts `R` and `U` in `E = R ∪ U` can be chosen
Borel measurable. -/
theorem exists_measurableSet_rectifiable_unrectifiable_of_iUnion {k : ℕ} {E : Set X}
    {F : ℕ → Set X} (hEm : MeasurableSet E) (hcov : E = ⋃ j, F j)
    (hfin : ∀ j, μHE[k] (F j) ≠ ⊤) :
    ∃ R U : Set X, E = R ∪ U ∧ Disjoint R U ∧ MeasurableSet R ∧ MeasurableSet U ∧
      TauCeti.CountablyRectifiable k R ∧ PurelyUnrectifiable k U := by
  obtain ⟨M, hM_meas, hM_rect, hU⟩ :=
    exists_measurableSet_rectifiable_unrectifiable_sdiff_of_iUnion hcov hfin
  exact ⟨E ∩ M, E \ M, (inter_union_sdiff E M).symm,
    disjoint_sdiff_self_right.mono_left inter_subset_right, hEm.inter hM_meas, hEm.diff hM_meas,
    hM_rect.mono inter_subset_right, hU⟩

end CompleteSpace

section Uniqueness

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Essential uniqueness of Federer's decomposition: in any extended metric Borel space `X`, if
`E = R₁ ∪ U₁` and `E = R₂ ∪ U₂` with `R₁, R₂` countably `k`-rectifiable and `U₁, U₂` purely
`k`-unrectifiable, then `μHE[k] (symmDiff R₁ R₂) = 0` and `μHE[k] (symmDiff U₁ U₂) = 0`. -/
theorem measure_symmDiff_eq_zero_of_rectifiable_purelyUnrectifiable {k : ℕ}
    {E R₁ U₁ R₂ U₂ : Set X} (hE₁ : E = R₁ ∪ U₁) (hE₂ : E = R₂ ∪ U₂)
    (hR₁ : TauCeti.CountablyRectifiable k R₁) (hU₁ : PurelyUnrectifiable k U₁)
    (hR₂ : TauCeti.CountablyRectifiable k R₂) (hU₂ : PurelyUnrectifiable k U₂) :
    μHE[k] (symmDiff R₁ R₂) = 0 ∧ μHE[k] (symmDiff U₁ U₂) = 0 := by
  have heq : R₁ ∪ U₁ = R₂ ∪ U₂ := hE₁.symm.trans hE₂
  have hR₁₂ : μHE[k] (R₁ \ R₂) = 0 := by
    refine measure_mono_null ?_ (hU₂ hR₁)
    rintro _ ⟨hxR₁, hxR₂⟩; exact ⟨(heq.subset (mem_union_left U₁ hxR₁)).resolve_left hxR₂, hxR₁⟩
  have hR₂₁ : μHE[k] (R₂ \ R₁) = 0 := by
    refine measure_mono_null ?_ (hU₁ hR₂)
    rintro _ ⟨hxR₂, hxR₁⟩
    exact ⟨(heq.symm.subset (mem_union_left U₂ hxR₂)).resolve_left hxR₁, hxR₂⟩
  have hU₁₂ : μHE[k] (U₁ \ U₂) = 0 := by
    refine measure_mono_null ?_ (hU₁ hR₂)
    rintro _ ⟨hxU₁, hxU₂⟩; exact ⟨hxU₁, (heq.subset (mem_union_right R₁ hxU₁)).resolve_right hxU₂⟩
  have hU₂₁ : μHE[k] (U₂ \ U₁) = 0 := by
    refine measure_mono_null ?_ (hU₂ hR₁)
    rintro _ ⟨hxU₂, hxU₁⟩
    exact ⟨hxU₂, (heq.symm.subset (mem_union_right R₂ hxU₂)).resolve_right hxU₁⟩
  rw [symmDiff_def, symmDiff_def]
  exact ⟨measure_union_null hR₁₂ hR₂₁, measure_union_null hU₁₂ hU₂₁⟩

/-- Almost-everywhere form of Federer decomposition uniqueness (`R₁ =ᵐ[μHE[k]] R₂` and
`U₁ =ᵐ[μHE[k]] U₂`). -/
theorem ae_eq_of_rectifiable_purelyUnrectifiable {k : ℕ} {E R₁ U₁ R₂ U₂ : Set X}
    (hE₁ : E = R₁ ∪ U₁) (hE₂ : E = R₂ ∪ U₂)
    (hR₁ : TauCeti.CountablyRectifiable k R₁) (hU₁ : PurelyUnrectifiable k U₁)
    (hR₂ : TauCeti.CountablyRectifiable k R₂) (hU₂ : PurelyUnrectifiable k U₂) :
    R₁ =ᵐ[μHE[k]] R₂ ∧ U₁ =ᵐ[μHE[k]] U₂ := by
  obtain ⟨hR, hU⟩ :=
    measure_symmDiff_eq_zero_of_rectifiable_purelyUnrectifiable hE₁ hE₂ hR₁ hU₁ hR₂ hU₂
  exact ⟨measure_symmDiff_eq_zero_iff.mp hR, measure_symmDiff_eq_zero_iff.mp hU⟩

end Uniqueness

end FedererDecomposition

/-! ### Closure Properties and Euclidean Witnesses for Rectifiable Measures -/

section RectifiableMeasures

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ}

/-- The zero Borel measure is countably `k`-rectifiable for every `k`. -/
@[simp, grind .]
theorem IsRectifiableMeasure.zero : IsRectifiableMeasure k (0 : Measure X) :=
  ⟨AbsolutelyContinuous.zero _, ∅, .empty, by simp⟩

/-- Any Borel measure absolutely continuous with respect to a countably `k`-rectifiable measure is
countably `k`-rectifiable. -/
theorem IsRectifiableMeasure.absolutelyContinuous {μ ν : Measure X}
    (hμ : IsRectifiableMeasure k μ) (hνμ : ν ≪ μ) : IsRectifiableMeasure k ν := by
  obtain ⟨hac, M, hM, hcompl⟩ := hμ; exact ⟨hνμ.trans hac, M, hM, hνμ hcompl⟩

/-- Scalar multiples `c • μ` (`c : ℝ≥0∞`) of a countably `k`-rectifiable measure are countably
`k`-rectifiable. -/
theorem IsRectifiableMeasure.smul {μ : Measure X} (hμ : IsRectifiableMeasure k μ) (c : ℝ≥0∞) :
    IsRectifiableMeasure k (c • μ) :=
  hμ.absolutelyContinuous (AbsolutelyContinuous.mk fun _ _ h0 ↦ by simp [h0])

/-- Nonnegative real scalar multiples `c • μ` (`c : ℝ≥0`) of a countably `k`-rectifiable measure
are countably `k`-rectifiable. -/
theorem IsRectifiableMeasure.nnreal_smul {μ : Measure X} (hμ : IsRectifiableMeasure k μ)
    (c : ℝ≥0) : IsRectifiableMeasure k (c • μ) := hμ.smul (c : ℝ≥0∞)

/-- Restricting a countably `k`-rectifiable measure to any subset `A` produces a countably
`k`-rectifiable measure. -/
theorem IsRectifiableMeasure.restrict {μ : Measure X} (hμ : IsRectifiableMeasure k μ)
    (A : Set X) : IsRectifiableMeasure k (μ.restrict A) :=
  hμ.absolutelyContinuous Measure.absolutelyContinuous_restrict

/-- The sum of two countably `k`-rectifiable measures is countably `k`-rectifiable. -/
theorem IsRectifiableMeasure.add {μ ν : Measure X} (hμ : IsRectifiableMeasure k μ)
    (hν : IsRectifiableMeasure k ν) : IsRectifiableMeasure k (μ + ν) := by
  obtain ⟨hac₁, M₁, hM₁, hc₁⟩ := hμ
  obtain ⟨hac₂, M₂, hM₂, hc₂⟩ := hν
  refine ⟨AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hac₁ hs, hac₂ hs], M₁ ∪ M₂,
    hM₁.union hM₂, ?_⟩
  rw [compl_union, add_apply, measure_mono_null inter_subset_left hc₁,
    measure_mono_null inter_subset_right hc₂, add_zero]

/-- Countable sums `Measure.sum μ` of countably `k`-rectifiable measures are countably
`k`-rectifiable. -/
theorem IsRectifiableMeasure.sum {ι : Type*} [Countable ι] {μ : ι → Measure X}
    (hμ : ∀ n, IsRectifiableMeasure k (μ n)) : IsRectifiableMeasure k (Measure.sum μ) := by
  classical
  have hac : ∀ n, μ n ≪ μHE[k] := fun n ↦ (hμ n).1
  choose M hM_rect hM_compl using fun n ↦ (hμ n).2
  refine ⟨AbsolutelyContinuous.mk fun s _ hs ↦ sum_apply_eq_zero.mpr fun n ↦ hac n hs,
    ⋃ n, M n, TauCeti.CountablyRectifiable.iUnion hM_rect, ?_⟩
  exact sum_apply_eq_zero.mpr fun n ↦
    measure_mono_null (compl_subset_compl.mpr (subset_iUnion M n)) (hM_compl n)

/-- Restricting `μHE[k]` to any Borel measurable countably `k`-rectifiable set `M` yields a
countably `k`-rectifiable measure. -/
theorem isRectifiableMeasure_restrict_euclideanHausdorffMeasure_of_measurableSet {M : Set X}
    (hMm : MeasurableSet M) (hM : TauCeti.CountablyRectifiable k M) :
    IsRectifiableMeasure k (μHE[k].restrict M) := by
  refine ⟨Measure.absolutelyContinuous_restrict, M, hM, ?_⟩
  rw [Measure.restrict_apply hMm.compl, compl_inter_self, measure_empty]

/-- In a complete extended metric Borel space `X`, restricting `μHE[k]` to any countably
`k`-rectifiable set `M` (not necessarily measurable) yields a countably `k`-rectifiable measure. -/
theorem isRectifiableMeasure_restrict_euclideanHausdorffMeasure [CompleteSpace X] {M : Set X}
    (hM : TauCeti.CountablyRectifiable k M) : IsRectifiableMeasure k (μHE[k].restrict M) := by
  obtain ⟨M', hM'_meas, hMM', hM'_rect⟩ := exists_measurableSet_countablyRectifiable_superset hM
  refine ⟨Measure.absolutelyContinuous_restrict, M', hM'_rect, ?_⟩
  have hempty : M'ᶜ ∩ M = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right hMM')
  rw [Measure.restrict_apply hM'_meas.compl, hempty, measure_empty]

end RectifiableMeasures

section EuclideanWitnesses

section LowerDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a finite-dimensional real inner product space `E`, every countably `k`-rectifiable subset `M`
with `k < finrank ℝ E` has Lebesgue `volume` zero. -/
theorem volume_eq_zero_of_countablyRectifiable_of_lt_finrank {k : ℕ} {M : Set E}
    (hk : k < finrank ℝ E) (hM : TauCeti.CountablyRectifiable k M) : volume M = 0 := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  obtain ⟨F, hF, hcover⟩ := hM.exists_lipschitzWith_cover
  choose K hK using hF
  have hrange (n : ℕ) : μHE[finrank ℝ E] (range (F n)) = 0 := by
    let B : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun m ↦ Metric.ball 0 (m + 1 : ℝ)
    have huniv : (univ : Set (EuclideanSpace ℝ (Fin k))) = ⋃ m : ℕ, B m := Set.ext fun x ↦ by
      simp only [mem_univ, mem_iUnion, B, Metric.mem_ball, dist_zero_right, true_iff]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, hm.trans_le (by exact_mod_cast Nat.le_succ m)⟩
    rw [← image_univ, huniv, image_iUnion]
    refine measure_iUnion_null fun m ↦ ?_
    have hBm_fin : μHE[k] (B m) ≠ ⊤ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_ball_lt_top.ne
    have himg_le := ((hK n).lipschitzOnWith (s := B m)).euclideanHausdorffMeasure_image_le k
    have hpow_fin : ((K n : ℝ≥0∞) ^ k) * μHE[k] (B m) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hBm_fin
    exact (euclideanHausdorffMeasure_zero_or_top hk (F n '' B m)).resolve_right
      (ne_top_of_le_ne_top hpow_fin himg_le)
  have hrem : μHE[finrank ℝ E] (M \ ⋃ n, range (F n)) = 0 :=
    (euclideanHausdorffMeasure_zero_or_top hk _).resolve_right (by simp [hcover])
  have hsub : M ⊆ (M \ ⋃ n, range (F n)) ∪ ⋃ n, range (F n) := fun x hxM ↦ by
    by_cases hx : x ∈ ⋃ n, range (F n)
    · exact Or.inr hx
    · exact Or.inl ⟨hxM, hx⟩
  exact measure_mono_null hsub (measure_union_null hrem (measure_iUnion_null hrange))

/-- In a finite-dimensional real inner product space `E`, Lebesgue `volume` is never countably
`k`-rectifiable for `k < finrank ℝ E`. -/
theorem not_isRectifiableMeasure_volume_of_lt_finrank {k : ℕ} (hk : k < finrank ℝ E) :
    ¬ IsRectifiableMeasure k (volume : Measure E) := by
  rintro ⟨_, M, hM, hcompl⟩
  have hM0 : volume M = 0 := volume_eq_zero_of_countablyRectifiable_of_lt_finrank hk hM
  have huniv0 : volume (univ : Set E) = 0 := by
    rw [← union_compl_self M]; exact measure_union_null hM0 hcompl
  exact (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
    (measure_mono_null (subset_univ _) huniv0)

end LowerDimension

/-- The horizontal unit line segment `[0, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}

/-- Definitional unfolding of `MeasureTheory.planarUnitSegment`. -/
theorem planarUnitSegment_def :
    planarUnitSegment = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} := rfl

/-- Membership characterization for `MeasureTheory.planarUnitSegment`. -/
@[simp, grind =]
theorem mem_planarUnitSegment_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarUnitSegment ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 := Iff.rfl

private lemma isometry_single_zero_fin_two :
    Isometry (EuclideanSpace.single (0 : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2)) :=
  fun t₁ t₂ ↦ PiLp.edist_single_same 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) t₁ t₂

private lemma planarUnitSegment_eq_image :
    planarUnitSegment = EuclideanSpace.single (0 : Fin 2) '' Icc (0 : ℝ) 1 := by
  ext x; rw [mem_planarUnitSegment_iff, mem_image]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, ?_⟩, by rintro ⟨t, ht, rfl⟩; simp [ht]⟩
  ext i; fin_cases i <;> [simp; simpa using hx1.symm]

/-- The horizontal unit segment `planarUnitSegment` is Borel measurable in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_planarUnitSegment : MeasurableSet planarUnitSegment := by
  rw [planarUnitSegment_eq_image]
  exact (isCompact_Icc.image isometry_single_zero_fin_two.continuous).isClosed.measurableSet

/-- The horizontal unit segment `planarUnitSegment` is countably `1`-rectifiable in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem countablyRectifiable_planarUnitSegment :
    TauCeti.CountablyRectifiable 1 planarUnitSegment := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ EuclideanSpace.single (0 : Fin 2) (u 0)
  have hφ_lip : LipschitzWith 1 φ := lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [NNReal.coe_one, one_mul, isometry_single_zero_fin_two.dist_eq, dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) 0
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Icc (0 : ℝ) 1}
  have himg : φ '' A = planarUnitSegment := Set.ext fun x ↦ by
    simp only [mem_image, A, mem_ofPred_eq, mem_planarUnitSegment_iff, φ]
    refine ⟨by rintro ⟨u, hu, rfl⟩; simp [hu], fun ⟨hx0, hx1⟩ ↦ ?_⟩
    refine ⟨EuclideanSpace.single 0 (x 0), by simpa using hx0, ?_⟩
    ext i; fin_cases i <;> [simp; simpa using hx1.symm]
  exact himg ▸ TauCeti.CountablyRectifiable.of_lipschitzOnWith hφ_lip.lipschitzOnWith

/-- The horizontal unit segment `planarUnitSegment` has `1`-dimensional Euclidean Hausdorff measure
equal to `1`. -/
theorem euclideanHausdorffMeasure_planarUnitSegment : μHE[1] planarUnitSegment = 1 := by
  rw [planarUnitSegment_eq_image, isometry_single_zero_fin_two.euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- Positive Euclidean witness: `μHE[1]` restricted to `planarUnitSegment` is a nonzero countably
`1`-rectifiable measure on `EuclideanSpace ℝ (Fin 2)` of total mass `1`. -/
theorem isRectifiableMeasure_restrict_planarUnitSegment :
    IsRectifiableMeasure 1 (μHE[1].restrict planarUnitSegment) ∧
      (μHE[1].restrict planarUnitSegment) univ = 1 := by
  refine ⟨isRectifiableMeasure_restrict_euclideanHausdorffMeasure
    countablyRectifiable_planarUnitSegment, ?_⟩
  rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_planarUnitSegment]

/-- Negative witness for `PurelyUnrectifiable`: the horizontal unit segment `planarUnitSegment` in
`EuclideanSpace ℝ (Fin 2)` is not purely `1`-unrectifiable. -/
theorem not_purelyUnrectifiable_planarUnitSegment : ¬ PurelyUnrectifiable 1 planarUnitSegment := by
  intro hU
  have h0 := hU.measure_eq_zero_of_countablyRectifiable countablyRectifiable_planarUnitSegment
  rw [euclideanHausdorffMeasure_planarUnitSegment] at h0; exact one_ne_zero h0

/-- Nonempty positive witness for `PurelyUnrectifiable`: every singleton `{x}` in
`EuclideanSpace ℝ (Fin 2)` is purely `1`-unrectifiable. -/
theorem purelyUnrectifiable_singleton_euclideanSpace_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    PurelyUnrectifiable 1 ({x} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply PurelyUnrectifiable.of_null
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + EuclideanSpace.single (0 : Fin 2) t
  have hψ_iso : Isometry ψ := (isometry_add_left x).comp isometry_single_zero_fin_two
  have himg : ψ '' ({0} : Set ℝ) = {x} := by simp [ψ]
  rw [← himg, hψ_iso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
    hausdorffMeasure_real, measure_singleton]

/-- Negative witness for `IsRectifiableMeasure`: two-dimensional Lebesgue `volume` on
`EuclideanSpace ℝ (Fin 2)` is not countably `1`-rectifiable. -/
theorem not_isRectifiableMeasure_volume_euclideanSpace_fin_two :
    ¬ IsRectifiableMeasure 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  apply not_isRectifiableMeasure_volume_of_lt_finrank
  rw [finrank_euclideanSpace_fin]; decide

private lemma volume_planarUnitSquare_ne_zero :
    volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ≠ 0 := by
  intro h0
  let c : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (2⁻¹ : ℝ) + EuclideanSpace.single 1 (2⁻¹ : ℝ)
  have hball : Metric.ball c (4⁻¹ : ℝ) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := fun x hx i ↦ by
    have hdist : ‖x - c‖ < 4⁻¹ := by simpa [dist_eq_norm] using hx
    have hcoord : (x - c) i = x i - 2⁻¹ := by fin_cases i <;> simp [c]
    have hi : |x i - 2⁻¹| ≤ ‖x - c‖ := by simpa [hcoord] using PiLp.norm_apply_le (x - c) i
    have habs : |x i - 2⁻¹| < 4⁻¹ := hi.trans_lt hdist
    rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
  exact (Metric.measure_ball_pos volume c (by norm_num : (0 : ℝ) < 4⁻¹)).ne'
    (measure_mono_null hball h0)

/-- The unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)` is not countably `1`-rectifiable. -/
theorem not_countablyRectifiable_one_planarUnitSquare :
    ¬ TauCeti.CountablyRectifiable 1
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := fun hR ↦
  volume_planarUnitSquare_ne_zero (volume_eq_zero_of_countablyRectifiable_of_lt_finrank
    (by rw [finrank_euclideanSpace_fin]; decide) hR)

/-- The unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)` is not purely `2`-unrectifiable. -/
theorem not_purelyUnrectifiable_two_planarUnitSquare :
    ¬ PurelyUnrectifiable 2 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  rw [purelyUnrectifiable_euclideanSpace_iff]; exact volume_planarUnitSquare_ne_zero

end EuclideanWitnesses

end MeasureTheory

end
