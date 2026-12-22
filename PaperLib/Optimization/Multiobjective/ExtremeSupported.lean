module

public import PaperLib.Optimization.Multiobjective.Domination

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Extreme Supported Nondominated Points and Lower Convex Hull Representation

This module develops supported and extreme supported nondominated points, their decision-space
counterparts, representative sets, equivalent convex-hull and weighted-sum characterizations,
recursive lexicographic existence on compact sets, the lower-convex-hull representation theorem
for compact objective images with finitely many extreme supported nondominated points, and explicit
`Fin 2 → ℝ` positive and sharpness witnesses:

- **Image-space Pareto front and supported/extreme supported definitions**: `paretoFrontSet` and
  its bridge to `paretoFront` and `UpperSetlessLe`, `IsSupportedNondominated`,
  `IsExtremeSupportedNondominated`, `supportedNondominatedSet`, `extremeSupportedNondominatedSet`,
  inclusion lemmas, `Fin m` / `Finset` convex-combination equivalences, `IsSupportedEfficient`,
  `IsExtremeSupportedEfficient`, `IsRepresentativeSet`, and
  `IsExtremeSupportedRepresentativeSet`.
- **Characterizations and lexicographic existence**: sufficiency of strictly positive weighted-sum
  minimizers and unique minimizers (`isSupportedNondominated_of_isMinOn_weighted`,
  `isExtremeSupportedNondominated_of_unique_isMinOn_weighted`), domination-property convex-hull
  equivalences (`isExtremeSupportedNondominated_iff_not_exists_le_convexHull`,
  `isSupportedNondominated_iff_not_exists_lt_convexHull`), and recursive lexicographic minima
  (`lexMinSet`, `lexMinPoint`, `exists_mem_extremeSupportedNondominatedSet_of_isCompact`).
- **Lower-convex-hull representation theorem**: for compact `Y : Set (ι → ℝ)` (`[Finite ι]`)
  with finite nonempty `extremeSupportedNondominatedSet Y`, the inclusion
  `Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : ι → ℝ | 0 ≤ d}`, strict
  convex-combination domination outside `extremeSupportedNondominatedSet Y`, and strict positive
  weighted-sum support for every extreme supported nondominated point via
  `geometric_hahn_banach_compact_closed`.
- **Nontrivial `Fin 2 → ℝ` witnesses and sharpness**: concrete positive witness on
  `{(0, 4), (1, 2), (2, 1), (4, 0)}` and a sharpness counterexample on the lower-left circular arc
  `{(Real.cos θ, Real.sin θ) | θ ∈ [π, 3π/2]}` showing that finiteness of
  `extremeSupportedNondominatedSet Y` cannot be dropped for strictly positive weighted-sum support.

## Main declarations

- `Multiobjective.paretoFrontSet`, `Multiobjective.paretoFront_eq_paretoFrontSet`,
  `Multiobjective.hasDominationProperty_iff_upperSetlessLe_paretoFrontSet`.
- `Multiobjective.IsSupportedNondominated`, `Multiobjective.IsExtremeSupportedNondominated`,
  `Multiobjective.supportedNondominatedSet`, `Multiobjective.extremeSupportedNondominatedSet`,
  `Multiobjective.IsSupportedEfficient`, `Multiobjective.IsExtremeSupportedEfficient`,
  `Multiobjective.IsRepresentativeSet`, `Multiobjective.IsExtremeSupportedRepresentativeSet`.
- `Multiobjective.isSupportedNondominated_of_isMinOn_weighted`,
  `Multiobjective.isExtremeSupportedNondominated_of_unique_isMinOn_weighted`,
  `Multiobjective.isExtremeSupportedNondominated_iff_not_exists_le_convexHull`,
  `Multiobjective.isSupportedNondominated_iff_not_exists_lt_convexHull`,
  `Multiobjective.lexMinSet`, `Multiobjective.lexMinPoint`,
  `Multiobjective.exists_mem_extremeSupportedNondominatedSet_of_isCompact`.
- `Multiobjective.subset_convexHull_extremeSupportedNondominatedSet_add_orthant`,
  `Multiobjective.exists_convexHull_extremeSupportedNondominatedSet_le`,
  `Multiobjective.exists_pos_weights_strictMin_of_mem_extremeSupportedNondominatedSet`,
  `Multiobjective.exists_pos_weights_strictMin_on_of_mem_extremeSupportedNondominatedSet`.
- `Multiobjective.esnFourPointSet`,
  `Multiobjective.extremeSupportedNondominatedSet_esnFourPointSet_eq`,
  `Multiobjective.lowerLeftArc`, `Multiobjective.isCompact_lowerLeftArc`,
  `Multiobjective.negOne_zero_mem_extremeSupportedNondominatedSet_lowerLeftArc`,
  `Multiobjective.not_exists_pos_weights_isMinOn_lowerLeftArc`.

## References

* Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel, *Approaches for Biobjective Integer
  Linear Robust Optimization*, arXiv:2311.01883 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open scoped Pointwise

/-! ### Image-space Pareto front and convex-hull helpers -/

section ParetoFrontSet

/-- The image-space Pareto front `paretoFrontSet Y` of a set `Y ⊆ ι → ℝ`: points `y ∈ Y`
admitting no `y' ∈ Y` with `y' < y` in `Pi.preorder`. -/
def paretoFrontSet {ι : Type*} (Y : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y ∈ Y | ∀ y' ∈ Y, ¬ y' < y}

/-- Definitional equality for `Multiobjective.paretoFrontSet`. -/
theorem paretoFrontSet_def {ι : Type*} (Y : Set (ι → ℝ)) :
    paretoFrontSet Y = {y ∈ Y | ∀ y' ∈ Y, ¬ y' < y} := rfl

/-- Membership characterization for `Multiobjective.paretoFrontSet`. -/
@[simp, grind =]
theorem mem_paretoFrontSet_iff {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ paretoFrontSet Y ↔ y ∈ Y ∧ ∀ y' ∈ Y, ¬ y' < y := Iff.rfl

/-- Every point of `paretoFrontSet Y` belongs to `Y`. -/
theorem paretoFrontSet_subset {ι : Type*} (Y : Set (ι → ℝ)) : paretoFrontSet Y ⊆ Y :=
  fun _ hy ↦ hy.1

/-- Identification of `paretoFront S J` with `paretoFrontSet (J '' S)`. -/
theorem paretoFront_eq_paretoFrontSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    paretoFront S J = paretoFrontSet (J '' S) := by
  ext y
  simp only [mem_paretoFront_iff, isEfficient_iff, mem_paretoFrontSet_iff, Set.mem_image]
  constructor
  · rintro ⟨u, ⟨hu, hnot⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hnot v hv⟩
  · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
    exact ⟨u, ⟨hu, fun v hv ↦ hnot (J v) ⟨v, hv, rfl⟩⟩, rfl⟩

/-- Every set `Y : Set (ι → ℝ)` satisfies `paretoFrontSet Y = paretoFront Y id`. -/
theorem paretoFrontSet_eq_paretoFront_id {ι : Type*} (Y : Set (ι → ℝ)) :
    paretoFrontSet Y = paretoFront Y id := by
  rw [paretoFront_eq_paretoFrontSet, Set.image_id]

/-- Equivalence between `HasDominationProperty S J` and
`UpperSetlessLe (paretoFrontSet (J '' S)) (J '' S)`. -/
theorem hasDominationProperty_iff_upperSetlessLe_paretoFrontSet {U ι : Type*} {S : Set U}
    {J : U → ι → ℝ} :
    HasDominationProperty S J ↔ UpperSetlessLe (paretoFrontSet (J '' S)) (J '' S) := by
  rw [hasDominationProperty_iff_upperSetlessLe, paretoFront_eq_paretoFrontSet]

/-- Any compact set `Y : Set (ι → ℝ)` (`[Finite ι]`) satisfies
`UpperSetlessLe (paretoFrontSet Y) Y`. -/
theorem upperSetlessLe_paretoFrontSet_of_isCompact {ι : Type*} [Finite ι] {Y : Set (ι → ℝ)}
    (hY_comp : IsCompact Y) : UpperSetlessLe (paretoFrontSet Y) Y := by
  have hdom : HasDominationProperty Y id :=
    hasDominationProperty_of_isCompact hY_comp continuousOn_id
  simpa only [Set.image_id] using hasDominationProperty_iff_upperSetlessLe_paretoFrontSet.mp hdom

end ParetoFrontSet

section ConvexHullHelpers

private lemma mem_convexHull_iff_exists_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {u : E} :
    u ∈ convexHull ℝ s ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → E),
        (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ (∀ k, v k ∈ s) ∧ ∑ k, α k • v k = u := by
  classical
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨κ, _, w, z, hw₀, hw₁, hz, hu⟩
    have hκ_ne : Nonempty κ := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hw₁
    let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    refine ⟨Fintype.card κ, Fintype.card_pos, fun k ↦ w (e k), fun k ↦ z (e k),
      fun k ↦ hw₀ (e k), ?_, fun k ↦ hz (e k), ?_⟩
    · simpa only [← hw₁] using Fintype.sum_equiv e (fun k ↦ w (e k)) w fun _ ↦ rfl
    · simpa only [← hu] using
        Fintype.sum_equiv e (fun k ↦ w (e k) • z (e k)) (fun i ↦ w i • z i) fun _ ↦ rfl
  · rintro ⟨m, _, α, v, hα₀, hα₁, hv, hu⟩
    exact ⟨Fin m, inferInstance, α, v, hα₀, hα₁, hv, hu⟩

private lemma mem_convexHull_iff_exists_fin_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {u : E} :
    u ∈ convexHull ℝ s ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → E),
        (∀ k, 0 < α k) ∧ ∑ k, α k = 1 ∧ (∀ k, v k ∈ s) ∧ ∑ k, α k • v k = u := by
  classical
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨κ, _, w, z, hw₀, hw₁, hz, hu⟩
    let t : Finset κ := Finset.univ.filter fun i ↦ 0 < w i
    have ht_ne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hwz : ∀ i : κ, w i = 0 := fun i ↦ by
        have hnot : i ∉ t := by rw [h]; exact Finset.notMem_empty i
        exact le_antisymm (not_lt.mp (by simpa [t] using hnot)) (hw₀ i)
      simp [hwz] at hw₁
    let e : Fin t.card ≃ t := (Finset.equivFin t).symm
    have hw_zero : ∀ i ∉ t, w i = 0 := fun i hi ↦
      le_antisymm (not_lt.mp (by simpa [t] using hi)) (hw₀ i)
    refine ⟨t.card, ht_ne.card_pos, fun k ↦ w (e k).val, fun k ↦ z (e k).val,
      fun k ↦ (Finset.mem_filter.mp (e k).property).2, ?_, fun k ↦ hz (e k).val, ?_⟩
    · rw [Fintype.sum_equiv e (fun k ↦ w (e k).val) (fun i : t ↦ w i.val) fun _ ↦ rfl,
        Finset.sum_coe_sort t w,
        Finset.sum_subset (Finset.subset_univ t) (fun i _ hi ↦ hw_zero i hi), hw₁]
    · rw [Fintype.sum_equiv e (fun k ↦ w (e k).val • z (e k).val) (fun i : t ↦ w i.val • z i.val)
          fun _ ↦ rfl,
        Finset.sum_coe_sort t (fun i ↦ w i • z i),
        Finset.sum_subset (Finset.subset_univ t) (fun i _ hi ↦ by rw [hw_zero i hi, zero_smul]), hu]
  · rintro ⟨m, _, α, v, hα₀, hα₁, hv, hu⟩
    exact ⟨Fin m, inferInstance, α, v, fun k ↦ (hα₀ k).le, hα₁, hv, hu⟩

end ConvexHullHelpers

/-! ### Supported and extreme supported nondominated/efficient definitions -/

section SupportedDefinitions

/-- A point `y : ι → ℝ` is supported nondominated for `Y` if `y ∈ paretoFrontSet Y` and no point
in `convexHull ℝ (paretoFrontSet Y \ {y})` strictly dominates `y`. -/
def IsSupportedNondominated {ι : Type*} (Y : Set (ι → ℝ)) (y : ι → ℝ) : Prop :=
  y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u < y

/-- Definitional equality for `Multiobjective.IsSupportedNondominated`. -/
theorem isSupportedNondominated_def {ι : Type*} (Y : Set (ι → ℝ)) (y : ι → ℝ) :
    IsSupportedNondominated Y y =
      (y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u < y) := rfl

/-- Logical characterization of `Multiobjective.IsSupportedNondominated`. -/
@[simp, grind =]
theorem isSupportedNondominated_iff {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    IsSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u < y := Iff.rfl

/-- Nondominance projection for `IsSupportedNondominated`. -/
theorem IsSupportedNondominated.mem_paretoFrontSet {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ}
    (h : IsSupportedNondominated Y y) : y ∈ paretoFrontSet Y := h.1

/-- Membership projection for `IsSupportedNondominated`. -/
theorem IsSupportedNondominated.mem {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ}
    (h : IsSupportedNondominated Y y) : y ∈ Y := h.1.1

/-- Convex-hull non-domination projection for `IsSupportedNondominated`. -/
theorem IsSupportedNondominated.not_lt_convexHull {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ}
    (h : IsSupportedNondominated Y y) {u : ι → ℝ}
    (hu : u ∈ convexHull ℝ (paretoFrontSet Y \ {y})) : ¬ u < y := h.2 u hu

/-- A point `y : ι → ℝ` is extreme supported nondominated for `Y` if `y ∈ paretoFrontSet Y` and no
point in `convexHull ℝ (paretoFrontSet Y \ {y})` weakly dominates `y`. -/
def IsExtremeSupportedNondominated {ι : Type*} (Y : Set (ι → ℝ)) (y : ι → ℝ) : Prop :=
  y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u ≤ y

/-- Definitional equality for `Multiobjective.IsExtremeSupportedNondominated`. -/
theorem isExtremeSupportedNondominated_def {ι : Type*} (Y : Set (ι → ℝ)) (y : ι → ℝ) :
    IsExtremeSupportedNondominated Y y =
      (y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u ≤ y) := rfl

/-- Logical characterization of `Multiobjective.IsExtremeSupportedNondominated`. -/
@[simp, grind =]
theorem isExtremeSupportedNondominated_iff {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    IsExtremeSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧ ∀ u ∈ convexHull ℝ (paretoFrontSet Y \ {y}), ¬ u ≤ y := Iff.rfl

/-- Nondominance projection for `IsExtremeSupportedNondominated`. -/
theorem IsExtremeSupportedNondominated.mem_paretoFrontSet {ι : Type*} {Y : Set (ι → ℝ)}
    {y : ι → ℝ} (h : IsExtremeSupportedNondominated Y y) : y ∈ paretoFrontSet Y := h.1

/-- Membership projection for `IsExtremeSupportedNondominated`. -/
theorem IsExtremeSupportedNondominated.mem {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ}
    (h : IsExtremeSupportedNondominated Y y) : y ∈ Y := h.1.1

/-- Convex-hull non-domination projection for `IsExtremeSupportedNondominated`. -/
theorem IsExtremeSupportedNondominated.not_le_convexHull {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ}
    (h : IsExtremeSupportedNondominated Y y) {u : ι → ℝ}
    (hu : u ∈ convexHull ℝ (paretoFrontSet Y \ {y})) : ¬ u ≤ y := h.2 u hu

/-- Every extreme supported nondominated point is supported nondominated. -/
theorem IsExtremeSupportedNondominated.isSupportedNondominated {ι : Type*} {Y : Set (ι → ℝ)}
    {y : ι → ℝ} (h : IsExtremeSupportedNondominated Y y) : IsSupportedNondominated Y y :=
  ⟨h.1, fun u hu hlt ↦ h.2 u hu hlt.le⟩

/-- The set `supportedNondominatedSet Y` of supported nondominated points of `Y`. -/
def supportedNondominatedSet {ι : Type*} (Y : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | IsSupportedNondominated Y y}

/-- Definitional equality for `Multiobjective.supportedNondominatedSet`. -/
theorem supportedNondominatedSet_def {ι : Type*} (Y : Set (ι → ℝ)) :
    supportedNondominatedSet Y = {y | IsSupportedNondominated Y y} := rfl

/-- Membership characterization for `Multiobjective.supportedNondominatedSet`. -/
@[simp, grind =]
theorem mem_supportedNondominatedSet_iff {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ supportedNondominatedSet Y ↔ IsSupportedNondominated Y y := Iff.rfl

/-- The set `extremeSupportedNondominatedSet Y` of extreme supported nondominated points of `Y`. -/
def extremeSupportedNondominatedSet {ι : Type*} (Y : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | IsExtremeSupportedNondominated Y y}

/-- Definitional equality for `Multiobjective.extremeSupportedNondominatedSet`. -/
theorem extremeSupportedNondominatedSet_def {ι : Type*} (Y : Set (ι → ℝ)) :
    extremeSupportedNondominatedSet Y = {y | IsExtremeSupportedNondominated Y y} := rfl

/-- Membership characterization for `Multiobjective.extremeSupportedNondominatedSet`. -/
@[simp, grind =]
theorem mem_extremeSupportedNondominatedSet_iff {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ extremeSupportedNondominatedSet Y ↔ IsExtremeSupportedNondominated Y y := Iff.rfl

/-- `extremeSupportedNondominatedSet Y` is contained in `supportedNondominatedSet Y`. -/
theorem extremeSupportedNondominatedSet_subset_supportedNondominatedSet {ι : Type*}
    (Y : Set (ι → ℝ)) : extremeSupportedNondominatedSet Y ⊆ supportedNondominatedSet Y :=
  fun _ hy ↦ hy.isSupportedNondominated

/-- `supportedNondominatedSet Y` is contained in `paretoFrontSet Y`. -/
theorem supportedNondominatedSet_subset_paretoFrontSet {ι : Type*} (Y : Set (ι → ℝ)) :
    supportedNondominatedSet Y ⊆ paretoFrontSet Y :=
  fun _ hy ↦ hy.mem_paretoFrontSet

/-- `extremeSupportedNondominatedSet Y` is contained in `paretoFrontSet Y`. -/
theorem extremeSupportedNondominatedSet_subset_paretoFrontSet {ι : Type*} (Y : Set (ι → ℝ)) :
    extremeSupportedNondominatedSet Y ⊆ paretoFrontSet Y :=
  (extremeSupportedNondominatedSet_subset_supportedNondominatedSet Y).trans
    (supportedNondominatedSet_subset_paretoFrontSet Y)

/-- `supportedNondominatedSet Y` is contained in `Y`. -/
theorem supportedNondominatedSet_subset {ι : Type*} (Y : Set (ι → ℝ)) :
    supportedNondominatedSet Y ⊆ Y :=
  (supportedNondominatedSet_subset_paretoFrontSet Y).trans (paretoFrontSet_subset Y)

/-- `extremeSupportedNondominatedSet Y` is contained in `Y`. -/
theorem extremeSupportedNondominatedSet_subset {ι : Type*} (Y : Set (ι → ℝ)) :
    extremeSupportedNondominatedSet Y ⊆ Y :=
  (extremeSupportedNondominatedSet_subset_paretoFrontSet Y).trans (paretoFrontSet_subset Y)

/-- Finite `Fin m` convex-combination characterization of `IsSupportedNondominated`. -/
theorem isSupportedNondominated_iff_not_exists_fin {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    IsSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧
        ¬ ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → ι → ℝ),
          (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ (∀ k, v k ∈ paretoFrontSet Y \ {y}) ∧
            ∑ k, α k • v k < y := by
  refine and_congr_right fun _ ↦ ⟨fun h ⟨m, _, α, v, hα₀, hα₁, hv, hlt⟩ ↦
    h _ (mem_convexHull_of_exists_fintype α v hα₀ hα₁ hv rfl) hlt, fun h u hu hlt ↦ ?_⟩
  obtain ⟨m, hm, α, v, hα₀, hα₁, hv, rfl⟩ := mem_convexHull_iff_exists_fin.mp hu
  exact h ⟨m, hm, α, v, hα₀, hα₁, hv, hlt⟩

/-- Finite `Fin m` convex-combination characterization of `IsExtremeSupportedNondominated`. -/
theorem isExtremeSupportedNondominated_iff_not_exists_fin {ι : Type*} {Y : Set (ι → ℝ)}
    {y : ι → ℝ} :
    IsExtremeSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧
        ¬ ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → ι → ℝ),
          (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ (∀ k, v k ∈ paretoFrontSet Y \ {y}) ∧
            ∑ k, α k • v k ≤ y := by
  refine and_congr_right fun _ ↦ ⟨fun h ⟨m, _, α, v, hα₀, hα₁, hv, hle⟩ ↦
    h _ (mem_convexHull_of_exists_fintype α v hα₀ hα₁ hv rfl) hle, fun h u hu hle ↦ ?_⟩
  obtain ⟨m, hm, α, v, hα₀, hα₁, hv, rfl⟩ := mem_convexHull_iff_exists_fin.mp hu
  exact h ⟨m, hm, α, v, hα₀, hα₁, hv, hle⟩

/-- `Finset` convex-combination characterization of `IsSupportedNondominated`. -/
theorem isSupportedNondominated_iff_not_exists_finset {ι : Type*} {Y : Set (ι → ℝ)} {y : ι → ℝ} :
    IsSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧
        ¬ ∃ (t : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ),
          (t : Set (ι → ℝ)) ⊆ paretoFrontSet Y \ {y} ∧
            (∀ v ∈ t, 0 ≤ w v) ∧ ∑ v ∈ t, w v = 1 ∧ ∑ v ∈ t, w v • v < y := by
  refine and_congr_right fun _ ↦ ⟨fun h ⟨t, w, ht, hw₀, hw₁, hlt⟩ ↦
    h _ (convexHull_mono ht ((Finset.mem_convexHull' (R := ℝ)).mpr ⟨w, hw₀, hw₁, rfl⟩)) hlt,
    fun h u hu hlt ↦ ?_⟩
  rw [convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion] at hu
  obtain ⟨t, ht⟩ := hu; rw [Set.mem_iUnion] at ht
  obtain ⟨ht_sub, hut⟩ := ht
  obtain ⟨w, hw₀, hw₁, rfl⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hut
  exact h ⟨t, w, ht_sub, hw₀, hw₁, hlt⟩

/-- `Finset` convex-combination characterization of `IsExtremeSupportedNondominated`. -/
theorem isExtremeSupportedNondominated_iff_not_exists_finset {ι : Type*} {Y : Set (ι → ℝ)}
    {y : ι → ℝ} :
    IsExtremeSupportedNondominated Y y ↔
      y ∈ paretoFrontSet Y ∧
        ¬ ∃ (t : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ),
          (t : Set (ι → ℝ)) ⊆ paretoFrontSet Y \ {y} ∧
            (∀ v ∈ t, 0 ≤ w v) ∧ ∑ v ∈ t, w v = 1 ∧ ∑ v ∈ t, w v • v ≤ y := by
  refine and_congr_right fun _ ↦ ⟨fun h ⟨t, w, ht, hw₀, hw₁, hle⟩ ↦
    h _ (convexHull_mono ht ((Finset.mem_convexHull' (R := ℝ)).mpr ⟨w, hw₀, hw₁, rfl⟩)) hle,
    fun h u hu hle ↦ ?_⟩
  rw [convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion] at hu
  obtain ⟨t, ht⟩ := hu; rw [Set.mem_iUnion] at ht
  obtain ⟨ht_sub, hut⟩ := ht
  obtain ⟨w, hw₀, hw₁, rfl⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hut
  exact h ⟨t, w, ht_sub, hw₀, hw₁, hle⟩

/-- A decision `x : U` is supported efficient on `S` for `J` if `x ∈ S` and `J x` is supported
nondominated in `J '' S`. -/
def IsSupportedEfficient {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (x : U) : Prop :=
  x ∈ S ∧ IsSupportedNondominated (J '' S) (J x)

/-- Definitional equality for `Multiobjective.IsSupportedEfficient`. -/
theorem isSupportedEfficient_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (x : U) :
    IsSupportedEfficient S J x = (x ∈ S ∧ IsSupportedNondominated (J '' S) (J x)) := rfl

/-- Logical characterization of `Multiobjective.IsSupportedEfficient`. -/
@[simp, grind =]
theorem isSupportedEfficient_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {x : U} :
    IsSupportedEfficient S J x ↔ x ∈ S ∧ IsSupportedNondominated (J '' S) (J x) := Iff.rfl

/-- Feasibility projection for `IsSupportedEfficient`. -/
theorem IsSupportedEfficient.mem {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {x : U}
    (h : IsSupportedEfficient S J x) : x ∈ S := h.1

/-- Nondominance projection for `IsSupportedEfficient`. -/
theorem IsSupportedEfficient.isSupportedNondominated {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {x : U} (h : IsSupportedEfficient S J x) : IsSupportedNondominated (J '' S) (J x) := h.2

/-- Every supported efficient decision is Pareto efficient. -/
theorem IsSupportedEfficient.isEfficient {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {x : U}
    (h : IsSupportedEfficient S J x) : IsEfficient S J x :=
  ⟨h.1, fun u hu ↦ h.2.mem_paretoFrontSet.2 (J u) ⟨u, hu, rfl⟩⟩

/-- A decision `x : U` is extreme supported efficient on `S` for `J` if `x ∈ S` and `J x` is
extreme supported nondominated in `J '' S`. -/
def IsExtremeSupportedEfficient {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (x : U) : Prop :=
  x ∈ S ∧ IsExtremeSupportedNondominated (J '' S) (J x)

/-- Definitional equality for `Multiobjective.IsExtremeSupportedEfficient`. -/
theorem isExtremeSupportedEfficient_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (x : U) :
    IsExtremeSupportedEfficient S J x =
      (x ∈ S ∧ IsExtremeSupportedNondominated (J '' S) (J x)) := rfl

/-- Logical characterization of `Multiobjective.IsExtremeSupportedEfficient`. -/
@[simp, grind =]
theorem isExtremeSupportedEfficient_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {x : U} :
    IsExtremeSupportedEfficient S J x ↔
      x ∈ S ∧ IsExtremeSupportedNondominated (J '' S) (J x) := Iff.rfl

/-- Feasibility projection for `IsExtremeSupportedEfficient`. -/
theorem IsExtremeSupportedEfficient.mem {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {x : U}
    (h : IsExtremeSupportedEfficient S J x) : x ∈ S := h.1

/-- Nondominance projection for `IsExtremeSupportedEfficient`. -/
theorem IsExtremeSupportedEfficient.isExtremeSupportedNondominated {U ι : Type*} {S : Set U}
    {J : U → ι → ℝ} {x : U} (h : IsExtremeSupportedEfficient S J x) :
    IsExtremeSupportedNondominated (J '' S) (J x) := h.2

/-- Every extreme supported efficient decision is supported efficient. -/
theorem IsExtremeSupportedEfficient.isSupportedEfficient {U ι : Type*} {S : Set U}
    {J : U → ι → ℝ} {x : U} (h : IsExtremeSupportedEfficient S J x) :
    IsSupportedEfficient S J x :=
  ⟨h.1, h.2.isSupportedNondominated⟩

/-- Every extreme supported efficient decision is Pareto efficient. -/
theorem IsExtremeSupportedEfficient.isEfficient {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {x : U} (h : IsExtremeSupportedEfficient S J x) : IsEfficient S J x :=
  h.isSupportedEfficient.isEfficient

/-- A subset `R ⊆ S` is a representative set of efficient solutions for `(S, J)` if
`J '' R = paretoFront S J`. -/
def IsRepresentativeSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (R : Set U) : Prop :=
  R ⊆ S ∧ J '' R = paretoFront S J

/-- Definitional equality for `Multiobjective.IsRepresentativeSet`. -/
theorem isRepresentativeSet_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (R : Set U) :
    IsRepresentativeSet S J R = (R ⊆ S ∧ J '' R = paretoFront S J) := rfl

/-- Logical characterization of `Multiobjective.IsRepresentativeSet`. -/
@[simp, grind =]
theorem isRepresentativeSet_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {R : Set U} :
    IsRepresentativeSet S J R ↔ R ⊆ S ∧ J '' R = paretoFront S J := Iff.rfl

/-- Subset inclusion projection for `IsRepresentativeSet`. -/
theorem IsRepresentativeSet.subset {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {R : Set U}
    (h : IsRepresentativeSet S J R) : R ⊆ S := h.1

/-- Image equality projection for `IsRepresentativeSet`. -/
theorem IsRepresentativeSet.image_eq {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {R : Set U}
    (h : IsRepresentativeSet S J R) : J '' R = paretoFront S J := h.2

/-- Every element of a representative set `R` is Pareto efficient on `S`. -/
theorem IsRepresentativeSet.isEfficient_of_mem {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {R : Set U} (h : IsRepresentativeSet S J R) {x : U} (hx : x ∈ R) : IsEfficient S J x := by
  have hpf : J x ∈ paretoFrontSet (J '' S) := by
    rw [← paretoFront_eq_paretoFrontSet, ← h.2]; exact ⟨x, hx, rfl⟩
  exact ⟨h.1 hx, fun u hu ↦ hpf.2 (J u) ⟨u, hu, rfl⟩⟩

/-- A subset `R ⊆ S` is a representative set of extreme supported efficient solutions for `(S, J)`
if `J '' R = extremeSupportedNondominatedSet (J '' S)`. -/
def IsExtremeSupportedRepresentativeSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ)
    (R : Set U) : Prop :=
  R ⊆ S ∧ J '' R = extremeSupportedNondominatedSet (J '' S)

/-- Definitional equality for `Multiobjective.IsExtremeSupportedRepresentativeSet`. -/
theorem isExtremeSupportedRepresentativeSet_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ)
    (R : Set U) :
    IsExtremeSupportedRepresentativeSet S J R =
      (R ⊆ S ∧ J '' R = extremeSupportedNondominatedSet (J '' S)) := rfl

/-- Logical characterization of `Multiobjective.IsExtremeSupportedRepresentativeSet`. -/
@[simp, grind =]
theorem isExtremeSupportedRepresentativeSet_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {R : Set U} :
    IsExtremeSupportedRepresentativeSet S J R ↔
      R ⊆ S ∧ J '' R = extremeSupportedNondominatedSet (J '' S) := Iff.rfl

/-- Subset inclusion projection for `IsExtremeSupportedRepresentativeSet`. -/
theorem IsExtremeSupportedRepresentativeSet.subset {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {R : Set U} (h : IsExtremeSupportedRepresentativeSet S J R) : R ⊆ S := h.1

/-- Image equality projection for `IsExtremeSupportedRepresentativeSet`. -/
theorem IsExtremeSupportedRepresentativeSet.image_eq {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {R : Set U} (h : IsExtremeSupportedRepresentativeSet S J R) :
    J '' R = extremeSupportedNondominatedSet (J '' S) := h.2

/-- Every element of an extreme supported representative set `R` is extreme supported efficient on
`S`. -/
theorem IsExtremeSupportedRepresentativeSet.isExtremeSupportedEfficient_of_mem {U ι : Type*}
    {S : Set U} {J : U → ι → ℝ} {R : Set U} (h : IsExtremeSupportedRepresentativeSet S J R)
    {x : U} (hx : x ∈ R) : IsExtremeSupportedEfficient S J x := by
  refine ⟨h.1 hx, ?_⟩
  rw [← mem_extremeSupportedNondominatedSet_iff, ← h.2]; exact ⟨x, hx, rfl⟩

end SupportedDefinitions

/-! ### Characterizations and lexicographic existence -/

section CharacterizationsAndLexMin

/-- Any minimizer `yStar ∈ Y` of a strictly positive weighted sum `∑ i, w i * z i` over `Y` is
supported nondominated. -/
theorem isSupportedNondominated_of_isMinOn_weighted {ι : Type*} [Fintype ι] {Y : Set (ι → ℝ)}
    {w : ι → ℝ} {yStar : ι → ℝ} (hy : yStar ∈ Y) (hw : ∀ i, 0 < w i)
    (hmin : IsMinOn (fun z ↦ ∑ i, w i * z i) Y yStar) : IsSupportedNondominated Y yStar := by
  refine ⟨⟨hy, fun y' hy' hlt ↦ not_lt_of_ge (hmin hy')
    (weightedObj_strictMono_of_pos (J := id) hw hlt)⟩, fun u hu hlt ↦ ?_⟩
  have hconv : Convex ℝ {z : ι → ℝ | ∑ i, w i * yStar i ≤ ∑ i, w i * z i} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change ∑ i, w i * yStar i ≤ ∑ i, w i * (a * z₁ i + b * z₂ i)
    calc ∑ i, w i * yStar i = a * (∑ i, w i * yStar i) + b * (∑ i, w i * yStar i) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ i, w i * z₁ i) + b * (∑ i, w i * z₂ i) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = ∑ i, w i * (a * z₁ i + b * z₂ i) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hle : ∑ i, w i * yStar i ≤ ∑ i, w i * u i :=
    convexHull_min (fun z (hz : z ∈ paretoFrontSet Y \ {yStar}) ↦
      hmin (paretoFrontSet_subset Y hz.1)) hconv hu
  exact not_lt_of_ge hle (weightedObj_strictMono_of_pos (J := id) hw hlt)

/-- Any unique minimizer `yStar ∈ Y` of a strictly positive weighted sum `∑ i, w i * z i` over
`Y` is extreme supported nondominated. -/
theorem isExtremeSupportedNondominated_of_unique_isMinOn_weighted {ι : Type*} [Fintype ι]
    {Y : Set (ι → ℝ)} {w : ι → ℝ} {yStar : ι → ℝ} (hy : yStar ∈ Y) (hw : ∀ i, 0 < w i)
    (hmin : IsMinOn (fun z ↦ ∑ i, w i * z i) Y yStar)
    (huniq : ∀ z ∈ Y, IsMinOn (fun z ↦ ∑ i, w i * z i) Y z → z = yStar) :
    IsExtremeSupportedNondominated Y yStar := by
  refine ⟨(isSupportedNondominated_of_isMinOn_weighted hy hw hmin).1, fun u hu hle ↦ ?_⟩
  have hconv : Convex ℝ {z : ι → ℝ | ∑ i, w i * yStar i < ∑ i, w i * z i} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change ∑ i, w i * yStar i < ∑ i, w i * (a * z₁ i + b * z₂ i)
    have hlt : ∑ i, w i * yStar i < a * (∑ i, w i * z₁ i) + b * (∑ i, w i * z₂ i) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hz₂
      · calc ∑ i, w i * yStar i = a * (∑ i, w i * yStar i) + b * (∑ i, w i * yStar i) := by
              rw [← add_mul, hab, one_mul]
          _ < a * (∑ i, w i * z₁ i) + b * (∑ i, w i * z₂ i) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha_pos)
                (mul_le_mul_of_nonneg_left hz₂.le hb)
    calc ∑ i, w i * yStar i < a * (∑ i, w i * z₁ i) + b * (∑ i, w i * z₂ i) := hlt
      _ = ∑ i, w i * (a * z₁ i + b * z₂ i) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub : paretoFrontSet Y \ {yStar} ⊆
      {z : ι → ℝ | ∑ i, w i * yStar i < ∑ i, w i * z i} := fun z hz ↦ by
    change ∑ i, w i * yStar i < ∑ i, w i * z i
    have hz_mem : z ∈ paretoFrontSet Y := hz.1
    have hnot_min : ¬ IsMinOn (fun v ↦ ∑ i, w i * v i) Y z :=
      fun hmz ↦ hz.2 (huniq z (paretoFrontSet_subset Y hz_mem) hmz)
    rw [isMinOn_iff] at hnot_min; push Not at hnot_min
    obtain ⟨v, hv, hlt⟩ := hnot_min
    exact (hmin hv).trans_lt hlt
  exact not_lt_of_ge (weightedObj_mono (J := id) (fun i ↦ (hw i).le) hle)
    (convexHull_min hsub hconv hu)

/-- Strict-minimizer form of `isExtremeSupportedNondominated_of_unique_isMinOn_weighted`. -/
theorem isExtremeSupportedNondominated_of_strictMinOn_weighted {ι : Type*} [Fintype ι]
    {Y : Set (ι → ℝ)} {w : ι → ℝ} {yStar : ι → ℝ} (hy : yStar ∈ Y) (hw : ∀ i, 0 < w i)
    (hstrict : ∀ z ∈ Y, z ≠ yStar → ∑ i, w i * yStar i < ∑ i, w i * z i) :
    IsExtremeSupportedNondominated Y yStar := by
  refine isExtremeSupportedNondominated_of_unique_isMinOn_weighted hy hw (fun z hz ↦ ?_)
    fun z hz hminz ↦ ?_
  · by_cases hzeq : z = yStar
    · subst hzeq; exact le_rfl
    · exact (hstrict z hz hzeq).le
  · by_contra hne; exact not_lt_of_ge (hminz hy) (hstrict z hz hne)

/-- Under the domination property `UpperSetlessLe (paretoFrontSet Y) Y`, extreme supported
nondominance of `y` is equivalent to `y ∈ Y` and no `u ∈ convexHull ℝ (Y \ {y})` satisfying
`u ≤ y`. -/
theorem isExtremeSupportedNondominated_iff_not_exists_le_convexHull {ι : Type*} {Y : Set (ι → ℝ)}
    (hdom : UpperSetlessLe (paretoFrontSet Y) Y) {y : ι → ℝ} :
    IsExtremeSupportedNondominated Y y ↔ y ∈ Y ∧ ¬ ∃ u ∈ convexHull ℝ (Y \ {y}), u ≤ y := by
  classical
  constructor
  · intro hy
    refine ⟨hy.mem, ?_⟩
    rintro ⟨u, hu, hle⟩
    obtain ⟨m, hm, α, z, hα₀, hα₁, hz, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hu
    choose w hw_pf hw_le using fun k ↦ hdom (z k) (hz k).1
    let B : Finset (Fin m) := Finset.univ.filter fun k ↦ w k ≠ y
    have hB_ne : B.Nonempty := by
      by_contra hB
      rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hwy : ∀ k : Fin m, w k = y := fun k ↦ by
        by_contra hne
        exact Finset.notMem_empty k (hB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      let k₀ : Fin m := ⟨0, hm⟩
      obtain ⟨_, i₁, hi₁⟩ :=
        Pi.lt_def.mp (lt_of_le_of_ne (hwy k₀ ▸ hw_le k₀) (Ne.symm (hz k₀).2))
      have hcoord : y i₁ < (∑ k : Fin m, α k • z k) i₁ := by
        calc y i₁ = ∑ k : Fin m, α k * y i₁ := by rw [← Finset.sum_mul, hα₁, one_mul]
          _ < ∑ k : Fin m, α k * z k i₁ := Finset.sum_lt_sum
              (fun k _ ↦ mul_le_mul_of_nonneg_left (hwy k ▸ hw_le k i₁) (hα₀ k).le)
              ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hi₁ (hα₀ k₀)⟩
          _ = (∑ k : Fin m, α k • z k) i₁ := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact not_lt_of_ge (hle i₁) hcoord
    let SB : ℝ := ∑ k ∈ B, α k
    have hSB_pos : 0 < SB := Finset.sum_pos (fun k _ ↦ hα₀ k) hB_ne
    have hsum_compl : ∑ k ∈ Bᶜ, α k = 1 - SB := by
      have hsplit := Finset.sum_add_sum_compl B α; linarith
    have hle_B : ∑ k ∈ B, (α k / SB) • w k ≤ y := fun i ↦ by
      have hsum_w_le : ∑ k : Fin m, α k * w k i ≤ ∑ k : Fin m, α k * z k i :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw_le k i) (hα₀ k).le
      have hsplit_w := Finset.sum_add_sum_compl B (fun k ↦ α k * w k i)
      have hcompl_eq : ∑ k ∈ Bᶜ, α k * w k i = (1 - SB) * y i := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
            have hwk : w k = y := by simpa [B] using Finset.mem_compl.mp hk
            rw [hwk],
          ← Finset.sum_mul, hsum_compl]
      have hzi : ∑ k : Fin m, α k * z k i ≤ y i := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hle i
      have hSB_le : ∑ k ∈ B, α k * w k i ≤ SB * y i := by linarith
      calc (∑ k ∈ B, (α k / SB) • w k) i = (∑ k ∈ B, α k * w k i) / SB := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
              Finset.sum_div]
        _ ≤ (SB * y i) / SB := div_le_div_of_nonneg_right hSB_le hSB_pos.le
        _ = y i := mul_div_cancel_left₀ (y i) hSB_pos.ne'
    refine hy.not_le_convexHull ((convex_convexHull ℝ _).sum_mem
      (fun k _ ↦ div_nonneg (hα₀ k).le hSB_pos.le)
      (by rw [← Finset.sum_div, div_self hSB_pos.ne']) fun k hk ↦ ?_) hle_B
    exact subset_convexHull ℝ _ ⟨hw_pf k, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨hy, hnot⟩
    refine ⟨⟨hy, fun y' hy' hlt ↦ hnot ⟨y', subset_convexHull ℝ _ ⟨hy', hlt.ne⟩, hlt.le⟩⟩,
      fun u hu hle ↦ ?_⟩
    exact hnot ⟨u, convexHull_mono (Set.sdiff_subset_sdiff_left (paretoFrontSet_subset Y)) hu, hle⟩

/-- Orthant form of `isExtremeSupportedNondominated_iff_not_exists_le_convexHull`: under
`UpperSetlessLe (paretoFrontSet Y) Y`, `IsExtremeSupportedNondominated Y y` is equivalent to
`y ∈ Y ∧ y ∉ convexHull ℝ (Y \ {y}) + {d : ι → ℝ | 0 ≤ d}`. -/
theorem isExtremeSupportedNondominated_iff_notMem_convexHull_add_nonneg {ι : Type*}
    {Y : Set (ι → ℝ)} (hdom : UpperSetlessLe (paretoFrontSet Y) Y) {y : ι → ℝ} :
    IsExtremeSupportedNondominated Y y ↔
      y ∈ Y ∧ y ∉ convexHull ℝ (Y \ {y}) + {d : ι → ℝ | 0 ≤ d} := by
  rw [isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨u, hu, hle⟩ ↦ ⟨u, hu, y - u, sub_nonneg.mpr hle, add_sub_cancel u y⟩,
     fun ⟨u, hu, _, hd, heq⟩ ↦ ⟨u, hu, heq ▸ le_add_of_nonneg_right hd⟩⟩

/-- Under the domination property `UpperSetlessLe (paretoFrontSet Y) Y`, supported nondominance of
`y` is equivalent to `y ∈ Y` and no `u ∈ convexHull ℝ Y` satisfying `u < y`. -/
theorem isSupportedNondominated_iff_not_exists_lt_convexHull {ι : Type*} {Y : Set (ι → ℝ)}
    (hdom : UpperSetlessLe (paretoFrontSet Y) Y) {y : ι → ℝ} :
    IsSupportedNondominated Y y ↔ y ∈ Y ∧ ¬ ∃ u ∈ convexHull ℝ Y, u < y := by
  classical
  constructor
  · intro hy
    refine ⟨hy.mem, ?_⟩
    rintro ⟨u, hu, hlt⟩
    obtain ⟨m, _, α, z, hα₀, hα₁, hz, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hu
    choose w hw_pf hw_le using fun k ↦ hdom (z k) (hz k)
    let B : Finset (Fin m) := Finset.univ.filter fun k ↦ w k ≠ y
    have hB_ne : B.Nonempty := by
      by_contra hB
      rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hwy : ∀ k : Fin m, w k = y := fun k ↦ by
        by_contra hne
        exact Finset.notMem_empty k (hB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      have hle_u : y ≤ ∑ k : Fin m, α k • z k := fun i ↦ by
        calc y i = ∑ k : Fin m, α k * y i := by rw [← Finset.sum_mul, hα₁, one_mul]
          _ ≤ ∑ k : Fin m, α k * z k i := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hwy k ▸ hw_le k i) (hα₀ k).le
          _ = (∑ k : Fin m, α k • z k) i := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact not_le_of_gt hlt hle_u
    let SB : ℝ := ∑ k ∈ B, α k
    have hSB_pos : 0 < SB := Finset.sum_pos (fun k _ ↦ hα₀ k) hB_ne
    have hsum_compl : ∑ k ∈ Bᶜ, α k = 1 - SB := by
      have hsplit := Finset.sum_add_sum_compl B α; linarith
    have hsum_w_lt : ∑ k : Fin m, α k • w k < y := lt_of_le_of_lt (fun i ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw_le k i) (hα₀ k).le) hlt
    have hsplit_fun : ∀ i, ∑ k ∈ B, α k * w k i + (1 - SB) * y i =
        (∑ k : Fin m, α k • w k) i := fun i ↦ by
      have hcompl_eq : ∑ k ∈ Bᶜ, α k * w k i = (1 - SB) * y i := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
            have hwk : w k = y := by simpa [B] using Finset.mem_compl.mp hk
            rw [hwk],
          ← Finset.sum_mul, hsum_compl]
      rw [← hcompl_eq, Finset.sum_add_sum_compl B (fun k ↦ α k * w k i)]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨hle_w, i₀, hlt_w⟩ := Pi.lt_def.mp hsum_w_lt
    have hlt_B : ∑ k ∈ B, (α k / SB) • w k < y := by
      refine Pi.lt_def.mpr ⟨fun i ↦ ?_, i₀, ?_⟩
      · have hSB_le : ∑ k ∈ B, α k * w k i ≤ SB * y i := by linarith [hle_w i, hsplit_fun i]
        calc (∑ k ∈ B, (α k / SB) • w k) i = (∑ k ∈ B, α k * w k i) / SB := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
                Finset.sum_div]
          _ ≤ (SB * y i) / SB := div_le_div_of_nonneg_right hSB_le hSB_pos.le
          _ = y i := mul_div_cancel_left₀ (y i) hSB_pos.ne'
      · have hSB_lt : ∑ k ∈ B, α k * w k i₀ < SB * y i₀ := by linarith [hlt_w, hsplit_fun i₀]
        calc (∑ k ∈ B, (α k / SB) • w k) i₀ = (∑ k ∈ B, α k * w k i₀) / SB := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
                Finset.sum_div]
          _ < (SB * y i₀) / SB := div_lt_div_of_pos_right hSB_lt hSB_pos
          _ = y i₀ := mul_div_cancel_left₀ (y i₀) hSB_pos.ne'
    refine hy.not_lt_convexHull ((convex_convexHull ℝ _).sum_mem
      (fun k _ ↦ div_nonneg (hα₀ k).le hSB_pos.le)
      (by rw [← Finset.sum_div, div_self hSB_pos.ne']) fun k hk ↦ ?_) hlt_B
    exact subset_convexHull ℝ _ ⟨hw_pf k, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨hy, hnot⟩
    refine ⟨⟨hy, fun y' hy' hlt ↦ hnot ⟨y', subset_convexHull ℝ _ hy', hlt⟩⟩, fun u hu hlt ↦
      hnot ⟨u, convexHull_mono (Set.sdiff_subset.trans (paretoFrontSet_subset Y)) hu, hlt⟩⟩

/-- Orthant form of `isSupportedNondominated_iff_not_exists_lt_convexHull`: under
`UpperSetlessLe (paretoFrontSet Y) Y`, `IsSupportedNondominated Y y` is equivalent to
`y ∈ Y ∧ y ∉ convexHull ℝ Y + {d : ι → ℝ | 0 < d}` (where `{d | 0 < d}` in `Pi.preorder`
is the punctured nonnegative orthant `ℝ^ι_≥ \ {0}`). -/
theorem isSupportedNondominated_iff_notMem_convexHull_add_pos {ι : Type*} {Y : Set (ι → ℝ)}
    (hdom : UpperSetlessLe (paretoFrontSet Y) Y) {y : ι → ℝ} :
    IsSupportedNondominated Y y ↔ y ∈ Y ∧ y ∉ convexHull ℝ Y + {d : ι → ℝ | 0 < d} := by
  rw [isSupportedNondominated_iff_not_exists_lt_convexHull hdom]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨u, hu, hlt⟩ ↦ ⟨u, hu, y - u, sub_pos.mpr hlt, add_sub_cancel u y⟩,
     fun ⟨u, hu, _, hd, heq⟩ ↦ ⟨u, hu, heq ▸ lt_add_of_pos_right u hd⟩⟩

/-- Recursive lexicographic minimizing slice `L_j` of a set `K ⊆ Fin p → ℝ` after minimizing
coordinates `0, ..., j - 1`. -/
noncomputable def lexMinSet {p : ℕ} (K : Set (Fin p → ℝ)) : ℕ → Set (Fin p → ℝ)
  | 0 => K
  | j + 1 =>
    if h : j < p then
      let L := lexMinSet K j
      {y ∈ L | y ⟨j, h⟩ = sInf ((fun z : Fin p → ℝ ↦ z ⟨j, h⟩) '' L)}
    else lexMinSet K j

/-- Base case `lexMinSet K 0 = K`. -/
@[simp, grind =]
theorem lexMinSet_zero {p : ℕ} (K : Set (Fin p → ℝ)) : lexMinSet K 0 = K := rfl

/-- Step equation for `lexMinSet K (j + 1)` when `j < p`. -/
theorem lexMinSet_succ_of_lt {p : ℕ} (K : Set (Fin p → ℝ)) {j : ℕ} (hj : j < p) :
    lexMinSet K (j + 1) =
      {y ∈ lexMinSet K j |
        y ⟨j, hj⟩ = sInf ((fun z : Fin p → ℝ ↦ z ⟨j, hj⟩) '' lexMinSet K j)} := by
  simp [lexMinSet, hj]

/-- Monotonicity of the recursive lexicographic slices: `lexMinSet K (j + 1) ⊆ lexMinSet K j`. -/
theorem lexMinSet_succ_subset {p : ℕ} (K : Set (Fin p → ℝ)) (j : ℕ) :
    lexMinSet K (j + 1) ⊆ lexMinSet K j := by
  by_cases hj : j < p
  · rw [lexMinSet_succ_of_lt K hj]; exact fun _ hy ↦ hy.1
  · simp [lexMinSet, hj]

/-- Antitonicity of `lexMinSet K` in the index `j`. -/
theorem lexMinSet_antitone {p : ℕ} (K : Set (Fin p → ℝ)) : Antitone (lexMinSet K) := by
  intro i j hij
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (lexMinSet_succ_subset K _).trans ih

/-- The recursive lexicographic minimum vector of `K : Set (Fin p → ℝ)`, defined coordinatewise
by the infimum of coordinate `k` on slice `lexMinSet K k.1`. -/
noncomputable def lexMinPoint {p : ℕ} (K : Set (Fin p → ℝ)) : Fin p → ℝ :=
  fun k ↦ sInf ((fun z : Fin p → ℝ ↦ z k) '' lexMinSet K k.val)

/-- Evaluation of `Multiobjective.lexMinPoint`. -/
@[simp, grind =]
theorem lexMinPoint_apply {p : ℕ} (K : Set (Fin p → ℝ)) (k : Fin p) :
    lexMinPoint K k = sInf ((fun z : Fin p → ℝ ↦ z k) '' lexMinSet K k.val) := rfl

/-- Every lexicographic slice `lexMinSet K j` of a nonempty compact set `K ⊆ Fin p → ℝ` is
nonempty and compact. -/
theorem lexMinSet_nonempty_isCompact {p : ℕ} {K : Set (Fin p → ℝ)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (j : ℕ) :
    (lexMinSet K j).Nonempty ∧ IsCompact (lexMinSet K j) := by
  induction j with
  | zero => exact ⟨hK_ne, hK_comp⟩
  | succ j ih =>
    by_cases hj : j < p
    · rw [lexMinSet_succ_of_lt K hj]
      obtain ⟨hL_ne, hL_comp⟩ := ih
      obtain ⟨y, hyL, hinf, _⟩ :=
        hL_comp.exists_sInf_image_eq_and_le hL_ne (continuous_apply ⟨j, hj⟩).continuousOn
      refine ⟨⟨y, hyL, hinf.symm⟩, ?_⟩
      change IsCompact (lexMinSet K j ∩
        {y : Fin p → ℝ | y ⟨j, hj⟩ =
          sInf ((fun z : Fin p → ℝ ↦ z ⟨j, hj⟩) '' lexMinSet K j)})
      exact hL_comp.inter_right (isClosed_eq (continuous_apply (⟨j, hj⟩ : Fin p)) continuous_const)
    · simpa [lexMinSet, hj] using ih

private lemma eq_lexMinPoint_of_mem_lexMinSet {p : ℕ} {K : Set (Fin p → ℝ)} {j : ℕ} {y : Fin p → ℝ}
    (hy : y ∈ lexMinSet K j) {k : Fin p} (hk : k.val < j) : y k = lexMinPoint K k := by
  have hmem : y ∈ lexMinSet K (k.val + 1) := lexMinSet_antitone K hk hy
  rw [lexMinSet_succ_of_lt K k.isLt] at hmem
  simpa [lexMinPoint_apply] using hmem.2

/-- For any nonempty compact `K : Set (Fin p → ℝ)`, the terminal lexicographic slice
`lexMinSet K p` is the singleton `{lexMinPoint K}`. -/
theorem lexMinSet_top_eq_singleton {p : ℕ} {K : Set (Fin p → ℝ)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) : lexMinSet K p = {lexMinPoint K} := by
  obtain ⟨⟨y₀, hy₀⟩, -⟩ := lexMinSet_nonempty_isCompact hK_ne hK_comp p
  have hy_eq : ∀ y ∈ lexMinSet K p, y = lexMinPoint K := fun y hy ↦
    funext fun k ↦ eq_lexMinPoint_of_mem_lexMinSet hy k.isLt
  have hy₀_eq : y₀ = lexMinPoint K := hy_eq y₀ hy₀
  ext y
  refine ⟨fun hy ↦ hy_eq y hy, fun hy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hy
  exact hy ▸ hy₀_eq ▸ hy₀

/-- `lexMinPoint K` belongs to `K` whenever `K : Set (Fin p → ℝ)` is nonempty and compact. -/
theorem lexMinPoint_mem {p : ℕ} {K : Set (Fin p → ℝ)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) : lexMinPoint K ∈ K := by
  have hp : lexMinPoint K ∈ lexMinSet K p := by
    simp [lexMinSet_top_eq_singleton hK_ne hK_comp]
  exact lexMinSet_antitone K (Nat.zero_le p) hp

private lemma mem_lexMinSet_of_eq_lt {p : ℕ} {K : Set (Fin p → ℝ)} {z : Fin p → ℝ} (hz : z ∈ K)
    (j : ℕ) (heq : ∀ k : Fin p, k.val < j → z k = lexMinPoint K k) : z ∈ lexMinSet K j := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    by_cases hj : j < p
    · rw [lexMinSet_succ_of_lt K hj]
      exact ⟨ih fun k hk ↦ heq k (Nat.lt_succ_of_lt hk), heq ⟨j, hj⟩ (Nat.lt_succ_self j)⟩
    · simpa [lexMinSet, hj] using ih fun k hk ↦ heq k (Nat.lt_succ_of_lt hk)

/-- The recursive lexicographic minimum `lexMinPoint K` of a nonempty compact `K : Set (Fin p → ℝ)`
cannot be weakly dominated by any point of `convexHull ℝ (K \ {lexMinPoint K})`. -/
theorem not_exists_le_convexHull_lexMinPoint {p : ℕ} {K : Set (Fin p → ℝ)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) :
    ¬ ∃ u ∈ convexHull ℝ (K \ {lexMinPoint K}), u ≤ lexMinPoint K := by
  classical
  rintro ⟨u, hu, hle⟩
  obtain ⟨m, hm, α, z, hα₀, hα₁, hz, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hu
  have hdiff : ∀ r : Fin m, ∃ k : ℕ, ∃ hk : k < p, z r ⟨k, hk⟩ ≠ lexMinPoint K ⟨k, hk⟩ :=
    fun r ↦ by
      by_contra hall; push Not at hall
      exact (hz r).2 (funext fun k ↦ hall k.val k.isLt)
  let j : Fin m → ℕ := fun r ↦ Nat.find (hdiff r)
  have hj_lt_p : ∀ r, j r < p := fun r ↦ (Nat.find_spec (hdiff r)).1
  have hj_eq : ∀ r (k : Fin p), k.val < j r → z r k = lexMinPoint K k := fun r k hk ↦ by
    by_contra hne; exact Nat.find_min (hdiff r) hk ⟨k.isLt, hne⟩
  have hj_gt : ∀ r, lexMinPoint K ⟨j r, hj_lt_p r⟩ < z r ⟨j r, hj_lt_p r⟩ := fun r ↦ by
    have hz_mem : z r ∈ lexMinSet K (j r) := mem_lexMinSet_of_eq_lt (hz r).1 (j r) (hj_eq r)
    have hL_comp : IsCompact (lexMinSet K (j r)) :=
      (lexMinSet_nonempty_isCompact hK_ne hK_comp (j r)).2
    have hle_inf : lexMinPoint K ⟨j r, hj_lt_p r⟩ ≤ z r ⟨j r, hj_lt_p r⟩ := by
      rw [lexMinPoint_apply]
      exact csInf_le (hL_comp.image (continuous_apply ⟨j r, hj_lt_p r⟩)).bddBelow
        ⟨z r, hz_mem, rfl⟩
    exact lt_of_le_of_ne hle_inf (Nat.find_spec (hdiff r)).2.symm
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) j
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let kStar : Fin p := ⟨j r₀, hj_lt_p r₀⟩
  have hle_kStar : ∀ r : Fin m, lexMinPoint K kStar ≤ z r kStar := fun r ↦ by
    rcases eq_or_lt_of_le (hr₀ r (Finset.mem_univ r)) with h_eq | h_lt
    · have hsub : kStar = ⟨j r, hj_lt_p r⟩ := Fin.ext h_eq
      rw [hsub]; exact (hj_gt r).le
    · exact (hj_eq r kStar h_lt).ge
  have hsum_gt : lexMinPoint K kStar < (∑ r : Fin m, α r • z r) kStar := by
    calc lexMinPoint K kStar = ∑ r : Fin m, α r * lexMinPoint K kStar := by
          rw [← Finset.sum_mul, hα₁, one_mul]
      _ < ∑ r : Fin m, α r * z r kStar := Finset.sum_lt_sum
          (fun r _ ↦ mul_le_mul_of_nonneg_left (hle_kStar r) (hα₀ r).le)
          ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hj_gt r₀) (hα₀ r₀)⟩
      _ = (∑ r : Fin m, α r • z r) kStar := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact not_lt_of_ge (hle kStar) hsum_gt

/-- Any nonempty compact set `K : Set (ι → ℝ)` (`[Finite ι]`) contains a point `yHat ∈ K` not
weakly dominated by any point in `convexHull ℝ (K \ {yHat})`. -/
theorem exists_not_exists_le_convexHull_of_isCompact {ι : Type*} [Finite ι] {K : Set (ι → ℝ)}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ∃ yHat ∈ K, ¬ ∃ u ∈ convexHull ℝ (K \ {yHat}), u ≤ yHat := by
  have := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toContinuousLinearEquiv
  let K' : Set (Fin (Fintype.card ι) → ℝ) := Φ '' K
  have hK'_ne : K'.Nonempty := hK_ne.image Φ
  have hK'_comp : IsCompact K' := hK_comp.image Φ.continuous
  let yHat : ι → ℝ := Φ.symm (lexMinPoint K')
  refine ⟨yHat, ?_, ?_⟩
  · obtain ⟨y', hy', hy'eq⟩ := lexMinPoint_mem hK'_ne hK'_comp
    exact (by simp [yHat, ← hy'eq] : yHat = y') ▸ hy'
  · rintro ⟨u, hu, hle⟩
    have hu' : Φ u ∈ convexHull ℝ (K' \ {lexMinPoint K'}) := by
      have hconv : Φ '' convexHull ℝ (K \ {yHat}) = convexHull ℝ (Φ '' (K \ {yHat})) :=
        Φ.toLinearEquiv.toLinearMap.image_convexHull (K \ {yHat})
      have himg : Φ '' (K \ {yHat}) = K' \ {lexMinPoint K'} := by
        ext w
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, K']
        constructor
        · rintro ⟨v, ⟨hvK, hvne⟩, rfl⟩
          exact ⟨⟨v, hvK, rfl⟩, fun h ↦ hvne (Φ.eq_symm_apply.mpr h)⟩
        · rintro ⟨⟨v, hvK, rfl⟩, hvne⟩
          exact ⟨v, ⟨hvK, fun h ↦ hvne (by dsimp [yHat] at h; rw [h, Φ.apply_symm_apply])⟩, rfl⟩
      rw [← himg, ← hconv]; exact ⟨u, hu, rfl⟩
    have hle' : Φ u ≤ lexMinPoint K' := fun k ↦ by
      simpa [Φ, yHat, LinearEquiv.funCongrLeft] using hle (e.symm k)
    exact not_exists_le_convexHull_lexMinPoint hK'_ne hK'_comp ⟨Φ u, hu', hle'⟩

/-- Every nonempty compact set `Y : Set (ι → ℝ)` (`[Finite ι]`) has at least one extreme
supported nondominated point. -/
theorem exists_mem_extremeSupportedNondominatedSet_of_isCompact {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) :
    (extremeSupportedNondominatedSet Y).Nonempty := by
  obtain ⟨yHat, hyHat, hnot⟩ := exists_not_exists_le_convexHull_of_isCompact hY_ne hY_comp
  have hdom : UpperSetlessLe (paretoFrontSet Y) Y :=
    upperSetlessLe_paretoFrontSet_of_isCompact hY_comp
  exact ⟨yHat, (isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom).mpr ⟨hyHat, hnot⟩⟩

end CharacterizationsAndLexMin

/-! ### Lower convex hull representation theorem -/

section LowerConvexHull

private lemma isClosed_nonnegOrthant (ι : Type*) :
    IsClosed {d : ι → ℝ | (0 : ι → ℝ) ≤ d} := by
  have heq : {d : ι → ℝ | (0 : ι → ℝ) ≤ d} = ⋂ i : ι, {d : ι → ℝ | 0 ≤ d i} := by
    ext d; simp [Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

private lemma convex_nonnegOrthant (ι : Type*) :
    Convex ℝ {d : ι → ℝ | (0 : ι → ℝ) ≤ d} :=
  fun _ hd₁ _ hd₂ _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hd₁ i)) (mul_nonneg hb (hd₂ i))

private lemma dual_nonneg_of_strict_sep_add_orthant {ι : Type*} [DecidableEq ι]
    {C : Set (ι → ℝ)} (hC_ne : C.Nonempty) {L : StrongDual ℝ (ι → ℝ)} {v : ℝ}
    (hL : ∀ z ∈ C + {d : ι → ℝ | (0 : ι → ℝ) ≤ d}, v < L z) :
    ∀ i : ι, 0 ≤ L (Pi.single i (1 : ℝ)) := by
  obtain ⟨c₀, hc₀⟩ := hC_ne
  intro i
  by_contra hneg; push Not at hneg
  let t : ℝ := (|L c₀ - v| + 1) / (-L (Pi.single i (1 : ℝ)))
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
  have hd_mem : t • Pi.single i (1 : ℝ) ∈ {d : ι → ℝ | (0 : ι → ℝ) ≤ d} := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [ht.le]
    · simp [Pi.single_eq_of_ne hji]
  have hlt := hL _ (Set.add_mem_add hc₀ hd_mem)
  rw [map_add, map_smul, smul_eq_mul] at hlt
  have hprod : t * L (Pi.single i (1 : ℝ)) = -(|L c₀ - v| + 1) := by
    dsimp [t]; field_simp [hneg.ne]
  rw [hprod] at hlt
  linarith [le_abs_self (L c₀ - v)]

private lemma strongDual_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) (z : ι → ℝ) :
    L z = ∑ i : ι, L (Pi.single i (1 : ℝ)) * z i := by
  conv_lhs =>
    rw [show z = ∑ i : ι, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- **Lower convex hull representation**: for any compact `Y : Set (ι → ℝ)` (`[Finite ι]`) whose
extreme supported nondominated set `ESN := extremeSupportedNondominatedSet Y` is finite and
nonempty, `Y ⊆ convexHull ℝ ESN + {d : ι → ℝ | 0 ≤ d}`. -/
theorem subset_convexHull_extremeSupportedNondominatedSet_add_orthant {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) :
    Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : ι → ℝ | (0 : ι → ℝ) ≤ d} := by
  classical
  have := Fintype.ofFinite ι
  let ESN : Set (ι → ℝ) := extremeSupportedNondominatedSet Y
  let K : Set (ι → ℝ) := convexHull ℝ ESN + {d : ι → ℝ | (0 : ι → ℝ) ≤ d}
  have hK_closed : IsClosed K :=
    (isClosed_nonnegOrthant ι).add_left_of_isCompact (hESN_fin.isCompact_convexHull ℝ)
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ ESN).add (convex_nonnegOrthant ι)
  intro ybar hybar
  by_contra hybar_notK
  obtain ⟨L, u, v, hLybar, huv, hLK⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton ybar) isCompact_singleton hK_conv
      hK_closed (Set.disjoint_singleton_left.mpr hybar_notK)
  have hLybar_lt : L ybar < v := (hLybar ybar rfl).trans huv
  have hν_nonneg : ∀ i : ι, 0 ≤ L (Pi.single i (1 : ℝ)) :=
    dual_nonneg_of_strict_sep_add_orthant hESN_ne.convexHull hLK
  obtain ⟨y₀, hy₀, hmin⟩ := hY_comp.exists_isMinOn ⟨ybar, hybar⟩ L.continuous.continuousOn
  let zν : ℝ := L y₀
  let Yν : Set (ι → ℝ) := {y ∈ Y | L y = zν}
  have hYν_ne : Yν.Nonempty := ⟨y₀, ⟨hy₀, rfl⟩⟩
  have hYν_disj_ESN : Disjoint Yν ESN := Set.disjoint_left.mpr fun yStar hyStar hyESN ↦ by
    have hLyStar_lt : L yStar < v :=
      (hyStar.2 ▸ hmin hybar : L yStar ≤ L ybar).trans_lt hLybar_lt
    exact not_lt_of_ge hLyStar_lt.le
      (hLK yStar ⟨yStar, subset_convexHull ℝ ESN hyESN, 0, fun _ ↦ le_rfl, add_zero _⟩)
  obtain ⟨yHat, hyHat, hlex⟩ := exists_not_exists_le_convexHull_of_isCompact
    hYν_ne (hY_comp.inter_right (isClosed_eq L.continuous continuous_const))
  have hyHat_not_ESN : ¬ IsExtremeSupportedNondominated Y yHat :=
    Set.disjoint_left.mp hYν_disj_ESN hyHat
  have hdom : UpperSetlessLe (paretoFrontSet Y) Y :=
    upperSetlessLe_paretoFrontSet_of_isCompact hY_comp
  rw [isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom] at hyHat_not_ESN
  push Not at hyHat_not_ESN
  obtain ⟨u, hu_conv, hu_le⟩ := hyHat_not_ESN hyHat.1
  obtain ⟨m, _, α, yk, hα₀, hα₁, hyk, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hu_conv
  have hLu_le : L (∑ k : Fin m, α k • yk k) ≤ zν := by
    have hsub : L (∑ k : Fin m, α k • yk k) ≤ L yHat := by
      rw [strongDual_apply_eq_sum L, strongDual_apply_eq_sum L]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_le i) (hν_nonneg i)
    exact hsub.trans_eq hyHat.2
  have hsum_nonneg_part :
      ∑ k : Fin m, α k * (L (yk k) - zν) = L (∑ k : Fin m, α k • yk k) - zν := by
    simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hα₁, one_mul]
  have hsum_nonpos : ∑ k : Fin m, α k * (L (yk k) - zν) ≤ 0 := by linarith [hLu_le]
  have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ α k * (L (yk k) - zν) := by
    intro k _
    exact mul_nonneg (hα₀ k).le (sub_nonneg.mpr (hmin (hyk k).1))
  have hLy_eq : ∀ k : Fin m, L (yk k) = zν := by
    intro k
    have hk0 : α k * (L (yk k) - zν) = 0 := le_antisymm
      ((Finset.single_le_sum hterm_nonneg (Finset.mem_univ k)).trans hsum_nonpos)
      (hterm_nonneg k (Finset.mem_univ k))
    rcases mul_eq_zero.mp hk0 with hαk | hdiff
    · exact absurd hαk (hα₀ k).ne'
    · linarith
  exact hlex ⟨∑ k : Fin m, α k • yk k, mem_convexHull_of_exists_fintype α yk
    (fun k ↦ (hα₀ k).le) hα₁ (fun k ↦ ⟨⟨(hyk k).1, hLy_eq k⟩, (hyk k).2⟩) rfl, hu_le⟩

/-- Coordinatewise domination form of
`subset_convexHull_extremeSupportedNondominatedSet_add_orthant`: every `y ∈ Y` is weakly dominated
by some `u ∈ convexHull ℝ (extremeSupportedNondominatedSet Y)`. -/
theorem forall_mem_exists_convexHull_extremeSupportedNondominatedSet_le {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) :
    ∀ y ∈ Y, ∃ u ∈ convexHull ℝ (extremeSupportedNondominatedSet Y), u ≤ y := by
  intro y hy
  obtain ⟨u, hu, d, hd, rfl⟩ :=
    subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne hy
  exact ⟨u, hu, le_add_of_nonneg_right hd⟩

/-- For every `y ∈ Y \ extremeSupportedNondominatedSet Y`, there exists
`u ∈ convexHull ℝ (extremeSupportedNondominatedSet Y \ {y})` with `u ≤ y`. -/
theorem exists_convexHull_extremeSupportedNondominatedSet_le {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) {y : ι → ℝ}
    (hy : y ∈ Y \ extremeSupportedNondominatedSet Y) :
    ∃ u ∈ convexHull ℝ (extremeSupportedNondominatedSet Y \ {y}), u ≤ y := by
  obtain ⟨u, hu, hle⟩ :=
    forall_mem_exists_convexHull_extremeSupportedNondominatedSet_le hY_comp hESN_fin hESN_ne y hy.1
  rw [Set.sdiff_singleton_eq_self hy.2]
  exact ⟨u, hu, hle⟩

/-- Explicit `Fin m` convex-combination form of
`exists_convexHull_extremeSupportedNondominatedSet_le`. -/
theorem exists_fin_convex_comb_extremeSupportedNondominatedSet_le {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) {y : ι → ℝ}
    (hy : y ∈ Y \ extremeSupportedNondominatedSet Y) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (v : Fin m → ι → ℝ),
      (∀ k, 0 ≤ α k) ∧ ∑ k, α k = 1 ∧ (∀ k, v k ∈ extremeSupportedNondominatedSet Y \ {y}) ∧
        ∑ k, α k • v k ≤ y := by
  obtain ⟨u, hu, hle⟩ :=
    exists_convexHull_extremeSupportedNondominatedSet_le hY_comp hESN_fin hESN_ne hy
  obtain ⟨m, hm, α, v, hα₀, hα₁, hv, rfl⟩ := mem_convexHull_iff_exists_fin.mp hu
  exact ⟨m, hm, α, v, hα₀, hα₁, hv, hle⟩

/-- Explicit `Finset` convex-combination form of
`exists_convexHull_extremeSupportedNondominatedSet_le`. -/
theorem exists_finset_convex_comb_extremeSupportedNondominatedSet_le {ι : Type*} [Finite ι]
    {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite)
    (hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty) {y : ι → ℝ}
    (hy : y ∈ Y \ extremeSupportedNondominatedSet Y) :
    ∃ (t : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ),
      (t : Set (ι → ℝ)) ⊆ extremeSupportedNondominatedSet Y \ {y} ∧
        (∀ v ∈ t, 0 ≤ w v) ∧ ∑ v ∈ t, w v = 1 ∧ ∑ v ∈ t, w v • v ≤ y := by
  obtain ⟨u, hu, hle⟩ :=
    exists_convexHull_extremeSupportedNondominatedSet_le hY_comp hESN_fin hESN_ne hy
  rw [convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion] at hu
  obtain ⟨t, ht⟩ := hu; rw [Set.mem_iUnion] at ht
  obtain ⟨ht_sub, hut⟩ := ht
  obtain ⟨w, hw₀, hw₁, rfl⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hut
  exact ⟨t, w, ht_sub, hw₀, hw₁, hle⟩

/-- **Unique strict weighted-sum support**: when `extremeSupportedNondominatedSet Y` is finite
(`ι` finite), every `yStar ∈ extremeSupportedNondominatedSet Y` is the unique strict minimizer over
`convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : ι → ℝ | 0 ≤ d}` of `∑ i, lam i * z i`
for some strictly positive weight vector `lam : ι → ℝ` (`∀ i, 0 < lam i`). -/
theorem exists_pos_weights_strictMin_of_mem_extremeSupportedNondominatedSet {ι : Type*} [Fintype ι]
    {Y : Set (ι → ℝ)} (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) {yStar : ι → ℝ}
    (hyStar : yStar ∈ extremeSupportedNondominatedSet Y) :
    ∃ lam : ι → ℝ, (∀ i, 0 < lam i) ∧
      ∀ z ∈ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : ι → ℝ | (0 : ι → ℝ) ≤ d},
        z ≠ yStar → ∑ i, lam i * yStar i < ∑ i, lam i * z i := by
  classical
  let ESN : Set (ι → ℝ) := extremeSupportedNondominatedSet Y
  let S' : Set (ι → ℝ) := ESN \ {yStar}
  by_cases hS'_ne : S'.Nonempty
  · let K' : Set (ι → ℝ) := convexHull ℝ S' + {d : ι → ℝ | (0 : ι → ℝ) ≤ d}
    have hS'_fin : S'.Finite := hESN_fin.sdiff
    have hK'_closed : IsClosed K' :=
      (isClosed_nonnegOrthant ι).add_left_of_isCompact (hS'_fin.isCompact_convexHull ℝ)
    have hK'_conv : Convex ℝ K' := (convex_convexHull ℝ S').add (convex_nonnegOrthant ι)
    have hyStar_notK' : yStar ∉ K' := by
      rintro ⟨u, hu, d, hd, heq⟩
      exact hyStar.not_le_convexHull (convexHull_mono (Set.sdiff_subset_sdiff_left
        (extremeSupportedNondominatedSet_subset_paretoFrontSet Y)) hu)
        (heq ▸ le_add_of_nonneg_right hd)
    obtain ⟨L, u, v, hLyStar, huv, hLK'⟩ :=
      geometric_hahn_banach_compact_closed (convex_singleton yStar) isCompact_singleton hK'_conv
        hK'_closed (Set.disjoint_singleton_left.mpr hyStar_notK')
    have hLyStar_lt : L yStar < v := (hLyStar yStar rfl).trans huv
    let ν : ι → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
    have hν_nonneg : ∀ i : ι, 0 ≤ ν i :=
      dual_nonneg_of_strict_sep_add_orthant hS'_ne.convexHull hLK'
    have hL_eq : ∀ z : ι → ℝ, L z = ∑ i, ν i * z i := strongDual_apply_eq_sum L
    let t' : Finset (ι → ℝ) := hS'_fin.toFinset
    have ht'_ne : t'.Nonempty := by
      obtain ⟨s, hs⟩ := hS'_ne; exact ⟨s, hS'_fin.mem_toFinset.mpr hs⟩
    let δ : ℝ := t'.inf' ht'_ne fun s ↦ L s - L yStar
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht'_ne).mpr fun s hs ↦ by
      have hsK' : s ∈ K' :=
        ⟨s, subset_convexHull ℝ S' (hS'_fin.mem_toFinset.mp hs), 0, fun _ ↦ le_rfl, add_zero s⟩
      linarith [hLyStar_lt, hLK' s hsK']
    let M : ℝ := t'.sup' ht'_ne fun s ↦ ∑ i : ι, (yStar i - s i)
    let ε : ℝ := δ / (2 * (max M 0 + 1))
    have hε_pos : 0 < ε := by positivity
    let lam : ι → ℝ := fun i ↦ ν i + ε
    have hlam_pos : ∀ i : ι, 0 < lam i := fun i ↦ add_pos_of_nonneg_of_pos (hν_nonneg i) hε_pos
    have hs_strict : ∀ s ∈ S', ∑ i, lam i * yStar i < ∑ i, lam i * s i := by
      intro s hs
      have hst' : s ∈ t' := hS'_fin.mem_toFinset.mpr hs
      have hδ_le : δ ≤ L s - L yStar := Finset.inf'_le (fun s ↦ L s - L yStar) hst'
      have hM_le : ∑ i : ι, (yStar i - s i) ≤ M :=
        Finset.le_sup' (fun s ↦ ∑ i : ι, (yStar i - s i)) hst'
      have hεM_lt : ε * ∑ i : ι, (yStar i - s i) < δ := by
        have h1 : ε * ∑ i : ι, (yStar i - s i) ≤ ε * max M 0 :=
          mul_le_mul_of_nonneg_left (hM_le.trans (le_max_left M 0)) hε_pos.le
        have h2 : ε * max M 0 < δ := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (max M 0 + 1))]
          nlinarith [le_max_right M 0]
        exact h1.trans_lt h2
      have hdiff_eq : ∑ i, lam i * s i - ∑ i, lam i * yStar i =
          (L s - L yStar) - ε * ∑ i : ι, (yStar i - s i) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ i, (lam i * s i - lam i * yStar i)
            = ∑ i, ((ν i * s i - ν i * yStar i) - ε * (yStar i - s i)) :=
              Finset.sum_congr rfl fun i _ ↦ by dsimp [lam]; ring
          _ = (L s - L yStar) - ε * ∑ i : ι, (yStar i - s i) := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← hL_eq s, ← hL_eq yStar]
      linarith
    refine ⟨lam, hlam_pos, ?_⟩
    rintro z ⟨w, hw, d, hd, hz_eq⟩ hne
    subst hz_eq
    obtain ⟨m, hm, α, sk, hα₀, hα₁, hsk, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hw
    have hdiff_id : ∑ i, lam i * (∑ k : Fin m, α k • sk k + d) i - ∑ i, lam i * yStar i =
        ∑ k : Fin m, α k * (∑ i, lam i * sk k i - ∑ i, lam i * yStar i) + ∑ i, lam i * d i := by
      have h1 : ∑ i, lam i * (∑ k : Fin m, α k • sk k + d) i =
          ∑ k : Fin m, α k * (∑ i, lam i * sk k i) + ∑ i, lam i * d i := by
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i, lam i * yStar i = ∑ k : Fin m, α k * (∑ i, lam i * yStar i) := by
        rw [← Finset.sum_mul, hα₁, one_mul]
      have h3 : (∑ k : Fin m, α k * (∑ i, lam i * sk k i - ∑ i, lam i * yStar i)) =
          ∑ k : Fin m, α k * ∑ i, lam i * sk k i - ∑ k : Fin m, α k * ∑ i, lam i * yStar i := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [h1, h2, h3]
    have hterm_nonneg : ∀ k : Fin m, 0 ≤ ∑ i, lam i * sk k i - ∑ i, lam i * yStar i := fun k ↦ by
      by_cases hkeq : sk k = yStar
      · rw [hkeq, sub_self]
      · exact (sub_pos.mpr (hs_strict (sk k) ⟨hsk k, hkeq⟩)).le
    have hd_nonneg : 0 ≤ ∑ i, lam i * d i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (hd i)
    by_contra hnot_lt; push Not at hnot_lt
    have hd_zero : ∑ i, lam i * d i = 0 := le_antisymm (by
      have hsum_nonneg : 0 ≤ ∑ k : Fin m, α k * (∑ i, lam i * sk k i - ∑ i, lam i * yStar i) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα₀ k).le (hterm_nonneg k)
      linarith) hd_nonneg
    have hd_eq : d = 0 := by
      by_contra hd0
      have hlt_d := weightedObj_strictMono_of_pos (J := id) hlam_pos
        (lt_of_le_of_ne hd (Ne.symm hd0))
      simp only [weightedObj_apply, id_eq, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hlt_d
      linarith
    have hsk_eq : ∀ k : Fin m, sk k = yStar := fun k ↦ by
      by_contra hkne
      have hpos_k : 0 < α k * (∑ i, lam i * sk k i - ∑ i, lam i * yStar i) :=
        mul_pos (hα₀ k) (sub_pos.mpr (hs_strict (sk k) ⟨hsk k, hkne⟩))
      have hle_sum := Finset.single_le_sum
        (fun r _ ↦ mul_nonneg (hα₀ r).le (hterm_nonneg r)) (Finset.mem_univ k)
      linarith
    have hcomb_eq : ∑ k : Fin m, α k • sk k = yStar := by
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hsk_eq k], ← Finset.sum_smul, hα₁, one_smul]
    exact hne (by change ∑ k : Fin m, α k • sk k + d = yStar; rw [hcomb_eq, hd_eq, add_zero])
  · rw [Set.not_nonempty_iff_eq_empty] at hS'_ne
    have hESN_eq : ESN = {yStar} := Set.Subset.antisymm
      (fun s hs ↦ by_contra fun hsne ↦ Set.notMem_empty s (hS'_ne ▸ ⟨hs, hsne⟩))
      (Set.singleton_subset_iff.mpr hyStar)
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    rintro z ⟨w, hw, d, hd, hz_eq⟩ hne
    subst hz_eq
    have hw_eq : w = yStar := by
      simpa only [ESN, hESN_eq, convexHull_singleton, Set.mem_singleton_iff] using hw
    subst hw_eq
    have hd_pos : (0 : ι → ℝ) < d :=
      lt_of_le_of_ne hd (Ne.symm fun hd0 ↦ hne (by change w + d = w; rw [hd0, add_zero]))
    exact weightedObj_strictMono_of_pos (J := id) (fun _ ↦ one_pos) (lt_add_of_pos_right w hd_pos)

/-- Corollary over `Y`: under the hypotheses of the lower-convex-hull theorem, every
`yStar ∈ extremeSupportedNondominatedSet Y` is the unique strict minimizer over `Y` of
`∑ i, lam i * z i` for some strictly positive weight vector `lam : ι → ℝ` (`∀ i, 0 < lam i`). -/
theorem exists_pos_weights_strictMin_on_of_mem_extremeSupportedNondominatedSet {ι : Type*}
    [Fintype ι] {Y : Set (ι → ℝ)} (hY_comp : IsCompact Y)
    (hESN_fin : (extremeSupportedNondominatedSet Y).Finite) {yStar : ι → ℝ}
    (hyStar : yStar ∈ extremeSupportedNondominatedSet Y) :
    ∃ lam : ι → ℝ, (∀ i, 0 < lam i) ∧
      ∀ z ∈ Y, z ≠ yStar → ∑ i, lam i * yStar i < ∑ i, lam i * z i := by
  obtain ⟨lam, hlam_pos, hmin⟩ :=
    exists_pos_weights_strictMin_of_mem_extremeSupportedNondominatedSet hESN_fin hyStar
  exact ⟨lam, hlam_pos, fun z hz hne ↦ hmin z
    (subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin ⟨yStar, hyStar⟩
      hz) hne⟩

end LowerConvexHull

/-! ### Nontrivial `Fin 2 → ℝ` witnesses and sharpness -/

section Witnesses

/-- Concrete four-point set `{(0, 4), (1, 2), (2, 1), (4, 0)}` in `Fin 2 → ℝ`. -/
def esnFourPointSet : Set (Fin 2 → ℝ) :=
  {![0, 4], ![1, 2], ![2, 1], ![4, 0]}

/-- Definitional equality for `Multiobjective.esnFourPointSet`. -/
theorem esnFourPointSet_def :
    esnFourPointSet = ({![0, 4], ![1, 2], ![2, 1], ![4, 0]} : Set (Fin 2 → ℝ)) := rfl

/-- Membership characterization for `Multiobjective.esnFourPointSet`. -/
@[simp, grind =]
theorem mem_esnFourPointSet_iff {y : Fin 2 → ℝ} :
    y ∈ esnFourPointSet ↔ y = ![0, 4] ∨ y = ![1, 2] ∨ y = ![2, 1] ∨ y = ![4, 0] := Iff.rfl

private lemma esnFourPointSet_strictMin_witness {w yStar : Fin 2 → ℝ}
    (hw : ∀ i, 0 < w i) (hy : yStar ∈ esnFourPointSet)
    (hstrict : ∀ z ∈ esnFourPointSet, z ≠ yStar → ∑ i, w i * yStar i < ∑ i, w i * z i) :
    yStar ∈ extremeSupportedNondominatedSet esnFourPointSet :=
  isExtremeSupportedNondominated_of_strictMinOn_weighted hy hw hstrict

/-- Every point of `esnFourPointSet` is extreme supported nondominated, so
`extremeSupportedNondominatedSet esnFourPointSet = esnFourPointSet`. -/
theorem extremeSupportedNondominatedSet_esnFourPointSet_eq :
    extremeSupportedNondominatedSet esnFourPointSet = esnFourPointSet := by
  refine Set.Subset.antisymm (extremeSupportedNondominatedSet_subset _) ?_
  intro y hy
  rcases hy with rfl | rfl | rfl | rfl
  · refine esnFourPointSet_strictMin_witness (w := ![3, 1]) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp) ?_
    rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · refine esnFourPointSet_strictMin_witness (w := ![3, 2]) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp) ?_
    rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · refine esnFourPointSet_strictMin_witness (w := ![2, 3]) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp) ?_
    rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · refine esnFourPointSet_strictMin_witness (w := ![1, 3]) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp) ?_
    rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num

/-- Explicit positive weighted-sum supporting weights for each point of `esnFourPointSet`. -/
theorem esnFourPointSet_supporting_weights_witness :
    (∀ z ∈ esnFourPointSet, z ≠ ![0, 4] →
      ∑ i, (![3, 1] : Fin 2 → ℝ) i * (![0, 4] : Fin 2 → ℝ) i <
        ∑ i, (![3, 1] : Fin 2 → ℝ) i * z i) ∧
    (∀ z ∈ esnFourPointSet, z ≠ ![1, 2] →
      ∑ i, (![3, 2] : Fin 2 → ℝ) i * (![1, 2] : Fin 2 → ℝ) i <
        ∑ i, (![3, 2] : Fin 2 → ℝ) i * z i) ∧
    (∀ z ∈ esnFourPointSet, z ≠ ![2, 1] →
      ∑ i, (![2, 3] : Fin 2 → ℝ) i * (![2, 1] : Fin 2 → ℝ) i <
        ∑ i, (![2, 3] : Fin 2 → ℝ) i * z i) ∧
    (∀ z ∈ esnFourPointSet, z ≠ ![4, 0] →
      ∑ i, (![1, 3] : Fin 2 → ℝ) i * (![4, 0] : Fin 2 → ℝ) i <
        ∑ i, (![1, 3] : Fin 2 → ℝ) i * z i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num
  · rintro z (rfl | rfl | rfl | rfl) hne <;> simp [Fin.sum_univ_two] at * <;> norm_num

/-- The lower-left circular arc `{(Real.cos θ, Real.sin θ) | θ ∈ [π, 3π/2]}` in `Fin 2 → ℝ`. -/
noncomputable def lowerLeftArc : Set (Fin 2 → ℝ) :=
  (fun θ : ℝ ↦ ![Real.cos θ, Real.sin θ]) '' Set.Icc Real.pi (3 * Real.pi / 2)

/-- Definitional equality for `Multiobjective.lowerLeftArc`. -/
theorem lowerLeftArc_def :
    lowerLeftArc =
      (fun θ : ℝ ↦ ![Real.cos θ, Real.sin θ]) '' Set.Icc Real.pi (3 * Real.pi / 2) := rfl

/-- Membership characterization for `Multiobjective.lowerLeftArc`. -/
@[simp, grind =]
theorem mem_lowerLeftArc_iff {z : Fin 2 → ℝ} :
    z ∈ lowerLeftArc ↔
      ∃ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), ![Real.cos θ, Real.sin θ] = z := Iff.rfl

/-- `lowerLeftArc` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_lowerLeftArc : IsCompact lowerLeftArc := by
  have hcont : Continuous (fun θ : ℝ ↦ (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  exact isCompact_Icc.image hcont

/-- The endpoint `(-1, 0)` belongs to `extremeSupportedNondominatedSet lowerLeftArc`. -/
theorem negOne_zero_mem_extremeSupportedNondominatedSet_lowerLeftArc :
    (![(-1 : ℝ), 0] : Fin 2 → ℝ) ∈ extremeSupportedNondominatedSet lowerLeftArc := by
  have hmem : (![(-1 : ℝ), 0] : Fin 2 → ℝ) ∈ lowerLeftArc :=
    ⟨Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, by simp⟩
  have hcoord : ∀ z ∈ lowerLeftArc, z ≠ ![(-1 : ℝ), 0] → (-1 : ℝ) < z 0 := by
    rintro z ⟨θ, -, rfl⟩ hne
    rcases eq_or_lt_of_le (Real.neg_one_le_cos θ) with hcos | hcos
    · exfalso
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hsin0 : Real.sin θ = 0 := by nlinarith
      apply hne; ext i; fin_cases i <;> [simpa using hcos.symm; simpa using hsin0]
    · simpa using hcos
  refine ⟨⟨hmem, fun z hz hlt ↦ not_lt_of_ge (hlt.le 0) (hcoord z hz hlt.ne)⟩,
    fun u hu hle ↦ ?_⟩
  have hconv : Convex ℝ {z : Fin 2 → ℝ | (-1 : ℝ) < z 0} := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change (-1 : ℝ) < a * z₁ 0 + b * z₂ 0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hz₂
    · nlinarith [mul_lt_mul_of_pos_left hz₁ ha_pos, mul_le_mul_of_nonneg_left hz₂.le hb]
  have hu_gt : (-1 : ℝ) < u 0 := convexHull_min
    (fun z (hz : z ∈ paretoFrontSet lowerLeftArc \ {![(-1 : ℝ), 0]}) ↦
      hcoord z (paretoFrontSet_subset _ hz.1) hz.2) hconv hu
  exact not_lt_of_ge (hle 0) hu_gt

/-- Sharpness counterexample: `(-1, 0)` on the compact arc `lowerLeftArc` admits no strictly
positive weight vector `lam : Fin 2 → ℝ` minimizing `∑ i, lam i * z i` over `lowerLeftArc`. -/
theorem not_exists_pos_weights_isMinOn_lowerLeftArc :
    ¬ ∃ lam : Fin 2 → ℝ, (∀ i, 0 < lam i) ∧
      IsMinOn (fun z ↦ ∑ i, lam i * z i) lowerLeftArc ![(-1 : ℝ), 0] := by
  rintro ⟨lam, hlam_pos, hmin⟩
  have hlam0 : 0 < lam 0 := hlam_pos 0
  have hlam1 : 0 < lam 1 := hlam_pos 1
  let t : ℝ := min (1 / 2) (lam 1 / (2 * lam 0))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_ratio : t ≤ lam 1 / (2 * lam 0) := min_le_right _ _
  have ht_mem : t ∈ Set.Icc (Real.sin 0) (Real.sin (Real.pi / 2)) := by
    rw [Real.sin_zero, Real.sin_pi_div_two]
    exact ⟨ht_pos.le, ht_le_half.trans (by norm_num)⟩
  obtain ⟨φ, hφ_mem, hsinφ⟩ :=
    intermediate_value_Icc Real.pi_div_two_pos.le Real.continuous_sin.continuousOn ht_mem
  have hφ_pos : 0 < φ := by
    rcases eq_or_lt_of_le hφ_mem.1 with rfl | hpos
    · simp at hsinφ; linarith
    · exact hpos
  have hφ_lt : φ < Real.pi / 2 := by
    rcases eq_or_lt_of_le hφ_mem.2 with heq | hlt
    · rw [heq, Real.sin_pi_div_two] at hsinφ; linarith
    · exact hlt
  let θ : ℝ := Real.pi + φ
  have hle := hmin ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  have hcos_neg : Real.cos θ = -Real.cos φ := by
    dsimp [θ]; rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
  have hsin_neg : Real.sin θ = -Real.sin φ := by
    dsimp [θ]; rw [Real.sin_add, Real.cos_pi, Real.sin_pi]; ring
  have hcosφ_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hφ_pos], hφ_lt.le⟩
  have h1_sub_cos : 1 - Real.cos φ ≤ t ^ 2 := by
    have h1 : (1 - Real.cos φ) * 1 ≤ (1 - Real.cos φ) * (1 + Real.cos φ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [Real.cos_le_one φ])
    have h2 : (1 - Real.cos φ) * (1 + Real.cos φ) = Real.sin φ ^ 2 := by
      have hsq := Real.sin_sq_add_cos_sq φ; linarith
    rw [hsinφ] at h2; linarith
  have h_ineq : lam 0 * (1 - Real.cos φ) - lam 1 * t < 0 := by
    have hlam0_sq := mul_le_mul_of_nonneg_left h1_sub_cos hlam0.le
    have ht_bound : lam 0 * t ≤ lam 1 / 2 :=
      (mul_le_mul_of_nonneg_left ht_le_ratio hlam0.le).trans_eq (by field_simp [hlam0.ne'])
    have hlam_t : lam 0 * t ^ 2 ≤ (lam 1 / 2) * t :=
      (by ring : lam 0 * t ^ 2 = (lam 0 * t) * t).trans_le
        (mul_le_mul_of_nonneg_right ht_bound ht_pos.le)
    nlinarith [mul_pos hlam1 ht_pos]
  rw [hcos_neg, hsin_neg, hsinφ] at hle
  dsimp at hle
  linarith

/-- Combined sharpness witness for finiteness of `extremeSupportedNondominatedSet` on
`lowerLeftArc`. -/
theorem lowerLeftArc_sharpness_witness :
    IsCompact lowerLeftArc ∧
      (![(-1 : ℝ), 0] : Fin 2 → ℝ) ∈ extremeSupportedNondominatedSet lowerLeftArc ∧
      ¬ ∃ lam : Fin 2 → ℝ, (∀ i, 0 < lam i) ∧
        IsMinOn (fun z ↦ ∑ i, lam i * z i) lowerLeftArc ![(-1 : ℝ), 0] :=
  ⟨isCompact_lowerLeftArc, negOne_zero_mem_extremeSupportedNondominatedSet_lowerLeftArc,
    not_exists_pos_weights_isMinOn_lowerLeftArc⟩

end Witnesses

end Multiobjective
