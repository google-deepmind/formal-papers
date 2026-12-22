module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Hypervolume Indicator and Min–Max Criterion Scaling

This module develops finite Pareto filtering, external stability, the Zitzler–Thiele hypervolume
indicator via Lebesgue measure on `ι → ℝ`, finite-set min–max criterion scaling, and an explicit
two-dimensional reference-point rank-reversal witness:

- **Finite Pareto filter and external stability**: `paretoFinset` over any `[Preorder α]`,
  set-coercion compatibility with `Multiobjective.paretoSet`, finite external stability
  `exists_mem_paretoFinset_le` by strong induction on strict-dominator counts, nonemptiness
  equivalence `paretoFinset_nonempty_iff`, and divide-and-conquer pre-filtering invariance
  `paretoFinset_biUnion_paretoFinset`.
- **Dominated region and Zitzler–Thiele hypervolume indicator**: `objImageFinset`,
  `paretoFrontFinset` (with coercion compatibility with `Multiobjective.paretoFront`),
  `dominatedRegion` as a finite union of axis-aligned boxes `Set.Icc y ref`, measurability under
  `[Countable ι]`, finiteness of Lebesgue volume under `[Fintype ι]`, real-valued `hypervolume`,
  singleton box-product formulas, dominance/subset/reference monotonicity, exact Pareto-front
  invariance `hypervolume_paretoFrontFinset`, strong-dominance positivity `hypervolume_pos_iff`,
  lower-bound box enclosure `hypervolume_le_box_of_forall_le`, two-point inclusion–exclusion
  `hypervolume_pair`, and positive coordinatewise affine scaling `hypervolume_affine_pos`.
- **Min–max criterion scaling and reference-point sensitivity**: `minMaxMin`, `minMaxMax`, and
  `minMaxScale` mapping any nonempty finite set `Y : Finset (ι → ℝ)` into `[0, 1]^ι` while
  unconditionally preserving product `≤`, strict `<`, and `IsEfficient` on `Y`, two-sided scaled
  hypervolume bounds `prod_sub_one_le_hypervolume_minMaxScale` and
  `hypervolume_minMaxScale_le_prod`, and the Pareto-incomparable 2D fronts `hvSensitivityFrontA`
  and `hvSensitivityFrontB` exhibiting rank reversal between reference points `![6 / 5, 6 / 5]`
  and `![2, 2]`.

## Main declarations

- `Multiobjective.paretoFinset`, `Multiobjective.coe_paretoFinset`,
  `Multiobjective.exists_mem_paretoFinset_le`, `Multiobjective.paretoFinset_nonempty_iff`,
  `Multiobjective.paretoFinset_biUnion_paretoFinset`.
- `Multiobjective.objImageFinset`, `Multiobjective.paretoFrontFinset`,
  `Multiobjective.coe_paretoFrontFinset`, `Multiobjective.dominatedRegion`,
  `Multiobjective.dominatedRegion_paretoFrontFinset`,
  `Multiobjective.measurableSet_dominatedRegion`, `Multiobjective.volume_dominatedRegion_lt_top`.
- `Multiobjective.hypervolume`, `Multiobjective.hypervolume_singleton`,
  `Multiobjective.hypervolume_paretoFrontFinset`, `Multiobjective.hypervolume_pos_iff`,
  `Multiobjective.hypervolume_le_box_of_forall_le`, `Multiobjective.hypervolume_pair`,
  `Multiobjective.hypervolume_objImageFinset_pair`, `Multiobjective.hypervolume_affine_pos`.
- `Multiobjective.minMaxMin`, `Multiobjective.minMaxMax`, `Multiobjective.minMaxScale`,
  `Multiobjective.minMaxScale_le_iff`, `Multiobjective.minMaxScale_lt_iff`,
  `Multiobjective.isEfficient_minMaxScale_iff`,
  `Multiobjective.prod_sub_one_le_hypervolume_minMaxScale`,
  `Multiobjective.hypervolume_minMaxScale_le_prod`,
  `Multiobjective.hvSensitivityFrontA`, `Multiobjective.hvSensitivityFrontB`,
  `Multiobjective.exists_paretoFronts_hypervolume_rank_reversal`.

## References

* Mingshi Cui, Kunting Qi, Byran Smucker, Durai Sundarmoorthi, *A Multi-Objective
  Capacity-Constrained Optimization of Corn Planting Scheduling*, arXiv:2503.20517 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

/-! ### Finite Pareto filter and external stability -/

section ParetoFinset

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- The finite Pareto set `paretoFinset S J` of `S`, filtering `u ∈ S` not strictly dominated in
`Pi.preorder` by any `v ∈ S`. -/
@[expose] noncomputable def paretoFinset (S : Finset U) (J : U → ι → α) : Finset U :=
  frontZero S J

/-- Definitional equality for `Multiobjective.paretoFinset`. -/
theorem paretoFinset_def (S : Finset U) (J : U → ι → α) :
    paretoFinset S J =
      (let := Classical.decPred fun u : U ↦ ∀ v ∈ S, ¬ J v < J u
      S.filter fun u ↦ ∀ v ∈ S, ¬ J v < J u) := by
  classical
  rw [paretoFinset, frontZero_def]
  congr 1

/-- Membership in `paretoFinset S J` is equivalent to `IsEfficient (S : Set U) J u`. -/
@[simp, grind =]
theorem mem_paretoFinset_iff {S : Finset U} {J : U → ι → α} {u : U} :
    u ∈ paretoFinset S J ↔ IsEfficient (S : Set U) J u :=
  mem_frontZero_iff_isEfficient

/-- Every element of `paretoFinset S J` belongs to `S`. -/
theorem paretoFinset_subset (S : Finset U) (J : U → ι → α) : paretoFinset S J ⊆ S :=
  frontZero_subset S J

/-- The finite Pareto set of the empty finset is empty. -/
@[simp]
theorem paretoFinset_empty (J : U → ι → α) : paretoFinset (∅ : Finset U) J = ∅ :=
  frontZero_empty J

/-- The finite Pareto set of a singleton `{u}` is `{u}`. -/
@[simp]
theorem paretoFinset_singleton (u : U) (J : U → ι → α) :
    paretoFinset ({u} : Finset U) J = {u} := by
  ext v
  simp only [mem_paretoFinset_iff, Finset.coe_singleton, Finset.mem_singleton]
  exact ⟨fun h ↦ h.mem, fun h ↦ h ▸ isEfficient_singleton J u⟩

/-- Filtering `paretoFinset S J` a second time under `J` is idempotent. -/
@[simp]
theorem paretoFinset_idem (S : Finset U) (J : U → ι → α) :
    paretoFinset (paretoFinset S J) J = paretoFinset S J := by
  ext u
  simp only [mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe, mem_paretoFinset_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v hv ↦ h.2 v hv.1⟩⟩

/-- Finite external stability: for every `u ∈ S`, there exists a Pareto-efficient decision
`uStar ∈ paretoFinset S J` satisfying `J uStar ≤ J u`. -/
theorem exists_mem_paretoFinset_le {S : Finset U} {J : U → ι → α} {u : U} (hu : u ∈ S) :
    ∃ uStar ∈ paretoFinset S J, J uStar ≤ J u :=
  exists_mem_frontZero_le hu

/-- `paretoFinset S J` is nonempty if and only if `S` is nonempty. -/
@[simp, grind =]
theorem paretoFinset_nonempty_iff {S : Finset U} {J : U → ι → α} :
    (paretoFinset S J).Nonempty ↔ S.Nonempty :=
  ⟨fun h ↦ h.mono (paretoFinset_subset S J), fun h ↦ frontZero_nonempty_of_nonempty h J⟩

/-- Divide-and-conquer reduction for `paretoFinset`: pre-filtering each block `P k` before taking
a finite union preserves the global finite Pareto set. -/
theorem paretoFinset_biUnion_paretoFinset {κ : Type*} [DecidableEq U] (K : Finset κ)
    (P : κ → Finset U) (J : U → ι → α) :
    paretoFinset (K.biUnion fun k ↦ paretoFinset (P k) J) J =
      paretoFinset (K.biUnion P) J := by
  ext u
  simp only [mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe, Finset.mem_biUnion,
    mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨k, hk, huP, -⟩, hndom⟩
    refine ⟨⟨k, hk, huP⟩, ?_⟩
    rintro v ⟨k', hk', hvP⟩ hlt
    obtain ⟨vStar, hvStar, hle⟩ := exists_mem_paretoFinset_le (J := J) hvP
    have hvStar' := isEfficient_iff.mp (mem_paretoFinset_iff.mp hvStar)
    exact hndom vStar ⟨k', hk', hvStar'⟩ (lt_of_le_of_lt hle hlt)
  · rintro ⟨⟨k, hk, huP⟩, hndom⟩
    refine ⟨⟨k, hk, huP, fun v hvP ↦ hndom v ⟨k, hk, hvP⟩⟩, ?_⟩
    rintro v ⟨k', hk', hvP, -⟩
    exact hndom v ⟨k', hk', hvP⟩

end Preorder

/-- Coercing `paretoFinset S J` to `Set U` yields `paretoSet (S : Set U) J`. -/
theorem coe_paretoFinset {U ι : Type*} (S : Finset U) (J : U → ι → ℝ) :
    (paretoFinset S J : Set U) = paretoSet (S : Set U) J := by
  ext u
  simp only [Finset.mem_coe, mem_paretoFinset_iff, mem_paretoSet_iff]

end ParetoFinset

/-! ### Finite objective images, dominated regions, and hypervolume indicator -/

section DominatedRegionAndHypervolume

section ObjectiveImages

variable {U ι : Type*}

/-- The finite objective image `J(S)` of `S : Finset U` under `J : U → ι → ℝ`. -/
@[expose] noncomputable def objImageFinset (S : Finset U) (J : U → ι → ℝ) : Finset (ι → ℝ) :=
  let := Classical.decEq (ι → ℝ)
  S.image J

/-- Definitional equality for `Multiobjective.objImageFinset`. -/
theorem objImageFinset_def (S : Finset U) (J : U → ι → ℝ) :
    objImageFinset S J = (let := Classical.decEq (ι → ℝ); S.image J) := rfl

@[simp, grind =]
theorem mem_objImageFinset_iff {S : Finset U} {J : U → ι → ℝ} {y : ι → ℝ} :
    y ∈ objImageFinset S J ↔ ∃ u ∈ S, J u = y := by
  simp only [objImageFinset_def, Finset.mem_image]

@[simp]
theorem objImageFinset_empty (J : U → ι → ℝ) : objImageFinset (∅ : Finset U) J = ∅ := by
  simp only [objImageFinset_def, Finset.image_empty]

@[simp]
theorem objImageFinset_singleton (u : U) (J : U → ι → ℝ) :
    objImageFinset ({u} : Finset U) J = {J u} := by
  simp only [objImageFinset_def, Finset.image_singleton]

@[simp, grind =]
theorem objImageFinset_nonempty_iff {S : Finset U} {J : U → ι → ℝ} :
    (objImageFinset S J).Nonempty ↔ S.Nonempty := by
  simp only [objImageFinset_def, Finset.image_nonempty]

/-- Monotonicity of `objImageFinset` with respect to subset inclusion. -/
theorem objImageFinset_mono {S₁ S₂ : Finset U} (h : S₁ ⊆ S₂) (J : U → ι → ℝ) :
    objImageFinset S₁ J ⊆ objImageFinset S₂ J := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_objImageFinset_iff.mp hy
  exact mem_objImageFinset_iff.mpr ⟨u, h hu, rfl⟩

/-- Coercing `objImageFinset S J` to `Set (ι → ℝ)` yields `J '' (S : Set U)`. -/
theorem coe_objImageFinset (S : Finset U) (J : U → ι → ℝ) :
    (objImageFinset S J : Set (ι → ℝ)) = J '' (S : Set U) := by
  simp only [objImageFinset_def, Finset.coe_image]

/-- Compatibility of `objImageFinset S J` with `Finset.image` under `[DecidableEq (ι → ℝ)]`. -/
theorem objImageFinset_eq_image [DecidableEq (ι → ℝ)] (S : Finset U) (J : U → ι → ℝ) :
    objImageFinset S J = S.image J := by
  ext y
  simp only [mem_objImageFinset_iff, Finset.mem_image]

/-- The finite Pareto front `J(paretoFinset S J)` of `S : Finset U` under `J : U → ι → ℝ`. -/
@[expose] noncomputable def paretoFrontFinset (S : Finset U) (J : U → ι → ℝ) :
    Finset (ι → ℝ) :=
  objImageFinset (paretoFinset S J) J

/-- Definitional equality for `Multiobjective.paretoFrontFinset`. -/
theorem paretoFrontFinset_def (S : Finset U) (J : U → ι → ℝ) :
    paretoFrontFinset S J = objImageFinset (paretoFinset S J) J := rfl

@[simp, grind =]
theorem mem_paretoFrontFinset_iff {S : Finset U} {J : U → ι → ℝ} {y : ι → ℝ} :
    y ∈ paretoFrontFinset S J ↔ ∃ u, IsEfficient (S : Set U) J u ∧ J u = y := by
  simp only [paretoFrontFinset_def, mem_objImageFinset_iff, mem_paretoFinset_iff]

/-- The finite Pareto front `paretoFrontFinset S J` is contained in `objImageFinset S J`. -/
theorem paretoFrontFinset_subset_objImageFinset (S : Finset U) (J : U → ι → ℝ) :
    paretoFrontFinset S J ⊆ objImageFinset S J :=
  objImageFinset_mono (paretoFinset_subset S J) J

@[simp, grind =]
theorem paretoFrontFinset_nonempty_iff {S : Finset U} {J : U → ι → ℝ} :
    (paretoFrontFinset S J).Nonempty ↔ S.Nonempty := by
  simp only [paretoFrontFinset_def, objImageFinset_nonempty_iff, paretoFinset_nonempty_iff]

/-- Coercing `paretoFrontFinset S J` to `Set (ι → ℝ)` yields `paretoFront (S : Set U) J`. -/
theorem coe_paretoFrontFinset (S : Finset U) (J : U → ι → ℝ) :
    (paretoFrontFinset S J : Set (ι → ℝ)) = paretoFront (S : Set U) J := by
  ext y
  simp only [Finset.mem_coe, mem_paretoFrontFinset_iff, mem_paretoFront_iff]

end ObjectiveImages

section DominatedRegion

/-- The dominated region `⋃ y ∈ Y, Set.Icc y ref` of a finite objective set `Y : Finset (ι → ℝ)`
below a reference vector `ref : ι → ℝ`. -/
@[expose] def dominatedRegion {ι : Type*} (Y : Finset (ι → ℝ)) (ref : ι → ℝ) : Set (ι → ℝ) :=
  ⋃ y ∈ Y, Set.Icc y ref

/-- Definitional equality for `Multiobjective.dominatedRegion`. -/
theorem dominatedRegion_def {ι : Type*} (Y : Finset (ι → ℝ)) (ref : ι → ℝ) :
    dominatedRegion Y ref = ⋃ y ∈ Y, Set.Icc y ref := rfl

@[simp, grind =]
theorem mem_dominatedRegion_iff {ι : Type*} {Y : Finset (ι → ℝ)} {ref z : ι → ℝ} :
    z ∈ dominatedRegion Y ref ↔ ∃ y ∈ Y, y ≤ z ∧ z ≤ ref := by
  simp only [dominatedRegion_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

@[simp]
theorem dominatedRegion_empty {ι : Type*} (ref : ι → ℝ) :
    dominatedRegion (∅ : Finset (ι → ℝ)) ref = ∅ := by
  ext z
  simp only [mem_dominatedRegion_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun y hy ↦ (Finset.notMem_empty y hy).elim

@[simp]
theorem dominatedRegion_singleton {ι : Type*} (y ref : ι → ℝ) :
    dominatedRegion ({y} : Finset (ι → ℝ)) ref = Set.Icc y ref := by
  simp only [dominatedRegion_def, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]

/-- Inserting `y` into `Y` adjoins the box `Set.Icc y ref` to `dominatedRegion Y ref`. -/
theorem dominatedRegion_insert {ι : Type*} [DecidableEq (ι → ℝ)] (y : ι → ℝ)
    (Y : Finset (ι → ℝ)) (ref : ι → ℝ) :
    dominatedRegion (insert y Y) ref = Set.Icc y ref ∪ dominatedRegion Y ref := by
  ext z
  simp only [mem_dominatedRegion_iff, Finset.mem_insert, Set.mem_union, Set.mem_Icc]
  aesop

/-- The dominated region of `Y₁ ∪ Y₂` is the union of their dominated regions. -/
theorem dominatedRegion_union {ι : Type*} [DecidableEq (ι → ℝ)] (Y₁ Y₂ : Finset (ι → ℝ))
    (ref : ι → ℝ) :
    dominatedRegion (Y₁ ∪ Y₂) ref = dominatedRegion Y₁ ref ∪ dominatedRegion Y₂ ref := by
  ext z
  simp only [mem_dominatedRegion_iff, Finset.mem_union, Set.mem_union]
  aesop

/-- Dominance monotonicity of `dominatedRegion`: if every `y₁ ∈ Y₁` is coordinatewise dominated
by some `y₂ ∈ Y₂` (`y₂ ≤ y₁`), then `dominatedRegion Y₁ ref ⊆ dominatedRegion Y₂ ref`. -/
theorem dominatedRegion_subset_of_forall_exists_le {ι : Type*} {Y₁ Y₂ : Finset (ι → ℝ)}
    (h : ∀ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, y₂ ≤ y₁) (ref : ι → ℝ) :
    dominatedRegion Y₁ ref ⊆ dominatedRegion Y₂ ref := by
  intro z hz
  obtain ⟨y₁, hy₁, hy₁z, hzref⟩ := mem_dominatedRegion_iff.mp hz
  obtain ⟨y₂, hy₂, hy₂y₁⟩ := h y₁ hy₁
  exact mem_dominatedRegion_iff.mpr ⟨y₂, hy₂, hy₂y₁.trans hy₁z, hzref⟩

/-- Subset monotonicity of `dominatedRegion`. -/
theorem dominatedRegion_mono_subset {ι : Type*} {Y₁ Y₂ : Finset (ι → ℝ)} (h : Y₁ ⊆ Y₂)
    (ref : ι → ℝ) : dominatedRegion Y₁ ref ⊆ dominatedRegion Y₂ ref :=
  dominatedRegion_subset_of_forall_exists_le (fun y hy ↦ ⟨y, h hy, le_rfl⟩) ref

/-- Reference-point monotonicity of `dominatedRegion`: if `ref₁ ≤ ref₂`, then
`dominatedRegion Y ref₁ ⊆ dominatedRegion Y ref₂`. -/
theorem dominatedRegion_mono_ref {ι : Type*} (Y : Finset (ι → ℝ)) {ref₁ ref₂ : ι → ℝ}
    (h : ref₁ ≤ ref₂) : dominatedRegion Y ref₁ ⊆ dominatedRegion Y ref₂ := by
  intro z hz
  obtain ⟨y, hy, hyz, hzref⟩ := mem_dominatedRegion_iff.mp hz
  exact mem_dominatedRegion_iff.mpr ⟨y, hy, hyz, hzref.trans h⟩

/-- Exact Pareto-front reduction for `dominatedRegion`: pruning dominated decisions via
`paretoFinset` leaves the dominated region unchanged. -/
theorem dominatedRegion_paretoFrontFinset {U ι : Type*} (S : Finset U) (J : U → ι → ℝ)
    (ref : ι → ℝ) :
    dominatedRegion (paretoFrontFinset S J) ref = dominatedRegion (objImageFinset S J) ref := by
  refine Set.Subset.antisymm
    (dominatedRegion_mono_subset (paretoFrontFinset_subset_objImageFinset S J) ref)
    (dominatedRegion_subset_of_forall_exists_le ?_ ref)
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_objImageFinset_iff.mp hy
  obtain ⟨uStar, huStar, hle⟩ := exists_mem_paretoFinset_le (J := J) hu
  exact ⟨J uStar, mem_objImageFinset_iff.mpr ⟨uStar, huStar, rfl⟩, hle⟩

/-- On `[Countable ι]`, every dominated region in `ι → ℝ` is measurable in the product Borel
σ-algebra. -/
theorem measurableSet_dominatedRegion {ι : Type*} [Countable ι] (Y : Finset (ι → ℝ))
    (ref : ι → ℝ) : MeasurableSet (dominatedRegion Y ref) := by
  rw [dominatedRegion_def]
  refine Finset.measurableSet_biUnion Y fun y _ ↦ ?_
  rw [← Set.pi_univ_Icc]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

end DominatedRegion

section Hypervolume

variable {ι : Type*} [Fintype ι]

private lemma volume_Icc_pi_lt_top (y ref : ι → ℝ) :
    MeasureTheory.volume (Set.Icc y ref) < ⊤ := by
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Every dominated region in `ι → ℝ` (`[Fintype ι]`) has finite Lebesgue measure. -/
theorem volume_dominatedRegion_lt_top (Y : Finset (ι → ℝ)) (ref : ι → ℝ) :
    MeasureTheory.volume (dominatedRegion Y ref) < ⊤ := by
  rw [dominatedRegion_def]
  exact (MeasureTheory.measure_biUnion_finset_le Y fun y ↦ Set.Icc y ref).trans_lt
    (ENNReal.sum_lt_top.mpr fun y _ ↦ volume_Icc_pi_lt_top y ref)

/-- The Zitzler–Thiele hypervolume indicator of a finite objective set `Y : Finset (ι → ℝ)` with
respect to a reference point `ref : ι → ℝ`, defined as the real-valued Lebesgue measure
`volume.real (dominatedRegion Y ref)`. -/
@[expose] noncomputable def hypervolume (Y : Finset (ι → ℝ)) (ref : ι → ℝ) : ℝ :=
  MeasureTheory.volume.real (dominatedRegion Y ref)

/-- Definitional equality for `Multiobjective.hypervolume`. -/
theorem hypervolume_def (Y : Finset (ι → ℝ)) (ref : ι → ℝ) :
    hypervolume Y ref = MeasureTheory.volume.real (dominatedRegion Y ref) := rfl

/-- The hypervolume indicator is nonnegative for all `Y` and `ref`. -/
theorem hypervolume_nonneg (Y : Finset (ι → ℝ)) (ref : ι → ℝ) : 0 ≤ hypervolume Y ref :=
  MeasureTheory.measureReal_nonneg

/-- The hypervolume of the empty set is `0`. -/
@[simp]
theorem hypervolume_empty (ref : ι → ℝ) : hypervolume (∅ : Finset (ι → ℝ)) ref = 0 := by
  simp only [hypervolume_def, dominatedRegion_empty, MeasureTheory.measureReal_empty]

/-- The hypervolume of a singleton `{y}` below `ref` equals the box product
`∏ i, max 0 (ref i - y i)`. -/
theorem hypervolume_singleton (y ref : ι → ℝ) :
    hypervolume ({y} : Finset (ι → ℝ)) ref = ∏ i, max 0 (ref i - y i) := by
  simp only [hypervolume_def, dominatedRegion_singleton, MeasureTheory.measureReal_def,
    Real.volume_Icc_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal', max_comm]

/-- When `y ≤ ref`, `hypervolume {y} ref` equals `∏ i, (ref i - y i)`. -/
theorem hypervolume_singleton_of_le {y ref : ι → ℝ} (h : y ≤ ref) :
    hypervolume ({y} : Finset (ι → ℝ)) ref = ∏ i, (ref i - y i) := by
  rw [hypervolume_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ max_eq_right (sub_nonneg.mpr (h i))

/-- Dominance monotonicity of `hypervolume`: if every `y₁ ∈ Y₁` is dominated by some `y₂ ∈ Y₂`
(`y₂ ≤ y₁`), then `hypervolume Y₁ ref ≤ hypervolume Y₂ ref`. -/
theorem hypervolume_le_of_forall_exists_le {Y₁ Y₂ : Finset (ι → ℝ)}
    (h : ∀ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, y₂ ≤ y₁) (ref : ι → ℝ) :
    hypervolume Y₁ ref ≤ hypervolume Y₂ ref :=
  MeasureTheory.measureReal_mono (dominatedRegion_subset_of_forall_exists_le h ref)
    (volume_dominatedRegion_lt_top Y₂ ref).ne

/-- Subset monotonicity of `hypervolume`. -/
theorem hypervolume_mono_subset {Y₁ Y₂ : Finset (ι → ℝ)} (h : Y₁ ⊆ Y₂) (ref : ι → ℝ) :
    hypervolume Y₁ ref ≤ hypervolume Y₂ ref :=
  hypervolume_le_of_forall_exists_le (fun y hy ↦ ⟨y, h hy, le_rfl⟩) ref

/-- Reference-point monotonicity of `hypervolume`: if `ref₁ ≤ ref₂`, then
`hypervolume Y ref₁ ≤ hypervolume Y ref₂`. -/
theorem hypervolume_mono_ref (Y : Finset (ι → ℝ)) {ref₁ ref₂ : ι → ℝ} (h : ref₁ ≤ ref₂) :
    hypervolume Y ref₁ ≤ hypervolume Y ref₂ :=
  MeasureTheory.measureReal_mono (dominatedRegion_mono_ref Y h)
    (volume_dominatedRegion_lt_top Y ref₂).ne

/-- Exact Pareto-front invariance of `hypervolume`: filtering `S` to `paretoFinset S J` leaves
the hypervolume indicator unchanged. -/
theorem hypervolume_paretoFrontFinset {U : Type*} (S : Finset U) (J : U → ι → ℝ)
    (ref : ι → ℝ) :
    hypervolume (paretoFrontFinset S J) ref = hypervolume (objImageFinset S J) ref := by
  simp only [hypervolume_def, dominatedRegion_paretoFrontFinset]

/-- Strict positivity characterization of `hypervolume`: `0 < hypervolume Y ref` if and only if
some `y ∈ Y` strongly dominates `ref` (`∀ i, y i < ref i`). -/
theorem hypervolume_pos_iff {Y : Finset (ι → ℝ)} {ref : ι → ℝ} :
    0 < hypervolume Y ref ↔ ∃ y ∈ Y, StronglyDominates y ref := by
  constructor
  · intro hpos
    have hsum : hypervolume Y ref ≤ ∑ y ∈ Y, hypervolume {y} ref := by
      simp only [hypervolume_def, dominatedRegion_singleton]
      rw [dominatedRegion_def]
      exact MeasureTheory.measureReal_biUnion_finset_le Y fun y ↦ Set.Icc y ref
    have hex : ∃ y ∈ Y, 0 < hypervolume {y} ref := by
      by_contra! hle
      exact ( hpos.trans_le (hsum.trans (Finset.sum_nonpos hle)) ).false
    obtain ⟨y, hy, hypos⟩ := hex
    refine ⟨y, hy, stronglyDominates_iff.mpr fun i ↦ ?_⟩
    rw [hypervolume_singleton] at hypos
    have hi_ne : max 0 (ref i - y i) ≠ 0 := by
      intro hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero] at hypos
      exact lt_irrefl (0 : ℝ) hypos
    have hi_pos : 0 < max 0 (ref i - y i) :=
      lt_of_le_of_ne (le_max_left 0 _) hi_ne.symm
    rcases lt_max_iff.mp hi_pos with h0 | hsub
    · exact (lt_irrefl (0 : ℝ) h0).elim
    · exact sub_pos.mp hsub
  · rintro ⟨y, hy, hdom⟩
    refine lt_of_lt_of_le ?_ (hypervolume_mono_subset (Finset.singleton_subset_iff.mpr hy) ref)
    rw [hypervolume_singleton]
    refine Finset.prod_pos fun i _ ↦ ?_
    exact lt_of_lt_of_le (sub_pos.mpr (stronglyDominates_iff.mp hdom i)) (le_max_right 0 _)

/-- On `[Nonempty ι]`, positive hypervolume implies the existence of `y ∈ Y` with strict product
inequality `y < ref`. -/
theorem exists_lt_of_hypervolume_pos [Nonempty ι] {Y : Finset (ι → ℝ)} {ref : ι → ℝ}
    (h : 0 < hypervolume Y ref) : ∃ y ∈ Y, y < ref := by
  obtain ⟨y, hy, hdom⟩ := hypervolume_pos_iff.mp h
  exact ⟨y, hy, hdom.lt⟩

/-- Box enclosure bound: if `lb ≤ y` for every `y ∈ Y`, then
`hypervolume Y ref ≤ ∏ i, max 0 (ref i - lb i)`. -/
theorem hypervolume_le_box_of_forall_le {Y : Finset (ι → ℝ)} {lb ref : ι → ℝ}
    (h : ∀ y ∈ Y, lb ≤ y) :
    hypervolume Y ref ≤ ∏ i, max 0 (ref i - lb i) := by
  rw [← hypervolume_singleton lb ref]
  exact hypervolume_le_of_forall_exists_le
    (fun y hy ↦ ⟨lb, Finset.mem_singleton_self lb, h y hy⟩) ref

/-- Inclusion–exclusion for the real Lebesgue measure of the union of two boxes sharing an upper
corner `ref` in `ι → ℝ`. -/
theorem volume_real_Icc_union (y₁ y₂ ref : ι → ℝ) :
    MeasureTheory.volume.real (Set.Icc y₁ ref ∪ Set.Icc y₂ ref) =
      MeasureTheory.volume.real (Set.Icc y₁ ref) +
        MeasureTheory.volume.real (Set.Icc y₂ ref) -
        MeasureTheory.volume.real (Set.Icc (y₁ ⊔ y₂) ref) := by
  have hm : MeasurableSet (Set.Icc y₂ ref) := by
    rw [← Set.pi_univ_Icc]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hadd := MeasureTheory.measureReal_union_add_inter₀ hm.nullMeasurableSet
    (volume_Icc_pi_lt_top y₁ ref).ne (volume_Icc_pi_lt_top y₂ ref).ne
  rw [Set.Icc_inter_Icc, inf_idem] at hadd
  linarith

/-- Two-point inclusion–exclusion formula for `hypervolume`. -/
theorem hypervolume_pair [DecidableEq (ι → ℝ)] (y₁ y₂ ref : ι → ℝ) :
    hypervolume (insert y₁ ({y₂} : Finset (ι → ℝ))) ref =
      hypervolume {y₁} ref + hypervolume {y₂} ref - hypervolume {y₁ ⊔ y₂} ref := by
  simp only [hypervolume_def, dominatedRegion_insert, dominatedRegion_singleton,
    volume_real_Icc_union]

/-- Two-point inclusion–exclusion formula for `hypervolume` on `objImageFinset` of a pair in a
decision space with `[DecidableEq U]`. -/
theorem hypervolume_objImageFinset_pair {U : Type*} [DecidableEq U] (u₁ u₂ : U)
    (J : U → ι → ℝ) (ref : ι → ℝ) :
    hypervolume (objImageFinset (insert u₁ ({u₂} : Finset U)) J) ref =
      hypervolume {J u₁} ref + hypervolume {J u₂} ref - hypervolume {J u₁ ⊔ J u₂} ref := by
  classical
  rw [objImageFinset_eq_image, Finset.image_insert, Finset.image_singleton, hypervolume_pair]

/-- Positive coordinatewise affine scaling of `hypervolume`: mapping each coordinate by
`z i ↦ a i * z i + b i` with `0 < a i` multiplies `hypervolume` by `∏ i, a i`. -/
theorem hypervolume_affine_pos (Y : Finset (ι → ℝ)) (ref a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    hypervolume (objImageFinset Y (fun z i ↦ a i * z i + b i))
        (fun i ↦ a i * ref i + b i) =
      (∏ i, a i) * hypervolume Y ref := by
  classical
  let M : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (a i)⁻¹
  have hdom : dominatedRegion (objImageFinset Y (fun z i ↦ a i * z i + b i))
        (fun i ↦ a i * ref i + b i) =
      (fun w : ι → ℝ ↦ w + (-b)) ⁻¹' (Matrix.mulVecLin M ⁻¹' dominatedRegion Y ref) := by
    ext z
    simp only [mem_dominatedRegion_iff, mem_objImageFinset_iff, Set.mem_preimage, M,
      Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.le_def]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyz, hzref⟩
      refine ⟨y, hy, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [le_inv_mul_iff₀ (ha i)]
        linarith [hyz i]
      · rw [inv_mul_le_iff₀ (ha i)]
        linarith [hzref i]
    · rintro ⟨y, hy, hyz, hzref⟩
      refine ⟨_, ⟨y, hy, rfl⟩, fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := (le_inv_mul_iff₀ (ha i)).mp (hyz i)
        linarith
      · have h2 := (inv_mul_le_iff₀ (ha i)).mp (hzref i)
        linarith
  have hdet_pos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hMdet : M.det = (∏ i, a i)⁻¹ := by
    simp only [M, Matrix.det_diagonal, Finset.prod_inv_distrib]
  have hMdet_ne : M.det ≠ 0 := by
    rw [hMdet]
    exact inv_ne_zero hdet_pos.ne'
  have hmeas_lin : Measurable (Matrix.mulVecLin M) :=
    Continuous.measurable (LinearMap.continuous_on_pi _)
  have hvol : MeasureTheory.volume (dominatedRegion
        (objImageFinset Y (fun z i ↦ a i * z i + b i)) (fun i ↦ a i * ref i + b i)) =
      ENNReal.ofReal (∏ i, a i) * MeasureTheory.volume (dominatedRegion Y ref) := by
    rw [hdom, MeasureTheory.measure_preimage_add_right,
      ← MeasureTheory.Measure.map_apply hmeas_lin (measurableSet_dominatedRegion Y ref),
      Real.map_matrix_volume_pi_eq_smul_volume_pi hMdet_ne, hMdet, inv_inv,
      abs_of_pos hdet_pos, smul_apply, smul_eq_mul]
  simp only [hypervolume_def, MeasureTheory.measureReal_def, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hdet_pos.le]

end Hypervolume

end DominatedRegionAndHypervolume

/-! ### Min–max criterion scaling and 2D reference-point sensitivity -/

section MinMaxScaling

section ScalingOrder

variable {ι : Type*}

/-- Coordinatewise minimum `min_{y ∈ Y} y i` of a nonempty finite objective set `Y`. -/
@[expose] def minMaxMin (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (i : ι) : ℝ :=
  Y.inf' hY fun y ↦ y i

/-- Definitional equality for `Multiobjective.minMaxMin`. -/
theorem minMaxMin_def (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (i : ι) :
    minMaxMin Y hY i = Y.inf' hY fun y ↦ y i := rfl

/-- Coordinatewise maximum `max_{y ∈ Y} y i` of a nonempty finite objective set `Y`. -/
@[expose] def minMaxMax (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (i : ι) : ℝ :=
  Y.sup' hY fun y ↦ y i

/-- Definitional equality for `Multiobjective.minMaxMax`. -/
theorem minMaxMax_def (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (i : ι) :
    minMaxMax Y hY i = Y.sup' hY fun y ↦ y i := rfl

/-- For every `y ∈ Y`, `minMaxMin Y hY i ≤ y i`. -/
theorem minMaxMin_le {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y : ι → ℝ} (hy : y ∈ Y) (i : ι) :
    minMaxMin Y hY i ≤ y i :=
  Finset.inf'_le (fun z ↦ z i) hy

/-- For every `y ∈ Y`, `y i ≤ minMaxMax Y hY i`. -/
theorem le_minMaxMax {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y : ι → ℝ} (hy : y ∈ Y) (i : ι) :
    y i ≤ minMaxMax Y hY i :=
  Finset.le_sup' (fun z ↦ z i) hy

/-- For any nonempty finite set `Y`, `minMaxMin Y hY i ≤ minMaxMax Y hY i`. -/
theorem minMaxMin_le_minMaxMax {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) (i : ι) :
    minMaxMin Y hY i ≤ minMaxMax Y hY i := by
  obtain ⟨y, hy⟩ := hY
  exact (minMaxMin_le ⟨y, hy⟩ hy i).trans (le_minMaxMax ⟨y, hy⟩ hy i)

/-- Finite-set min–max criterion scaling map `z ↦ i ↦ (z i - y_i^min) / (y_i^max - y_i^min)`
(evaluating to `0` by real division when `y_i^max = y_i^min`). -/
@[expose] noncomputable def minMaxScale (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (z : ι → ℝ)
    (i : ι) : ℝ :=
  (z i - minMaxMin Y hY i) / (minMaxMax Y hY i - minMaxMin Y hY i)

/-- Definitional equality for `Multiobjective.minMaxScale`. -/
theorem minMaxScale_def (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) :
    minMaxScale Y hY = fun z i ↦
      (z i - minMaxMin Y hY i) / (minMaxMax Y hY i - minMaxMin Y hY i) := rfl

@[simp, grind =]
theorem minMaxScale_apply (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (z : ι → ℝ) (i : ι) :
    minMaxScale Y hY z i =
      (z i - minMaxMin Y hY i) / (minMaxMax Y hY i - minMaxMin Y hY i) := rfl

/-- For every `y ∈ Y`, each scaled coordinate `minMaxScale Y hY y i` is nonnegative. -/
theorem minMaxScale_nonneg {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y : ι → ℝ} (hy : y ∈ Y)
    (i : ι) : 0 ≤ minMaxScale Y hY y i := by
  rw [minMaxScale_apply]
  exact div_nonneg (sub_nonneg.mpr (minMaxMin_le hY hy i))
    (sub_nonneg.mpr (minMaxMin_le_minMaxMax hY i))

/-- For every `y ∈ Y`, each scaled coordinate `minMaxScale Y hY y i` is at most `1`. -/
theorem minMaxScale_le_one {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y : ι → ℝ} (hy : y ∈ Y)
    (i : ι) : minMaxScale Y hY y i ≤ 1 := by
  rw [minMaxScale_apply]
  rcases lt_or_eq_of_le (sub_nonneg.mpr (minMaxMin_le_minMaxMax hY i)) with hpos | heq
  · exact (div_le_one hpos).mpr (sub_le_sub_right (le_minMaxMax hY hy i) _)
  · rw [← heq, div_zero]
    exact zero_le_one

/-- Unconditional coordinatewise `≤`-preservation of `minMaxScale` on `Y`. -/
theorem minMaxScale_apply_le_iff {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y₁ y₂ : ι → ℝ}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (i : ι) :
    minMaxScale Y hY y₁ i ≤ minMaxScale Y hY y₂ i ↔ y₁ i ≤ y₂ i := by
  rw [minMaxScale_apply, minMaxScale_apply]
  rcases lt_or_eq_of_le (minMaxMin_le_minMaxMax hY i) with hlt | heq
  · rw [div_le_div_iff_of_pos_right (sub_pos.mpr hlt), sub_le_sub_iff_right]
  · have hy₁_eq : y₁ i = minMaxMin Y hY i :=
      le_antisymm ((le_minMaxMax hY hy₁ i).trans_eq heq.symm) (minMaxMin_le hY hy₁ i)
    have hy₂_eq : y₂ i = minMaxMin Y hY i :=
      le_antisymm ((le_minMaxMax hY hy₂ i).trans_eq heq.symm) (minMaxMin_le hY hy₂ i)
    rw [← heq, sub_self, div_zero, div_zero, hy₁_eq, hy₂_eq]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Unconditional coordinatewise `<`-preservation of `minMaxScale` on `Y`. -/
theorem minMaxScale_apply_lt_iff {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y₁ y₂ : ι → ℝ}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (i : ι) :
    minMaxScale Y hY y₁ i < minMaxScale Y hY y₂ i ↔ y₁ i < y₂ i := by
  simp only [lt_iff_le_not_ge, minMaxScale_apply_le_iff hY hy₁ hy₂ i,
    minMaxScale_apply_le_iff hY hy₂ hy₁ i]

/-- Unconditional product-order preservation of `minMaxScale` on `Y`: for `y₁, y₂ ∈ Y`,
`minMaxScale Y hY y₁ ≤ minMaxScale Y hY y₂ ↔ y₁ ≤ y₂`. -/
theorem minMaxScale_le_iff {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y₁ y₂ : ι → ℝ}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    minMaxScale Y hY y₁ ≤ minMaxScale Y hY y₂ ↔ y₁ ≤ y₂ :=
  forall_congr' fun i ↦ minMaxScale_apply_le_iff hY hy₁ hy₂ i

/-- Unconditional strict product-order preservation of `minMaxScale` on `Y`: for `y₁, y₂ ∈ Y`,
`minMaxScale Y hY y₁ < minMaxScale Y hY y₂ ↔ y₁ < y₂`. -/
theorem minMaxScale_lt_iff {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y₁ y₂ : ι → ℝ}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    minMaxScale Y hY y₁ < minMaxScale Y hY y₂ ↔ y₁ < y₂ := by
  simp only [lt_iff_le_not_ge, minMaxScale_le_iff hY hy₁ hy₂, minMaxScale_le_iff hY hy₂ hy₁]

/-- Pareto efficiency on `S` is invariant under post-composing `J` with `minMaxScale Y hY`
whenever `∀ u ∈ S, J u ∈ Y`. -/
theorem isEfficient_minMaxScale_iff {U : Type*} {Y : Finset (ι → ℝ)} (hY : Y.Nonempty)
    {S : Set U} {J : U → ι → ℝ} (hSY : ∀ u ∈ S, J u ∈ Y) {uStar : U} :
    IsEfficient S (fun u ↦ minMaxScale Y hY (J u)) uStar ↔ IsEfficient S J uStar := by
  simp only [isEfficient_iff]
  refine and_congr_right fun huStar ↦ forall₂_congr fun u hu ↦ ?_
  rw [minMaxScale_lt_iff hY (hSY u hu) (hSY uStar huStar)]

end ScalingOrder

section ScaledHypervolumeBounds

variable {ι : Type*} [Fintype ι]

/-- Lower bound on the hypervolume of a nonempty min–max scaled subset `Z ⊆ Y` relative to a
reference point `ref` satisfying `1 ≤ ref i`:
`(∏ i, (ref i - 1)) ≤ hypervolume (objImageFinset Z (minMaxScale Y hY)) ref`. -/
theorem prod_sub_one_le_hypervolume_minMaxScale {Y Z : Finset (ι → ℝ)} (hY : Y.Nonempty)
    (hZY : Z ⊆ Y) (hZ : Z.Nonempty) {ref : ι → ℝ} (href : ∀ i, 1 ≤ ref i) :
    (∏ i, (ref i - 1)) ≤ hypervolume (objImageFinset Z (minMaxScale Y hY)) ref := by
  obtain ⟨z₀, hz₀⟩ := hZ
  have hz₀Y : z₀ ∈ Y := hZY hz₀
  have hmem : minMaxScale Y hY z₀ ∈ objImageFinset Z (minMaxScale Y hY) :=
    mem_objImageFinset_iff.mpr ⟨z₀, hz₀, rfl⟩
  have hle_ref : minMaxScale Y hY z₀ ≤ ref :=
    fun i ↦ (minMaxScale_le_one hY hz₀Y i).trans (href i)
  refine le_trans ?_ (hypervolume_mono_subset (Finset.singleton_subset_iff.mpr hmem) ref)
  rw [hypervolume_singleton_of_le hle_ref]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (href i))
    fun i _ ↦ sub_le_sub_left (minMaxScale_le_one hY hz₀Y i) (ref i)

/-- Upper bound on the hypervolume of a min–max scaled subset `Z ⊆ Y` relative to a nonnegative
reference point `ref`:
`hypervolume (objImageFinset Z (minMaxScale Y hY)) ref ≤ ∏ i, ref i`. -/
theorem hypervolume_minMaxScale_le_prod {Y Z : Finset (ι → ℝ)} (hY : Y.Nonempty)
    (hZY : Z ⊆ Y) {ref : ι → ℝ} (href : ∀ i, 0 ≤ ref i) :
    hypervolume (objImageFinset Z (minMaxScale Y hY)) ref ≤ ∏ i, ref i := by
  have hbox : hypervolume (objImageFinset Z (minMaxScale Y hY)) ref ≤
      ∏ i, max 0 (ref i - (0 : ι → ℝ) i) := by
    refine hypervolume_le_box_of_forall_le fun w hw i ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_objImageFinset_iff.mp hw
    exact minMaxScale_nonneg hY (hZY hz) i
  refine hbox.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp only [Pi.zero_apply, sub_zero, max_eq_right (href i)]

/-- Two-sided hypervolume enclosure for a nonempty min–max scaled subset `Z ⊆ Y` at any
reference point `ref` satisfying `1 ≤ ref i` for all `i : ι`. -/
theorem hypervolume_minMaxScale_mem_Icc {Y Z : Finset (ι → ℝ)} (hY : Y.Nonempty)
    (hZY : Z ⊆ Y) (hZ : Z.Nonempty) {ref : ι → ℝ} (href : ∀ i, 1 ≤ ref i) :
    hypervolume (objImageFinset Z (minMaxScale Y hY)) ref ∈
      Set.Icc (∏ i, (ref i - 1)) (∏ i, ref i) :=
  ⟨prod_sub_one_le_hypervolume_minMaxScale hY hZY hZ href,
    hypervolume_minMaxScale_le_prod hY hZY fun i ↦ zero_le_one.trans (href i)⟩

end ScaledHypervolumeBounds

/-! ### Two-dimensional reference-point sensitivity witness -/

section SensitivityWitness

/-- Two-point 2D Pareto front `{(0, 1), (1, 0)}` in `[0, 1]^2` witnessing reference-point rank
reversal for `hypervolume`. -/
@[expose] noncomputable def hvSensitivityFrontA : Finset (Fin 2 → ℝ) :=
  let := Classical.decEq (Fin 2 → ℝ)
  {![0, 1], ![1, 0]}

/-- Definitional equality for `Multiobjective.hvSensitivityFrontA`. -/
theorem hvSensitivityFrontA_def :
    hvSensitivityFrontA = (let := Classical.decEq (Fin 2 → ℝ); {![0, 1], ![1, 0]}) := rfl

@[simp, grind =]
theorem mem_hvSensitivityFrontA_iff {y : Fin 2 → ℝ} :
    y ∈ hvSensitivityFrontA ↔ y = ![0, 1] ∨ y = ![1, 0] := by
  simp only [hvSensitivityFrontA_def, Finset.mem_insert, Finset.mem_singleton]

/-- Single-point 2D Pareto front `{(2/5, 2/5)}` in `[0, 1]^2` witnessing reference-point rank
reversal for `hypervolume`. -/
@[expose] noncomputable def hvSensitivityFrontB : Finset (Fin 2 → ℝ) :=
  {![(2 : ℝ) / 5, 2 / 5]}

/-- Definitional equality for `Multiobjective.hvSensitivityFrontB`. -/
theorem hvSensitivityFrontB_def : hvSensitivityFrontB = {![(2 : ℝ) / 5, 2 / 5]} := rfl

@[simp, grind =]
theorem mem_hvSensitivityFrontB_iff {y : Fin 2 → ℝ} :
    y ∈ hvSensitivityFrontB ↔ y = ![(2 : ℝ) / 5, 2 / 5] :=
  Finset.mem_singleton

/-- Every point of `hvSensitivityFrontA` lies in `[0, 1]^2`. -/
theorem hvSensitivityFrontA_subset_Icc :
    (hvSensitivityFrontA : Set (Fin 2 → ℝ)) ⊆ Set.Icc 0 1 := by
  intro y hy
  rcases mem_hvSensitivityFrontA_iff.mp hy with rfl | rfl <;>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- Every point of `hvSensitivityFrontB` lies in `[0, 1]^2`. -/
theorem hvSensitivityFrontB_subset_Icc :
    (hvSensitivityFrontB : Set (Fin 2 → ℝ)) ⊆ Set.Icc 0 1 := by
  intro y hy
  rw [Finset.mem_coe, mem_hvSensitivityFrontB_iff] at hy
  subst hy
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- `hvSensitivityFrontA` is internally Pareto efficient under the identity objective. -/
theorem paretoFinset_hvSensitivityFrontA :
    paretoFinset hvSensitivityFrontA id = hvSensitivityFrontA := by
  ext y
  simp only [mem_paretoFinset_iff, isEfficient_iff, Finset.mem_coe, mem_hvSensitivityFrontA_iff,
    id_eq]
  refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
  rintro z (rfl | rfl) hlt
  · rcases hy with rfl | rfl
    · exact lt_irrefl _ hlt
    · have hle := hlt.le 1
      norm_num at hle
  · rcases hy with rfl | rfl
    · have hle := hlt.le 0
      norm_num at hle
    · exact lt_irrefl _ hlt

/-- `hvSensitivityFrontB` is internally Pareto efficient under the identity objective. -/
theorem paretoFinset_hvSensitivityFrontB :
    paretoFinset hvSensitivityFrontB id = hvSensitivityFrontB := by
  rw [hvSensitivityFrontB_def, paretoFinset_singleton]

/-- Closed-form hypervolume `R ^ 2 - 1` of `hvSensitivityFrontA` at any diagonal reference point
`![R, R]` with `1 ≤ R`. -/
theorem hypervolume_hvSensitivityFrontA_diag {R : ℝ} (hR : 1 ≤ R) :
    hypervolume hvSensitivityFrontA ![R, R] = R ^ 2 - 1 := by
  classical
  have hA : hvSensitivityFrontA = insert ![(0 : ℝ), 1] {![1, 0]} := by
    ext y
    simp only [mem_hvSensitivityFrontA_iff, Finset.mem_insert, Finset.mem_singleton]
  have hsup : (![(0 : ℝ), 1] ⊔ ![1, 0]) = ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp
  have hle1 : ![(0 : ℝ), 1] ≤ ![R, R] := by
    intro i; fin_cases i <;> simp <;> linarith
  have hle2 : ![(1 : ℝ), 0] ≤ ![R, R] := by
    intro i; fin_cases i <;> simp <;> linarith
  have hle3 : ![(1 : ℝ), 1] ≤ ![R, R] := by
    intro i; fin_cases i <;> simp [hR]
  rw [hA, hypervolume_pair, hsup, hypervolume_singleton_of_le hle1,
    hypervolume_singleton_of_le hle2, hypervolume_singleton_of_le hle3]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed-form hypervolume `(R - 2 / 5) ^ 2` of `hvSensitivityFrontB` at any diagonal reference
point `![R, R]` with `2 / 5 ≤ R`. -/
theorem hypervolume_hvSensitivityFrontB_diag {R : ℝ} (hR : 2 / 5 ≤ R) :
    hypervolume hvSensitivityFrontB ![R, R] = (R - 2 / 5) ^ 2 := by
  have hle : ![(2 : ℝ) / 5, 2 / 5] ≤ ![R, R] := by
    intro i; fin_cases i <;> simp [hR]
  rw [hvSensitivityFrontB_def, hypervolume_singleton_of_le hle]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- At `![6 / 5, 6 / 5]`, `hvSensitivityFrontA` has hypervolume `11 / 25`. -/
theorem hypervolume_hvSensitivityFrontA_six_fifths :
    hypervolume hvSensitivityFrontA ![6 / 5, 6 / 5] = 11 / 25 := by
  rw [hypervolume_hvSensitivityFrontA_diag (by norm_num)]
  norm_num

/-- At `![6 / 5, 6 / 5]`, `hvSensitivityFrontB` has hypervolume `16 / 25`. -/
theorem hypervolume_hvSensitivityFrontB_six_fifths :
    hypervolume hvSensitivityFrontB ![6 / 5, 6 / 5] = 16 / 25 := by
  rw [hypervolume_hvSensitivityFrontB_diag (by norm_num)]
  norm_num

/-- At `![2, 2]`, `hvSensitivityFrontA` has hypervolume `3`. -/
theorem hypervolume_hvSensitivityFrontA_two :
    hypervolume hvSensitivityFrontA ![2, 2] = 3 := by
  rw [hypervolume_hvSensitivityFrontA_diag (by norm_num)]
  norm_num

/-- At `![2, 2]`, `hvSensitivityFrontB` has hypervolume `64 / 25`. -/
theorem hypervolume_hvSensitivityFrontB_two :
    hypervolume hvSensitivityFrontB ![2, 2] = 64 / 25 := by
  rw [hypervolume_hvSensitivityFrontB_diag (by norm_num)]
  norm_num

/-- Reference-point rank reversal on `[0, 1]^2`: there exist nonempty mutually Pareto-incomparable
Pareto fronts `A, B : Finset (Fin 2 → ℝ)` in `[0, 1]^2` and reference points `ref₁, ref₂` above
`[0, 1]^2` (`1 ≤ ref_k i`) such that `hypervolume A ref₁ < hypervolume B ref₁` while
`hypervolume B ref₂ < hypervolume A ref₂`. -/
theorem exists_paretoFronts_hypervolume_rank_reversal :
    ∃ A B : Finset (Fin 2 → ℝ),
      A.Nonempty ∧ B.Nonempty ∧
      (A : Set (Fin 2 → ℝ)) ⊆ Set.Icc 0 1 ∧
      (B : Set (Fin 2 → ℝ)) ⊆ Set.Icc 0 1 ∧
      paretoFinset A id = A ∧
      paretoFinset B id = B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a) ∧
      ∃ ref₁ ref₂ : Fin 2 → ℝ,
        (∀ i, 1 ≤ ref₁ i) ∧ (∀ i, 1 ≤ ref₂ i) ∧
        hypervolume A ref₁ < hypervolume B ref₁ ∧
        hypervolume B ref₂ < hypervolume A ref₂ := by
  refine ⟨hvSensitivityFrontA, hvSensitivityFrontB,
    ⟨![0, 1], mem_hvSensitivityFrontA_iff.mpr (Or.inl rfl)⟩,
    ⟨![2 / 5, 2 / 5], mem_hvSensitivityFrontB_iff.mpr rfl⟩,
    hvSensitivityFrontA_subset_Icc, hvSensitivityFrontB_subset_Icc,
    paretoFinset_hvSensitivityFrontA, paretoFinset_hvSensitivityFrontB, ?_,
    ![6 / 5, 6 / 5], ![2, 2], ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [mem_hvSensitivityFrontB_iff] at hb
    subst hb
    rcases mem_hvSensitivityFrontA_iff.mp ha with rfl | rfl
    · constructor
      · intro hle; have h1 := hle 1; norm_num at h1
      · intro hle; have h0 := hle 0; norm_num at h0
    · constructor
      · intro hle; have h0 := hle 0; norm_num at h0
      · intro hle; have h1 := hle 1; norm_num at h1
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [hypervolume_hvSensitivityFrontA_six_fifths, hypervolume_hvSensitivityFrontB_six_fifths]
    norm_num
  · rw [hypervolume_hvSensitivityFrontA_two, hypervolume_hvSensitivityFrontB_two]
    norm_num

end SensitivityWitness

end MinMaxScaling

end Multiobjective
