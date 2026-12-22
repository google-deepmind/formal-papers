module

public import PaperLib.Analysis.Normed.Daugavet.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Slices, Daugavet Property, Diameter-Two Properties, and Square Points

This module introduces the foundational geometry of slices, convex combinations of slices, the
Daugavet property (`PaperLib.NormedSpace.HasDaugavetProperty`, factored onto
`PaperLib.Daugavet.HasDaugavetProperty`) and perfect Daugavet property, the local, global, strong,
and diametral diameter-two properties (`HasLD2P`, `HasD2P`, `HasSD2P`, `HasADLD2P`) together with
their attaining variants (`HasALD2P`, `HasAD2P`, `HasASD2P`), and square points (`IsSquarePoint`) on
real seminormed spaces.

## Main definitions

* `PaperLib.NormedSpace.slice`, `PaperLib.NormedSpace.convexCombSlices`: slices and finite convex
  combinations of slices of the closed unit ball.
* `PaperLib.NormedSpace.HasDaugavetProperty`, `PaperLib.NormedSpace.HasPerfectDaugavetProperty`,
  `PaperLib.NormedSpace.HasLD2P`, `PaperLib.NormedSpace.HasD2P`, `PaperLib.NormedSpace.HasSD2P`,
  `PaperLib.NormedSpace.HasALD2P`, `PaperLib.NormedSpace.HasAD2P`,
  `PaperLib.NormedSpace.HasASD2P`, `PaperLib.NormedSpace.HasADLD2P`,
  `PaperLib.NormedSpace.IsSquarePoint`: Daugavet, diameter-two, attaining, and square-point
  predicates.

## Main results

* `PaperLib.NormedSpace.slice_def`, `PaperLib.NormedSpace.mem_slice_iff`,
  `PaperLib.NormedSpace.slice_subset_closedBall`, `PaperLib.NormedSpace.isBounded_slice`,
  `PaperLib.NormedSpace.diam_slice_le_two`, `PaperLib.NormedSpace.convex_slice`,
  `PaperLib.NormedSpace.slice_mono`, `PaperLib.NormedSpace.exists_mem_slice_norm_eq_one`,
  `PaperLib.NormedSpace.nonempty_slice`, `PaperLib.NormedSpace.exists_mem_slice_norm_gt`,
  `PaperLib.NormedSpace.isOpen_toWeakSpace_slice_preimage`:
  slices of the closed unit ball and their basic properties.
* `PaperLib.NormedSpace.convexCombSlices_def`, `PaperLib.NormedSpace.mem_convexCombSlices_iff`,
  `PaperLib.NormedSpace.convexCombSlices_subset_closedBall`,
  `PaperLib.NormedSpace.isBounded_convexCombSlices`,
  `PaperLib.NormedSpace.diam_convexCombSlices_le_two`,
  `PaperLib.NormedSpace.nonempty_convexCombSlices`,
  `PaperLib.NormedSpace.convex_convexCombSlices`, `PaperLib.NormedSpace.convexCombSlices_mono`:
  finite convex combinations of slices.
* `_def`/`_iff` APIs, `PaperLib.NormedSpace.hasDaugavetProperty_of_daugavet`,
  `PaperLib.NormedSpace.hasDaugavetProperty_iff_daugavet`,
  `PaperLib.NormedSpace.hasDaugavetProperty_iff_daugavet_of_nontrivial`,
  `PaperLib.NormedSpace.hasDaugavetProperty_iff_forall_lt`,
  `PaperLib.NormedSpace.hasLD2P_iff_forall_lt`, `PaperLib.NormedSpace.hasD2P_iff_forall_lt`,
  `PaperLib.NormedSpace.hasSD2P_iff_forall_lt`, `PaperLib.NormedSpace.hasSD2P_iff_common_alpha`,
  and `PaperLib.NormedSpace.hasASD2P_iff_common_alpha`.
* `PaperLib.NormedSpace.HasPerfectDaugavetProperty.hasDaugavetProperty`,
  `PaperLib.NormedSpace.HasPerfectDaugavetProperty.hasADLD2P`,
  `PaperLib.NormedSpace.HasADLD2P.hasALD2P`, `PaperLib.NormedSpace.HasALD2P.hasLD2P`,
  `PaperLib.NormedSpace.HasAD2P.hasD2P`, `PaperLib.NormedSpace.HasASD2P.hasSD2P`,
  `PaperLib.NormedSpace.HasD2P.hasLD2P`, `PaperLib.NormedSpace.HasAD2P.hasALD2P`: structural
  implications.
* `PaperLib.LinearIsometryEquiv.hasDaugavetProperty_iff`,
  `PaperLib.LinearIsometryEquiv.hasPerfectDaugavetProperty_iff`,
  `PaperLib.LinearIsometryEquiv.hasLD2P_iff`, `PaperLib.LinearIsometryEquiv.hasD2P_iff`,
  `PaperLib.LinearIsometryEquiv.hasSD2P_iff`, `PaperLib.LinearIsometryEquiv.hasALD2P_iff`,
  `PaperLib.LinearIsometryEquiv.hasAD2P_iff`, `PaperLib.LinearIsometryEquiv.hasASD2P_iff`,
  `PaperLib.LinearIsometryEquiv.hasADLD2P_iff`, `PaperLib.LinearIsometryEquiv.isSquarePoint_iff`:
  invariance under real linear isometric equivalences.
* `PaperLib.NormedSpace.not_hasLD2P_real`, `PaperLib.NormedSpace.not_hasDaugavetProperty_real`,
  `PaperLib.NormedSpace.not_hasSD2P_real`, `PaperLib.NormedSpace.not_hasASD2P_real`,
  `PaperLib.NormedSpace.not_isSquarePoint_real`, `PaperLib.NormedSpace.isSquarePoint_prod_real`,
  `PaperLib.NormedSpace.not_hasD2P_punit`, `PaperLib.NormedSpace.hasSD2P_punit`,
  `PaperLib.NormedSpace.hasASD2P_punit`:
  benchmark positive, negative, and subsingleton-separation witnesses.

## References

* T. A. Abrahamsen, V. Lima, and O. Nygaard, *Remarks on diameter 2 properties*,
  J. Convex Anal. **20** (2013), no. 2, 439–452, DOI `10.68381/jca20026`.
* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  DOI `10.1090/s0002-9947-99-02377-6`.
* R. Shvydkoy, *Geometric aspects of the Daugavet property*,
  J. Funct. Anal. **176** (2000), no. 2, 198–212, DOI `10.1006/jfan.2000.3626`.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  DOI `10.1007/978-1-4612-5200-9`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace PaperLib.NormedSpace

/-! ### Slices of the closed unit ball -/

section Slice

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **slice** of the closed unit ball of `E` determined by a continuous linear functional
`xStar : StrongDual ℝ E` and parameter `α : ℝ`:
`{ x : E | ‖x‖ ≤ 1 ∧ 1 - α < xStar x }`. -/
@[expose] def slice (xStar : StrongDual ℝ E) (α : ℝ) : Set E :=
  { x : E | ‖x‖ ≤ 1 ∧ 1 - α < xStar x }

/-- Definitional set-comprehension equality for `PaperLib.NormedSpace.slice`. -/
theorem slice_def (xStar : StrongDual ℝ E) (α : ℝ) :
    slice xStar α = { x : E | ‖x‖ ≤ 1 ∧ 1 - α < xStar x } := rfl

/-- Membership characterization of `PaperLib.NormedSpace.slice`. -/
@[simp, grind =]
theorem mem_slice_iff {xStar : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ slice xStar α ↔ ‖x‖ ≤ 1 ∧ 1 - α < xStar x := Iff.rfl

/-- Every slice is contained in the closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem slice_subset_closedBall (xStar : StrongDual ℝ E) (α : ℝ) :
    slice xStar α ⊆ Metric.closedBall (0 : E) 1 :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.1

/-- Every slice of the closed unit ball is bounded. -/
theorem isBounded_slice (xStar : StrongDual ℝ E) (α : ℝ) :
    Bornology.IsBounded (slice xStar α) :=
  (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset (slice_subset_closedBall xStar α)

/-- Every slice of the closed unit ball has diameter at most `2`. -/
theorem diam_slice_le_two (xStar : StrongDual ℝ E) (α : ℝ) :
    Metric.diam (slice xStar α) ≤ 2 := by
  simpa only [mul_one] using
    Metric.diam_le_of_subset_closedBall zero_le_one (slice_subset_closedBall xStar α)

/-- Every slice of the closed unit ball is convex. -/
theorem convex_slice (xStar : StrongDual ℝ E) (α : ℝ) : Convex ℝ (slice xStar α) := by
  have heq : slice xStar α = Metric.closedBall (0 : E) 1 ∩ xStar ⁻¹' Set.Ioi (1 - α) := by
    ext x
    simp [mem_slice_iff]
  rw [heq]
  exact (convex_closedBall (0 : E) 1).inter ((convex_Ioi (1 - α)).linear_preimage xStar.toLinearMap)

/-- Monotonicity of slices in the threshold parameter `α`. -/
theorem slice_mono (xStar : StrongDual ℝ E) {α β : ℝ} (h : α ≤ β) :
    slice xStar α ⊆ slice xStar β :=
  fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩

/-- Every slice determined by a norm-one functional and `0 < α` contains a vector of norm `1`. -/
theorem exists_mem_slice_norm_eq_one {xStar : StrongDual ℝ E}
    (hx : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : ℝ} (hα : 0 < α) :
    ∃ x ∈ slice xStar α, ‖x‖ = 1 := by
  have hx_norm : ‖xStar‖ = 1 := by simpa using hx
  set r : ℝ := max 0 (1 - α / 2)
  have hr₀ : 0 ≤ r := le_max_left 0 _
  have hr₁ : r < ‖xStar‖ := hx_norm ▸ max_lt zero_lt_one (by linarith)
  obtain ⟨z, hz⟩ := xStar.exists_mul_lt_of_lt_opNorm hr₀ hr₁
  have hz_pos : 0 < ‖z‖ := by
    by_contra hle
    have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
    have hxz : ‖xStar z‖ ≤ 0 := by simpa [hz0] using xStar.le_opNorm z
    linarith [mul_nonneg hr₀ (norm_nonneg z)]
  obtain ⟨v, hv_norm, hv_val⟩ : ∃ v : E, ‖v‖ = ‖z‖ ∧ r * ‖v‖ < xStar v := by
    rcases le_total 0 (xStar z) with hpos | hneg
    · exact ⟨z, rfl, by simpa only [Real.norm_of_nonneg hpos] using hz⟩
    · refine ⟨-z, norm_neg z, ?_⟩
      rw [norm_neg, map_neg]
      have habs : ‖xStar z‖ = -xStar z := by rw [Real.norm_eq_abs, abs_of_nonpos hneg]
      linarith
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hz_pos
  have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  refine ⟨‖v‖⁻¹ • v, ⟨hv1.le, ?_⟩, hv1⟩
  rw [map_smul, smul_eq_mul]
  have hgt : r < ‖v‖⁻¹ * xStar v := by rw [lt_inv_mul_iff₀ hv_pos, mul_comm]; exact hv_val
  linarith [le_max_right (0 : ℝ) (1 - α / 2)]

/-- Every slice determined by a norm-one functional and `0 < α` is nonempty. -/
theorem nonempty_slice {xStar : StrongDual ℝ E}
    (hx : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : ℝ} (hα : 0 < α) :
    (slice xStar α).Nonempty :=
  let ⟨x, hx', _⟩ := exists_mem_slice_norm_eq_one hx hα; ⟨x, hx'⟩

/-- Every slice determined by a norm-one functional and `0 < α` contains elements of norm
arbitrarily close to `1`. -/
theorem exists_mem_slice_norm_gt {xStar : StrongDual ℝ E}
    (hx : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ x ∈ slice xStar α, 1 - δ < ‖x‖ :=
  let ⟨x, hx', hnorm⟩ := exists_mem_slice_norm_eq_one hx hα; ⟨x, hx', by linarith⟩

/-- Every slice of the closed unit ball is relatively weakly open in `Metric.closedBall (0 : E) 1`,
meaning it equals `(toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall 0 1` for an open set `U` in
`WeakSpace ℝ E`. -/
theorem isOpen_toWeakSpace_slice_preimage (xStar : StrongDual ℝ E) (α : ℝ) :
    ∃ U : Set (WeakSpace ℝ E),
      IsOpen U ∧ slice xStar α = (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1 := by
  refine ⟨{ u : WeakSpace ℝ E | 1 - α < xStar ((toWeakSpace ℝ E).symm u) }, ?_, ?_⟩
  · exact isOpen_lt continuous_const
      (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) xStar)
  · ext x
    simp only [mem_slice_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      LinearEquiv.symm_apply_apply, mem_closedBall_zero_iff]
    exact and_comm

end Slice

/-! ### Convex combinations of slices -/

section ConvexCombSlices

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **convex combination of slices** with weights `w : Fin n → ℝ`, functionals
`f : Fin n → StrongDual ℝ E`, and parameters `α : Fin n → ℝ`. -/
@[expose] def convexCombSlices (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    (α : Fin n → ℝ) : Set E :=
  { x : E | ∃ y : Fin n → E, (∀ i, y i ∈ slice (f i) (α i)) ∧ x = ∑ i, w i • y i }

/-- Definitional set-comprehension equality for `PaperLib.NormedSpace.convexCombSlices`. -/
theorem convexCombSlices_def (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    (α : Fin n → ℝ) :
    convexCombSlices n w f α =
      { x : E | ∃ y : Fin n → E, (∀ i, y i ∈ slice (f i) (α i)) ∧ x = ∑ i, w i • y i } := rfl

/-- Membership characterization of `PaperLib.NormedSpace.convexCombSlices`. -/
@[grind =]
theorem mem_convexCombSlices_iff {n : ℕ} {w : Fin n → ℝ} {f : Fin n → StrongDual ℝ E}
    {α : Fin n → ℝ} {x : E} :
    x ∈ convexCombSlices n w f α ↔
      ∃ y : Fin n → E, (∀ i, y i ∈ slice (f i) (α i)) ∧ x = ∑ i, w i • y i := Iff.rfl

/-- A convex combination of slices with nonnegative weights summing to `1` is contained in the
closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem convexCombSlices_subset_closedBall {n : ℕ} {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (f : Fin n → StrongDual ℝ E) (α : Fin n → ℝ) :
    convexCombSlices n w f α ⊆ Metric.closedBall (0 : E) 1 := by
  rintro x ⟨y, hy, rfl⟩
  rw [mem_closedBall_zero_iff]
  calc
    ‖∑ i, w i • y i‖ ≤ ∑ i, ‖w i • y i‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖y i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i).1 (hw₀ i)
    _ = 1 := by simp [hw₁]

/-- Any `convexCombSlices n w f α` is bounded. -/
theorem isBounded_convexCombSlices (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    (α : Fin n → ℝ) : Bornology.IsBounded (convexCombSlices n w f α) := by
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ∑ i, ‖w i‖)).subset ?_
  rintro x ⟨y, hy, rfl⟩
  rw [mem_closedBall_zero_iff]
  calc
    ‖∑ i, w i • y i‖ ≤ ∑ i, ‖w i • y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖w i‖ * ‖y i‖ := by simp only [norm_smul]
    _ ≤ ∑ i, ‖w i‖ * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i).1 (norm_nonneg _)
    _ = ∑ i, ‖w i‖ := by simp only [mul_one]

/-- A convex combination of slices with nonnegative weights summing to `1` has diameter at most
`2`. -/
theorem diam_convexCombSlices_le_two {n : ℕ} {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (f : Fin n → StrongDual ℝ E) (α : Fin n → ℝ) :
    Metric.diam (convexCombSlices n w f α) ≤ 2 := by
  simpa only [mul_one] using
    Metric.diam_le_of_subset_closedBall zero_le_one
      (convexCombSlices_subset_closedBall hw₀ hw₁ f α)

/-- A convex combination of slices with norm-one functionals and positive parameters is nonempty. -/
theorem nonempty_convexCombSlices {n : ℕ} (w : Fin n → ℝ) {f : Fin n → StrongDual ℝ E}
    (hf : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    (convexCombSlices n w f α).Nonempty := by
  have hy : ∀ i : Fin n, ∃ y, y ∈ slice (f i) (α i) := fun i ↦ nonempty_slice (hf i) (hα i)
  choose y hy using hy
  exact ⟨∑ i, w i • y i, y, hy, rfl⟩

/-- Every `convexCombSlices n w f α` is convex. -/
theorem convex_convexCombSlices (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    (α : Fin n → ℝ) : Convex ℝ (convexCombSlices n w f α) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a • y₁ i + b • y₂ i,
    fun i ↦ convex_slice (f i) (α i) (hy₁ i) (hy₂ i) ha hb hab, ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_add, smul_comm a, smul_comm b]

/-- Monotonicity of `convexCombSlices` in the parameter family `α`. -/
theorem convexCombSlices_mono (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    {α β : Fin n → ℝ} (h : ∀ i, α i ≤ β i) :
    convexCombSlices n w f α ⊆ convexCombSlices n w f β := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, fun i ↦ slice_mono (f i) (h i) (hy i), rfl⟩

end ConvexCombSlices

/-! ### Daugavet, diameter-two, attaining, and square-point predicates -/

section Properties

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` has the **Daugavet property** if whenever
`‖ContinuousLinearMap.id ℝ E‖ = 1`, `E` satisfies the canonical Daugavet property
`PaperLib.Daugavet.HasDaugavetProperty ℝ E` (equivalently, every `x ∈ Metric.sphere (0 : E) 1`
and every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`) admit `y ∈ slice xStar α` with
`2 - ε ≤ ‖x - y‖`). -/
@[expose] def HasDaugavetProperty : Prop :=
  ‖ContinuousLinearMap.id ℝ E‖ = 1 → PaperLib.Daugavet.HasDaugavetProperty ℝ E

/-- A real seminormed space `E` has the **perfect Daugavet property** if for every `x` on the unit
sphere and every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`), there exists `y ∈ slice xStar α`
attaining distance `‖x - y‖ = 2`. -/
@[expose] def HasPerfectDaugavetProperty : Prop :=
  ∀ x ∈ Metric.sphere (0 : E) 1,
    ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
      ∀ α : ℝ, 0 < α → ∃ y ∈ slice xStar α, ‖x - y‖ = 2

/-- A real seminormed space `E` has the **local diameter two property** (`LD2P`) if every slice
`slice xStar α` (`‖xStar‖ = 1`, `0 < α`) has diameter `2`. -/
@[expose] def HasLD2P : Prop :=
  ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
    ∀ α : ℝ, 0 < α → Metric.diam (slice xStar α) = 2

/-- A real seminormed space `E` has the **diameter two property** (`D2P`) if every nonempty
relatively weakly open subset of the closed unit ball has diameter `2`. -/
@[expose] def HasD2P : Prop :=
  ∀ U : Set (WeakSpace ℝ E), IsOpen U →
    ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
      Metric.diam ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) = 2

/-- A real seminormed space `E` has the **strong diameter two property** (`SD2P`) if every convex
combination of slices with positive weights summing to `1`, norm-one functionals, and positive
parameters has diameter `2`. -/
@[expose] def HasSD2P : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
    (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    (α : Fin n → ℝ) (_ : ∀ i, 0 < α i), Metric.diam (convexCombSlices n w f α) = 2

/-- A real seminormed space `E` has the **attaining local diameter two property** (`ALD2P`) if
every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`) contains two points at distance `2`. -/
@[expose] def HasALD2P : Prop :=
  ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
    ∀ α : ℝ, 0 < α → ∃ x ∈ slice xStar α, ∃ y ∈ slice xStar α, ‖x - y‖ = 2

/-- A real seminormed space `E` has the **attaining diameter two property** (`AD2P`) if every
nonempty relatively weakly open subset of the closed unit ball contains two points at distance `2`.
-/
@[expose] def HasAD2P : Prop :=
  ∀ U : Set (WeakSpace ℝ E), IsOpen U →
    ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
      ∃ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1,
        ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, ‖x - y‖ = 2

/-- A real seminormed space `E` has the **attaining strong diameter two property** (`ASD2P`) if
every convex combination of slices with positive weights summing to `1`, norm-one functionals, and
positive parameters contains two points at distance `2`. -/
@[expose] def HasASD2P : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
    (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    (α : Fin n → ℝ) (_ : ∀ i, 0 < α i),
      ∃ x ∈ convexCombSlices n w f α, ∃ y ∈ convexCombSlices n w f α, ‖x - y‖ = 2

/-- A real seminormed space `E` has the **attaining diametral local diameter two property**
(`ADLD2P`) if for every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`) and every unit vector
`x ∈ slice xStar α ∩ Metric.sphere 0 1`, there exists `y ∈ slice xStar α` with `‖x - y‖ = 2`. -/
@[expose] def HasADLD2P : Prop :=
  ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
    ∀ α : ℝ, 0 < α →
      ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1, ∃ y ∈ slice xStar α, ‖x - y‖ = 2

end Properties

section SquarePoint

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A vector `x` in a seminormed group is a **square point** if `‖x‖ = 1` and there exists `y`
with `‖y‖ = 1`, `‖x + y‖ = 1`, and `‖x - y‖ = 1`. -/
@[expose] def IsSquarePoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 1 ∧ ‖x - y‖ = 1

/-- Definitional equality for `PaperLib.NormedSpace.IsSquarePoint`. -/
theorem isSquarePoint_def (x : E) :
    IsSquarePoint x = (‖x‖ = 1 ∧ ∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 1 ∧ ‖x - y‖ = 1) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsSquarePoint`. -/
@[grind =]
theorem isSquarePoint_iff {x : E} :
    IsSquarePoint x ↔ ‖x‖ = 1 ∧ ∃ y : E, ‖y‖ = 1 ∧ ‖x + y‖ = 1 ∧ ‖x - y‖ = 1 := Iff.rfl

private lemma diam_eq_two_iff_forall_lt {s : Set E} (hs : s ⊆ Metric.closedBall (0 : E) 1) :
    Metric.diam s = 2 ↔ ∀ ε : ℝ, 0 < ε → ∃ x ∈ s, ∃ y ∈ s, 2 - ε < ‖x - y‖ := by
  have hbdd : Bornology.IsBounded s :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset hs
  have hle : Metric.diam s ≤ 2 := by
    simpa only [mul_one] using Metric.diam_le_of_subset_closedBall zero_le_one hs
  constructor
  · intro hdiam ε hε
    by_contra hnot; push Not at hnot
    have hne : s.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.diam_empty] at hdiam; norm_num at hdiam
    have hdiam_le : Metric.diam s ≤ 2 - ε :=
      Metric.diam_le_of_forall_dist_le_of_nonempty hne fun x hx y hy ↦ by
        rw [dist_eq_norm]; exact hnot x hx y hy
    linarith
  · intro hlt
    refine le_antisymm hle ?_
    by_contra hdiam_lt; push Not at hdiam_lt
    obtain ⟨x, hx, y, hy, hdist⟩ := hlt (2 - Metric.diam s) (sub_pos.mpr hdiam_lt)
    have hdist_le : ‖x - y‖ ≤ Metric.diam s :=
      dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hbdd hx hy
    linarith

private lemma diam_eq_two_of_subset_closedBall_of_exists_norm_sub_eq_two {s : Set E}
    (hs : s ⊆ Metric.closedBall (0 : E) 1) (hex : ∃ x ∈ s, ∃ y ∈ s, ‖x - y‖ = 2) :
    Metric.diam s = 2 := by
  obtain ⟨x, hx, y, hy, hdist⟩ := hex
  have hle : Metric.diam s ≤ 2 := by
    simpa only [mul_one] using Metric.diam_le_of_subset_closedBall zero_le_one hs
  have hge : 2 ≤ Metric.diam s := hdist ▸ dist_eq_norm x y ▸
    Metric.dist_le_diam_of_mem ((Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset hs)
      hx hy
  exact le_antisymm hle hge

end SquarePoint

section PropertyAPI

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every real seminormed space with `PaperLib.Daugavet.HasDaugavetProperty` satisfies
`PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_of_daugavet [h : PaperLib.Daugavet.HasDaugavetProperty ℝ E] :
    HasDaugavetProperty E :=
  fun _ ↦ h

/-- On a real seminormed space with unit-norm identity, `PaperLib.NormedSpace.HasDaugavetProperty`
is equivalent to `PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_iff_daugavet (hId : ‖ContinuousLinearMap.id ℝ E‖ = 1) :
    HasDaugavetProperty E ↔ PaperLib.Daugavet.HasDaugavetProperty ℝ E :=
  ⟨fun h ↦ h hId, fun h _ ↦ h⟩

/-- On a nontrivial real normed space, `PaperLib.NormedSpace.HasDaugavetProperty` is equivalent to
`PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_iff_daugavet_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    HasDaugavetProperty E ↔ PaperLib.Daugavet.HasDaugavetProperty ℝ E :=
  hasDaugavetProperty_iff_daugavet ContinuousLinearMap.norm_id

/-- Unfolding characterization of `PaperLib.NormedSpace.HasDaugavetProperty`. -/
@[grind =]
theorem hasDaugavetProperty_iff :
    HasDaugavetProperty E ↔
      ∀ x ∈ Metric.sphere (0 : E) 1,
        ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
          ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε ≤ ‖x - y‖ := by
  by_cases hId : ‖ContinuousLinearMap.id ℝ E‖ = 1
  · rw [hasDaugavetProperty_iff_daugavet hId,
      PaperLib.Daugavet.hasDaugavetProperty_iff_norm_id_and_forall_slice]
    refine ⟨fun ⟨_, h⟩ x hx xStar hxStar α hα ε hε ↦ ?_,
      fun h ↦ ⟨hId, fun x hx xStar hxStar α hα ε hε ↦ ?_⟩⟩
    · obtain ⟨y, hy_le, hy_re, hy_dist⟩ := h x hx xStar hxStar α hα ε hε
      exact ⟨y, mem_slice_iff.mpr ⟨hy_le, hy_re⟩, hy_dist⟩
    · obtain ⟨y, hy_slice, hy_dist⟩ := h x hx xStar hxStar α hα ε hε
      obtain ⟨hy_le, hy_re⟩ := mem_slice_iff.mp hy_slice
      exact ⟨y, hy_le, hy_re, hy_dist⟩
  · have hvac : ∀ x : E, x ∉ Metric.sphere (0 : E) 1 := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right,
        PaperLib.Daugavet.norm_eq_zero_of_norm_id_ne_one hId x] at hx
      norm_num at hx
    constructor
    · intro _ x hx
      exact absurd hx (hvac x)
    · intro _ hId'
      exact absurd hId' hId

/-- Definitional equality for `PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_def :
    HasDaugavetProperty E =
      (∀ x ∈ Metric.sphere (0 : E) 1,
        ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
          ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε ≤ ‖x - y‖) :=
  propext hasDaugavetProperty_iff

/-- Definitional equality for `PaperLib.NormedSpace.HasPerfectDaugavetProperty`. -/
theorem hasPerfectDaugavetProperty_def :
    HasPerfectDaugavetProperty E =
      (∀ x ∈ Metric.sphere (0 : E) 1,
        ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
          ∀ α : ℝ, 0 < α → ∃ y ∈ slice xStar α, ‖x - y‖ = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasPerfectDaugavetProperty`. -/
@[grind =]
theorem hasPerfectDaugavetProperty_iff :
    HasPerfectDaugavetProperty E ↔
      ∀ x ∈ Metric.sphere (0 : E) 1,
        ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
          ∀ α : ℝ, 0 < α → ∃ y ∈ slice xStar α, ‖x - y‖ = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasLD2P`. -/
theorem hasLD2P_def :
    HasLD2P E =
      (∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → Metric.diam (slice xStar α) = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasLD2P`. -/
@[grind =]
theorem hasLD2P_iff :
    HasLD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → Metric.diam (slice xStar α) = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasD2P`. -/
theorem hasD2P_def :
    HasD2P E =
      (∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
          Metric.diam ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasD2P`. -/
@[grind =]
theorem hasD2P_iff :
    HasD2P E ↔
      ∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
          Metric.diam ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasSD2P`. -/
theorem hasSD2P_def :
    HasSD2P E =
      (∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i), Metric.diam (convexCombSlices n w f α) = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasSD2P`. -/
@[grind =]
theorem hasSD2P_iff :
    HasSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i), Metric.diam (convexCombSlices n w f α) = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasALD2P`. -/
theorem hasALD2P_def :
    HasALD2P E =
      (∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∃ x ∈ slice xStar α, ∃ y ∈ slice xStar α, ‖x - y‖ = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasALD2P`. -/
@[grind =]
theorem hasALD2P_iff :
    HasALD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∃ x ∈ slice xStar α, ∃ y ∈ slice xStar α, ‖x - y‖ = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasAD2P`. -/
theorem hasAD2P_def :
    HasAD2P E =
      (∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
          ∃ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1,
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, ‖x - y‖ = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasAD2P`. -/
@[grind =]
theorem hasAD2P_iff :
    HasAD2P E ↔
      ∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
          ∃ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1,
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, ‖x - y‖ = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasASD2P`. -/
theorem hasASD2P_def :
    HasASD2P E =
      (∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i),
          ∃ x ∈ convexCombSlices n w f α, ∃ y ∈ convexCombSlices n w f α, ‖x - y‖ = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasASD2P`. -/
@[grind =]
theorem hasASD2P_iff :
    HasASD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i),
          ∃ x ∈ convexCombSlices n w f α, ∃ y ∈ convexCombSlices n w f α, ‖x - y‖ = 2 := Iff.rfl

/-- Definitional equality for `PaperLib.NormedSpace.HasADLD2P`. -/
theorem hasADLD2P_def :
    HasADLD2P E =
      (∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α →
          ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1, ∃ y ∈ slice xStar α, ‖x - y‖ = 2) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasADLD2P`. -/
@[grind =]
theorem hasADLD2P_iff :
    HasADLD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α →
          ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1,
            ∃ y ∈ slice xStar α, ‖x - y‖ = 2 := Iff.rfl

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_iff_forall_lt :
    HasDaugavetProperty E ↔
      ∀ x ∈ Metric.sphere (0 : E) 1,
        ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
          ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε < ‖x - y‖ := by
  rw [hasDaugavetProperty_iff]
  constructor
  · intro h x hx xStar hxStar α hα ε hε
    obtain ⟨y, hy, hdist⟩ := h x hx xStar hxStar α hα (ε / 2) (half_pos hε)
    exact ⟨y, hy, by linarith⟩
  · intro h x hx xStar hxStar α hα ε hε
    obtain ⟨y, hy, hdist⟩ := h x hx xStar hxStar α hα ε hε
    exact ⟨y, hy, hdist.le⟩

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasLD2P`. -/
theorem hasLD2P_iff_forall_lt :
    HasLD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
          ∃ x ∈ slice xStar α, ∃ y ∈ slice xStar α, 2 - ε < ‖x - y‖ := by
  rw [hasLD2P_iff]
  refine forall_congr' fun xStar ↦ forall_congr' fun _ ↦ forall_congr' fun α ↦
    forall_congr' fun _ ↦ diam_eq_two_iff_forall_lt (slice_subset_closedBall xStar α)

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasD2P`. -/
theorem hasD2P_iff_forall_lt :
    HasD2P E ↔
      ∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
        ∀ ε : ℝ, 0 < ε →
          ∃ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1,
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε < ‖x - y‖ := by
  rw [hasD2P_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    diam_eq_two_iff_forall_lt Set.inter_subset_right

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasSD2P`. -/
theorem hasSD2P_iff_forall_lt :
    HasSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (ε : ℝ), 0 < ε →
          ∃ x ∈ convexCombSlices n w f α, ∃ y ∈ convexCombSlices n w f α, 2 - ε < ‖x - y‖ := by
  rw [hasSD2P_iff]
  exact forall_congr' fun n ↦ forall_congr' fun _ ↦ forall_congr' fun w ↦
    forall_congr' fun hw ↦ forall_congr' fun hw1 ↦ forall_congr' fun f ↦
    forall_congr' fun _ ↦ forall_congr' fun α ↦ forall_congr' fun _ ↦
      diam_eq_two_iff_forall_lt (convexCombSlices_subset_closedBall (fun i ↦ (hw i).le) hw1 f α)

private lemma exists_common_alpha_subset {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (f : Fin n → StrongDual ℝ E) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ convexCombSlices n w f (fun _ ↦ α₀) ⊆ convexCombSlices n w f α := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let ⟨i⟩ := Fin.pos_iff_nonempty.mp hn; ⟨i, Finset.mem_univ i⟩
  exact ⟨Finset.univ.inf' hne α, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hα i,
    convexCombSlices_mono n w f fun i ↦ Finset.inf'_le α (Finset.mem_univ i)⟩

/-- `PaperLib.NormedSpace.HasSD2P` is equivalent to its restriction where all slices share a
common parameter `α > 0`. -/
theorem hasSD2P_iff_common_alpha :
    HasSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : ℝ), 0 < α → Metric.diam (convexCombSlices n w f (fun _ ↦ α)) = 2 := by
  rw [hasSD2P_iff]
  refine ⟨fun h n hn w hw hw1 f hf α hα ↦ h n hn w hw hw1 f hf (fun _ ↦ α) fun _ ↦ hα, ?_⟩
  intro h n hn w hw hw1 f hf α hα
  obtain ⟨α₀, hα₀, hmono⟩ := exists_common_alpha_subset hn w f hα
  refine le_antisymm (diam_convexCombSlices_le_two (fun i ↦ (hw i).le) hw1 f α) ?_
  rw [← h n hn w hw hw1 f hf α₀ hα₀]
  exact Metric.diam_mono hmono (isBounded_convexCombSlices n w f α)

/-- `PaperLib.NormedSpace.HasASD2P` is equivalent to its restriction where all slices share a
common parameter `α > 0`. -/
theorem hasASD2P_iff_common_alpha :
    HasASD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : ℝ), 0 < α →
          ∃ x ∈ convexCombSlices n w f (fun _ ↦ α),
            ∃ y ∈ convexCombSlices n w f (fun _ ↦ α), ‖x - y‖ = 2 := by
  rw [hasASD2P_iff]
  refine ⟨fun h n hn w hw hw1 f hf α hα ↦ h n hn w hw hw1 f hf (fun _ ↦ α) fun _ ↦ hα, ?_⟩
  intro h n hn w hw hw1 f hf α hα
  obtain ⟨α₀, hα₀, hmono⟩ := exists_common_alpha_subset hn w f hα
  obtain ⟨x, hx, y, hy, hdist⟩ := h n hn w hw hw1 f hf α₀ hα₀
  exact ⟨x, hmono hx, y, hmono hy, hdist⟩

end PropertyAPI

/-! ### Implications among diameter-two and Daugavet properties -/

section Implications

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perfect Daugavet property implies the Daugavet property. -/
theorem HasPerfectDaugavetProperty.hasDaugavetProperty (h : HasPerfectDaugavetProperty E) :
    HasDaugavetProperty E := by
  rw [hasDaugavetProperty_iff]
  intro x hx xStar hxStar α hα _ _
  obtain ⟨y, hy, hdist⟩ := h x hx xStar hxStar α hα
  exact ⟨y, hy, by linarith⟩

/-- The perfect Daugavet property implies the attaining diametral local diameter two property. -/
theorem HasPerfectDaugavetProperty.hasADLD2P (h : HasPerfectDaugavetProperty E) :
    HasADLD2P E :=
  fun xStar hxStar α hα x hx ↦ h x hx.2 xStar hxStar α hα

/-- The attaining diametral local diameter two property implies the attaining local diameter two
property. -/
theorem HasADLD2P.hasALD2P (h : HasADLD2P E) : HasALD2P E := by
  intro xStar hxStar α hα
  obtain ⟨x, hx_slice, hx_norm⟩ := exists_mem_slice_norm_eq_one hxStar hα
  obtain ⟨y, hy, hdist⟩ := h xStar hxStar α hα x ⟨hx_slice, mem_sphere_zero_iff_norm.mpr hx_norm⟩
  exact ⟨x, hx_slice, y, hy, hdist⟩

/-- The attaining local diameter two property implies the local diameter two property. -/
theorem HasALD2P.hasLD2P (h : HasALD2P E) : HasLD2P E :=
  fun xStar hxStar α hα ↦ diam_eq_two_of_subset_closedBall_of_exists_norm_sub_eq_two
    (slice_subset_closedBall xStar α) (h xStar hxStar α hα)

/-- The attaining diameter two property implies the diameter two property. -/
theorem HasAD2P.hasD2P (h : HasAD2P E) : HasD2P E :=
  fun U hU hne ↦ diam_eq_two_of_subset_closedBall_of_exists_norm_sub_eq_two
    Set.inter_subset_right (h U hU hne)

/-- The attaining strong diameter two property implies the strong diameter two property. -/
theorem HasASD2P.hasSD2P (h : HasASD2P E) : HasSD2P E :=
  fun n hn w hw hw1 f hf α hα ↦ diam_eq_two_of_subset_closedBall_of_exists_norm_sub_eq_two
    (convexCombSlices_subset_closedBall (fun i ↦ (hw i).le) hw1 f α)
    (h n hn w hw hw1 f hf α hα)

/-- The diameter two property implies the local diameter two property. -/
theorem HasD2P.hasLD2P (h : HasD2P E) : HasLD2P E := by
  intro xStar hxStar α hα
  obtain ⟨U, hU, hslice⟩ := isOpen_toWeakSpace_slice_preimage xStar α
  rw [hslice]; exact h U hU (hslice ▸ nonempty_slice hxStar hα)

/-- The attaining diameter two property implies the attaining local diameter two property. -/
theorem HasAD2P.hasALD2P (h : HasAD2P E) : HasALD2P E := by
  intro xStar hxStar α hα
  obtain ⟨U, hU, hslice⟩ := isOpen_toWeakSpace_slice_preimage xStar α
  simpa only [← hslice] using h U hU (hslice ▸ nonempty_slice hxStar hα)

end Implications

/-! ### Invariance under real linear isometric equivalences -/

section LinearIsometryTransfer

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma opNorm_comp_linearIsometryEquiv_seminorm (yStar : StrongDual ℝ F)
    (e : E ≃ₗᵢ[ℝ] F) : ‖yStar.comp (e : E →L[ℝ] F)‖ = ‖yStar‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg yStar) fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        e.norm_map] using yStar.le_opNorm (e x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        e.apply_symm_apply, e.symm.norm_map] using
        (yStar.comp (e : E →L[ℝ] F)).le_opNorm (e.symm y))

private lemma comp_linearIsometryEquiv_mem_sphere_iff {yStar : StrongDual ℝ F}
    (e : E ≃ₗᵢ[ℝ] F) :
    yStar.comp (e : E →L[ℝ] F) ∈ Metric.sphere (0 : StrongDual ℝ E) 1 ↔
      yStar ∈ Metric.sphere (0 : StrongDual ℝ F) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right, opNorm_comp_linearIsometryEquiv_seminorm]

private lemma image_slice_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (yStar : StrongDual ℝ F)
    (α : ℝ) : e '' slice (yStar.comp (e : E →L[ℝ] F)) α = slice yStar α := by
  ext y; rw [e.image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_slice_iff, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', e.apply_symm_apply, e.symm.norm_map]

private lemma image_convexCombSlices_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (n : ℕ)
    (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ F) (α : Fin n → ℝ) :
    e '' convexCombSlices n w (fun i ↦ (f i).comp (e : E →L[ℝ] F)) α =
      convexCombSlices n w f α := by
  ext y; constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨fun i ↦ e (z i), fun i ↦ image_slice_linearIsometryEquiv e (f i) (α i) ▸
      Set.mem_image_of_mem e (hz i), by simp only [map_sum, map_smul]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨∑ i, w i • e.symm (z i), ⟨fun i ↦ e.symm (z i), fun i ↦ ?_, rfl⟩,
      by simp only [map_sum, map_smul, e.apply_symm_apply]⟩
    simpa only [mem_slice_iff, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_coe'', e.apply_symm_apply, e.symm.norm_map] using hz i

private lemma weakSpace_map_toWeakSpace (f : E →L[ℝ] F) (x : E) :
    WeakSpace.map f (toWeakSpace ℝ E x) = toWeakSpace ℝ F (f x) := rfl

private lemma exists_isOpen_image_weakSpace_preimage_inter_closedBall (e : E ≃ₗᵢ[ℝ] F)
    {U : Set (WeakSpace ℝ F)} (hU : IsOpen U)
    (hne : ((toWeakSpace ℝ F) ⁻¹' U ∩ Metric.closedBall (0 : F) 1).Nonempty) :
    ∃ V : Set (WeakSpace ℝ E), IsOpen V ∧
      ((toWeakSpace ℝ E) ⁻¹' V ∩ Metric.closedBall (0 : E) 1).Nonempty ∧
      e '' ((toWeakSpace ℝ E) ⁻¹' V ∩ Metric.closedBall (0 : E) 1) =
        (toWeakSpace ℝ F) ⁻¹' U ∩ Metric.closedBall (0 : F) 1 := by
  let V : Set (WeakSpace ℝ E) := WeakSpace.map (e : E →L[ℝ] F) ⁻¹' U
  have himg : e '' ((toWeakSpace ℝ E) ⁻¹' V ∩ Metric.closedBall (0 : E) 1) =
      (toWeakSpace ℝ F) ⁻¹' U ∩ Metric.closedBall (0 : F) 1 := by
    ext y; rw [e.image_eq_preimage_symm]
    simp only [V, Set.mem_preimage, Set.mem_inter_iff, mem_closedBall_zero_iff,
      weakSpace_map_toWeakSpace, LinearIsometryEquiv.coe_coe'', e.apply_symm_apply,
      e.symm.norm_map]
  obtain ⟨y, hy⟩ := hne; rw [← himg] at hy; obtain ⟨x, hx, _⟩ := hy
  exact ⟨V, hU.preimage (WeakSpace.map (e : E →L[ℝ] F)).continuous, ⟨x, hx⟩, himg⟩

private lemma HasPerfectDaugavetProperty.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (h : HasPerfectDaugavetProperty E) : HasPerfectDaugavetProperty F := by
  intro y hy yStar hyStar α hα
  obtain ⟨x, hx, hdist⟩ := h (e.symm y) (by simpa [e.symm.norm_map] using hy)
    (yStar.comp (e : E →L[ℝ] F)) ((comp_linearIsometryEquiv_mem_sphere_iff e).mpr hyStar) α hα
  refine ⟨e x, image_slice_linearIsometryEquiv e yStar α ▸ Set.mem_image_of_mem e hx, ?_⟩
  rwa [← e.norm_map (e.symm y - x), map_sub, e.apply_symm_apply] at hdist

private lemma HasLD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasLD2P E) : HasLD2P F := by
  intro yStar hyStar α hα
  rw [← image_slice_linearIsometryEquiv e yStar α, e.diam_image]
  exact h (yStar.comp (e : E →L[ℝ] F)) ((comp_linearIsometryEquiv_mem_sphere_iff e).mpr hyStar) α hα

private lemma HasD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasD2P E) : HasD2P F := by
  intro U hU hne
  obtain ⟨V, hV, hneV, himg⟩ := exists_isOpen_image_weakSpace_preimage_inter_closedBall e hU hne
  rw [← himg, e.diam_image]; exact h V hV hneV

private lemma HasSD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasSD2P E) : HasSD2P F := by
  intro n hn w hw hw1 f hf α hα
  rw [← image_convexCombSlices_linearIsometryEquiv e n w f α, e.diam_image]
  exact h n hn w hw hw1 (fun i ↦ (f i).comp (e : E →L[ℝ] F))
    (fun i ↦ (comp_linearIsometryEquiv_mem_sphere_iff e).mpr (hf i)) α hα

private lemma HasALD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasALD2P E) :
    HasALD2P F := by
  intro yStar hyStar α hα
  obtain ⟨x₁, hx₁, x₂, hx₂, hdist⟩ :=
    h (yStar.comp (e : E →L[ℝ] F)) ((comp_linearIsometryEquiv_mem_sphere_iff e).mpr hyStar) α hα
  exact ⟨e x₁, image_slice_linearIsometryEquiv e yStar α ▸ Set.mem_image_of_mem e hx₁,
    e x₂, image_slice_linearIsometryEquiv e yStar α ▸ Set.mem_image_of_mem e hx₂,
    by simpa only [← map_sub, e.norm_map] using hdist⟩

private lemma HasAD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasAD2P E) : HasAD2P F := by
  intro U hU hne
  obtain ⟨V, hV, hneV, himg⟩ := exists_isOpen_image_weakSpace_preimage_inter_closedBall e hU hne
  obtain ⟨x₁, hx₁, x₂, hx₂, hdist⟩ := h V hV hneV
  exact ⟨e x₁, himg ▸ Set.mem_image_of_mem e hx₁,
    e x₂, himg ▸ Set.mem_image_of_mem e hx₂, by simpa only [← map_sub, e.norm_map] using hdist⟩

private lemma HasASD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasASD2P E) :
    HasASD2P F := by
  intro n hn w hw hw1 f hf α hα
  obtain ⟨x₁, hx₁, x₂, hx₂, hdist⟩ := h n hn w hw hw1 (fun i ↦ (f i).comp (e : E →L[ℝ] F))
    (fun i ↦ (comp_linearIsometryEquiv_mem_sphere_iff e).mpr (hf i)) α hα
  exact ⟨e x₁, image_convexCombSlices_linearIsometryEquiv e n w f α ▸ Set.mem_image_of_mem e hx₁,
    e x₂, image_convexCombSlices_linearIsometryEquiv e n w f α ▸ Set.mem_image_of_mem e hx₂,
    by simpa only [← map_sub, e.norm_map] using hdist⟩

private lemma HasADLD2P.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : HasADLD2P E) :
    HasADLD2P F := by
  intro yStar hyStar α hα y hy
  have hx_mem : e.symm y ∈ slice (yStar.comp (e : E →L[ℝ] F)) α ∩ Metric.sphere (0 : E) 1 :=
    ⟨by simpa only [mem_slice_iff, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_coe'', e.apply_symm_apply, e.symm.norm_map] using hy.1,
      by simpa only [Metric.mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2⟩
  obtain ⟨z, hz, hdist⟩ := h (yStar.comp (e : E →L[ℝ] F))
    ((comp_linearIsometryEquiv_mem_sphere_iff e).mpr hyStar) α hα (e.symm y) hx_mem
  refine ⟨e z, image_slice_linearIsometryEquiv e yStar α ▸ Set.mem_image_of_mem e hz, ?_⟩
  rwa [← e.norm_map (e.symm y - z), map_sub, e.apply_symm_apply] at hdist

end LinearIsometryTransfer

end PaperLib.NormedSpace

namespace PaperLib.LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasDaugavetProperty E ↔ PaperLib.NormedSpace.HasDaugavetProperty F := by
  have hnorm : ‖ContinuousLinearMap.id ℝ E‖ = ‖ContinuousLinearMap.id ℝ F‖ :=
    PaperLib.Daugavet.LinearIsometryEquiv.norm_id_eq e
  by_cases hE : ‖ContinuousLinearMap.id ℝ E‖ = 1
  · have hF : ‖ContinuousLinearMap.id ℝ F‖ = 1 := hnorm ▸ hE
    rw [PaperLib.NormedSpace.hasDaugavetProperty_iff_daugavet hE,
      PaperLib.NormedSpace.hasDaugavetProperty_iff_daugavet hF]
    exact PaperLib.Daugavet.LinearIsometryEquiv.hasDaugavetProperty_iff e
  · have hF : ‖ContinuousLinearMap.id ℝ F‖ ≠ 1 := by rwa [← hnorm]
    exact ⟨fun _ hId ↦ absurd hId hF, fun _ hId ↦ absurd hId hE⟩

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.HasPerfectDaugavetProperty`. -/
theorem hasPerfectDaugavetProperty_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasPerfectDaugavetProperty E ↔
      PaperLib.NormedSpace.HasPerfectDaugavetProperty F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasLD2P`. -/
theorem hasLD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasLD2P E ↔ PaperLib.NormedSpace.HasLD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasD2P`. -/
theorem hasD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasD2P E ↔ PaperLib.NormedSpace.HasD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasSD2P`. -/
theorem hasSD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasSD2P E ↔ PaperLib.NormedSpace.HasSD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasALD2P`. -/
theorem hasALD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasALD2P E ↔ PaperLib.NormedSpace.HasALD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasAD2P`. -/
theorem hasAD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasAD2P E ↔ PaperLib.NormedSpace.HasAD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasASD2P`. -/
theorem hasASD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasASD2P E ↔ PaperLib.NormedSpace.HasASD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasADLD2P`. -/
theorem hasADLD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasADLD2P E ↔ PaperLib.NormedSpace.HasADLD2P F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.IsSquarePoint`. -/
theorem isSquarePoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    PaperLib.NormedSpace.IsSquarePoint (e x) ↔ PaperLib.NormedSpace.IsSquarePoint x := by
  simp only [PaperLib.NormedSpace.isSquarePoint_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy, ha, hs⟩ ↦ ⟨e.symm y,
    by simpa only [e.symm.norm_map] using hy,
    by simpa only [← e.norm_map (x + e.symm y), map_add, e.apply_symm_apply] using ha,
    by simpa only [← e.norm_map (x - e.symm y), map_sub, e.apply_symm_apply] using hs⟩,
    fun ⟨y, hy, ha, hs⟩ ↦ ⟨e y, by simpa only [e.norm_map] using hy,
    by simpa only [← map_add, e.norm_map] using ha,
    by simpa only [← map_sub, e.norm_map] using hs⟩⟩

end PaperLib.LinearIsometryEquiv

namespace PaperLib.NormedSpace

/-! ### Benchmark witnesses on `ℝ`, `ℝ × ℝ`, and `PUnit` -/

section Witnesses

private lemma diam_slice_id_real_half_le :
    Metric.diam (slice (ContinuousLinearMap.id ℝ ℝ) (1 / 2)) ≤ 1 / 2 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
  rw [mem_slice_iff, ContinuousLinearMap.id_apply, Real.norm_eq_abs] at hx hy
  rw [Real.dist_eq, abs_le]
  have hx1 : x ≤ 1 := (abs_le.mp hx.1).2
  have hy1 : y ≤ 1 := (abs_le.mp hy.1).2
  constructor <;> linarith [hx.2, hy.2]

/-- The real line `ℝ` does not have the local diameter two property (`LD2P`). -/
theorem not_hasLD2P_real : ¬ HasLD2P ℝ := by
  intro h
  have hid : (ContinuousLinearMap.id ℝ ℝ) ∈ Metric.sphere (0 : StrongDual ℝ ℝ) 1 := by
    simp [ContinuousLinearMap.norm_id]
  linarith [h (ContinuousLinearMap.id ℝ ℝ) hid (1 / 2) (by norm_num), diam_slice_id_real_half_le]

/-- The real line `ℝ` does not have the Daugavet property. -/
theorem not_hasDaugavetProperty_real : ¬ HasDaugavetProperty ℝ := by
  rw [hasDaugavetProperty_iff_daugavet_of_nontrivial]
  exact PaperLib.Daugavet.not_hasDaugavetProperty_self ℝ

/-- The real line `ℝ` does not have the strong diameter two property (`SD2P`). -/
theorem not_hasSD2P_real : ¬ HasSD2P ℝ := by
  intro h
  have hid : (ContinuousLinearMap.id ℝ ℝ) ∈ Metric.sphere (0 : StrongDual ℝ ℝ) 1 := by
    simp [ContinuousLinearMap.norm_id]
  have hdiam := h 1 one_pos (fun _ ↦ 1) (fun _ ↦ one_pos) (by simp)
    (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ hid) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
  have hsub : convexCombSlices 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun _ ↦ (1 / 2 : ℝ)) ⊆ slice (ContinuousLinearMap.id ℝ ℝ) (1 / 2) := by
    rintro x ⟨y, hy, rfl⟩; simpa using hy 0
  have hle : Metric.diam (convexCombSlices 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun _ ↦ (1 / 2 : ℝ))) ≤ 1 / 2 :=
    (Metric.diam_mono hsub (isBounded_slice _ _)).trans diam_slice_id_real_half_le
  linarith

/-- The real line `ℝ` does not have the attaining strong diameter two property (`ASD2P`). -/
theorem not_hasASD2P_real : ¬ HasASD2P ℝ := fun h ↦ not_hasSD2P_real h.hasSD2P

/-- No point of `ℝ` is a square point. -/
theorem not_isSquarePoint_real (x : ℝ) : ¬ IsSquarePoint x := by
  rintro ⟨hx, y, hy, hadd, hsub⟩
  rw [Real.norm_eq_abs] at hx hy hadd hsub
  rcases (abs_eq zero_le_one).mp hx with rfl | rfl <;>
    rcases (abs_eq zero_le_one).mp hy with rfl | rfl <;> norm_num at hadd

/-- On `ℝ × ℝ` equipped with the supremum norm, `(1, 0)` is a square point. -/
theorem isSquarePoint_prod_real : IsSquarePoint ((1, 0) : ℝ × ℝ) := by
  refine ⟨by simp [Prod.norm_def], (0, 1), by simp [Prod.norm_def], ?_, ?_⟩ <;>
    simp [Prod.norm_def]

private lemma not_mem_sphere_of_subsingleton {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (f : StrongDual ℝ E) :
    f ∉ Metric.sphere (0 : StrongDual ℝ E) 1 := by
  have h0 : ‖f‖ = 0 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ by simp [Subsingleton.elim x 0])
    (norm_nonneg f)
  simp [h0]

/-- No subsingleton real seminormed space has the diameter two property (`D2P`), since the closed
unit ball itself is nonempty and has diameter `0`. -/
theorem not_hasD2P_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : ¬ HasD2P E := by
  intro h
  have hdiam := h Set.univ isOpen_univ
    ⟨0, Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
  rw [Metric.diam_subsingleton Set.subsingleton_of_subsingleton] at hdiam
  norm_num at hdiam

/-- Every subsingleton real seminormed space vacuously satisfies `PaperLib.NormedSpace.HasASD2P`,
since its dual space has no unit-norm functionals. -/
theorem hasASD2P_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : HasASD2P E := fun _ hn _ _ _ f hf _ _ ↦
  False.elim (not_mem_sphere_of_subsingleton (f ⟨0, hn⟩) (hf ⟨0, hn⟩))

/-- Every subsingleton real seminormed space vacuously satisfies `PaperLib.NormedSpace.HasSD2P`. -/
theorem hasSD2P_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : HasSD2P E := (hasASD2P_of_subsingleton (E := E)).hasSD2P

/-- `PUnit` does not have `PaperLib.NormedSpace.HasD2P` (demonstrating that `[Nontrivial E]` is
essential for `SD2P → D2P`). -/
theorem not_hasD2P_punit : ¬ HasD2P PUnit := not_hasD2P_of_subsingleton

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.HasSD2P`. -/
theorem hasSD2P_punit : HasSD2P PUnit := hasSD2P_of_subsingleton

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.HasASD2P`. -/
theorem hasASD2P_punit : HasASD2P PUnit := hasASD2P_of_subsingleton

end Witnesses

end PaperLib.NormedSpace
