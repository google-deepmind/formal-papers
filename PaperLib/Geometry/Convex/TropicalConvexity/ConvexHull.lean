/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.TropicalConvexity.ProjectiveTorus

/-!
# Tropical Cones, Convex Hulls, Sectors, and Oriented Geodesic Segments

This module develops the convexity theory of the tropical projective torus
$\mathbb{T}(\iota) = \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$:

1. **Tropical cones in `ι → ℝ`**: `PaperLib.Tropical.IsMinTropCone` and
   `PaperLib.Tropical.IsMaxTropCone`, closed under `+ c • 1`, binary and nonempty
   `Finset.inf'` / `Finset.sup'` combinations, intersections, negation duality, and quotient
   saturation `projTorusMk ⁻¹' (projTorusMk '' K) = K`.
2. **Tropically convex sets, hulls, and segments in `ProjTorus ι`**:
   `PaperLib.Tropical.IsMinTropConvex`, `PaperLib.Tropical.IsMaxTropConvex`,
   `PaperLib.Tropical.minTropHull`, `PaperLib.Tropical.maxTropHull`,
   `PaperLib.Tropical.minTropSeg`, `PaperLib.Tropical.openMinTropSeg`,
   `PaperLib.Tropical.maxTropSeg`, and `PaperLib.Tropical.openMaxTropSeg`, with preimage cone
   characterizations, closure-operator axioms, translation and negation equivariance, segment
   characterization, and explicit two-point formulas.
3. **Tropical sectors, exposed points, hyperplanes, and Joswig's sector characterization**:
   `PaperLib.Tropical.minSector`, `PaperLib.Tropical.maxSector`,
   `PaperLib.Tropical.IsCoordExposed`, `PaperLib.Tropical.IsExposed`,
   `PaperLib.Tropical.minHyperplane`, `PaperLib.Tropical.maxHyperplane`, open-segment witnesses
   for non-exposed points, and Joswig's sector characterization of `minTropHull` and
   `maxTropHull`.
4. **Box polytropes and oriented `asymDist`-geodesic segments**: `PaperLib.Tropical.boxPolytrope`
   and `PaperLib.Tropical.geodesicSeg`, establishing min-, max-, and Euclidean convexity,
   compactness, `PaperLib.Tropical.mem_geodesicSeg_iff_canonCoord_le`, sector intersection and
   box polytrope formulas, segment containments, and
   `PaperLib.Tropical.minTropSeg_subset_geodesicSeg_union`.
5. **Concrete examples on `ProjTorus (Fin 3)`**: explicit examples establishing asymmetry of
   `geodesicSeg`, strict containment of tropical segments, and non-degenerate three-vertex
   `maxTropHull` membership.

## Main declarations

* `PaperLib.Tropical.IsMinTropCone`, `PaperLib.Tropical.IsMaxTropCone`,
  `PaperLib.Tropical.isMinTropCone_iff`, `PaperLib.Tropical.isMaxTropCone_iff`,
  `PaperLib.Tropical.IsMinTropCone.add_smul_one_mem`,
  `PaperLib.Tropical.IsMaxTropCone.add_smul_one_mem`,
  `PaperLib.Tropical.IsMinTropCone.finset_inf'_mem`,
  `PaperLib.Tropical.IsMaxTropCone.finset_sup'_mem`,
  `PaperLib.Tropical.isMaxTropCone_neg_iff`,
  `PaperLib.Tropical.IsMinTropCone.preimage_projTorusMk_image`,
  `PaperLib.Tropical.IsMaxTropCone.preimage_projTorusMk_image`.
* `PaperLib.Tropical.IsMinTropConvex`, `PaperLib.Tropical.IsMaxTropConvex`,
  `PaperLib.Tropical.isMinTropConvex_iff_preimage`,
  `PaperLib.Tropical.isMaxTropConvex_iff_preimage`, `PaperLib.Tropical.minTropHull`,
  `PaperLib.Tropical.maxTropHull`, `PaperLib.Tropical.maxTropHull_neg`,
  `PaperLib.Tropical.maxTropHull_insert_of_mem`, `PaperLib.Tropical.maxTropHull_union_subset_iff`,
  `PaperLib.Tropical.minTropSeg`, `PaperLib.Tropical.openMinTropSeg`,
  `PaperLib.Tropical.maxTropSeg`, `PaperLib.Tropical.openMaxTropSeg`,
  `PaperLib.Tropical.isMinTropConvex_iff_minTropSeg_subset`,
  `PaperLib.Tropical.mem_minTropSeg_projTorusMk_iff`,
  `PaperLib.Tropical.mem_maxTropSeg_projTorusMk_iff`.
* `PaperLib.Tropical.minSector`, `PaperLib.Tropical.maxSector`,
  `PaperLib.Tropical.mem_minSector_iff_canonCoord`, `PaperLib.Tropical.IsCoordExposed`,
  `PaperLib.Tropical.IsExposed`, `PaperLib.Tropical.exists_mem_openMinTropSeg_of_not_isExposed`,
  `PaperLib.Tropical.minHyperplane`, `PaperLib.Tropical.maxHyperplane`,
  `PaperLib.Tropical.isMinTropConvex_minHyperplane`,
  `PaperLib.Tropical.isMaxTropConvex_maxHyperplane`,
  `PaperLib.Tropical.mem_minTropHull_iff_forall_exists_maxSector`,
  `PaperLib.Tropical.mem_maxTropHull_iff_forall_exists_minSector`,
  `PaperLib.Tropical.mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero`.
* `PaperLib.Tropical.boxPolytrope`, `PaperLib.Tropical.isMinTropConvex_boxPolytrope`,
  `PaperLib.Tropical.isMaxTropConvex_boxPolytrope`, `PaperLib.Tropical.convex_boxPolytrope`,
  `PaperLib.Tropical.isCompact_boxPolytrope`, `PaperLib.Tropical.geodesicSeg`,
  `PaperLib.Tropical.mem_geodesicSeg_iff_canonCoord_le`,
  `PaperLib.Tropical.geodesicSeg_eq_sector_inter`,
  `PaperLib.Tropical.geodesicSeg_projTorusMk_eq_boxPolytrope`,
  `PaperLib.Tropical.isMinTropConvex_geodesicSeg`,
  `PaperLib.Tropical.isMaxTropConvex_geodesicSeg`, `PaperLib.Tropical.convex_geodesicSeg`,
  `PaperLib.Tropical.segment_subset_geodesicSeg`,
  `PaperLib.Tropical.minTropSeg_subset_geodesicSeg`,
  `PaperLib.Tropical.maxTropSeg_subset_geodesicSeg`,
  `PaperLib.Tropical.minTropSeg_subset_geodesicSeg_union`.

## References

* Andrei Comăneci, *Tropical convexity in location problems*, arXiv:2307.04465 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Tropical

open scoped Pointwise

/-! ### 1. Tropical Cones in `ι → ℝ` -/

section TropicalCones

variable {ι : Type*}

/-- A subset `K ⊆ (ι → ℝ)` is a min-tropical cone if it is closed under pointwise infima of
constant-line shifts `(x + a • 1) ⊓ (y + b • 1)`. -/
def IsMinTropCone (K : Set (ι → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ, (x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ)) ∈ K

theorem isMinTropCone_def (K : Set (ι → ℝ)) :
    IsMinTropCone K = (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ,
      (x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ)) ∈ K) := by rfl

theorem isMinTropCone_iff {K : Set (ι → ℝ)} :
    IsMinTropCone K ↔ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ,
      (x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ)) ∈ K := Iff.rfl

/-- A subset `K ⊆ (ι → ℝ)` is a max-tropical cone if it is closed under pointwise suprema of
constant-line shifts `(x + a • 1) ⊔ (y + b • 1)`. -/
def IsMaxTropCone (K : Set (ι → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ, (x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ)) ∈ K

theorem isMaxTropCone_def (K : Set (ι → ℝ)) :
    IsMaxTropCone K = (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ,
      (x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ)) ∈ K) := by rfl

theorem isMaxTropCone_iff {K : Set (ι → ℝ)} :
    IsMaxTropCone K ↔ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ a b : ℝ,
      (x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ)) ∈ K := Iff.rfl

/-- The empty set in `ι → ℝ` is a min-tropical cone. -/
theorem isMinTropCone_empty : IsMinTropCone (∅ : Set (ι → ℝ)) := fun _ hx ↦ False.elim hx

/-- The empty set in `ι → ℝ` is a max-tropical cone. -/
theorem isMaxTropCone_empty : IsMaxTropCone (∅ : Set (ι → ℝ)) := fun _ hx ↦ False.elim hx

/-- The ambient space `Set.univ : Set (ι → ℝ)` is a min-tropical cone. -/
theorem isMinTropCone_univ : IsMinTropCone (Set.univ : Set (ι → ℝ)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- The ambient space `Set.univ : Set (ι → ℝ)` is a max-tropical cone. -/
theorem isMaxTropCone_univ : IsMaxTropCone (Set.univ : Set (ι → ℝ)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Arbitrary intersections of min-tropical cones are min-tropical cones. -/
theorem isMinTropCone_sInter {S : Set (Set (ι → ℝ))} (hS : ∀ K ∈ S, IsMinTropCone K) :
    IsMinTropCone (⋂₀ S) := fun _ hx _ hy a b K hK ↦ hS K hK (hx K hK) (hy K hK) a b

/-- Arbitrary intersections of max-tropical cones are max-tropical cones. -/
theorem isMaxTropCone_sInter {S : Set (Set (ι → ℝ))} (hS : ∀ K ∈ S, IsMaxTropCone K) :
    IsMaxTropCone (⋂₀ S) := fun _ hx _ hy a b K hK ↦ hS K hK (hx K hK) (hy K hK) a b

/-- Indexed intersections of min-tropical cones are min-tropical cones. -/
theorem isMinTropCone_iInter {α : Sort*} {K : α → Set (ι → ℝ)} (hK : ∀ a, IsMinTropCone (K a)) :
    IsMinTropCone (⋂ a, K a) := fun _ hx _ hy c d ↦ Set.mem_iInter.mpr fun a ↦
  hK a (Set.mem_iInter.mp hx a) (Set.mem_iInter.mp hy a) c d

/-- Indexed intersections of max-tropical cones are max-tropical cones. -/
theorem isMaxTropCone_iInter {α : Sort*} {K : α → Set (ι → ℝ)} (hK : ∀ a, IsMaxTropCone (K a)) :
    IsMaxTropCone (⋂ a, K a) := fun _ hx _ hy c d ↦ Set.mem_iInter.mpr fun a ↦
  hK a (Set.mem_iInter.mp hx a) (Set.mem_iInter.mp hy a) c d

/-- Every min-tropical cone is invariant under constant-line shifts `+ c • 1`. -/
theorem IsMinTropCone.add_smul_one_mem {K : Set (ι → ℝ)} (hK : IsMinTropCone K)
    {x : ι → ℝ} (hx : x ∈ K) (c : ℝ) : x + c • (1 : ι → ℝ) ∈ K := by
  simpa only [inf_idem] using hK hx hx c c

/-- Every max-tropical cone is invariant under constant-line shifts `+ c • 1`. -/
theorem IsMaxTropCone.add_smul_one_mem {K : Set (ι → ℝ)} (hK : IsMaxTropCone K)
    {x : ι → ℝ} (hx : x ∈ K) (c : ℝ) : x + c • (1 : ι → ℝ) ∈ K := by
  simpa only [sup_idem] using hK hx hx c c

/-- Every min-tropical cone is closed under binary pointwise infima. -/
theorem IsMinTropCone.inf_mem {K : Set (ι → ℝ)} (hK : IsMinTropCone K)
    {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) : x ⊓ y ∈ K := by simpa using hK hx hy 0 0

/-- Every max-tropical cone is closed under binary pointwise suprema. -/
theorem IsMaxTropCone.sup_mem {K : Set (ι → ℝ)} (hK : IsMaxTropCone K)
    {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) : x ⊔ y ∈ K := by simpa using hK hx hy 0 0

/-- Every min-tropical cone is closed under nonempty `Finset.inf'` infima. -/
theorem IsMinTropCone.finset_inf'_mem {K : Set (ι → ℝ)} (hK : IsMinTropCone K)
    {α : Type*} (s : Finset α) (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ a ∈ s, f a ∈ K) : s.inf' hs f ∈ K := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht]
    exact hK.inf_mem (hf a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Every max-tropical cone is closed under nonempty `Finset.sup'` suprema. -/
theorem IsMaxTropCone.finset_sup'_mem {K : Set (ι → ℝ)} (hK : IsMaxTropCone K)
    {α : Type*} (s : Finset α) (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ a ∈ s, f a ∈ K) : s.sup' hs f ∈ K := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    rw [Finset.sup'_cons ht]
    exact hK.sup_mem (hf a (Finset.mem_cons_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma neg_shift_sup_eq {x y : ι → ℝ} (a b : ℝ) :
    -((x + a • (1 : ι → ℝ)) ⊔ (y + b • (1 : ι → ℝ))) =
      (-x + (-a) • (1 : ι → ℝ)) ⊓ (-y + (-b) • (1 : ι → ℝ)) := by
  ext i
  simp only [Pi.neg_apply, Pi.sup_apply, Pi.inf_apply, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, neg_sup, neg_add_rev]
  ring_nf

private lemma neg_shift_inf_eq {x y : ι → ℝ} (a b : ℝ) :
    -((x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ))) =
      (-x + (-a) • (1 : ι → ℝ)) ⊔ (-y + (-b) • (1 : ι → ℝ)) := by
  simpa using (congrArg Neg.neg (neg_shift_sup_eq (x := -x) (y := -y) (-a) (-b))).symm

@[simp high] theorem isMaxTropCone_neg_iff {K : Set (ι → ℝ)} :
    IsMaxTropCone (-K) ↔ IsMinTropCone K := by
  refine ⟨fun h x hx y hy a b ↦ ?_, fun h x hx y hy a b ↦ ?_⟩
  · have hx' : -x ∈ -K := Set.mem_neg.mpr (by rw [neg_neg]; exact hx)
    have hy' : -y ∈ -K := Set.mem_neg.mpr (by rw [neg_neg]; exact hy)
    have hmem := h hx' hy' (-a) (-b)
    rwa [Set.mem_neg, neg_shift_sup_eq, neg_neg, neg_neg, neg_neg, neg_neg] at hmem
  · rw [Set.mem_neg, neg_shift_sup_eq]
    exact h (Set.mem_neg.mp hx) (Set.mem_neg.mp hy) (-a) (-b)

@[simp high] theorem isMinTropCone_neg_iff {K : Set (ι → ℝ)} :
    IsMinTropCone (-K) ↔ IsMaxTropCone K := by rw [← isMaxTropCone_neg_iff, neg_neg]

/-- Any min-tropical cone is saturated under the quotient map `projTorusMk`. -/
theorem IsMinTropCone.preimage_projTorusMk_image {K : Set (ι → ℝ)} (hK : IsMinTropCone K) :
    projTorusMk ⁻¹' (projTorusMk '' K) = K := by
  refine Set.Subset.antisymm (fun x ⟨y, hy, hyx⟩ ↦ ?_) (Set.subset_preimage_image projTorusMk K)
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hyx.symm; exact hK.add_smul_one_mem hy c

/-- Any max-tropical cone is saturated under the quotient map `projTorusMk`. -/
theorem IsMaxTropCone.preimage_projTorusMk_image {K : Set (ι → ℝ)} (hK : IsMaxTropCone K) :
    projTorusMk ⁻¹' (projTorusMk '' K) = K := by
  refine Set.Subset.antisymm (fun x ⟨y, hy, hyx⟩ ↦ ?_) (Set.subset_preimage_image projTorusMk K)
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hyx.symm; exact hK.add_smul_one_mem hy c

end TropicalCones

/-! ### 2. Tropically Convex Sets, Hulls, and Segments in `ProjTorus ι` -/

section TropicalConvexSetsAndHulls

variable {ι : Type*}

/-- A subset `A ⊆ ProjTorus ι` is min-tropically convex if it is the quotient image of a
min-tropical cone in `ι → ℝ`. -/
def IsMinTropConvex (A : Set (ProjTorus ι)) : Prop :=
  ∃ K : Set (ι → ℝ), IsMinTropCone K ∧ projTorusMk '' K = A

theorem isMinTropConvex_def (A : Set (ProjTorus ι)) :
    IsMinTropConvex A = (∃ K : Set (ι → ℝ), IsMinTropCone K ∧ projTorusMk '' K = A) := by rfl

@[simp, grind =] theorem isMinTropConvex_iff_preimage {A : Set (ProjTorus ι)} :
    IsMinTropConvex A ↔ IsMinTropCone (projTorusMk ⁻¹' A) := by
  refine ⟨?_, fun h ↦ ⟨projTorusMk ⁻¹' A, h, Set.image_preimage_eq A projTorusMk_surjective⟩⟩
  rintro ⟨K, hK, rfl⟩; rwa [hK.preimage_projTorusMk_image]

/-- A subset `A ⊆ ProjTorus ι` is max-tropically convex if it is the quotient image of a
max-tropical cone in `ι → ℝ`. -/
def IsMaxTropConvex (A : Set (ProjTorus ι)) : Prop :=
  ∃ K : Set (ι → ℝ), IsMaxTropCone K ∧ projTorusMk '' K = A

theorem isMaxTropConvex_def (A : Set (ProjTorus ι)) :
    IsMaxTropConvex A = (∃ K : Set (ι → ℝ), IsMaxTropCone K ∧ projTorusMk '' K = A) := by rfl

@[simp, grind =] theorem isMaxTropConvex_iff_preimage {A : Set (ProjTorus ι)} :
    IsMaxTropConvex A ↔ IsMaxTropCone (projTorusMk ⁻¹' A) := by
  refine ⟨?_, fun h ↦ ⟨projTorusMk ⁻¹' A, h, Set.image_preimage_eq A projTorusMk_surjective⟩⟩
  rintro ⟨K, hK, rfl⟩; rwa [hK.preimage_projTorusMk_image]

/-- The empty set in `ProjTorus ι` is min-tropically convex. -/
theorem isMinTropConvex_empty : IsMinTropConvex (∅ : Set (ProjTorus ι)) :=
  isMinTropConvex_iff_preimage.mpr isMinTropCone_empty

/-- The empty set in `ProjTorus ι` is max-tropically convex. -/
theorem isMaxTropConvex_empty : IsMaxTropConvex (∅ : Set (ProjTorus ι)) :=
  isMaxTropConvex_iff_preimage.mpr isMaxTropCone_empty

/-- The whole torus `Set.univ : Set (ProjTorus ι)` is min-tropically convex. -/
theorem isMinTropConvex_univ : IsMinTropConvex (Set.univ : Set (ProjTorus ι)) :=
  isMinTropConvex_iff_preimage.mpr isMinTropCone_univ

/-- The whole torus `Set.univ : Set (ProjTorus ι)` is max-tropically convex. -/
theorem isMaxTropConvex_univ : IsMaxTropConvex (Set.univ : Set (ProjTorus ι)) :=
  isMaxTropConvex_iff_preimage.mpr isMaxTropCone_univ

/-- Every singleton `{a}` in `ProjTorus ι` is min-tropically convex. -/
theorem isMinTropConvex_singleton (a : ProjTorus ι) :
    IsMinTropConvex ({a} : Set (ProjTorus ι)) := by
  rw [isMinTropConvex_iff_preimage, isMinTropCone_iff]
  obtain ⟨z, rfl⟩ := projTorusMk_surjective a
  intro x hx y hy c d
  obtain ⟨rx, rfl⟩ := projTorusMk_eq_iff.mp hx
  obtain ⟨ry, rfl⟩ := projTorusMk_eq_iff.mp hy
  have hEq : (z + rx • (1 : ι → ℝ) + c • (1 : ι → ℝ)) ⊓
      (z + ry • (1 : ι → ℝ) + d • (1 : ι → ℝ)) =
      z + (min (rx + c) (ry + d)) • (1 : ι → ℝ) := by ext i; simp [add_assoc, min_add_add_left]
  simp [hEq]

@[simp high] theorem isMaxTropConvex_neg_iff {A : Set (ProjTorus ι)} :
    IsMaxTropConvex (-A) ↔ IsMinTropConvex A := by
  have hpre : projTorusMk ⁻¹' (-A) = -(projTorusMk ⁻¹' A) := by ext x; simp [map_neg]
  rw [isMaxTropConvex_iff_preimage, hpre, isMaxTropCone_neg_iff, isMinTropConvex_iff_preimage]

@[simp high] theorem isMinTropConvex_neg_iff {A : Set (ProjTorus ι)} :
    IsMinTropConvex (-A) ↔ IsMaxTropConvex A := by rw [← isMaxTropConvex_neg_iff, neg_neg]

/-- Every singleton `{a}` in `ProjTorus ι` is max-tropically convex. -/
theorem isMaxTropConvex_singleton (a : ProjTorus ι) :
    IsMaxTropConvex ({a} : Set (ProjTorus ι)) := by
  rw [← isMinTropConvex_neg_iff, Set.neg_singleton]; exact isMinTropConvex_singleton (-a)

/-- Translation `(v + ·) '' A` preserves min-tropical convexity. -/
theorem IsMinTropConvex.image_add_left {A : Set (ProjTorus ι)} (hA : IsMinTropConvex A)
    (v : ProjTorus ι) : IsMinTropConvex ((v + ·) '' A) := by
  obtain ⟨z, rfl⟩ := projTorusMk_surjective v
  rw [isMinTropConvex_iff_preimage] at hA ⊢
  intro x hx y hy c d
  have hmem : ∀ w : ι → ℝ, w ∈ projTorusMk ⁻¹' ((projTorusMk z + ·) '' A) ↔
      w - z ∈ projTorusMk ⁻¹' A := fun w ↦
    ⟨fun ⟨u, hu, huw⟩ ↦ by
      have hsub : projTorusMk (w - z) = u := by rw [map_sub, ← huw, add_sub_cancel_left]
      simpa [hsub] using hu,
     fun hw ↦ ⟨projTorusMk (w - z), hw, by simp [map_sub]⟩⟩
  rw [hmem] at hx hy ⊢
  have hEq : ((x + c • (1 : ι → ℝ)) ⊓ (y + d • (1 : ι → ℝ))) - z =
      ((x - z) + c • (1 : ι → ℝ)) ⊓ ((y - z) + d • (1 : ι → ℝ)) := by
    ext i
    simp only [Pi.sub_apply, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    rcases le_total (x i + c) (y i + d) with hle | hle
    · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hle, min_eq_right (by linarith)]; ring
  rw [hEq]; exact hA hx hy c d

/-- Translation `(v + ·) '' A` preserves max-tropical convexity. -/
theorem IsMaxTropConvex.image_add_left {A : Set (ProjTorus ι)} (hA : IsMaxTropConvex A)
    (v : ProjTorus ι) : IsMaxTropConvex ((v + ·) '' A) := by
  rw [← isMinTropConvex_neg_iff] at hA ⊢
  have hEq : -((v + ·) '' A) = ((-v) + ·) '' (-A) := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hbx⟩ ↦ ?_⟩
    · obtain ⟨a, ha, hxa⟩ := Set.mem_neg.mp hx; dsimp only at hxa
      exact ⟨-a, Set.mem_neg.mpr (by rw [neg_neg]; exact ha),
        by dsimp only; rw [← neg_add, hxa, neg_neg]⟩
    · rw [← hbx]; exact Set.mem_neg.mpr ⟨-b, Set.mem_neg.mp hb, by dsimp only; abel⟩
  rw [hEq]; exact hA.image_add_left (-v)

/-- Pointwise translation `{v} + A` preserves min-tropical convexity. -/
theorem IsMinTropConvex.singleton_add {A : Set (ProjTorus ι)} (hA : IsMinTropConvex A)
    (v : ProjTorus ι) : IsMinTropConvex (({v} : Set (ProjTorus ι)) + A) := by
  rw [Set.singleton_add]; exact hA.image_add_left v

/-- Pointwise translation `{v} + A` preserves max-tropical convexity. -/
theorem IsMaxTropConvex.singleton_add {A : Set (ProjTorus ι)} (hA : IsMaxTropConvex A)
    (v : ProjTorus ι) : IsMaxTropConvex (({v} : Set (ProjTorus ι)) + A) := by
  rw [Set.singleton_add]; exact hA.image_add_left v

/-- Arbitrary intersections of min-tropically convex sets are min-tropically convex. -/
theorem isMinTropConvex_sInter {S : Set (Set (ProjTorus ι))}
    (hS : ∀ A ∈ S, IsMinTropConvex A) : IsMinTropConvex (⋂₀ S) := by
  rw [isMinTropConvex_iff_preimage, Set.preimage_sInter]
  exact isMinTropCone_iInter fun A ↦ isMinTropCone_iInter fun hA ↦
    isMinTropConvex_iff_preimage.mp (hS A hA)

/-- Arbitrary intersections of max-tropically convex sets are max-tropically convex. -/
theorem isMaxTropConvex_sInter {S : Set (Set (ProjTorus ι))}
    (hS : ∀ A ∈ S, IsMaxTropConvex A) : IsMaxTropConvex (⋂₀ S) := by
  rw [isMaxTropConvex_iff_preimage, Set.preimage_sInter]
  exact isMaxTropCone_iInter fun A ↦ isMaxTropCone_iInter fun hA ↦
    isMaxTropConvex_iff_preimage.mp (hS A hA)

/-- Indexed intersections of min-tropically convex sets are min-tropically convex. -/
theorem isMinTropConvex_iInter {α : Sort*} {A : α → Set (ProjTorus ι)}
    (hA : ∀ a, IsMinTropConvex (A a)) : IsMinTropConvex (⋂ a, A a) := by
  rw [isMinTropConvex_iff_preimage, Set.preimage_iInter]
  exact isMinTropCone_iInter fun a ↦ isMinTropConvex_iff_preimage.mp (hA a)

/-- Indexed intersections of max-tropically convex sets are max-tropically convex. -/
theorem isMaxTropConvex_iInter {α : Sort*} {A : α → Set (ProjTorus ι)}
    (hA : ∀ a, IsMaxTropConvex (A a)) : IsMaxTropConvex (⋂ a, A a) := by
  rw [isMaxTropConvex_iff_preimage, Set.preimage_iInter]
  exact isMaxTropCone_iInter fun a ↦ isMaxTropConvex_iff_preimage.mp (hA a)

/-- The min-tropical convex hull of `A ⊆ ProjTorus ι`. -/
def minTropHull (A : Set (ProjTorus ι)) : Set (ProjTorus ι) :=
  ⋂₀ {B | A ⊆ B ∧ IsMinTropConvex B}

theorem minTropHull_def (A : Set (ProjTorus ι)) :
    minTropHull A = ⋂₀ {B | A ⊆ B ∧ IsMinTropConvex B} := by rfl

/-- The max-tropical convex hull of `A ⊆ ProjTorus ι`. -/
def maxTropHull (A : Set (ProjTorus ι)) : Set (ProjTorus ι) :=
  ⋂₀ {B | A ⊆ B ∧ IsMaxTropConvex B}

theorem maxTropHull_def (A : Set (ProjTorus ι)) :
    maxTropHull A = ⋂₀ {B | A ⊆ B ∧ IsMaxTropConvex B} := by rfl

/-- Every set is contained in its min-tropical convex hull. -/
theorem subset_minTropHull (A : Set (ProjTorus ι)) : A ⊆ minTropHull A := fun _ hx _ hB ↦ hB.1 hx

/-- Every set is contained in its max-tropical convex hull. -/
theorem subset_maxTropHull (A : Set (ProjTorus ι)) : A ⊆ maxTropHull A := fun _ hx _ hB ↦ hB.1 hx

/-- The min-tropical convex hull `minTropHull A` is min-tropically convex. -/
theorem isMinTropConvex_minTropHull (A : Set (ProjTorus ι)) :
    IsMinTropConvex (minTropHull A) := isMinTropConvex_sInter fun _ hB ↦ hB.2

/-- The max-tropical convex hull `maxTropHull A` is max-tropically convex. -/
theorem isMaxTropConvex_maxTropHull (A : Set (ProjTorus ι)) :
    IsMaxTropConvex (maxTropHull A) := isMaxTropConvex_sInter fun _ hB ↦ hB.2

/-- Minimality of `minTropHull A` among min-tropically convex supersets of `A`. -/
theorem minTropHull_min {A B : Set (ProjTorus ι)} (hAB : A ⊆ B) (hB : IsMinTropConvex B) :
    minTropHull A ⊆ B := Set.sInter_subset_of_mem ⟨hAB, hB⟩

/-- Minimality of `maxTropHull A` among max-tropically convex supersets of `A`. -/
theorem maxTropHull_min {A B : Set (ProjTorus ι)} (hAB : A ⊆ B) (hB : IsMaxTropConvex B) :
    maxTropHull A ⊆ B := Set.sInter_subset_of_mem ⟨hAB, hB⟩

/-- Monotonicity of `minTropHull`. -/
@[mono, gcongr] theorem minTropHull_mono {A B : Set (ProjTorus ι)} (hAB : A ⊆ B) :
    minTropHull A ⊆ minTropHull B :=
  minTropHull_min (hAB.trans (subset_minTropHull B)) (isMinTropConvex_minTropHull B)

/-- Monotonicity of `maxTropHull`. -/
@[mono, gcongr] theorem maxTropHull_mono {A B : Set (ProjTorus ι)} (hAB : A ⊆ B) :
    maxTropHull A ⊆ maxTropHull B :=
  maxTropHull_min (hAB.trans (subset_maxTropHull B)) (isMaxTropConvex_maxTropHull B)

/-- Any min-tropically convex set equals its `minTropHull`. -/
theorem IsMinTropConvex.minTropHull_eq {A : Set (ProjTorus ι)} (hA : IsMinTropConvex A) :
    minTropHull A = A :=
  Set.Subset.antisymm (minTropHull_min Set.Subset.rfl hA) (subset_minTropHull A)

/-- Any max-tropically convex set equals its `maxTropHull`. -/
theorem IsMaxTropConvex.maxTropHull_eq {A : Set (ProjTorus ι)} (hA : IsMaxTropConvex A) :
    maxTropHull A = A :=
  Set.Subset.antisymm (maxTropHull_min Set.Subset.rfl hA) (subset_maxTropHull A)

@[simp] theorem minTropHull_idem (A : Set (ProjTorus ι)) :
    minTropHull (minTropHull A) = minTropHull A := (isMinTropConvex_minTropHull A).minTropHull_eq

@[simp] theorem maxTropHull_idem (A : Set (ProjTorus ι)) :
    maxTropHull (maxTropHull A) = maxTropHull A := (isMaxTropConvex_maxTropHull A).maxTropHull_eq

@[simp] theorem minTropHull_empty : minTropHull (∅ : Set (ProjTorus ι)) = ∅ :=
  isMinTropConvex_empty.minTropHull_eq

@[simp] theorem maxTropHull_empty : maxTropHull (∅ : Set (ProjTorus ι)) = ∅ :=
  isMaxTropConvex_empty.maxTropHull_eq

@[simp] theorem minTropHull_univ : minTropHull (Set.univ : Set (ProjTorus ι)) = Set.univ :=
  isMinTropConvex_univ.minTropHull_eq

@[simp] theorem maxTropHull_univ : maxTropHull (Set.univ : Set (ProjTorus ι)) = Set.univ :=
  isMaxTropConvex_univ.maxTropHull_eq

@[simp] theorem minTropHull_singleton (a : ProjTorus ι) :
    minTropHull ({a} : Set (ProjTorus ι)) = {a} := (isMinTropConvex_singleton a).minTropHull_eq

@[simp] theorem maxTropHull_singleton (a : ProjTorus ι) :
    maxTropHull ({a} : Set (ProjTorus ι)) = {a} := (isMaxTropConvex_singleton a).maxTropHull_eq

/-- Negation duality `maxTropHull (-A) = -minTropHull A`. -/
theorem maxTropHull_neg (A : Set (ProjTorus ι)) : maxTropHull (-A) = -minTropHull A := by
  refine Set.Subset.antisymm
    (maxTropHull_min (fun _ hx ↦ Set.mem_neg.mpr (subset_minTropHull A (Set.mem_neg.mp hx)))
      (isMaxTropConvex_neg_iff.mpr (isMinTropConvex_minTropHull A))) fun x hx ↦ ?_
  have hsub : A ⊆ -maxTropHull (-A) := fun a ha ↦
    Set.mem_neg.mpr (subset_maxTropHull (-A) (Set.mem_neg.mpr (by rw [neg_neg]; exact ha)))
  have hmem := minTropHull_min hsub
    (isMinTropConvex_neg_iff.mpr (isMaxTropConvex_maxTropHull (-A))) (Set.mem_neg.mp hx)
  simpa using Set.mem_neg.mp hmem

/-- Negation duality `minTropHull (-A) = -maxTropHull A`. -/
theorem minTropHull_neg (A : Set (ProjTorus ι)) : minTropHull (-A) = -maxTropHull A := by
  simpa using (congrArg Neg.neg (maxTropHull_neg (-A))).symm

/-- Translation equivariance of `minTropHull` under `(v + ·) '' A`. -/
theorem minTropHull_image_add_left (v : ProjTorus ι) (A : Set (ProjTorus ι)) :
    minTropHull ((v + ·) '' A) = (v + ·) '' minTropHull A := by
  refine Set.Subset.antisymm
    (minTropHull_min (Set.image_mono (subset_minTropHull A))
      ((isMinTropConvex_minTropHull A).image_add_left v)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsub : A ⊆ ((-v) + ·) '' minTropHull ((v + ·) '' A) := fun a ha ↦
    ⟨v + a, subset_minTropHull _ ⟨a, ha, rfl⟩, by dsimp only; abel⟩
  obtain ⟨y, hy, hyx⟩ := minTropHull_min hsub
    ((isMinTropConvex_minTropHull _).image_add_left (-v)) hx
  dsimp only at hyx ⊢; have hvy : v + x = y := by rw [← hyx]; abel
  rwa [hvy]

/-- Translation equivariance of `maxTropHull` under `(v + ·) '' A`. -/
theorem maxTropHull_image_add_left (v : ProjTorus ι) (A : Set (ProjTorus ι)) :
    maxTropHull ((v + ·) '' A) = (v + ·) '' maxTropHull A := by
  refine Set.Subset.antisymm
    (maxTropHull_min (Set.image_mono (subset_maxTropHull A))
      ((isMaxTropConvex_maxTropHull A).image_add_left v)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsub : A ⊆ ((-v) + ·) '' maxTropHull ((v + ·) '' A) := fun a ha ↦
    ⟨v + a, subset_maxTropHull _ ⟨a, ha, rfl⟩, by dsimp only; abel⟩
  obtain ⟨y, hy, hyx⟩ := maxTropHull_min hsub
    ((isMaxTropConvex_maxTropHull _).image_add_left (-v)) hx
  dsimp only at hyx ⊢; have hvy : v + x = y := by rw [← hyx]; abel
  rwa [hvy]

/-- Pointwise translation equivariance of `minTropHull`. -/
theorem minTropHull_singleton_add (v : ProjTorus ι) (A : Set (ProjTorus ι)) :
    minTropHull (({v} : Set (ProjTorus ι)) + A) = ({v} : Set (ProjTorus ι)) + minTropHull A := by
  simp only [Set.singleton_add, minTropHull_image_add_left]

/-- Pointwise translation equivariance of `maxTropHull`. -/
theorem maxTropHull_singleton_add (v : ProjTorus ι) (A : Set (ProjTorus ι)) :
    maxTropHull (({v} : Set (ProjTorus ι)) + A) = ({v} : Set (ProjTorus ι)) + maxTropHull A := by
  simp only [Set.singleton_add, maxTropHull_image_add_left]

/-- Inserting an element already in `minTropHull A` leaves `minTropHull` unchanged. -/
theorem minTropHull_insert_of_mem {A : Set (ProjTorus ι)} {x : ProjTorus ι}
    (hx : x ∈ minTropHull A) : minTropHull (insert x A) = minTropHull A :=
  Set.Subset.antisymm
    (minTropHull_min (Set.insert_subset hx (subset_minTropHull A)) (isMinTropConvex_minTropHull A))
    (minTropHull_mono (Set.subset_insert x A))

/-- Inserting an element already in `maxTropHull A` leaves `maxTropHull` unchanged. -/
theorem maxTropHull_insert_of_mem {A : Set (ProjTorus ι)} {x : ProjTorus ι}
    (hx : x ∈ maxTropHull A) : maxTropHull (insert x A) = maxTropHull A :=
  Set.Subset.antisymm
    (maxTropHull_min (Set.insert_subset hx (subset_maxTropHull A)) (isMaxTropConvex_maxTropHull A))
    (maxTropHull_mono (Set.subset_insert x A))

/-- Union containment criterion for `minTropHull`. -/
theorem minTropHull_union_subset_iff {A B C : Set (ProjTorus ι)} :
    minTropHull (A ∪ B) ⊆ minTropHull C ↔ A ⊆ minTropHull C ∧ B ⊆ minTropHull C :=
  ⟨fun h ↦ ⟨Set.subset_union_left.trans ((subset_minTropHull _).trans h),
      Set.subset_union_right.trans ((subset_minTropHull _).trans h)⟩,
    fun ⟨hA, hB⟩ ↦ minTropHull_min (Set.union_subset hA hB) (isMinTropConvex_minTropHull C)⟩

/-- Union containment criterion for `maxTropHull`. -/
theorem maxTropHull_union_subset_iff {A B C : Set (ProjTorus ι)} :
    maxTropHull (A ∪ B) ⊆ maxTropHull C ↔ A ⊆ maxTropHull C ∧ B ⊆ maxTropHull C :=
  ⟨fun h ↦ ⟨Set.subset_union_left.trans ((subset_maxTropHull _).trans h),
      Set.subset_union_right.trans ((subset_maxTropHull _).trans h)⟩,
    fun ⟨hA, hB⟩ ↦ maxTropHull_min (Set.union_subset hA hB) (isMaxTropConvex_maxTropHull C)⟩

/-- The closed min-tropical segment `[a, b]_min = minTropHull {a, b}` in `ProjTorus ι`. -/
def minTropSeg (a b : ProjTorus ι) : Set (ProjTorus ι) := minTropHull {a, b}

theorem minTropSeg_def (a b : ProjTorus ι) : minTropSeg a b = minTropHull {a, b} := by rfl

/-- The open min-tropical segment `(a, b)_min = minTropSeg a b \ {a, b}` in `ProjTorus ι`. -/
def openMinTropSeg (a b : ProjTorus ι) : Set (ProjTorus ι) := minTropSeg a b \ {a, b}

theorem openMinTropSeg_def (a b : ProjTorus ι) :
    openMinTropSeg a b = minTropSeg a b \ {a, b} := by rfl

/-- The closed max-tropical segment `[a, b]_max = maxTropHull {a, b}` in `ProjTorus ι`. -/
def maxTropSeg (a b : ProjTorus ι) : Set (ProjTorus ι) := maxTropHull {a, b}

theorem maxTropSeg_def (a b : ProjTorus ι) : maxTropSeg a b = maxTropHull {a, b} := by rfl

/-- The open max-tropical segment `(a, b)_max = maxTropSeg a b \ {a, b}` in `ProjTorus ι`. -/
def openMaxTropSeg (a b : ProjTorus ι) : Set (ProjTorus ι) := maxTropSeg a b \ {a, b}

theorem openMaxTropSeg_def (a b : ProjTorus ι) :
    openMaxTropSeg a b = maxTropSeg a b \ {a, b} := by rfl

/-- Symmetry of `minTropSeg`. -/
theorem minTropSeg_comm (a b : ProjTorus ι) : minTropSeg a b = minTropSeg b a := by
  rw [minTropSeg_def, minTropSeg_def, Set.pair_comm]

/-- Symmetry of `openMinTropSeg`. -/
theorem openMinTropSeg_comm (a b : ProjTorus ι) : openMinTropSeg a b = openMinTropSeg b a := by
  rw [openMinTropSeg_def, openMinTropSeg_def, minTropSeg_comm, Set.pair_comm]

/-- Symmetry of `maxTropSeg`. -/
theorem maxTropSeg_comm (a b : ProjTorus ι) : maxTropSeg a b = maxTropSeg b a := by
  rw [maxTropSeg_def, maxTropSeg_def, Set.pair_comm]

/-- Symmetry of `openMaxTropSeg`. -/
theorem openMaxTropSeg_comm (a b : ProjTorus ι) : openMaxTropSeg a b = openMaxTropSeg b a := by
  rw [openMaxTropSeg_def, openMaxTropSeg_def, maxTropSeg_comm, Set.pair_comm]

/-- The left endpoint belongs to `minTropSeg a b`. -/
theorem left_mem_minTropSeg (a b : ProjTorus ι) : a ∈ minTropSeg a b :=
  subset_minTropHull _ (Set.mem_insert a {b})

/-- The right endpoint belongs to `minTropSeg a b`. -/
theorem right_mem_minTropSeg (a b : ProjTorus ι) : b ∈ minTropSeg a b :=
  subset_minTropHull _ (Set.mem_insert_of_mem a (Set.mem_singleton b))

/-- The left endpoint belongs to `maxTropSeg a b`. -/
theorem left_mem_maxTropSeg (a b : ProjTorus ι) : a ∈ maxTropSeg a b :=
  subset_maxTropHull _ (Set.mem_insert a {b})

/-- The right endpoint belongs to `maxTropSeg a b`. -/
theorem right_mem_maxTropSeg (a b : ProjTorus ι) : b ∈ maxTropSeg a b :=
  subset_maxTropHull _ (Set.mem_insert_of_mem a (Set.mem_singleton b))

@[simp] theorem minTropSeg_self (a : ProjTorus ι) : minTropSeg a a = {a} := by simp [minTropSeg_def]

@[simp] theorem maxTropSeg_self (a : ProjTorus ι) : maxTropSeg a a = {a} := by simp [maxTropSeg_def]

@[simp] theorem openMinTropSeg_self (a : ProjTorus ι) : openMinTropSeg a a = ∅ := by
  simp [openMinTropSeg_def]

@[simp] theorem openMaxTropSeg_self (a : ProjTorus ι) : openMaxTropSeg a a = ∅ := by
  simp [openMaxTropSeg_def]

/-- Negation duality `maxTropSeg (-a) (-b) = -minTropSeg a b`. -/
theorem maxTropSeg_neg (a b : ProjTorus ι) : maxTropSeg (-a) (-b) = -minTropSeg a b := by
  rw [maxTropSeg_def, minTropSeg_def, ← maxTropHull_neg, Set.neg_insert, Set.neg_singleton]

/-- Negation duality `minTropSeg (-a) (-b) = -maxTropSeg a b`. -/
theorem minTropSeg_neg (a b : ProjTorus ι) : minTropSeg (-a) (-b) = -maxTropSeg a b := by
  simpa using (congrArg Neg.neg (maxTropSeg_neg (-a) (-b))).symm

/-- A set in `ProjTorus ι` is min-tropically convex iff it contains `minTropSeg a b` for all
`a, b ∈ A`. -/
theorem isMinTropConvex_iff_minTropSeg_subset {A : Set (ProjTorus ι)} :
    IsMinTropConvex A ↔ ∀ a ∈ A, ∀ b ∈ A, minTropSeg a b ⊆ A := by
  refine ⟨fun hA a ha b hb ↦ minTropHull_min (Set.pair_subset ha hb) hA, fun h ↦ ?_⟩
  rw [isMinTropConvex_iff_preimage]; intro x hx y hy c d
  exact h (projTorusMk x) hx (projTorusMk y) hy fun B ⟨hBsub, hBconv⟩ ↦
    (isMinTropConvex_iff_preimage.mp hBconv) (hBsub (Set.mem_insert _ _))
      (hBsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))) c d

/-- A set in `ProjTorus ι` is max-tropically convex iff it contains `maxTropSeg a b` for all
`a, b ∈ A`. -/
theorem isMaxTropConvex_iff_maxTropSeg_subset {A : Set (ProjTorus ι)} :
    IsMaxTropConvex A ↔ ∀ a ∈ A, ∀ b ∈ A, maxTropSeg a b ⊆ A := by
  refine ⟨fun hA a ha b hb ↦ maxTropHull_min (Set.pair_subset ha hb) hA, fun h ↦ ?_⟩
  rw [isMaxTropConvex_iff_preimage]; intro x hx y hy c d
  exact h (projTorusMk x) hx (projTorusMk y) hy fun B ⟨hBsub, hBconv⟩ ↦
    (isMaxTropConvex_iff_preimage.mp hBconv) (hBsub (Set.mem_insert _ _))
      (hBsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))) c d

end TropicalConvexSetsAndHulls

section SegmentFormula

variable {ι : Type*} [Finite ι] [Nonempty ι]

private lemma real_min_shift (s t c₁ d₁ c₂ d₂ a b : ℝ) :
    min (min (s + c₁) (t + d₁) + a) (min (s + c₂) (t + d₂) + b) =
      min (s + min (c₁ + a) (c₂ + b)) (t + min (d₁ + a) (d₂ + b)) := by
  simp only [min_def]; split_ifs <;> linarith

/-- Two-point representative formula for `minTropSeg` on finite nonempty index types. -/
theorem mem_minTropSeg_projTorusMk_iff {x y : ι → ℝ} {u : ProjTorus ι} :
    u ∈ minTropSeg (projTorusMk x) (projTorusMk y) ↔
      ∃ c d : ℝ, u = projTorusMk ((x + c • (1 : ι → ℝ)) ⊓ (y + d • (1 : ι → ℝ))) := by
  cases nonempty_fintype ι
  set K : Set (ι → ℝ) := {z | ∃ c d : ℝ, z = (x + c • (1 : ι → ℝ)) ⊓ (y + d • (1 : ι → ℝ))}
  have hK : IsMinTropCone K := by
    rintro z₁ ⟨c₁, d₁, rfl⟩ z₂ ⟨c₂, d₂, rfl⟩ a b
    refine ⟨min (c₁ + a) (c₂ + b), min (d₁ + a) (d₂ + b), funext fun i ↦ ?_⟩
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact real_min_shift (x i) (y i) c₁ d₁ c₂ d₂ a b
  have hx_mem : projTorusMk x ∈ projTorusMk '' K := by
    set d : ℝ := Finset.univ.sup' Finset.univ_nonempty (x - y)
    refine ⟨(x + (0 : ℝ) • (1 : ι → ℝ)) ⊓ (y + d • (1 : ι → ℝ)), ⟨0, d, rfl⟩, congrArg _ ?_⟩
    ext i; have hle : x i - y i ≤ d := Finset.le_sup' (x - y) (Finset.mem_univ i)
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      add_zero, inf_eq_left]; linarith
  have hy_mem : projTorusMk y ∈ projTorusMk '' K := by
    set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (y - x)
    refine ⟨(x + c • (1 : ι → ℝ)) ⊓ (y + (0 : ℝ) • (1 : ι → ℝ)), ⟨c, 0, rfl⟩, congrArg _ ?_⟩
    ext i; have hle : y i - x i ≤ c := Finset.le_sup' (y - x) (Finset.mem_univ i)
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      add_zero, inf_eq_right]; linarith
  refine ⟨fun hu ↦ ?_, fun ⟨c, d, hEq⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨c, d, rfl⟩, rfl⟩ :=
      minTropHull_min (Set.pair_subset hx_mem hy_mem) ⟨K, hK, rfl⟩ hu
    exact ⟨c, d, rfl⟩
  · rw [hEq]; exact fun B ⟨hBsub, hBconv⟩ ↦ (isMinTropConvex_iff_preimage.mp hBconv)
      (hBsub (Set.mem_insert _ _)) (hBsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))) c d

/-- Two-point representative formula for `maxTropSeg` on finite nonempty index types. -/
theorem mem_maxTropSeg_projTorusMk_iff {x y : ι → ℝ} {u : ProjTorus ι} :
    u ∈ maxTropSeg (projTorusMk x) (projTorusMk y) ↔
      ∃ c d : ℝ, u = projTorusMk ((x + c • (1 : ι → ℝ)) ⊔ (y + d • (1 : ι → ℝ))) := by
  have hneg : u ∈ maxTropSeg (projTorusMk x) (projTorusMk y) ↔
      -u ∈ minTropSeg (projTorusMk (-x)) (projTorusMk (-y)) := by
    rw [map_neg, map_neg, minTropSeg_neg, Set.mem_neg, neg_neg]
  rw [hneg, mem_minTropSeg_projTorusMk_iff]
  refine ⟨fun ⟨c, d, hEq⟩ ↦ ⟨-c, -d, ?_⟩, fun ⟨c, d, hEq⟩ ↦ ⟨-c, -d, ?_⟩⟩
  · have h1 := congrArg Neg.neg hEq
    rwa [neg_neg, ← map_neg, neg_shift_inf_eq, neg_neg, neg_neg] at h1
  · rw [hEq, ← map_neg, neg_shift_sup_eq]

end SegmentFormula

/-! ### 3. Tropical Sectors, Exposed Points, Hyperplanes, and Joswig's Sector Characterization -/

section SectorsGeneral

variable {ι : Type*}

/-- The closed `i`-th min-tropical sector at `0` in `ProjTorus ι`. -/
def minSector (i : ι) : Set (ProjTorus ι) :=
  {u | ∃ x : ι → ℝ, projTorusMk x = u ∧ ∀ j, x i ≤ x j}

theorem minSector_def (i : ι) :
    minSector i = {u | ∃ x : ι → ℝ, projTorusMk x = u ∧ ∀ j, x i ≤ x j} := by rfl

/-- Representative characterization of `minSector i`. -/
theorem projTorusMk_mem_minSector_iff {x : ι → ℝ} {i : ι} :
    projTorusMk x ∈ minSector i ↔ ∀ j, x i ≤ x j := by
  refine ⟨fun ⟨y, hyx, hle⟩ j ↦ ?_, fun h ↦ ⟨x, rfl, h⟩⟩
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hyx
  have hj := hle j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj
  linarith

/-- The closed `i`-th max-tropical sector at `0` in `ProjTorus ι`. -/
def maxSector (i : ι) : Set (ProjTorus ι) :=
  {u | ∃ x : ι → ℝ, projTorusMk x = u ∧ ∀ j, x j ≤ x i}

theorem maxSector_def (i : ι) :
    maxSector i = {u | ∃ x : ι → ℝ, projTorusMk x = u ∧ ∀ j, x j ≤ x i} := by rfl

/-- Representative characterization of `maxSector i`. -/
theorem projTorusMk_mem_maxSector_iff {x : ι → ℝ} {i : ι} :
    projTorusMk x ∈ maxSector i ↔ ∀ j, x j ≤ x i := by
  refine ⟨fun ⟨y, hyx, hle⟩ j ↦ ?_, fun h ↦ ⟨x, rfl, h⟩⟩
  obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp hyx
  have hj := hle j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj
  linarith

@[simp] theorem maxSector_eq_neg_minSector (i : ι) : maxSector i = -minSector i := by
  ext u; obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  rw [projTorusMk_mem_maxSector_iff, Set.mem_neg, ← map_neg, projTorusMk_mem_minSector_iff]
  exact forall_congr' fun _ ↦ neg_le_neg_iff.symm

/-- The origin `0` belongs to `minSector i`. -/
theorem zero_mem_minSector (i : ι) : (0 : ProjTorus ι) ∈ minSector i :=
  ⟨0, map_zero projTorusMk, fun _ ↦ le_rfl⟩

/-- The origin `0` belongs to `maxSector i`. -/
theorem zero_mem_maxSector (i : ι) : (0 : ProjTorus ι) ∈ maxSector i :=
  ⟨0, map_zero projTorusMk, fun _ ↦ le_rfl⟩

/-- Every sector `minSector i` is closed in `ProjTorus ι`. -/
theorem isClosed_minSector (i : ι) : IsClosed (minSector i) := by
  rw [← (constLine ι).isQuotientMap_mkQ.isClosed_preimage]
  have hEq : (constLine ι).mkQ ⁻¹' minSector i = ⋂ j : ι, {x : ι → ℝ | x i ≤ x j} := by
    ext x; simp [← projTorusMk_def, projTorusMk_mem_minSector_iff]
  rw [hEq]; exact isClosed_iInter fun j ↦ isClosed_le (continuous_apply i) (continuous_apply j)

/-- Every sector `maxSector i` is closed in `ProjTorus ι`. -/
theorem isClosed_maxSector (i : ι) : IsClosed (maxSector i) := by
  rw [maxSector_eq_neg_minSector]; exact (isClosed_minSector i).neg

/-- Every sector `minSector i` is min-tropically convex. -/
theorem isMinTropConvex_minSector (i : ι) : IsMinTropConvex (minSector i) := by
  rw [isMinTropConvex_iff_preimage]; intro x hx y hy a b
  rw [Set.mem_preimage, projTorusMk_mem_minSector_iff] at hx hy ⊢; intro j
  simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact inf_le_inf (by linarith [hx j]) (by linarith [hy j])

/-- Every sector `minSector i` is max-tropically convex. -/
theorem isMaxTropConvex_minSector (i : ι) : IsMaxTropConvex (minSector i) := by
  rw [isMaxTropConvex_iff_preimage]; intro x hx y hy a b
  rw [Set.mem_preimage, projTorusMk_mem_minSector_iff] at hx hy ⊢; intro j
  simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact sup_le_sup (by linarith [hx j]) (by linarith [hy j])

/-- Every sector `maxSector i` is min-tropically convex. -/
theorem isMinTropConvex_maxSector (i : ι) : IsMinTropConvex (maxSector i) := by
  rw [maxSector_eq_neg_minSector, isMinTropConvex_neg_iff]; exact isMaxTropConvex_minSector i

/-- Every sector `maxSector i` is max-tropically convex. -/
theorem isMaxTropConvex_maxSector (i : ι) : IsMaxTropConvex (maxSector i) := by
  rw [maxSector_eq_neg_minSector, isMaxTropConvex_neg_iff]; exact isMinTropConvex_minSector i

/-- A point `a` is `i`-exposed in `A ⊆ ProjTorus ι` if `(a + minSector i) ∩ A = {a}`. -/
def IsCoordExposed (A : Set (ProjTorus ι)) (i : ι) (a : ProjTorus ι) : Prop :=
  (({a} : Set (ProjTorus ι)) + minSector i) ∩ A = {a}

theorem isCoordExposed_def (A : Set (ProjTorus ι)) (i : ι) (a : ProjTorus ι) :
    IsCoordExposed A i a = ((({a} : Set (ProjTorus ι)) + minSector i) ∩ A = {a}) := by rfl

theorem isCoordExposed_iff {A : Set (ProjTorus ι)} {i : ι} {a : ProjTorus ι} :
    IsCoordExposed A i a ↔ a ∈ A ∧ ∀ b ∈ A, b - a ∈ minSector i → b = a := by
  rw [isCoordExposed_def]
  refine ⟨fun h ↦ ?_, fun ⟨ha, huniq⟩ ↦ Set.Subset.antisymm ?_ ?_⟩
  · have ha : a ∈ (({a} : Set (ProjTorus ι)) + minSector i) ∩ A := by
      rw [h]; exact Set.mem_singleton a
    refine ⟨ha.2, fun b hb hba ↦ ?_⟩
    have hmem : b ∈ (({a} : Set (ProjTorus ι)) + minSector i) ∩ A :=
      ⟨by rw [Set.singleton_add]; exact ⟨b - a, hba, add_sub_cancel a b⟩, hb⟩
    rwa [h, Set.mem_singleton_iff] at hmem
  · rintro b ⟨hbS, hbA⟩; rw [Set.singleton_add] at hbS; obtain ⟨u, hu, rfl⟩ := hbS
    exact Set.mem_singleton_iff.mpr (huniq (a + u) hbA (by simpa using hu))
  · rw [Set.singleton_subset_iff, Set.singleton_add]
    exact ⟨⟨0, zero_mem_minSector i, add_zero a⟩, ha⟩

/-- A point `a` is exposed in `A ⊆ ProjTorus ι` if it is `i`-exposed in `A` for some `i : ι`. -/
def IsExposed (A : Set (ProjTorus ι)) (a : ProjTorus ι) : Prop := ∃ i : ι, IsCoordExposed A i a

theorem isExposed_def (A : Set (ProjTorus ι)) (a : ProjTorus ι) :
    IsExposed A a = (∃ i : ι, IsCoordExposed A i a) := by rfl

theorem isExposed_iff {A : Set (ProjTorus ι)} {a : ProjTorus ι} :
    IsExposed A a ↔ ∃ i : ι, IsCoordExposed A i a := Iff.rfl

private lemma joswig_min_cone_step {A : Set (ProjTorus ι)} {y z : ι → ℝ} {c d : ℝ} {i : ι}
    (hyi : ∃ a ∈ A, projTorusMk y - a ∈ maxSector i) (hle : y i + c ≤ z i + d) :
    ∃ a ∈ A, projTorusMk ((y + c • (1 : ι → ℝ)) ⊓ (z + d • (1 : ι → ℝ))) - a ∈ maxSector i := by
  obtain ⟨a, haA, hya⟩ := hyi; obtain ⟨a', rfl⟩ := projTorusMk_surjective a
  rw [← map_sub, projTorusMk_mem_maxSector_iff] at hya
  refine ⟨projTorusMk a', haA, ?_⟩
  rw [← map_sub, projTorusMk_mem_maxSector_iff]; intro j
  have hyj := hya j
  simp only [Pi.sub_apply, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one] at hyj ⊢
  linarith [min_eq_left hle, min_le_left (y j + c) (z j + d)]

end SectorsGeneral

section SectorsCanonCoord

variable {ι : Type*} [Fintype ι] [Nonempty ι]

@[simp, grind =] theorem mem_minSector_iff_canonCoord {u : ProjTorus ι} {i : ι} :
    u ∈ minSector i ↔ canonCoord u i = 0 := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  rw [projTorusMk_mem_minSector_iff, canonCoord_projTorusMk]
  exact ⟨fun h ↦ by linarith [Finset.le_inf' Finset.univ_nonempty x fun j _ ↦ h j,
      Finset.inf'_le x (Finset.mem_univ i)],
    fun h j ↦ by linarith [Finset.inf'_le x (Finset.mem_univ j)]⟩

/-- Canonical-coordinate characterization of `maxSector i`. -/
@[grind =] theorem mem_maxSector_iff_canonCoord {u : ProjTorus ι} {i : ι} :
    u ∈ maxSector i ↔ canonCoord (-u) i = 0 := by simp

private lemma exists_openMinTropSeg_zero {A₀ : Set (ProjTorus ι)} (hA₀ : IsMinTropConvex A₀)
    (hv : ∀ i : ι, ∃ b ∈ A₀, b ≠ 0 ∧ canonCoord b i = 0) :
    ∃ p ∈ A₀, ∃ q ∈ A₀, (0 : ProjTorus ι) ∈ openMinTropSeg p q := by
  classical
  choose b hb_mem hb_ne hb_zero using hv
  set y : ι → ι → ℝ := fun i ↦ canonCoord (b i)
  have hy_cone : ∀ i : ι, y i ∈ projTorusMk ⁻¹' A₀ := fun i ↦ by simpa [y] using hb_mem i
  have hK : IsMinTropCone (projTorusMk ⁻¹' A₀) := isMinTropConvex_iff_preimage.mp hA₀
  have hdesc : ∀ (k : ℕ) (u : ι → ℝ), u ∈ projTorusMk ⁻¹' A₀ →
      (∀ j, 0 ≤ u j) → (∃ j, u j = 0) → u ≠ 0 →
      Fintype.card ι - (Finset.univ.filter fun j ↦ u j = 0).card ≤ k →
      ∃ p ∈ A₀, ∃ q ∈ A₀, (0 : ProjTorus ι) ∈ openMinTropSeg p q := by
    intro k; induction k with
    | zero =>
      intro u _ _ _ hu_ne hcard
      have hex : ∃ i : ι, u i ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hlt : (Finset.univ.filter fun j ↦ u j = 0).card < Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦
          hi ((Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2)⟩
      omega
    | succ k ih =>
      intro u huK hu_nonneg hu_zero hu_ne hcard
      have hex : ∃ i : ι, u i ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      set w : ι → ℝ := u ⊓ y i
      have hwK : w ∈ projTorusMk ⁻¹' A₀ := hK.inf_mem huK (hy_cone i)
      have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ le_inf (hu_nonneg j) (canonCoord_nonneg (b i) j)
      have hwi : w i = 0 := by
        simp only [w, y, Pi.inf_apply, hb_zero i, inf_eq_right.mpr (hu_nonneg i)]
      rcases eq_or_ne w 0 with hw0 | hw_ne
      · have hu_ob : u ∈ orthantBoundary ι := mem_orthantBoundary_iff.mpr ⟨hu_nonneg, hu_zero⟩
        have hp_ne : projTorusMk u ≠ 0 := fun hp0 ↦
          hu_ne ((canonCoord_projTorusMk_eq_self hu_ob).symm.trans (canonCoord_eq_zero_iff.mpr hp0))
        refine ⟨projTorusMk u, huK, b i, hb_mem i, ?_, by simp [hp_ne.symm, (hb_ne i).symm]⟩
        rw [← projTorusMk_canonCoord (b i), mem_minTropSeg_projTorusMk_iff]
        exact ⟨0, 0, by simpa [w, y] using (congrArg projTorusMk hw0).symm⟩
      · refine ih w hwK hw_nonneg ⟨i, hwi⟩ hw_ne ?_
        have hlt : (Finset.univ.filter fun j ↦ u j = 0).card <
            (Finset.univ.filter fun j ↦ w j = 0).card := by
          refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ hi ((Finset.mem_filter.mp
            (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩))).2)⟩
          have hj0 : u j = 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          simp only [w, y, Pi.inf_apply, hj0, inf_eq_left.mpr (canonCoord_nonneg (b i) j)]
        omega
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hy0_ne : y i₀ ≠ 0 := fun h0 ↦ hb_ne i₀ (canonCoord_eq_zero_iff.mp h0)
  exact hdesc (Fintype.card ι) (y i₀) (hy_cone i₀) (canonCoord_nonneg (b i₀))
    ⟨i₀, hb_zero i₀⟩ hy0_ne (Nat.sub_le _ _)

end SectorsCanonCoord

section ExposedAndJoswigFinite

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- Every non-exposed point of a min-tropically convex set `A ⊆ ProjTorus ι` lies in the open
min-tropical segment between two points of `A`. -/
theorem exists_mem_openMinTropSeg_of_not_isExposed {A : Set (ProjTorus ι)} {a : ProjTorus ι}
    (hA : IsMinTropConvex A) (ha : a ∈ A) (hnot : ¬IsExposed A a) :
    ∃ p ∈ A, ∃ q ∈ A, a ∈ openMinTropSeg p q := by
  cases nonempty_fintype ι
  set A₀ : Set (ProjTorus ι) := ((-a) + ·) '' A
  have hv : ∀ i : ι, ∃ b ∈ A₀, b ≠ 0 ∧ canonCoord b i = 0 := by
    intro i
    have hnot_i : ¬IsCoordExposed A i a := fun hi ↦ hnot ⟨i, hi⟩
    rw [isCoordExposed_iff, not_and, not_forall] at hnot_i
    obtain ⟨c, hc⟩ := hnot_i ha; push Not at hc; obtain ⟨hcA, hca_sec, hca_ne⟩ := hc
    refine ⟨-a + c, ⟨c, hcA, rfl⟩, fun h0 ↦ hca_ne ?_, ?_⟩
    · have h1 := congrArg (a + ·) h0; simpa using h1
    · rw [show -a + c = c - a by abel]; exact mem_minSector_iff_canonCoord.mp hca_sec
  obtain ⟨_, ⟨p, hpA, rfl⟩, _, ⟨q, hqA, rfl⟩, h0_seg, h0_end⟩ :=
    exists_openMinTropSeg_zero (hA.image_add_left (-a)) hv
  refine ⟨p, hpA, q, hqA, ?_, fun ha_end ↦ ?_⟩
  · have himg : (a + ·) '' minTropSeg (-a + p) (-a + q) = minTropSeg p q := by
      rw [minTropSeg_def, minTropSeg_def, ← minTropHull_image_add_left, Set.image_insert_eq,
        Set.image_singleton]
      congr 1; simp [add_neg_cancel_left]
    rw [← himg]; exact ⟨0, h0_seg, add_zero a⟩
  · rcases ha_end with rfl | rfl <;> exact h0_end (by simp)

/-- Joswig's sector characterization of `minTropHull`: `x ∈ minTropHull A` if and only if for
every `i : ι` there exists `a ∈ A` such that `x - a ∈ maxSector i`. -/
theorem mem_minTropHull_iff_forall_exists_maxSector {A : Set (ProjTorus ι)} {x : ProjTorus ι} :
    x ∈ minTropHull A ↔ ∀ i : ι, ∃ a ∈ A, x - a ∈ maxSector i := by
  cases nonempty_fintype ι
  set S : Set (ProjTorus ι) := {u | ∀ i : ι, ∃ a ∈ A, u - a ∈ maxSector i}
  have hAS : A ⊆ S := fun a ha i ↦ ⟨a, ha, by simp⟩
  have hS_conv : IsMinTropConvex S := by
    rw [isMinTropConvex_iff_preimage]; intro y hy z hz c d i
    rcases le_total (y i + c) (z i + d) with hle | hle
    · exact joswig_min_cone_step (hy i) hle
    · rw [inf_comm]; exact joswig_min_cone_step (hz i) hle
  refine ⟨fun hx ↦ minTropHull_min hAS hS_conv hx, fun hx ↦ ?_⟩
  choose a haA hxa using hx
  obtain ⟨x', rfl⟩ := projTorusMk_surjective x
  set y : ι → ι → ℝ := fun i ↦ canonCoord (a i)
  set c : ι → ℝ := fun i ↦ x' i - y i i
  have hsec : ∀ i j : ι, x' j ≤ y i j + c i := by
    intro i j; have hi := hxa i
    rw [← projTorusMk_canonCoord (a i), ← map_sub, projTorusMk_mem_maxSector_iff] at hi
    have hij := hi j; simp only [Pi.sub_apply] at hij
    linarith [show c i = x' i - canonCoord (a i) i from rfl]
  have hEq : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ y i + (c i) • (1 : ι → ℝ)) = x' := by
    ext j; rw [Finset.inf'_apply]
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by simpa using hsec i j)
    exact (Finset.inf'_le (fun i ↦ (y i + (c i) • (1 : ι → ℝ)) j)
      (Finset.mem_univ j)).trans_eq (by simp [c])
  have hK : IsMinTropCone (projTorusMk ⁻¹' minTropHull A) :=
    isMinTropConvex_iff_preimage.mp (isMinTropConvex_minTropHull A)
  change x' ∈ projTorusMk ⁻¹' minTropHull A; rw [← hEq]
  refine hK.finset_inf'_mem Finset.univ Finset.univ_nonempty fun i _ ↦ hK.add_smul_one_mem ?_ (c i)
  change projTorusMk (canonCoord (a i)) ∈ minTropHull A
  rw [projTorusMk_canonCoord]; exact subset_minTropHull A (haA i)

/-- Joswig's sector characterization of `maxTropHull`: `x ∈ maxTropHull A` if and only if for
every `i : ι` there exists `a ∈ A` such that `x - a ∈ minSector i`. -/
theorem mem_maxTropHull_iff_forall_exists_minSector {A : Set (ProjTorus ι)} {x : ProjTorus ι} :
    x ∈ maxTropHull A ↔ ∀ i : ι, ∃ a ∈ A, x - a ∈ minSector i := by
  have hneg : x ∈ maxTropHull A ↔ -x ∈ minTropHull (-A) := by
    rw [minTropHull_neg, Set.mem_neg, neg_neg]
  rw [hneg, mem_minTropHull_iff_forall_exists_maxSector]
  refine forall_congr' fun i ↦ ⟨fun ⟨b, hb, hxb⟩ ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ ?_⟩
  · refine ⟨-b, Set.mem_neg.mp hb, ?_⟩
    rw [maxSector_eq_neg_minSector, Set.mem_neg] at hxb; convert hxb using 1; abel
  · refine ⟨-a, Set.mem_neg.mpr (by rw [neg_neg]; exact ha), ?_⟩
    rw [maxSector_eq_neg_minSector, Set.mem_neg]; convert hxa using 1; abel

end ExposedAndJoswigFinite

section HyperplanesAndJoswigCanonCoord

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical-coordinate formulation of Joswig's sector characterization of `maxTropHull`. -/
theorem mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero {A : Set (ProjTorus ι)}
    {x : ProjTorus ι} :
    x ∈ maxTropHull A ↔ ∀ i : ι, ∃ a ∈ A, canonCoord (x - a) i = 0 := by
  simp_rw [mem_maxTropHull_iff_forall_exists_minSector, mem_minSector_iff_canonCoord]

/-- The min-tropical hyperplane with apex `v : ProjTorus ι`. -/
def minHyperplane (v : ProjTorus ι) : Set (ProjTorus ι) :=
  {x | ∃ i j : ι, i ≠ j ∧ canonCoord (x - v) i = 0 ∧ canonCoord (x - v) j = 0}

theorem minHyperplane_def (v : ProjTorus ι) :
    minHyperplane v =
      {x | ∃ i j : ι, i ≠ j ∧ canonCoord (x - v) i = 0 ∧ canonCoord (x - v) j = 0} := by rfl

theorem mem_minHyperplane_iff {v x : ProjTorus ι} :
    x ∈ minHyperplane v ↔
      ∃ i j : ι, i ≠ j ∧ canonCoord (x - v) i = 0 ∧ canonCoord (x - v) j = 0 := Iff.rfl

/-- The max-tropical hyperplane with apex `v : ProjTorus ι`. -/
def maxHyperplane (v : ProjTorus ι) : Set (ProjTorus ι) :=
  {x | ∃ i j : ι, i ≠ j ∧ canonCoord (v - x) i = 0 ∧ canonCoord (v - x) j = 0}

theorem maxHyperplane_def (v : ProjTorus ι) :
    maxHyperplane v =
      {x | ∃ i j : ι, i ≠ j ∧ canonCoord (v - x) i = 0 ∧ canonCoord (v - x) j = 0} := by rfl

theorem mem_maxHyperplane_iff {v x : ProjTorus ι} :
    x ∈ maxHyperplane v ↔
      ∃ i j : ι, i ≠ j ∧ canonCoord (v - x) i = 0 ∧ canonCoord (v - x) j = 0 := Iff.rfl

/-- Negation duality `maxHyperplane v = -minHyperplane (-v)`. -/
theorem maxHyperplane_eq_neg_minHyperplane (v : ProjTorus ι) :
    maxHyperplane v = -minHyperplane (-v) := by
  ext x
  simp [mem_maxHyperplane_iff, mem_minHyperplane_iff, Set.mem_neg, show -x - -v = v - x by abel]

/-- Every min-tropical hyperplane `minHyperplane v` is closed in `ProjTorus ι`. -/
theorem isClosed_minHyperplane (v : ProjTorus ι) : IsClosed (minHyperplane v) := by
  have hEq : minHyperplane v =
      ⋃ (i : ι) (j : ι) (_ : i ≠ j),
        ({x : ProjTorus ι | canonCoord (x - v) i = 0} ∩
          {x : ProjTorus ι | canonCoord (x - v) j = 0}) := by
    ext x
    simp only [mem_minHyperplane_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
  rw [hEq]
  refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq
      ((continuous_apply i).comp (continuous_canonCoord.comp (continuous_id.sub continuous_const)))
      continuous_const
  · exact isClosed_eq
      ((continuous_apply j).comp (continuous_canonCoord.comp (continuous_id.sub continuous_const)))
      continuous_const

/-- Every max-tropical hyperplane `maxHyperplane v` is closed in `ProjTorus ι`. -/
theorem isClosed_maxHyperplane (v : ProjTorus ι) : IsClosed (maxHyperplane v) := by
  rw [maxHyperplane_eq_neg_minHyperplane]; exact (isClosed_minHyperplane (-v)).neg

private lemma minHyperplane_cone_aux {x y : ι → ℝ} {a b : ℝ} {i₁ i₂ : ι} (hi_ne : i₁ ≠ i₂)
    (hxi₁ : canonCoord (projTorusMk x) i₁ = 0) (hxi₂ : canonCoord (projTorusMk x) i₂ = 0)
    (hle : Finset.univ.inf' Finset.univ_nonempty x + a ≤
      Finset.univ.inf' Finset.univ_nonempty y + b) :
    ∃ u₁ u₂ : ι, u₁ ≠ u₂ ∧
      canonCoord (projTorusMk ((x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ)))) u₁ = 0 ∧
      canonCoord (projTorusMk ((x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ)))) u₂ = 0 := by
  set mx : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  set z : ι → ℝ := (x + a • (1 : ι → ℝ)) ⊓ (y + b • (1 : ι → ℝ))
  have hz_apply : ∀ k, z k = min (x k + a) (y k + b) := fun k ↦ by simp [z]
  rw [canonCoord_projTorusMk] at hxi₁ hxi₂
  have hxi₁' : x i₁ = mx := sub_eq_zero.mp hxi₁
  have hxi₂' : x i₂ = mx := sub_eq_zero.mp hxi₂
  have hz_lb : ∀ k : ι, mx + a ≤ z k := fun k ↦ by
    rw [hz_apply k, le_inf_iff]
    exact ⟨by linarith [Finset.inf'_le x (Finset.mem_univ k)],
      by linarith [Finset.inf'_le y (Finset.mem_univ k)]⟩
  have hz_i₁ : z i₁ = mx + a := le_antisymm
    ((hz_apply i₁).trans_le (by rw [hxi₁']; exact min_le_left _ _)) (hz_lb i₁)
  have hz_i₂ : z i₂ = mx + a := le_antisymm
    ((hz_apply i₂).trans_le (by rw [hxi₂']; exact min_le_left _ _)) (hz_lb i₂)
  have hinf : Finset.univ.inf' Finset.univ_nonempty z = mx + a := le_antisymm
    ((Finset.inf'_le z (Finset.mem_univ i₁)).trans_eq hz_i₁)
    (Finset.le_inf' Finset.univ_nonempty z fun k _ ↦ hz_lb k)
  exact ⟨i₁, i₂, hi_ne, by simp [canonCoord_projTorusMk, hz_i₁, hinf],
    by simp [canonCoord_projTorusMk, hz_i₂, hinf]⟩

/-- Every min-tropical hyperplane `minHyperplane v` is min-tropically convex. -/
theorem isMinTropConvex_minHyperplane (v : ProjTorus ι) : IsMinTropConvex (minHyperplane v) := by
  have htrans : minHyperplane v = (v + ·) '' minHyperplane 0 := by
    ext x
    exact ⟨fun hx ↦ ⟨x - v, by simpa [mem_minHyperplane_iff] using hx, add_sub_cancel v x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [mem_minHyperplane_iff] using hy⟩
  rw [htrans]; refine IsMinTropConvex.image_add_left ?_ v
  rw [isMinTropConvex_iff_preimage]; intro x hx y hy a b
  rw [Set.mem_preimage, mem_minHyperplane_iff, sub_zero] at hx hy ⊢
  obtain ⟨i₁, i₂, hi_ne, hxi₁, hxi₂⟩ := hx; obtain ⟨j₁, j₂, hj_ne, hyj₁, hyj₂⟩ := hy
  rcases le_total (Finset.univ.inf' Finset.univ_nonempty x + a)
      (Finset.univ.inf' Finset.univ_nonempty y + b) with hle | hle
  · exact minHyperplane_cone_aux hi_ne hxi₁ hxi₂ hle
  · rw [inf_comm]; exact minHyperplane_cone_aux hj_ne hyj₁ hyj₂ hle

/-- Every max-tropical hyperplane `maxHyperplane v` is max-tropically convex. -/
theorem isMaxTropConvex_maxHyperplane (v : ProjTorus ι) : IsMaxTropConvex (maxHyperplane v) := by
  rw [maxHyperplane_eq_neg_minHyperplane, isMaxTropConvex_neg_iff]
  exact isMinTropConvex_minHyperplane (-v)

end HyperplanesAndJoswigCanonCoord

/-! ### 4. Box Polytropes and Oriented `asymDist`-Geodesic Segments -/

section BoxPolytropes

variable {ι : Type*}

/-- The box polytrope `projTorusMk '' Set.Icc a b` associated to `a, b : ι → ℝ`. -/
def boxPolytrope (a b : ι → ℝ) : Set (ProjTorus ι) := projTorusMk '' Set.Icc a b

theorem boxPolytrope_def (a b : ι → ℝ) : boxPolytrope a b = projTorusMk '' Set.Icc a b := by rfl

/-- Every box polytrope `boxPolytrope a b` is min-tropically convex. -/
theorem isMinTropConvex_boxPolytrope (a b : ι → ℝ) : IsMinTropConvex (boxPolytrope a b) := by
  rw [isMinTropConvex_iff_preimage]
  rintro x' ⟨x, hx, hxx'⟩ y' ⟨y, hy, hyy'⟩ c d
  obtain ⟨rx, rfl⟩ := projTorusMk_eq_iff.mp hxx'.symm
  obtain ⟨ry, rfl⟩ := projTorusMk_eq_iff.mp hyy'.symm
  set s : ℝ := rx + c; set t : ℝ := ry + d; set m : ℝ := min s t
  set z : ι → ℝ := ((x + s • (1 : ι → ℝ)) ⊓ (y + t • (1 : ι → ℝ))) - m • (1 : ι → ℝ)
  have hz_apply : ∀ j, z j = min (x j + s) (y j + t) - m := fun j ↦ by simp [z]
  have hproj : projTorusMk ((x + rx • (1 : ι → ℝ) + c • (1 : ι → ℝ)) ⊓
      (y + ry • (1 : ι → ℝ) + d • (1 : ι → ℝ))) = projTorusMk z := by
    have hshift : (x + rx • (1 : ι → ℝ) + c • (1 : ι → ℝ)) ⊓
        (y + ry • (1 : ι → ℝ) + d • (1 : ι → ℝ)) =
        (x + s • (1 : ι → ℝ)) ⊓ (y + t • (1 : ι → ℝ)) := by ext j; simp [s, t, add_assoc]
    rw [hshift, ← projTorusMk_sub_smul_one _ m]
  change projTorusMk _ ∈ boxPolytrope a b; rw [hproj]
  refine ⟨z, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
  · rw [hz_apply j, le_sub_iff_add_le, le_inf_iff]
    exact ⟨by linarith [min_le_left s t, hx.1 j], by linarith [min_le_right s t, hy.1 j]⟩
  · rw [hz_apply j]; rcases le_total s t with hst | hts
    · linarith [min_eq_left hst, min_le_left (x j + s) (y j + t), hx.2 j]
    · linarith [min_eq_right hts, min_le_right (x j + s) (y j + t), hy.2 j]

/-- Every box polytrope `boxPolytrope a b` is max-tropically convex. -/
theorem isMaxTropConvex_boxPolytrope (a b : ι → ℝ) : IsMaxTropConvex (boxPolytrope a b) := by
  rw [← isMinTropConvex_neg_iff]
  have hneg : -boxPolytrope a b = boxPolytrope (-b) (-a) := by
    rw [boxPolytrope_def, boxPolytrope_def, ← Set.neg_Icc]; ext u
    simp only [Set.mem_neg, Set.mem_image]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ ?_, fun ⟨y, hy, hyu⟩ ↦ ⟨-y, Set.mem_neg.mp hy, by rw [map_neg, hyu]⟩⟩
    have hx' : -x ∈ -Set.Icc a b := Set.mem_neg.mpr (by rw [neg_neg]; exact hx)
    exact ⟨-x, hx', by rw [map_neg, hxu, neg_neg]⟩
  rw [hneg]; exact isMinTropConvex_boxPolytrope (-b) (-a)

/-- Every box polytrope `boxPolytrope a b` is convex in the real vector space `ProjTorus ι`. -/
theorem convex_boxPolytrope (a b : ι → ℝ) : Convex ℝ (boxPolytrope a b) :=
  (convex_Icc a b).linear_image projTorusMk

/-- Every box polytrope `boxPolytrope a b` is compact in `ProjTorus ι`. -/
theorem isCompact_boxPolytrope (a b : ι → ℝ) : IsCompact (boxPolytrope a b) := by
  have hIcc : Set.Icc a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
    ext x; simp [Pi.le_def]
  rw [boxPolytrope_def, hIcc]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_projTorusMk

/-- Every box polytrope `boxPolytrope a b` is closed in `ProjTorus ι`. -/
theorem isClosed_boxPolytrope (a b : ι → ℝ) : IsClosed (boxPolytrope a b) :=
  (isCompact_boxPolytrope a b).isClosed

end BoxPolytropes

section GeodesicSegments

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The oriented `asymDist`-geodesic segment from `a` to `b` in `ProjTorus ι`. -/
def geodesicSeg (a b : ProjTorus ι) : Set (ProjTorus ι) :=
  {x | asymDist a x + asymDist x b = asymDist a b}

theorem geodesicSeg_def (a b : ProjTorus ι) :
    geodesicSeg a b = {x | asymDist a x + asymDist x b = asymDist a b} := by rfl

theorem mem_geodesicSeg_iff {a b x : ProjTorus ι} :
    x ∈ geodesicSeg a b ↔ asymDist a x + asymDist x b = asymDist a b := Iff.rfl

/-- The starting point `a` belongs to `geodesicSeg a b`. -/
theorem left_mem_geodesicSeg (a b : ProjTorus ι) : a ∈ geodesicSeg a b := by
  rw [mem_geodesicSeg_iff, asymDist_self, zero_add]

/-- The target point `b` belongs to `geodesicSeg a b`. -/
theorem right_mem_geodesicSeg (a b : ProjTorus ι) : b ∈ geodesicSeg a b := by
  rw [mem_geodesicSeg_iff, asymDist_self, add_zero]

@[simp] theorem geodesicSeg_self (a : ProjTorus ι) : geodesicSeg a a = {a} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr (left_mem_geodesicSeg a a))
  rw [mem_geodesicSeg_iff, asymDist_self] at hx
  exact (asymDist_eq_zero_iff.mp
    (le_antisymm (by linarith [asymDist_nonneg x a]) (asymDist_nonneg a x))).symm

/-- Right translation equivariance of `geodesicSeg`. -/
theorem geodesicSeg_add_right (a b c : ProjTorus ι) :
    geodesicSeg (a + c) (b + c) = geodesicSeg a b + ({c} : Set (ProjTorus ι)) := by
  ext x; rw [Set.add_singleton, Set.mem_image]
  refine ⟨fun hx ↦ ⟨x - c, ?_, sub_add_cancel x c⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · rw [mem_geodesicSeg_iff] at hx ⊢
    have h1 : asymDist (a + c) x = asymDist a (x - c) := by
      simpa using asymDist_add_right a (x - c) c
    have h2 : asymDist x (b + c) = asymDist (x - c) b := by
      simpa using asymDist_add_right (x - c) b c
    rwa [h1, h2, asymDist_add_right] at hx
  · rw [← hyx, mem_geodesicSeg_iff]; simpa only [asymDist_add_right] using mem_geodesicSeg_iff.mp hy

/-- Left translation equivariance of `geodesicSeg`. -/
theorem geodesicSeg_add_left (c a b : ProjTorus ι) :
    geodesicSeg (c + a) (c + b) = ({c} : Set (ProjTorus ι)) + geodesicSeg a b := by
  rw [add_comm c a, add_comm c b, geodesicSeg_add_right, add_comm]

/-- Canonical-coordinate order characterization of `geodesicSeg`: `x ∈ geodesicSeg a b` if and
only if `canonCoord (x - a) ≤ canonCoord (b - a)`. -/
@[simp, grind =] theorem mem_geodesicSeg_iff_canonCoord_le {a b x : ProjTorus ι} :
    x ∈ geodesicSeg a b ↔ canonCoord (x - a) ≤ canonCoord (b - a) := by
  set u : ι → ℝ := canonCoord (x - a); set v : ι → ℝ := canonCoord (b - a)
  have hbx : b - x = projTorusMk (v - u) := by
    rw [map_sub, projTorusMk_canonCoord, projTorusMk_canonCoord]; abel
  have hsum : asymDist a x + asymDist x b =
      asymDist a b - (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (v - u) := by
    rw [asymDist_def a x, asymDist_def x b, asymDist_def a b, hbx, simplexGauge_projTorusMk,
      simplexGauge_def, simplexGauge_def]
    simp only [Pi.one_apply, one_mul, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    change ∑ i, u i + (∑ i, v i - ∑ i, u i -
        (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (v - u)) =
      ∑ i, v i - (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (v - u); ring
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_geodesicSeg_iff, hsum, sub_eq_self, mul_eq_zero, or_iff_right hcard]
  obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero (b - a)
  have hinf_nonpos : Finset.univ.inf' Finset.univ_nonempty (v - u) ≤ 0 :=
    (Finset.inf'_le (v - u) (Finset.mem_univ i₀)).trans (by
      change v i₀ - u i₀ ≤ 0
      linarith [show v i₀ = 0 from hi₀, canonCoord_nonneg (x - a) i₀])
  refine ⟨fun h0 i ↦ ?_, fun hle ↦ le_antisymm hinf_nonpos
      (Finset.le_inf' Finset.univ_nonempty (v - u) fun i _ ↦ sub_nonneg.mpr (hle i))⟩
  have hle_i : 0 ≤ (v - u) i := h0 ▸ Finset.inf'_le (v - u) (Finset.mem_univ i)
  linarith [show (v - u) i = v i - u i from rfl]

/-- Sector intersection formula for `geodesicSeg a b` when `canonCoord (b - a) i = 0`. -/
theorem geodesicSeg_eq_sector_inter {a b : ProjTorus ι} {i : ι}
    (hi : canonCoord (b - a) i = 0) :
    geodesicSeg a b =
      (({a} : Set (ProjTorus ι)) + minSector i) ∩ (({b} : Set (ProjTorus ι)) + maxSector i) := by
  ext z
  have hleft : z ∈ ({a} : Set (ProjTorus ι)) + minSector i ↔ canonCoord (z - a) i = 0 := by
    rw [Set.singleton_add]
    exact ⟨fun ⟨u, hu, hzu⟩ ↦ by rw [← hzu]; simpa using mem_minSector_iff_canonCoord.mp hu,
      fun hz ↦ ⟨z - a, mem_minSector_iff_canonCoord.mpr hz, add_sub_cancel a z⟩⟩
  have hright : z ∈ ({b} : Set (ProjTorus ι)) + maxSector i ↔ canonCoord (b - z) i = 0 := by
    rw [Set.singleton_add]
    refine ⟨fun ⟨u, hu, hzu⟩ ↦ ?_, fun hz ↦ ⟨z - b, ?_, add_sub_cancel b z⟩⟩
    · rw [← hzu, show b - (b + u) = -u by abel]; exact mem_maxSector_iff_canonCoord.mp hu
    · rwa [mem_maxSector_iff_canonCoord, neg_sub]
  rw [mem_geodesicSeg_iff_canonCoord_le, Set.mem_inter_iff, hleft, hright]
  set u : ι → ℝ := canonCoord (z - a); set v : ι → ℝ := canonCoord (b - a)
  have hbz : b - z = projTorusMk (v - u) := by
    rw [map_sub, projTorusMk_canonCoord, projTorusMk_canonCoord]; abel
  refine ⟨fun hle ↦ ?_, fun ⟨hui, hbzi⟩ ↦ ?_⟩
  · have hui : u i = 0 := le_antisymm ((hle i).trans_eq hi) (canonCoord_nonneg (z - a) i)
    have hbound : v - u ∈ orthantBoundary ι :=
      mem_orthantBoundary_iff.mpr ⟨fun j ↦ sub_nonneg.mpr (hle j), i, by simp [v, hi, hui]⟩
    exact ⟨hui, by rw [hbz, canonCoord_projTorusMk_eq_self hbound]; simp [v, hi, hui]⟩
  · rw [hbz, canonCoord_projTorusMk] at hbzi
    have hinf : Finset.univ.inf' Finset.univ_nonempty (v - u) = 0 := by
      have hvi : (v - u) i = 0 := by simp [v, hi, hui]
      linarith
    intro j; have hle_j : 0 ≤ (v - u) j := hinf ▸ Finset.inf'_le (v - u) (Finset.mem_univ j)
    linarith [show (v - u) j = v j - u j from rfl]

/-- Representative sector intersection formula for `geodesicSeg (projTorusMk x) (projTorusMk y)`. -/
theorem geodesicSeg_projTorusMk_eq_sector_inter {x y : ι → ℝ} {i : ι}
    (hi : y i - x i = Finset.univ.inf' Finset.univ_nonempty (y - x)) :
    geodesicSeg (projTorusMk x) (projTorusMk y) =
      (({projTorusMk x} : Set (ProjTorus ι)) + minSector i) ∩
        (({projTorusMk y} : Set (ProjTorus ι)) + maxSector i) := by
  refine geodesicSeg_eq_sector_inter ?_
  rw [← map_sub, canonCoord_projTorusMk]
  change (y i - x i) - Finset.univ.inf' Finset.univ_nonempty (y - x) = 0; linarith

/-- Box polytrope realization of `geodesicSeg (projTorusMk x) (projTorusMk y)` whenever
`Finset.univ.inf' Finset.univ_nonempty (y - x) = 0`. -/
theorem geodesicSeg_projTorusMk_eq_boxPolytrope {x y : ι → ℝ}
    (h : Finset.univ.inf' Finset.univ_nonempty (y - x) = 0) :
    geodesicSeg (projTorusMk x) (projTorusMk y) = boxPolytrope x y := by
  have hyx_canon : canonCoord (projTorusMk y - projTorusMk x) = y - x := by
    rw [← map_sub]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (y - x)
    exact canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr
      ⟨fun j ↦ h ▸ Finset.inf'_le (y - x) (Finset.mem_univ j), i₀, hi₀.symm.trans h⟩)
  ext z; rw [mem_geodesicSeg_iff_canonCoord_le, hyx_canon, boxPolytrope_def, Set.mem_image]
  refine ⟨fun hle ↦ ⟨x + canonCoord (z - projTorusMk x),
      ⟨fun j ↦ by simpa using canonCoord_nonneg (z - projTorusMk x) j,
       fun j ↦ by have hj := hle j; simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith⟩,
      by rw [map_add, projTorusMk_canonCoord, add_sub_cancel]⟩, ?_⟩
  rintro ⟨w, ⟨hxw, hwy⟩, rfl⟩ j
  have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (w - x) :=
    Finset.le_inf' Finset.univ_nonempty (w - x) fun k _ ↦ sub_nonneg.mpr (hxw k)
  rw [← map_sub, canonCoord_projTorusMk]
  exact (sub_le_self _ hinf_nonneg).trans (sub_le_sub_right (hwy j) (x j))

/-- Box polytrope realization `geodesicSeg 0 u = boxPolytrope 0 (canonCoord u)`. -/
theorem geodesicSeg_zero_left (u : ProjTorus ι) :
    geodesicSeg 0 u = boxPolytrope 0 (canonCoord u) := by
  simpa using geodesicSeg_projTorusMk_eq_boxPolytrope (x := 0) (y := canonCoord u) (by simp)

private lemma geodesicSeg_eq_boxPolytrope_canonCoord (a b : ProjTorus ι) :
    geodesicSeg a b = boxPolytrope (canonCoord a) (canonCoord a + canonCoord (b - a)) := by
  have hproj : projTorusMk (canonCoord a + canonCoord (b - a)) = b := by
    rw [map_add, projTorusMk_canonCoord, projTorusMk_canonCoord, add_sub_cancel]
  have h := geodesicSeg_projTorusMk_eq_boxPolytrope
    (x := canonCoord a) (y := canonCoord a + canonCoord (b - a)) (by simp)
  rwa [projTorusMk_canonCoord, hproj] at h

/-- Every oriented geodesic segment `geodesicSeg a b` is min-tropically convex. -/
theorem isMinTropConvex_geodesicSeg (a b : ProjTorus ι) : IsMinTropConvex (geodesicSeg a b) := by
  rw [geodesicSeg_eq_boxPolytrope_canonCoord]; exact isMinTropConvex_boxPolytrope _ _

/-- Every oriented geodesic segment `geodesicSeg a b` is max-tropically convex. -/
theorem isMaxTropConvex_geodesicSeg (a b : ProjTorus ι) : IsMaxTropConvex (geodesicSeg a b) := by
  rw [geodesicSeg_eq_boxPolytrope_canonCoord]; exact isMaxTropConvex_boxPolytrope _ _

/-- Every oriented geodesic segment `geodesicSeg a b` is Euclidean-convex in `ProjTorus ι`. -/
theorem convex_geodesicSeg (a b : ProjTorus ι) : Convex ℝ (geodesicSeg a b) := by
  rw [geodesicSeg_eq_boxPolytrope_canonCoord]; exact convex_boxPolytrope _ _

/-- Every oriented geodesic segment `geodesicSeg a b` is compact in `ProjTorus ι`. -/
theorem isCompact_geodesicSeg (a b : ProjTorus ι) : IsCompact (geodesicSeg a b) := by
  rw [geodesicSeg_eq_boxPolytrope_canonCoord]; exact isCompact_boxPolytrope _ _

/-- Every oriented geodesic segment `geodesicSeg a b` is closed in `ProjTorus ι`. -/
theorem isClosed_geodesicSeg (a b : ProjTorus ι) : IsClosed (geodesicSeg a b) :=
  (isCompact_geodesicSeg a b).isClosed

/-- Every oriented geodesic segment `geodesicSeg a b` contains `segment ℝ a b`. -/
theorem segment_subset_geodesicSeg (a b : ProjTorus ι) : segment ℝ a b ⊆ geodesicSeg a b :=
  (convex_geodesicSeg a b).segment_subset (left_mem_geodesicSeg a b) (right_mem_geodesicSeg a b)

/-- Every oriented geodesic segment `geodesicSeg a b` contains `minTropSeg a b`. -/
theorem minTropSeg_subset_geodesicSeg (a b : ProjTorus ι) : minTropSeg a b ⊆ geodesicSeg a b :=
  minTropHull_min (Set.pair_subset (left_mem_geodesicSeg a b) (right_mem_geodesicSeg a b))
    (isMinTropConvex_geodesicSeg a b)

/-- Every oriented geodesic segment `geodesicSeg a b` contains `maxTropSeg a b`. -/
theorem maxTropSeg_subset_geodesicSeg (a b : ProjTorus ι) : maxTropSeg a b ⊆ geodesicSeg a b :=
  maxTropHull_min (Set.pair_subset (left_mem_geodesicSeg a b) (right_mem_geodesicSeg a b))
    (isMaxTropConvex_geodesicSeg a b)

private lemma projTorusMk_inf_mem_geodesicSeg {x' y' z : ι → ℝ} {i : ι}
    (hi : Finset.univ.inf' Finset.univ_nonempty ((x' ⊓ y') - z) = ((x' ⊓ y') - z) i)
    (hxy : x' i ≤ y' i) :
    projTorusMk (x' ⊓ y') ∈ geodesicSeg (projTorusMk z) (projTorusMk x') := by
  have hi_x : x' i - z i = Finset.univ.inf' Finset.univ_nonempty (x' - z) := by
    refine le_antisymm ?_ (Finset.inf'_le (x' - z) (Finset.mem_univ i))
    refine Finset.le_inf' Finset.univ_nonempty (x' - z) fun j _ ↦ ?_
    have hij : ((x' ⊓ y') - z) i ≤ ((x' ⊓ y') - z) j :=
      hi ▸ Finset.inf'_le ((x' ⊓ y') - z) (Finset.mem_univ j)
    simp only [Pi.sub_apply, Pi.inf_apply] at hij ⊢
    linarith [min_eq_left hxy, min_le_left (x' j) (y' j)]
  rw [geodesicSeg_projTorusMk_eq_sector_inter hi_x, Set.mem_inter_iff, Set.singleton_add,
    Set.singleton_add]
  refine ⟨⟨projTorusMk ((x' ⊓ y') - z), projTorusMk_mem_minSector_iff.mpr fun j ↦
      hi ▸ Finset.inf'_le ((x' ⊓ y') - z) (Finset.mem_univ j), by simp [map_sub]⟩,
    ⟨projTorusMk ((x' ⊓ y') - x'), projTorusMk_mem_maxSector_iff.mpr fun j ↦ ?_,
      by simp [map_sub]⟩⟩
  simp only [Pi.sub_apply, Pi.inf_apply]
  linarith [min_eq_left hxy, min_le_left (x' j) (y' j)]

/-- Every min-tropical segment `minTropSeg a b` is covered by `geodesicSeg c a ∪ geodesicSeg c b`
from any basepoint `c`. -/
theorem minTropSeg_subset_geodesicSeg_union (a b c : ProjTorus ι) :
    minTropSeg a b ⊆ geodesicSeg c a ∪ geodesicSeg c b := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective a
  obtain ⟨y, rfl⟩ := projTorusMk_surjective b
  obtain ⟨z, rfl⟩ := projTorusMk_surjective c
  intro u hu; obtain ⟨r, s, rfl⟩ := mem_minTropSeg_projTorusMk_iff.mp hu
  set x' : ι → ℝ := x + r • (1 : ι → ℝ); set y' : ι → ℝ := y + s • (1 : ι → ℝ)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ((x' ⊓ y') - z)
  rcases le_total (x' i) (y' i) with hxy | hyx
  · left; rw [← projTorusMk_add_smul_one x r]; exact projTorusMk_inf_mem_geodesicSeg hi hxy
  · right; rw [← projTorusMk_add_smul_one y s, inf_comm]
    exact projTorusMk_inf_mem_geodesicSeg (by rwa [inf_comm]) hyx

end GeodesicSegments

/-! ### 5. Concrete Intended-Domain Witnesses on `ProjTorus (Fin 3)` -/

section Witnesses

private lemma canonCoord_fin3 {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

/-- Concrete witnesses on `ProjTorus (Fin 3)` demonstrating asymmetry of `geodesicSeg`, strict
containment `minTropSeg a b ⊂ geodesicSeg a b`, and non-degenerate three-vertex `maxTropHull`
membership (with failure on every two-vertex subset) via Joswig's sector characterization. -/
private theorem exists_convexHull_geodesicSeg_fin_three_witnesses :
    (∃ a b : ProjTorus (Fin 3), geodesicSeg a b ≠ geodesicSeg b a ∧
      minTropSeg a b ⊂ geodesicSeg a b ∧ maxTropSeg a b ⊂ geodesicSeg a b) ∧
    (∃ q₀ q₁ q₂ x : ProjTorus (Fin 3),
      x ∉ ({q₀, q₁, q₂} : Set (ProjTorus (Fin 3))) ∧
      x ∈ maxTropHull ({q₀, q₁, q₂} : Set (ProjTorus (Fin 3))) ∧
      x ∉ maxTropHull ({q₀, q₁} : Set (ProjTorus (Fin 3))) ∧
      x ∉ maxTropHull ({q₀, q₂} : Set (ProjTorus (Fin 3))) ∧
      x ∉ maxTropHull ({q₁, q₂} : Set (ProjTorus (Fin 3)))) := by
  set b : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  set m : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  have hb_coord : canonCoord b = ![0, 1, 1] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hm_coord : canonCoord m = ![0, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hneg_b_coord : canonCoord (-b) = ![1, 0, 0] := by
    have hEq : -b = projTorusMk ![1, 0, 0] := by
      rw [← map_neg]; exact projTorusMk_eq_iff.mpr ⟨-1, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 1) rfl
  have hmb_coord : canonCoord (m - b) = ![1, 1, 0] := by
    have hEq : m - b = projTorusMk ![1, 1, 0] := by
      rw [← map_sub]; exact projTorusMk_eq_iff.mpr ⟨-1, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 2) rfl
  have hm_mem_0b : m ∈ geodesicSeg 0 b := by
    rw [mem_geodesicSeg_iff_canonCoord_le, sub_zero, sub_zero, hm_coord, hb_coord]
    intro i; fin_cases i <;> norm_num
  have hm_not_b0 : m ∉ geodesicSeg b 0 := by
    rw [mem_geodesicSeg_iff_canonCoord_le, zero_sub, hmb_coord, hneg_b_coord]
    intro hle; have h1 := hle 1; norm_num at h1
  have hm_not_min : m ∉ minTropSeg 0 b := by
    rw [show (0 : ProjTorus (Fin 3)) = projTorusMk 0 from (map_zero projTorusMk).symm,
      mem_minTropSeg_projTorusMk_iff]
    rintro ⟨c, d, hEq⟩
    have hc1 := congrFun (congrArg canonCoord hEq) 1
    have hc2 := congrFun (congrArg canonCoord hEq) 2
    rw [hm_coord, canonCoord_projTorusMk] at hc1 hc2
    have h12 : (((0 : Fin 3 → ℝ) + c • (1 : Fin 3 → ℝ)) ⊓
        (![0, 1, 1] + d • (1 : Fin 3 → ℝ))) 1 =
        (((0 : Fin 3 → ℝ) + c • (1 : Fin 3 → ℝ)) ⊓
        (![0, 1, 1] + d • (1 : Fin 3 → ℝ))) 2 := by
      simp only [Pi.inf_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]; rfl
    have hfalse : (1 : ℝ) = 0 := hc1.trans (by rw [h12, ← hc2]; rfl)
    norm_num at hfalse
  have hm_not_max : m ∉ maxTropSeg 0 b := by
    rw [show (0 : ProjTorus (Fin 3)) = projTorusMk 0 from (map_zero projTorusMk).symm,
      mem_maxTropSeg_projTorusMk_iff]
    rintro ⟨c, d, hEq⟩
    have hc1 := congrFun (congrArg canonCoord hEq) 1
    have hc2 := congrFun (congrArg canonCoord hEq) 2
    rw [hm_coord, canonCoord_projTorusMk] at hc1 hc2
    have h12 : (((0 : Fin 3 → ℝ) + c • (1 : Fin 3 → ℝ)) ⊔
        (![0, 1, 1] + d • (1 : Fin 3 → ℝ))) 1 =
        (((0 : Fin 3 → ℝ) + c • (1 : Fin 3 → ℝ)) ⊔
        (![0, 1, 1] + d • (1 : Fin 3 → ℝ))) 2 := by
      simp only [Pi.sup_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]; rfl
    have hfalse : (1 : ℝ) = 0 := hc1.trans (by rw [h12, ← hc2]; rfl)
    norm_num at hfalse
  set q₀ : ProjTorus (Fin 3) := projTorusMk ![2, 0, 0]
  set q₁ : ProjTorus (Fin 3) := projTorusMk ![0, 2, 0]
  set q₂ : ProjTorus (Fin 3) := projTorusMk ![0, 0, 2]
  have hneg_q₀ : canonCoord (-q₀) = ![0, 2, 2] := by
    have hEq : -q₀ = projTorusMk ![0, 2, 2] := by
      rw [← map_neg]; exact projTorusMk_eq_iff.mpr ⟨-2, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hneg_q₁ : canonCoord (-q₁) = ![2, 0, 2] := by
    have hEq : -q₁ = projTorusMk ![2, 0, 2] := by
      rw [← map_neg]; exact projTorusMk_eq_iff.mpr ⟨-2, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 1) rfl
  have hneg_q₂ : canonCoord (-q₂) = ![2, 2, 0] := by
    have hEq : -q₂ = projTorusMk ![2, 2, 0] := by
      rw [← map_neg]; exact projTorusMk_eq_iff.mpr ⟨-2, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 2) rfl
  refine ⟨⟨0, b, fun hEq ↦ hm_not_b0 (hEq ▸ hm_mem_0b),
      ⟨minTropSeg_subset_geodesicSeg 0 b, fun hsub ↦ hm_not_min (hsub hm_mem_0b)⟩,
      ⟨maxTropSeg_subset_geodesicSeg 0 b, fun hsub ↦ hm_not_max (hsub hm_mem_0b)⟩⟩,
    ⟨q₀, q₁, q₂, 0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h0 | h1 | h2)
    · have hc := congrFun (congrArg canonCoord (neg_eq_zero.mpr h0.symm)) 1; simp [hneg_q₀] at hc
    · have hc := congrFun (congrArg canonCoord (neg_eq_zero.mpr h1.symm)) 0; simp [hneg_q₁] at hc
    · have hc := congrFun (congrArg canonCoord (neg_eq_zero.mpr h2.symm)) 0; simp [hneg_q₂] at hc
  · rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]; intro i; fin_cases i
    · exact ⟨q₀, Set.mem_insert _ _, by simp [hneg_q₀]⟩
    · exact ⟨q₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _), by simp [hneg_q₁]⟩
    · exact ⟨q₂, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        by simp [hneg_q₂]⟩
  · rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]; intro hall
    obtain ⟨a, ha, ha0⟩ := hall 2; rcases ha with rfl | rfl <;> simp [hneg_q₀, hneg_q₁] at ha0
  · rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]; intro hall
    obtain ⟨a, ha, ha0⟩ := hall 1; rcases ha with rfl | rfl <;> simp [hneg_q₀, hneg_q₂] at ha0
  · rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]; intro hall
    obtain ⟨a, ha, ha0⟩ := hall 0; rcases ha with rfl | rfl <;> simp [hneg_q₁, hneg_q₂] at ha0

end Witnesses

end PaperLib.Tropical
