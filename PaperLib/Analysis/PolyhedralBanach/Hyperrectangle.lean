module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Axis-Aligned Closed Hyperrectangles, Coordinate Faces, and Facet Enumeration

Axis-aligned closed hyperrectangles (`Convex.piBox` in `ι → ℝ` and `Convex.euclideanBox` in
`EuclideanSpace ℝ ι`), coordinate slices and coordinate faces, continuous linear/affine transfer
via `EuclideanSpace.equiv ι ℝ`, polytopality, extreme points, vertex centroids, topological
interiors, affine dimensions, complete face-lattice and facet classifications, subface facet
counts, face polynomials, and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.piBox`, `Convex.piBoxLowerSlice`, `Convex.piBoxUpperSlice`, `Convex.piBoxFace`,
  `Convex.euclideanBox`, `Convex.euclideanBoxLowerSlice`, `Convex.euclideanBoxUpperSlice`,
  `Convex.euclideanBoxFace`, `Convex.piBox_eq_univ_pi`, `Convex.image_symm_equiv_piBox`,
  `Convex.image_symm_equiv_piBoxLowerSlice`, `Convex.image_symm_equiv_piBoxUpperSlice`,
  `Convex.image_symm_equiv_piBoxFace`.
- `Convex.nonempty_piBox_iff`, `Convex.nonempty_euclideanBox_iff`, `Convex.isPolytope_piBox`,
  `Convex.isPolytope_euclideanBox`, `Convex.extremePoints_piBox`,
  `Convex.extremePoints_euclideanBox`, `Convex.centroid_extremePoints_piBox`,
  `Convex.centroid_extremePoints_euclideanBox`, `Convex.hasCentroidAtOrigin_piBox_iff`,
  `Convex.hasCentroidAtOrigin_euclideanBox_iff`, `Convex.interior_piBox`,
  `Convex.interior_euclideanBox`, `Convex.nonempty_interior_piBox_iff`,
  `Convex.nonempty_interior_euclideanBox_iff`, `Convex.affineDim_piBox`,
  `Convex.affineDim_euclideanBox`, `Convex.nonempty_and_affineDim_piBox_eq_card_iff`,
  `Convex.nonempty_and_affineDim_euclideanBox_eq_card_iff`,
  `Convex.affineDim_piBox_eq_card_iff_of_le`, `Convex.affineDim_euclideanBox_eq_card_iff_of_le`,
  `Convex.affineDim_piBox_eq_card_iff`, `Convex.affineDim_euclideanBox_eq_card_iff`.
- `Convex.isFace_piBoxFace`, `Convex.isFace_euclideanBoxFace`, `Convex.piBoxFace_nonempty`,
  `Convex.euclideanBoxFace_nonempty`, `Convex.affineDim_piBoxFace`,
  `Convex.affineDim_euclideanBoxFace`, `Convex.isFace_piBox_iff`, `Convex.isFace_euclideanBox_iff`,
  `Convex.piBoxFace_eq_iff`, `Convex.euclideanBoxFace_eq_iff`, `Convex.facePoly_piBox`,
  `Convex.facePoly_euclideanBox`, `Convex.faceCount_piBox`, `Convex.faceCount_euclideanBox`.
- `Convex.isFacet_piBox_iff_of_le`, `Convex.isFacet_euclideanBox_iff_of_le`,
  `Convex.isFacet_piBox_iff`, `Convex.isFacet_euclideanBox_iff`, `Convex.setOf_isFacet_piBox`,
  `Convex.setOf_isFacet_euclideanBox`, `Convex.piBoxLowerSlice_ne_piBoxUpperSlice`,
  `Convex.euclideanBoxLowerSlice_ne_euclideanBoxUpperSlice`, `Convex.piBoxLowerSlice_inj`,
  `Convex.euclideanBoxLowerSlice_inj`, `Convex.piBoxUpperSlice_inj`,
  `Convex.euclideanBoxUpperSlice_inj`, `Convex.ncard_isFacet_piBox`,
  `Convex.ncard_isFacet_euclideanBox`, `Convex.ncard_isFacet_of_isKFace_piBox`,
  `Convex.ncard_isFacet_of_isKFace_euclideanBox`, `Convex.isKFace_zero_piBox_iff`,
  `Convex.isKFace_zero_euclideanBox_iff`, `Convex.exists_mem_extremePoints_of_isKFace_zero_piBox`,
  `Convex.exists_mem_extremePoints_of_isKFace_zero_euclideanBox`,
  `Convex.euclideanBox_unitSquare_fin_two`, `Convex.euclideanBox_degenerateSegment_fin_two`.

## References

* Evie Nielen, Oliver Tse, Karen Veroy, *Polytope Division Method: A Scalable Sampling Method
  for Problems with High-dimensional Parameters*, arXiv:2410.17938 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Polynomial

namespace Convex

/-! ### Hyperrectangles, slices, coordinate faces, and Euclidean equivalence -/

section Definitions
variable {ι : Type*}

/-- The axis-aligned closed hyperrectangle `{x : ι → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i}` in `ι → ℝ`.
-/
def piBox (l u : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

theorem piBox_def (l u : ι → ℝ) : piBox l u = {x | ∀ i, l i ≤ x i ∧ x i ≤ u i} := rfl

@[simp, grind =] theorem mem_piBox_iff {l u x : ι → ℝ} :
    x ∈ piBox l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

/-- Representation of `piBox l u` as `Set.pi Set.univ` of closed intervals `Set.Icc (l i) (u i)`. -/
theorem piBox_eq_univ_pi (l u : ι → ℝ) :
    piBox l u = Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i) := by
  ext x; simp only [mem_piBox_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- The lower `i`-th coordinate slice `{x ∈ piBox l u | x i = l i}` of `piBox l u`. -/
def piBoxLowerSlice (l u : ι → ℝ) (i : ι) : Set (ι → ℝ) := {x ∈ piBox l u | x i = l i}

theorem piBoxLowerSlice_def (l u : ι → ℝ) (i : ι) :
    piBoxLowerSlice l u i = {x ∈ piBox l u | x i = l i} := rfl

@[simp, grind =] theorem mem_piBoxLowerSlice_iff {l u : ι → ℝ} {i : ι} {x : ι → ℝ} :
    x ∈ piBoxLowerSlice l u i ↔ x ∈ piBox l u ∧ x i = l i := Iff.rfl

/-- The upper `i`-th coordinate slice `{x ∈ piBox l u | x i = u i}` of `piBox l u`. -/
def piBoxUpperSlice (l u : ι → ℝ) (i : ι) : Set (ι → ℝ) := {x ∈ piBox l u | x i = u i}

theorem piBoxUpperSlice_def (l u : ι → ℝ) (i : ι) :
    piBoxUpperSlice l u i = {x ∈ piBox l u | x i = u i} := rfl

@[simp, grind =] theorem mem_piBoxUpperSlice_iff {l u : ι → ℝ} {i : ι} {x : ι → ℝ} :
    x ∈ piBoxUpperSlice l u i ↔ x ∈ piBox l u ∧ x i = u i := Iff.rfl

/-- The coordinate face of `piBox l u` fixing coordinates in `I₀` to `l` and in `I₁` to `u`. -/
def piBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) : Set (ι → ℝ) :=
  {x ∈ piBox l u | (∀ i ∈ I₀, x i = l i) ∧ (∀ i ∈ I₁, x i = u i)}

theorem piBoxFace_def (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    piBoxFace l u I₀ I₁ =
      {x ∈ piBox l u | (∀ i ∈ I₀, x i = l i) ∧ (∀ i ∈ I₁, x i = u i)} := rfl

@[simp, grind =] theorem mem_piBoxFace_iff {l u : ι → ℝ} {I₀ I₁ : Finset ι} {x : ι → ℝ} :
    x ∈ piBoxFace l u I₀ I₁ ↔
      x ∈ piBox l u ∧ (∀ i ∈ I₀, x i = l i) ∧ (∀ i ∈ I₁, x i = u i) := Iff.rfl

@[simp] theorem piBoxFace_empty_empty (l u : ι → ℝ) : piBoxFace l u ∅ ∅ = piBox l u := by
  ext x; simp

theorem piBoxLowerSlice_eq_piBoxFace (l u : ι → ℝ) (i : ι) :
    piBoxLowerSlice l u i = piBoxFace l u {i} ∅ := by ext x; simp

theorem piBoxUpperSlice_eq_piBoxFace (l u : ι → ℝ) (i : ι) :
    piBoxUpperSlice l u i = piBoxFace l u ∅ {i} := by ext x; simp

/-- The axis-aligned closed hyperrectangle
`{x : EuclideanSpace ℝ ι | ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i}` in `EuclideanSpace ℝ ι`. -/
def euclideanBox (l u : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i}

theorem euclideanBox_def (l u : ι → ℝ) :
    euclideanBox l u = {x | ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i} := rfl

@[simp, grind =] theorem mem_euclideanBox_iff {l u : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanBox l u ↔ ∀ i, l i ≤ x.ofLp i ∧ x.ofLp i ≤ u i := Iff.rfl

/-- The lower `i`-th coordinate slice `{x ∈ euclideanBox l u | x.ofLp i = l i}`. -/
def euclideanBoxLowerSlice (l u : ι → ℝ) (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x ∈ euclideanBox l u | x.ofLp i = l i}

theorem euclideanBoxLowerSlice_def (l u : ι → ℝ) (i : ι) :
    euclideanBoxLowerSlice l u i = {x ∈ euclideanBox l u | x.ofLp i = l i} := rfl

@[simp, grind =] theorem mem_euclideanBoxLowerSlice_iff {l u : ι → ℝ} {i : ι}
    {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanBoxLowerSlice l u i ↔ x ∈ euclideanBox l u ∧ x.ofLp i = l i := Iff.rfl

/-- The upper `i`-th coordinate slice `{x ∈ euclideanBox l u | x.ofLp i = u i}`. -/
def euclideanBoxUpperSlice (l u : ι → ℝ) (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x ∈ euclideanBox l u | x.ofLp i = u i}

theorem euclideanBoxUpperSlice_def (l u : ι → ℝ) (i : ι) :
    euclideanBoxUpperSlice l u i = {x ∈ euclideanBox l u | x.ofLp i = u i} := rfl

@[simp, grind =] theorem mem_euclideanBoxUpperSlice_iff {l u : ι → ℝ} {i : ι}
    {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanBoxUpperSlice l u i ↔ x ∈ euclideanBox l u ∧ x.ofLp i = u i := Iff.rfl

/-- The coordinate face of `euclideanBox l u` fixing coordinates in `I₀` to `l` and in `I₁` to `u`.
-/
def euclideanBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) : Set (EuclideanSpace ℝ ι) :=
  {x ∈ euclideanBox l u | (∀ i ∈ I₀, x.ofLp i = l i) ∧ (∀ i ∈ I₁, x.ofLp i = u i)}

theorem euclideanBoxFace_def (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    euclideanBoxFace l u I₀ I₁ =
      {x ∈ euclideanBox l u | (∀ i ∈ I₀, x.ofLp i = l i) ∧ (∀ i ∈ I₁, x.ofLp i = u i)} := rfl

@[simp, grind =] theorem mem_euclideanBoxFace_iff {l u : ι → ℝ} {I₀ I₁ : Finset ι}
    {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanBoxFace l u I₀ I₁ ↔
      x ∈ euclideanBox l u ∧ (∀ i ∈ I₀, x.ofLp i = l i) ∧ (∀ i ∈ I₁, x.ofLp i = u i) := Iff.rfl

@[simp] theorem euclideanBoxFace_empty_empty (l u : ι → ℝ) :
    euclideanBoxFace l u ∅ ∅ = euclideanBox l u := by ext x; simp

theorem euclideanBoxLowerSlice_eq_euclideanBoxFace (l u : ι → ℝ) (i : ι) :
    euclideanBoxLowerSlice l u i = euclideanBoxFace l u {i} ∅ := by ext x; simp

theorem euclideanBoxUpperSlice_eq_euclideanBoxFace (l u : ι → ℝ) (i : ι) :
    euclideanBoxUpperSlice l u i = euclideanBoxFace l u ∅ {i} := by ext x; simp

/-- `(EuclideanSpace.equiv ι ℝ).symm` maps `piBox l u` onto `euclideanBox l u`. -/
theorem image_symm_equiv_piBox (l u : ι → ℝ) :
    (EuclideanSpace.equiv ι ℝ).symm '' piBox l u = euclideanBox l u := by
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

/-- `EuclideanSpace.equiv ι ℝ` maps `euclideanBox l u` onto `piBox l u`. -/
theorem image_equiv_euclideanBox (l u : ι → ℝ) :
    (EuclideanSpace.equiv ι ℝ) '' euclideanBox l u = piBox l u := by
  ext y; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨WithLp.toLp 2 y, h, rfl⟩⟩

/-- `(EuclideanSpace.equiv ι ℝ).symm` maps `piBoxLowerSlice l u i` onto
`euclideanBoxLowerSlice l u i`. -/
theorem image_symm_equiv_piBoxLowerSlice (l u : ι → ℝ) (i : ι) :
    (EuclideanSpace.equiv ι ℝ).symm '' piBoxLowerSlice l u i = euclideanBoxLowerSlice l u i := by
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

/-- `EuclideanSpace.equiv ι ℝ` maps `euclideanBoxLowerSlice l u i` onto `piBoxLowerSlice l u i`. -/
theorem image_equiv_euclideanBoxLowerSlice (l u : ι → ℝ) (i : ι) :
    (EuclideanSpace.equiv ι ℝ) '' euclideanBoxLowerSlice l u i = piBoxLowerSlice l u i := by
  ext y; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨WithLp.toLp 2 y, h, rfl⟩⟩

/-- `(EuclideanSpace.equiv ι ℝ).symm` maps `piBoxUpperSlice l u i` onto
`euclideanBoxUpperSlice l u i`. -/
theorem image_symm_equiv_piBoxUpperSlice (l u : ι → ℝ) (i : ι) :
    (EuclideanSpace.equiv ι ℝ).symm '' piBoxUpperSlice l u i = euclideanBoxUpperSlice l u i := by
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

/-- `EuclideanSpace.equiv ι ℝ` maps `euclideanBoxUpperSlice l u i` onto `piBoxUpperSlice l u i`. -/
theorem image_equiv_euclideanBoxUpperSlice (l u : ι → ℝ) (i : ι) :
    (EuclideanSpace.equiv ι ℝ) '' euclideanBoxUpperSlice l u i = piBoxUpperSlice l u i := by
  ext y; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨WithLp.toLp 2 y, h, rfl⟩⟩

/-- `(EuclideanSpace.equiv ι ℝ).symm` maps `piBoxFace l u I₀ I₁` onto
`euclideanBoxFace l u I₀ I₁`. -/
theorem image_symm_equiv_piBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    (EuclideanSpace.equiv ι ℝ).symm '' piBoxFace l u I₀ I₁ = euclideanBoxFace l u I₀ I₁ := by
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

/-- `EuclideanSpace.equiv ι ℝ` maps `euclideanBoxFace l u I₀ I₁` onto `piBoxFace l u I₀ I₁`. -/
theorem image_equiv_euclideanBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    (EuclideanSpace.equiv ι ℝ) '' euclideanBoxFace l u I₀ I₁ = piBoxFace l u I₀ I₁ := by
  ext y; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨WithLp.toLp 2 y, h, rfl⟩⟩

private noncomputable abbrev toEuclideanAff (ι : Type*) : (ι → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv.toAffineEquiv

private lemma image_toEuclideanAff_piBox (l u : ι → ℝ) :
    toEuclideanAff ι '' piBox l u = euclideanBox l u := image_symm_equiv_piBox l u

private lemma image_toEuclideanAff_symm_image (F : Set (EuclideanSpace ℝ ι)) :
    toEuclideanAff ι '' ((toEuclideanAff ι).symm '' F) = F := by
  ext x; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hz, fun hx ↦ ⟨x.ofLp, ⟨x, hx, rfl⟩, rfl⟩⟩

private lemma symm_image_toEuclideanAff_image (G : Set (ι → ℝ)) :
    (toEuclideanAff ι).symm '' (toEuclideanAff ι '' G) = G := by
  ext y
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hz,
    fun hy ↦ ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, rfl⟩⟩

private lemma isFace_image_continuousLinearEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    (L : E ≃L[ℝ] E') {P F : Set E} (hF : IsFace P F) : IsFace (L '' P) (L '' F) := by
  rw [isFace_iff] at hF ⊢
  intro hne
  obtain ⟨φ, hφ⟩ := hF (Set.image_nonempty.mp hne)
  refine ⟨φ.comp L.symm.toContinuousLinearMap, ?_⟩
  ext y; constructor
  · rintro ⟨x, hxF, rfl⟩
    rw [hφ] at hxF
    refine ⟨⟨x, hxF.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hzP, rfl⟩; simpa using hxF.2 z hzP
  · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
    refine ⟨x, ?_, rfl⟩
    rw [hφ]; exact ⟨hxP, fun z hzP ↦ by simpa using hmax (L z) ⟨z, hzP, rfl⟩⟩

end Definitions

/-! ### Nonemptiness, polytopality, extreme points, centroids, interior, and affine dimension -/

section GeneralProperties
variable {ι : Type*}

/-- `piBox l u` is nonempty if and only if `l i ≤ u i` for every coordinate `i`. -/
@[simp] theorem nonempty_piBox_iff {l u : ι → ℝ} :
    (piBox l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun h i ↦ (h.some_mem i).1.trans (h.some_mem i).2, fun h ↦ ⟨l, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- `euclideanBox l u` is nonempty if and only if `l i ≤ u i` for every coordinate `i`. -/
@[simp] theorem nonempty_euclideanBox_iff {l u : ι → ℝ} :
    (euclideanBox l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  rw [← image_symm_equiv_piBox, Set.image_nonempty, nonempty_piBox_iff]

private lemma piBox_eq_empty_of_not_forall_le {l u : ι → ℝ} (h : ¬ ∀ i, l i ≤ u i) :
    piBox l u = ∅ := not_nonempty_iff_eq_empty.mp (mt nonempty_piBox_iff.mp h)

/-- When `∀ i, l i ≤ u i`, the extreme points of `piBox l u` are `{x | ∀ i, x i = l i ∨ x i = u i}`.
-/
theorem extremePoints_piBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    (piBox l u).extremePoints ℝ = {x | ∀ i, x i = l i ∨ x i = u i} := by
  rw [piBox_eq_univ_pi, extremePoints_pi]
  ext x; simp only [Set.mem_univ_pi, Set.extremePoints_Icc (hl _), Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]

/-- When `∀ i, l i ≤ u i`, the extreme points of `euclideanBox l u` are
`{x | ∀ i, x.ofLp i = l i ∨ x.ofLp i = u i}`. -/
theorem extremePoints_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    (euclideanBox l u).extremePoints ℝ = {x | ∀ i, x.ofLp i = l i ∨ x.ofLp i = u i} := by
  have himg : (EuclideanSpace.equiv ι ℝ).symm '' (piBox l u).extremePoints ℝ =
      ((EuclideanSpace.equiv ι ℝ).symm '' piBox l u).extremePoints ℝ :=
    image_extremePoints (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv (piBox l u)
  rw [← image_symm_equiv_piBox, ← himg, extremePoints_piBox hl]
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

private lemma range_bool_corners_eq (l u : ι → ℝ) :
    (Set.range fun b : ι → Bool ↦ fun i ↦ if b i then u i else l i) =
      Set.pi Set.univ fun i ↦ ({l i, u i} : Set ℝ) := by
  classical
  ext x; rw [Set.mem_range, Set.mem_univ_pi]
  refine ⟨?_, fun hx ↦ ⟨fun i ↦ decide (x i = u i), funext fun i ↦ ?_⟩⟩
  · rintro ⟨b, rfl⟩ i; cases hbi : b i <;> simp [hbi]
  · rcases Set.mem_insert_iff.mp (hx i) with h | h
    · by_cases h' : l i = u i <;> simp [h, h']
    · rw [Set.mem_singleton_iff] at h; simp [h]

end GeneralProperties

section FiniteProperties
variable {ι : Type*} [Finite ι]

private lemma isFace_euclideanBox_iff_piBox {l u : ι → ℝ} {F : Set (EuclideanSpace ℝ ι)} :
    IsFace (euclideanBox l u) F ↔ IsFace (piBox l u) ((toEuclideanAff ι).symm '' F) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← image_toEuclideanAff_piBox, ← image_toEuclideanAff_symm_image F]
  exact isFace_image_affineEquiv_iff (toEuclideanAff ι) _ _

private lemma isKFace_euclideanBox_iff_piBox {l u : ι → ℝ} {F : Set (EuclideanSpace ℝ ι)} (k : ℕ) :
    IsKFace (euclideanBox l u) k F ↔ IsKFace (piBox l u) k ((toEuclideanAff ι).symm '' F) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← image_toEuclideanAff_piBox, ← image_toEuclideanAff_symm_image F]
  exact isKFace_image_affineEquiv_iff (toEuclideanAff ι) _ _ k

private lemma isFacet_euclideanBox_iff_piBox {l u : ι → ℝ} {F : Set (EuclideanSpace ℝ ι)} :
    IsFacet (euclideanBox l u) F ↔ IsFacet (piBox l u) ((toEuclideanAff ι).symm '' F) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← image_toEuclideanAff_piBox, ← image_toEuclideanAff_symm_image F]
  exact isFacet_image_affineEquiv_iff (toEuclideanAff ι) _ _

/-- When `∀ i, l i ≤ u i`, `piBox l u` equals the convex hull of its corner family indexed by
`ι → Bool`. -/
theorem piBox_eq_convexHull_range_bool {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    piBox l u = convexHull ℝ (Set.range fun b : ι → Bool ↦ fun i ↦ if b i then u i else l i) := by
  rw [range_bool_corners_eq, convexHull_pi, piBox_eq_univ_pi]
  exact Set.pi_congr rfl fun i _ ↦ by rw [convexHull_pair, segment_eq_Icc (hl i)]

/-- When `∀ i, l i ≤ u i`, `euclideanBox l u` equals the convex hull of its corner family indexed
by `ι → Bool`. -/
theorem euclideanBox_eq_convexHull_range_bool {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    euclideanBox l u =
      convexHull ℝ
        (Set.range fun b : ι → Bool ↦ WithLp.toLp 2 fun i ↦ if b i then u i else l i) := by
  rw [← image_symm_equiv_piBox, piBox_eq_convexHull_range_bool hl]
  change (EuclideanSpace.equiv ι ℝ).symm.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, ← Set.range_comp]; rfl

/-- Unconditional polytopality of `piBox l u` for any `l u : ι → ℝ`: empty when `¬ ∀ i, l i ≤ u i`
and the convex hull of `(Finset.univ : Finset (ι → Bool)).image ...` when `∀ i, l i ≤ u i`. -/
theorem isPolytope_piBox (l u : ι → ℝ) : IsPolytope (piBox l u) := by
  classical
  have := Fintype.ofFinite ι
  by_cases hl : ∀ i, l i ≤ u i
  · refine isPolytope_iff.mpr
      ⟨(Finset.univ : Finset (ι → Bool)).image fun b i ↦ if b i then u i else l i, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← piBox_eq_convexHull_range_bool hl]
  · rw [piBox_eq_empty_of_not_forall_le hl]; exact isPolytope_empty

/-- Unconditional polytopality of `euclideanBox l u` for any `l u : ι → ℝ`. -/
theorem isPolytope_euclideanBox (l u : ι → ℝ) : IsPolytope (euclideanBox l u) := by
  rw [← image_symm_equiv_piBox]
  exact (isPolytope_piBox l u).image_linearMap (EuclideanSpace.equiv ι ℝ).symm.toLinearMap

/-- The topological interior of `piBox l u` is `{x | ∀ i, l i < x i ∧ x i < u i}`. -/
theorem interior_piBox (l u : ι → ℝ) :
    interior (piBox l u) = {x | ∀ i, l i < x i ∧ x i < u i} := by
  rw [piBox_eq_univ_pi, interior_pi_set Set.finite_univ]; ext x; simp [interior_Icc]

/-- The topological interior of `euclideanBox l u` is
`{x | ∀ i, l i < x.ofLp i ∧ x.ofLp i < u i}`. -/
theorem interior_euclideanBox (l u : ι → ℝ) :
    interior (euclideanBox l u) = {x | ∀ i, l i < x.ofLp i ∧ x.ofLp i < u i} := by
  have himg : (EuclideanSpace.equiv ι ℝ).symm '' interior (piBox l u) =
      interior ((EuclideanSpace.equiv ι ℝ).symm '' piBox l u) :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.image_interior (piBox l u)
  rw [← image_symm_equiv_piBox, ← himg, interior_piBox]
  ext x; exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩

/-- `interior (piBox l u)` is nonempty if and only if `l i < u i` for every coordinate `i`. -/
@[simp] theorem nonempty_interior_piBox_iff {l u : ι → ℝ} :
    (interior (piBox l u)).Nonempty ↔ ∀ i, l i < u i := by
  rw [interior_piBox]
  exact ⟨fun h i ↦ (h.some_mem i).1.trans (h.some_mem i).2,
    fun h ↦ ⟨fun i ↦ (l i + u i) / 2, fun i ↦ ⟨by linarith [h i], by linarith [h i]⟩⟩⟩

/-- `interior (euclideanBox l u)` is nonempty if and only if `l i < u i` for every coordinate `i`.
-/
@[simp] theorem nonempty_interior_euclideanBox_iff {l u : ι → ℝ} :
    (interior (euclideanBox l u)).Nonempty ↔ ∀ i, l i < u i := by
  rw [interior_euclideanBox]
  exact ⟨fun h i ↦ (h.some_mem i).1.trans (h.some_mem i).2,
    fun h ↦ ⟨WithLp.toLp 2 fun i ↦ (l i + u i) / 2,
      fun i ↦ ⟨by linarith [h i], by linarith [h i]⟩⟩⟩

/-- When `∀ i, l i ≤ u i`, the barycenter of the finite set of extreme points of `piBox l u` is
`fun i ↦ (l i + u i) / 2`. -/
theorem centroid_extremePoints_piBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    (isPolytope_piBox l u).extremePoints_finite.toFinset.centroid ℝ id =
      fun i ↦ (l i + u i) / 2 := by
  classical
  set V := (isPolytope_piBox l u).extremePoints_finite.toFinset
  have hmemV (x : ι → ℝ) : x ∈ V ↔ ∀ j, x j = l j ∨ x j = u j := by
    rw [Set.Finite.mem_toFinset, extremePoints_piBox hl]; rfl
  have hVne : V.Nonempty := ⟨l, (hmemV l).mpr fun _ ↦ Or.inl rfl⟩
  have hcard : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVne.card_pos.ne'
  rw [Finset.centroid_eq_centerMass V hVne id, Finset.centerMass]
  ext i
  simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_const, nsmul_eq_mul,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let flip : (ι → ℝ) → (ι → ℝ) := fun v j ↦ if j = i then l i + u i - v i else v j
  have hinv : Function.Involutive flip := fun v ↦ funext fun j ↦ by
    by_cases hji : j = i <;> simp [flip, hji]
  have hflip_mem {v : ι → ℝ} (hv : v ∈ V) : flip v ∈ V := (hmemV _).mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [flip, ↓reduceIte]
      rcases (hmemV v).mp hv j with h | h <;> [right; left] <;> linarith
    · simpa [flip, hji] using (hmemV v).mp hv j
  have hflip_sum : ∑ v ∈ V, flip v i = ∑ v ∈ V, v i :=
    Finset.sum_bijective flip hinv.bijective
      (fun v ↦ ⟨hflip_mem, fun hv ↦ hinv v ▸ hflip_mem hv⟩) (fun _ _ ↦ rfl)
  have hdouble : 2 * ∑ v ∈ V, v i = (V.card : ℝ) * (l i + u i) := by
    calc 2 * ∑ v ∈ V, v i
        = (∑ v ∈ V, v i) + ∑ v ∈ V, flip v i := by rw [hflip_sum]; ring
      _ = ∑ v ∈ V, (v i + flip v i) := Finset.sum_add_distrib.symm
      _ = ∑ _v ∈ V, (l i + u i) := Finset.sum_congr rfl fun _ _ ↦ by simp [flip]
      _ = (V.card : ℝ) * (l i + u i) := by simp [nsmul_eq_mul]; ring
  have hsum : ∑ v ∈ V, v i = (V.card : ℝ) * ((l i + u i) / 2) := by linarith
  rw [← Finset.mul_sum, hsum]; field_simp

/-- When `∀ i, l i ≤ u i`, the barycenter of the finite set of extreme points of
`euclideanBox l u` is `WithLp.toLp 2 fun i ↦ (l i + u i) / 2`. -/
theorem centroid_extremePoints_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    (isPolytope_euclideanBox l u).extremePoints_finite.toFinset.centroid ℝ id =
      WithLp.toLp 2 fun i ↦ (l i + u i) / 2 := by
  classical
  set V := (isPolytope_piBox l u).extremePoints_finite.toFinset
  set W := (isPolytope_euclideanBox l u).extremePoints_finite.toFinset
  have hVne : V.Nonempty := ⟨l, by
    rw [Set.Finite.mem_toFinset, extremePoints_piBox hl]; exact fun _ ↦ Or.inl rfl⟩
  have hW : W = V.image (EuclideanSpace.equiv ι ℝ).symm := by
    ext x
    simp only [W, V, Set.Finite.mem_toFinset, Finset.mem_image, extremePoints_euclideanBox hl,
      extremePoints_piBox hl, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
  have hWne : W.Nonempty := hW ▸ hVne.image _
  have hcV := congrFun (centroid_extremePoints_piBox hl)
  rw [Finset.centroid_eq_centerMass V hVne id, Finset.centerMass] at hcV
  rw [Finset.centroid_eq_centerMass W hWne id, Finset.centerMass, hW]
  have hinj := (EuclideanSpace.equiv ι ℝ).symm.injective
  rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  ext i
  simpa [Finset.centroidWeights_apply, Finset.card_image_of_injective V hinj] using hcV i

/-- `piBox l u` has its vertex centroid at `0` iff `(∀ i, l i ≤ u i) ∧ l + u = 0`. -/
theorem hasCentroidAtOrigin_piBox_iff {l u : ι → ℝ} :
    HasCentroidAtOrigin (piBox l u) ↔ (∀ i, l i ≤ u i) ∧ l + u = 0 := by
  rw [hasCentroidAtOrigin_def]; constructor
  · rintro ⟨V, ⟨v, hv⟩, hVeq, hcent⟩
    have hl := nonempty_piBox_iff.mp ⟨v, extremePoints_subset (hVeq ▸ Finset.mem_coe.mpr hv)⟩
    have hVfin : V = (isPolytope_piBox l u).extremePoints_finite.toFinset := by
      ext x; rw [← Finset.mem_coe, hVeq, Set.Finite.mem_toFinset]
    rw [hVfin, centroid_extremePoints_piBox hl] at hcent
    refine ⟨hl, funext fun i ↦ ?_⟩
    have hi := congrFun hcent i; simp only [Pi.zero_apply] at hi; change l i + u i = 0; linarith
  · rintro ⟨hl, hlu⟩
    refine ⟨(isPolytope_piBox l u).extremePoints_finite.toFinset,
      ⟨l, by rw [Set.Finite.mem_toFinset, extremePoints_piBox hl]; exact fun _ ↦ Or.inl rfl⟩,
      Set.Finite.coe_toFinset _, ?_⟩
    rw [centroid_extremePoints_piBox hl]
    ext i; have hi := congrFun hlu i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith

/-- `euclideanBox l u` has its vertex centroid at `0` iff `(∀ i, l i ≤ u i) ∧ l + u = 0`. -/
theorem hasCentroidAtOrigin_euclideanBox_iff {l u : ι → ℝ} :
    HasCentroidAtOrigin (euclideanBox l u) ↔ (∀ i, l i ≤ u i) ∧ l + u = 0 := by
  rw [hasCentroidAtOrigin_def]; constructor
  · rintro ⟨V, ⟨v, hv⟩, hVeq, hcent⟩
    have hl :=
      nonempty_euclideanBox_iff.mp ⟨v, extremePoints_subset (hVeq ▸ Finset.mem_coe.mpr hv)⟩
    have hVfin : V = (isPolytope_euclideanBox l u).extremePoints_finite.toFinset := by
      ext x; rw [← Finset.mem_coe, hVeq, Set.Finite.mem_toFinset]
    rw [hVfin, centroid_extremePoints_euclideanBox hl] at hcent
    refine ⟨hl, funext fun i ↦ ?_⟩
    have hi : (l i + u i) / 2 = 0 := by simpa using congrFun (congrArg WithLp.ofLp hcent) i
    change l i + u i = 0; linarith
  · rintro ⟨hl, hlu⟩
    refine ⟨(isPolytope_euclideanBox l u).extremePoints_finite.toFinset,
      ⟨WithLp.toLp 2 l, by
        rw [Set.Finite.mem_toFinset, extremePoints_euclideanBox hl]; exact fun _ ↦ Or.inl rfl⟩,
      Set.Finite.coe_toFinset _, ?_⟩
    rw [centroid_extremePoints_euclideanBox hl]
    ext i; have hi := congrFun hlu i
    change (l i + u i) / 2 = 0; simp only [Pi.add_apply, Pi.zero_apply] at hi; linarith

end FiniteProperties

section AffineDim
variable {ι : Type*} [Fintype ι]

/-- When `∀ i, l i ≤ u i`, `affineDim (piBox l u)` equals the number of coordinates with
`l i < u i`. -/
theorem affineDim_piBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    affineDim (piBox l u) = (Finset.univ.filter fun i ↦ l i < u i).card := by
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ l i < u i
  let e : S → (ι → ℝ) := fun i ↦ Pi.single i.val (1 : ℝ)
  have hli : LinearIndependent ℝ e :=
    (Pi.linearIndependent_single_one ι ℝ).comp Subtype.val Subtype.val_injective
  have hspan : vectorSpan ℝ (piBox l u) = Submodule.span ℝ (Set.range e) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      dsimp only
      have hdecomp : x -ᵥ y = ∑ i ∈ S, (x i - y i) • Pi.single i (1 : ℝ) := by
        ext j
        simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hjS : j ∈ S
        · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
            (fun hnot ↦ False.elim (hnot hjS))]; simp
        · rw [Finset.sum_eq_zero fun k hk ↦ by
            have hjk : j ≠ k := fun h ↦ hjS (h ▸ hk); simp [hjk]]
          have hnot : ¬ l j < u j := fun hlt ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          linarith [hl j, not_lt.mp hnot, (hx j).1, (hx j).2, (hy j).1, (hy j).2]
      rw [hdecomp, ← Finset.sum_attach S]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have hlt : l i.val < u i.val := (Finset.mem_filter.mp i.property).2
      have hne : u i.val - l i.val ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hl_mem : l ∈ piBox l u := fun j ↦ ⟨le_rfl, hl j⟩
      have hupd_mem : Function.update l i.val (u i.val) ∈ piBox l u := fun j ↦ by
        rcases eq_or_ne j i.val with rfl | hji <;> simp [*, hl _]
      have hdiff : Function.update l i.val (u i.val) -ᵥ l = (u i.val - l i.val) • e i := by
        ext j; rcases eq_or_ne j i.val with rfl | hji <;> simp [e, *]
      have hmem := vsub_mem_vectorSpan ℝ hupd_mem hl_mem
      rw [hdiff] at hmem
      simpa [inv_smul_smul₀ hne] using (vectorSpan ℝ (piBox l u)).smul_mem (u i.val -
          l i.val)⁻¹ hmem
  rw [affineDim_def, hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- When `∀ i, l i ≤ u i`, `affineDim (euclideanBox l u)` equals the number of coordinates with
`l i < u i`. -/
theorem affineDim_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    affineDim (euclideanBox l u) = (Finset.univ.filter fun i ↦ l i < u i).card := by
  rw [← image_toEuclideanAff_piBox, affineDim_image_affineEquiv, affineDim_piBox hl]

/-- For `∀ i, l i ≤ u i`, `affineDim (piBox l u) = Fintype.card ι` iff `∀ i, l i < u i`. -/
theorem affineDim_piBox_eq_card_iff_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    affineDim (piBox l u) = Fintype.card ι ↔ ∀ i, l i < u i := by
  rw [affineDim_piBox hl, ← Finset.card_univ, Finset.card_filter_eq_iff]; simp

/-- For `∀ i, l i ≤ u i`, `affineDim (euclideanBox l u) = Fintype.card ι` iff `∀ i, l i < u i`. -/
theorem affineDim_euclideanBox_eq_card_iff_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    affineDim (euclideanBox l u) = Fintype.card ι ↔ ∀ i, l i < u i := by
  rw [affineDim_euclideanBox hl, ← Finset.card_univ, Finset.card_filter_eq_iff]; simp

/-- `piBox l u` is nonempty and has affine dimension `Fintype.card ι` iff `∀ i, l i < u i`. -/
theorem nonempty_and_affineDim_piBox_eq_card_iff {l u : ι → ℝ} :
    (piBox l u).Nonempty ∧ affineDim (piBox l u) = Fintype.card ι ↔ ∀ i, l i < u i :=
  ⟨fun ⟨hne, hdim⟩ ↦ (affineDim_piBox_eq_card_iff_of_le (nonempty_piBox_iff.mp hne)).mp hdim,
   fun hlt ↦ ⟨nonempty_piBox_iff.mpr fun i ↦ (hlt i).le,
      (affineDim_piBox_eq_card_iff_of_le fun i ↦ (hlt i).le).mpr hlt⟩⟩

/-- `euclideanBox l u` is nonempty and has affine dimension `Fintype.card ι` iff `∀ i, l i < u i`.
-/
theorem nonempty_and_affineDim_euclideanBox_eq_card_iff {l u : ι → ℝ} :
    (euclideanBox l u).Nonempty ∧ affineDim (euclideanBox l u) = Fintype.card ι ↔
      ∀ i, l i < u i :=
  ⟨fun ⟨hne, hdim⟩ ↦
      (affineDim_euclideanBox_eq_card_iff_of_le (nonempty_euclideanBox_iff.mp hne)).mp hdim,
   fun hlt ↦ ⟨nonempty_euclideanBox_iff.mpr fun i ↦ (hlt i).le,
      (affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hlt i).le).mpr hlt⟩⟩

/-- On a nonempty index type `ι`, `affineDim (piBox l u) = Fintype.card ι` iff `∀ i, l i < u i`. -/
theorem affineDim_piBox_eq_card_iff [Nonempty ι] {l u : ι → ℝ} :
    affineDim (piBox l u) = Fintype.card ι ↔ ∀ i, l i < u i := by
  by_cases hl : ∀ i, l i ≤ u i
  · exact affineDim_piBox_eq_card_iff_of_le hl
  · refine ⟨fun hdim ↦ False.elim ?_, fun hlt ↦ False.elim (hl fun i ↦ (hlt i).le)⟩
    rw [piBox_eq_empty_of_not_forall_le hl, affineDim_empty] at hdim
    exact Fintype.card_pos.ne hdim

/-- On a nonempty index type `ι`, `affineDim (euclideanBox l u) = Fintype.card ι` iff
`∀ i, l i < u i`. -/
theorem affineDim_euclideanBox_eq_card_iff [Nonempty ι] {l u : ι → ℝ} :
    affineDim (euclideanBox l u) = Fintype.card ι ↔ ∀ i, l i < u i := by
  rw [← image_toEuclideanAff_piBox, affineDim_image_affineEquiv, affineDim_piBox_eq_card_iff]

end AffineDim

/-! ### Complete face lattice and face polynomials -/

section CoordinateFacesGeneral
variable {ι : Type*}

private lemma piBoxFace_eq_piBox [DecidableEq ι] {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) :
    piBoxFace l u I₀ I₁ =
      piBox (fun i ↦ if i ∈ I₁ then u i else l i) (fun i ↦ if i ∈ I₀ then l i else u i) := by
  ext x; simp only [mem_piBoxFace_iff, mem_piBox_iff]
  constructor
  · rintro ⟨hx, hx₀, hx₁⟩ i
    exact ⟨by split_ifs with hi₁; exacts [(hx₁ i hi₁).ge, (hx i).1],
      by split_ifs with hi₀; exacts [(hx₀ i hi₀).le, (hx i).2]⟩
  · intro hx
    refine ⟨fun i ↦ ?_, fun i hi₀ ↦ ?_, fun i hi₁ ↦ ?_⟩
    · have hxi := hx i
      exact ⟨by by_cases hi₁ : i ∈ I₁ <;> simp only [hi₁, ↓reduceIte] at hxi
                exacts [(hl i).trans hxi.1, hxi.1],
        by by_cases hi₀ : i ∈ I₀ <;> simp only [hi₀, ↓reduceIte] at hxi
           exacts [hxi.2.trans (hl i), hxi.2]⟩
    · have hxi := hx i; simp only [hi₀, Finset.disjoint_left.mp hdisj hi₀, ↓reduceIte] at hxi
      exact le_antisymm hxi.2 hxi.1
    · have hxi := hx i; simp only [Finset.disjoint_right.mp hdisj hi₁, hi₁, ↓reduceIte] at hxi
      exact le_antisymm hxi.2 hxi.1

/-- When `∀ i, l i ≤ u i` and `Disjoint I₀ I₁`, `piBoxFace l u I₀ I₁` is nonempty. -/
theorem piBoxFace_nonempty {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) {I₀ I₁ : Finset ι}
    (hdisj : Disjoint I₀ I₁) : (piBoxFace l u I₀ I₁).Nonempty := by
  classical
  rw [piBoxFace_eq_piBox hl hdisj, nonempty_piBox_iff]
  intro i; by_cases hi₀ : i ∈ I₀
  · simp [hi₀, Finset.disjoint_left.mp hdisj hi₀]
  · by_cases hi₁ : i ∈ I₁ <;> simp [hi₀, hi₁, hl i]

/-- When `∀ i, l i ≤ u i` and `Disjoint I₀ I₁`, `euclideanBoxFace l u I₀ I₁` is nonempty. -/
theorem euclideanBoxFace_nonempty {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) {I₀ I₁ : Finset ι}
    (hdisj : Disjoint I₀ I₁) : (euclideanBoxFace l u I₀ I₁).Nonempty := by
  rw [← image_symm_equiv_piBoxFace]; exact (piBoxFace_nonempty hl hdisj).image _

/-- Every coordinate face `piBoxFace l u I₀ I₁` is an exposed face of `piBox l u`. -/
theorem isFace_piBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    IsFace (piBox l u) (piBoxFace l u I₀ I₁) := by
  rw [isFace_iff]; rintro ⟨x₀, hx₀⟩
  let φ : StrongDual ℝ (ι → ℝ) :=
    (∑ i ∈ I₁, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) -
      ∑ i ∈ I₀, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hφ (y : ι → ℝ) : φ y = (∑ i ∈ I₁, y i) - ∑ i ∈ I₀, y i := by simp [φ]
  refine ⟨φ, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, hx₀_eq, hx₁_eq⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [hφ, hφ, Finset.sum_congr rfl hx₁_eq, Finset.sum_congr rfl hx₀_eq]
    exact sub_le_sub (Finset.sum_le_sum fun i _ ↦ (hy i).2) (Finset.sum_le_sum fun i _ ↦ (hy i).1)
  · rintro x ⟨hx, hmax⟩
    have hx₀_max := hmax x₀ hx₀.1
    rw [hφ, hφ, Finset.sum_congr rfl hx₀.2.2, Finset.sum_congr rfl hx₀.2.1] at hx₀_max
    have hle₁ : ∑ i ∈ I₁, x i ≤ ∑ i ∈ I₁, u i := Finset.sum_le_sum fun i _ ↦ (hx i).2
    have hle₀ : ∑ i ∈ I₀, l i ≤ ∑ i ∈ I₀, x i := Finset.sum_le_sum fun i _ ↦ (hx i).1
    exact ⟨hx,
      fun i hi ↦ ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hx j).1).mp (by linarith) i hi).symm,
      fun i hi ↦ (Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hx j).2).mp (by linarith) i hi⟩

/-- Every coordinate face `euclideanBoxFace l u I₀ I₁` is an exposed face of `euclideanBox l u`. -/
theorem isFace_euclideanBoxFace (l u : ι → ℝ) (I₀ I₁ : Finset ι) :
    IsFace (euclideanBox l u) (euclideanBoxFace l u I₀ I₁) := by
  rw [← image_symm_equiv_piBox, ← image_symm_equiv_piBoxFace]
  exact isFace_image_continuousLinearEquiv (EuclideanSpace.equiv ι ℝ).symm
    (isFace_piBoxFace l u I₀ I₁)

private lemma subset_of_piBoxFace_subset {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i)
    {A₀ A₁ B₀ B₁ : Finset ι} (hA : Disjoint A₀ A₁)
    (hB₀ : ∀ i ∈ B₀, l i < u i) (hB₁ : ∀ i ∈ B₁, l i < u i)
    (hAB : piBoxFace l u A₀ A₁ ⊆ piBoxFace l u B₀ B₁) : B₀ ⊆ A₀ ∧ B₁ ⊆ A₁ := by
  classical
  let p : ι → ℝ := fun i ↦ if i ∈ A₀ then l i else if i ∈ A₁ then u i else (l i + u i) / 2
  have hpA : p ∈ piBoxFace l u A₀ A₁ := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ by simp [p, hi],
      fun i hi ↦ by simp [p, Finset.disjoint_right.mp hA hi, hi]⟩
    dsimp only [p]; split_ifs
    · exact ⟨le_rfl, hl i⟩
    · exact ⟨hl i, le_rfl⟩
    · exact ⟨by linarith [hl i], by linarith [hl i]⟩
  have hpB := hAB hpA
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hpi := hpB.2.1 i hi; have hlt := hB₀ i hi
    by_contra hnot
    by_cases hi₁ : i ∈ A₁ <;> (simp only [p, hnot, hi₁, ↓reduceIte] at hpi; linarith)
  · have hpi := hpB.2.2 i hi; have hlt := hB₁ i hi
    by_cases hi₀ : i ∈ A₀
    · simp only [p, hi₀, ↓reduceIte] at hpi; linarith
    · by_contra hnot; simp only [p, hi₀, hnot, ↓reduceIte] at hpi; linarith

/-- Uniqueness of `(I₀, I₁)` for `piBoxFace l u I₀ I₁` when `∀ i, l i < u i`. -/
theorem piBoxFace_eq_iff {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {I₀ I₁ J₀ J₁ : Finset ι} (hI : Disjoint I₀ I₁) (hJ : Disjoint J₀ J₁) :
    piBoxFace l u I₀ I₁ = piBoxFace l u J₀ J₁ ↔ I₀ = J₀ ∧ I₁ = J₁ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁]⟩
  have hl_le : ∀ i, l i ≤ u i := fun i ↦ (hl i).le
  obtain ⟨hJ₀I₀, hJ₁I₁⟩ :=
    subset_of_piBoxFace_subset hl_le hI (fun i _ ↦ hl i) (fun i _ ↦ hl i) heq.le
  obtain ⟨hI₀J₀, hI₁J₁⟩ :=
    subset_of_piBoxFace_subset hl_le hJ (fun i _ ↦ hl i) (fun i _ ↦ hl i) heq.ge
  exact ⟨Finset.Subset.antisymm hI₀J₀ hJ₀I₀, Finset.Subset.antisymm hI₁J₁ hJ₁I₁⟩

/-- Uniqueness of `(I₀, I₁)` for `euclideanBoxFace l u I₀ I₁` when `∀ i, l i < u i`. -/
theorem euclideanBoxFace_eq_iff {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {I₀ I₁ J₀ J₁ : Finset ι} (hI : Disjoint I₀ I₁) (hJ : Disjoint J₀ J₁) :
    euclideanBoxFace l u I₀ I₁ = euclideanBoxFace l u J₀ J₁ ↔ I₀ = J₀ ∧ I₁ = J₁ := by
  rw [← image_symm_equiv_piBoxFace, ← image_symm_equiv_piBoxFace,
    (EuclideanSpace.equiv ι ℝ).symm.injective.image_injective.eq_iff, piBoxFace_eq_iff hl hI hJ]

end CoordinateFacesGeneral

section FaceLatticeFinite
variable {ι : Type*} [Finite ι]

private def piBoxLowerAffine (l : ι → ℝ) (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := l i - x i
  linear := -(LinearMap.proj i)
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.neg_apply, LinearMap.proj_apply]; ring
  cont := continuous_const.sub (continuous_apply i)

private def piBoxUpperAffine (u : ι → ℝ) (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := x i - u i
  linear := LinearMap.proj i
  map_vadd' p v := by simp only [vadd_eq_add, Pi.add_apply, LinearMap.proj_apply]; ring
  cont := (continuous_apply i).sub continuous_const

private theorem exists_active_piBoxFace_of_isFace {l u : ι → ℝ} {F : Set (ι → ℝ)}
    (hF : IsFace (piBox l u) F) (hFne : F.Nonempty) :
    ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧
      (∀ i ∈ I₀, l i < u i) ∧ (∀ i ∈ I₁, l i < u i) ∧ F = piBoxFace l u I₀ I₁ := by
  classical
  have := Fintype.ofFinite ι
  have hl : ∀ i, l i ≤ u i := nonempty_piBox_iff.mp (hFne.mono hF.subset)
  let g : ι ⊕ ι → ((ι → ℝ) →ᴬ[ℝ] ℝ) := Sum.elim (piBoxLowerAffine l) (piBoxUpperAffine u)
  have hbox : piBox l u = {x | ∀ s, g s x ≤ 0} := by
    ext x; simp only [mem_piBox_iff, Sum.forall, g, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ⟨?_, ?_⟩⟩
    · change l i - x i ≤ 0; linarith [(h i).1]
    · change x i - u i ≤ 0; linarith [(h i).2]
    · have := h₁ i; change l i - x i ≤ 0 at this; linarith
    · have := h₂ i; change x i - u i ≤ 0 at this; linarith
  have htight := isFace_eq_inter_tight_defining g hbox hF hFne
  let I₀ : Finset ι := Finset.univ.filter fun i ↦ l i < u i ∧ ∀ y ∈ F, y i = l i
  let I₁ : Finset ι := Finset.univ.filter fun i ↦ l i < u i ∧ ∀ y ∈ F, y i = u i
  have hdisj : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]; intro i hi₀ hi₁; obtain ⟨y₀, hy₀⟩ := hFne
    linarith [(Finset.mem_filter.mp hi₀).2.1, (Finset.mem_filter.mp hi₀).2.2 y₀ hy₀,
      (Finset.mem_filter.mp hi₁).2.2 y₀ hy₀]
  refine ⟨I₀, I₁, hdisj, fun i hi ↦ (Finset.mem_filter.mp hi).2.1,
    fun i hi ↦ (Finset.mem_filter.mp hi).2.1, ?_⟩
  rw [htight]; ext x
  simp only [Set.mem_sep_iff, Sum.forall, g, Sum.elim_inl, Sum.elim_inr, mem_piBoxFace_iff]
  refine and_congr_right fun hx ↦ ⟨fun ⟨hL, hU⟩ ↦ ⟨fun i hi₀ ↦ ?_, fun i hi₁ ↦ ?_⟩,
    fun ⟨hx₀, hx₁⟩ ↦ ⟨fun i hall ↦ ?_, fun i hall ↦ ?_⟩⟩
  · have h0 : l i - x i = 0 := hL i fun y hy ↦ by
      change l i - y i = 0; linarith [(Finset.mem_filter.mp hi₀).2.2 y hy]
    linarith
  · have h0 : x i - u i = 0 := hU i fun y hy ↦ by
      change y i - u i = 0; linarith [(Finset.mem_filter.mp hi₁).2.2 y hy]
    linarith
  · change l i - x i = 0
    by_cases hlt : l i < u i
    · linarith [hx₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, fun y hy ↦ by
        have := hall y hy; change l i - y i = 0 at this; linarith⟩)]
    · linarith [hl i, not_lt.mp hlt, (hx i).1, (hx i).2]
  · change x i - u i = 0
    by_cases hlt : l i < u i
    · linarith [hx₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, fun y hy ↦ by
        have := hall y hy; change y i - u i = 0 at this; linarith⟩)]
    · linarith [hl i, not_lt.mp hlt, (hx i).1, (hx i).2]

/-- A nonempty subset `F` is a face of `piBox l u` iff `F = piBoxFace l u I₀ I₁` for disjoint
`I₀, I₁ : Finset ι`. -/
theorem isFace_piBox_iff {l u : ι → ℝ} {F : Set (ι → ℝ)} (hFne : F.Nonempty) :
    IsFace (piBox l u) F ↔ ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧ F = piBoxFace l u I₀ I₁ :=
  ⟨fun hF ↦ let ⟨I₀, I₁, hdisj, _, _, hEq⟩ := exists_active_piBoxFace_of_isFace hF hFne
      ⟨I₀, I₁, hdisj, hEq⟩,
   fun ⟨I₀, I₁, _, hFeq⟩ ↦ hFeq ▸ isFace_piBoxFace l u I₀ I₁⟩

/-- A nonempty subset `F` is a face of `euclideanBox l u` iff `F = euclideanBoxFace l u I₀ I₁` for
disjoint `I₀, I₁ : Finset ι`. -/
theorem isFace_euclideanBox_iff {l u : ι → ℝ} {F : Set (EuclideanSpace ℝ ι)} (hFne : F.Nonempty) :
    IsFace (euclideanBox l u) F ↔
      ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧ F = euclideanBoxFace l u I₀ I₁ := by
  rw [isFace_euclideanBox_iff_piBox, isFace_piBox_iff (hFne.image _)]
  refine exists_congr fun I₀ ↦ exists_congr fun I₁ ↦ and_congr_right fun _ ↦ ?_
  rw [← image_symm_equiv_piBoxFace]
  exact ⟨fun h ↦ by rw [← image_toEuclideanAff_symm_image F, h]; rfl,
    fun h ↦ by rw [h]; exact symm_image_toEuclideanAff_image _⟩

end FaceLatticeFinite

section FaceLatticeFintype
variable {ι : Type*} [Fintype ι]

private lemma affineDim_piBoxFace_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁)
    (hI₀ : ∀ i ∈ I₀, l i < u i) (hI₁ : ∀ i ∈ I₁, l i < u i) :
    affineDim (piBoxFace l u I₀ I₁) =
      (Finset.univ.filter fun i ↦ l i < u i).card - (I₀.card + I₁.card) := by
  classical
  let l' : ι → ℝ := fun i ↦ if i ∈ I₁ then u i else l i
  let u' : ι → ℝ := fun i ↦ if i ∈ I₀ then l i else u i
  have hl' : ∀ i, l' i ≤ u' i := fun i ↦ by
    dsimp only [l', u']; by_cases hi₀ : i ∈ I₀
    · simp [hi₀, Finset.disjoint_left.mp hdisj hi₀]
    · by_cases hi₁ : i ∈ I₁ <;> simp [hi₀, hi₁, hl i]
  rw [piBoxFace_eq_piBox hl hdisj, affineDim_piBox hl']
  set S : Finset ι := Finset.univ.filter fun i ↦ l i < u i
  have hfilt : (Finset.univ.filter fun i ↦ l' i < u' i) = S \ (I₀ ∪ I₁) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, not_or, S, l', u']
    by_cases hi₀ : i ∈ I₀
    · simp [hi₀, Finset.disjoint_left.mp hdisj hi₀]
    · by_cases hi₁ : i ∈ I₁ <;> simp [hi₀, hi₁]
  have hsub : I₀ ∪ I₁ ⊆ S := Finset.union_subset
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₀ i hi⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₁ i hi⟩)
  rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj]

/-- When `∀ i, l i < u i` and `Disjoint I₀ I₁`, `affineDim (piBoxFace l u I₀ I₁) =
Fintype.card ι - (I₀.card + I₁.card)`. -/
theorem affineDim_piBoxFace {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) :
    affineDim (piBoxFace l u I₀ I₁) = Fintype.card ι - (I₀.card + I₁.card) := by
  rw [affineDim_piBoxFace_of_le (fun i ↦ (hl i).le) hdisj (fun i _ ↦ hl i) (fun i _ ↦ hl i),
    Finset.filter_true_of_mem fun i _ ↦ hl i, Finset.card_univ]

/-- When `∀ i, l i < u i` and `Disjoint I₀ I₁`, `affineDim (euclideanBoxFace l u I₀ I₁) =
Fintype.card ι - (I₀.card + I₁.card)`. -/
theorem affineDim_euclideanBoxFace {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) :
    affineDim (euclideanBoxFace l u I₀ I₁) = Fintype.card ι - (I₀.card + I₁.card) := by
  rw [← image_symm_equiv_piBoxFace]
  exact (affineDim_image_affineEquiv (toEuclideanAff ι) (piBoxFace l u I₀ I₁)).trans
    (affineDim_piBoxFace hl hdisj)

/-- **Hyperrectangle face-polynomial theorem** (`∀ i, l i < u i`):
`facePoly (piBox l u) = (2 + X) ^ Fintype.card ι`. -/
theorem facePoly_piBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    facePoly (piBox l u) = (2 + Polynomial.X) ^ Fintype.card ι := by
  classical
  rw [facePoly_eq_sum_nonemptyFaces (isPolytope_piBox l u)]
  let I₀ : (ι → Fin 3) → Finset ι := fun τ ↦ Finset.univ.filter fun i ↦ τ i = 0
  let I₁ : (ι → Fin 3) → Finset ι := fun τ ↦ Finset.univ.filter fun i ↦ τ i = 1
  let I₂ : (ι → Fin 3) → Finset ι := fun τ ↦ Finset.univ.filter fun i ↦ τ i = 2
  have hdisj (τ : ι → Fin 3) : Disjoint (I₀ τ) (I₁ τ) := by
    rw [Finset.disjoint_left]; intro i hi₀ hi₁
    have h0 := (Finset.mem_filter.mp hi₀).2; have h1 := (Finset.mem_filter.mp hi₁).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hcard_part (τ : ι → Fin 3) :
      (I₀ τ).card + (I₁ τ).card + (I₂ τ).card = Fintype.card ι := by
    have hd012 : Disjoint (I₀ τ ∪ I₁ τ) (I₂ τ) := by
      rw [Finset.disjoint_left]; intro i hi01 hi2
      have h2 := (Finset.mem_filter.mp hi2).2
      rcases Finset.mem_union.mp hi01 with h | h <;>
        (have hc := (Finset.mem_filter.mp h).2; rw [h2] at hc; exact absurd hc (by decide))
    have huniv : (I₀ τ ∪ I₁ τ) ∪ I₂ τ = Finset.univ := by
      ext i; simp only [I₀, I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      generalize τ i = c; fin_cases c <;> simp
    rw [← Finset.card_union_of_disjoint (hdisj τ), ← Finset.card_union_of_disjoint hd012, huniv,
      Finset.card_univ]
  have hbij : ∑ F ∈ (isPolytope_piBox l u).nonemptyFacesFinset,
      (Polynomial.X : ℤ[X]) ^ affineDim F =
      ∑ τ : ι → Fin 3, (Polynomial.X : ℤ[X]) ^ (I₂ τ).card := by
    symm
    refine Finset.sum_bij (fun τ _ ↦ piBoxFace l u (I₀ τ) (I₁ τ)) ?_ ?_ ?_ ?_
    · intro τ _
      exact (isPolytope_piBox l u).mem_nonemptyFacesFinset_iff.mpr
        ⟨isFace_piBoxFace l u _ _, piBoxFace_nonempty (fun i ↦ (hl i).le) (hdisj τ)⟩
    · intro τ₁ _ τ₂ _ heq
      obtain ⟨h0eq, h1eq⟩ := (piBoxFace_eq_iff hl (hdisj τ₁) (hdisj τ₂)).mp heq
      ext i
      have hc0 : τ₁ i = 0 ↔ τ₂ i = 0 := by
        simpa [I₀] using Finset.ext_iff.mp h0eq i
      have hc1 : τ₁ i = 1 ↔ τ₂ i = 1 := by
        simpa [I₁] using Finset.ext_iff.mp h1eq i
      generalize τ₁ i = c₁ at hc0 hc1; generalize τ₂ i = c₂ at hc0 hc1
      fin_cases c₁ <;> fin_cases c₂ <;> simp_all
    · intro F hFmem
      obtain ⟨hFace, hFne⟩ := (isPolytope_piBox l u).mem_nonemptyFacesFinset_iff.mp hFmem
      obtain ⟨J₀, J₁, hJdisj, rfl⟩ := (isFace_piBox_iff hFne).mp hFace
      let τ : ι → Fin 3 := fun i ↦ if i ∈ J₀ then 0 else if i ∈ J₁ then 1 else 2
      refine ⟨τ, Finset.mem_univ τ, congrArg₂ (piBoxFace l u) (Finset.ext fun i ↦ ?_)
        (Finset.ext fun i ↦ ?_)⟩
      · simp only [I₀, τ, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : i ∈ J₀
        · simp [h0]
        · by_cases h1 : i ∈ J₁ <;> simp [h0, h1]
      · simp only [I₁, τ, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : i ∈ J₀
        · simp [h0, Finset.disjoint_left.mp hJdisj h0]
        · by_cases h1 : i ∈ J₁ <;> simp [h0, h1]
    · intro τ _
      rw [affineDim_piBoxFace hl (hdisj τ)]; have := hcard_part τ; congr 1; omega
  rw [hbij]
  have hterm (τ : ι → Fin 3) :
      (Polynomial.X : ℤ[X]) ^ (I₂ τ).card =
        ∏ i : ι, (if τ i = 2 then (Polynomial.X : ℤ[X]) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun (_ : ι) (c : Fin 3) ↦
    if c = 2 then (Polynomial.X : ℤ[X]) else 1)]
  have hsum3 : (∑ c : Fin 3, if c = 2 then (Polynomial.X : ℤ[X]) else 1) = 2 + Polynomial.X := by
    rw [Fin.sum_univ_three]; simp; ring
  simp_rw [hsum3]; rw [Finset.prod_const, Finset.card_univ]

/-- **Hyperrectangle face-polynomial theorem** on `EuclideanSpace ℝ ι` (`∀ i, l i < u i`):
`facePoly (euclideanBox l u) = (2 + X) ^ Fintype.card ι`. -/
theorem facePoly_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    facePoly (euclideanBox l u) = (2 + Polynomial.X) ^ Fintype.card ι := by
  rw [← image_toEuclideanAff_piBox, facePoly_image_affineEquiv, facePoly_piBox hl]

/-- For `∀ i, l i < u i`, `faceCount (piBox l u) k =
2 ^ (Fintype.card ι - k) * (Fintype.card ι).choose k`. -/
theorem faceCount_piBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) (k : ℕ) :
    faceCount (piBox l u) k = 2 ^ (Fintype.card ι - k) * (Fintype.card ι).choose k := by
  have hcoeff : (faceCount (piBox l u) k : ℤ) =
      (2 ^ (Fintype.card ι - k) * (Fintype.card ι).choose k : ℕ) := by
    rw [← coeff_facePoly, facePoly_piBox hl,
      show (2 + Polynomial.X : ℤ[X]) = Polynomial.X + Polynomial.C 2 by simp [add_comm],
      Polynomial.coeff_X_add_C_pow]
    push_cast; rfl
  exact_mod_cast hcoeff

/-- For `∀ i, l i < u i`, `faceCount (euclideanBox l u) k =
2 ^ (Fintype.card ι - k) * (Fintype.card ι).choose k`. -/
theorem faceCount_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) (k : ℕ) :
    faceCount (euclideanBox l u) k = 2 ^ (Fintype.card ι - k) * (Fintype.card ι).choose k := by
  rw [← image_toEuclideanAff_piBox, faceCount_image_affineEquiv, faceCount_piBox hl k]

end FaceLatticeFintype

/-! ### Exact facet classification, slice distinctness, and subface facet counts -/

section SliceDistinctness
variable {ι : Type*}

private lemma piBoxLowerSlice_ne_piBoxUpperSlice_of_le {l u : ι → ℝ} (hl : ∀ k, l k ≤ u k)
    (i : ι) {j : ι} (hj : l j < u j) :
    piBoxLowerSlice l u i ≠ piBoxUpperSlice l u j := fun heq ↦ by
  have hmem : l ∈ piBoxLowerSlice l u i := ⟨fun k ↦ ⟨le_rfl, hl k⟩, rfl⟩
  rw [heq] at hmem; exact hj.ne hmem.2

private lemma piBoxLowerSlice_inj_of_le {l u : ι → ℝ} (hl : ∀ k, l k ≤ u k)
    {i j : ι} (hj : l j < u j) (heq : piBoxLowerSlice l u i = piBoxLowerSlice l u j) :
    i = j := by
  classical
  by_contra hij
  let x : ι → ℝ := Function.update u i (l i)
  have hx : x ∈ piBoxLowerSlice l u i :=
    ⟨fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [x, *, hl _], by simp [x]⟩
  rw [heq] at hx
  have hxj := hx.2; simp only [x, Function.update_of_ne (Ne.symm hij)] at hxj
  exact hj.ne' hxj

private lemma piBoxUpperSlice_inj_of_le {l u : ι → ℝ} (hl : ∀ k, l k ≤ u k)
    {i j : ι} (hj : l j < u j) (heq : piBoxUpperSlice l u i = piBoxUpperSlice l u j) :
    i = j := by
  classical
  by_contra hij
  let x : ι → ℝ := Function.update l i (u i)
  have hx : x ∈ piBoxUpperSlice l u i :=
    ⟨fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [x, *, hl _], by simp [x]⟩
  rw [heq] at hx
  have hxj := hx.2; simp only [x, Function.update_of_ne (Ne.symm hij)] at hxj
  exact hj.ne hxj

/-- Under `∀ k, l k < u k`, lower and upper slices of `piBox l u` are always distinct. -/
theorem piBoxLowerSlice_ne_piBoxUpperSlice {l u : ι → ℝ} (hl : ∀ k, l k < u k) (i j : ι) :
    piBoxLowerSlice l u i ≠ piBoxUpperSlice l u j :=
  piBoxLowerSlice_ne_piBoxUpperSlice_of_le (fun k ↦ (hl k).le) i (hl j)

/-- Under `∀ k, l k < u k`, lower and upper slices of `euclideanBox l u` are always distinct. -/
theorem euclideanBoxLowerSlice_ne_euclideanBoxUpperSlice {l u : ι → ℝ}
    (hl : ∀ k, l k < u k) (i j : ι) :
    euclideanBoxLowerSlice l u i ≠ euclideanBoxUpperSlice l u j := fun heq ↦
  piBoxLowerSlice_ne_piBoxUpperSlice hl i j <| by
    rw [← image_equiv_euclideanBoxLowerSlice, ← image_equiv_euclideanBoxUpperSlice, heq]

/-- Under `∀ k, l k < u k`, `piBoxLowerSlice l u i = piBoxLowerSlice l u j` iff `i = j`. -/
theorem piBoxLowerSlice_eq_iff {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι} :
    piBoxLowerSlice l u i = piBoxLowerSlice l u j ↔ i = j :=
  ⟨piBoxLowerSlice_inj_of_le (fun k ↦ (hl k).le) (hl j), fun h ↦ h ▸ rfl⟩

/-- Under `∀ k, l k < u k`, `piBoxLowerSlice l u` is injective. -/
theorem piBoxLowerSlice_inj {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι}
    (h : piBoxLowerSlice l u i = piBoxLowerSlice l u j) : i = j :=
  (piBoxLowerSlice_eq_iff hl).mp h

/-- Under `∀ k, l k < u k`, `euclideanBoxLowerSlice l u i = euclideanBoxLowerSlice l u j` iff
`i = j`. -/
theorem euclideanBoxLowerSlice_eq_iff {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι} :
    euclideanBoxLowerSlice l u i = euclideanBoxLowerSlice l u j ↔ i = j :=
  ⟨fun h ↦ piBoxLowerSlice_inj hl (by
      rw [← image_equiv_euclideanBoxLowerSlice, ← image_equiv_euclideanBoxLowerSlice, h]),
   fun h ↦ h ▸ rfl⟩

/-- Under `∀ k, l k < u k`, `euclideanBoxLowerSlice l u` is injective. -/
theorem euclideanBoxLowerSlice_inj {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι}
    (h : euclideanBoxLowerSlice l u i = euclideanBoxLowerSlice l u j) : i = j :=
  (euclideanBoxLowerSlice_eq_iff hl).mp h

/-- Under `∀ k, l k < u k`, `piBoxUpperSlice l u i = piBoxUpperSlice l u j` iff `i = j`. -/
theorem piBoxUpperSlice_eq_iff {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι} :
    piBoxUpperSlice l u i = piBoxUpperSlice l u j ↔ i = j :=
  ⟨piBoxUpperSlice_inj_of_le (fun k ↦ (hl k).le) (hl j), fun h ↦ h ▸ rfl⟩

/-- Under `∀ k, l k < u k`, `piBoxUpperSlice l u` is injective. -/
theorem piBoxUpperSlice_inj {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι}
    (h : piBoxUpperSlice l u i = piBoxUpperSlice l u j) : i = j :=
  (piBoxUpperSlice_eq_iff hl).mp h

/-- Under `∀ k, l k < u k`, `euclideanBoxUpperSlice l u i = euclideanBoxUpperSlice l u j` iff
`i = j`. -/
theorem euclideanBoxUpperSlice_eq_iff {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι} :
    euclideanBoxUpperSlice l u i = euclideanBoxUpperSlice l u j ↔ i = j :=
  ⟨fun h ↦ piBoxUpperSlice_inj hl (by
      rw [← image_equiv_euclideanBoxUpperSlice, ← image_equiv_euclideanBoxUpperSlice, h]),
   fun h ↦ h ▸ rfl⟩

/-- Under `∀ k, l k < u k`, `euclideanBoxUpperSlice l u` is injective. -/
theorem euclideanBoxUpperSlice_inj {l u : ι → ℝ} (hl : ∀ k, l k < u k) {i j : ι}
    (h : euclideanBoxUpperSlice l u i = euclideanBoxUpperSlice l u j) : i = j :=
  (euclideanBoxUpperSlice_eq_iff hl).mp h

end SliceDistinctness

section FacetsFinite
variable {ι : Type*} [Finite ι]

private lemma isFacet_piBoxFace_of_card_one {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁)
    (hI₀ : ∀ i ∈ I₀, l i < u i) (hI₁ : ∀ i ∈ I₁, l i < u i) (hcard : I₀.card + I₁.card = 1) :
    IsFacet (piBox l u) (piBoxFace l u I₀ I₁) := by
  classical
  have := Fintype.ofFinite ι
  have hsub : I₀ ∪ I₁ ⊆ Finset.univ.filter fun i ↦ l i < u i := Finset.union_subset
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₀ i hi⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₁ i hi⟩)
  have hpos : 1 ≤ (Finset.univ.filter fun i ↦ l i < u i).card := by
    have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj, hcard] at this
    exact this
  have hdim : affineDim (piBoxFace l u I₀ I₁) + 1 = affineDim (piBox l u) := by
    rw [affineDim_piBoxFace_of_le hl hdisj hI₀ hI₁, affineDim_piBox hl, hcard]; omega
  exact isFacet_iff.mpr ⟨isFace_piBoxFace l u I₀ I₁, piBoxFace_nonempty hl hdisj,
    fun heq ↦ by rw [heq] at hdim; omega, hdim⟩

/-- **General hyperrectangle facet theorem** (`∀ i, l i ≤ u i`): the facets of `piBox l u` are
precisely the lower and upper slices along nondegenerate coordinates (`l i < u i`). -/
theorem isFacet_piBox_iff_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) {F : Set (ι → ℝ)} :
    IsFacet (piBox l u) F ↔
      ∃ i : ι, l i < u i ∧ (F = piBoxLowerSlice l u i ∨ F = piBoxUpperSlice l u i) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hFacet
    obtain ⟨hFace, hFne, -, hdim⟩ := isFacet_iff.mp hFacet
    obtain ⟨I₀, I₁, hdisj, hI₀, hI₁, rfl⟩ := exists_active_piBoxFace_of_isFace hFace hFne
    rw [affineDim_piBox hl, affineDim_piBoxFace_of_le hl hdisj hI₀ hI₁] at hdim
    have hsub : I₀ ∪ I₁ ⊆ Finset.univ.filter fun i ↦ l i < u i := Finset.union_subset
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₀ i hi⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI₁ i hi⟩)
    have hle : I₀.card + I₁.card ≤ (Finset.univ.filter fun i ↦ l i < u i).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
    have hor : I₀.card = 1 ∧ I₁.card = 0 ∨ I₀.card = 0 ∧ I₁.card = 1 := by omega
    rcases hor with ⟨hc₀, hc₁⟩ | ⟨hc₀, hc₁⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc₀; rw [Finset.card_eq_zero.mp hc₁]
      exact ⟨i, hI₀ i (Finset.mem_singleton_self i),
        Or.inl (piBoxLowerSlice_eq_piBoxFace l u i).symm⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc₁; rw [Finset.card_eq_zero.mp hc₀]
      exact ⟨i, hI₁ i (Finset.mem_singleton_self i),
        Or.inr (piBoxUpperSlice_eq_piBoxFace l u i).symm⟩
  · rintro ⟨i, hlt, rfl | rfl⟩
    · rw [piBoxLowerSlice_eq_piBoxFace]
      exact isFacet_piBoxFace_of_card_one hl (Finset.disjoint_empty_right _)
        (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hlt)
        (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) (by simp)
    · rw [piBoxUpperSlice_eq_piBoxFace]
      exact isFacet_piBoxFace_of_card_one hl (Finset.disjoint_empty_left _)
        (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hlt) (by simp)

/-- **General hyperrectangle facet theorem** on `EuclideanSpace ℝ ι` (`∀ i, l i ≤ u i`). -/
theorem isFacet_euclideanBox_iff_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i)
    {F : Set (EuclideanSpace ℝ ι)} :
    IsFacet (euclideanBox l u) F ↔ ∃ i : ι, l i < u i ∧
      (F = euclideanBoxLowerSlice l u i ∨ F = euclideanBoxUpperSlice l u i) := by
  rw [isFacet_euclideanBox_iff_piBox, isFacet_piBox_iff_of_le hl]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · rw [← image_symm_equiv_piBoxLowerSlice]
    exact ⟨fun h ↦ by rw [← image_toEuclideanAff_symm_image F, h]; rfl,
      fun h ↦ by rw [h]; exact symm_image_toEuclideanAff_image _⟩
  · rw [← image_symm_equiv_piBoxUpperSlice]
    exact ⟨fun h ↦ by rw [← image_toEuclideanAff_symm_image F, h]; rfl,
      fun h ↦ by rw [h]; exact symm_image_toEuclideanAff_image _⟩

/-- **Exact facet theorem** for `piBox l u` (`∀ i, l i < u i`). -/
theorem isFacet_piBox_iff {l u : ι → ℝ} (hl : ∀ i, l i < u i) {F : Set (ι → ℝ)} :
    IsFacet (piBox l u) F ↔
      ∃ i : ι, F = piBoxLowerSlice l u i ∨ F = piBoxUpperSlice l u i := by
  rw [isFacet_piBox_iff_of_le fun i ↦ (hl i).le]
  exact exists_congr fun i ↦ ⟨And.right, fun h ↦ ⟨hl i, h⟩⟩

/-- **Exact facet theorem** for `euclideanBox l u` (`∀ i, l i < u i`). -/
theorem isFacet_euclideanBox_iff {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {F : Set (EuclideanSpace ℝ ι)} :
    IsFacet (euclideanBox l u) F ↔
      ∃ i : ι, F = euclideanBoxLowerSlice l u i ∨ F = euclideanBoxUpperSlice l u i := by
  rw [isFacet_euclideanBox_iff_of_le fun i ↦ (hl i).le]
  exact exists_congr fun i ↦ ⟨And.right, fun h ↦ ⟨hl i, h⟩⟩

/-- For `∀ i, l i < u i`, `{F | IsFacet (piBox l u) F}` is the union of all lower and upper
coordinate slices. -/
theorem setOf_isFacet_piBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    {F | IsFacet (piBox l u) F} = ⋃ i : ι, {piBoxLowerSlice l u i, piBoxUpperSlice l u i} := by
  ext F
  simp only [Set.mem_ofPred_eq, isFacet_piBox_iff hl, Set.mem_iUnion, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- For `∀ i, l i < u i`, `{F | IsFacet (euclideanBox l u) F}` is the union of all lower and upper
coordinate slices. -/
theorem setOf_isFacet_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    {F | IsFacet (euclideanBox l u) F} =
      ⋃ i : ι, {euclideanBoxLowerSlice l u i, euclideanBoxUpperSlice l u i} := by
  ext F
  simp only [Set.mem_ofPred_eq, isFacet_euclideanBox_iff hl, Set.mem_iUnion, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- For `∀ i, l i ≤ u i`, `{F | IsFacet (piBox l u) F}.ncard = 2 * affineDim (piBox l u)`. -/
theorem ncard_isFacet_piBox_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    {F | IsFacet (piBox l u) F}.ncard = 2 * affineDim (piBox l u) := by
  have := Fintype.ofFinite ι
  set S : Finset ι := Finset.univ.filter fun i ↦ l i < u i
  let f : S ⊕ S → Set (ι → ℝ) :=
    Sum.elim (fun i ↦ piBoxLowerSlice l u i.val) (fun i ↦ piBoxUpperSlice l u i.val)
  have hrange : Set.range f = {F | IsFacet (piBox l u) F} := by
    ext F
    simp only [Set.mem_range, Sum.exists, f, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq,
      isFacet_piBox_iff_of_le hl]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨i, hi⟩, rfl⟩ | ⟨⟨i, hi⟩, rfl⟩)
      · exact ⟨i, (Finset.mem_filter.mp hi).2, Or.inl rfl⟩
      · exact ⟨i, (Finset.mem_filter.mp hi).2, Or.inr rfl⟩
    · rintro ⟨i, hlt, rfl | rfl⟩
      · exact Or.inl ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩, rfl⟩
      · exact Or.inr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩, rfl⟩
  have hinj : Function.Injective f := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) heq
    · exact congrArg Sum.inl (Subtype.ext (piBoxLowerSlice_inj_of_le hl
        (Finset.mem_filter.mp hj).2 heq))
    · exact False.elim (piBoxLowerSlice_ne_piBoxUpperSlice_of_le hl i
        (Finset.mem_filter.mp hj).2 heq)
    · exact False.elim (piBoxLowerSlice_ne_piBoxUpperSlice_of_le hl j
        (Finset.mem_filter.mp hi).2 heq.symm)
    · exact congrArg Sum.inr (Subtype.ext (piBoxUpperSlice_inj_of_le hl
        (Finset.mem_filter.mp hj).2 heq))
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_coe, affineDim_piBox hl, two_mul]

private lemma ncard_isFacet_toEuclideanAff (Q : Set (ι → ℝ)) :
    {F | IsFacet (toEuclideanAff ι '' Q) F}.ncard = {G | IsFacet Q G}.ncard := by
  have := Fintype.ofFinite ι
  have himg : {F | IsFacet (toEuclideanAff ι '' Q) F} =
      (fun G ↦ toEuclideanAff ι '' G) '' {G | IsFacet Q G} := by
    ext F; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hF ↦ ⟨(toEuclideanAff ι).symm '' F, ?_, image_toEuclideanAff_symm_image F⟩,
      fun ⟨G, hG, hEq⟩ ↦ hEq ▸ hG.image_affineEquiv (toEuclideanAff ι)⟩
    exact (isFacet_image_affineEquiv_iff (toEuclideanAff ι) Q ((toEuclideanAff ι).symm '' F)).mp
      (by rwa [image_toEuclideanAff_symm_image])
  rw [himg, Set.ncard_image_of_injective _ (toEuclideanAff ι).injective.image_injective]

/-- For `∀ i, l i ≤ u i`, `{F | IsFacet (euclideanBox l u) F}.ncard =
2 * affineDim (euclideanBox l u)`. -/
theorem ncard_isFacet_euclideanBox_of_le {l u : ι → ℝ} (hl : ∀ i, l i ≤ u i) :
    {F | IsFacet (euclideanBox l u) F}.ncard = 2 * affineDim (euclideanBox l u) := by
  have := Fintype.ofFinite ι
  rw [← image_toEuclideanAff_piBox, ncard_isFacet_toEuclideanAff, affineDim_image_affineEquiv,
    ncard_isFacet_piBox_of_le hl]

/-- A subset `F` is a `0`-face of `piBox l u` iff `F = {v}` for an extreme point `v`. -/
theorem isKFace_zero_piBox_iff {l u : ι → ℝ} {F : Set (ι → ℝ)} :
    IsKFace (piBox l u) 0 F ↔ ∃ v ∈ (piBox l u).extremePoints ℝ, F = {v} := by
  have := Fintype.ofFinite ι
  rw [isKFace_iff]
  constructor
  · rintro ⟨hFace, ⟨v, hv⟩, hdim⟩
    have hsub := affineDim_eq_zero_iff_subsingleton.mp hdim
    have hFeq : F = {v} := Subset.antisymm
      (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hv)) (singleton_subset_iff.mpr hv)
    exact ⟨v, exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hFeq ▸ hFace)), hFeq⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨((isPolytope_piBox l u).isFace_iff_isExtreme (convex_singleton v)).mpr
      (isExtreme_singleton.mpr hv), singleton_nonempty v, affineDim_singleton v⟩

/-- A subset `F` is a `0`-face of `euclideanBox l u` iff `F = {v}` for an extreme point `v`. -/
theorem isKFace_zero_euclideanBox_iff {l u : ι → ℝ} {F : Set (EuclideanSpace ℝ ι)} :
    IsKFace (euclideanBox l u) 0 F ↔ ∃ v ∈ (euclideanBox l u).extremePoints ℝ, F = {v} := by
  rw [isKFace_euclideanBox_iff_piBox, isKFace_zero_piBox_iff]
  have himg : (EuclideanSpace.equiv ι ℝ).symm '' (piBox l u).extremePoints ℝ =
      (euclideanBox l u).extremePoints ℝ := by
    rw [← image_symm_equiv_piBox]
    exact image_extremePoints (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv (piBox l u)
  constructor
  · rintro ⟨v, hv, hv_eq⟩
    refine ⟨(EuclideanSpace.equiv ι ℝ).symm v, himg ▸ ⟨v, hv, rfl⟩, ?_⟩
    rw [← image_toEuclideanAff_symm_image F, hv_eq, Set.image_singleton]; rfl
  · rintro ⟨w, hw, rfl⟩
    rw [← himg] at hw; obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, by simpa [Set.image_singleton] using symm_image_toEuclideanAff_image {v}⟩

/-- Every `0`-face of `piBox l u` equals `{v}` for an extreme point `v` of `piBox l u`. -/
theorem exists_mem_extremePoints_of_isKFace_zero_piBox {l u : ι → ℝ} {F : Set (ι → ℝ)}
    (hF : IsKFace (piBox l u) 0 F) : ∃ v ∈ (piBox l u).extremePoints ℝ, F = {v} :=
  isKFace_zero_piBox_iff.mp hF

/-- Every `0`-face of `euclideanBox l u` equals `{v}` for an extreme point `v` of
`euclideanBox l u`. -/
theorem exists_mem_extremePoints_of_isKFace_zero_euclideanBox {l u : ι → ℝ}
    {F : Set (EuclideanSpace ℝ ι)} (hF : IsKFace (euclideanBox l u) 0 F) :
    ∃ v ∈ (euclideanBox l u).extremePoints ℝ, F = {v} :=
  isKFace_zero_euclideanBox_iff.mp hF

end FacetsFinite

section FacetCounts
variable {ι : Type*} [Fintype ι]

/-- **Exact facet count** for `piBox l u` (`∀ i, l i < u i`): `2 * Fintype.card ι`. -/
theorem ncard_isFacet_piBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    {F | IsFacet (piBox l u) F}.ncard = 2 * Fintype.card ι := by
  rw [ncard_isFacet_piBox_of_le fun i ↦ (hl i).le,
    (affineDim_piBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl]

/-- **Exact facet count** for `euclideanBox l u` (`∀ i, l i < u i`): `2 * Fintype.card ι`. -/
theorem ncard_isFacet_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i < u i) :
    {F | IsFacet (euclideanBox l u) F}.ncard = 2 * Fintype.card ι := by
  rw [ncard_isFacet_euclideanBox_of_le fun i ↦ (hl i).le,
    (affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl]

/-- Codimension-`k` coordinate-face representation for `(Fintype.card ι - k)`-faces of `piBox l u`
(`∀ i, l i < u i`, `k ≤ Fintype.card ι`). -/
theorem exists_piBoxFace_of_isKFace {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {F : Set (ι → ℝ)}
    (hF : IsKFace (piBox l u) (Fintype.card ι - k) F) :
    ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧ I₀.card + I₁.card = k ∧ F = piBoxFace l u I₀ I₁ := by
  classical
  obtain ⟨hFace, hFne, hdim⟩ := isKFace_iff.mp hF
  obtain ⟨I₀, I₁, hdisj, rfl⟩ := (isFace_piBox_iff hFne).mp hFace
  rw [affineDim_piBoxFace hl hdisj] at hdim
  have hle : I₀.card + I₁.card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  exact ⟨I₀, I₁, hdisj, by omega, rfl⟩

/-- Codimension-`k` coordinate-face representation for `(Fintype.card ι - k)`-faces of
`euclideanBox l u` (`∀ i, l i < u i`, `k ≤ Fintype.card ι`). -/
theorem exists_euclideanBoxFace_of_isKFace {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {F : Set (EuclideanSpace ℝ ι)}
    (hF : IsKFace (euclideanBox l u) (Fintype.card ι - k) F) :
    ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧ I₀.card + I₁.card = k ∧
      F = euclideanBoxFace l u I₀ I₁ := by
  obtain ⟨I₀, I₁, hdisj, hcard, hEq⟩ :=
    exists_piBoxFace_of_isKFace hl hk ((isKFace_euclideanBox_iff_piBox _).mp hF)
  refine ⟨I₀, I₁, hdisj, hcard, ?_⟩
  rw [← image_toEuclideanAff_symm_image F, hEq]; exact image_symm_equiv_piBoxFace l u I₀ I₁

/-- **Subface facet count theorem** on `ι → ℝ`: for `∀ i, l i < u i` and `k ≤ Fintype.card ι`,
every `(Fintype.card ι - k)`-face `F` of `piBox l u` has `2 * (Fintype.card ι - k)` facets. -/
theorem ncard_isFacet_of_isKFace_piBox {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {F : Set (ι → ℝ)}
    (hF : IsKFace (piBox l u) (Fintype.card ι - k) F) :
    {G | IsFacet F G}.ncard = 2 * (Fintype.card ι - k) := by
  classical
  obtain ⟨I₀, I₁, hdisj, -, hFeq⟩ := exists_piBoxFace_of_isKFace hl hk hF
  have hl_le : ∀ i, l i ≤ u i := fun i ↦ (hl i).le
  have hl' : ∀ i, (if i ∈ I₁ then u i else l i) ≤ (if i ∈ I₀ then l i else u i) := fun i ↦ by
    by_cases hi₀ : i ∈ I₀
    · simp [hi₀, Finset.disjoint_left.mp hdisj hi₀]
    · by_cases hi₁ : i ∈ I₁ <;> simp [hi₀, hi₁, hl_le i]
  have hbox := hFeq.trans (piBoxFace_eq_piBox hl_le hdisj)
  rw [hbox, ncard_isFacet_piBox_of_le hl', ← hbox, (isKFace_iff.mp hF).2.2]

/-- **Subface facet count theorem** on `EuclideanSpace ℝ ι`: for `∀ i, l i < u i` and
`k ≤ Fintype.card ι`, every `(Fintype.card ι - k)`-face `F` of `euclideanBox l u` has
`2 * (Fintype.card ι - k)` facets. -/
theorem ncard_isFacet_of_isKFace_euclideanBox {l u : ι → ℝ} (hl : ∀ i, l i < u i)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {F : Set (EuclideanSpace ℝ ι)}
    (hF : IsKFace (euclideanBox l u) (Fintype.card ι - k) F) :
    {G | IsFacet F G}.ncard = 2 * (Fintype.card ι - k) := by
  rw [← image_toEuclideanAff_symm_image F, ncard_isFacet_toEuclideanAff]
  exact ncard_isFacet_of_isKFace_piBox hl hk ((isKFace_euclideanBox_iff_piBox _).mp hF)

end FacetCounts

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)`: `[0, 1]²` is a polytope with
nonempty interior, `affineDim = 2`, `4` facets, and face polynomial `4 + 4 * X + X ^ 2`. -/
theorem euclideanBox_unitSquare_fin_two :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := euclideanBox 0 1
    IsPolytope P ∧ (interior P).Nonempty ∧ affineDim P = 2 ∧
      {F | IsFacet P F}.ncard = 4 ∧ facePoly P = 4 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  intro P
  have hl : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < (1 : Fin 2 → ℝ) i := fun _ ↦ zero_lt_one
  refine ⟨isPolytope_euclideanBox 0 1, nonempty_interior_euclideanBox_iff.mpr hl,
    by rw [(affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl]; simp,
    by rw [ncard_isFacet_euclideanBox hl]; simp,
    by rw [facePoly_euclideanBox hl, Fintype.card_fin]; ring⟩

/-- Sharpness witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)`: the degenerate box
`[0, 1] × {0}` is nonempty (`∀ i, l i ≤ u i`) yet has empty interior, `affineDim = 1`, and `2`
facets (not `4`), showing `∀ i, l i < u i` cannot be relaxed to `∀ i, l i ≤ u i`. -/
theorem euclideanBox_degenerateSegment_fin_two :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := euclideanBox 0 ![1, 0]
    P.Nonempty ∧ IsPolytope P ∧ interior P = ∅ ∧ affineDim P = 1 ∧
      {F | IsFacet P F}.ncard = 2 := by
  intro P
  have hl : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (![1, 0] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (0 : Fin 2 → ℝ) i < (![1, 0] : Fin 2 → ℝ) i) =
      {0} := by
    ext i; fin_cases i <;> simp
  have hdim : affineDim P = 1 := by
    dsimp only [P]; rw [affineDim_euclideanBox hl, hfilt, Finset.card_singleton]
  have hint : interior P = ∅ := by
    rw [← not_nonempty_iff_eq_empty, nonempty_interior_euclideanBox_iff]
    intro hlt; have h1 := hlt 1; simp at h1
  exact ⟨nonempty_euclideanBox_iff.mpr hl, isPolytope_euclideanBox 0 ![1, 0], hint, hdim,
    by dsimp only [P]; rw [ncard_isFacet_euclideanBox_of_le hl, hdim]⟩

end Witnesses

end Convex
