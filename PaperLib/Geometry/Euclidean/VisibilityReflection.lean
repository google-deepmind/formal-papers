module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Visibility Cones, Affine Reflections, and the Planar Law of Reflection

Coordinate-free and planar geometric-optics primitives built on `Mathlib`'s `StarConvex`,
`Submodule.starProjection`, `EuclideanGeometry.reflection`, `Real.Angle`, and
`Complex.arg`:

* **Visibility cones and reflected visibility cones**: `visibilityCone`, `closedVisibilityCone`,
  and `reflectedVisibilityCone` in arbitrary real modules, with complete `@[simp]`/`_def`/`_iff`
  APIs, `StarConvex` characterization, convexity collapse, monotonicity, and openness for open
  domains via compactness of `[0, 1]`.
* **Method of images / affine reflection geometry**: closed-form `2 • p - ξ` formula for
  `EuclideanGeometry.reflection` across an orthogonal midpoint `p ∈ L`, unique minimum-distance
  characterization of the reflection midpoint `midpoint ℝ ξ (reflection L ξ) ∈ L`, and equidistance
  of reflection points from every point of the mirror subspace.
* **Positively zero-homogeneous angular modulations and planar law of reflection**:
  `IsPosHomogeneousZero` with unit-sphere reduction and algebraic closure, canonical linear isometry
  `planarComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, `planarAngle` valued in `Real.Angle`,
  angular factorization of positively zero-homogeneous maps, affine mirror lines `planarLine z₀ β`,
  and the exact planar law of reflection.
* **Non-vacuity and sharpness witnesses**: convex disk, non-convex open annulus, active reflected
  visibility cone in the upper half-plane, and horizontal-axis reflection witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EuclideanGeometry.visibilityCone`, `EuclideanGeometry.closedVisibilityCone`,
  `EuclideanGeometry.reflectedVisibilityCone`, `EuclideanGeometry.starConvex_visibilityCone_of_mem`,
  `EuclideanGeometry.visibilityCone_eq_self_of_starConvex`,
  `EuclideanGeometry.visibilityCone_eq_self_of_convex`,
  `EuclideanGeometry.isOpen_visibilityCone_of_mem`,
  `EuclideanGeometry.mem_reflectedVisibilityCone_iff_Ioc`.
* `EuclideanGeometry.midpoint_reflection_mem`,
  `EuclideanGeometry.reflection_eq_two_smul_midpoint_sub`,
  `EuclideanGeometry.midpoint_reflection_isMinDist`,
  `EuclideanGeometry.midpoint_reflection_unique_minDist`,
  `EuclideanGeometry.norm_sub_reflection_eq`.
* `EuclideanGeometry.IsPosHomogeneousZero`, `EuclideanGeometry.isPosHomogeneousZero_iff_unit`,
  `EuclideanGeometry.planarComplexEquiv`, `EuclideanGeometry.planarAngle`,
  `EuclideanGeometry.planarAngle_smul_pos`, `EuclideanGeometry.planarAngle_eq_iff_pos_smul`,
  `EuclideanGeometry.isPosHomogeneousZero_iff_factors_planarAngle`,
  `EuclideanGeometry.planarLine`, `EuclideanGeometry.planarAngle_sub_reflection`,
  `EuclideanGeometry.planarAngle_incidence_reflection`.
* `EuclideanGeometry.exists_visibilityCone_eq_self_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_visibilityCone_ne_self_euclideanSpace_fin_two`,
  `EuclideanGeometry.exists_mem_reflectedVisibilityCone_euclideanSpace_fin_two`,
  `EuclideanGeometry.reflection_planarLine_zero_one_one`,
  `EuclideanGeometry.planarAngle_sub_reflection_planarLine_zero_witness`.

## References

* Alexei Yu. Uteshev, Elizaveta A. Semenova, *Length of a Full Steiner Tree as a Function of
  Terminal Coordinates*, arXiv:2102.03303 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: Visibility Cones and Reflected Visibility Cones -/

section VisibilityCones

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The visibility cone of `Ω` from `ξ`: all points `x ∈ Ω` such that the half-open segment
`(ξ, x]` lies entirely in `Ω`. -/
def visibilityCone (Ω : Set E) (ξ : E) : Set E :=
  {x ∈ Ω | ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω}

/-- Definitional set-builder formula for `EuclideanGeometry.visibilityCone`. -/
theorem visibilityCone_def (Ω : Set E) (ξ : E) :
    visibilityCone Ω ξ = {x ∈ Ω | ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω} :=
  rfl

/-- Membership characterization of `EuclideanGeometry.visibilityCone`. -/
@[simp, grind =]
theorem mem_visibilityCone_iff {Ω : Set E} {ξ x : E} :
    x ∈ visibilityCone Ω ξ ↔ x ∈ Ω ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω :=
  Iff.rfl

/-- Every visibility cone of `Ω` is a subset of `Ω`. -/
theorem visibilityCone_subset (Ω : Set E) (ξ : E) : visibilityCone Ω ξ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- If `ξ ∈ Ω`, then `ξ` belongs to `visibilityCone Ω ξ`. -/
theorem mem_visibilityCone_self {Ω : Set E} {ξ : E} (hξ : ξ ∈ Ω) : ξ ∈ visibilityCone Ω ξ :=
  ⟨hξ, fun _ _ ↦ by simpa using hξ⟩

@[simp]
theorem visibilityCone_empty (ξ : E) : visibilityCone (∅ : Set E) ξ = ∅ := by
  ext x
  simp

@[simp]
theorem visibilityCone_univ (ξ : E) : visibilityCone (Set.univ : Set E) ξ = Set.univ := by
  ext x
  simp

/-- The closed-parameter visibility cone of `Ω` from `ξ`: all points `x ∈ Ω` such that the
closed segment `[ξ, x]` lies in `Ω`. -/
def closedVisibilityCone (Ω : Set E) (ξ : E) : Set E :=
  {x ∈ Ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω}

/-- Definitional set-builder formula for `EuclideanGeometry.closedVisibilityCone`. -/
theorem closedVisibilityCone_def (Ω : Set E) (ξ : E) :
    closedVisibilityCone Ω ξ = {x ∈ Ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω} :=
  rfl

/-- Membership characterization of `EuclideanGeometry.closedVisibilityCone`. -/
@[simp, grind =]
theorem mem_closedVisibilityCone_iff {Ω : Set E} {ξ x : E} :
    x ∈ closedVisibilityCone Ω ξ ↔ x ∈ Ω ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ + τ • (x - ξ) ∈ Ω :=
  Iff.rfl

/-- Every closed-parameter visibility cone of `Ω` is a subset of `Ω`. -/
theorem closedVisibilityCone_subset (Ω : Set E) (ξ : E) : closedVisibilityCone Ω ξ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Every closed-parameter visibility cone is contained in the corresponding `visibilityCone`. -/
theorem closedVisibilityCone_subset_visibilityCone (Ω : Set E) (ξ : E) :
    closedVisibilityCone Ω ξ ⊆ visibilityCone Ω ξ :=
  fun _ hx ↦ ⟨hx.1, fun _ hτ ↦ hx.2 _ ⟨hτ.1.le, hτ.2⟩⟩

/-- When `ξ ∈ Ω`, `closedVisibilityCone Ω ξ` coincides with `visibilityCone Ω ξ`. -/
theorem closedVisibilityCone_eq_visibilityCone_of_mem {Ω : Set E} {ξ : E} (hξ : ξ ∈ Ω) :
    closedVisibilityCone Ω ξ = visibilityCone Ω ξ := by
  refine Set.Subset.antisymm (closedVisibilityCone_subset_visibilityCone Ω ξ) ?_
  intro x hx
  refine ⟨hx.1, fun τ hτ ↦ ?_⟩
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
  · simpa using hξ
  · exact hx.2 τ ⟨hτ0, hτ.2⟩

@[simp]
theorem closedVisibilityCone_empty (ξ : E) : closedVisibilityCone (∅ : Set E) ξ = ∅ := by
  ext x
  simp

@[simp]
theorem closedVisibilityCone_univ (ξ : E) :
    closedVisibilityCone (Set.univ : Set E) ξ = Set.univ := by
  ext x
  simp

/-- If `ξ ∈ Ω`, then `visibilityCone Ω ξ` is star-convex at `ξ`. -/
theorem starConvex_visibilityCone_of_mem {Ω : Set E} {ξ : E} (hξ : ξ ∈ Ω) :
    StarConvex ℝ ξ (visibilityCone Ω ξ) := by
  intro x hx a b ha hb hab
  have hba : a = 1 - b := eq_sub_of_add_eq hab
  have hz_eq : a • ξ + b • x = ξ + b • (x - ξ) := by
    rw [hba, sub_smul, one_smul, smul_sub]
    abel
  rw [hz_eq]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simpa using mem_visibilityCone_self hξ
  · have hb1 : b ≤ 1 := by linarith
    refine ⟨hx.2 b ⟨hb0, hb1⟩, fun τ hτ ↦ ?_⟩
    have hmul : ξ + τ • (ξ + b • (x - ξ) - ξ) = ξ + (τ * b) • (x - ξ) := by
      rw [add_sub_cancel_left, smul_smul]
    rw [hmul]
    exact hx.2 (τ * b) ⟨mul_pos hτ.1 hb0, (mul_le_of_le_one_left hb0.le hτ.2).trans hb1⟩

/-- If `Ω` is star-convex at `ξ`, then `visibilityCone Ω ξ = Ω`. -/
theorem visibilityCone_eq_self_of_starConvex {Ω : Set E} {ξ : E} (hΩ : StarConvex ℝ ξ Ω) :
    visibilityCone Ω ξ = Ω := by
  refine Set.Subset.antisymm (visibilityCone_subset Ω ξ) ?_
  intro x hx
  exact ⟨hx, fun τ hτ ↦ hΩ.add_smul_sub_mem hx hτ.1.le hτ.2⟩

/-- If `Ω` is convex and `ξ ∈ Ω`, then `visibilityCone Ω ξ = Ω`. -/
theorem visibilityCone_eq_self_of_convex {Ω : Set E} {ξ : E} (hΩ : Convex ℝ Ω) (hξ : ξ ∈ Ω) :
    visibilityCone Ω ξ = Ω :=
  visibilityCone_eq_self_of_starConvex (hΩ.starConvex hξ)

/-- Monotonicity of `visibilityCone` with respect to domain inclusion. -/
theorem visibilityCone_mono {Ω₁ Ω₂ : Set E} {ξ : E} (hΩ : Ω₁ ⊆ Ω₂) :
    visibilityCone Ω₁ ξ ⊆ visibilityCone Ω₂ ξ :=
  fun _ hx ↦ ⟨hΩ hx.1, fun _ hτ ↦ hΩ (hx.2 _ hτ)⟩

/-- The reflected visibility cone of `(Ω, γLit)` from `ξ`: all points `x ∈ Ω` whose segment
from `ξ` crosses `γLit` at some parameter `τ₀ ∈ (0, 1)` and remains in `Ω` for all
`τ ∈ (τ₀, 1)`. -/
def reflectedVisibilityCone (Ω γLit : Set E) (ξ : E) : Set E :=
  {x ∈ Ω | ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1,
    ξ + τ₀ • (x - ξ) ∈ γLit ∧ ∀ τ ∈ Set.Ioo τ₀ 1, ξ + τ • (x - ξ) ∈ Ω}

/-- Definitional set-builder formula for `EuclideanGeometry.reflectedVisibilityCone`. -/
theorem reflectedVisibilityCone_def (Ω γLit : Set E) (ξ : E) :
    reflectedVisibilityCone Ω γLit ξ =
      {x ∈ Ω | ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1,
        ξ + τ₀ • (x - ξ) ∈ γLit ∧ ∀ τ ∈ Set.Ioo τ₀ 1, ξ + τ • (x - ξ) ∈ Ω} :=
  rfl

/-- Membership characterization of `EuclideanGeometry.reflectedVisibilityCone`. -/
@[simp, grind =]
theorem mem_reflectedVisibilityCone_iff {Ω γLit : Set E} {ξ x : E} :
    x ∈ reflectedVisibilityCone Ω γLit ξ ↔
      x ∈ Ω ∧ ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1,
        ξ + τ₀ • (x - ξ) ∈ γLit ∧ ∀ τ ∈ Set.Ioo τ₀ 1, ξ + τ • (x - ξ) ∈ Ω :=
  Iff.rfl

/-- Equivalent characterization of `reflectedVisibilityCone` using the half-open interval
`Set.Ioc τ₀ 1`. -/
theorem mem_reflectedVisibilityCone_iff_Ioc {Ω γLit : Set E} {ξ x : E} :
    x ∈ reflectedVisibilityCone Ω γLit ξ ↔
      ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1,
        ξ + τ₀ • (x - ξ) ∈ γLit ∧ ∀ τ ∈ Set.Ioc τ₀ 1, ξ + τ • (x - ξ) ∈ Ω := by
  constructor
  · rintro ⟨hx, τ₀, hτ₀, hγ, hseg⟩
    refine ⟨τ₀, hτ₀, hγ, fun τ hτ ↦ ?_⟩
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
    · simpa using hx
    · exact hseg τ ⟨hτ.1, hτ1⟩
  · rintro ⟨τ₀, hτ₀, hγ, hseg⟩
    have hx : x ∈ Ω := by
      simpa using hseg 1 ⟨hτ₀.2, le_rfl⟩
    exact ⟨hx, τ₀, hτ₀, hγ, fun τ hτ ↦ hseg τ ⟨hτ.1, hτ.2.le⟩⟩

/-- Every reflected visibility cone of `Ω` is a subset of `Ω`. -/
theorem reflectedVisibilityCone_subset (Ω γLit : Set E) (ξ : E) :
    reflectedVisibilityCone Ω γLit ξ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `reflectedVisibilityCone` in both the domain and the lit boundary. -/
theorem reflectedVisibilityCone_mono {Ω₁ Ω₂ γ₁ γ₂ : Set E} {ξ : E}
    (hΩ : Ω₁ ⊆ Ω₂) (hγ : γ₁ ⊆ γ₂) :
    reflectedVisibilityCone Ω₁ γ₁ ξ ⊆ reflectedVisibilityCone Ω₂ γ₂ ξ :=
  fun _ ⟨hx, τ₀, hτ₀, hhit, hseg⟩ ↦
    ⟨hΩ hx, τ₀, hτ₀, hγ hhit, fun _ hτ ↦ hΩ (hseg _ hτ)⟩

@[simp]
theorem reflectedVisibilityCone_empty_left (γLit : Set E) (ξ : E) :
    reflectedVisibilityCone (∅ : Set E) γLit ξ = ∅ := by
  ext x
  simp

@[simp]
theorem reflectedVisibilityCone_empty_right (Ω : Set E) (ξ : E) :
    reflectedVisibilityCone Ω (∅ : Set E) ξ = ∅ := by
  ext x
  simp

end VisibilityCones

section VisibilityConeOpen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- If `Ω` is open and `ξ ∈ Ω`, then `visibilityCone Ω ξ` is open. -/
theorem isOpen_visibilityCone_of_mem {Ω : Set E} {ξ : E} (hΩ : IsOpen Ω) (hξ : ξ ∈ Ω) :
    IsOpen (visibilityCone Ω ξ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let f : E × ℝ → E := fun p ↦ ξ + p.2 • (p.1 + (-ξ))
  have hf : Continuous f :=
    continuous_const.add (continuous_snd.smul (continuous_fst.add continuous_const))
  have hpre : IsOpen (f ⁻¹' Ω) := hΩ.preimage hf
  have hsub : ({x} : Set E) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' Ω := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change ξ + τ • (y + (-ξ)) ∈ Ω
    rw [← sub_eq_add_neg]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simpa using hξ
    · exact hx.2 τ ⟨hτ0, hτ.2⟩
  obtain ⟨U, V, hU_open, _, hxU, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hpre hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hxU (Set.mem_singleton x))) ?_
  intro y hyU
  have h_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ + τ • (y - ξ) ∈ Ω := by
    intro τ hτ
    have hpt : f (y, τ) ∈ Ω := hUV ⟨hyU, hIccV hτ⟩
    simpa [f, sub_eq_add_neg] using hpt
  refine ⟨?_, fun τ hτ ↦ h_mem τ ⟨hτ.1.le, hτ.2⟩⟩
  simpa using h_mem 1 ⟨zero_le_one, le_rfl⟩

end VisibilityConeOpen

/-! ### Section 2: Method of Images and Affine Reflection Geometry -/

section MethodOfImages

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form expression for affine reflection in terms of `midpoint ℝ ξ (reflection L ξ)`:
`reflection L ξ = 2 • midpoint ℝ ξ (reflection L ξ) - ξ`. -/
theorem reflection_eq_two_smul_midpoint_sub (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection] (ξ : E) :
    EuclideanGeometry.reflection L ξ =
      (2 : ℝ) • midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) - ξ := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_smul]
  norm_num

/-- For any reference point `p₀ ∈ L`, the midpoint of `ξ` and `reflection L ξ` equals
`p₀ + L.direction.starProjection (ξ - p₀)`. -/
private lemma midpoint_reflection_eq_starProjection (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection] (ξ : E) {p₀ : E} (hp₀ : p₀ ∈ L) :
    midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) =
      p₀ + (L.direction.starProjection (ξ - p₀) : E) := by
  rw [EuclideanGeometry.reflection_apply_of_mem L ξ hp₀, vsub_eq_sub, vadd_eq_add,
    Submodule.reflection_apply, midpoint_eq_smul_add, invOf_eq_inv]
  have h : ξ + (2 • (L.direction.starProjection (ξ - p₀) : E) - (ξ - p₀) + p₀) =
      (2 : ℝ) • (p₀ + (L.direction.starProjection (ξ - p₀) : E)) := by
    rw [two_smul, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- The midpoint of `ξ` and `reflection L ξ` lies in the mirror subspace `L`. -/
theorem midpoint_reflection_mem (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection] (ξ : E) :
    midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) ∈ L := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty L›
  rw [midpoint_reflection_eq_starProjection L ξ hp₀, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (SetLike.coe_mem _) hp₀

/-- Subtracting `ξ` from the reflection midpoint produces a vector orthogonal to `L.direction`. -/
private lemma midpoint_reflection_sub_mem_orthogonal (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection] (ξ : E) :
    midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) - ξ ∈ L.directionᗮ := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty L›
  rw [midpoint_reflection_eq_starProjection L ξ hp₀]
  have hsub : p₀ + (L.direction.starProjection (ξ - p₀) : E) - ξ =
      -((ξ - p₀) - (L.direction.starProjection (ξ - p₀) : E)) := by abel
  rw [hsub, Submodule.neg_mem_iff]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Pythagorean identity for the reflection midpoint `m = midpoint ℝ ξ (reflection L ξ)`:
for every `z ∈ L`, `‖z - ξ‖ ^ 2 = ‖z - m‖ ^ 2 + ‖m - ξ‖ ^ 2`. -/
private lemma norm_sub_sq_eq_midpoint_reflection (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection] (ξ : E) {z : E} (hz : z ∈ L) :
    ‖z - ξ‖ ^ 2 =
      ‖z - midpoint ℝ ξ (EuclideanGeometry.reflection L ξ)‖ ^ 2 +
        ‖midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) - ξ‖ ^ 2 := by
  set m := midpoint ℝ ξ (EuclideanGeometry.reflection L ξ)
  have hdir : z - m ∈ L.direction :=
    AffineSubspace.vsub_mem_direction hz (midpoint_reflection_mem L ξ)
  have horth : m - ξ ∈ L.directionᗮ := midpoint_reflection_sub_mem_orthogonal L ξ
  have hinner : ⟪z - m, m - ξ⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hdir horth
  have hsplit : z - ξ = (z - m) + (m - ξ) := by abel
  rw [hsplit, norm_add_sq_real, hinner]
  ring

/-- The reflection midpoint `midpoint ℝ ξ (reflection L ξ) ∈ L` minimizes distance to `ξ`
over all `z ∈ L`. -/
theorem midpoint_reflection_isMinDist (L : AffineSubspace ℝ E) [Nonempty L]
    [L.direction.HasOrthogonalProjection] (ξ : E) {z : E} (hz : z ∈ L) :
    ‖midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) - ξ‖ ≤ ‖z - ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_eq_midpoint_reflection L ξ hz]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Uniqueness of the nearest point in `L` to `ξ`: `‖midpoint - ξ‖ = ‖z - ξ‖ ↔ z = midpoint`. -/
theorem midpoint_reflection_unique_minDist (L : AffineSubspace ℝ E) [Nonempty L]
    [L.direction.HasOrthogonalProjection] (ξ : E) {z : E} (hz : z ∈ L) :
    ‖midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) - ξ‖ = ‖z - ξ‖ ↔
      z = midpoint ℝ ξ (EuclideanGeometry.reflection L ξ) := by
  set m := midpoint ℝ ξ (EuclideanGeometry.reflection L ξ)
  constructor
  · intro heq
    have hsq := norm_sub_sq_eq_midpoint_reflection L ξ hz
    rw [← heq] at hsq
    have hzero : ‖z - m‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    rfl

/-- Every point `y ∈ L` is equidistant from `ξ` and its reflection `reflection L ξ`. -/
theorem norm_sub_reflection_eq (L : AffineSubspace ℝ E) [Nonempty L]
    [L.direction.HasOrthogonalProjection] (ξ : E) {y : E} (hy : y ∈ L) :
    ‖y - EuclideanGeometry.reflection L ξ‖ = ‖y - ξ‖ := by
  simpa [dist_eq_norm] using dist_reflection_eq_of_mem L hy ξ

end MethodOfImages

/-! ### Section 3: Positive-Homogeneous Angular Modulations and Planar Law of Reflection -/

section PosHomogeneousZero

/-- A map `ζ : E → α` is positively zero-homogeneous (away from `0`) if `ζ (c • y) = ζ y` for all
`c > 0` and all `y ≠ 0`. -/
def IsPosHomogeneousZero {E α : Type*} [Zero E] [SMul ℝ E] (ζ : E → α) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃y : E⦄, y ≠ 0 → ζ (c • y) = ζ y

/-- Definitional unfolding of `EuclideanGeometry.IsPosHomogeneousZero`. -/
theorem isPosHomogeneousZero_def {E α : Type*} [Zero E] [SMul ℝ E] (ζ : E → α) :
    IsPosHomogeneousZero ζ ↔ ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃y : E⦄, y ≠ 0 → ζ (c • y) = ζ y :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsPosHomogeneousZero`. -/
theorem isPosHomogeneousZero_iff {E α : Type*} [Zero E] [SMul ℝ E] {ζ : E → α} :
    IsPosHomogeneousZero ζ ↔ ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃y : E⦄, y ≠ 0 → ζ (c • y) = ζ y :=
  Iff.rfl

/-- In a real normed space, a map `ζ` is positively zero-homogeneous if and only if its values on
nonzero vectors depend only on their radial unit projection `(‖y‖⁻¹) • y`. -/
theorem isPosHomogeneousZero_iff_unit {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ζ : E → α} :
    IsPosHomogeneousZero ζ ↔ ∀ y : E, y ≠ 0 → ζ y = ζ ((‖y‖⁻¹) • y) := by
  constructor
  · intro hζ y hy
    exact (hζ (inv_pos.mpr (norm_pos_iff.mpr hy)) hy).symm
  · intro hunit c hc y hy
    have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
    have hnorm : (‖c • y‖⁻¹) • (c • y) = (‖y‖⁻¹) • y := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
      congr 1
      field_simp [hc.ne']
    rw [hunit (c • y) hcy, hnorm, ← hunit y hy]

/-- Every constant map is positively zero-homogeneous. -/
theorem isPosHomogeneousZero_const {E α : Type*} [Zero E] [SMul ℝ E] (a : α) :
    IsPosHomogeneousZero (fun _ : E ↦ a) :=
  fun _ _ _ _ ↦ rfl

/-- Post-composition preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.comp {E α β : Type*} [Zero E] [SMul ℝ E] {ζ : E → α}
    (hζ : IsPosHomogeneousZero ζ) (f : α → β) :
    IsPosHomogeneousZero (f ∘ ζ) :=
  fun _ hc _ hy ↦ congrArg f (hζ hc hy)

/-- Pointwise negation preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.neg {E α : Type*} [Zero E] [SMul ℝ E] [Neg α] {ζ : E → α}
    (hζ : IsPosHomogeneousZero ζ) :
    IsPosHomogeneousZero (-ζ) :=
  fun _ hc _ hy ↦ congrArg Neg.neg (hζ hc hy)

/-- Pointwise addition preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.add {E α : Type*} [Zero E] [SMul ℝ E] [Add α] {ζ₁ ζ₂ : E → α}
    (h₁ : IsPosHomogeneousZero ζ₁) (h₂ : IsPosHomogeneousZero ζ₂) :
    IsPosHomogeneousZero (ζ₁ + ζ₂) :=
  fun _ hc _ hy ↦ congrArg₂ (· + ·) (h₁ hc hy) (h₂ hc hy)

/-- Pointwise subtraction preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.sub {E α : Type*} [Zero E] [SMul ℝ E] [Sub α] {ζ₁ ζ₂ : E → α}
    (h₁ : IsPosHomogeneousZero ζ₁) (h₂ : IsPosHomogeneousZero ζ₂) :
    IsPosHomogeneousZero (ζ₁ - ζ₂) :=
  fun _ hc _ hy ↦ congrArg₂ (· - ·) (h₁ hc hy) (h₂ hc hy)

/-- Pointwise scalar multiplication preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.smul {E α β : Type*} [Zero E] [SMul ℝ E] [SMul β α] {ζ : E → α}
    (hζ : IsPosHomogeneousZero ζ) (b : β) :
    IsPosHomogeneousZero (b • ζ) :=
  fun _ hc _ hy ↦ congrArg (b • ·) (hζ hc hy)

/-- Pointwise multiplication preserves positive zero-homogeneity. -/
theorem IsPosHomogeneousZero.mul {E α : Type*} [Zero E] [SMul ℝ E] [Mul α] {ζ₁ ζ₂ : E → α}
    (h₁ : IsPosHomogeneousZero ζ₁) (h₂ : IsPosHomogeneousZero ζ₂) :
    IsPosHomogeneousZero (ζ₁ * ζ₂) :=
  fun _ hc _ hy ↦ congrArg₂ (· * ·) (h₁ hc hy) (h₂ hc hy)

end PosHomogeneousZero

section PlanarAngleAndReflection

/-- Canonical `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
`(v 0, v 1)` to `v 0 + v 1 * I`. -/
noncomputable def planarComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Definitional unfolding of `EuclideanGeometry.planarComplexEquiv`. -/
theorem planarComplexEquiv_def :
    planarComplexEquiv = Complex.orthonormalBasisOneI.repr.symm :=
  rfl

@[simp, grind =]
theorem planarComplexEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarComplexEquiv v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

@[simp, grind =]
theorem planarComplexEquiv_symm_apply (z : ℂ) :
    planarComplexEquiv.symm z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [planarComplexEquiv_def]

/-- `planarComplexEquiv` preserves Euclidean norms. -/
theorem norm_planarComplexEquiv (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarComplexEquiv v‖ = ‖v‖ :=
  planarComplexEquiv.norm_map v

/-- `planarComplexEquiv` preserves real inner products. -/
theorem inner_planarComplexEquiv (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarComplexEquiv u, planarComplexEquiv v⟫_ℝ = ⟪u, v⟫_ℝ :=
  planarComplexEquiv.inner_map_map u v

/-- `planarComplexEquiv v = 0` if and only if `v = 0`. -/
theorem planarComplexEquiv_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)} :
    planarComplexEquiv v = 0 ↔ v = 0 :=
  planarComplexEquiv.map_eq_zero_iff

/-- Planar polar angle of a vector `v : EuclideanSpace ℝ (Fin 2)` in `Real.Angle`, defined via
`Complex.arg (planarComplexEquiv v)`. -/
noncomputable def planarAngle (v : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  (Complex.arg (planarComplexEquiv v) : Real.Angle)

/-- Definitional unfolding of `EuclideanGeometry.planarAngle`. -/
theorem planarAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarAngle v = (Complex.arg (planarComplexEquiv v) : Real.Angle) :=
  rfl

@[simp]
theorem planarAngle_zero : planarAngle 0 = 0 := by
  simp [planarAngle]

/-- Scaling by a strictly positive real leaves `planarAngle` invariant. -/
theorem planarAngle_smul_pos {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 2)) :
    planarAngle (c • v) = planarAngle v := by
  rw [planarAngle_def, planarAngle_def, map_smul, Complex.real_smul, Complex.arg_ofReal_mul hc _]

/-- Negating a nonzero planar vector shifts its `planarAngle` by `π`. -/
theorem planarAngle_neg {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    planarAngle (-v) = planarAngle v + Real.pi := by
  rw [planarAngle_def, planarAngle_def, map_neg,
    Complex.arg_neg_coe_angle (planarComplexEquiv_eq_zero_iff.not.mpr hv)]

/-- Two nonzero planar vectors have the same `planarAngle` if and only if one is a strictly
positive scalar multiple of the other. -/
theorem planarAngle_eq_iff_pos_smul {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    planarAngle u = planarAngle v ↔ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  constructor
  · intro h
    rw [planarAngle_def, planarAngle_def, Complex.arg_coe_angle_eq_iff,
      Complex.arg_eq_arg_iff (planarComplexEquiv_eq_zero_iff.not.mpr hu)
        (planarComplexEquiv_eq_zero_iff.not.mpr hv)] at h
    refine ⟨‖u‖ / ‖v‖, div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv), ?_⟩
    have hinv : (‖v‖ / ‖u‖ : ℝ)⁻¹ = ‖u‖ / ‖v‖ := inv_div ‖v‖ ‖u‖
    have hu_eq : (‖v‖ / ‖u‖) • u = v := by
      apply planarComplexEquiv.injective
      rw [norm_planarComplexEquiv, norm_planarComplexEquiv, ← Complex.ofReal_div] at h
      rw [map_smul, Complex.real_smul]
      exact h
    calc
      u = ((‖v‖ / ‖u‖)⁻¹ * (‖v‖ / ‖u‖)) • u := by
        rw [inv_mul_cancel₀ (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu)).ne', one_smul]
      _ = (‖u‖ / ‖v‖) • ((‖v‖ / ‖u‖) • u) := by rw [← hinv, smul_smul]
      _ = (‖u‖ / ‖v‖) • v := by rw [hu_eq]
  · rintro ⟨c, hc, rfl⟩
    exact planarAngle_smul_pos hc v

/-- A function `ζ : EuclideanSpace ℝ (Fin 2) → α` is positively zero-homogeneous if and only if it
factors through `planarAngle` on nonzero vectors. -/
theorem isPosHomogeneousZero_iff_factors_planarAngle {α : Type*}
    {ζ : EuclideanSpace ℝ (Fin 2) → α} :
    IsPosHomogeneousZero ζ ↔
      ∃ φ : Real.Angle → α, ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → ζ y = φ (planarAngle y) := by
  constructor
  · intro hζ
    refine ⟨fun θ ↦ ζ !₂[Real.Angle.cos θ, Real.Angle.sin θ], fun y hy ↦ ?_⟩
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hpolar : y = ‖y‖ • !₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)] := by
      apply planarComplexEquiv.injective
      rw [map_smul, Complex.real_smul, planarComplexEquiv_apply, planarComplexEquiv_apply,
        ← norm_planarComplexEquiv y]
      have hre : (!₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)] :
          EuclideanSpace ℝ (Fin 2)) 0 = Real.cos (planarComplexEquiv y).arg := by
        simp [planarAngle_def]
      have him : (!₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)] :
          EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (planarComplexEquiv y).arg := by
        simp [planarAngle_def]
      rw [hre, him, Complex.ofReal_cos, Complex.ofReal_sin]
      exact (Complex.norm_mul_cos_add_sin_mul_I (planarComplexEquiv y)).symm
    have hunit_ne : !₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)] ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hpolar
      exact hy hpolar
    calc
      ζ y = ζ (‖y‖ • !₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)]) := by
        rw [← hpolar]
      _ = ζ !₂[Real.Angle.cos (planarAngle y), Real.Angle.sin (planarAngle y)] :=
        hζ hnorm_pos hunit_ne
  · rintro ⟨φ, hφ⟩ c hc y hy
    rw [hφ (c • y) (smul_ne_zero hc.ne' hy), hφ y hy, planarAngle_smul_pos hc y]

/-- The affine line in `EuclideanSpace ℝ (Fin 2)` passing through `z₀` in unit direction
`(cos β, sin β)`. -/
noncomputable def planarLine (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' z₀ (ℝ ∙ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos β, Real.sin β])

/-- Definitional unfolding of `EuclideanGeometry.planarLine`. -/
theorem planarLine_def (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    planarLine z₀ β =
      AffineSubspace.mk' z₀
        (ℝ ∙ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos β, Real.sin β]) :=
  rfl

/-- The base point `z₀` belongs to `planarLine z₀ β`. -/
theorem self_mem_planarLine (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    z₀ ∈ planarLine z₀ β :=
  AffineSubspace.self_mem_mk' z₀ _

/-- Parametric membership characterization of `EuclideanGeometry.planarLine`. -/
theorem mem_planarLine_iff {z₀ : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ planarLine z₀ β ↔
      ∃ t : ℝ, y = z₀ + t • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos β, Real.sin β] := by
  rw [planarLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [eq_add_of_sub_eq' ht.symm, add_comm]
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- Direction submodule of `EuclideanGeometry.planarLine`. -/
theorem direction_planarLine (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    (planarLine z₀ β).direction =
      ℝ ∙ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos β, Real.sin β] :=
  AffineSubspace.direction_mk' z₀ _

/-- Every `planarLine z₀ β` is nonempty, witnessed by its base point `z₀`. -/
instance instNonemptyPlanarLine (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    Nonempty (planarLine z₀ β) :=
  ⟨⟨z₀, self_mem_planarLine z₀ β⟩⟩

/-- The direction of `planarLine z₀ β` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionDirectionPlanarLine
    (z₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    (planarLine z₀ β).direction.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _
    (FiniteDimensional.completeSpace ℝ _)

private lemma submodule_reflection_congr {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂)
    (v : EuclideanSpace ℝ (Fin 2)) :
    K₁.reflection v = K₂.reflection v := by
  subst h
  rfl

private lemma planarComplexEquiv_reflection_dir (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos β, Real.sin β]
    planarComplexEquiv ((ℝ ∙ u).reflection v) =
      (Real.cos β + Real.sin β * Complex.I) ^ 2 * starRingEnd ℂ (planarComplexEquiv v) := by
  intro u
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hu_eq : planarComplexEquiv u = Real.cos β + Real.sin β * Complex.I := by
    rw [planarComplexEquiv_apply]
    simp [u]
  rw [Submodule.reflection_singleton_apply, hu_norm, RCLike.ofReal_one, one_pow, div_one,
    map_sub, map_nsmul, map_smul, Complex.real_smul, nsmul_eq_mul, Nat.cast_ofNat, hu_eq,
    ← inner_planarComplexEquiv u v, hu_eq, Complex.inner]
  have hcs : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, pow_two]
    linear_combination v 0 * hcs
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, pow_two]
    linear_combination v 1 * hcs

/-- **Planar Law of Reflection**: reflecting `ξ` across `planarLine z₀ β` maps the direction angle
of `y - ξ` (for `y ∈ planarLine z₀ β`, `y ≠ ξ`) to `2 * β - planarAngle (y - ξ)` in
`Real.Angle`. -/
theorem planarAngle_sub_reflection {z₀ ξ y : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hy : y ∈ planarLine z₀ β) (hne : y ≠ ξ) :
    planarAngle (y - EuclideanGeometry.reflection (planarLine z₀ β) ξ) =
      ((2 * β : ℝ) : Real.Angle) - planarAngle (y - ξ) := by
  have hrefl :
      y - EuclideanGeometry.reflection (planarLine z₀ β) ξ =
        (planarLine z₀ β).direction.reflection (y - ξ) := by
    rw [EuclideanGeometry.reflection_apply_of_mem (planarLine z₀ β) ξ hy, vsub_eq_sub,
      vadd_eq_add]
    calc
      y - ((planarLine z₀ β).direction.reflection (ξ - y) + y)
          = -(planarLine z₀ β).direction.reflection (ξ - y) := by abel
      _ = (planarLine z₀ β).direction.reflection (-(ξ - y)) := (map_neg _ _).symm
      _ = (planarLine z₀ β).direction.reflection (y - ξ) := by rw [neg_sub]
  rw [hrefl, submodule_reflection_congr (direction_planarLine z₀ β), planarAngle_def,
    planarComplexEquiv_reflection_dir]
  set e : ℂ := Real.cos β + Real.sin β * Complex.I
  set w : ℂ := planarComplexEquiv (y - ξ)
  have he_ne : e ≠ 0 := by
    intro h
    have hre : e.re = 0 := by rw [h, Complex.zero_re]
    have him : e.im = 0 := by rw [h, Complex.zero_im]
    simp only [e, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add] at hre him
    nlinarith [Real.cos_sq_add_sin_sq β]
  have hw_ne : w ≠ 0 := planarComplexEquiv_eq_zero_iff.not.mpr (sub_ne_zero.mpr hne)
  have hconj_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
  rw [Complex.arg_mul_coe_angle (pow_ne_zero 2 he_ne) hconj_ne, Complex.arg_pow_coe_angle,
    Complex.arg_conj_coe_angle]
  have he_ang : (Complex.arg e : Real.Angle) = (β : Real.Angle) := by
    simpa [e] using Complex.arg_cos_add_sin_mul_I_coe_angle (β : Real.Angle)
  rw [he_ang, ← Real.Angle.natCast_mul_eq_nsmul, Nat.cast_ofNat, sub_eq_add_neg, planarAngle_def]

/-- **Planar Law of Reflection (incidence form)**: if `y ∈ planarLine z₀ β` lies on the open ray
from the reflected source `ξ_r = reflection (planarLine z₀ β) ξ` through `x` (`y = ξ_r + τ₀ •
(x - ξ_r)` with `0 < τ₀` and `y ≠ ξ_r`), then the incident ray angle `planarAngle (y - ξ)` equals
`2 * β - planarAngle (x - ξ_r)` in `Real.Angle`. -/
theorem planarAngle_incidence_reflection {z₀ ξ x y : EuclideanSpace ℝ (Fin 2)} {β τ₀ : ℝ}
    (hy : y ∈ planarLine z₀ β)
    (hray : y = EuclideanGeometry.reflection (planarLine z₀ β) ξ +
      τ₀ • (x - EuclideanGeometry.reflection (planarLine z₀ β) ξ))
    (hτ₀ : 0 < τ₀) (hne : y ≠ EuclideanGeometry.reflection (planarLine z₀ β) ξ) :
    planarAngle (y - ξ) =
      ((2 * β : ℝ) : Real.Angle) -
        planarAngle (x - EuclideanGeometry.reflection (planarLine z₀ β) ξ) := by
  have hy_ne_ξ : y ≠ ξ := by
    intro h
    apply hne
    rw [← sub_eq_zero, ← norm_eq_zero, norm_sub_reflection_eq (planarLine z₀ β) ξ hy, h, sub_self,
      norm_zero]
  have hlaw := planarAngle_sub_reflection hy hy_ne_ξ
  have hray' : y - EuclideanGeometry.reflection (planarLine z₀ β) ξ =
      τ₀ • (x - EuclideanGeometry.reflection (planarLine z₀ β) ξ) :=
    sub_eq_iff_eq_add'.mpr hray
  rw [hray', planarAngle_smul_pos hτ₀] at hlaw
  rw [hlaw]
  abel

end PlanarAngleAndReflection

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses in the Euclidean Plane -/

section PlanarWitnesses

/-- Convex-domain witness on `EuclideanSpace ℝ (Fin 2)`: on the open unit disk `Metric.ball 0 1`
from `0`, the visibility cone equals the entire disk. -/
theorem exists_visibilityCone_eq_self_euclideanSpace_fin_two :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ξ : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ ξ ∈ Ω ∧ visibilityCone Ω ξ = Ω :=
  ⟨Metric.ball 0 1, 0, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    visibilityCone_eq_self_of_convex (convex_ball 0 1) (Metric.mem_ball_self zero_lt_one)⟩

/-- Non-convex open domain witness on `EuclideanSpace ℝ (Fin 2)`: on the open annulus
`Metric.ball 0 3 \ Metric.closedBall 0 1` from `(2, 0)`, the visibility cone is open and
star-convex at `(2, 0)` yet strictly smaller than the annulus. -/
theorem exists_visibilityCone_ne_self_euclideanSpace_fin_two :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ξ : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ ξ ∈ Ω ∧ IsOpen (visibilityCone Ω ξ) ∧ StarConvex ℝ ξ (visibilityCone Ω ξ) ∧
        visibilityCone Ω ξ ≠ Ω := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 3 \ Metric.closedBall 0 1
  let ξ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  have hξ_norm : ‖ξ‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [ξ, Fin.sum_univ_two]
  have hx_norm : ‖x‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hξ_mem : ξ ∈ Ω :=
    ⟨by simp [Metric.mem_ball, hξ_norm]; norm_num, by simp [Metric.mem_closedBall, hξ_norm]⟩
  have hx_mem : x ∈ Ω :=
    ⟨by simp [Metric.mem_ball, hx_norm]; norm_num, by simp [Metric.mem_closedBall, hx_norm]⟩
  have hmid : ξ + (1 / 2 : ℝ) • (x - ξ) = 0 := by
    ext i
    fin_cases i <;> simp [ξ, x]; norm_num
  have hx_not_vis : x ∉ visibilityCone Ω ξ := by
    intro hvis
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := hmid ▸ hvis.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    exact h0.2 (Metric.mem_closedBall_self zero_le_one)
  refine ⟨Ω, ξ, hΩ_open, hξ_mem, isOpen_visibilityCone_of_mem hΩ_open hξ_mem,
    starConvex_visibilityCone_of_mem hξ_mem, ?_⟩
  intro heq
  apply hx_not_vis
  rw [heq]
  exact hx_mem

/-- Active reflected-visibility witness in the open upper half-plane across a lit segment on the
horizontal axis from virtual source `(1, -1)`. -/
theorem exists_mem_reflectedVisibilityCone_euclideanSpace_fin_two :
    ∃ (Ω γLit : Set (EuclideanSpace ℝ (Fin 2))) (ξ x : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ x ∈ reflectedVisibilityCone Ω γLit ξ := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1}
  let γLit : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0 ∧ |p 0| < 2}
  let ξ : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous
  refine ⟨Ω, γLit, ξ, x, hΩ_open, ?_⟩
  rw [mem_reflectedVisibilityCone_iff]
  refine ⟨by simp [Ω, x], 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · simp only [γLit, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, ξ, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro τ hτ
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, ξ, x, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hτ.1]

/-- Concrete reflection witness across `planarLine 0 0` (`β = 0`): the reflection of `(1, 1)` is
`(1, -1)`. -/
theorem reflection_planarLine_zero_one_one :
    EuclideanGeometry.reflection (planarLine 0 0) !₂[1, 1] = !₂[1, -1] := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarLine 0 0 := self_mem_planarLine 0 0
  rw [EuclideanGeometry.reflection_apply_of_mem (planarLine 0 0) !₂[1, 1] h0, vsub_eq_sub,
    sub_zero, vadd_eq_add, add_zero, submodule_reflection_congr (direction_planarLine 0 0),
    Submodule.reflection_singleton_apply]
  have hu : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos 0, Real.sin 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [hu]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, two_smul]

/-- Concrete planar reflection-angle witness across `planarLine 0 0` (`β = 0`) at `y = (2, 0)` and
`ξ = (1, 1)`. -/
theorem planarAngle_sub_reflection_planarLine_zero_witness :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    y ∈ planarLine 0 0 ∧
      planarAngle (y - EuclideanGeometry.reflection (planarLine 0 0) ξ) =
        -planarAngle (y - ξ) ∧
      planarAngle (y - EuclideanGeometry.reflection (planarLine 0 0) ξ) =
        ((Real.pi / 4 : ℝ) : Real.Angle) := by
  intro y ξ
  have hy : y ∈ planarLine 0 0 := by
    rw [mem_planarLine_iff]
    refine ⟨2, ?_⟩
    ext i
    fin_cases i <;> simp [y]
  have hne : y ≠ ξ := by
    intro h
    have h0 : y 1 = ξ 1 :=
      congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 1
    simp [y, ξ] at h0
  have hlaw : planarAngle (y - EuclideanGeometry.reflection (planarLine 0 0) ξ) =
      -planarAngle (y - ξ) := by
    simpa using planarAngle_sub_reflection hy hne
  refine ⟨hy, hlaw, ?_⟩
  rw [reflection_planarLine_zero_one_one, planarAngle_def, planarComplexEquiv_apply]
  have hsub : y - !₂[(1 : ℝ), -1] = !₂[1, 1] := by
    ext i
    fin_cases i <;> simp [y]; norm_num
  rw [hsub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_one,
    one_mul]
  have harg : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
    have hmem : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpos : (0 : ℝ) < √2 := by positivity
    have hmul : (√2 : ℂ) * (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 1 + Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext
      · simp; ring_nf; norm_num
      · simp; ring_nf; norm_num
    have h1 : Complex.arg ((√2 : ℂ) * (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = Real.pi / 4 :=
      Complex.arg_mul_cos_add_sin_mul_I hpos hmem
    rw [← hmul, h1]
  rw [harg]

/-- Non-constant positive witness for `IsPosHomogeneousZero` on `EuclideanSpace ℝ (Fin 2)`: the
directional cosine `v ↦ Real.Angle.cos (planarAngle v)` is positively zero-homogeneous and takes
distinct values at `(1, 0)` and `(-1, 0)`. -/
theorem exists_isPosHomogeneousZero_nonconst_euclideanSpace_fin_two :
    ∃ ζ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsPosHomogeneousZero ζ ∧ ζ !₂[1, 0] ≠ ζ !₂[-1, 0] := by
  refine ⟨fun v ↦ Real.Angle.cos (planarAngle v), ?_, ?_⟩
  · exact isPosHomogeneousZero_iff_factors_planarAngle.mpr ⟨Real.Angle.cos, fun _ _ ↦ rfl⟩
  · dsimp only
    have h1 : planarAngle !₂[(1 : ℝ), 0] = 0 := by
      simp [planarAngle_def]
    have h2 : planarAngle !₂[(-1 : ℝ), 0] = (Real.pi : Real.Angle) := by
      simp [planarAngle_def]
    rw [h1, h2, Real.Angle.cos_zero, Real.Angle.cos_coe, Real.cos_pi]
    norm_num

/-- Negative witness for `IsPosHomogeneousZero` on `EuclideanSpace ℝ (Fin 2)`: the Euclidean norm
`v ↦ ‖v‖` is not positively zero-homogeneous. -/
theorem exists_not_isPosHomogeneousZero_euclideanSpace_fin_two :
    ∃ ζ : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsPosHomogeneousZero ζ := by
  refine ⟨fun v ↦ ‖v‖, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hscale := h (c := 2) zero_lt_two he₀_ne
  simp only [norm_smul, Real.norm_ofNat, he₀_norm, mul_one] at hscale
  norm_num at hscale

end PlanarWitnesses

end EuclideanGeometry
