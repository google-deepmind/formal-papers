module

public import PaperLib.Geometry.Euclidean.Bieberbach.Basic
public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rotation Subgroups About Skew Lines in ℝ³

This module develops 3D Euclidean affine lines (`IsLine3D`), skew lines (`AreSkewLines`),
orientation-preserving isometries $E^+(\mathbb{R}^3)$ (`orientPresSubgroup`), point stabilizers
$\mathrm{SO}(P)$ (`orientPresStabilizer`), line rotation subgroups $R(l)$ (`lineRotationSubgroup`),
explicit Rodrigues rotations (`rotAboutAxis`), and the rotation transitivity theorem proving that
rotations about two skew lines generate all of $E^+(\mathbb{R}^3)$.

## Main declarations

* `EuclideanGeometry.IsLine3D`, `EuclideanGeometry.AreSkewLines`,
  `EuclideanGeometry.IsOrientationPreserving`, `EuclideanGeometry.orientPresSubgroup`,
  `EuclideanGeometry.orientPresStabilizer`, `EuclideanGeometry.IsRotationAbout`,
  `EuclideanGeometry.lineRotationSubgroup`, `EuclideanGeometry.rotAboutAxis`.
* `EuclideanGeometry.exists_inter_rotated_lines_of_skew`,
  `EuclideanGeometry.closure_lineRotationSubgroup_intersecting_eq_stabilizer`,
  `EuclideanGeometry.closure_lineRotationSubgroup_skew_eq_orientPres`,
  `EuclideanGeometry.eq_empty_or_univ_of_rotation_invariant_skew`.
* `EuclideanGeometry.xAxis`, `EuclideanGeometry.yAxis`, `EuclideanGeometry.shiftedYAxis`,
  `EuclideanGeometry.areSkewLines_xAxis_shiftedYAxis`,
  `EuclideanGeometry.not_areSkewLines_xAxis_yAxis`,
  `EuclideanGeometry.exists_areSkewLines_and_not_areSkewLines`.

## References

* Panna Gehér, Arsenii Sagdeev, Géza Tóth, *Canonical theorems in geometric Ramsey theory*,
  arXiv:2404.11454 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### 1. Affine lines and skew lines in ℝ³ -/

section Lines3D
private lemma unit_ne_zero {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) : u ≠ 0 :=
  fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu

private lemma inner_self_eq_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 :=
  by rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma norm_cross_eq_one_of_orth {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) : ‖u.cross v‖ = 1 := by
  have hsq : ‖u.cross v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_cross, hu, hv, huv]; ring
  nlinarith [norm_nonneg (u.cross v)]

private lemma unit_map_zero {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)}
    (hg : g 0 = 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) : ‖g v‖ = 1 := by
  rw [← dist_zero_right, ← hg, g.dist_eq, dist_zero_right, hv]

/-- An affine subspace $l \subseteq \mathbb{R}^3$ is a **3D affine line** if
$\dim_{\mathbb{R}} l.\mathrm{direction} = 1$. -/
def IsLine3D (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Module.finrank ℝ l.direction = 1

/-- Definitional unfolding of `EuclideanGeometry.IsLine3D`. -/
theorem isLine3D_def (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsLine3D l = (Module.finrank ℝ l.direction = 1) := rfl

@[simp, grind =]
theorem isLine3D_iff {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} :
    IsLine3D l ↔ Module.finrank ℝ l.direction = 1 := Iff.rfl

/-- Every 3D affine line is nonempty. -/
theorem IsLine3D.nonempty {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hl : IsLine3D l) :
    (l : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, Ne, AffineSubspace.coe_eq_bot_iff]
  intro hbot; rw [isLine3D_iff, hbot, AffineSubspace.direction_bot, finrank_bot] at hl; omega

/-- If $l$ is a 3D affine line and $u \in l.\mathrm{direction}$ is nonzero, then
$l.\mathrm{direction} = \mathbb{R} \cdot u$. -/
theorem IsLine3D.direction_eq_span_singleton {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hl : IsLine3D l) {u : EuclideanSpace ℝ (Fin 3)} (hu_mem : u ∈ l.direction) (hu_ne : u ≠ 0) :
    l.direction = ℝ ∙ u := by
  refine (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u l.direction).mpr hu_mem) ?_).symm
  rw [finrank_span_singleton hu_ne, isLine3D_iff.mp hl]

/-- Every 3D affine line admits a base point $p \in l$ and a unit direction vector $u$ spanning
$l.\mathrm{direction}$. -/
theorem IsLine3D.exists_point_unit_direction {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hl : IsLine3D l) :
    ∃ p u : EuclideanSpace ℝ (Fin 3), p ∈ l ∧ ‖u‖ = 1 ∧ l.direction = ℝ ∙ u := by
  obtain ⟨p, hp⟩ := hl.nonempty
  have hne : l.direction ≠ ⊥ := fun hb ↦ by rw [isLine3D_iff, hb, finrank_bot] at hl; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u := (‖v‖)⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  exact ⟨p, u, hp, hu,
    hl.direction_eq_span_singleton (l.direction.smul_mem _ hv_mem) (unit_ne_zero hu)⟩

/-- The affine subspace through $p$ in the direction $\mathbb{R} \cdot u$ for $u \ne 0$ is a
3D affine line. -/
theorem isLine3D_mk'_span_singleton (p : EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) : IsLine3D (AffineSubspace.mk' p (ℝ ∙ u)) := by
  rw [isLine3D_iff, AffineSubspace.direction_mk', finrank_span_singleton hu]

/-- The linear part of `g.toRealAffineIsometryEquiv` coincides with `EuclideanGeometry.eucRot g`. -/
theorem toRealAffineIsometryEquiv_linearIsometryEquiv
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    g.toRealAffineIsometryEquiv.linearIsometryEquiv = eucRot g := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  simpa [eucRot_apply] using g.toRealAffineIsometryEquiv.map_vsub x (0 : EuclideanSpace ℝ (Fin 3))

private lemma toAffineMap_linear_eq (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    g.toRealAffineIsometryEquiv.toAffineMap.linear = (eucRot g).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  change g.toRealAffineIsometryEquiv.linearIsometryEquiv x = eucRot g x
  rw [toRealAffineIsometryEquiv_linearIsometryEquiv]

private lemma map_inv_map_self (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    (l.map g.toRealAffineIsometryEquiv.toAffineMap).map
      g⁻¹.toRealAffineIsometryEquiv.toAffineMap = l := by
  rw [AffineSubspace.map_map]; ext x
  simp only [AffineSubspace.mem_map, AffineMap.coe_comp, Function.comp_apply]
  change (∃ y ∈ l, g⁻¹ (g y) = x) ↔ x ∈ l; simp

/-- The image of a 3D affine line under a Euclidean isometry is again a 3D affine line. -/
theorem isLine3D_map_iff (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsLine3D (l.map g.toRealAffineIsometryEquiv.toAffineMap) ↔ IsLine3D l := by
  rw [isLine3D_iff, isLine3D_iff, AffineSubspace.map_direction, toAffineMap_linear_eq,
    LinearEquiv.finrank_map_eq (eucRot g).toLinearEquiv l.direction]

/-- Two affine lines $l_1, l_2 \subseteq \mathbb{R}^3$ are **skew** if both are 3D affine lines,
they are disjoint, and they have distinct direction subspaces. -/
def AreSkewLines (l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsLine3D l₁ ∧ IsLine3D l₂ ∧ Disjoint (l₁ : Set (EuclideanSpace ℝ (Fin 3))) l₂ ∧
    l₁.direction ≠ l₂.direction

/-- Definitional unfolding of `EuclideanGeometry.AreSkewLines`. -/
theorem areSkewLines_def (l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    AreSkewLines l₁ l₂ = (IsLine3D l₁ ∧ IsLine3D l₂ ∧
      Disjoint (l₁ : Set (EuclideanSpace ℝ (Fin 3))) l₂ ∧ l₁.direction ≠ l₂.direction) := rfl

@[simp, grind =]
theorem areSkewLines_iff {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} :
    AreSkewLines l₁ l₂ ↔ IsLine3D l₁ ∧ IsLine3D l₂ ∧
      Disjoint (l₁ : Set (EuclideanSpace ℝ (Fin 3))) l₂ ∧ l₁.direction ≠ l₂.direction := Iff.rfl

/-- Skewness of 3D lines is symmetric. -/
theorem AreSkewLines.symm {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (h : AreSkewLines l₁ l₂) : AreSkewLines l₂ l₁ := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
end Lines3D

/-! ### 2. Orientation-preserving isometries, point stabilizers, and line rotations -/

section OrientPres
/-- A Euclidean isometry $g \colon \mathbb{R}^3 \xrightarrow{\sim} \mathbb{R}^3$ is
**orientation-preserving** if $\det(R(g)) = 1$. -/
def IsOrientationPreserving (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) : Prop :=
  LinearMap.det (eucRot g).toLinearMap = 1

/-- Definitional unfolding of `EuclideanGeometry.IsOrientationPreserving`. -/
theorem isOrientationPreserving_def (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreserving g = (LinearMap.det (eucRot g).toLinearMap = 1) := rfl

@[simp, grind =]
theorem isOrientationPreserving_iff {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    IsOrientationPreserving g ↔ LinearMap.det (eucRot g).toLinearMap = 1 := Iff.rfl

/-- The identity isometry is orientation-preserving. -/
theorem isOrientationPreserving_one :
    IsOrientationPreserving (1 : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) := by
  rw [isOrientationPreserving_iff, eucRot_one]; exact LinearMap.det_id

/-- Orientation preservation is closed under composition. -/
theorem isOrientationPreserving_mul {g h : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)}
    (hg : IsOrientationPreserving g) (hh : IsOrientationPreserving h) :
    IsOrientationPreserving (g * h) := by
  rw [isOrientationPreserving_iff, eucRot_mul]
  change LinearMap.det ((eucRot g).toLinearMap.comp (eucRot h).toLinearMap) = 1
  rw [LinearMap.det_comp, isOrientationPreserving_iff.mp hg, isOrientationPreserving_iff.mp hh,
    mul_one]

/-- An inverse isometry is orientation-preserving iff the original isometry is. -/
theorem isOrientationPreserving_inv {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    IsOrientationPreserving g⁻¹ ↔ IsOrientationPreserving g := by
  have hdet : ∀ k : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
      IsOrientationPreserving k → IsOrientationPreserving k⁻¹ := fun k hk ↦ by
    rw [isOrientationPreserving_iff, eucRot_inv]
    have hc := congrArg LinearMap.det (LinearMap.ext fun x ↦ (eucRot k).symm_apply_apply x :
      ((eucRot k)⁻¹).toLinearMap.comp (eucRot k).toLinearMap = LinearMap.id)
    rwa [LinearMap.det_comp, LinearMap.det_id, isOrientationPreserving_iff.mp hk, mul_one] at hc
  exact ⟨fun h ↦ by simpa using hdet g⁻¹ h, hdet g⟩

/-- Orientation preservation is invariant under conjugation. -/
theorem isOrientationPreserving_conj (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    {h : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} (hh : IsOrientationPreserving h) :
    IsOrientationPreserving (g * h * g⁻¹) := by
  rw [isOrientationPreserving_iff, eucRot_mul, eucRot_mul, eucRot_inv]
  have hmul : (eucRot g).toLinearMap.comp ((eucRot g)⁻¹).toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ (eucRot g).apply_symm_apply x
  rw [show ((eucRot g * eucRot h) * (eucRot g)⁻¹).toLinearMap =
      ((eucRot g).toLinearMap.comp (eucRot h).toLinearMap).comp ((eucRot g)⁻¹).toLinearMap
      from rfl, LinearMap.det_comp, LinearMap.det_comp, isOrientationPreserving_iff.mp hh, mul_one,
    ← LinearMap.det_comp, hmul, LinearMap.det_id]

/-- Every Euclidean translation is orientation-preserving. -/
theorem isOrientationPreserving_addRight (v : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreserving (IsometryEquiv.addRight v) := by
  rw [isOrientationPreserving_iff, eucRot_addRight]; exact LinearMap.det_id

/-- The subgroup $E^+(\mathbb{R}^3) \le \mathrm{Isom}(\mathbb{R}^3)$ of orientation-preserving
Euclidean isometries. -/
noncomputable def orientPresSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) where
  carrier := {g | IsOrientationPreserving g}
  one_mem' := isOrientationPreserving_one
  mul_mem' := isOrientationPreserving_mul
  inv_mem' ha := isOrientationPreserving_inv.mpr ha

/-- Definitional unfolding of `EuclideanGeometry.orientPresSubgroup`. -/
theorem orientPresSubgroup_def :
    (orientPresSubgroup : Set (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))) =
      {g | IsOrientationPreserving g} := rfl

@[simp, grind =]
theorem mem_orientPresSubgroup_iff {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    g ∈ orientPresSubgroup ↔ IsOrientationPreserving g := Iff.rfl

/-- Every pure translation of $\mathbb{R}^3$ is orientation-preserving. -/
theorem translationSubgroup_le_orientPresSubgroup : translationSubgroup 3 ≤ orientPresSubgroup := by
  intro _ hg
  obtain ⟨v, rfl⟩ := mem_translationSubgroup_iff_exists.mp hg
  exact isOrientationPreserving_addRight v

/-- The point-stabilizer subgroup $\mathrm{SO}(P) = \{g \in E^+(\mathbb{R}^3) \mid g(P) = P\}$. -/
noncomputable def orientPresStabilizer (P : EuclideanSpace ℝ (Fin 3)) :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) where
  carrier := {g | IsOrientationPreserving g ∧ g P = P}
  one_mem' := ⟨isOrientationPreserving_one, rfl⟩
  mul_mem' ha hb := ⟨isOrientationPreserving_mul ha.1 hb.1, by simp [ha.2, hb.2]⟩
  inv_mem' {g} ha := ⟨isOrientationPreserving_inv.mpr ha.1,
    (IsometryEquiv.symm_apply_eq g).mpr ha.2.symm⟩

/-- Definitional unfolding of `EuclideanGeometry.orientPresStabilizer`. -/
theorem orientPresStabilizer_def (P : EuclideanSpace ℝ (Fin 3)) :
    (orientPresStabilizer P : Set (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))) =
      {g | IsOrientationPreserving g ∧ g P = P} := rfl

@[simp, grind =]
theorem mem_orientPresStabilizer_iff {P : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    g ∈ orientPresStabilizer P ↔ IsOrientationPreserving g ∧ g P = P := Iff.rfl

theorem orientPresStabilizer_le_orientPresSubgroup (P : EuclideanSpace ℝ (Fin 3)) :
    orientPresStabilizer P ≤ orientPresSubgroup := fun _ hg ↦ hg.1

/-- An isometry $g$ of $\mathbb{R}^3$ is a **rotation about an affine line $l$** if it is
orientation-preserving and fixes every point of $l$. -/
def IsRotationAbout (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOrientationPreserving g ∧ ∀ x ∈ l, g x = x

/-- Definitional unfolding of `EuclideanGeometry.IsRotationAbout`. -/
theorem isRotationAbout_def (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    IsRotationAbout l g = (IsOrientationPreserving g ∧ ∀ x ∈ l, g x = x) := rfl

@[simp, grind =]
theorem isRotationAbout_iff {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    IsRotationAbout l g ↔ IsOrientationPreserving g ∧ ∀ x ∈ l, g x = x := Iff.rfl

/-- The subgroup $R(l) \le E^+(\mathbb{R}^3)$ of all rotations about an affine line $l$. -/
noncomputable def lineRotationSubgroup (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) where
  carrier := {g | IsRotationAbout l g}
  one_mem' := ⟨isOrientationPreserving_one, fun _ _ ↦ rfl⟩
  mul_mem' ha hb :=
    ⟨isOrientationPreserving_mul ha.1 hb.1, fun x hx ↦ by simp [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' {g} ha := ⟨isOrientationPreserving_inv.mpr ha.1,
    fun x hx ↦ (IsometryEquiv.symm_apply_eq g).mpr (ha.2 x hx).symm⟩

/-- Definitional unfolding of `EuclideanGeometry.lineRotationSubgroup`. -/
theorem lineRotationSubgroup_def (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    (lineRotationSubgroup l : Set (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))) =
      {g | IsRotationAbout l g} := rfl

@[simp, grind =]
theorem mem_lineRotationSubgroup_iff {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} :
    g ∈ lineRotationSubgroup l ↔ IsRotationAbout l g := Iff.rfl

/-- Every rotation about an affine line $l$ is orientation-preserving. -/
theorem lineRotationSubgroup_le_orientPresSubgroup
    (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    lineRotationSubgroup l ≤ orientPresSubgroup := fun _ hg ↦ hg.1

/-- Every rotation about a line $l$ passing through $P$ lies in the point stabilizer of $P$. -/
theorem lineRotationSubgroup_le_orientPresStabilizer_of_mem
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ l) :
    lineRotationSubgroup l ≤ orientPresStabilizer P := fun _ hg ↦ ⟨hg.1, hg.2 P hP⟩

/-- Conjugating a rotation about $l$ by any isometry $g$ yields a rotation about $g(l)$. -/
theorem conj_mem_lineRotationSubgroup (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} (hh : h ∈ lineRotationSubgroup l) :
    g * h * g⁻¹ ∈ lineRotationSubgroup (l.map g.toRealAffineIsometryEquiv.toAffineMap) := by
  rw [mem_lineRotationSubgroup_iff, isRotationAbout_iff]
  refine ⟨isOrientationPreserving_conj g hh.1, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  change g (h (g.symm (g.toRealAffineIsometryEquiv x))) = g.toRealAffineIsometryEquiv x
  have hgx : g.toRealAffineIsometryEquiv x = g x := rfl; rw [hgx, g.symm_apply_apply, hh.2 x hx]

/-- If $g \in G$ and $R(l) \le G$, then $R(g(l)) \le G$. -/
theorem lineRotationSubgroup_map_le
    {G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} (hg : g ∈ G)
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hl : lineRotationSubgroup l ≤ G) :
    lineRotationSubgroup (l.map g.toRealAffineIsometryEquiv.toAffineMap) ≤ G := by
  intro k hk
  have hconj : g⁻¹ * k * g ∈ lineRotationSubgroup l := by
    simpa [map_inv_map_self] using conj_mem_lineRotationSubgroup g⁻¹ hk
  simpa [mul_assoc] using G.mul_mem (G.mul_mem hg (hl hconj)) (G.inv_mem hg)
end OrientPres

/-! ### 3. Explicit Rodrigues rotations and orthonormal frames -/

section Rodrigues
private lemma exists_cos_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show (1 - a ^ 2) = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine ⟨if 0 ≤ b then Real.arccos a else -Real.arccos a,
    by split_ifs <;> simp [Real.cos_arccos ha1 ha2], ?_⟩
  split_ifs with hb
  · rw [hsin, abs_of_nonneg hb]
  · rw [Real.sin_neg, hsin, abs_of_neg (not_le.mp hb), neg_neg]

private lemma exists_oriented_frame_of_unit (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ v w : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ ⟪u, w⟫ = 0 ∧
      ⟪v, w⟫ = 0 ∧ u.cross v = w ∧ v.cross w = u ∧ w.cross u = v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hrank : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton (unit_ne_zero hu)
  have hne : (ℝ ∙ u)ᗮ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hrank; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v := (‖v₀‖)⁻¹ • v₀
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have huv : ⟪u, v⟫ = 0 :=
    (Submodule.smul_mem _ (‖v₀‖)⁻¹ hv₀_mem) u (Submodule.mem_span_singleton_self u)
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  exact ⟨v, u.cross v, hv, norm_cross_eq_one_of_orth hu hv huv, huv,
    EuclideanSpace.inner_self_cross u v, EuclideanSpace.inner_cross_self u v, rfl,
    by rw [EuclideanSpace.cross_cross_right, hvu, zero_smul, sub_zero, inner_self_eq_one hv,
      one_smul],
    by rw [EuclideanSpace.cross_cross_left, inner_self_eq_one hu, one_smul, hvu, zero_smul,
      sub_zero]⟩

private noncomputable def orthonormalBasisOfFrame {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, e₃]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first | exact inner_self_eq_one h1 | exact inner_self_eq_one h2 | exact inner_self_eq_one h3 |
        simpa using h12 | simpa using h13 | simpa using h23 |
        simpa [real_inner_comm] using h12 | simpa [real_inner_comm] using h13 |
        simpa [real_inner_comm] using h23
  (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)).toOrthonormalBasis
    (by simpa [basisOfLinearIndependentOfCardEqFinrank] using hon)

private lemma orthonormalBasisOfFrame_apply {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23 0 = e₁ ∧
    orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23 1 = e₂ ∧
    orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23 2 = e₃ :=
  ⟨by simp [orthonormalBasisOfFrame, basisOfLinearIndependentOfCardEqFinrank],
   by simp [orthonormalBasisOfFrame, basisOfLinearIndependentOfCardEqFinrank],
   by simp [orthonormalBasisOfFrame, basisOfLinearIndependentOfCardEqFinrank]⟩

private lemma frame_decomp {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃ := by
  let ob := orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23
  have hob := orthonormalBasisOfFrame_apply h1 h2 h3 h12 h13 h23
  have hsum := ob.sum_repr' v
  rw [Fin.sum_univ_three, hob.1, hob.2.1, hob.2.2] at hsum
  conv_lhs => rw [← hsum]

private lemma frame_parseval {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪e₁, v⟫ ^ 2 + ⟪e₂, v⟫ ^ 2 + ⟪e₃, v⟫ ^ 2 = ‖v‖ ^ 2 := by
  let ob := orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23
  have hob := orthonormalBasisOfFrame_apply h1 h2 h3 h12 h13 h23
  have h := ob.sum_inner_mul_inner v v
  rw [Fin.sum_univ_three, hob.1, hob.2.1, hob.2.2, real_inner_self_eq_norm_sq] at h
  rw [← h]; simp only [sq, real_inner_comm]

private noncomputable def rodriguesVec (u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ⟪v, u⟫ • u + Real.cos θ • (v - ⟪v, u⟫ • u) + Real.sin θ • (u.cross v)

private lemma rodriguesVec_add (u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    rodriguesVec u θ (v₁ + v₂) = rodriguesVec u θ v₁ + rodriguesVec u θ v₂ := by
  dsimp [rodriguesVec]; rw [inner_add_left, EuclideanSpace.cross_add_right]; module

private lemma rodriguesVec_smul (u : EuclideanSpace ℝ (Fin 3)) (θ c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : rodriguesVec u θ (c • v) = c • rodriguesVec u θ v := by
  dsimp [rodriguesVec]; rw [real_inner_smul_left, EuclideanSpace.cross_smul_right]; module

private lemma rodriguesVec_zero (u v : EuclideanSpace ℝ (Fin 3)) : rodriguesVec u 0 v = v := by
  simp [rodriguesVec]

private lemma rodriguesVec_frame {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)} (h1 : ‖e₁‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (hc12 : e₁.cross e₂ = e₃) (hc31 : e₃.cross e₁ = e₂)
    (θ a b c : ℝ) : rodriguesVec e₁ θ (a • e₁ + b • e₂ + c • e₃) =
      a • e₁ + (b * Real.cos θ - c * Real.sin θ) • e₂ +
        (b * Real.sin θ + c * Real.cos θ) • e₃ := by
  have hinner : ⟪a • e₁ + b • e₂ + c • e₃, e₁⟫ = a := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_self_eq_one h1, real_inner_comm e₁ e₂, h12,
      real_inner_comm e₁ e₃, h13]; ring
  have hcross : e₁.cross (a • e₁ + b • e₂ + c • e₃) = b • e₃ - c • e₂ := by
    rw [EuclideanSpace.cross_add_right, EuclideanSpace.cross_add_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, zero_add,
      hc12, show e₁.cross e₃ = -e₂ by rw [EuclideanSpace.cross_anticomm e₃ e₁, hc31]]; module
  dsimp [rodriguesVec]; rw [hinner, hcross]; module

private lemma rodriguesVec_comp {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rodriguesVec u θ₁ (rodriguesVec u θ₂ v) = rodriguesVec u (θ₁ + θ₂) v := by
  obtain ⟨e₂, e₃, h2, h3, h12, h13, h23, hc12, _, hc31⟩ := exists_oriented_frame_of_unit u hu
  have hfrm := rodriguesVec_frame hu h12 h13 hc12 hc31
  have hv := frame_decomp hu h2 h3 h12 h13 h23 v
  conv_lhs => rw [hv, hfrm θ₂, hfrm θ₁]
  conv_rhs => rw [hv, hfrm (θ₁ + θ₂)]
  rw [Real.cos_add, Real.sin_add]; module

private lemma norm_rodriguesVec {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rodriguesVec u θ v‖ = ‖v‖ := by
  obtain ⟨e₂, e₃, h2, h3, h12, h13, h23, hc12, _, hc31⟩ := exists_oriented_frame_of_unit u hu
  let a := ⟪u, v⟫; let b := ⟪e₂, v⟫; let c := ⟪e₃, v⟫
  have hrot : rodriguesVec u θ v = a • u + (b * Real.cos θ - c * Real.sin θ) • e₂ +
      (b * Real.sin θ + c * Real.cos θ) • e₃ := by
    conv_lhs => rw [frame_decomp hu h2 h3 h12 h13 h23 v]
    exact rodriguesVec_frame hu h12 h13 hc12 hc31 θ a b c
  have h21 : ⟪e₂, u⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e₃, u⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  have hsq : ‖rodriguesVec u θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hrot, ← real_inner_self_eq_norm_sq, ← frame_parseval hu h2 h3 h12 h13 h23 v]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_eq_one hu, inner_self_eq_one h2, inner_self_eq_one h3, h12, h13, h23, h21,
      h31, h32]
    linear_combination (b ^ 2 + c ^ 2) * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (rodriguesVec u θ v), norm_nonneg v]

/-- Explicit Rodrigues rotation about the line through $p_0$ in unit direction $u$ by angle
$\theta \in \mathbb{R}$, given by $x \mapsto p_0 + \langle x - p_0, u \rangle u +
\cos\theta ((x - p_0) - \langle x - p_0, u \rangle u) + \sin\theta (u \times (x - p_0))$. -/
noncomputable def rotAboutAxis (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) where
  toFun x := p₀ + (⟪x - p₀, u⟫ • u +
    Real.cos θ • ((x - p₀) - ⟪x - p₀, u⟫ • u) + Real.sin θ • (u.cross (x - p₀)))
  invFun y := p₀ + (⟪y - p₀, u⟫ • u +
    Real.cos (-θ) • ((y - p₀) - ⟪y - p₀, u⟫ • u) + Real.sin (-θ) • (u.cross (y - p₀)))
  left_inv x := by
    change p₀ + rodriguesVec u (-θ) ((p₀ + rodriguesVec u θ (x - p₀)) - p₀) = x
    rw [add_sub_cancel_left, rodriguesVec_comp hu, neg_add_cancel,
      rodriguesVec_zero, add_sub_cancel]
  right_inv y := by
    change p₀ + rodriguesVec u θ ((p₀ + rodriguesVec u (-θ) (y - p₀)) - p₀) = y
    rw [add_sub_cancel_left, rodriguesVec_comp hu, add_neg_cancel,
      rodriguesVec_zero, add_sub_cancel]
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]; congr 1
    change dist (p₀ + rodriguesVec u θ (x - p₀)) (p₀ + rodriguesVec u θ (y - p₀)) = dist x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, sub_eq_add_neg,
      show -rodriguesVec u θ (y - p₀) = rodriguesVec u θ (-(y - p₀)) by
        simpa using (rodriguesVec_smul u θ (-1) (y - p₀)).symm,
      ← rodriguesVec_add, show (x - p₀) + -(y - p₀) = x - y by abel]
    exact norm_rodriguesVec hu θ (x - y)

private lemma rotAboutAxis_eq_rodriguesVec (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotAboutAxis p₀ u hu θ x = p₀ + rodriguesVec u θ (x - p₀) := rfl

/-- Definitional unfolding of `EuclideanGeometry.rotAboutAxis`. -/
theorem rotAboutAxis_def (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotAboutAxis p₀ u hu θ x = p₀ + (⟪x - p₀, u⟫ • u +
      Real.cos θ • ((x - p₀) - ⟪x - p₀, u⟫ • u) + Real.sin θ • (u.cross (x - p₀))) := rfl

@[simp, grind =]
theorem rotAboutAxis_apply (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotAboutAxis p₀ u hu θ x = p₀ + (⟪x - p₀, u⟫ • u +
      Real.cos θ • ((x - p₀) - ⟪x - p₀, u⟫ • u) + Real.sin θ • (u.cross (x - p₀))) := rfl

theorem rotAboutAxis_apply_self (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    rotAboutAxis p₀ u hu θ p₀ = p₀ := by
  have hcz : u.cross 0 = 0 := by
    conv_lhs => arg 2; rw [← zero_smul ℝ u]
    rw [EuclideanSpace.cross_smul_right, zero_smul]
  simp [rotAboutAxis_apply, hcz]

@[simp]
theorem rotAboutAxis_zero (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    rotAboutAxis p₀ u hu 0 = 1 := by ext x i; simp [rotAboutAxis_apply]

theorem rotAboutAxis_add (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ₁ θ₂ : ℝ) :
    rotAboutAxis p₀ u hu (θ₁ + θ₂) = rotAboutAxis p₀ u hu θ₁ * rotAboutAxis p₀ u hu θ₂ := by
  refine IsometryEquiv.ext fun x ↦ ?_
  change p₀ + rodriguesVec u (θ₁ + θ₂) (x - p₀) =
    p₀ + rodriguesVec u θ₁ ((p₀ + rodriguesVec u θ₂ (x - p₀)) - p₀)
  rw [add_sub_cancel_left, rodriguesVec_comp hu]

@[simp]
theorem rotAboutAxis_neg (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    rotAboutAxis p₀ u hu (-θ) = (rotAboutAxis p₀ u hu θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← rotAboutAxis_add, neg_add_cancel, rotAboutAxis_zero]

@[simp]
theorem rotAboutAxis_symm (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    (rotAboutAxis p₀ u hu θ).symm = rotAboutAxis p₀ u hu (-θ) :=
  (rotAboutAxis_neg p₀ u hu θ).symm

/-- Linear part of `rotAboutAxis p₀ u hu θ` evaluated on `v`. -/
theorem eucRot_rotAboutAxis_apply (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    eucRot (rotAboutAxis p₀ u hu θ) v =
      ⟪v, u⟫ • u + Real.cos θ • (v - ⟪v, u⟫ • u) + Real.sin θ • (u.cross v) := by
  rw [eucRot_apply]
  change (p₀ + rodriguesVec u θ (v - p₀)) - (p₀ + rodriguesVec u θ (0 - p₀)) = rodriguesVec u θ v
  have hsub : rodriguesVec u θ (v - p₀) - rodriguesVec u θ (0 - p₀) = rodriguesVec u θ v := by
    rw [sub_eq_add_neg, show -rodriguesVec u θ (0 - p₀) = rodriguesVec u θ (-(0 - p₀)) by
      simpa using (rodriguesVec_smul u θ (-1) (0 - p₀)).symm, ← rodriguesVec_add]
    congr 1; abel
  rw [add_sub_add_left_eq_sub, hsub]

private lemma det_eucRot_of_frame {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (eucRot g).toLinearMap =
      ⟪e₁, eucRot g e₁⟫ * ⟪e₂, eucRot g e₂⟫ * ⟪e₃, eucRot g e₃⟫ -
        ⟪e₁, eucRot g e₁⟫ * ⟪e₂, eucRot g e₃⟫ * ⟪e₃, eucRot g e₂⟫ -
      ⟪e₁, eucRot g e₂⟫ * ⟪e₂, eucRot g e₁⟫ * ⟪e₃, eucRot g e₃⟫ +
        ⟪e₁, eucRot g e₂⟫ * ⟪e₂, eucRot g e₃⟫ * ⟪e₃, eucRot g e₁⟫ +
      ⟪e₁, eucRot g e₃⟫ * ⟪e₂, eucRot g e₁⟫ * ⟪e₃, eucRot g e₂⟫ -
        ⟪e₁, eucRot g e₃⟫ * ⟪e₂, eucRot g e₂⟫ * ⟪e₃, eucRot g e₁⟫ := by
  let ob := orthonormalBasisOfFrame h1 h2 h3 h12 h13 h23
  obtain ⟨hob0, hob1, hob2⟩ := orthonormalBasisOfFrame_apply h1 h2 h3 h12 h13 h23
  rw [← LinearMap.det_toMatrix ob.toBasis, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3, LinearMap.toMatrix ob.toBasis ob.toBasis (eucRot g).toLinearMap i j =
      ⟪ob i, eucRot g (ob j)⟫ := fun i j ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]; rfl
  simp only [hentry]; rw [hob0, hob1, hob2]

/-- Every Rodrigues rotation `rotAboutAxis p₀ u hu θ` is orientation-preserving ($\det = 1$). -/
theorem isOrientationPreserving_rotAboutAxis (p₀ u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (θ : ℝ) : IsOrientationPreserving (rotAboutAxis p₀ u hu θ) := by
  obtain ⟨v, w, hv, hw, huv, huw, hvw, hcross1, _, hcross3⟩ := exists_oriented_frame_of_unit u hu
  rw [isOrientationPreserving_iff, det_eucRot_of_frame hu hv hw huv huw hvw]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact hvw
  rw [show eucRot (rotAboutAxis p₀ u hu θ) u = u by
        rw [eucRot_rotAboutAxis_apply, inner_self_eq_one hu, EuclideanSpace.cross_self]; module,
      show eucRot (rotAboutAxis p₀ u hu θ) v = Real.cos θ • v + Real.sin θ • w by
        rw [eucRot_rotAboutAxis_apply, hvu, hcross1]; module,
      show eucRot (rotAboutAxis p₀ u hu θ) w = (-Real.sin θ) • v + Real.cos θ • w by
        rw [eucRot_rotAboutAxis_apply, hwu, show u.cross w = -v by
          rw [EuclideanSpace.cross_anticomm w u, hcross3]]; module]
  simp only [inner_add_right, real_inner_smul_right, inner_self_eq_one hu, inner_self_eq_one hv,
    inner_self_eq_one hw, huv, huw, hvw, hvu, hwu, hwv]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Every Rodrigues rotation about `(p₀, u)` belongs to `lineRotationSubgroup l` whenever `p₀ ∈ l`
and `u ∈ l.direction`. -/
theorem rotAboutAxis_mem_lineRotationSubgroup {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hl : IsLine3D l) {p₀ u : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ l) (hu_mem : u ∈ l.direction)
    (hu : ‖u‖ = 1) (θ : ℝ) : rotAboutAxis p₀ u hu θ ∈ lineRotationSubgroup l := by
  have hdir : l.direction = ℝ ∙ u := hl.direction_eq_span_singleton hu_mem (unit_ne_zero hu)
  rw [mem_lineRotationSubgroup_iff, isRotationAbout_iff]
  refine ⟨isOrientationPreserving_rotAboutAxis p₀ u hu θ, fun x hx ↦ ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir ▸ l.vsub_mem_direction hx hp₀)
  change t • u = x - p₀ at ht
  rw [rotAboutAxis_apply, ← ht, real_inner_smul_left, inner_self_eq_one hu, mul_one, sub_self,
    smul_zero, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, smul_zero,
    add_zero, add_zero, ht, add_sub_cancel]

/-- The Rodrigues rotation family `θ ↦ rotAboutAxis p₀ u hu θ` is continuous in the
compact-open topology on `ℝ³ ≃ᵢ ℝ³`. -/
theorem continuous_rotAboutAxis (p₀ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    Continuous (fun θ : ℝ ↦ rotAboutAxis p₀ u hu θ) := by
  rw [IsometryEquiv.continuous_iff]; intro x
  change Continuous (fun θ : ℝ ↦ p₀ + (⟪x - p₀, u⟫ • u +
    Real.cos θ • ((x - p₀) - ⟪x - p₀, u⟫ • u) + Real.sin θ • (u.cross (x - p₀))))
  exact continuous_const.add ((continuous_const.add
    (Real.continuous_cos.smul continuous_const)).add (Real.continuous_sin.smul continuous_const))

/-- For any point $P$ and unit vectors $u_1, u_2 \in \mathbb{R}^3$, there exists an
orientation-preserving isometry $g \in \mathrm{SO}(P)$ whose linear part maps $u_1$ to $u_2$. -/
theorem exists_orientPresStabilizer_eucRot_eq (P u₁ u₂ : EuclideanSpace ℝ (Fin 3))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) : ∃ g ∈ orientPresStabilizer P, eucRot g u₁ = u₂ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ u₁) ⊔ (ℝ ∙ u₂)
  have h1 : Module.finrank ℝ (ℝ ∙ u₁) = 1 := finrank_span_singleton (unit_ne_zero hu₁)
  have h2 : Module.finrank ℝ (ℝ ∙ u₂) = 1 := finrank_span_singleton (unit_ne_zero hu₂)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u₁) (ℝ ∙ u₂)
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  dsimp [S] at hadd
  have hperp_pos : 0 < Module.finrank ℝ Sᗮ := by dsimp [S]; omega
  have hperp_ne : Sᗮ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hperp_pos; omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
  let w := (‖w₀‖)⁻¹ • w₀; have hw_mem : w ∈ Sᗮ := Submodule.smul_mem _ _ hw₀_mem
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hu₁w : ⟪u₁, w⟫ = 0 :=
    hw_mem u₁ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁))
  have hwu₁ : ⟪w, u₁⟫ = 0 := by rw [real_inner_comm]; exact hu₁w
  have hwu₂ : ⟪w, u₂⟫ = 0 := by
    rw [real_inner_comm]
    exact hw_mem u₂ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂))
  let v := w.cross u₁; have hv : ‖v‖ = 1 := norm_cross_eq_one_of_orth hw hu₁ hwu₁
  have hwv : ⟪w, v⟫ = 0 := EuclideanSpace.inner_self_cross w u₁
  have huv : ⟪u₁, v⟫ = 0 := EuclideanSpace.inner_cross_self w u₁
  have hu₂_decomp : u₂ = ⟪u₁, u₂⟫ • u₁ + ⟪v, u₂⟫ • v := by
    have h := frame_decomp hw hu₁ hv hwu₁ hwv huv u₂; rw [hwu₂, zero_smul, zero_add] at h; exact h
  have hnorm_sq : ⟪u₁, u₂⟫ ^ 2 + ⟪v, u₂⟫ ^ 2 = 1 := by
    have h := frame_parseval hw hu₁ hv hwu₁ hwv huv u₂
    rw [hwu₂, hu₂, one_pow, zero_pow two_ne_zero, zero_add] at h; exact h
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq hnorm_sq
  refine ⟨rotAboutAxis P w hw θ,
    ⟨isOrientationPreserving_rotAboutAxis P w hw θ, rotAboutAxis_apply_self P w hw θ⟩, ?_⟩
  rw [eucRot_rotAboutAxis_apply, hu₁w, zero_smul, sub_zero, zero_add,
    show w.cross u₁ = v from rfl, hcos, hsin, ← hu₂_decomp]
end Rodrigues

/-! ### 4. Intersecting rotated lines from skew lines -/

section SkewLinesIntersection
private lemma exists_common_perpendicular_of_skew
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hskew : AreSkewLines l₁ l₂) :
    ∃ (P₁ P₂ u₁ u₂ : EuclideanSpace ℝ (Fin 3)),
      P₁ ∈ l₁ ∧ P₂ ∈ l₂ ∧ u₁ ∈ l₁.direction ∧ u₂ ∈ l₂.direction ∧
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ 0 < dist P₁ P₂ ∧
      ⟪P₂ - P₁, u₁⟫ = 0 ∧ ⟪P₂ - P₁, u₂⟫ = 0 ∧
      l₁.direction = ℝ ∙ u₁ ∧ l₂.direction = ℝ ∙ u₂ := by
  obtain ⟨hl₁, hl₂, hdisj, hdir_ne⟩ := hskew
  obtain ⟨p₁, u₁, hp₁, hu₁, hdir₁⟩ := hl₁.exists_point_unit_direction
  obtain ⟨p₂, u₂, hp₂, hu₂, hdir₂⟩ := hl₂.exists_point_unit_direction
  let c := ⟪u₁, u₂⟫
  have hc_lt : c ^ 2 < 1 := by
    have hne : u₁.cross u₂ ≠ 0 := by
      rw [EuclideanSpace.cross_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
      intro a b hab; by_contra hne0
      have hspan : u₂ ∈ ℝ ∙ u₁ := by
        by_cases hb : b = 0
        · rw [hb, zero_smul, add_zero] at hab
          exact absurd ((smul_eq_zero.mp hab).resolve_left fun ha0 ↦ hne0 ⟨ha0, hb⟩)
            (unit_ne_zero hu₁)
        · rw [Submodule.mem_span_singleton]; refine ⟨-(b⁻¹ * a), ?_⟩
          have h1 : b • u₂ = -(a • u₁) := eq_neg_of_add_eq_zero_right hab
          rw [neg_smul, mul_smul, ← smul_neg, ← h1, inv_smul_smul₀ hb u₂]
      exact hdir_ne (by
        rw [hdir₁, hdir₂]
        exact (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem u₂ (ℝ ∙ u₁)).mpr hspan)
          (by rw [finrank_span_singleton (unit_ne_zero hu₂),
            finrank_span_singleton (unit_ne_zero hu₁)])).symm)
    have hsq_pos : 0 < ‖u₁.cross u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [EuclideanSpace.norm_sq_cross, hu₁, hu₂] at hsq_pos
    change 0 < 1 ^ 2 * 1 ^ 2 - c ^ 2 at hsq_pos; linarith
  have hden : 1 - c ^ 2 ≠ 0 := by linarith
  let a₁ := ⟪p₂ - p₁, u₁⟫; let a₂ := ⟪p₂ - p₁, u₂⟫
  let t := (a₁ - c * a₂) / (1 - c ^ 2); let s := (c * a₁ - a₂) / (1 - c ^ 2)
  let P₁ := t • u₁ +ᵥ p₁; let P₂ := s • u₂ +ᵥ p₂
  have hP₁ : P₁ ∈ l₁ := l₁.vadd_mem_of_mem_direction
    (hdir₁ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₁)) hp₁
  have hP₂ : P₂ ∈ l₂ := l₂.vadd_mem_of_mem_direction
    (hdir₂ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₂)) hp₂
  have hdiff : P₂ - P₁ = (p₂ - p₁) + s • u₂ - t • u₁ := by simp [P₁, P₂]; abel
  have horth₁ : ⟪P₂ - P₁, u₁⟫ = 0 := by
    rw [hdiff, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (real_inner_comm u₂ u₁).symm, inner_self_eq_one hu₁]
    change a₁ + s * c - t * 1 = 0; dsimp [s, t]; field_simp; ring
  have horth₂ : ⟪P₂ - P₁, u₂⟫ = 0 := by
    rw [hdiff, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_eq_one hu₂]
    change a₂ + s * 1 - t * c = 0; dsimp [s, t]; field_simp; ring
  exact ⟨P₁, P₂, u₁, u₂, hP₁, hP₂, hdir₁ ▸ Submodule.mem_span_singleton_self u₁,
    hdir₂ ▸ Submodule.mem_span_singleton_self u₂, hu₁, hu₂,
    dist_pos.mpr fun h ↦ Set.disjoint_left.mp hdisj hP₁ (h ▸ hP₂),
    horth₁, horth₂, hdir₁, hdir₂⟩

private lemma skew_points_on_rotated_lines {P₁ P₂ e₁ e₂ e₃ u₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₃ : ‖e₃‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁₃ : ⟪e₁, e₃⟫ = 0)
    (he₂₃ : ⟪e₂, e₃⟫ = 0) (hcross12 : e₁.cross e₂ = e₃) (hcross23 : e₂.cross e₃ = e₁)
    (hcross31 : e₃.cross e₁ = e₂) {d c S θ₂ : ℝ} (hcS : c ^ 2 + S ^ 2 = 1) (hS : S ≠ 0)
    (hP₂ : P₂ = P₁ + d • e₃) (hu₂_eq : u₂ = c • e₁ + S • e₂) (hu₂ : ‖u₂‖ = 1)
    (hcos₂ : Real.cos θ₂ = (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2))
    (hsin₂ : Real.sin θ₂ = -2 * √3 * c / (1 + 3 * c ^ 2)) :
    let P := P₁ + (√3 * d * c / S) • e₁ + (2 * d) • e₃
    rotAboutAxis P₂ u₂ hu₂ θ₂ ((√3 * d * c / S) • e₁ +ᵥ P₁) = P ∧
      rotAboutAxis P₁ e₁ he₁ (Real.pi / 3) ((√3 * d / S) • u₂ +ᵥ P₂) = P := by
  intro P; have hD_ne : 1 + 3 * c ^ 2 ≠ 0 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he11 := inner_self_eq_one he₁; have he33 := inner_self_eq_one he₃
  have he31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₃
  have he32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂₃
  have hc13 : e₁.cross e₃ = -e₂ := by rw [EuclideanSpace.cross_anticomm e₃ e₁, hcross31]
  have hc21 : e₂.cross e₁ = -e₃ := by rw [EuclideanSpace.cross_anticomm e₁ e₂, hcross12]
  have hs2 : S ^ 2 = 1 - c ^ 2 := by linarith [hcS]
  refine ⟨?_, ?_⟩
  · let q₁ := (√3 * d * c / S) • e₁ +ᵥ P₁
    have hq₁_sub : q₁ - P₂ = (√3 * d * c / S) • e₁ + (-d) • e₃ := by simp [q₁, hP₂]; abel
    have hdot : ⟪q₁ - P₂, u₂⟫ = √3 * d * c ^ 2 / S := by
      rw [hq₁_sub, hu₂_eq]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, he11, he₁₂, he31, he32]; ring
    have hcr1 : u₂.cross (q₁ - P₂) = (-S * d) • e₁ + (c * d) • e₂ - (√3 * d * c) • e₃ := by
      rw [hq₁_sub, hu₂_eq]
      simp only [EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right,
        EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
        EuclideanSpace.cross_self, smul_zero, zero_add, hc13, hc21, hcross23]
      rw [smul_smul, show √3 * d * c / S * S = √3 * d * c by field_simp]; module
    have he1c : √3 * d * c ^ 2 / S * c + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) *
        (√3 * d * c / S - √3 * d * c ^ 2 / S * c) +
        (-2 * √3 * c / (1 + 3 * c ^ 2)) * (-S * d) = √3 * d * c / S := by
      field_simp; rw [hs2]; ring
    have he2c : √3 * d * c ^ 2 / S * S + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) *
        (-(√3 * d * c ^ 2 / S * S)) + (-2 * √3 * c / (1 + 3 * c ^ 2)) * (c * d) = 0 := by
      field_simp; ring
    have he3c : d + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) * (-d) +
        (-2 * √3 * c / (1 + 3 * c ^ 2)) * (-(√3 * d * c)) = 2 * d := by field_simp; rw [h3]; ring
    change rotAboutAxis P₂ u₂ hu₂ θ₂ q₁ = P
    rw [rotAboutAxis_apply, hdot, hcr1, hq₁_sub, hP₂, hu₂_eq, hcos₂, hsin₂,
      show (P₁ + d • e₃) + ((√3 * d * c ^ 2 / S) • (c • e₁ + S • e₂) +
        ((3 * c ^ 2 - 1) / (1 + 3 * c ^ 2)) • ((√3 * d * c / S) • e₁ + (-d) • e₃ -
          (√3 * d * c ^ 2 / S) • (c • e₁ + S • e₂)) +
        (-2 * √3 * c / (1 + 3 * c ^ 2)) • ((-S * d) • e₁ + (c * d) • e₂ - (√3 * d * c) • e₃)) =
        P₁ + (√3 * d * c ^ 2 / S * c + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) *
          (√3 * d * c / S - √3 * d * c ^ 2 / S * c) +
          (-2 * √3 * c / (1 + 3 * c ^ 2)) * (-S * d)) • e₁ +
        (√3 * d * c ^ 2 / S * S + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) *
          (-(√3 * d * c ^ 2 / S * S)) + (-2 * √3 * c / (1 + 3 * c ^ 2)) * (c * d)) • e₂ +
        (d + (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2) * (-d) +
          (-2 * √3 * c / (1 + 3 * c ^ 2)) * (-(√3 * d * c))) • e₃ by module,
      he1c, he2c, he3c]; simp [P]
  · let q₂ := (√3 * d / S) • u₂ +ᵥ P₂
    have hq₂_sub : q₂ - P₁ = (√3 * d * c / S) • e₁ + (√3 * d) • e₂ + d • e₃ := by
      simp only [q₂, vadd_eq_add, hP₂, hu₂_eq, smul_add, smul_smul,
        show √3 * d / S * S = √3 * d by field_simp, show √3 * d / S * c = √3 * d * c / S by ring]
      abel
    change rotAboutAxis P₁ e₁ he₁ (Real.pi / 3) q₂ = P
    rw [rotAboutAxis_eq_rodriguesVec, hq₂_sub, rodriguesVec_frame he₁ he₁₂ he₁₃ hcross12 hcross31,
      Real.cos_pi_div_three, Real.sin_pi_div_three,
      show P₁ + ((√3 * d * c / S) • e₁ + (√3 * d * (1 / 2) - d * (√3 / 2)) • e₂ +
        (√3 * d * (√3 / 2) + d * (1 / 2)) • e₃) =
        P₁ + (√3 * d * c / S) • e₁ + ((√3 * √3 / 2 + 1 / 2) * d) • e₃ by module,
      show √3 * √3 = 3 by nlinarith [h3]]; simp [P]; module

private lemma skew_rotated_directions_ne {P₁ P₂ e₁ e₂ e₃ u₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₃ : ‖e₃‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁₃ : ⟪e₁, e₃⟫ = 0)
    (he₂₃ : ⟪e₂, e₃⟫ = 0) (hcross12 : e₁.cross e₂ = e₃) {c S θ₂ : ℝ} (hcS : c ^ 2 + S ^ 2 = 1)
    (hS : S ≠ 0) (hu₂_eq : u₂ = c • e₁ + S • e₂) (hu₂ : ‖u₂‖ = 1)
    (hcos₂ : Real.cos θ₂ = (3 * c ^ 2 - 1) / (1 + 3 * c ^ 2))
    (hsin₂ : Real.sin θ₂ = -2 * √3 * c / (1 + 3 * c ^ 2))
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (he₁_mem : e₁ ∈ l₁.direction) (hdir₂ : l₂.direction = ℝ ∙ u₂) :
    let r₁ := rotAboutAxis P₁ e₁ he₁ (Real.pi / 3); let r₂ := rotAboutAxis P₂ u₂ hu₂ θ₂
    (l₁.map r₂.toRealAffineIsometryEquiv.toAffineMap).direction ≠
      (l₂.map r₁.toRealAffineIsometryEquiv.toAffineMap).direction := by
  intro r₁ r₂ hdir_eq; have hD_ne : 1 + 3 * c ^ 2 ≠ 0 := by positivity
  have hmem1 : eucRot r₂ e₁ ∈ (l₁.map r₂.toRealAffineIsometryEquiv.toAffineMap).direction := by
    rw [AffineSubspace.map_direction, toAffineMap_linear_eq]; exact Submodule.mem_map_of_mem he₁_mem
  rw [hdir_eq, AffineSubspace.map_direction, toAffineMap_linear_eq, hdir₂] at hmem1
  obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hmem1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have heq : eucRot r₂ e₁ = t • eucRot r₁ u₂ := by simpa [map_smul] using hy_eq.symm
  have he11 := inner_self_eq_one he₁; have he33 := inner_self_eq_one he₃
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have he31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₃
  have he32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂₃
  have hr1u2 : eucRot r₁ u₂ = c • e₁ + (1 / 2 * S) • e₂ + (√3 / 2 * S) • e₃ := by
    rw [eucRot_rotAboutAxis_apply, hu₂_eq]
    rw [show ⟪c • e₁ + S • e₂, e₁⟫ = c by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he11, he21]; ring,
      show e₁.cross (c • e₁ + S • e₂) = S • e₃ by
        simp only [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
          EuclideanSpace.cross_self, smul_zero, zero_add, hcross12],
      Real.cos_pi_div_three, Real.sin_pi_div_three]; module
  have hr2e1 : eucRot r₂ e₁ = c • (c • e₁ + S • e₂) +
      ((3 * c ^ 2 - 1) / (1 + 3 * c ^ 2)) • (S ^ 2 • e₁ - (c * S) • e₂) +
      (-2 * √3 * c / (1 + 3 * c ^ 2)) • ((-S) • e₃) := by
    rw [eucRot_rotAboutAxis_apply, hcos₂, hsin₂,
      show ⟪e₁, u₂⟫ = c by
        rw [hu₂_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, he11, he₁₂]
        ring,
      show e₁ - c • u₂ = S ^ 2 • e₁ - (c * S) • e₂ by
        rw [hu₂_eq, smul_add, smul_smul, smul_smul, show S ^ 2 = 1 - c * c by linarith [hcS]]
        module,
      show u₂.cross e₁ = (-S) • e₃ by
        rw [hu₂_eq]; simp only [EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
          EuclideanSpace.cross_self, smul_zero, zero_add, EuclideanSpace.cross_anticomm e₁ e₂,
          hcross12, smul_neg, neg_smul], hu₂_eq]
  have h3l : ⟪e₃, eucRot r₂ e₁⟫ = 2 * √3 * c * S / (1 + 3 * c ^ 2) := by
    rw [hr2e1]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, he31, he32,
      he33]; ring
  have h3r : ⟪e₃, eucRot r₁ u₂⟫ = √3 / 2 * S := by
    rw [hr1u2]; simp only [inner_add_right, real_inner_smul_right, he31, he32, he33]; ring
  have h1l : ⟪e₁, eucRot r₂ e₁⟫ = (5 * c ^ 2 - 1) / (1 + 3 * c ^ 2) := by
    rw [hr2e1]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, he11, he₁₂,
      he₁₃]
    have hs2 : S ^ 2 = 1 - c ^ 2 := by linarith [hcS]
    field_simp; simp only [mul_zero, add_zero, sub_zero]
    rw [show S * (c ^ 2 * 3 - 1) * S = (c ^ 2 * 3 - 1) * S ^ 2 by ring, hs2]; ring
  have h1r : ⟪e₁, eucRot r₁ u₂⟫ = c := by
    rw [hr1u2]; simp only [inner_add_right, real_inner_smul_right, he11, he₁₂, he₁₃]; ring
  have hdot3 : ⟪e₃, eucRot r₂ e₁⟫ = t * ⟪e₃, eucRot r₁ u₂⟫ := by rw [heq, real_inner_smul_right]
  have hdot1 : ⟪e₁, eucRot r₂ e₁⟫ = t * ⟪e₁, eucRot r₁ u₂⟫ := by rw [heq, real_inner_smul_right]
  rw [h3l, h3r] at hdot3; rw [h1l, h1r] at hdot1
  have htD : t * (1 + 3 * c ^ 2) = 4 * c := by
    have hmul := congrArg (· * (2 * (1 + 3 * c ^ 2))) hdot3
    have h4 : 4 * c * (√3 * S) = (t * (1 + 3 * c ^ 2)) * (√3 * S) := by
      calc 4 * c * (√3 * S) = 2 * √3 * c * S / (1 + 3 * c ^ 2) * (2 * (1 + 3 * c ^ 2)) := by
            field_simp; ring
        _ = t * (√3 / 2 * S) * (2 * (1 + 3 * c ^ 2)) := hmul
        _ = (t * (1 + 3 * c ^ 2)) * (√3 * S) := by ring
    exact (mul_right_cancel₀ (mul_ne_zero (by positivity) hS) h4).symm
  have hc2_eq : c ^ 2 = 1 := by
    have hmul := congrArg (· * (1 + 3 * c ^ 2)) hdot1
    rw [show (5 * c ^ 2 - 1) / (1 + 3 * c ^ 2) * (1 + 3 * c ^ 2) = 5 * c ^ 2 - 1 by field_simp,
      show t * c * (1 + 3 * c ^ 2) = 4 * c ^ 2 by rw [mul_right_comm, htD]; ring] at hmul
    linarith
  exact hS (sq_eq_zero_iff.mp (by linarith [hcS, hc2_eq]))

/-- **Step 1**: Given two skew lines $l_1, l_2 \subseteq \mathbb{R}^3$, there exist rotations
$r_1 \in R(l_1)$ and $r_2 \in R(l_2)$ whose rotated copies $l_1' = r_2(l_1)$ and $l_2' = r_1(l_2)$
intersect at a point $P \notin l_1$ and have distinct directions. -/
theorem exists_inter_rotated_lines_of_skew
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hskew : AreSkewLines l₁ l₂) :
    ∃ P : EuclideanSpace ℝ (Fin 3),
      ∃ r₁ ∈ lineRotationSubgroup l₁, ∃ r₂ ∈ lineRotationSubgroup l₂,
      let l₁' := l₁.map r₂.toRealAffineIsometryEquiv.toAffineMap
      let l₂' := l₂.map r₁.toRealAffineIsometryEquiv.toAffineMap
      P ∉ l₁ ∧ P ∈ l₁' ∧ P ∈ l₂' ∧ l₁'.direction ≠ l₂'.direction := by
  obtain ⟨P₁, P₂, u₁, u₂, hP₁, hP₂, hu₁_mem, hu₂_mem, hu₁, hu₂, hd_pos, horth₁, horth₂,
    hdir₁, hdir₂⟩ := exists_common_perpendicular_of_skew hskew
  let d := dist P₁ P₂; have hd_ne : d ≠ 0 := hd_pos.ne'
  let e₁ := u₁; let e₃ := d⁻¹ • (P₂ - P₁); let e₂ := e₃.cross e₁; have he₁ : ‖e₁‖ = 1 := hu₁
  have he₃ : ‖e₃‖ = 1 := by
    have hnorm : ‖P₂ - P₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd_pos.le, hnorm, inv_mul_cancel₀ hd_ne]
  have he₁₃ : ⟪e₁, e₃⟫ = 0 := by rw [real_inner_comm]; simp [e₃, e₁, real_inner_smul_left, horth₁]
  have he₃₁ : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₃
  have he₂ : ‖e₂‖ = 1 := norm_cross_eq_one_of_orth he₃ he₁ he₃₁
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := EuclideanSpace.inner_cross_self e₃ e₁
  have he₂₃ : ⟪e₂, e₃⟫ = 0 := by rw [real_inner_comm]; exact EuclideanSpace.inner_self_cross e₃ e₁
  have hcross12 : e₁.cross e₂ = e₃ := by
    rw [show e₂ = e₃.cross e₁ from rfl, EuclideanSpace.cross_cross_right,
      inner_self_eq_one he₁, one_smul, he₁₃, zero_smul, sub_zero]
  have hcross23 : e₂.cross e₃ = e₁ := by
    rw [show e₂ = e₃.cross e₁ from rfl, EuclideanSpace.cross_cross_left,
      inner_self_eq_one he₃, one_smul, he₁₃, zero_smul, sub_zero]
  have hu₂e₃ : ⟪e₃, u₂⟫ = 0 := by simp [e₃, real_inner_smul_left, horth₂]
  let c := ⟪e₁, u₂⟫; let S := ⟪e₂, u₂⟫
  have hu₂_eq : u₂ = c • e₁ + S • e₂ := by
    have h := frame_decomp he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ u₂; rw [hu₂e₃, zero_smul, add_zero] at h
    exact h
  have hcS : c ^ 2 + S ^ 2 = 1 := by
    have h := frame_parseval he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ u₂
    rw [hu₂e₃, hu₂, one_pow, zero_pow two_ne_zero, add_zero] at h; exact h
  have hS_ne : S ≠ 0 := fun hS0 ↦ by
    rw [hS0, zero_smul, add_zero] at hu₂_eq
    have hc_sq : c ^ 2 = 1 := by rw [hS0] at hcS; linarith
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0] at hc_sq; norm_num at hc_sq
    apply hskew.2.2.2; rw [hdir₁, hdir₂, show u₁ = e₁ from rfl, hu₂_eq]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc_ne) e₁).symm
  have hP₂_eq : P₂ = P₁ + d • e₃ := by simp [e₃, smul_smul, mul_inv_cancel₀ hd_ne]
  have hcs_sq : ((3 * c ^ 2 - 1) / (1 + 3 * c ^ 2)) ^ 2 +
      (-2 * √3 * c / (1 + 3 * c ^ 2)) ^ 2 = 1 := by
    have hD_ne : 1 + 3 * c ^ 2 ≠ 0 := by positivity
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); field_simp; rw [h3]; ring
  obtain ⟨θ₂, hcos₂, hsin₂⟩ := exists_cos_sin_eq hcs_sq
  let P := P₁ + (√3 * d * c / S) • e₁ + (2 * d) • e₃
  let r₁ := rotAboutAxis P₁ e₁ he₁ (Real.pi / 3); let r₂ := rotAboutAxis P₂ u₂ hu₂ θ₂
  obtain ⟨hr2_pt, hr1_pt⟩ := skew_points_on_rotated_lines he₁ he₃ he₁₂ he₁₃ he₂₃
    hcross12 hcross23 rfl hcS hS_ne hP₂_eq hu₂_eq hu₂ hcos₂ hsin₂
  refine ⟨P, r₁, rotAboutAxis_mem_lineRotationSubgroup hskew.1 hP₁ hu₁_mem he₁ _,
    r₂, rotAboutAxis_mem_lineRotationSubgroup hskew.2.1 hP₂ hu₂_mem hu₂ θ₂, ?_, ?_, ?_, ?_⟩
  · intro hPl₁
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir₁ ▸ l₁.vsub_mem_direction hPl₁ hP₁)
    have h1 : ⟪P - P₁, e₃⟫ = 2 * d := by
      rw [show P - P₁ = (√3 * d * c / S) • e₁ + (2 * d) • e₃ by simp [P]; abel, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, he₁₃, inner_self_eq_one he₃]; ring
    have h2 : ⟪P - P₁, e₃⟫ = 0 := by
      change t • u₁ = P - P₁ at ht
      rw [← ht, real_inner_smul_left, show u₁ = e₁ from rfl, he₁₃, mul_zero]
    linarith
  · exact ⟨(√3 * d * c / S) • e₁ +ᵥ P₁, l₁.vadd_mem_of_mem_direction
      (hdir₁ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₁)) hP₁, hr2_pt⟩
  · exact ⟨(√3 * d / S) • u₂ +ᵥ P₂, l₂.vadd_mem_of_mem_direction
      (hdir₂ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₂)) hP₂, hr1_pt⟩
  · exact skew_rotated_directions_ne he₁ he₃ he₁₂ he₁₃ he₂₃ hcross12 hcS hS_ne hu₂_eq hu₂
      hcos₂ hsin₂ hu₁_mem hdir₂
end SkewLinesIntersection

/-! ### 5. Generation of SO(P) from two intersecting lines -/

section IntersectingLines
private lemma rotAboutAxis_zero_frame₁
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0)
    (hc12 : e₁.cross e₂ = e₃) (hc31 : e₃.cross e₁ = e₂) (θ a b c : ℝ) :
    rotAboutAxis 0 e₁ h1 θ (a • e₁ + b • e₂ + c • e₃) =
      a • e₁ + (b * Real.cos θ - c * Real.sin θ) • e₂ +
        (b * Real.sin θ + c * Real.cos θ) • e₃ := by
  rw [rotAboutAxis_eq_rodriguesVec, sub_zero, zero_add]
  exact rodriguesVec_frame h1 h12 h13 hc12 hc31 θ a b c

private lemma rotAboutAxis_zero_frame₂
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (hc12 : e₁.cross e₂ = e₃) (hc23 : e₂.cross e₃ = e₁) (θ a b c : ℝ) :
    rotAboutAxis 0 e₂ h2 θ (a • e₁ + b • e₂ + c • e₃) =
      (a * Real.cos θ + c * Real.sin θ) • e₁ + b • e₂ +
        (-a * Real.sin θ + c * Real.cos θ) • e₃ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  rw [rotAboutAxis_eq_rodriguesVec, sub_zero, zero_add,
    show a • e₁ + b • e₂ + c • e₃ = b • e₂ + c • e₃ + a • e₁ by module,
    rodriguesVec_frame h2 h23 h21 hc23 (by rw [← hc12, EuclideanSpace.cross_anticomm])]
  module

private lemma exists_orthogonal_axis_in_closure
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hl₁ : IsLine3D l₁) (hl₂ : IsLine3D l₂)
    (h0₁ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ l₁) (h0₂ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ l₂)
    (hne : l₁ ≠ l₂) {u₁ : EuclideanSpace ℝ (Fin 3)} (hu₁_mem : u₁ ∈ l₁.direction)
    (hu₁ : ‖u₁‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∃ hv : ‖v‖ = 1, ⟪u₁, v⟫ = 0 ∧
      ∀ θ : ℝ, rotAboutAxis 0 v hv θ ∈
        Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪
          (lineRotationSubgroup l₂ : Set _)) := by
  let G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :=
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _))
  have hG_stab : G ≤ orientPresStabilizer 0 := (Subgroup.closure_le _).mpr (Set.union_subset
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem h0₁)
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem h0₂))
  have hl₁_le : lineRotationSubgroup l₁ ≤ G := fun _ h ↦
    Subgroup.subset_closure (Set.mem_union_left _ h)
  have hl₂_le : lineRotationSubgroup l₂ ≤ G := fun _ h ↦
    Subgroup.subset_closure (Set.mem_union_right _ h)
  obtain ⟨_, u₂, _, hu₂, hdir₂⟩ := hl₂.exists_point_unit_direction
  have hu₂_mem : u₂ ∈ l₂.direction := hdir₂ ▸ Submodule.mem_span_singleton_self u₂
  have hdir₁ : l₁.direction = ℝ ∙ u₁ := hl₁.direction_eq_span_singleton hu₁_mem (unit_ne_zero hu₁)
  have hinner_lt : ⟪u₁, u₂⟫ ^ 2 < 1 := by
    have hcs := abs_real_inner_le_norm u₁ u₂; rw [hu₁, hu₂, mul_one] at hcs
    have hle : ⟪u₁, u₂⟫ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcs]
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hcross0 : u₁.cross u₂ = 0 := norm_eq_zero.mp <| by
        have hsq : ‖u₁.cross u₂‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_cross, hu₁, hu₂, one_pow, one_mul, heq, sub_self]
        nlinarith [norm_nonneg (u₁.cross u₂)]
      have hnotli : ¬ LinearIndependent ℝ ![u₁, u₂] :=
        fun hli ↦ (EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hli) hcross0
      rw [LinearIndependent.pair_iff' (unit_ne_zero hu₁), not_forall_not] at hnotli
      obtain ⟨c, hc⟩ := hnotli
      have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hc; exact unit_ne_zero hu₂ hc.symm
      apply hne; apply AffineSubspace.ext_of_direction_eq _ ⟨0, h0₁, h0₂⟩
      rw [hdir₁, hdir₂, ← hc]; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc_ne) u₁).symm
    · exact hlt
  have horbit_rot : ∀ (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1),
      (∃ g ∈ G, g u₁ = w) → ∀ θ : ℝ, rotAboutAxis 0 w hw θ ∈ G := fun w hw ⟨g, hg, hgu⟩ θ ↦ by
    have hg0 : g 0 = 0 := (hG_stab hg).2
    let l' := l₁.map g.toRealAffineIsometryEquiv.toAffineMap
    have hw_mem : w ∈ l'.direction := by
      rw [AffineSubspace.map_direction, toAffineMap_linear_eq]
      exact ⟨u₁, hu₁_mem, by change eucRot g u₁ = w; rw [eucRot_apply, hg0, sub_zero, hgu]⟩
    exact lineRotationSubgroup_map_le hg hl₁_le (rotAboutAxis_mem_lineRotationSubgroup
      ((isLine3D_map_iff g l₁).mpr hl₁) ⟨0, h0₁, by simp [hg0]⟩ hw_mem hw θ)
  let r0 := rotAboutAxis 0 u₂ hu₂ (Real.pi / 2)
  have hr0_mem : r0 ∈ G := hl₂_le (rotAboutAxis_mem_lineRotationSubgroup hl₂ h0₂ hu₂_mem hu₂ _)
  let w₀ := r0 u₁; have hw₀_norm : ‖w₀‖ = 1 := unit_map_zero (hG_stab hr0_mem).2 hu₁
  have hw₀_inner : ⟪w₀, u₁⟫ = ⟪u₁, u₂⟫ ^ 2 := by
    have hcu : ⟪u₂.cross u₁, u₁⟫ = 0 := by
      rw [real_inner_comm]; exact EuclideanSpace.inner_cross_self u₂ u₁
    rw [show w₀ = ⟪u₁, u₂⟫ • u₂ + u₂.cross u₁ by
        simp [w₀, r0, rotAboutAxis_apply, Real.cos_pi_div_two, Real.sin_pi_div_two],
      inner_add_left, real_inner_smul_left, real_inner_comm u₂ u₁, hcu, add_zero, sq]
  have hpi_step : ∀ (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1),
      ⟪rotAboutAxis 0 w hw Real.pi u₁, u₁⟫ = 2 * ⟪w, u₁⟫ ^ 2 - 1 := fun w hw ↦ by
    rw [show rotAboutAxis 0 w hw Real.pi u₁ = (2 * ⟪u₁, w⟫) • w - u₁ by
        rw [rotAboutAxis_apply, zero_add, sub_zero, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
        module,
      inner_sub_left, real_inner_smul_left, real_inner_comm u₁ w,
      inner_self_eq_one hu₁, real_inner_comm w u₁]; ring
  have hhalf : ∃ v₀ : EuclideanSpace ℝ (Fin 3), ∃ _ : ‖v₀‖ = 1,
      (∃ g ∈ G, g u₁ = v₀) ∧ ⟪v₀, u₁⟫ ^ 2 ≤ 1 / 2 := by
    have hstep : ∀ n : ℕ, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ _ : ‖w‖ = 1,
        (∃ g ∈ G, g u₁ = w) ∧
          (⟪w, u₁⟫ ^ 2 ≤ 1 / 2 ∨ 2 ^ n * (1 - ⟪w₀, u₁⟫ ^ 2) ≤ 1 - ⟪w, u₁⟫ ^ 2) := fun n ↦ by
      induction n with
      | zero => exact ⟨w₀, hw₀_norm, ⟨r0, hr0_mem, rfl⟩, Or.inr (by simp)⟩
      | succ n ih =>
        obtain ⟨w, hw, hw_orb, hcase⟩ := ih; rcases hcase with hle | hgrow
        · exact ⟨w, hw, hw_orb, Or.inl hle⟩
        · by_cases hle : ⟪w, u₁⟫ ^ 2 ≤ 1 / 2
          · exact ⟨w, hw, hw_orb, Or.inl hle⟩
          · push Not at hle; let rpi := rotAboutAxis 0 w hw Real.pi
            have hrpi_mem : rpi ∈ G := horbit_rot w hw hw_orb Real.pi
            have hcs := abs_real_inner_le_norm w u₁; rw [hw, hu₁, mul_one] at hcs
            have h1w : 0 ≤ 1 - ⟪w, u₁⟫ ^ 2 := by nlinarith [abs_le.mp hcs]
            have hdouble : 2 * (1 - ⟪w, u₁⟫ ^ 2) ≤ 1 - ⟪rpi u₁, u₁⟫ ^ 2 := by
              rw [hpi_step w hw]; nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * ⟪w, u₁⟫ ^ 2 - 2) h1w]
            exact ⟨rpi u₁, unit_map_zero (hG_stab hrpi_mem).2 hu₁, ⟨rpi, hrpi_mem, rfl⟩,
              Or.inr (by rw [pow_succ']; linarith)⟩
    have hgap : 0 < 1 - ⟪w₀, u₁⟫ ^ 2 := by rw [hw₀_inner]; nlinarith [sq_nonneg ⟪u₁, u₂⟫, hinner_lt]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 - ⟪w₀, u₁⟫ ^ 2)⁻¹ + 1) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨w, hw, hw_orb, hcase⟩ := hstep n; rcases hcase with hle | hgrow
    · exact ⟨w, hw, hw_orb, hle⟩
    · exfalso
      have hgt1 : 1 < 2 ^ n * (1 - ⟪w₀, u₁⟫ ^ 2) := by
        have := mul_lt_mul_of_pos_right (by linarith : (1 - ⟪w₀, u₁⟫ ^ 2)⁻¹ < 2 ^ n) hgap
        rwa [inv_mul_cancel₀ hgap.ne'] at this
      linarith [sq_nonneg ⟪w, u₁⟫]
  obtain ⟨v₀, hv₀, hv₀_orb, _⟩ := hhalf
  let φ : ℝ → ℝ := fun θ ↦ ⟪rotAboutAxis 0 v₀ hv₀ θ u₁, u₁⟫
  have hφ_cont : Continuous φ :=
    ((continuous_eval_const u₁).comp (continuous_rotAboutAxis 0 v₀ hv₀)).inner continuous_const
  obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi)
    hφ_cont.continuousOn ⟨by change ⟪rotAboutAxis 0 v₀ hv₀ Real.pi u₁, u₁⟫ ≤ 0
                             rw [hpi_step]; linarith, by simp [φ, hu₁]⟩
  let rθ := rotAboutAxis 0 v₀ hv₀ θ₀
  have hrθ_mem : rθ ∈ G := horbit_rot v₀ hv₀ hv₀_orb θ₀
  have hv_norm : ‖rθ u₁‖ = 1 := unit_map_zero (hG_stab hrθ_mem).2 hu₁
  exact ⟨rθ u₁, hv_norm, by rw [real_inner_comm]; exact hθ₀,
    horbit_rot (rθ u₁) hv_norm ⟨rθ, hrθ_mem, rfl⟩⟩

private lemma three_rotations_align_frame
    {G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))}
    {e₁ e₂ e₃ w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁₃ : ⟪e₁, e₃⟫ = 0) (he₂₃ : ⟪e₂, e₃⟫ = 0)
    (hcross12 : e₁.cross e₂ = e₃) (hcross23 : e₂.cross e₃ = e₁) (hcross31 : e₃.cross e₁ = e₂)
    (hr1 : ∀ θ : ℝ, rotAboutAxis 0 e₁ he₁ θ ∈ G) (hr2 : ∀ θ : ℝ, rotAboutAxis 0 e₂ he₂ θ ∈ G)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (hw₁₂ : ⟪w₁, w₂⟫ = 0) :
    ∃ R ∈ G, R 0 = 0 ∧ R w₁ = e₁ ∧ R w₂ = e₂ := by
  let x₁ := ⟪e₁, w₁⟫; let y₁ := ⟪e₂, w₁⟫; let z₁ := ⟪e₃, w₁⟫
  have hw₁_decomp : w₁ = x₁ • e₁ + y₁ • e₂ + z₁ • e₃ :=
    frame_decomp he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ w₁
  have hθ₁ : ∃ θ₁ : ℝ, y₁ * Real.cos θ₁ - z₁ * Real.sin θ₁ = 0 := by
    by_cases hyz : y₁ = 0 ∧ z₁ = 0
    · exact ⟨0, by simp [hyz.1, hyz.2]⟩
    · have hpos : 0 < y₁ ^ 2 + z₁ ^ 2 := by
        rcases not_and_or.mp hyz with hy | hz
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
      let ρ := √(y₁ ^ 2 + z₁ ^ 2)
      have hcs : (z₁ / ρ) ^ 2 + (y₁ / ρ) ^ 2 = 1 := by
        have hne : ρ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp; linarith [Real.sq_sqrt hpos.le]
      obtain ⟨θ₁, hcos, hsin⟩ := exists_cos_sin_eq hcs; exact ⟨θ₁, by rw [hcos, hsin]; ring⟩
  obtain ⟨θ₁, hθ₁_eq⟩ := hθ₁; let r₁ := rotAboutAxis 0 e₁ he₁ θ₁
  have hr₁0 : r₁ 0 = 0 := rotAboutAxis_apply_self 0 e₁ he₁ θ₁
  let z₁' := y₁ * Real.sin θ₁ + z₁ * Real.cos θ₁
  have hw₁'_eq : r₁ w₁ = x₁ • e₁ + (0 : ℝ) • e₂ + z₁' • e₃ := by
    change rotAboutAxis 0 e₁ he₁ θ₁ w₁ = _
    rw [hw₁_decomp, rotAboutAxis_zero_frame₁ he₁ he₁₂ he₁₃ hcross12 hcross31, hθ₁_eq]
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have he31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₃
  have he32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂₃
  have hxz_sq : x₁ ^ 2 + z₁' ^ 2 = 1 := by
    have hp := frame_parseval he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ (r₁ w₁)
    rw [unit_map_zero hr₁0 hw₁, hw₁'_eq] at hp
    simp only [inner_add_right, real_inner_smul_right, inner_self_eq_one he₁,
      inner_self_eq_one he₂, inner_self_eq_one he₃, he₁₂, he₁₃, he₂₃, he21, he31, he32,
      mul_zero, mul_one, add_zero, zero_add] at hp; linarith [hp]
  obtain ⟨θ₂, hcos₂, hsin₂⟩ := exists_cos_sin_eq hxz_sq; let r₂ := rotAboutAxis 0 e₂ he₂ θ₂
  have hr₂0 : r₂ 0 = 0 := rotAboutAxis_apply_self 0 e₂ he₂ θ₂
  have hr₂w₁' : r₂ (r₁ w₁) = e₁ := by
    change rotAboutAxis 0 e₂ he₂ θ₂ (r₁ w₁) = e₁
    rw [hw₁'_eq, rotAboutAxis_zero_frame₂ he₂ he₁₂ he₂₃ hcross12 hcross23, hcos₂, hsin₂,
      show x₁ * x₁ + z₁' * z₁' = 1 by linarith [hxz_sq], show -x₁ * z₁' + z₁' * x₁ = 0 by ring]
    simp
  let w₂'' := r₂ (r₁ w₂)
  have hw₂''_norm : ‖w₂''‖ = 1 := unit_map_zero hr₂0 (unit_map_zero hr₁0 hw₂)
  have hw₂''_e1 : ⟪e₁, w₂''⟫ = 0 := by
    have hr210 : (r₂ * r₁) 0 = 0 := by change r₂ (r₁ 0) = 0; rw [hr₁0, hr₂0]
    rw [← hr₂w₁', show r₂ (r₁ w₁) = eucRot (r₂ * r₁) w₁ by
      change (r₂ * r₁) w₁ = _; rw [eucRot_apply, hr210, sub_zero],
      show w₂'' = eucRot (r₂ * r₁) w₂ by
      change (r₂ * r₁) w₂ = _; rw [eucRot_apply, hr210, sub_zero],
      (eucRot (r₂ * r₁)).inner_map_map, hw₁₂]
  let y₂ := ⟪e₂, w₂''⟫; let z₂ := ⟪e₃, w₂''⟫
  have hw₂''_decomp : w₂'' = (0 : ℝ) • e₁ + y₂ • e₂ + z₂ • e₃ := by
    have h := frame_decomp he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ w₂''; rw [hw₂''_e1] at h; exact h
  have hyz2_sq : y₂ ^ 2 + (-z₂) ^ 2 = 1 := by
    have h := frame_parseval he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ w₂''
    rw [hw₂''_e1, hw₂''_norm, one_pow, zero_pow two_ne_zero, zero_add] at h; linarith [h]
  obtain ⟨θ₃, hcos₃, hsin₃⟩ := exists_cos_sin_eq hyz2_sq; let r₃ := rotAboutAxis 0 e₁ he₁ θ₃
  have hr₃e1 : r₃ e₁ = e₁ := by
    change rotAboutAxis 0 e₁ he₁ θ₃ e₁ = e₁
    conv_lhs => arg 2; rw [show e₁ = (1 : ℝ) • e₁ + (0 : ℝ) • e₂ + (0 : ℝ) • e₃ by simp]
    rw [rotAboutAxis_zero_frame₁ he₁ he₁₂ he₁₃ hcross12 hcross31]; simp
  have hr₃w₂'' : r₃ w₂'' = e₂ := by
    change rotAboutAxis 0 e₁ he₁ θ₃ w₂'' = e₂
    rw [hw₂''_decomp, rotAboutAxis_zero_frame₁ he₁ he₁₂ he₁₃ hcross12 hcross31, hcos₃, hsin₃,
      show y₂ * y₂ - z₂ * -z₂ = 1 by linarith [hyz2_sq], show y₂ * -z₂ + z₂ * y₂ = 0 by ring]; simp
  refine ⟨r₃ * r₂ * r₁, G.mul_mem (G.mul_mem (hr1 θ₃) (hr2 θ₂)) (hr1 θ₁),
    by change r₃ (r₂ (r₁ 0)) = 0; rw [hr₁0, hr₂0, rotAboutAxis_apply_self],
    by change r₃ (r₂ (r₁ w₁)) = e₁; rw [hr₂w₁', hr₃e1], hr₃w₂''⟩

private lemma closure_lineRotationSubgroup_intersecting_zero
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hl₁ : IsLine3D l₁) (hl₂ : IsLine3D l₂)
    (h0₁ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ l₁) (h0₂ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ l₂)
    (hne : l₁ ≠ l₂) :
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _)) =
      orientPresStabilizer 0 := by
  let G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :=
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _))
  have hG_stab : G ≤ orientPresStabilizer 0 := (Subgroup.closure_le _).mpr (Set.union_subset
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem h0₁)
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem h0₂))
  refine le_antisymm hG_stab ?_
  obtain ⟨_, e₁, _, he₁, hdir₁⟩ := hl₁.exists_point_unit_direction
  have he₁_mem : e₁ ∈ l₁.direction := hdir₁ ▸ Submodule.mem_span_singleton_self e₁
  obtain ⟨e₂, he₂, he₁₂, hr2_mem⟩ :=
    exists_orthogonal_axis_in_closure hl₁ hl₂ h0₁ h0₂ hne he₁_mem he₁
  have hr1_mem : ∀ θ : ℝ, rotAboutAxis 0 e₁ he₁ θ ∈ G := fun θ ↦
    Subgroup.subset_closure (Set.mem_union_left _
      (rotAboutAxis_mem_lineRotationSubgroup hl₁ h0₁ he₁_mem he₁ θ))
  let e₃ := e₁.cross e₂; have he₃ : ‖e₃‖ = 1 := norm_cross_eq_one_of_orth he₁ he₂ he₁₂
  have he₁₃ : ⟪e₁, e₃⟫ = 0 := EuclideanSpace.inner_self_cross e₁ e₂
  have he₂₃ : ⟪e₂, e₃⟫ = 0 := EuclideanSpace.inner_cross_self e₁ e₂
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have he₃₁ : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₃
  have he₃₂ : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂₃
  have hcross23 : e₂.cross e₃ = e₁ := by
    rw [show e₃ = e₁.cross e₂ from rfl, EuclideanSpace.cross_cross_right,
      he₂₁, zero_smul, sub_zero, inner_self_eq_one he₂, one_smul]
  have hcross31 : e₃.cross e₁ = e₂ := by
    rw [show e₃ = e₁.cross e₂ from rfl, EuclideanSpace.cross_cross_left,
      inner_self_eq_one he₁, one_smul, he₂₁, zero_smul, sub_zero]
  intro T hT; have hT0 : T 0 = 0 := hT.2
  have hw₁₂ : ⟪T e₁, T e₂⟫ = 0 := by
    rw [show T e₁ = eucRot T e₁ by rw [eucRot_apply, hT0, sub_zero],
      show T e₂ = eucRot T e₂ by rw [eucRot_apply, hT0, sub_zero], (eucRot T).inner_map_map, he₁₂]
  obtain ⟨R, hR_mem, hR0, hRw1, hRw2⟩ := three_rotations_align_frame he₁ he₂ he₃ he₁₂ he₁₃ he₂₃
    rfl hcross23 hcross31 hr1_mem hr2_mem (unit_map_zero hT0 he₁) (unit_map_zero hT0 he₂) hw₁₂
  let S := R * T
  have hS0 : S 0 = 0 := by change R (T 0) = 0; rw [hT0, hR0]
  have hSe1 : eucRot S e₁ = e₁ := by rw [eucRot_apply, hS0, sub_zero]; exact hRw1
  have hSe2 : eucRot S e₂ = e₂ := by rw [eucRot_apply, hS0, sub_zero]; exact hRw2
  have hSe3_1 : ⟪e₁, eucRot S e₃⟫ = 0 := by rw [← hSe1, (eucRot S).inner_map_map, he₁₃]
  have hSe3_2 : ⟪e₂, eucRot S e₃⟫ = 0 := by rw [← hSe2, (eucRot S).inner_map_map, he₂₃]
  have hdet : LinearMap.det (eucRot S).toLinearMap = ⟪e₃, eucRot S e₃⟫ := by
    rw [det_eucRot_of_frame he₁ he₂ he₃ he₁₂ he₁₃ he₂₃, hSe1, hSe2, inner_self_eq_one he₁,
      inner_self_eq_one he₂, he₁₂, hSe3_1, hSe3_2, he₂₁, he₃₁, he₃₂]; ring
  have hSe3 : eucRot S e₃ = e₃ := by
    have h := frame_decomp he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ (eucRot S e₃)
    rw [hSe3_1, hSe3_2, ← hdet, isOrientationPreserving_iff.mp
      (isOrientationPreserving_mul (hG_stab hR_mem).1 hT.1)] at h
    simp only [zero_smul, zero_add, one_smul] at h; exact h
  have hS_rot : eucRot S = 1 := LinearIsometryEquiv.ext fun x ↦ by
    rw [frame_decomp he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ x]; simp [map_add, map_smul, hSe1, hSe2, hSe3]
  have hS_one : S = 1 := isometryEquiv_ext_eucRot_eucTrans
    (by rw [hS_rot, eucRot_one]) (by rw [eucTrans_def, hS0, eucTrans_one])
  rw [eq_inv_of_mul_eq_one_right hS_one]; exact G.inv_mem hR_mem

/-- **Step 2**: Rotations about two distinct intersecting lines through $P$ generate the full
orientation-preserving stabilizer $\mathrm{SO}(P)$. -/
theorem closure_lineRotationSubgroup_intersecting_eq_stabilizer
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hl₁ : IsLine3D l₁) (hl₂ : IsLine3D l₂)
    {P : EuclideanSpace ℝ (Fin 3)} (hP₁ : P ∈ l₁) (hP₂ : P ∈ l₂) (hne : l₁ ≠ l₂) :
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _)) =
      orientPresStabilizer P := by
  let t := IsometryEquiv.addRight (-P)
  let l₁₀ := l₁.map t.toRealAffineIsometryEquiv.toAffineMap
  let l₂₀ := l₂.map t.toRealAffineIsometryEquiv.toAffineMap
  have hne₀ : l₁₀ ≠ l₂₀ := fun heq ↦ hne <| by
    ext x; have hiff : t x ∈ l₁₀ ↔ t x ∈ l₂₀ := by rw [heq]
    simp only [l₁₀, l₂₀, AffineSubspace.mem_map] at hiff
    change (∃ y ∈ l₁, t y = t x) ↔ (∃ y ∈ l₂, t y = t x) at hiff
    simpa [t.injective.eq_iff, SetLike.mem_coe] using hiff
  have hzero := closure_lineRotationSubgroup_intersecting_zero
    ((isLine3D_map_iff t l₁).mpr hl₁) ((isLine3D_map_iff t l₂).mpr hl₂)
    ⟨P, hP₁, by simp [t]⟩ ⟨P, hP₂, by simp [t]⟩ hne₀
  let G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :=
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _))
  refine le_antisymm ((Subgroup.closure_le _).mpr (Set.union_subset
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem hP₁)
    (lineRotationSubgroup_le_orientPresStabilizer_of_mem hP₂))) ?_
  intro g hg
  have hg0 : t * g * t⁻¹ ∈ orientPresStabilizer 0 :=
    ⟨isOrientationPreserving_conj t hg.1, by
      change t (g (t.symm 0)) = 0; rw [show t.symm 0 = P by simp [t], hg.2]; simp [t]⟩
  rw [← hzero] at hg0
  have hconj : ∀ k ∈ Subgroup.closure ((lineRotationSubgroup l₁₀ : Set _) ∪
      (lineRotationSubgroup l₂₀ : Set _)), t⁻¹ * k * t ∈ G := fun k hk ↦ by
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx1 | hx2
      · have hx' := conj_mem_lineRotationSubgroup t⁻¹ hx1; rw [map_inv_map_self] at hx'
        exact Subgroup.subset_closure (Set.mem_union_left _ hx')
      · have hx' := conj_mem_lineRotationSubgroup t⁻¹ hx2; rw [map_inv_map_self] at hx'
        exact Subgroup.subset_closure (Set.mem_union_right _ hx')
    | one => simp [G]
    | mul x y _ _ h1 h2 =>
      rw [show t⁻¹ * (x * y) * t = (t⁻¹ * x * t) * (t⁻¹ * y * t) by group]; exact G.mul_mem h1 h2
    | inv x _ h1 => rw [show t⁻¹ * x⁻¹ * t = (t⁻¹ * x * t)⁻¹ by group]; exact G.inv_mem h1
  simpa [mul_assoc] using hconj (t * g * t⁻¹) hg0
end IntersectingLines

/-! ### 6. Skew-line transitivity and orbit dichotomy -/

section SkewTransitivity
private lemma rotAboutAxis_mul_rotAboutAxis_neg_eq_addRight
    (p₁ p₂ u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (α : ℝ) :
    rotAboutAxis p₁ u hu α * rotAboutAxis p₂ u hu (-α) =
      IsometryEquiv.addRight (rodriguesVec u α (p₂ - p₁) - (p₂ - p₁)) := by
  refine IsometryEquiv.ext fun x ↦ ?_
  change p₁ + rodriguesVec u α ((p₂ + rodriguesVec u (-α) (x - p₂)) - p₁) =
    x + (rodriguesVec u α (p₂ - p₁) - (p₂ - p₁))
  rw [show (p₂ + rodriguesVec u (-α) (x - p₂)) - p₁ =
    rodriguesVec u (-α) (x - p₂) + (p₂ - p₁) by abel,
    rodriguesVec_add, rodriguesVec_comp hu, add_neg_cancel, rodriguesVec_zero]; abel

private lemma norm_sq_rodriguesVec_sub_of_orth
    {u d₀ : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (horth : ⟪d₀, u⟫ = 0) (α : ℝ) :
    ‖rodriguesVec u α d₀ - d₀‖ ^ 2 = 2 * (1 - Real.cos α) * ‖d₀‖ ^ 2 := by
  have hco : ⟪d₀, u.cross d₀⟫ = 0 := EuclideanSpace.inner_cross_self u d₀
  have hco2 : ⟪u.cross d₀, d₀⟫ = 0 := by rw [real_inner_comm]; exact hco
  have hcn : ‖u.cross d₀‖ ^ 2 = ‖d₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross, hu, one_pow, one_mul, real_inner_comm d₀ u, horth]; ring
  rw [show rodriguesVec u α d₀ - d₀ = (Real.cos α - 1) • d₀ + Real.sin α • (u.cross d₀) by
      dsimp [rodriguesVec]; rw [horth, zero_smul, zero_add, sub_zero]; module,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hco, hco2]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcn]
  linear_combination ‖d₀‖ ^ 2 * Real.cos_sq_add_sin_sq α

private lemma pow_addRight_eq (n : ℕ) (hn : (0 : ℝ) < n) (v : EuclideanSpace ℝ (Fin 3)) :
    (IsometryEquiv.addRight ((n : ℝ)⁻¹ • v)) ^ n = IsometryEquiv.addRight v := by
  have h1 := map_pow (translationEquiv 3) (Multiplicative.ofAdd ((n : ℝ)⁻¹ • v)) n
  rw [← ofAdd_nsmul] at h1
  have hcoe := congrArg (fun x : translationSubgroup 3 ↦ x.val) h1
  rw [translationEquiv_apply_coe, Subgroup.coe_pow, translationEquiv_apply_coe] at hcoe
  simpa [show n • ((n : ℝ)⁻¹ • v) = v by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]] using hcoe.symm

/-- **Step 3**: The subgroup generated by rotations about two skew lines in $\mathbb{R}^3$ equals
the full orientation-preserving Euclidean isometry group $E^+(\mathbb{R}^3)$. -/
theorem closure_lineRotationSubgroup_skew_eq_orientPres
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hskew : AreSkewLines l₁ l₂) :
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _)) =
      orientPresSubgroup := by
  let G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :=
    Subgroup.closure ((lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _))
  refine le_antisymm ((Subgroup.closure_le _).mpr (Set.union_subset
    (lineRotationSubgroup_le_orientPresSubgroup l₁)
    (lineRotationSubgroup_le_orientPresSubgroup l₂))) ?_
  have hl₁_le : lineRotationSubgroup l₁ ≤ G := fun _ h ↦
    Subgroup.subset_closure (Set.mem_union_left _ h)
  have hl₂_le : lineRotationSubgroup l₂ ≤ G := fun _ h ↦
    Subgroup.subset_closure (Set.mem_union_right _ h)
  obtain ⟨P, r₁, hr₁, r₂, hr₂, hP_nmem, hP₁', hP₂', hdir_ne'⟩ :=
    exists_inter_rotated_lines_of_skew hskew
  let l₁' := l₁.map r₂.toRealAffineIsometryEquiv.toAffineMap
  let l₂' := l₂.map r₁.toRealAffineIsometryEquiv.toAffineMap
  have hl₁'_le := lineRotationSubgroup_map_le (hl₂_le hr₂) hl₁_le
  have hl₂'_le := lineRotationSubgroup_map_le (hl₁_le hr₁) hl₂_le
  have hl₁' : IsLine3D l₁' := (isLine3D_map_iff r₂ l₁).mpr hskew.1
  have hstab_le : orientPresStabilizer P ≤ G := by
    rw [← closure_lineRotationSubgroup_intersecting_eq_stabilizer hl₁'
      ((isLine3D_map_iff r₁ l₂).mpr hskew.2.1) hP₁' hP₂'
      (fun heq ↦ hdir_ne' (congrArg AffineSubspace.direction heq))]
    exact (Subgroup.closure_le G).mpr (Set.union_subset hl₁'_le hl₂'_le)
  obtain ⟨p₁, u, hp₁, hu, hdir₁⟩ := hskew.1.exists_point_unit_direction
  obtain ⟨_, u', _, hu', hdir'⟩ := hl₁'.exists_point_unit_direction
  obtain ⟨g₀, hg₀_stab, hg₀_rot⟩ := exists_orientPresStabilizer_eucRot_eq P u' u hu' hu
  let l₁'' := l₁'.map g₀.toRealAffineIsometryEquiv.toAffineMap
  have hP₁'' : P ∈ l₁'' := ⟨P, hP₁', by simp [hg₀_stab.2]⟩
  have hu_mem₁'' : u ∈ l₁''.direction := by
    rw [AffineSubspace.map_direction, toAffineMap_linear_eq]
    exact ⟨u', hdir' ▸ Submodule.mem_span_singleton_self u', hg₀_rot⟩
  let p₁' := ⟪P - p₁, u⟫ • u +ᵥ p₁
  have hp₁' : p₁' ∈ l₁ := l₁.vadd_mem_of_mem_direction
    (hdir₁ ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)) hp₁
  let d₀ := P - p₁'
  have hd₀_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr fun hd0 ↦ hP_nmem (sub_eq_zero.mp hd0 ▸ hp₁')
  have hd₀_orth : ⟪d₀, u⟫ = 0 := by
    rw [show d₀ = (P - p₁) - ⟪P - p₁, u⟫ • u by simp [d₀, p₁']; abel, inner_sub_left,
      real_inner_smul_left, inner_self_eq_one hu, mul_one, sub_self]
  let disp : ℝ → EuclideanSpace ℝ (Fin 3) := fun α ↦ rodriguesVec u α d₀ - d₀
  have hdisp_mem : ∀ α : ℝ, IsometryEquiv.addRight (disp α) ∈ G := fun α ↦ by
    rw [← rotAboutAxis_mul_rotAboutAxis_neg_eq_addRight p₁' P u hu α]
    exact G.mul_mem (hl₁_le (rotAboutAxis_mem_lineRotationSubgroup hskew.1 hp₁'
      (hdir₁ ▸ Submodule.mem_span_singleton_self u) hu α))
      (lineRotationSubgroup_map_le (hstab_le hg₀_stab) hl₁'_le
        (rotAboutAxis_mem_lineRotationSubgroup ((isLine3D_map_iff g₀ l₁').mpr hl₁')
          hP₁'' hu_mem₁'' hu (-α)))
  have hdisp_cont : Continuous (fun α : ℝ ↦ ‖disp α‖) := Continuous.norm <| by
    dsimp [disp, rodriguesVec]
    exact ((continuous_const.add (Real.continuous_cos.smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)).sub continuous_const
  have hdisp_zero : ‖disp 0‖ = 0 := by
    have hsq : ‖disp 0‖ ^ 2 = 0 := by rw [norm_sq_rodriguesVec_sub_of_orth hu hd₀_orth 0]; simp
    nlinarith [norm_nonneg (disp 0)]
  have hdisp_pi : ‖disp Real.pi‖ = 2 * ‖d₀‖ := by
    have hsq : ‖disp Real.pi‖ ^ 2 = (2 * ‖d₀‖) ^ 2 := by
      rw [norm_sq_rodriguesVec_sub_of_orth hu hd₀_orth Real.pi, Real.cos_pi]; ring
    nlinarith [norm_nonneg (disp Real.pi), hd₀_pos]
  have htrans_all : ∀ v : EuclideanSpace ℝ (Fin 3), IsometryEquiv.addRight v ∈ G := fun v ↦ by
    by_cases hv0 : v = 0
    · subst hv0; rw [show IsometryEquiv.addRight (0 : EuclideanSpace ℝ (Fin 3)) = 1 by ext x; simp]
      exact G.one_mem
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let n : ℕ := Nat.ceil (‖v‖ / (2 * ‖d₀‖)) + 1; have hn_pos : 0 < (n : ℝ) := by positivity
      have hn_ge : ‖v‖ / (2 * ‖d₀‖) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hstep_le : ‖v‖ / n ≤ 2 * ‖d₀‖ := (div_le_iff₀ hn_pos).mpr <| by
        calc ‖v‖ = (‖v‖ / (2 * ‖d₀‖)) * (2 * ‖d₀‖) := by field_simp
          _ ≤ (n : ℝ) * (2 * ‖d₀‖) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
          _ = 2 * ‖d₀‖ * n := by ring
      obtain ⟨α, _, hα_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi)
        hdisp_cont.continuousOn (by rw [hdisp_zero, hdisp_pi]; exact ⟨by positivity, hstep_le⟩)
      let w := disp α; have hw_norm : ‖w‖ = ‖v‖ / n := hα_eq
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have hpos : (0 : ℝ) < ‖v‖ / n := by positivity
        rw [← hw_norm, hw0, norm_zero] at hpos; linarith
      let uw := (‖w‖)⁻¹ • w; let uv := (‖v‖)⁻¹ • v
      have huw : ‖uw‖ = 1 := by simp [uw, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have huv : ‖uv‖ = 1 := by simp [uv, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      obtain ⟨g, hg_stab, hg_rot⟩ := exists_orientPresStabilizer_eucRot_eq P uw uv huw huv
      have hgw : eucRot g w = (n : ℝ)⁻¹ • v := by
        have h1 : eucRot g (‖w‖ • uw) = ‖w‖ • eucRot g uw := map_smul _ _ _
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hw_ne) w, hg_rot, hw_norm] at h1
        rw [h1]; simp only [uv, smul_smul]; congr 1; field_simp
      rw [← pow_addRight_eq n hn_pos v]
      exact G.pow_mem (by
        rw [← hgw, ← conj_addRight g w]
        exact G.mul_mem (G.mul_mem (hstab_le hg_stab) (hdisp_mem α))
          (G.inv_mem (hstab_le hg_stab))) n
  intro g hg; let t := IsometryEquiv.addRight (g P - P)
  have hh_stab : t⁻¹ * g ∈ orientPresStabilizer P :=
    ⟨isOrientationPreserving_mul
      (isOrientationPreserving_inv.mpr (isOrientationPreserving_addRight (g P - P))) hg,
      by change t.symm (g P) = P; simp [t]⟩
  rw [show g = t * (t⁻¹ * g) by simp]; exact G.mul_mem (htrans_all (g P - P)) (hstab_le hh_stab)

/-- If $l_1$ and $l_2$ are skew lines in $\mathbb{R}^3$ and $S \subseteq \mathbb{R}^3$ is invariant
under all rotations about $l_1$ and $l_2$, then $S = \varnothing$ or $S = \mathbb{R}^3$. -/
theorem eq_empty_or_univ_of_rotation_invariant_skew
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hskew : AreSkewLines l₁ l₂)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : ∀ g ∈ lineRotationSubgroup l₁, ∀ x ∈ S, g x ∈ S)
    (hS₂ : ∀ g ∈ lineRotationSubgroup l₂, ∀ x ∈ S, g x ∈ S) : S = ∅ ∨ S = Set.univ := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl rfl
  · right; refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    let t := IsometryEquiv.addRight (y - x₀)
    let K : Set (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :=
      (lineRotationSubgroup l₁ : Set _) ∪ (lineRotationSubgroup l₂ : Set _)
    have ht_mem : t ∈ Subgroup.closure K := by
      dsimp [K]; rw [closure_lineRotationSubgroup_skew_eq_orientPres hskew]
      exact isOrientationPreserving_addRight (y - x₀)
    have hinv : ∀ g ∈ Subgroup.closure K, ∀ x, x ∈ S ↔ g x ∈ S := fun g hg ↦ by
      induction hg using Subgroup.closure_induction with
      | mem k hk =>
        rcases hk with hk1 | hk2
        · exact fun x ↦ ⟨fun hx ↦ hS₁ k hk1 x hx, fun hkx ↦ by
            simpa using hS₁ k⁻¹ ((lineRotationSubgroup l₁).inv_mem hk1) (k x) hkx⟩
        · exact fun x ↦ ⟨fun hx ↦ hS₂ k hk2 x hx, fun hkx ↦ by
            simpa using hS₂ k⁻¹ ((lineRotationSubgroup l₂).inv_mem hk2) (k x) hkx⟩
      | one => intro x; rfl
      | mul _ _ _ _ h1 h2 => intro x; exact (h2 x).trans (h1 _)
      | inv a _ ha => intro x; simpa using (ha (a⁻¹ x)).symm
    simpa [t] using (hinv t ht_mem x₀).mp hx₀
end SkewTransitivity

/-! ### 7. Concrete positive and negative witnesses -/

section Witnesses
/-- The $x$-axis $\mathbb{R} e_0$ through the origin in $\mathbb{R}^3$. -/
noncomputable def xAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (ℝ ∙ WithLp.toLp 2 ![1, 0, 0])

/-- The $y$-axis $\mathbb{R} e_1$ through the origin in $\mathbb{R}^3$. -/
noncomputable def yAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (ℝ ∙ WithLp.toLp 2 ![0, 1, 0])

/-- The shifted $y$-axis $e_2 + \mathbb{R} e_1$ in the plane $z = 1$. -/
noncomputable def shiftedYAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, 0, 1]) (ℝ ∙ WithLp.toLp 2 ![0, 1, 0])

/-- Positive witness: `xAxis` and `shiftedYAxis` are skew lines in $\mathbb{R}^3$. -/
theorem areSkewLines_xAxis_shiftedYAxis : AreSkewLines xAxis shiftedYAxis := by
  have he0 : WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have he1 : WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  refine ⟨isLine3D_mk'_span_singleton 0 he0,
    isLine3D_mk'_span_singleton (WithLp.toLp 2 ![0, 0, 1]) he1, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2
    rw [SetLike.mem_coe, xAxis, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton] at hx1
    rw [SetLike.mem_coe, shiftedYAxis, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_singleton] at hx2
    obtain ⟨_, rfl⟩ := hx1; obtain ⟨_, hs⟩ := hx2
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
  · intro hdir
    have hmem : WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) ∈ shiftedYAxis.direction := by
      rw [← hdir, xAxis, AffineSubspace.direction_mk']; exact Submodule.mem_span_singleton_self _
    rw [shiftedYAxis, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hmem
    obtain ⟨_, hc⟩ := hmem; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc

/-- Negative witness: intersecting lines `xAxis` and `yAxis` are not skew. -/
theorem not_areSkewLines_xAxis_yAxis : ¬ AreSkewLines xAxis yAxis := fun hskew ↦
  Set.disjoint_left.mp hskew.2.2.1 (AffineSubspace.self_mem_mk' (0 : EuclideanSpace ℝ (Fin 3)) _)
    (AffineSubspace.self_mem_mk' (0 : EuclideanSpace ℝ (Fin 3)) _)

/-- Negative witness: reflection across the $yz$-plane is not orientation-preserving. -/
theorem not_isOrientationPreserving_xReflect :
    ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), ¬ IsOrientationPreserving g := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 1, x 2]
      invFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 1, x 2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg (WithLp.toLp 2 (![-x 0, x 1, x 2] : Fin 3 → ℝ)))
        (norm_nonneg x)).mp (by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]; simp [sq_abs]) }
  refine ⟨L.toIsometryEquiv, ?_⟩; rw [isOrientationPreserving_iff,
    show eucRot L.toIsometryEquiv = L from LinearIsometryEquiv.ext fun x ↦ by
      rw [eucRot_apply]; change L x - L 0 = L x; rw [map_zero, sub_zero]]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3, LinearMap.toMatrix b b L.toLinearMap i j = (L (b j)) i :=
    fun i j ↦ by rw [LinearMap.toMatrix_apply]; rfl
  simp only [hentry, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; norm_num [L]

/-- Joint positive and negative witness for `EuclideanGeometry.AreSkewLines`. -/
theorem exists_areSkewLines_and_not_areSkewLines :
    (∃ l₁ l₂, AreSkewLines l₁ l₂) ∧ (∃ l₁ l₂, ¬ AreSkewLines l₁ l₂) :=
  ⟨⟨xAxis, shiftedYAxis, areSkewLines_xAxis_shiftedYAxis⟩,
    ⟨xAxis, yAxis, not_areSkewLines_xAxis_yAxis⟩⟩
end Witnesses
end EuclideanGeometry
