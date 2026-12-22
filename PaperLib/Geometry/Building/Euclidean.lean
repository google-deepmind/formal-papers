/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.ReflectionGroup
public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.Metric.SpaceOfDirections

/-!
# Kleiner--Leeb Euclidean Buildings, Conical Buildings, and the Anisotropy Map

This module formalizes Kleiner--Leeb Euclidean buildings (`IsEuclideanBuilding`), the canonical
anisotropy map $\theta_\Sigma : \Sigma_p X \to \Delta_{\mathrm{mod}}$ (`anisotropyMap`) from the
space of directions at any point to the spherical model chamber, conical Euclidean buildings
(`IsConicalBuilding`) with their radial scaling and direction API, and concrete `[Nontrivial]`
positive and negative witnesses including flat Euclidean spaces $\mathbb{R}^{n+1}$ and a branching
metric $3$-pod tree.

## Main declarations

* **Kleiner--Leeb Euclidean Buildings**: `EuclideanGeometry.IsEuclideanBuilding`,
  `EuclideanGeometry.IsEuclideanBuilding.nonempty_atlas`,
  `EuclideanGeometry.IsEuclideanBuilding.exists_chart_mem_image_geodesicSegment`,
  `EuclideanGeometry.IsEuclideanBuilding.exists_chart_of_unitGeodesicGerm`.
* **Unit Directions & Linear-to-Affine Embedding**: `EuclideanGeometry.linearToIsometryEquiv`,
  `EuclideanGeometry.IsLinearReflectionGroup.isAffineReflectionGroup_map`,
  `EuclideanGeometry.unitSphereOfVec`, `EuclideanGeometry.euclideanDir`.
* **Canonical Anisotropy Map**: `EuclideanGeometry.anisotropyMap`,
  `EuclideanGeometry.anisotropyMap_comp_spaceOfDirectionsMap`,
  `EuclideanGeometry.dist_anisotropyMap_spaceOfDirectionsMap_le`,
  `EuclideanGeometry.dist_anisotropyMap_le_of_mem_range`.
* **Conical Euclidean Buildings**: `EuclideanGeometry.IsConicalBuilding`,
  `EuclideanGeometry.conicalToCone`, `EuclideanGeometry.conicalScale`,
  `EuclideanGeometry.conicalDir`, `EuclideanGeometry.conicalScale_chart`,
  `EuclideanGeometry.anisotropyMap_conicalDir_chart`,
  `EuclideanGeometry.dist_conicalDir_chart`, `EuclideanGeometry.isometry_conicalDir_sphere`.
* **Witnesses**: `EuclideanGeometry.isConicalBuilding_euclidean`,
  `EuclideanGeometry.TripodLink`, `EuclideanGeometry.tripodChart`,
  `EuclideanGeometry.tripodAtlas`, `EuclideanGeometry.instIsCATZeroSpaceTripod`,
  `EuclideanGeometry.isConicalBuilding_tripod`,
  `EuclideanGeometry.not_isEuclideanBuilding_rot120Group`,
  `EuclideanGeometry.not_isEuclideanBuilding_empty_atlas`,
  `EuclideanGeometry.not_isEuclideanBuilding_neg_chart`.
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Linear-to-Affine Embedding and Unit Directions in $\mathbb{R}^{n+1}$ -/

section LinearToAffine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical monoid homomorphism embedding linear isometry equivalences into affine isometry
equivalences fixing the origin. -/
def linearToIsometryEquiv : (V ≃ₗᵢ[ℝ] V) →* (V ≃ᵢ V) where
  toFun g := g.toIsometryEquiv
  map_one' := IsometryEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := IsometryEquiv.ext fun _ ↦ rfl

/-- Definitional formula for `linearToIsometryEquiv`. -/
lemma linearToIsometryEquiv_def (g : V ≃ₗᵢ[ℝ] V) :
    linearToIsometryEquiv g = g.toIsometryEquiv :=
  rfl

@[simp, grind =]
lemma linearToIsometryEquiv_apply (g : V ≃ₗᵢ[ℝ] V) (x : V) :
    linearToIsometryEquiv g x = g x :=
  rfl

/-- Applying `isometryLinearPart` after `linearToIsometryEquiv` recovers the original linear
isometry equivalence. -/
@[simp, grind =]
theorem isometryLinearPart_linearToIsometryEquiv (g : V ≃ₗᵢ[ℝ] V) :
    isometryLinearPart (linearToIsometryEquiv g) = g := by
  ext x
  rw [isometryLinearPart_apply, linearToIsometryEquiv_apply, linearToIsometryEquiv_apply,
    map_zero, sub_zero]

/-- The rotational image of `W.map linearToIsometryEquiv` equals `W`. -/
@[simp]
theorem map_linearToIsometryEquiv_isometryLinearPart (W : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    (W.map linearToIsometryEquiv).map isometryLinearPart = W := by
  ext g
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rwa [isometryLinearPart_linearToIsometryEquiv]
  · intro hg
    exact ⟨linearToIsometryEquiv g, ⟨g, hg, rfl⟩, isometryLinearPart_linearToIsometryEquiv g⟩

/-- A linear hyperplane reflection embedded into `V ≃ᵢ V` is the affine reflection through `0`. -/
theorem linearToIsometryEquiv_hyperplaneReflection (u : V) (hu : u ≠ 0) :
    linearToIsometryEquiv (hyperplaneReflection u hu) = affineReflection 0 u hu := by
  ext x
  simp [affineReflection_apply]

/-- The image of a linear reflection group under `linearToIsometryEquiv` is an affine reflection
group. -/
theorem IsLinearReflectionGroup.isAffineReflectionGroup_map {W : Subgroup (V ≃ₗᵢ[ℝ] V)}
    (hW : IsLinearReflectionGroup W) :
    IsAffineReflectionGroup (W.map linearToIsometryEquiv) := by
  rcases (isLinearReflectionGroup_iff W).mp hW with ⟨S, hS, hcl⟩
  refine (isAffineReflectionGroup_iff _).mpr ⟨linearToIsometryEquiv '' S, ?_, ?_⟩
  · rintro _ ⟨r, hrS, rfl⟩
    rcases hS r hrS with ⟨u, hu, rfl⟩
    exact ⟨0, u, hu, linearToIsometryEquiv_hyperplaneReflection u hu⟩
  · rw [← MonoidHom.map_closure, hcl]

end LinearToAffine

section UnitDirections

/-- Normalize a nonzero vector $z \in \mathbb{R}^{n+1}$ to a unit vector in
`SpaceForm.SphereSpace n 1`. -/
def unitSphereOfVec {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    SpaceForm.SphereSpace n 1 :=
  ⟨⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩⟩

/-- Definitional formula for `unitSphereOfVec`. -/
lemma unitSphereOfVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    unitSphereOfVec z hz =
      ⟨⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_val_unitSphereOfVec {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin (n + 1))) = ‖z‖⁻¹ • z :=
  rfl

/-- Positive scalar multiples of a nonzero vector define the same point in
`SpaceForm.SphereSpace n 1`. -/
@[simp]
theorem unitSphereOfVec_smul_pos {n : ℕ} {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz) :
    unitSphereOfVec (t • z) htz = unitSphereOfVec z hz := by
  refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
  simp only [coe_val_unitSphereOfVec, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev,
    smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Normalization of a nonzero vector is equivariant under linear isometries. -/
theorem unitSphereOfVec_linearIsometryEquiv {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (hgz : g z ≠ 0 := fun h ↦ hz (g.injective (h.trans (map_zero g).symm))) :
    unitSphereOfVec (g z) hgz = g • unitSphereOfVec z hz := by
  refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
  simp only [coe_val_unitSphereOfVec, coe_val_smul_sphereSpace, g.norm_map, map_smul]

/-- Recovering a unit vector from `unitSphereOfVec` when `‖z‖ = 1`. -/
@[simp]
theorem unitSphereOfVec_of_sphere {n : ℕ} (u : SpaceForm.SphereSpace n 1) :
    unitSphereOfVec (u.val : EuclideanSpace ℝ (Fin (n + 1))) u.val_ne_zero = u := by
  refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
  simp only [coe_val_unitSphereOfVec, u.norm_val, inv_one, one_smul]

/-- The direction in `Metric.SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) 0` determined by
a nonzero vector $z \in \mathbb{R}^{n+1}$. -/
def euclideanDir {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    Metric.SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) 0 :=
  (Metric.euclideanSpaceOfDirectionsEquiv n 0).symm (unitSphereOfVec z hz)

/-- Definitional formula for `euclideanDir`. -/
lemma euclideanDir_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    euclideanDir z hz =
      (Metric.euclideanSpaceOfDirectionsEquiv n 0).symm (unitSphereOfVec z hz) :=
  rfl

@[simp, grind =]
lemma euclideanSpaceOfDirectionsEquiv_euclideanDir {n : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0) :
    Metric.euclideanSpaceOfDirectionsEquiv n 0 (euclideanDir z hz) = unitSphereOfVec z hz := by
  rw [euclideanDir_def, IsometryEquiv.apply_symm_apply]

/-- Positive scalar multiples of a nonzero vector define the same direction at the origin. -/
@[simp]
theorem euclideanDir_smul_pos {n : ℕ} {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz) :
    euclideanDir (t • z) htz = euclideanDir z hz := by
  rw [euclideanDir_def, euclideanDir_def, unitSphereOfVec_smul_pos ht hz htz]

/-- Distance between two Euclidean directions equals the spherical distance between their unit
vectors. -/
theorem dist_euclideanDir {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    dist (euclideanDir z₁ hz₁) (euclideanDir z₂ hz₂) =
      dist (unitSphereOfVec z₁ hz₁) (unitSphereOfVec z₂ hz₂) := by
  rw [euclideanDir_def, euclideanDir_def, IsometryEquiv.dist_eq]

end UnitDirections

/-! ### Kleiner--Leeb Euclidean Buildings -/

section EuclideanBuilding

/-- A **Kleiner--Leeb Euclidean building** modeled on `(EuclideanSpace ℝ (Fin (n + 1)), W, Waff)`
is a $\mathrm{CAT}(0)$ metric space `X` equipped with a finite linear reflection group `W`, an
affine reflection group `Waff` whose rotational image equals `W`, and an atlas of isometric
apartment charts `ι : ℝ^{n+1} → X` such that every pair of points lies in some apartment (EB3)
and transition overlaps are induced by elements of `Waff` (EB4). -/
structure IsEuclideanBuilding {X : Type*} [MetricSpace X] {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (Waff : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1))))
    (atlas : Set (EuclideanSpace ℝ (Fin (n + 1)) → X)) : Prop where
  /-- The underlying metric space is $\mathrm{CAT}(0)$. -/
  catZero : TauCeti.IsCATZeroSpace X
  /-- The spherical Weyl group `W` is a linear hyperplane reflection group. -/
  isLinearReflectionGroup : IsLinearReflectionGroup W
  /-- The affine Weyl group `Waff` is an affine hyperplane reflection group. -/
  isAffineReflectionGroup : IsAffineReflectionGroup Waff
  /-- The rotational part of `Waff` equals `W`. -/
  linearPart_eq : Waff.map isometryLinearPart = W
  /-- The spherical Weyl group `W` is finite. -/
  finiteW : Finite W
  /-- Every apartment chart in `atlas` is an isometric embedding. -/
  chart_isometry : ∀ ι ∈ atlas, Isometry ι
  /-- Axiom (EB3): every pair of points in `X` lies in the image of a common apartment chart. -/
  pair_in_chart : ∀ x y : X, ∃ ι ∈ atlas, x ∈ Set.range ι ∧ y ∈ Set.range ι
  /-- Axiom (EB4): every overlap between two apartment charts is realized by an element of
  `Waff`. -/
  chart_compat : ∀ ι₁ ∈ atlas, ∀ ι₂ ∈ atlas, ∃ w ∈ Waff,
    ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ι₂ z ∈ Set.range ι₁ → ι₂ z = ι₁ (w z)

private lemma eqOn_of_isGeodesicSegment_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {γ₁ γ₂ : ℝ → X} {x y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  intro t ht
  have hle := hγ₂.dist_sq_le (γ₁ t) ht
  rw [dist_comm (γ₁ t) x, hγ₁.dist_source_apply ht, hγ₁.dist_apply_target ht] at hle
  have hzero :
      (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 -
        t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [hzero] at hle
  have hd : dist (γ₁ t) (γ₂ t) = 0 := by
    nlinarith [sq_nonneg (dist (γ₁ t) (γ₂ t)), dist_nonneg (x := γ₁ t) (y := γ₂ t)]
  exact dist_eq_zero.mp hd

namespace IsEuclideanBuilding

variable {X : Type*} [MetricSpace X] {n : ℕ}
  {W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
  {Waff : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)))}
  {atlas : Set (EuclideanSpace ℝ (Fin (n + 1)) → X)}

/-- Any nonempty Euclidean building has a nonempty atlas of apartment charts. -/
theorem nonempty_atlas [Nonempty X] (hB : IsEuclideanBuilding W Waff atlas) :
    atlas.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨ι, hι, -, -⟩ := hB.pair_in_chart x x
  exact ⟨ι, hι⟩

/-- Every minimizing geodesic segment in a Euclidean building is contained in the image of a single
apartment chart as an affine line segment. -/
theorem exists_chart_mem_image_geodesicSegment (hB : IsEuclideanBuilding W Waff atlas)
    {x y : X} {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    ∃ ι ∈ atlas, ∃ z₀ z₁ : EuclideanSpace ℝ (Fin (n + 1)),
      ι z₀ = x ∧ ι z₁ = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t = ι (AffineMap.lineMap z₀ z₁ t) := by
  let _ : TauCeti.IsCATZeroSpace X := hB.catZero
  obtain ⟨ι, hι, ⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩ := hB.pair_in_chart x y
  have hseg : TauCeti.IsGeodesicSegment (ι ∘ AffineMap.lineMap z₀ z₁) x y := by
    rw [← hz₀, ← hz₁]
    exact (TauCeti.isGeodesicSegment_lineMap z₀ z₁).comp_isometry (hB.chart_isometry ι hι)
  exact ⟨ι, hι, z₀, z₁, hz₀, hz₁, eqOn_of_isGeodesicSegment_isCATZeroSpace hγ hseg⟩

/-- Every unit-speed geodesic germ in a Euclidean building lies inside an apartment chart as a
unit-speed straight-line ray segment. -/
theorem exists_chart_of_unitGeodesicGerm (hB : IsEuclideanBuilding W Waff atlas) {p : X}
    (γ : UnitGeodesicGerm X p) :
    ∃ ι ∈ atlas, ∃ z₀ z₁ : EuclideanSpace ℝ (Fin (n + 1)),
      ι z₀ = p ∧ ι z₁ = γ γ.len ∧ z₁ ≠ z₀ ∧
        ∀ s ∈ Icc 0 γ.len,
          γ s = ι (z₀ + s • (‖z₁ - z₀‖⁻¹ • (z₁ - z₀))) := by
  obtain ⟨ι, hι, z₀, z₁, hz₀, hz₁, hline⟩ :=
    hB.exists_chart_mem_image_geodesicSegment γ.toIsGeodesicSegment
  have hne : z₁ ≠ z₀ := fun h ↦ γ.endpoint_ne (by rw [← hz₁, h, hz₀])
  have hnorm : ‖z₁ - z₀‖ = γ.len := by
    rw [← dist_eq_norm, dist_comm, ← (hB.chart_isometry ι hι).dist_eq, hz₀, hz₁,
      γ.dist_zero_endpoint]
  refine ⟨ι, hι, z₀, z₁, hz₀, hz₁, hne, fun s hs ↦ ?_⟩
  have ht : s / γ.len ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 γ.len_pos.le, (div_le_one γ.len_pos).2 hs.2⟩
  have h := hline (s / γ.len) ht
  rw [div_mul_cancel₀ _ γ.len_pos.ne', AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul,
    ← hnorm] at h
  rw [h]
  congr 1
  abel

end IsEuclideanBuilding

end EuclideanBuilding

/-! ### Canonical Anisotropy Map -/

section AnisotropyMap

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {n : ℕ}
  {W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
  {Waff : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)))}
  {atlas : Set (EuclideanSpace ℝ (Fin (n + 1)) → X)}

private lemma isometryLinearPart_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : V ≃ᵢ V) (x y : V) :
    isometryLinearPart w (x - y) = w x - w y := by
  rw [map_sub, isometryLinearPart_apply, isometryLinearPart_apply]
  abel

private lemma dist_neg_sphereSpace_self (u : SpaceForm.SphereSpace n 1) :
    dist (-u) u = Real.pi := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one,
    SpaceForm.SphereSpace.coe_val_neg, inner_neg_left, real_inner_self_eq_norm_sq, u.norm_val,
    one_pow, Real.arccos_neg_one]

private lemma germ_modelChamberProj_eq (hB : IsEuclideanBuilding W Waff atlas) {p : X}
    {γ₁ γ₂ : UnitGeodesicGerm X p} (hang : alexandrovAngle γ₁ γ₂ = 0)
    {ι₁ ι₂ : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι₁ : ι₁ ∈ atlas) (hι₂ : ι₂ ∈ atlas)
    {z₀ z₁ y₀ y₁ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₀ : ι₁ z₀ = p) (hz₁ : ι₁ z₁ = γ₁ γ₁.len) (hzne : z₁ ≠ z₀)
    (hy₀ : ι₂ y₀ = p) (hy₁ : ι₂ y₁ = γ₂ γ₂.len) (hyne : y₁ ≠ y₀) :
    modelChamberProj W (unitSphereOfVec (z₁ - z₀) (sub_ne_zero.mpr hzne)) =
      modelChamberProj W (unitSphereOfVec (y₁ - y₀) (sub_ne_zero.mpr hyne)) := by
  have hiso₁ := hB.chart_isometry ι₁ hι₁
  have hiso₂ := hB.chart_isometry ι₂ hι₂
  set u₁ : SpaceForm.SphereSpace n 1 := unitSphereOfVec (z₁ - z₀) (sub_ne_zero.mpr hzne)
  set u₂ : SpaceForm.SphereSpace n 1 := unitSphereOfVec (y₁ - y₀) (sub_ne_zero.mpr hyne)
  have hnorm₁ : ‖z₁ - z₀‖ = γ₁.len := by
    rw [← dist_eq_norm, dist_comm, ← hiso₁.dist_eq, hz₀, hz₁, γ₁.dist_zero_endpoint]
  have hnorm₂ : ‖y₁ - y₀‖ = γ₂.len := by
    rw [← dist_eq_norm, dist_comm, ← hiso₂.dist_eq, hy₀, hy₁, γ₂.dist_zero_endpoint]
  let σ₁ : UnitGeodesicGerm X p :=
    { toFun := fun t ↦ ι₁ (z₀ + t • (u₁.val : EuclideanSpace ℝ (Fin (n + 1))))
      len := γ₁.len
      len_pos := γ₁.len_pos
      map_zero := by simp [hz₀]
      isUnitSpeedOn := fun s _ t _ ↦ by
        rw [hiso₁.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          u₁.norm_val, mul_one, Real.norm_eq_abs] }
  let σ_opp : UnitGeodesicGerm X p :=
    { toFun := fun t ↦ ι₁ (z₀ + t • ((-u₁).val : EuclideanSpace ℝ (Fin (n + 1))))
      len := 1
      len_pos := zero_lt_one
      map_zero := by simp [hz₀]
      isUnitSpeedOn := fun s _ t _ ↦ by
        rw [hiso₁.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          (-u₁).norm_val, mul_one, Real.norm_eq_abs] }
  have hσ₁_end : σ₁ γ₁.len = γ₁ γ₁.len := by
    change ι₁ (z₀ + γ₁.len • (‖z₁ - z₀‖⁻¹ • (z₁ - z₀))) = γ₁ γ₁.len
    rw [hnorm₁, smul_smul, mul_inv_cancel₀ γ₁.len_pos.ne', one_smul, add_sub_cancel, hz₁]
  have hγ₁_eq_σ₁ : ∀ s ∈ Icc 0 γ₁.len, γ₁ s = σ₁ s := by
    have hseg₁ : TauCeti.IsGeodesicSegment (fun t ↦ σ₁ (t * γ₁.len)) p (γ₁ γ₁.len) := by
      have h := σ₁.toIsGeodesicSegment
      change TauCeti.IsGeodesicSegment (fun t ↦ σ₁ (t * γ₁.len)) p (σ₁ γ₁.len) at h
      rwa [hσ₁_end] at h
    have heq := eqOn_of_isGeodesicSegment_isCATZeroSpace γ₁.toIsGeodesicSegment hseg₁
    intro s hs
    have h := heq ⟨div_nonneg hs.1 γ₁.len_pos.le, (div_le_one γ₁.len_pos).2 hs.2⟩
    simpa only [div_mul_cancel₀ _ γ₁.len_pos.ne'] using h
  have hang_γ₁_σ₁ : alexandrovAngle γ₁ σ₁ = 0 := by
    refine alexandrovAngle_eq_of_tendsto ?_
    have hself : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (σ₁ 0) (σ₁ q.1) (σ₁ q.2))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa only [σ₁.alexandrovAngle_self] using σ₁.hasAlexandrovAngle_self.tendsto_alexandrovAngle
    refine hself.congr' ?_
    have hIoc : Ioc (0 : ℝ) γ₁.len ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT γ₁.len_pos) Ioo_subset_Ioc_self
    filter_upwards [Filter.prod_mem_prod hIoc (Filter.univ_mem : Set.univ ∈ 𝓝[>] (0 : ℝ))] with
      ⟨s, t⟩ ⟨hs, _⟩
    rw [γ₁.apply_zero, σ₁.apply_zero, hγ₁_eq_σ₁ s (Ioc_subset_Icc_self hs)]
  have hang_opp_σ₁ : alexandrovAngle σ_opp σ₁ = Real.pi := by
    have hcomp : alexandrovAngle σ_opp σ₁ =
        alexandrovAngle (Metric.euclideanRayGerm n z₀ (-u₁)) (Metric.euclideanRayGerm n z₀ u₁) := by
      have hsame : alexandrovAngle (σ_opp : ℝ → X) (σ₁ : ℝ → X) =
          alexandrovAngle (ι₁ ∘ Metric.euclideanRayGerm n z₀ (-u₁))
            (ι₁ ∘ Metric.euclideanRayGerm n z₀ u₁) := rfl
      rw [hsame, hiso₁.alexandrovAngle_comp_eq]
    rw [hcomp, ← Metric.SpaceOfDirections.dist_mk,
      ← (Metric.euclideanSpaceOfDirectionsEquiv n z₀).dist_eq,
      Metric.euclideanSpaceOfDirectionsEquiv_mk, Metric.euclideanSpaceOfDirectionsEquiv_mk,
      Metric.toSphereSpace_euclideanRayGerm, Metric.toSphereSpace_euclideanRayGerm,
      dist_neg_sphereSpace_self]
  have hang_opp_γ₂ : alexandrovAngle σ_opp γ₂ = Real.pi := by
    refine le_antisymm (σ_opp.alexandrovAngle_le_pi γ₂) ?_
    have htri1 := σ_opp.alexandrovAngle_triangle γ₁ σ₁
    have htri2 := σ_opp.alexandrovAngle_triangle γ₂ γ₁
    rw [UnitGeodesicGerm.alexandrovAngle_comm γ₂ γ₁, hang, add_zero] at htri2
    linarith [hang_opp_σ₁, hang_γ₁_σ₁]
  have hcomp_pi : comparisonAngle p (σ_opp 1) (γ₂ γ₂.len) = Real.pi := by
    refine le_antisymm (comparisonAngle_le_pi _ _ _) ?_
    rw [← hang_opp_γ₂]
    exact σ_opp.alexandrovAngle_le_comparisonAngle_endpoints γ₂
  have hdist_xy : dist (σ_opp 1) (γ₂ γ₂.len) = 1 + γ₂.len := by
    have h := (comparisonAngle_eq_pi_iff σ_opp.endpoint_ne γ₂.endpoint_ne).mp hcomp_pi
    rw [dist_comm (σ_opp 1) p, σ_opp.dist_zero_endpoint, γ₂.dist_zero_endpoint] at h
    exact h
  obtain ⟨ι₃, hι₃, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hB.pair_in_chart (σ_opp 1) (γ₂ γ₂.len)
  have hiso₃ := hB.chart_isometry ι₃ hι₃
  set L : ℝ := 1 + γ₂.len
  have hLpos : 0 < L := by linarith [γ₂.len_pos]
  set t₀ : ℝ := 1 / L
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hLpos).2 (by linarith [γ₂.len_pos])⟩
  set c : EuclideanSpace ℝ (Fin (n + 1)) := AffineMap.lineMap a b t₀
  have hc : ι₃ c = p := by
    have hseg₃ : TauCeti.IsGeodesicSegment (ι₃ ∘ AffineMap.lineMap a b) (σ_opp 1) (γ₂ γ₂.len) := by
      rw [← ha, ← hb]
      exact (TauCeti.isGeodesicSegment_lineMap a b).comp_isometry hiso₃
    have hle := hseg₃.dist_sq_le p ht₀
    change dist p (ι₃ c) ^ 2 ≤ _ at hle
    rw [σ_opp.dist_zero_endpoint, γ₂.dist_zero_endpoint, hdist_xy] at hle
    have hzero : (1 - t₀) * (1 : ℝ) ^ 2 + t₀ * γ₂.len ^ 2 - t₀ * (1 - t₀) * L ^ 2 = 0 := by
      dsimp only [t₀]
      field_simp [hLpos.ne']
      dsimp only [L]
      ring
    rw [hzero] at hle
    exact (dist_eq_zero.mp
      (by nlinarith [sq_nonneg (dist p (ι₃ c)), dist_nonneg (x := p) (y := ι₃ c)])).symm
  have hba_norm : ‖b - a‖ = L := by
    rw [← dist_eq_norm, dist_comm, ← hiso₃.dist_eq, ha, hb, hdist_xy]
  have hca_eq : c - a = L⁻¹ • (b - a) := by
    simp only [c, AffineMap.lineMap_apply_module', t₀, one_div]
    abel
  have hbc_eq : b - c = γ₂.len • (c - a) := by
    rw [hca_eq, smul_smul]
    simp only [c, AffineMap.lineMap_apply_module', t₀]
    have hcoeff : 1 - 1 / L = γ₂.len * L⁻¹ := by
      field_simp [hLpos.ne']
      dsimp only [L]
      ring
    rw [← hcoeff]
    module
  have hca_norm : ‖c - a‖ = 1 := by
    rw [hca_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), hba_norm,
      inv_mul_cancel₀ hLpos.ne']
  set v : SpaceForm.SphereSpace n 1 := ⟨⟨c - a, mem_sphere_zero_iff_norm.mpr hca_norm⟩⟩
  obtain ⟨w₁, hw₁Waff, hw₁⟩ := hB.chart_compat ι₁ hι₁ ι₃ hι₃
  obtain ⟨w₂, hw₂Waff, hw₂⟩ := hB.chart_compat ι₂ hι₂ ι₃ hι₃
  have hw₁_a : w₁ a = z₀ + (-u₁.val : EuclideanSpace ℝ (Fin (n + 1))) := by
    have hmem : ι₃ a ∈ Set.range ι₁ :=
      ⟨z₀ + (-u₁.val : EuclideanSpace ℝ (Fin (n + 1))), by
        rw [ha]; simp [σ_opp]⟩
    have heq := hw₁ a hmem
    rw [ha] at heq
    exact hiso₁.injective (heq.symm.trans (by simp [σ_opp]))
  have hw₁_c : w₁ c = z₀ := by
    have hmem : ι₃ c ∈ Set.range ι₁ := ⟨z₀, hz₀.trans hc.symm⟩
    exact hiso₁.injective ((hw₁ c hmem).symm.trans (hc.trans hz₀.symm))
  have hw₂_c : w₂ c = y₀ := by
    have hmem : ι₃ c ∈ Set.range ι₂ := ⟨y₀, hy₀.trans hc.symm⟩
    exact hiso₂.injective ((hw₂ c hmem).symm.trans (hc.trans hy₀.symm))
  have hw₂_b : w₂ b = y₁ := by
    have hmem : ι₃ b ∈ Set.range ι₂ := ⟨y₁, hy₁.trans hb.symm⟩
    exact hiso₂.injective ((hw₂ b hmem).symm.trans (hb.trans hy₁.symm))
  have hg₁_mem : isometryLinearPart w₁ ∈ W := by
    rw [← hB.linearPart_eq]
    exact ⟨w₁, hw₁Waff, rfl⟩
  have hg₂_mem : isometryLinearPart w₂ ∈ W := by
    rw [← hB.linearPart_eq]
    exact ⟨w₂, hw₂Waff, rfl⟩
  let g₁ : W := ⟨isometryLinearPart w₁, hg₁_mem⟩
  let g₂ : W := ⟨isometryLinearPart w₂, hg₂_mem⟩
  have hg₁_v : g₁ • v = u₁ := by
    refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
    simp only [coe_val_subgroup_smul_sphereSpace, g₁, v, isometryLinearPart_sub, hw₁_c, hw₁_a]
    abel
  have hg₂_v : g₂ • v = u₂ := by
    refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
    simp only [coe_val_subgroup_smul_sphereSpace, g₂, v]
    have hmul : γ₂.len • isometryLinearPart w₂ (c - a) = y₁ - y₀ := by
      rw [← map_smul, ← hbc_eq, isometryLinearPart_sub, hw₂_b, hw₂_c]
    have hsmul := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ γ₂.len⁻¹ • x) hmul
    rw [smul_smul, inv_mul_cancel₀ γ₂.len_pos.ne', one_smul] at hsmul
    rw [hsmul, show ((u₂.val : EuclideanSpace ℝ (Fin (n + 1)))) = ‖y₁ - y₀‖⁻¹ • (y₁ - y₀) from rfl,
      hnorm₂]
  rw [← hg₁_v, modelChamberProj_smul, ← hg₂_v, modelChamberProj_smul]

/-- The **canonical anisotropy map** $\theta_\Sigma : \Sigma_p X \to \Delta_{\mathrm{mod}}$ at a
point $p$ of a Kleiner--Leeb Euclidean building, sending a direction $[\gamma]$ to the $W$-orbit of
its unit tangent vector in any apartment chart containing $\gamma$. -/
def anisotropyMap (hB : IsEuclideanBuilding W Waff atlas) (p : X) :
    Metric.SpaceOfDirections X p → ModelChamber W :=
  Quotient.lift
    (fun γ : UnitGeodesicGerm X p ↦
      let h := hB.exists_chart_of_unitGeodesicGerm γ
      let z₀ := h.choose_spec.2.choose
      let z₁ := h.choose_spec.2.choose_spec.choose
      let hne := h.choose_spec.2.choose_spec.choose_spec.2.2.1
      modelChamberProj W (unitSphereOfVec (z₁ - z₀) (sub_ne_zero.mpr hne)))
    (fun γ₁ γ₂ hrel ↦ by
      have h₁ := hB.exists_chart_of_unitGeodesicGerm γ₁
      have h₂ := hB.exists_chart_of_unitGeodesicGerm γ₂
      exact germ_modelChamberProj_eq hB hrel h₁.choose_spec.1 h₂.choose_spec.1
        h₁.choose_spec.2.choose_spec.choose_spec.1
        h₁.choose_spec.2.choose_spec.choose_spec.2.1
        h₁.choose_spec.2.choose_spec.choose_spec.2.2.1
        h₂.choose_spec.2.choose_spec.choose_spec.1
        h₂.choose_spec.2.choose_spec.choose_spec.2.1
        h₂.choose_spec.2.choose_spec.choose_spec.2.2.1)

/-- Evaluation of `anisotropyMap` on any unit-speed geodesic germ lying in an apartment chart. -/
theorem anisotropyMap_mk_of_chart (hB : IsEuclideanBuilding W Waff atlas) {p : X}
    (γ : UnitGeodesicGerm X p) {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    {z₀ z₁ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : ι z₀ = p) (hz₁ : ι z₁ = γ γ.len)
    (hne : z₁ ≠ z₀) :
    anisotropyMap hB p (Metric.SpaceOfDirections.mk γ) =
      modelChamberProj W (unitSphereOfVec (z₁ - z₀) (sub_ne_zero.mpr hne)) := by
  have h := hB.exists_chart_of_unitGeodesicGerm γ
  exact germ_modelChamberProj_eq hB γ.alexandrovAngle_self h.choose_spec.1 hι
    h.choose_spec.2.choose_spec.choose_spec.1
    h.choose_spec.2.choose_spec.choose_spec.2.1
    h.choose_spec.2.choose_spec.choose_spec.2.2.1
    hz₀ hz₁ hne

/-- Compatibility of `anisotropyMap` with apartment chart differentials: pushing a unit vector
$u \in \mathbb{S}^n(1)$ forward along any apartment chart `ι ∈ atlas` at `z₀` and applying
`anisotropyMap` recovers `modelChamberProj W u`. -/
@[grind =]
theorem anisotropyMap_comp_spaceOfDirectionsMap (hB : IsEuclideanBuilding W Waff atlas)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    (z₀ : EuclideanSpace ℝ (Fin (n + 1))) (u : SpaceForm.SphereSpace n 1) :
    anisotropyMap hB (ι z₀)
      ((hB.chart_isometry ι hι).spaceOfDirectionsMap z₀
        ((Metric.euclideanSpaceOfDirectionsEquiv n z₀).symm u)) =
      modelChamberProj W u := by
  rw [Metric.euclideanSpaceOfDirectionsEquiv_symm_apply, Isometry.spaceOfDirectionsMap_mk]
  have hz₁ : ι (z₀ + (u.val : EuclideanSpace ℝ (Fin (n + 1)))) =
      ((Metric.euclideanRayGerm n z₀ u).compIsometry (hB.chart_isometry ι hι))
        ((Metric.euclideanRayGerm n z₀ u).compIsometry (hB.chart_isometry ι hι)).len := by
    simp
  have hne : z₀ + (u.val : EuclideanSpace ℝ (Fin (n + 1))) ≠ z₀ := by
    intro h
    exact u.val_ne_zero (add_eq_left.mp h)
  rw [anisotropyMap_mk_of_chart hB _ hι rfl hz₁ hne]
  congr 1
  refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
  simp only [coe_val_unitSphereOfVec, add_sub_cancel_left, u.norm_val, inv_one, one_smul]

/-- On the image of any apartment chart differential, `anisotropyMap` is $1$-Lipschitz. -/
theorem dist_anisotropyMap_spaceOfDirectionsMap_le [Finite W]
    (hB : IsEuclideanBuilding W Waff atlas)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    (z₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (ξ η : Metric.SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) z₀) :
    dist (anisotropyMap hB (ι z₀) ((hB.chart_isometry ι hι).spaceOfDirectionsMap z₀ ξ))
      (anisotropyMap hB (ι z₀) ((hB.chart_isometry ι hι).spaceOfDirectionsMap z₀ η)) ≤
      dist ξ η := by
  set u := Metric.euclideanSpaceOfDirectionsEquiv n z₀ ξ
  set v := Metric.euclideanSpaceOfDirectionsEquiv n z₀ η
  have hξ : (Metric.euclideanSpaceOfDirectionsEquiv n z₀).symm u = ξ :=
    (Metric.euclideanSpaceOfDirectionsEquiv n z₀).symm_apply_apply ξ
  have hη : (Metric.euclideanSpaceOfDirectionsEquiv n z₀).symm v = η :=
    (Metric.euclideanSpaceOfDirectionsEquiv n z₀).symm_apply_apply η
  rw [← hξ, ← hη, anisotropyMap_comp_spaceOfDirectionsMap hB hι,
    anisotropyMap_comp_spaceOfDirectionsMap hB hι, IsometryEquiv.dist_eq]
  exact dist_modelChamberProj_le W u v

/-- Any two directions at $p = \iota(z_0)$ lying in the image of a common apartment chart
differential satisfy `dist (anisotropyMap hB p u) (anisotropyMap hB p v) ≤ dist u v`. -/
theorem dist_anisotropyMap_le_of_mem_range [Finite W]
    (hB : IsEuclideanBuilding W Waff atlas)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    (z₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {u v : Metric.SpaceOfDirections X (ι z₀)}
    (hu : u ∈ Set.range ((hB.chart_isometry ι hι).spaceOfDirectionsMap z₀))
    (hv : v ∈ Set.range ((hB.chart_isometry ι hι).spaceOfDirectionsMap z₀)) :
    dist (anisotropyMap hB (ι z₀) u) (anisotropyMap hB (ι z₀) v) ≤ dist u v := by
  rcases hu with ⟨ξ, rfl⟩
  rcases hv with ⟨η, rfl⟩
  rw [((hB.chart_isometry ι hι).isometry_spaceOfDirectionsMap z₀).dist_eq]
  exact dist_anisotropyMap_spaceOfDirectionsMap_le hB hι z₀ ξ η

end AnisotropyMap

/-! ### Conical Euclidean Buildings -/

section ConicalBuilding

/-- A **conical Euclidean building** with cone vertex `conePt : X` and finite linear reflection
group `W` is a Kleiner--Leeb Euclidean building with affine Weyl group
`W.map linearToIsometryEquiv` whose apartment charts all map `0` to `conePt`, equipped with a
canonical isometric identification `X ≃ᵢ Metric.MetricCone (SpaceOfDirections X conePt)` matching
chart rays with chart differentials at `0`. -/
structure IsConicalBuilding {X : Type*} [MetricSpace X] {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (atlas : Set (EuclideanSpace ℝ (Fin (n + 1)) → X)) (conePt : X) : Prop where
  /-- The underlying Kleiner--Leeb Euclidean building with origin-fixing affine Weyl group. -/
  toIsEuclideanBuilding : IsEuclideanBuilding W (W.map linearToIsometryEquiv) atlas
  /-- Every apartment chart sends the origin to the cone vertex `conePt`. -/
  chart_zero : ∀ ι ∈ atlas, ι 0 = conePt
  /-- Existence of the isometric cone identification compatible with every apartment chart. -/
  exists_coneEquiv :
    let _ : TauCeti.IsCATZeroSpace X := toIsEuclideanBuilding.catZero
    ∃ e : X ≃ᵢ Metric.MetricCone (Metric.SpaceOfDirections X conePt),
      e conePt = Metric.MetricCone.vertex ∧
      ∀ ι (hι : ι ∈ atlas) (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ≠ 0),
        e (ι z) = Metric.MetricCone.ray
          ((chart_zero ι hι) ▸
            (toIsEuclideanBuilding.chart_isometry ι hι).spaceOfDirectionsMap 0 (euclideanDir z hz))
          ‖z‖ (norm_pos_iff.mpr hz)

variable {X : Type*} [MetricSpace X] {n : ℕ}
  {W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
  {atlas : Set (EuclideanSpace ℝ (Fin (n + 1)) → X)} {conePt : X}

/-- The canonical isometric equivalence `X ≃ᵢ Metric.MetricCone (SpaceOfDirections X conePt)`
of a conical Euclidean building. -/
def conicalToCone [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt) :
    X ≃ᵢ Metric.MetricCone (Metric.SpaceOfDirections X conePt) :=
  Classical.choose hC.exists_coneEquiv

/-- `conicalToCone` sends the cone vertex `conePt` to `Metric.MetricCone.vertex`. -/
@[simp, grind =]
theorem conicalToCone_conePt [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt) :
    conicalToCone hC conePt = Metric.MetricCone.vertex :=
  (Classical.choose_spec hC.exists_coneEquiv).1

/-- Action of `conicalToCone` on a nonzero chart image `ι z`. -/
theorem conicalToCone_chart [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    conicalToCone hC (ι z) = Metric.MetricCone.ray
      ((hC.chart_zero ι hι) ▸
        (hC.toIsEuclideanBuilding.chart_isometry ι hι).spaceOfDirectionsMap 0 (euclideanDir z hz))
      ‖z‖ (norm_pos_iff.mpr hz) :=
  (Classical.choose_spec hC.exists_coneEquiv).2 ι hι z hz

/-- Radial scaling $x \mapsto t \cdot x$ on a conical Euclidean building, transported from
`Metric.coneScale` along `conicalToCone`. -/
def conicalScale (hC : IsConicalBuilding W atlas conePt) (t : ℝ) (x : X) : X :=
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  (conicalToCone hC).symm (Metric.coneScale t (conicalToCone hC x))

/-- Definitional formula for `conicalScale`. -/
lemma conicalScale_def [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt)
    (t : ℝ) (x : X) :
    conicalScale hC t x = (conicalToCone hC).symm (Metric.coneScale t (conicalToCone hC x)) :=
  rfl

/-- Scaling by $0$ collapses every point of a conical building to `conePt`. -/
@[simp, grind =]
theorem conicalScale_zero (hC : IsConicalBuilding W atlas conePt) (x : X) :
    conicalScale hC 0 x = conePt := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rw [conicalScale_def, Metric.coneScale_zero, ← conicalToCone_conePt hC,
    IsometryEquiv.symm_apply_apply]

/-- Radial scaling fixes the cone vertex `conePt`. -/
@[simp, grind =]
theorem conicalScale_conePt (hC : IsConicalBuilding W atlas conePt) (t : ℝ) :
    conicalScale hC t conePt = conePt := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rw [conicalScale_def, conicalToCone_conePt, Metric.coneScale_vertex, ← conicalToCone_conePt hC,
    IsometryEquiv.symm_apply_apply]

/-- Radial scaling by $1$ is the identity map. -/
@[simp, grind =]
theorem conicalScale_one (hC : IsConicalBuilding W atlas conePt) (x : X) :
    conicalScale hC 1 x = x := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rw [conicalScale_def, Metric.coneScale_one, IsometryEquiv.symm_apply_apply]

/-- Multiplicative composition law for nonnegative radial scalings on a conical building. -/
theorem conicalScale_mul (hC : IsConicalBuilding W atlas conePt) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (x : X) :
    conicalScale hC s (conicalScale hC t x) = conicalScale hC (s * t) x := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rw [conicalScale_def, conicalScale_def, conicalScale_def, IsometryEquiv.apply_symm_apply,
    Metric.coneScale_mul hs ht]

/-- Nonnegative radial scaling `conicalScale hC t` multiplies all pairwise distances by `t`. -/
theorem dist_conicalScale (hC : IsConicalBuilding W atlas conePt) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dist (conicalScale hC t x) (conicalScale hC t y) = t * dist x y := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rw [conicalScale_def, conicalScale_def, IsometryEquiv.dist_eq, Metric.dist_coneScale ht,
    IsometryEquiv.dist_eq]

/-- Distance from `conePt` scales linearly under nonnegative `conicalScale`. -/
theorem dist_conePt_conicalScale (hC : IsConicalBuilding W atlas conePt) {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    dist conePt (conicalScale hC t x) = t * dist conePt x := by
  simpa only [conicalScale_conePt] using dist_conicalScale hC ht conePt x

/-- On every apartment chart `ι ∈ atlas`, nonnegative radial scaling agrees with Euclidean scalar
multiplication: `conicalScale hC t (ι z) = ι (t • z)` for all `0 ≤ t`. -/
theorem conicalScale_chart (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    (z : EuclideanSpace ℝ (Fin (n + 1))) {t : ℝ} (ht : 0 ≤ t) :
    conicalScale hC t (ι z) = ι (t • z) := by
  let _ : TauCeti.IsCATZeroSpace X := hC.toIsEuclideanBuilding.catZero
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [conicalScale_zero, zero_smul, hC.chart_zero ι hι]
  by_cases hz : z = 0
  · subst hz
    rw [smul_zero, hC.chart_zero ι hι, conicalScale_conePt]
  have htz : t • z ≠ 0 := smul_ne_zero ht_pos.ne' hz
  rw [conicalScale_def, IsometryEquiv.symm_apply_eq, conicalToCone_chart hC hι hz,
    Metric.coneScale_ray ht_pos, conicalToCone_chart hC hι htz]
  simp only [norm_smul, Real.norm_of_nonneg ht_pos.le, euclideanDir_smul_pos ht_pos hz htz]

/-- The radial direction in `Metric.SpaceOfDirections X conePt` of any point `x ≠ conePt` in a
conical Euclidean building. -/
def conicalDir [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt) (x : X)
    (hx : x ≠ conePt) : Metric.SpaceOfDirections X conePt :=
  match h : conicalToCone hC x with
  | .vertex => absurd ((conicalToCone hC).injective (h.trans (conicalToCone_conePt hC).symm)) hx
  | .ray d _ _ => d

/-- Characterization of `conicalToCone hC x` for `x ≠ conePt` in terms of `conicalDir hC x hx`
and `dist conePt x`. -/
theorem conicalToCone_eq_ray [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt)
    {x : X} (hx : x ≠ conePt) :
    conicalToCone hC x =
      Metric.MetricCone.ray (conicalDir hC x hx) (dist conePt x) (dist_pos.mpr hx.symm) := by
  unfold conicalDir
  split
  next h =>
    exact absurd ((conicalToCone hC).injective (h.trans (conicalToCone_conePt hC).symm)) hx
  next d r hr h =>
    have hdist : dist conePt x = r := by
      rw [← (conicalToCone hC).dist_eq, conicalToCone_conePt, h, Metric.MetricCone.dist_vertex_ray]
    subst hdist
    exact h

/-- `conicalDir` of a nonzero chart point `ι z` equals the chart differential applied to
`euclideanDir z hz`. -/
theorem conicalDir_chart [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (hiz : ι z ≠ conePt := fun h ↦
      hz ((hC.toIsEuclideanBuilding.chart_isometry ι hι).injective
        (h.trans (hC.chart_zero ι hι).symm))) :
    conicalDir hC (ι z) hiz =
      (hC.chart_zero ι hι) ▸
        (hC.toIsEuclideanBuilding.chart_isometry ι hι).spaceOfDirectionsMap 0
          (euclideanDir z hz) := by
  have h1 := conicalToCone_eq_ray hC hiz
  have h2 := conicalToCone_chart hC hι hz
  exact ((Metric.MetricCone.ray_inj).mp (h1.symm.trans h2)).1

/-- Positive radial scaling preserves `conicalDir`. -/
theorem conicalDir_conicalScale [TauCeti.IsCATZeroSpace X] (hC : IsConicalBuilding W atlas conePt)
    {t : ℝ} (ht : 0 < t) {x : X} (hx : x ≠ conePt)
    (htx : conicalScale hC t x ≠ conePt := fun h ↦ by
      have hd : dist conePt (conicalScale hC t x) = 0 := by rw [h, dist_self]
      rw [dist_conePt_conicalScale hC ht.le] at hd
      exact hx ((dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ht.ne')).symm)) :
    conicalDir hC (conicalScale hC t x) htx = conicalDir hC x hx := by
  have h1 := conicalToCone_eq_ray hC htx
  have h2 : conicalToCone hC (conicalScale hC t x) =
      Metric.MetricCone.ray (conicalDir hC x hx) (t * dist conePt x)
        (mul_pos ht (dist_pos.mpr hx.symm)) := by
    rw [conicalScale_def, IsometryEquiv.apply_symm_apply, conicalToCone_eq_ray hC hx,
      Metric.coneScale_ray ht]
  exact ((Metric.MetricCone.ray_inj).mp (h1.symm.trans h2)).1

private lemma anisotropyMap_cast [TauCeti.IsCATZeroSpace X]
    {Waff : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : IsEuclideanBuilding W Waff atlas) {p q : X} (hpq : p = q)
    (u : Metric.SpaceOfDirections X p) :
    anisotropyMap hB q (hpq ▸ u) = anisotropyMap hB p u := by
  cases hpq
  rfl

private lemma dist_cast_spaceOfDirections [TauCeti.IsCATZeroSpace X] {p q : X} (hpq : p = q)
    (u v : Metric.SpaceOfDirections X p) :
    dist (hpq ▸ u : Metric.SpaceOfDirections X q) (hpq ▸ v) = dist u v := by
  cases hpq
  rfl

/-- Applying `anisotropyMap` to the radial direction of a nonzero chart point `ι z` yields
`modelChamberProj W (unitSphereOfVec z hz)`. -/
@[simp]
theorem anisotropyMap_conicalDir_chart [TauCeti.IsCATZeroSpace X]
    (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0)
    (hiz : ι z ≠ conePt := fun h ↦
      hz ((hC.toIsEuclideanBuilding.chart_isometry ι hι).injective
        (h.trans (hC.chart_zero ι hι).symm))) :
    anisotropyMap hC.toIsEuclideanBuilding conePt (conicalDir hC (ι z) hiz) =
      modelChamberProj W (unitSphereOfVec z hz) := by
  rw [conicalDir_chart hC hι hz hiz,
    anisotropyMap_cast hC.toIsEuclideanBuilding (hC.chart_zero ι hι),
    euclideanDir_def, anisotropyMap_comp_spaceOfDirectionsMap hC.toIsEuclideanBuilding hι]

/-- Distance between radial directions of nonzero points in a common chart equals the spherical
distance between their normalized unit vectors. -/
theorem dist_conicalDir_chart [TauCeti.IsCATZeroSpace X]
    (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas)
    {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (h₁ : ι z₁ ≠ conePt := fun h ↦
      hz₁ ((hC.toIsEuclideanBuilding.chart_isometry ι hι).injective
        (h.trans (hC.chart_zero ι hι).symm)))
    (h₂ : ι z₂ ≠ conePt := fun h ↦
      hz₂ ((hC.toIsEuclideanBuilding.chart_isometry ι hι).injective
        (h.trans (hC.chart_zero ι hι).symm))) :
    dist (conicalDir hC (ι z₁) h₁) (conicalDir hC (ι z₂) h₂) =
      dist (unitSphereOfVec z₁ hz₁) (unitSphereOfVec z₂ hz₂) := by
  rw [conicalDir_chart hC hι hz₁ h₁, conicalDir_chart hC hι hz₂ h₂,
    dist_cast_spaceOfDirections (hC.chart_zero ι hι),
    ((hC.toIsEuclideanBuilding.chart_isometry ι hι).isometry_spaceOfDirectionsMap 0).dist_eq,
    dist_euclideanDir]

/-- For every chart `ι ∈ atlas` and radius `r > 0`, the map sending `u : SpaceForm.SphereSpace n 1`
to `conicalDir hC (ι (r • u)) _` is an isometry into `Metric.SpaceOfDirections X conePt`. -/
theorem isometry_conicalDir_sphere [TauCeti.IsCATZeroSpace X]
    (hC : IsConicalBuilding W atlas conePt)
    {ι : EuclideanSpace ℝ (Fin (n + 1)) → X} (hι : ι ∈ atlas) {r : ℝ} (hr : 0 < r) :
    Isometry (fun u : SpaceForm.SphereSpace n 1 ↦
      conicalDir hC (ι (r • (u.val : EuclideanSpace ℝ (Fin (n + 1)))))
        (fun h ↦ smul_ne_zero hr.ne' u.val_ne_zero
          ((hC.toIsEuclideanBuilding.chart_isometry ι hι).injective
            (h.trans (hC.chart_zero ι hι).symm)))) := by
  refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
  rw [dist_conicalDir_chart hC hι (smul_ne_zero hr.ne' u₁.val_ne_zero)
    (smul_ne_zero hr.ne' u₂.val_ne_zero),
    unitSphereOfVec_smul_pos hr u₁.val_ne_zero, unitSphereOfVec_smul_pos hr u₂.val_ne_zero,
    unitSphereOfVec_of_sphere, unitSphereOfVec_of_sphere]

end ConicalBuilding

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private def euclideanConeEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ
      Metric.MetricCone (Metric.SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) 0) where
  toFun z :=
    if hz : z = 0 then .vertex
    else .ray (euclideanDir z hz) ‖z‖ (norm_pos_iff.mpr hz)
  invFun
    | .vertex => 0
    | .ray d r _ => r • ((Metric.euclideanSpaceOfDirectionsEquiv n 0 d).val :
        EuclideanSpace ℝ (Fin (n + 1)))
  left_inv z := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [dite_eq_right hz, euclideanSpaceOfDirectionsEquiv_euclideanDir,
        coe_val_unitSphereOfVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  right_inv x := by
    cases x with
    | vertex => simp
    | ray d r hr =>
      dsimp only
      set u := Metric.euclideanSpaceOfDirectionsEquiv n 0 d
      have hne : r • (u.val : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
        smul_ne_zero hr.ne' u.val_ne_zero
      rw [dite_eq_right hne, Metric.MetricCone.ray_inj]
      refine ⟨?_, by rw [norm_smul, Real.norm_of_nonneg hr.le, u.norm_val, mul_one]⟩
      rw [euclideanDir_smul_pos hr u.val_ne_zero hne, euclideanDir_def,
        unitSphereOfVec_of_sphere, IsometryEquiv.symm_apply_apply]
  isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    by_cases h₁ : z₁ = 0
    · subst h₁
      by_cases h₂ : z₂ = 0
      · subst h₂; simp
      · simp [dite_eq_right h₂]
    · by_cases h₂ : z₂ = 0
      · subst h₂; simp [dite_eq_right h₁]
      · simp only [dite_eq_right h₁, dite_eq_right h₂, Metric.MetricCone.dist_ray_ray]
        have hang : Metric.coneAngle (euclideanDir z₁ h₁) (euclideanDir z₂ h₂) =
            dist (unitSphereOfVec z₁ h₁) (unitSphereOfVec z₂ h₂) := by
          rw [Metric.coneAngle_def,
            min_eq_left (Metric.SpaceOfDirections.dist_le_pi _ _), dist_euclideanDir]
        have hcos : Real.cos (dist (unitSphereOfVec z₁ h₁) (unitSphereOfVec z₂ h₂)) =
            ⟪((unitSphereOfVec z₁ h₁).val : EuclideanSpace ℝ (Fin (n + 1))),
              ((unitSphereOfVec z₂ h₂).val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
          simpa only [Real.sqrt_one, one_mul] using
            SpaceForm.SphereSpace.cos_sqrt_mul_dist one_pos
              (unitSphereOfVec z₁ h₁) (unitSphereOfVec z₂ h₂)
        have hinner : ‖z₁‖ * ‖z₂‖ * Real.cos (Metric.coneAngle (euclideanDir z₁ h₁)
            (euclideanDir z₂ h₂)) = ⟪z₁, z₂⟫ := by
          rw [hang, hcos, coe_val_unitSphereOfVec, coe_val_unitSphereOfVec,
            real_inner_smul_left, real_inner_smul_right]
          have hn₁ : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr h₁
          have hn₂ : ‖z₂‖ ≠ 0 := norm_ne_zero_iff.mpr h₂
          field_simp [hn₁, hn₂]
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), norm_sub_sq_real]
        congr 1
        linarith

/-- **Flat Euclidean space witness**: for every $n \in \mathbb{N}$, `EuclideanSpace ℝ (Fin (n + 1))`
with trivial Weyl group `⊥` and singleton atlas `{id}` is a conical Euclidean building with vertex
`0`. -/
theorem isConicalBuilding_euclidean (n : ℕ) :
    IsConicalBuilding
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
      {id} (0 : EuclideanSpace ℝ (Fin (n + 1))) where
  toIsEuclideanBuilding :=
    { catZero := inferInstance
      isLinearReflectionGroup := (isLinearReflectionGroup_iff _).mpr
        ⟨∅, fun _ h ↦ False.elim h, Subgroup.closure_empty⟩
      isAffineReflectionGroup :=
        ((isLinearReflectionGroup_iff _).mpr
          ⟨∅, fun _ h ↦ False.elim h, Subgroup.closure_empty⟩).isAffineReflectionGroup_map
      linearPart_eq := map_linearToIsometryEquiv_isometryLinearPart _
      finiteW := inferInstance
      chart_isometry := fun _ hι ↦ by rcases hι with rfl; exact isometry_id
      pair_in_chart := fun x y ↦ ⟨id, rfl, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
      chart_compat := fun ι₁ hι₁ ι₂ hι₂ ↦ by
        rcases hι₁ with rfl
        rcases hι₂ with rfl
        exact ⟨1, Subgroup.one_mem _, fun _ _ ↦ rfl⟩ }
  chart_zero := fun _ hι ↦ by rcases hι with rfl; rfl
  exists_coneEquiv := ⟨euclideanConeEquiv n, by simp [euclideanConeEquiv], fun ι hι z hz ↦ by
    rcases hι with rfl
    simp [euclideanConeEquiv, dite_eq_right hz]⟩

/-- Three-element discrete direction space with pairwise distance $\pi$, serving as the link of the
branching metric $3$-pod tree. -/
@[ext]
structure TripodLink where
  /-- The branch index in `Fin 3`. -/
  branch : Fin 3
  deriving DecidableEq

/-- `TripodLink` is nonempty, witnessed by branch `0`. -/
instance instNonemptyTripodLink : Nonempty TripodLink := ⟨⟨0⟩⟩

/-- `TripodLink` is nontrivial, witnessed by branches `0` and `1`. -/
instance instNontrivialTripodLink : Nontrivial TripodLink :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩

/-- Discrete metric on `TripodLink` assigning distance $\pi$ to distinct branches. -/
instance instMetricSpaceTripodLink : MetricSpace TripodLink where
  dist a b := if a = b then 0 else Real.pi
  dist_self a := by simp
  dist_comm a b := by by_cases h : a = b <;> simp [h, eq_comm]
  dist_triangle a b c := by
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hbc : b = c
      · subst hbc; simp [hab]
      · by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte, hab, hbc]
          linarith [Real.pi_pos]
        · simp only [hab, hbc, hac, ↓reduceIte]
          linarith [Real.pi_pos]
  eq_of_dist_eq_zero {a b} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    exact Real.pi_pos.ne' h

private lemma dist_tripodLink_eq (a b : TripodLink) :
    dist a b = if a = b then 0 else Real.pi :=
  rfl

private lemma dist_tripod_ray_ray_of_ne {a b : TripodLink} (hab : a ≠ b) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (Metric.MetricCone.ray a r₁ h₁) (Metric.MetricCone.ray b r₂ h₂) = r₁ + r₂ :=
  Metric.dist_ray_ray_eq_add_of_pi_le_dist (by rw [dist_tripodLink_eq, ite_eq_right hab]) h₁ h₂

/-- Isometric line chart `ℝ¹ → Metric.MetricCone TripodLink` sending positive coordinates to branch
`a`, negative coordinates to branch `b`, and `0` to `Metric.MetricCone.vertex`. -/
def tripodChart (a b : TripodLink) (z : EuclideanSpace ℝ (Fin 1)) :
    Metric.MetricCone TripodLink :=
  if hpos : 0 < z 0 then Metric.MetricCone.ray a (z 0) hpos
  else if hneg : z 0 < 0 then Metric.MetricCone.ray b (-(z 0)) (neg_pos.mpr hneg)
  else Metric.MetricCone.vertex

/-- The atlas of all six ordered-pair isometric line charts on the $3$-pod tree. -/
def tripodAtlas : Set (EuclideanSpace ℝ (Fin 1) → Metric.MetricCone TripodLink) :=
  {ι | ∃ a b : TripodLink, a ≠ b ∧ ι = tripodChart a b}

/-- Membership characterization for `tripodAtlas`. -/
theorem mem_tripodAtlas_iff {ι : EuclideanSpace ℝ (Fin 1) → Metric.MetricCone TripodLink} :
    ι ∈ tripodAtlas ↔ ∃ a b : TripodLink, a ≠ b ∧ ι = tripodChart a b :=
  Iff.rfl

/-- Every distinct ordered pair `(a, b)` in `TripodLink` yields a chart in `tripodAtlas`. -/
@[simp]
theorem tripodChart_mem_tripodAtlas {a b : TripodLink} (hab : a ≠ b) :
    tripodChart a b ∈ tripodAtlas :=
  ⟨a, b, hab, rfl⟩

private lemma dist_fin1_eq (z₁ z₂ : EuclideanSpace ℝ (Fin 1)) :
    dist z₁ z₂ = |z₁ 0 - z₂ 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma isometry_tripodChart {a b : TripodLink} (hab : a ≠ b) :
    Isometry (tripodChart a b) := by
  refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
  rw [dist_fin1_eq]
  unfold tripodChart
  rcases lt_trichotomy (z₁ 0) 0 with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy (z₂ 0) 0 with h₂ | h₂ | h₂
  · simp only [dite_eq_right (not_lt.mpr h₁.le), dite_eq_left h₁,
      dite_eq_right (not_lt.mpr h₂.le), dite_eq_left h₂, Metric.MetricCone.dist_ray_same_dir]
    rw [show -z₁ 0 - -z₂ 0 = -(z₁ 0 - z₂ 0) by ring, abs_neg]
  · simp [h₁, h₂, not_lt.mpr h₁.le, abs_of_neg h₁]
  · simp only [dite_eq_right (not_lt.mpr h₁.le), dite_eq_left h₁, dite_eq_left h₂,
      dist_tripod_ray_ray_of_ne hab.symm]
    rw [abs_of_neg (by linarith : z₁ 0 - z₂ 0 < 0)]; ring
  · simp [h₁, h₂, not_lt.mpr h₂.le, abs_of_neg h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂, abs_of_pos h₂]
  · simp only [dite_eq_left h₁, dite_eq_right (not_lt.mpr h₂.le), dite_eq_left h₂,
      dist_tripod_ray_ray_of_ne hab]
    rw [abs_of_pos (by linarith : 0 < z₁ 0 - z₂ 0)]; ring
  · simp [h₁, h₂, abs_of_pos h₁]
  · simp [h₁, h₂]

@[simp]
theorem tripodChart_single_pos (a b : TripodLink) {r : ℝ} (hr : 0 < r) :
    tripodChart a b (EuclideanSpace.single 0 r) = Metric.MetricCone.ray a r hr := by
  simp [tripodChart, hr]

@[simp]
theorem tripodChart_single_neg (a b : TripodLink) {r : ℝ} (hr : 0 < r) :
    tripodChart a b (EuclideanSpace.single 0 (-r)) = Metric.MetricCone.ray b r hr := by
  have hneg : -r < 0 := neg_lt_zero.mpr hr
  have hnot : ¬ 0 < -r := not_lt.mpr hneg.le
  simp [tripodChart, hnot, hneg]

@[simp]
theorem tripodChart_zero (a b : TripodLink) :
    tripodChart a b 0 = Metric.MetricCone.vertex := by
  simp [tripodChart]

private lemma exists_ne_tripodLink (a : TripodLink) : ∃ b : TripodLink, a ≠ b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne TripodLink
  by_cases h : a = x
  · exact ⟨y, h ▸ hxy⟩
  · exact ⟨x, h⟩

private lemma tripod_pair_in_chart (x y : Metric.MetricCone TripodLink) :
    ∃ a b : TripodLink, a ≠ b ∧
      x ∈ Set.range (tripodChart a b) ∧ y ∈ Set.range (tripodChart a b) := by
  cases x with
  | vertex =>
    cases y with
    | vertex =>
      exact ⟨⟨0⟩, ⟨1⟩, by decide, ⟨0, tripodChart_zero _ _⟩, ⟨0, tripodChart_zero _ _⟩⟩
    | ray b r hr =>
      obtain ⟨a, hba⟩ := exists_ne_tripodLink b
      exact ⟨a, b, hba.symm, ⟨0, tripodChart_zero _ _⟩,
        ⟨EuclideanSpace.single 0 (-r), tripodChart_single_neg _ _ hr⟩⟩
  | ray a r₁ h₁ =>
    cases y with
    | vertex =>
      obtain ⟨b, hab⟩ := exists_ne_tripodLink a
      exact ⟨a, b, hab, ⟨EuclideanSpace.single 0 r₁, tripodChart_single_pos _ _ h₁⟩,
        ⟨0, tripodChart_zero _ _⟩⟩
    | ray b r₂ h₂ =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨c, hac⟩ := exists_ne_tripodLink a
        exact ⟨a, c, hac, ⟨EuclideanSpace.single 0 r₁, tripodChart_single_pos _ _ h₁⟩,
          ⟨EuclideanSpace.single 0 r₂, tripodChart_single_pos _ _ h₂⟩⟩
      · exact ⟨a, b, hab, ⟨EuclideanSpace.single 0 r₁, tripodChart_single_pos _ _ h₁⟩,
          ⟨EuclideanSpace.single 0 (-r₂), tripodChart_single_neg _ _ h₂⟩⟩

private lemma dist_tripod_off_chart {a b c : TripodLink} (hca : c ≠ a) (hcb : c ≠ b)
    {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin 1)) :
    dist (Metric.MetricCone.ray c r hr) (tripodChart a b z) = r + |z 0| := by
  unfold tripodChart
  rcases lt_trichotomy (z 0) 0 with h | h | h
  · simp only [dite_eq_right (not_lt.mpr h.le), dite_eq_left h,
      dist_tripod_ray_ray_of_ne hcb, abs_of_neg h]
  · simp [h]
  · simp only [dite_eq_left h, dist_tripod_ray_ray_of_ne hca, abs_of_pos h]

/-- A ray point of `Metric.MetricCone TripodLink` lies in `Set.range (tripodChart a b)` iff its
branch equals `a` or `b`. -/
theorem mem_range_tripodChart_ray_iff {a b c : TripodLink} {r : ℝ} (hr : 0 < r) :
    Metric.MetricCone.ray c r hr ∈ Set.range (tripodChart a b) ↔ c = a ∨ c = b := by
  constructor
  · rintro ⟨z, hz⟩
    unfold tripodChart at hz
    rcases lt_trichotomy (z 0) 0 with h | h | h
    · simp only [dite_eq_right (not_lt.mpr h.le), dite_eq_left h,
        Metric.MetricCone.ray_inj] at hz
      exact Or.inr hz.1.symm
    · simp [h] at hz
    · simp only [dite_eq_left h, Metric.MetricCone.ray_inj] at hz
      exact Or.inl hz.1.symm
  · rintro (rfl | rfl)
    · exact ⟨EuclideanSpace.single 0 r, tripodChart_single_pos c b hr⟩
    · exact ⟨EuclideanSpace.single 0 (-r), tripodChart_single_neg a c hr⟩

private lemma mem_range_tripodChart_of_dist_eq_half {a b : TripodLink} (hab : a ≠ b)
    {x y m : Metric.MetricCone TripodLink}
    (hx : x ∈ Set.range (tripodChart a b)) (hy : y ∈ Set.range (tripodChart a b))
    (hxm : dist x m = dist x y / 2) (hmy : dist m y = dist x y / 2) :
    m ∈ Set.range (tripodChart a b) := by
  cases m with
  | vertex => exact ⟨0, tripodChart_zero a b⟩
  | ray c r hr =>
    by_cases hmem : c = a ∨ c = b
    · exact (mem_range_tripodChart_ray_iff hr).mpr hmem
    push Not at hmem
    exfalso
    rcases hx with ⟨z₁, rfl⟩
    rcases hy with ⟨z₂, rfl⟩
    have h1 : dist (tripodChart a b z₁) (Metric.MetricCone.ray c r hr) = r + |z₁ 0| := by
      rw [dist_comm, dist_tripod_off_chart hmem.1 hmem.2 hr]
    have h2 : dist (Metric.MetricCone.ray c r hr) (tripodChart a b z₂) = r + |z₂ 0| :=
      dist_tripod_off_chart hmem.1 hmem.2 hr z₂
    have h12 : dist (tripodChart a b z₁) (tripodChart a b z₂) = |z₁ 0 - z₂ 0| := by
      rw [(isometry_tripodChart hab).dist_eq, dist_fin1_eq]
    have habs : |z₁ 0 - z₂ 0| ≤ |z₁ 0| + |z₂ 0| := abs_sub _ _
    linarith

/-- The branching metric $3$-pod tree `Metric.MetricCone TripodLink` is a $\mathrm{CAT}(0)$
metric space. -/
instance instIsCATZeroSpaceTripod : TauCeti.IsCATZeroSpace (Metric.MetricCone TripodLink) where
  exists_isGeodesicSegment x y := by
    obtain ⟨a, b, hab, ⟨z₁, rfl⟩, ⟨z₂, rfl⟩⟩ := tripod_pair_in_chart x y
    exact ⟨tripodChart a b ∘ AffineMap.lineMap z₁ z₂,
      (TauCeti.isGeodesicSegment_lineMap z₁ z₂).comp_isometry (isometry_tripodChart hab)⟩
  dist_sq_le_of_dist_eq_half {x y m} hxm hmy w := by
    obtain ⟨a, b, hab, hx, hy⟩ := tripod_pair_in_chart x y
    have hm := mem_range_tripodChart_of_dist_eq_half hab hx hy hxm hmy
    rcases hx with ⟨z₁, rfl⟩
    rcases hy with ⟨z₂, rfl⟩
    rcases hm with ⟨zm, rfl⟩
    have hiso := isometry_tripodChart hab
    by_cases hw : w ∈ Set.range (tripodChart a b)
    · rcases hw with ⟨zw, rfl⟩
      simpa only [hiso.dist_eq] using
        TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := z₁) (y := z₂) (m := zm)
          (by simpa only [hiso.dist_eq] using hxm) (by simpa only [hiso.dist_eq] using hmy) zw
    · cases w with
      | vertex => exact absurd ⟨0, tripodChart_zero a b⟩ hw
      | ray c r hr =>
        have hnot : ¬ (c = a ∨ c = b) := fun h ↦
          hw ((mem_range_tripodChart_ray_iff hr).mpr h)
        push Not at hnot
        rw [dist_tripod_off_chart hnot.1 hnot.2 hr, dist_tripod_off_chart hnot.1 hnot.2 hr,
          dist_tripod_off_chart hnot.1 hnot.2 hr, hiso.dist_eq, dist_fin1_eq]
        have hxm' : |z₁ 0 - zm 0| = |z₁ 0 - z₂ 0| / 2 := by
          simpa only [hiso.dist_eq, dist_fin1_eq] using hxm
        have hmy' : |zm 0 - z₂ 0| = |z₁ 0 - z₂ 0| / 2 := by
          simpa only [hiso.dist_eq, dist_fin1_eq] using hmy
        have hzm : zm 0 = (z₁ 0 + z₂ 0) / 2 := by
          have hsq1 : (z₁ 0 - zm 0) ^ 2 = (z₁ 0 - z₂ 0) ^ 2 / 4 := by
            rw [← sq_abs, hxm', div_pow, sq_abs]; ring
          have hsq2 : (zm 0 - z₂ 0) ^ 2 = (z₁ 0 - z₂ 0) ^ 2 / 4 := by
            rw [← sq_abs, hmy', div_pow, sq_abs]; ring
          by_cases h12 : z₁ 0 = z₂ 0
          · rw [h12, sub_self, abs_zero, zero_div, abs_eq_zero, sub_eq_zero] at hxm'
            linarith
          · have hdiff : (z₁ 0 - z₂ 0) * (z₁ 0 + z₂ 0 - 2 * zm 0) = 0 := by linarith
            linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12)]
        rw [hzm]
        have habs : |(z₁ 0 + z₂ 0) / 2| ≤ (|z₁ 0| + |z₂ 0|) / 2 := by
          rw [abs_div, abs_two]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
        have hsq_id :
            ((z₁ 0 + z₂ 0) / 2) ^ 2 = (z₁ 0 ^ 2 + z₂ 0 ^ 2) / 2 - (z₁ 0 - z₂ 0) ^ 2 / 4 := by
          ring
        nlinarith [sq_abs (z₁ 0), sq_abs (z₂ 0), sq_abs ((z₁ 0 + z₂ 0) / 2),
          sq_abs (z₁ 0 - z₂ 0)]

private def tripodRayGerm (a : TripodLink) :
    UnitGeodesicGerm (Metric.MetricCone TripodLink) Metric.MetricCone.vertex where
  toFun := Metric.coneGeodesicRay a
  len := 1
  len_pos := zero_lt_one
  map_zero := Metric.coneGeodesicRay_zero a
  isUnitSpeedOn _ hs _ ht := Metric.dist_coneGeodesicRay a hs.1 ht.1

private lemma alexandrovAngle_tripodRayGerm (a b : TripodLink) :
    alexandrovAngle (tripodRayGerm a) (tripodRayGerm b) = dist a b := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [dist_tripodLink_eq, ite_eq_right hab]
    refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
      q ⟨(hs : 0 < q.1), (ht : 0 < q.2)⟩
    symm
    change comparisonAngle (Metric.coneGeodesicRay a 0)
      (Metric.coneGeodesicRay a q.1) (Metric.coneGeodesicRay b q.2) = Real.pi
    rw [Metric.coneGeodesicRay_zero, Metric.coneGeodesicRay_of_pos a hs,
      Metric.coneGeodesicRay_of_pos b ht,
      comparisonAngle_eq_pi_iff (Metric.MetricCone.ray_ne_vertex _ _ _)
        (Metric.MetricCone.ray_ne_vertex _ _ _),
      dist_tripod_ray_ray_of_ne hab hs ht, Metric.MetricCone.dist_ray_vertex,
      Metric.MetricCone.dist_vertex_ray]

private lemma tripodGerm_eq_ray (γ : UnitGeodesicGerm (Metric.MetricCone TripodLink)
    Metric.MetricCone.vertex) :
    ∃ a : TripodLink, SpaceOfDirections.mk γ = SpaceOfDirections.mk (tripodRayGerm a) := by
  cases h : γ γ.len with
  | vertex => exact absurd h γ.endpoint_ne
  | ray a r hr =>
    have hrlen : r = γ.len := by
      have hd := γ.dist_zero_endpoint
      rw [h, Metric.MetricCone.dist_vertex_ray] at hd
      exact hd
    subst hrlen
    have hseg : TauCeti.IsGeodesicSegment (fun t ↦ γ (t * γ.len))
        Metric.MetricCone.vertex (Metric.MetricCone.ray a γ.len hr) :=
      h ▸ γ.toIsGeodesicSegment
    have heq := Metric.IsGeodesicSegment.eqOn_coneGeodesicRay hr hseg
    refine ⟨a, (SpaceOfDirections.mk_eq_mk_iff).mpr (alexandrovAngle_eq_of_tendsto ?_)⟩
    have hself : Tendsto (fun q : ℝ × ℝ ↦
        comparisonAngle (tripodRayGerm a 0) (tripodRayGerm a q.1) (tripodRayGerm a q.2))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa only [(tripodRayGerm a).alexandrovAngle_self] using
        (tripodRayGerm a).hasAlexandrovAngle_self.tendsto_alexandrovAngle
    refine hself.congr' ?_
    have hIoc : Ioc (0 : ℝ) γ.len ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT γ.len_pos) Ioo_subset_Ioc_self
    filter_upwards [Filter.prod_mem_prod hIoc (Filter.univ_mem : Set.univ ∈ 𝓝[>] (0 : ℝ))] with
      q ⟨hs, _⟩
    have hs1 : q.1 / γ.len ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1.le γ.len_pos.le, (div_le_one γ.len_pos).2 hs.2⟩
    have hγs := heq hs1
    dsimp only at hγs
    rw [div_mul_cancel₀ _ γ.len_pos.ne'] at hγs
    rw [γ.apply_zero, (tripodRayGerm a).apply_zero, hγs]
    rfl

private def tripodDirEquiv :
    TripodLink ≃ᵢ Metric.SpaceOfDirections (Metric.MetricCone TripodLink)
      Metric.MetricCone.vertex :=
  let f : TripodLink → Metric.SpaceOfDirections (Metric.MetricCone TripodLink)
      Metric.MetricCone.vertex :=
    fun a ↦ Metric.SpaceOfDirections.mk (tripodRayGerm a)
  have hf : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    rw [Metric.SpaceOfDirections.dist_mk, alexandrovAngle_tripodRayGerm]
  have hsurj : Function.Surjective f := fun u ↦ u.inductionOn fun γ ↦ by
    obtain ⟨a, ha⟩ := tripodGerm_eq_ray γ
    exact ⟨a, ha.symm⟩
  { toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
    isometry_toFun := hf }

private lemma eq_one_or_neg_fin1
    (g : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    g = 1 ∨ g = LinearIsometryEquiv.neg ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hnorm : |g e₀ 0| = 1 := by
    have h1 : dist (g e₀) 0 = 1 := by simp [e₀]
    simpa only [PiLp.zero_apply, sub_zero] using (dist_fin1_eq (g e₀) 0).symm.trans h1
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with hpos | hneg
  · left
    ext x i
    fin_cases i
    have hx : x = x 0 • e₀ := by ext j; fin_cases j; simp [e₀]
    conv_lhs => rw [hx, map_smul]
    simp [hpos]
  · right
    ext x i
    fin_cases i
    have hx : x = x 0 • e₀ := by ext j; fin_cases j; simp [e₀]
    conv_lhs => rw [hx, map_smul]
    simp [hneg]

private lemma neg_mem_unitReflectionGroupOne :
    LinearIsometryEquiv.neg ℝ ∈ unitReflectionGroupOne := by
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne unitReflectionGroupOne
  have hex : ∃ g : unitReflectionGroupOne, g.val ≠ 1 := by
    by_cases h1 : g₁.val = 1
    · exact ⟨g₂, fun h2 ↦ hne (Subtype.ext (h1.trans h2.symm))⟩
    · exact ⟨g₁, h1⟩
  obtain ⟨g, hg⟩ := hex
  rcases eq_one_or_neg_fin1 g.val with h1 | hneg
  · exact absurd h1 hg
  · exact hneg ▸ g.property

private lemma tripodChart_comp_neg (a b : TripodLink) (z : EuclideanSpace ℝ (Fin 1)) :
    tripodChart a b (-z) = tripodChart b a z := by
  unfold tripodChart
  simp only [PiLp.neg_apply, Left.neg_pos_iff, neg_lt_zero, neg_neg]
  rcases lt_trichotomy (z 0) 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

private lemma cast_spaceOfDirections_mk {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {p q : X} (hpq : p = q) (γ : UnitGeodesicGerm X p) (σ : UnitGeodesicGerm X q)
    (h : alexandrovAngle (γ : ℝ → X) (σ : ℝ → X) = 0) :
    hpq ▸ Metric.SpaceOfDirections.mk γ = Metric.SpaceOfDirections.mk σ := by
  cases hpq
  exact Metric.SpaceOfDirections.mk_eq_mk_iff.mpr h

private lemma tripodChart_dir_eq {a b c : TripodLink} (hab : a ≠ b)
    (h0 : tripodChart a b 0 = Metric.MetricCone.vertex)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z ≠ 0)
    (hray : ∀ t : ℝ, 0 < t →
      tripodChart a b (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) =
        Metric.coneGeodesicRay c t) :
    h0 ▸ (isometry_tripodChart hab).spaceOfDirectionsMap 0 (euclideanDir z hz) =
      Metric.SpaceOfDirections.mk (tripodRayGerm c) := by
  rw [euclideanDir_def, Metric.euclideanSpaceOfDirectionsEquiv_symm_apply,
    Isometry.spaceOfDirectionsMap_mk]
  refine cast_spaceOfDirections_mk h0 _ (tripodRayGerm c) (alexandrovAngle_eq_of_tendsto ?_)
  have hself : Tendsto (fun q : ℝ × ℝ ↦
      comparisonAngle (tripodRayGerm c 0) (tripodRayGerm c q.1) (tripodRayGerm c q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    simpa only [(tripodRayGerm c).alexandrovAngle_self] using
      (tripodRayGerm c).hasAlexandrovAngle_self.tendsto_alexandrovAngle
  refine hself.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
    q ⟨(hs : 0 < q.1), _⟩
  simp only [UnitGeodesicGerm.compIsometry_apply, Metric.euclideanRayGerm_apply, zero_smul,
    add_zero]
  rw [hray q.1 hs, h0, (tripodRayGerm c).apply_zero]
  rfl

/-- **Branching $3$-pod tree witness (`n = 0`, `|W| = 2`)**: the metric cone over `TripodLink`
equipped with `unitReflectionGroupOne` and `tripodAtlas` is a nontrivial branching conical
Euclidean building with vertex `Metric.MetricCone.vertex`. -/
theorem isConicalBuilding_tripod :
    IsConicalBuilding unitReflectionGroupOne tripodAtlas
      (Metric.MetricCone.vertex : Metric.MetricCone TripodLink) where
  toIsEuclideanBuilding :=
    { catZero := inferInstance
      isLinearReflectionGroup := isLinearReflectionGroup_unitReflectionGroupOne
      isAffineReflectionGroup :=
        isLinearReflectionGroup_unitReflectionGroupOne.isAffineReflectionGroup_map
      linearPart_eq := map_linearToIsometryEquiv_isometryLinearPart _
      finiteW := instFiniteUnitReflectionGroupOne
      chart_isometry := by
        rintro _ ⟨a, b, hab, rfl⟩
        exact isometry_tripodChart hab
      pair_in_chart := fun x y ↦ by
        obtain ⟨a, b, hab, hx, hy⟩ := tripod_pair_in_chart x y
        exact ⟨tripodChart a b, ⟨a, b, hab, rfl⟩, hx, hy⟩
      chart_compat := by
        rintro _ ⟨a₁, b₁, hab₁, rfl⟩ _ ⟨a₂, b₂, hab₂, rfl⟩
        by_cases hsame : a₂ = a₁ ∨ b₂ = b₁
        · refine ⟨1, Subgroup.one_mem _, fun z hz ↦ ?_⟩
          change tripodChart a₂ b₂ z = tripodChart a₁ b₁ z
          rcases lt_trichotomy (z 0) 0 with h | h | h
          · simp only [tripodChart, dite_eq_right (not_lt.mpr h.le), dite_eq_left h] at hz ⊢
            rcases (mem_range_tripodChart_ray_iff (neg_pos.mpr h)).mp hz with hb | hb
            · rcases hsame with rfl | rfl
              · exact absurd hb hab₂.symm
              · exact absurd hb hab₁.symm
            · subst hb; rfl
          · simp [tripodChart, h]
          · simp only [tripodChart, dite_eq_left h] at hz ⊢
            rcases (mem_range_tripodChart_ray_iff h).mp hz with ha | ha
            · subst ha; rfl
            · rcases hsame with rfl | rfl
              · exact absurd ha hab₁
              · exact absurd ha hab₂
        · push Not at hsame
          refine ⟨linearToIsometryEquiv (LinearIsometryEquiv.neg ℝ),
            ⟨LinearIsometryEquiv.neg ℝ, neg_mem_unitReflectionGroupOne, rfl⟩, fun z hz ↦ ?_⟩
          have hnegz : linearToIsometryEquiv (LinearIsometryEquiv.neg ℝ) z = -z := rfl
          rw [hnegz, tripodChart_comp_neg]
          rcases lt_trichotomy (z 0) 0 with h | h | h
          · simp only [tripodChart, dite_eq_right (not_lt.mpr h.le), dite_eq_left h] at hz ⊢
            rcases (mem_range_tripodChart_ray_iff (neg_pos.mpr h)).mp hz with hb | hb
            · subst hb; rfl
            · exact absurd hb hsame.2
          · simp [tripodChart, h]
          · simp only [tripodChart, dite_eq_left h] at hz ⊢
            rcases (mem_range_tripodChart_ray_iff h).mp hz with ha | ha
            · exact absurd ha hsame.1
            · subst ha; rfl }
  chart_zero := by rintro _ ⟨a, b, _, rfl⟩; exact tripodChart_zero a b
  exists_coneEquiv := by
    refine ⟨Metric.MetricCone.isometryEquiv tripodDirEquiv, rfl, ?_⟩
    rintro _ ⟨a, b, hab, rfl⟩ z hz
    have hnorm : ‖z‖ = |z 0| := by
      simpa only [dist_zero_right, PiLp.zero_apply, sub_zero] using dist_fin1_eq z 0
    have hz0 : z 0 ≠ 0 := fun h ↦ hz (by ext i; fin_cases i; exact h)
    rw [Metric.MetricCone.isometryEquiv_apply]
    rcases lt_or_gt_of_ne hz0 with hneg | hpos
    · have hnot : ¬ 0 < z 0 := not_lt.mpr hneg.le
      simp only [tripodChart, dite_eq_right hnot, dite_eq_left hneg, Metric.MetricCone.map_ray,
        Metric.MetricCone.ray_inj]
      refine ⟨(tripodChart_dir_eq hab (tripodChart_zero a b) hz fun t ht ↦ ?_).symm,
        by rw [hnorm, abs_of_neg hneg]⟩
      have hval : ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
        simp only [coe_val_unitSphereOfVec, PiLp.smul_apply, smul_eq_mul, hnorm, abs_of_neg hneg]
        field_simp [hneg.ne]
      have h0t : (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) 0 = -t := by
        rw [PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hval]; ring
      have hgt : ¬ 0 < (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) 0 := by
        rw [h0t]; linarith
      have hlt : (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) 0 < 0 := by
        rw [h0t]; linarith
      rw [tripodChart, dite_eq_right hgt, dite_eq_left hlt, Metric.coneGeodesicRay_of_pos b ht,
        Metric.MetricCone.ray_inj]
      exact ⟨rfl, by rw [h0t, neg_neg]⟩
    · simp only [tripodChart, dite_eq_left hpos, Metric.MetricCone.map_ray,
        Metric.MetricCone.ray_inj]
      refine ⟨(tripodChart_dir_eq hab (tripodChart_zero a b) hz fun t ht ↦ ?_).symm,
        by rw [hnorm, abs_of_pos hpos]⟩
      have hval : ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
        simp only [coe_val_unitSphereOfVec, PiLp.smul_apply, smul_eq_mul, hnorm, abs_of_pos hpos]
        field_simp [hpos.ne']
      have h0t : (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) 0 = t := by
        rw [PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hval]; ring
      have hgt : 0 < (0 + t • ((unitSphereOfVec z hz).val : EuclideanSpace ℝ (Fin 1))) 0 := by
        rw [h0t]; exact ht
      rw [tripodChart, dite_eq_left hgt, Metric.coneGeodesicRay_of_pos a ht,
        Metric.MetricCone.ray_inj]
      exact ⟨rfl, h0t⟩

/-- **Negative witness (non-reflection Weyl group)**: no metric space forms a Kleiner--Leeb
Euclidean building with the order-$3$ rotation group `rot120Group` as spherical Weyl group. -/
theorem not_isEuclideanBuilding_rot120Group {X : Type*} [MetricSpace X]
    (Waff : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (atlas : Set (EuclideanSpace ℝ (Fin 2) → X)) :
    ¬ IsEuclideanBuilding rot120Group Waff atlas :=
  fun hB ↦ not_isLinearReflectionGroup_rot120Group hB.isLinearReflectionGroup

/-- **Negative witness (empty atlas)**: `EuclideanSpace ℝ (Fin 1)` with an empty atlas fails
(EB3) and is not a Kleiner--Leeb Euclidean building. -/
theorem not_isEuclideanBuilding_empty_atlas :
    ¬ IsEuclideanBuilding
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)))
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)))
      (∅ : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) := by
  intro hB; obtain ⟨ι, hι, -, -⟩ := hB.pair_in_chart 0 0; exact hι

/-- **Negative witness (incompatible charts)**: `EuclideanSpace ℝ (Fin 1)` with trivial Weyl group
`⊥` and atlas `{id, fun z ↦ -z}` fails (EB4) because `-1 ∉ ⊥`. -/
theorem not_isEuclideanBuilding_neg_chart :
    ¬ IsEuclideanBuilding
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)))
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)))
      ({id, fun z ↦ -z} : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) := by
  intro hB
  obtain ⟨w, hw, hcompat⟩ := hB.chart_compat id (Or.inl rfl) (fun z ↦ -z) (Or.inr rfl)
  rw [Subgroup.mem_bot] at hw; subst hw
  have h := hcompat (EuclideanSpace.single 0 1) ⟨-(EuclideanSpace.single 0 1), rfl⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp at h0; linarith

end Witnesses

end EuclideanGeometry
