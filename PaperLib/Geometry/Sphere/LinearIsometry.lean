module

public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Linear Isometries, Radial Scaling, and Actions on Spheres

Restrictions of linear isometries and linear isometric equivalences to origin-centered spheres of
arbitrary radius `r : ℝ`, isometric group actions of `E ≃ₗᵢ[R] E` on `Metric.sphere (0 : E) r` and
their commutativity with unit scalar multiplication, the radial rescaling homeomorphism between the
unit sphere and `Metric.sphere (0 : E) r` for `0 < r`, pretransitivity of the linear isometry group
on arbitrary-radius spheres in `ℝ`- or `ℂ`-inner product spaces, and determination of real linear
maps by their values on a positive-radius sphere (with sharpness at `r = 0`).

## Main declarations
- `LinearIsometry.sphereMap`: restriction of `f : E →ₗᵢ[R] F` to
  `sphere (0 : E) r → sphere (0 : F) r`.
- `LinearIsometry.isometry_sphereMap`, `LinearIsometry.continuous_sphereMap`,
  `LinearIsometry.isEmbedding_sphereMap`, `LinearIsometry.injective_sphereMap`: metric and
  topological regularity of `LinearIsometry.sphereMap`.
- `LinearIsometryEquiv.map_mem_sphere_iff`: preservation of `sphere 0 r` under `E ≃ₗᵢ[R] F`.
- `LinearIsometryEquiv.sphereEquiv`, `LinearIsometryEquiv.sphereIsometryEquiv`,
  `LinearIsometryEquiv.sphereHomeomorph`: bundled equivalence, isometric equivalence, and
  homeomorphism between spheres of radius `r`.
- `LinearIsometryEquiv.instSMulSphere`, `LinearIsometryEquiv.instMulActionSphere`,
  `LinearIsometryEquiv.instIsIsometricSMulSphere`, `LinearIsometryEquiv.instSMulCommClassSphere`:
  isometric group action of `E ≃ₗᵢ[R] E` on `sphere (0 : E) r` commuting with unit scalars.
- `LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq`,
  `LinearIsometryEquiv.isPretransitive_sphere`: transitivity of `E ≃ₗᵢ[𝕜] E` on `sphere (0 : E) r`
  for `ℝ`- or `ℂ`-inner product spaces.
- `Homeomorph.unitSphereRadial`: radial rescaling homeomorphism
  `sphere (0 : E) 1 ≃ₜ sphere (0 : E) r` for `0 < r`, sending `u ↦ r • u` with inverse
  `x ↦ r⁻¹ • x`.
- `LinearMap.eq_of_eqOn_sphere`, `LinearMap.eq_iff_eqOn_sphere`: determination of real linear maps
  by their restriction to a sphere of positive radius `r > 0`.
- `LinearMap.exists_mem_sphere_euclideanSpace_fin_two_proj_ne_zero`,
  `LinearMap.eqOn_sphere_zero_euclideanSpace_fin_two_id_zero`: positive witness for `0 < r` and
  sharpness counterexample at `r = 0` on `EuclideanSpace ℝ (Fin 2)`.

## References

* Gabriele Bianchi, Richard J. Gardner, Paolo Gronchi, *Full rotational symmetry from
  reflections or rotational symmetries in finitely many subspaces*, arXiv:2202.04004 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Metric

namespace LinearIsometry

section Seminormed

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]

/-- A linear isometry restricts to a map between origin-centered spheres of radius `r`. -/
def sphereMap (f : E →ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) : sphere (0 : F) r :=
  ⟨f x, f.map_zero ▸ f.isometry.mapsTo_sphere 0 r x.property⟩

/-- Explicit subtype formula for `LinearIsometry.sphereMap`. -/
theorem sphereMap_def (f : E →ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    f.sphereMap r x = ⟨f x, f.map_zero ▸ f.isometry.mapsTo_sphere 0 r x.property⟩ :=
  (rfl)

/-- Coercing `f.sphereMap r x` to `F` equals `f x`. -/
@[simp, grind =]
theorem coe_sphereMap_apply (f : E →ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    (f.sphereMap r x : F) = f x :=
  (rfl)

/-- The restriction of a linear isometry to origin-centered spheres of radius `r` is an
isometry. -/
theorem isometry_sphereMap (f : E →ₗᵢ[R] F) (r : ℝ) : Isometry (f.sphereMap r) :=
  Isometry.of_dist_eq fun x y ↦ by simp [Subtype.dist_eq]

/-- The restriction of a linear isometry to origin-centered spheres of radius `r` is
continuous. -/
theorem continuous_sphereMap (f : E →ₗᵢ[R] F) (r : ℝ) : Continuous (f.sphereMap r) :=
  (f.isometry_sphereMap r).continuous

/-- The restriction of a linear isometry to origin-centered spheres of radius `r` commutes with
the antipodal map. -/
@[simp, grind =]
theorem sphereMap_neg (f : E →ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    f.sphereMap r (-x) = -f.sphereMap r x :=
  Subtype.ext <| by simp

/-- The identity linear isometry restricts to the identity map on the sphere of radius `r`. -/
theorem sphereMap_id (r : ℝ) :
    (_root_.LinearIsometry.id : E →ₗᵢ[R] E).sphereMap r = _root_.id :=
  funext fun x ↦ Subtype.ext <| by simp

/-- Restricting linear isometries to spheres of radius `r` commutes with composition. -/
theorem sphereMap_comp (g : F →ₗᵢ[R] G) (f : E →ₗᵢ[R] F) (r : ℝ) :
    (g.comp f).sphereMap r = g.sphereMap r ∘ f.sphereMap r :=
  funext fun x ↦ Subtype.ext <| by simp

/-- At radius `1`, `LinearIsometry.sphereMap` agrees with `LinearIsometry.unitSphereMap`. -/
@[simp, grind =]
theorem sphereMap_one (f : E →ₗᵢ[R] F) : f.sphereMap 1 = f.unitSphereMap :=
  funext fun x ↦ Subtype.ext <| by simp

end Seminormed

section Normed

variable {R E F : Type*} [Semiring R]
variable [NormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module R E] [Module R F]

/-- When the domain `E` is normed, the restriction of a linear isometry to spheres of radius `r`
is a topological embedding. -/
theorem isEmbedding_sphereMap (f : E →ₗᵢ[R] F) (r : ℝ) :
    Topology.IsEmbedding (f.sphereMap r) :=
  (f.isometry_sphereMap r).isEmbedding

/-- When the domain `E` is normed, the restriction of a linear isometry to spheres of radius `r`
is injective. -/
theorem injective_sphereMap (f : E →ₗᵢ[R] F) (r : ℝ) :
    Function.Injective (f.sphereMap r) :=
  (f.isometry_sphereMap r).injective

end Normed

end LinearIsometry

namespace LinearIsometryEquiv

section Seminormed

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]

/-- A linear isometry equivalence preserves membership in every origin-centered sphere of radius
`r`. -/
theorem map_mem_sphere_iff (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : E) :
    e x ∈ sphere (0 : F) r ↔ x ∈ sphere (0 : E) r := by
  simp

/-- A linear isometry equivalence restricts to an equivalence between origin-centered spheres of
radius `r`. -/
def sphereEquiv (e : E ≃ₗᵢ[R] F) (r : ℝ) : sphere (0 : E) r ≃ sphere (0 : F) r :=
  e.toEquiv.subtypeEquiv fun x ↦ (map_mem_sphere_iff e r x).symm

/-- Explicit `Equiv.subtypeEquiv` formula for `LinearIsometryEquiv.sphereEquiv`. -/
theorem sphereEquiv_def (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    e.sphereEquiv r = e.toEquiv.subtypeEquiv fun x ↦ (map_mem_sphere_iff e r x).symm :=
  (rfl)

/-- Coercing `e.sphereEquiv r x` to `F` equals `e x`. -/
@[simp, grind =]
theorem coe_sphereEquiv_apply (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    (e.sphereEquiv r x : F) = e x :=
  (rfl)

/-- The inverse of `e.sphereEquiv r` is `e.symm.sphereEquiv r`. -/
@[simp, grind =]
theorem sphereEquiv_symm (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    (e.sphereEquiv r).symm = e.symm.sphereEquiv r :=
  (rfl)

/-- The identity linear isometry equivalence restricts to `Equiv.refl` on `sphere (0 : E) r`. -/
@[simp, grind =]
theorem sphereEquiv_refl (r : ℝ) :
    (_root_.LinearIsometryEquiv.refl R E).sphereEquiv r = Equiv.refl (sphere (0 : E) r) :=
  (rfl)

/-- Restricting linear isometry equivalences to `sphere 0 r` commutes with `trans`. -/
@[simp, grind =]
theorem sphereEquiv_trans (e : E ≃ₗᵢ[R] F) (e' : F ≃ₗᵢ[R] G) (r : ℝ) :
    (e.trans e').sphereEquiv r = (e.sphereEquiv r).trans (e'.sphereEquiv r) :=
  (rfl)

/-- The equivalence of spheres of radius `r` induced by a linear isometry equivalence commutes
with the antipodal map. -/
@[simp, grind =]
theorem sphereEquiv_neg (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    e.sphereEquiv r (-x) = -(e.sphereEquiv r x) :=
  Subtype.ext <| by simp

/-- At radius `1`, `LinearIsometryEquiv.sphereEquiv` agrees with
`LinearIsometryEquiv.unitSphereEquiv`. -/
@[simp, grind =]
theorem sphereEquiv_one (e : E ≃ₗᵢ[R] F) : e.sphereEquiv 1 = e.unitSphereEquiv :=
  Equiv.ext fun x ↦ Subtype.ext <| by simp

/-- Forgetting the inverse of `LinearIsometryEquiv.sphereEquiv` recovers
`LinearIsometry.sphereMap` of the underlying linear isometry. -/
theorem toLinearIsometry_sphereMap (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    e.toLinearIsometry.sphereMap r = e.sphereEquiv r :=
  funext fun x ↦ Subtype.ext <| by simp

/-- The restriction of a linear isometry equivalence to spheres of radius `r` is an isometry. -/
theorem isometry_sphereEquiv (e : E ≃ₗᵢ[R] F) (r : ℝ) : Isometry (e.sphereEquiv r) :=
  Isometry.of_dist_eq fun x y ↦ by simp [Subtype.dist_eq]

/-- A linear isometry equivalence restricts to an isometric equivalence between origin-centered
spheres of radius `r`. -/
def sphereIsometryEquiv (e : E ≃ₗᵢ[R] F) (r : ℝ) : sphere (0 : E) r ≃ᵢ sphere (0 : F) r :=
  ⟨e.sphereEquiv r, e.isometry_sphereEquiv r⟩

/-- Explicit structure formula for `LinearIsometryEquiv.sphereIsometryEquiv`. -/
theorem sphereIsometryEquiv_def (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    e.sphereIsometryEquiv r = ⟨e.sphereEquiv r, e.isometry_sphereEquiv r⟩ :=
  (rfl)

/-- Coercing `e.sphereIsometryEquiv r x` to `F` equals `e x`. -/
@[simp, grind =]
theorem coe_sphereIsometryEquiv_apply (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    (e.sphereIsometryEquiv r x : F) = e x :=
  coe_sphereEquiv_apply e r x

/-- The inverse of `e.sphereIsometryEquiv r` is `e.symm.sphereIsometryEquiv r`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_symm (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    (e.sphereIsometryEquiv r).symm = e.symm.sphereIsometryEquiv r :=
  IsometryEquiv.ext fun _ ↦ rfl

/-- The identity linear isometry equivalence restricts to `IsometryEquiv.refl` on
`sphere (0 : E) r`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_refl (r : ℝ) :
    (_root_.LinearIsometryEquiv.refl R E).sphereIsometryEquiv r =
      IsometryEquiv.refl (sphere (0 : E) r) :=
  IsometryEquiv.ext fun _ ↦ rfl

/-- Restricting linear isometry equivalences to isometric equivalences of `sphere 0 r` commutes
with `trans`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_trans (e : E ≃ₗᵢ[R] F) (e' : F ≃ₗᵢ[R] G) (r : ℝ) :
    (e.trans e').sphereIsometryEquiv r =
      (e.sphereIsometryEquiv r).trans (e'.sphereIsometryEquiv r) :=
  IsometryEquiv.ext fun _ ↦ rfl

/-- The isometric equivalence of spheres of radius `r` induced by a linear isometry equivalence
commutes with the antipodal map. -/
@[simp, grind =]
theorem sphereIsometryEquiv_neg (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    e.sphereIsometryEquiv r (-x) = -(e.sphereIsometryEquiv r x) :=
  Subtype.ext <| by simp

/-- At radius `1`, `LinearIsometryEquiv.sphereIsometryEquiv` agrees with
`LinearIsometryEquiv.unitSphereIsometryEquiv`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_one (e : E ≃ₗᵢ[R] F) :
    e.sphereIsometryEquiv 1 = e.unitSphereIsometryEquiv :=
  IsometryEquiv.ext fun x ↦ Subtype.ext <| by simp

/-- A linear isometry equivalence restricts to a homeomorphism between origin-centered spheres of
radius `r`. -/
def sphereHomeomorph (e : E ≃ₗᵢ[R] F) (r : ℝ) : sphere (0 : E) r ≃ₜ sphere (0 : F) r :=
  (e.sphereIsometryEquiv r).toHomeomorph

/-- Explicit `IsometryEquiv.toHomeomorph` formula for `LinearIsometryEquiv.sphereHomeomorph`. -/
theorem sphereHomeomorph_def (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    e.sphereHomeomorph r = (e.sphereIsometryEquiv r).toHomeomorph :=
  (rfl)

/-- Coercing `e.sphereHomeomorph r x` to `F` equals `e x`. -/
@[simp, grind =]
theorem coe_sphereHomeomorph_apply (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    (e.sphereHomeomorph r x : F) = e x :=
  coe_sphereIsometryEquiv_apply e r x

/-- The inverse of `e.sphereHomeomorph r` is `e.symm.sphereHomeomorph r`. -/
@[simp, grind =]
theorem sphereHomeomorph_symm (e : E ≃ₗᵢ[R] F) (r : ℝ) :
    (e.sphereHomeomorph r).symm = e.symm.sphereHomeomorph r :=
  Homeomorph.ext fun _ ↦ rfl

/-- The identity linear isometry equivalence restricts to `Homeomorph.refl` on
`sphere (0 : E) r`. -/
@[simp, grind =]
theorem sphereHomeomorph_refl (r : ℝ) :
    (_root_.LinearIsometryEquiv.refl R E).sphereHomeomorph r =
      Homeomorph.refl (sphere (0 : E) r) :=
  Homeomorph.ext fun _ ↦ rfl

/-- Restricting linear isometry equivalences to homeomorphisms of `sphere 0 r` commutes with
`trans`. -/
@[simp, grind =]
theorem sphereHomeomorph_trans (e : E ≃ₗᵢ[R] F) (e' : F ≃ₗᵢ[R] G) (r : ℝ) :
    (e.trans e').sphereHomeomorph r =
      (e.sphereHomeomorph r).trans (e'.sphereHomeomorph r) :=
  Homeomorph.ext fun _ ↦ rfl

/-- The homeomorphism of spheres of radius `r` induced by a linear isometry equivalence commutes
with the antipodal map. -/
@[simp, grind =]
theorem sphereHomeomorph_neg (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    e.sphereHomeomorph r (-x) = -(e.sphereHomeomorph r x) :=
  Subtype.ext <| by simp

/-- A linear isometry equivalence of `E` acts on the sphere of radius `r` in `E` by
restriction. -/
instance (priority := 100) instSMulSphere {r : ℝ} : SMul (E ≃ₗᵢ[R] E) (sphere (0 : E) r) :=
  ⟨fun e ↦ e.sphereEquiv r⟩

/-- At radius `1`, `LinearIsometryEquiv.instSMulSphere` agrees with
`LinearIsometryEquiv.instSMulUnitSphere`. -/
theorem instSMulSphere_one :
    (instSMulSphere (R := R) (E := E) (r := 1)) = instSMulUnitSphere :=
  congrArg SMul.mk (funext fun e ↦ DFunLike.coe_fn_eq.mpr (sphereEquiv_one e))

/-- Coercing the action `e • x` on `sphere (0 : E) r` to `E` equals `e x`. -/
@[simp, grind =]
theorem coe_smul_sphere {r : ℝ} (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) r) :
    ((e • x : sphere (0 : E) r) : E) = e x :=
  (rfl)

/-- Applying `LinearIsometryEquiv.sphereEquiv` to a self-equivalence of `E` agrees with its
scalar action on `sphere (0 : E) r`. -/
theorem sphereEquiv_apply_eq_smul {r : ℝ} (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) r) :
    e.sphereEquiv r x = e • x :=
  (rfl)

/-- Applying `LinearIsometryEquiv.sphereIsometryEquiv` to a self-equivalence of `E` agrees with
its scalar action on `sphere (0 : E) r`. -/
theorem sphereIsometryEquiv_apply_eq_smul {r : ℝ} (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) r) :
    e.sphereIsometryEquiv r x = e • x :=
  (rfl)

/-- Applying `LinearIsometryEquiv.sphereHomeomorph` to a self-equivalence of `E` agrees with its
scalar action on `sphere (0 : E) r`. -/
theorem sphereHomeomorph_apply_eq_smul {r : ℝ} (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) r) :
    e.sphereHomeomorph r x = e • x :=
  (rfl)

/-- The group of linear isometry equivalences of `E` acts on every origin-centered sphere
`sphere (0 : E) r` by restriction. -/
instance (priority := 100) instMulActionSphere {r : ℝ} :
    MulAction (E ≃ₗᵢ[R] E) (sphere (0 : E) r) where
  one_smul x := Subtype.ext <| by simp
  mul_smul e e' x := Subtype.ext <| by simp

/-- The group of linear isometry equivalences of `E` acts on every origin-centered sphere
`sphere (0 : E) r` by metric isometries. -/
instance (priority := 100) instIsIsometricSMulSphere {r : ℝ} :
    IsIsometricSMul (E ≃ₗᵢ[R] E) (sphere (0 : E) r) :=
  ⟨fun e ↦ Isometry.of_dist_eq fun x y ↦ by simp [Subtype.dist_eq]⟩

/-- The action of `E ≃ₗᵢ[R] E` on `sphere (0 : E) r` commutes with the antipodal map. -/
@[simp, grind =]
theorem smul_sphere_neg {r : ℝ} (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) r) :
    e • (-x) = -(e • x) :=
  Subtype.ext <| by simp

/-- The action of `E ≃ₗᵢ[R] E` on the unit sphere `sphere (0 : E) 1` commutes with the antipodal
map. -/
@[simp, grind =]
theorem smul_unitSphere_neg (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) 1) :
    e • (-x) = -(e • x) :=
  Subtype.ext <| by simp

end Seminormed

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A `𝕜`-linear isometry equivalence of `E` commutes with the action of the unit scalars of `𝕜`
on every origin-centered sphere `sphere (0 : E) r`. -/
instance (priority := 100) instSMulCommClassSphere {r : ℝ} :
    SMulCommClass (E ≃ₗᵢ[𝕜] E) (sphere (0 : 𝕜) 1) (sphere (0 : E) r) where
  smul_comm e c x := Subtype.ext <| by
    simp only [coe_smul_sphere, TauCeti.Sphere.coe_sphere_smul, map_smul]

end NormedField

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For any two vectors `x` and `y` on the same origin-centered sphere `sphere (0 : E) r` of an
inner product space over `ℝ` or `ℂ`, there exists a `𝕜`-linear isometric self-equivalence sending
`x` to `y`. -/
theorem exists_linearIsometryEquiv_sphere_apply_eq {r : ℝ} {x y : E}
    (hx : x ∈ sphere (0 : E) r) (hy : y ∈ sphere (0 : E) r) :
    ∃ e : E ≃ₗᵢ[𝕜] E, e x = y := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact absurd (mem_sphere_zero_iff_norm.mp hx ▸ norm_nonneg x) (not_le.mpr hr)
  · rw [sphere_zero, Set.mem_singleton_iff] at hx hy
    exact ⟨_root_.LinearIsometryEquiv.refl 𝕜 E, by simp [hx, hy]⟩
  · have hr0 : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
    have hnorm : ∀ {z : E}, z ∈ sphere (0 : E) r → (r : 𝕜)⁻¹ • z ∈ sphere (0 : E) 1 := by
      intro z hz
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hr.ne']
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[𝕜] E)
      (⟨(r : 𝕜)⁻¹ • x, hnorm hx⟩ : sphere (0 : E) 1) ⟨(r : 𝕜)⁻¹ • y, hnorm hy⟩
    refine ⟨e, ?_⟩
    have he' : (r : 𝕜)⁻¹ • e x = (r : 𝕜)⁻¹ • y := by
      simpa only [coe_smul_unitSphere, map_smul] using congrArg Subtype.val he
    rw [← smul_inv_smul₀ hr0 (e x), he', smul_inv_smul₀ hr0]

/-- The linear isometry group of an inner product space over `ℝ` or `ℂ` acts pretransitively on
every origin-centered sphere `sphere (0 : E) r`. -/
instance (priority := 100) isPretransitive_sphere {r : ℝ} :
    MulAction.IsPretransitive (E ≃ₗᵢ[𝕜] E) (sphere (0 : E) r) where
  exists_smul_eq x y := by
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := 𝕜) x.property y.property
    exact ⟨e, Subtype.ext <| by simpa using he⟩

end InnerProduct

end LinearIsometryEquiv

namespace Homeomorph

/-- Radial rescaling homeomorphism between the unit sphere `sphere (0 : E) 1` and the sphere
`sphere (0 : E) r` of positive radius `r > 0`, sending `u` to `r • u` with inverse
`x ↦ r⁻¹ • x`. -/
noncomputable def unitSphereRadial (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) r where
  toFun u := ⟨r • (u : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one]⟩
  invFun x := ⟨r⁻¹ • (x : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere x, inv_mul_cancel₀ hr.ne']⟩
  left_inv u := Subtype.ext <| inv_smul_smul₀ hr.ne' (u : E)
  right_inv x := Subtype.ext <| smul_inv_smul₀ hr.ne' (x : E)
  continuous_toFun := Continuous.subtype_mk (continuous_const.smul continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.smul continuous_subtypeVal) _

/-- Explicit subtype formula for `Homeomorph.unitSphereRadial`. -/
theorem unitSphereRadial_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E) 1) :
    unitSphereRadial E hr u = ⟨r • (u : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere u, mul_one]⟩ :=
  (rfl)

/-- Explicit subtype formula for the inverse of `Homeomorph.unitSphereRadial`. -/
theorem unitSphereRadial_symm_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : sphere (0 : E) r) :
    (unitSphereRadial E hr).symm x = ⟨r⁻¹ • (x : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere x, inv_mul_cancel₀ hr.ne']⟩ :=
  (rfl)

section Radial

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coercing `Homeomorph.unitSphereRadial E hr u` to `E` equals `r • (u : E)`. -/
@[simp, grind =]
theorem coe_unitSphereRadial_apply {r : ℝ} (hr : 0 < r) (u : sphere (0 : E) 1) :
    (unitSphereRadial E hr u : E) = r • (u : E) :=
  (rfl)

/-- Coercing `(Homeomorph.unitSphereRadial E hr).symm x` to `E` equals `r⁻¹ • (x : E)`. -/
@[simp, grind =]
theorem coe_unitSphereRadial_symm_apply {r : ℝ} (hr : 0 < r) (x : sphere (0 : E) r) :
    ((unitSphereRadial E hr).symm x : E) = r⁻¹ • (x : E) :=
  (rfl)

/-- The radial rescaling homeomorphism commutes with the antipodal map. -/
@[simp, grind =]
theorem unitSphereRadial_neg {r : ℝ} (hr : 0 < r) (u : sphere (0 : E) 1) :
    unitSphereRadial E hr (-u) = -(unitSphereRadial E hr u) :=
  Subtype.ext <| by simp [smul_neg]

/-- The inverse radial rescaling homeomorphism commutes with the antipodal map. -/
@[simp, grind =]
theorem unitSphereRadial_symm_neg {r : ℝ} (hr : 0 < r) (x : sphere (0 : E) r) :
    (unitSphereRadial E hr).symm (-x) = -((unitSphereRadial E hr).symm x) :=
  Subtype.ext <| by simp [smul_neg]

/-- The radial rescaling homeomorphism scales ambient chordal distances by `r`. -/
theorem dist_unitSphereRadial {r : ℝ} (hr : 0 < r) (u v : sphere (0 : E) 1) :
    dist (unitSphereRadial E hr u) (unitSphereRadial E hr v) = r * dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_unitSphereRadial_apply, coe_unitSphereRadial_apply,
    dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]

/-- The inverse radial rescaling homeomorphism scales ambient chordal distances by `r⁻¹`. -/
theorem dist_unitSphereRadial_symm {r : ℝ} (hr : 0 < r) (x y : sphere (0 : E) r) :
    dist ((unitSphereRadial E hr).symm x) ((unitSphereRadial E hr).symm y) = r⁻¹ * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_unitSphereRadial_symm_apply,
    coe_unitSphereRadial_symm_apply, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    norm_inv, Real.norm_of_nonneg hr.le]

end Radial

end Homeomorph

namespace LinearMap

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommMonoid F] [Module ℝ F]

/-- Two real linear maps from a normed space `E` into an `ℝ`-module `F` that agree on the sphere of
positive radius `r` are equal everywhere. -/
theorem eq_of_eqOn_sphere {f g : E →ₗ[ℝ] F} {r : ℝ} (hr : 0 < r)
    (h : Set.EqOn f g (sphere (0 : E) r)) : f = g := by
  refine TauCeti.LinearMap.eq_of_eqOn_unitSphere fun u hu ↦ ?_
  have hru : r • u ∈ sphere (0 : E) r := (Homeomorph.unitSphereRadial E hr ⟨u, hu⟩).property
  have hfg : r • f u = r • g u := by simpa only [map_smul] using h hru
  exact smul_right_injective F hr.ne' hfg

/-- Two real linear maps from a normed space `E` into an `ℝ`-module `F` are equal if and only if
they agree on the sphere of positive radius `r`. -/
theorem eq_iff_eqOn_sphere {f g : E →ₗ[ℝ] F} {r : ℝ} (hr : 0 < r) :
    f = g ↔ Set.EqOn f g (sphere (0 : E) r) :=
  ⟨fun h ↦ h ▸ Set.eqOn_refl f _, eq_of_eqOn_sphere hr⟩

end Normed

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)` at any positive radius `r > 0`, the first-coordinate linear
projection takes a nonzero value on `sphere 0 r` (witnessed by `(r, 0)`). -/
theorem exists_mem_sphere_euclideanSpace_fin_two_proj_ne_zero {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
      (EuclideanSpace.proj (0 : Fin 2)).toLinearMap x ≠ 0 := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) r, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    simp [Real.norm_of_nonneg hr.le]
  · simpa using hr.ne'

/-- At radius `r = 0` on `EuclideanSpace ℝ (Fin 2)`, the distinct linear maps `LinearMap.id` and
`0` agree on `sphere 0 0 = {0}`, showing that the positivity hypothesis `0 < r` in
`LinearMap.eq_of_eqOn_sphere` is sharp. -/
theorem eqOn_sphere_zero_euclideanSpace_fin_two_id_zero :
    Set.EqOn (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 0
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 0) ∧
    (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [sphere_zero, Set.mem_singleton_iff] at hx
    simp [hx]
  · have h1 := LinearMap.congr_fun h (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h0 : (1 : ℝ) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h1
    exact one_ne_zero h0

end Witnesses

end LinearMap
