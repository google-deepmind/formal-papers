module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Power

import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Radical Axes of Spheres and Planar Symmetric Frames

Coordinate-free affine theory of the radical axis and radical center of spheres in real Euclidean
affine spaces, together with two-dimensional planar intersection and symmetric-frame reductions:

* **General Euclidean radical axis**: `Sphere.radicalAxis` as an `AffineSubspace ℝ P` covering
  both non-concentric and concentric cases, its inner-product power-difference identity
  `Sphere.power_sub_power_eq`, symmetry, perpendicular-bisector specialization, radical center
  transitivity `Sphere.radicalAxis_inf_le_radicalAxis`, orthogonal direction
  `(ℝ ∙ (s₂.center -ᵥ s₁.center))ᗮ`, the unique base point `Sphere.radicalAxisBasePoint` on the
  line of centers, concentric top/bot dichotomy, and `AffineIsometryEquiv` invariance.
* **Planar lines, symmetric frames, and circle intersections**: unique intersection
  `existsUnique_inter_of_not_parallel_finrank_two` for non-parallel planar lines, canonical
  symmetric coordinate frame `exists_affineIsometryEquiv_centers_symm_xAxis` placing distinct
  centers at `(±d/2, 0)`, existence of two distinct common points
  `Sphere.exists_ne_mem_of_dist_center_lt`, and the explicit planar coordinate formula
  `Sphere.mem_radicalAxis_symm_xAxis_iff`.
* **Non-vacuity witnesses**: intersecting two-circle radical axis witness, empty concentric
  radical axis witness, and three-circle radical center witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EuclideanGeometry.Sphere.radicalAxis`, `EuclideanGeometry.Sphere.radicalAxisBasePoint`,
  `EuclideanGeometry.Sphere.power_sub_power_eq`, `EuclideanGeometry.Sphere.mem_radicalAxis_iff`,
  `EuclideanGeometry.Sphere.mem_radicalAxis_iff_inner`,
  `EuclideanGeometry.Sphere.radicalAxis_eq_perpBisector_of_radius_sq_eq`,
  `EuclideanGeometry.Sphere.existsUnique_mem_radicalAxis_inter_affineSpan_centers`,
  `EuclideanGeometry.Sphere.direction_radicalAxis_of_center_ne`,
  `EuclideanGeometry.Sphere.radicalAxis_inf_le_radicalAxis`.
* `EuclideanGeometry.existsUnique_inter_of_not_parallel_finrank_two`,
  `EuclideanGeometry.exists_affineIsometryEquiv_centers_symm_xAxis`,
  `EuclideanGeometry.Sphere.finrank_direction_radicalAxis_of_center_ne`,
  `EuclideanGeometry.Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne`,
  `EuclideanGeometry.Sphere.exists_ne_mem_of_dist_center_lt`,
  `EuclideanGeometry.Sphere.mem_radicalAxis_symm_xAxis_iff`.
* `EuclideanGeometry.exists_radicalAxis_intersecting_circles_witness`,
  `EuclideanGeometry.exists_radicalAxis_concentric_eq_bot_witness`,
  `EuclideanGeometry.existsUnique_radicalCenter_three_circles_witness`.

## References

* Dina Kamber Hamzić, László Németh, Zenan Šabanac, *Generalisation of an IMO Geometry Problem*,
  arXiv:2408.01071 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Section 1: Radical Axes and Radical Centers in Euclidean Affine Spaces -/

section RadicalAxisGeneral

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

namespace Sphere

/-- Difference of powers with respect to two spheres expressed via the inner product with the
center displacement from the midpoint of the centers. -/
theorem power_sub_power_eq (s₁ s₂ : Sphere P) (p : P) :
    s₁.power p - s₂.power p =
      2 * ⟪p -ᵥ midpoint ℝ s₁.center s₂.center, s₂.center -ᵥ s₁.center⟫ -
        (s₁.radius ^ 2 - s₂.radius ^ 2) := by
  let m := midpoint ℝ s₁.center s₂.center
  let u := m -ᵥ s₁.center
  have hm₂ : m -ᵥ s₂.center = -u := by
    dsimp [u, m]
    rw [midpoint_vsub_right, midpoint_vsub_left, ← neg_vsub_eq_vsub_rev s₂.center s₁.center,
      smul_neg]
  have hc : s₂.center -ᵥ s₁.center = (2 : ℝ) • u := by
    dsimp [u, m]
    rw [midpoint_vsub_left, invOf_eq_inv, smul_smul]
    norm_num
  have hp₁ : p -ᵥ s₁.center = (p -ᵥ m) + u := (vsub_add_vsub_cancel p m s₁.center).symm
  have hp₂ : p -ᵥ s₂.center = (p -ᵥ m) - u := by
    rw [sub_eq_add_neg, ← hm₂, vsub_add_vsub_cancel]
  have hd : dist p s₁.center ^ 2 - dist p s₂.center ^ 2 =
      2 * ⟪p -ᵥ m, s₂.center -ᵥ s₁.center⟫ := by
    rw [dist_eq_norm_vsub V p s₁.center, dist_eq_norm_vsub V p s₂.center, hp₁, hp₂,
      norm_add_sq_real, norm_sub_sq_real, hc, real_inner_smul_right]
    ring
  rw [power, power]
  linarith

/-- The radical axis (power subspace) of two spheres `s₁` and `s₂`: the affine locus of points
whose powers with respect to `s₁` and `s₂` coincide. -/
def radicalAxis (s₁ s₂ : Sphere P) : AffineSubspace ℝ P where
  carrier := {p | s₁.power p = s₂.power p}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change s₁.power p₁ = s₂.power p₁ at hp₁
    change s₁.power p₂ = s₂.power p₂ at hp₂
    change s₁.power p₃ = s₂.power p₃ at hp₃
    change s₁.power (c • (p₁ -ᵥ p₂) +ᵥ p₃) = s₂.power (c • (p₁ -ᵥ p₂) +ᵥ p₃)
    let m := midpoint ℝ s₁.center s₂.center
    let d := s₂.center -ᵥ s₁.center
    have h1 : 2 * ⟪p₁ -ᵥ m, d⟫ = s₁.radius ^ 2 - s₂.radius ^ 2 := by
      linarith [power_sub_power_eq s₁ s₂ p₁]
    have h2 : 2 * ⟪p₂ -ᵥ m, d⟫ = s₁.radius ^ 2 - s₂.radius ^ 2 := by
      linarith [power_sub_power_eq s₁ s₂ p₂]
    have h3 : 2 * ⟪p₃ -ᵥ m, d⟫ = s₁.radius ^ 2 - s₂.radius ^ 2 := by
      linarith [power_sub_power_eq s₁ s₂ p₃]
    have hv : (c • (p₁ -ᵥ p₂) +ᵥ p₃) -ᵥ m = c • ((p₁ -ᵥ m) - (p₂ -ᵥ m)) + (p₃ -ᵥ m) := by
      rw [vadd_vsub_assoc, vsub_sub_vsub_cancel_right]
    have hq := power_sub_power_eq s₁ s₂ (c • (p₁ -ᵥ p₂) +ᵥ p₃)
    change s₁.power (c • (p₁ -ᵥ p₂) +ᵥ p₃) - s₂.power (c • (p₁ -ᵥ p₂) +ᵥ p₃) =
        2 * ⟪(c • (p₁ -ᵥ p₂) +ᵥ p₃) -ᵥ m, d⟫ - (s₁.radius ^ 2 - s₂.radius ^ 2) at hq
    have h12 : ⟪p₁ -ᵥ m, d⟫ - ⟪p₂ -ᵥ m, d⟫ = 0 := by linarith
    rw [hv, inner_add_left, real_inner_smul_left, inner_sub_left, h12, mul_zero, zero_add] at hq
    linarith

/-- Definitional carrier formula for `Sphere.radicalAxis`. -/
theorem radicalAxis_def (s₁ s₂ : Sphere P) :
    (s₁.radicalAxis s₂ : Set P) = {p | s₁.power p = s₂.power p} := by rfl

/-- A point lies on the radical axis of `s₁` and `s₂` if and only if its powers with respect to
`s₁` and `s₂` are equal. -/
@[simp, grind =]
theorem mem_radicalAxis_iff {s₁ s₂ : Sphere P} {p : P} :
    p ∈ s₁.radicalAxis s₂ ↔ s₁.power p = s₂.power p := by rfl

/-- Inner-product equation characterizing membership in the radical axis of two spheres. -/
theorem mem_radicalAxis_iff_inner {s₁ s₂ : Sphere P} {p : P} :
    p ∈ s₁.radicalAxis s₂ ↔
      2 * ⟪p -ᵥ midpoint ℝ s₁.center s₂.center, s₂.center -ᵥ s₁.center⟫ =
        s₁.radius ^ 2 - s₂.radius ^ 2 := by
  rw [mem_radicalAxis_iff, ← sub_eq_zero, power_sub_power_eq, sub_eq_zero]

/-- Symmetry of the radical axis in its two spheres. -/
theorem radicalAxis_comm (s₁ s₂ : Sphere P) : s₁.radicalAxis s₂ = s₂.radicalAxis s₁ := by
  ext p
  simp only [mem_radicalAxis_iff, eq_comm]

/-- The radical axis of a sphere with itself is the whole space. -/
@[simp]
theorem radicalAxis_self (s : Sphere P) : s.radicalAxis s = ⊤ := by
  ext p
  simp

/-- When two spheres have equal squared radii, their radical axis coincides with the
perpendicular bisector of the segment joining their centers. -/
theorem radicalAxis_eq_perpBisector_of_radius_sq_eq {s₁ s₂ : Sphere P}
    (hr : s₁.radius ^ 2 = s₂.radius ^ 2) :
    s₁.radicalAxis s₂ = AffineSubspace.perpBisector s₁.center s₂.center := by
  ext p
  rw [mem_radicalAxis_iff_inner, hr, sub_self, mul_eq_zero, or_iff_right two_ne_zero,
    ← AffineSubspace.mem_perpBisector_iff_inner_eq_zero]

/-- Any point belonging to both spheres lies on their radical axis. -/
theorem mem_radicalAxis_of_mem_of_mem {s₁ s₂ : Sphere P} {p : P} (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) :
    p ∈ s₁.radicalAxis s₂ := by
  rw [mem_radicalAxis_iff, power, power, mem_sphere.mp hp₁, mem_sphere.mp hp₂, sub_self, sub_self]

/-- Any displacement between two points of `s₁.radicalAxis s₂` is orthogonal to the vector
connecting the centers `s₁.center` and `s₂.center`. -/
theorem inner_vsub_centers_eq_zero_of_mem_radicalAxis {s₁ s₂ : Sphere P} {p q : P}
    (hp : p ∈ s₁.radicalAxis s₂) (hq : q ∈ s₁.radicalAxis s₂) :
    ⟪q -ᵥ p, s₂.center -ᵥ s₁.center⟫ = 0 := by
  rw [mem_radicalAxis_iff_inner] at hp hq
  rw [← vsub_sub_vsub_cancel_right q p (midpoint ℝ s₁.center s₂.center), inner_sub_left]
  linarith

/-- The canonical base point of the radical axis of `s₁` and `s₂`, lying on the line of
centers whenever `s₁.center ≠ s₂.center`. -/
noncomputable def radicalAxisBasePoint (s₁ s₂ : Sphere P) : P :=
  ((s₁.radius ^ 2 - s₂.radius ^ 2) / (2 * dist s₁.center s₂.center ^ 2)) •
      (s₂.center -ᵥ s₁.center) +ᵥ
    midpoint ℝ s₁.center s₂.center

/-- Definitional formula for `Sphere.radicalAxisBasePoint`. -/
theorem radicalAxisBasePoint_def (s₁ s₂ : Sphere P) :
    s₁.radicalAxisBasePoint s₂ =
      ((s₁.radius ^ 2 - s₂.radius ^ 2) / (2 * dist s₁.center s₂.center ^ 2)) •
          (s₂.center -ᵥ s₁.center) +ᵥ
        midpoint ℝ s₁.center s₂.center := by rfl

/-- For non-concentric spheres, `radicalAxisBasePoint` lies on the radical axis. -/
theorem radicalAxisBasePoint_mem_radicalAxis {s₁ s₂ : Sphere P} (hc : s₁.center ≠ s₂.center) :
    s₁.radicalAxisBasePoint s₂ ∈ s₁.radicalAxis s₂ := by
  have hd : dist s₁.center s₂.center ≠ 0 := dist_ne_zero.mpr hc
  rw [mem_radicalAxis_iff_inner, radicalAxisBasePoint_def, vadd_vsub, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub' V]
  field_simp [hd]

/-- `radicalAxisBasePoint s₁ s₂` lies on the affine span of the centers `s₁.center` and
`s₂.center`. -/
theorem radicalAxisBasePoint_mem_affineSpan (s₁ s₂ : Sphere P) :
    s₁.radicalAxisBasePoint s₂ ∈ line[ℝ, s₁.center, s₂.center] := by
  have hm : midpoint ℝ s₁.center s₂.center ∈ line[ℝ, s₁.center, s₂.center] :=
    AffineMap.lineMap_mem_affineSpan_pair (⅟(2 : ℝ)) s₁.center s₂.center
  rw [radicalAxisBasePoint_def]
  exact AffineSubspace.smul_vsub_vadd_mem _ _
    (right_mem_affineSpan_pair ℝ s₁.center s₂.center)
    (left_mem_affineSpan_pair ℝ s₁.center s₂.center) hm

/-- For non-concentric spheres, the radical axis meets the line of centers in a unique point,
namely `s₁.radicalAxisBasePoint s₂`. -/
theorem existsUnique_mem_radicalAxis_inter_affineSpan_centers {s₁ s₂ : Sphere P}
    (hc : s₁.center ≠ s₂.center) :
    ∃! p, p ∈ s₁.radicalAxis s₂ ∧ p ∈ line[ℝ, s₁.center, s₂.center] := by
  refine ⟨s₁.radicalAxisBasePoint s₂,
    ⟨radicalAxisBasePoint_mem_radicalAxis hc, radicalAxisBasePoint_mem_affineSpan s₁ s₂⟩, ?_⟩
  rintro p ⟨hp_rad, hp_line⟩
  have hz : p -ᵥ s₁.radicalAxisBasePoint s₂ ∈
      line[ℝ, s₁.center, s₂.center].direction :=
    AffineSubspace.vsub_mem_direction hp_line (radicalAxisBasePoint_mem_affineSpan s₁ s₂)
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hz
  rcases hz with ⟨u, hu⟩
  have horth := inner_vsub_centers_eq_zero_of_mem_radicalAxis
    (radicalAxisBasePoint_mem_radicalAxis hc) hp_rad
  rw [← hu, real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub' V,
    mul_eq_zero] at horth
  rcases horth with rfl | hd
  · rw [zero_smul, eq_comm, vsub_eq_zero_iff_eq] at hu
    exact hu
  · exact False.elim (hc (dist_eq_zero.mp (sq_eq_zero_iff.mp hd)))

/-- For non-concentric spheres, the radical axis is nonempty. -/
theorem radicalAxis_nonempty_of_center_ne {s₁ s₂ : Sphere P} (hc : s₁.center ≠ s₂.center) :
    (s₁.radicalAxis s₂ : Set P).Nonempty :=
  ⟨s₁.radicalAxisBasePoint s₂, radicalAxisBasePoint_mem_radicalAxis hc⟩

/-- For non-concentric spheres, the direction of `s₁.radicalAxis s₂` is the orthogonal complement
of the center-displacement vector `s₂.center -ᵥ s₁.center`. -/
theorem direction_radicalAxis_of_center_ne {s₁ s₂ : Sphere P} (hc : s₁.center ≠ s₂.center) :
    (s₁.radicalAxis s₂).direction = (ℝ ∙ (s₂.center -ᵥ s₁.center))ᗮ := by
  let z := s₁.radicalAxisBasePoint s₂
  have hz : z ∈ s₁.radicalAxis s₂ := radicalAxisBasePoint_mem_radicalAxis hc
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_zero_symm]
  constructor
  · intro hv
    have hvz : v +ᵥ z ∈ s₁.radicalAxis s₂ := AffineSubspace.vadd_mem_of_mem_direction hv hz
    simpa only [vadd_vsub] using inner_vsub_centers_eq_zero_of_mem_radicalAxis hz hvz
  · intro hv
    have hz_in : z ∈ s₁.radicalAxis s₂ := hz
    rw [mem_radicalAxis_iff_inner] at hz_in
    have hvz : v +ᵥ z ∈ s₁.radicalAxis s₂ := by
      rw [mem_radicalAxis_iff_inner, vadd_vsub_assoc, inner_add_left, hv]
      linarith
    simpa only [vadd_vsub] using AffineSubspace.vsub_mem_direction hvz hz

/-- Concentric spheres have radical axis `⊤` if and only if their squared radii coincide. -/
theorem radicalAxis_eq_top_iff_of_center_eq {s₁ s₂ : Sphere P} (hc : s₁.center = s₂.center) :
    s₁.radicalAxis s₂ = ⊤ ↔ s₁.radius ^ 2 = s₂.radius ^ 2 := by
  constructor
  · intro h
    have hp : s₁.center ∈ s₁.radicalAxis s₂ := h ▸ trivial
    rw [mem_radicalAxis_iff_inner, hc, midpoint_self, vsub_self, inner_zero_left, mul_zero,
      eq_comm, sub_eq_zero] at hp
    exact hp
  · intro hr
    ext p
    simp only [AffineSubspace.mem_top, iff_true]
    rw [mem_radicalAxis_iff_inner, hc, hr, midpoint_self, vsub_self, inner_zero_right,
      mul_zero, sub_self]

/-- Concentric spheres have empty radical axis (`⊥`) if and only if their squared radii differ. -/
theorem radicalAxis_eq_bot_iff_of_center_eq {s₁ s₂ : Sphere P} (hc : s₁.center = s₂.center) :
    s₁.radicalAxis s₂ = ⊥ ↔ s₁.radius ^ 2 ≠ s₂.radius ^ 2 := by
  constructor
  · intro h hr
    have hp : s₁.center ∈ (⊥ : AffineSubspace ℝ P) := by
      rw [← h, mem_radicalAxis_iff_inner, hc, hr]
      simp [midpoint_self]
    exact AffineSubspace.notMem_bot _ _ s₁.center hp
  · intro hr
    rw [← AffineSubspace.coe_eq_bot_iff, Set.eq_empty_iff_forall_notMem]
    intro p hp
    change p ∈ s₁.radicalAxis s₂ at hp
    rw [mem_radicalAxis_iff_inner, hc, vsub_self, inner_zero_right, mul_zero,
      eq_comm, sub_eq_zero] at hp
    exact hr hp

/-- Radical center transitivity: the intersection of two pairwise radical axes of three spheres
lies in the third pairwise radical axis. -/
theorem radicalAxis_inf_le_radicalAxis (s₁ s₂ s₃ : Sphere P) :
    s₁.radicalAxis s₂ ⊓ s₂.radicalAxis s₃ ≤ s₁.radicalAxis s₃ := by
  intro p hp
  rw [AffineSubspace.mem_inf_iff, mem_radicalAxis_iff, mem_radicalAxis_iff] at hp
  exact mem_radicalAxis_iff.mpr (hp.1.trans hp.2)

section IsometryTransport

variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- Affine isometries preserve sphere powers. -/
@[simp]
theorem power_map_eq (e : P ≃ᵃⁱ[ℝ] P₂) (s : Sphere P) (p : P) :
    Sphere.power ⟨e s.center, s.radius⟩ (e p) = s.power p := by
  simp [power, e.dist_map]

/-- Membership in a mapped radical axis corresponds to membership in the original radical axis. -/
theorem mem_map_radicalAxis_iff (e : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ : Sphere P) (q : P₂) :
    q ∈ (s₁.radicalAxis s₂).map e.toAffineMap ↔
      e.symm q ∈ s₁.radicalAxis s₂ := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    change e.symm (e p) ∈ s₁.radicalAxis s₂
    rw [AffineIsometryEquiv.symm_apply_apply]
    exact hp
  · intro h
    exact ⟨e.symm q, h, e.apply_symm_apply q⟩

/-- An affine isometry equivalence maps the radical axis of `s₁` and `s₂` onto the radical axis
of their image spheres. -/
theorem radicalAxis_map_sphere (e : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ : Sphere P) :
    (s₁.radicalAxis s₂).map e.toAffineMap =
      Sphere.radicalAxis ⟨e s₁.center, s₁.radius⟩ ⟨e s₂.center, s₂.radius⟩ := by
  ext q
  rw [mem_map_radicalAxis_iff, mem_radicalAxis_iff, mem_radicalAxis_iff]
  have h₁ : Sphere.power ⟨e s₁.center, s₁.radius⟩ q = s₁.power (e.symm q) := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using power_map_eq e s₁ (e.symm q)
  have h₂ : Sphere.power ⟨e s₂.center, s₂.radius⟩ q = s₂.power (e.symm q) := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using power_map_eq e s₂ (e.symm q)
  rw [h₁, h₂]

end IsometryTransport

end Sphere

end RadicalAxisGeneral

/-! ### Section 2: Planar Lines, Circle Intersections, and Symmetric Frames -/

section PlanarLines

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
  [Fact (Module.finrank ℝ V = 2)]

/-- Two nonempty one-dimensional affine subspaces in a two-dimensional affine space that are not
parallel intersect in a unique point. -/
theorem existsUnique_inter_of_not_parallel_finrank_two {L₁ L₂ : AffineSubspace ℝ P}
    (h₁ne : (L₁ : Set P).Nonempty) (h₂ne : (L₂ : Set P).Nonempty)
    (h₁dim : Module.finrank ℝ L₁.direction = 1) (h₂dim : Module.finrank ℝ L₂.direction = 1)
    (hpar : ¬ L₁ ∥ L₂) : ∃! p, p ∈ L₁ ∧ p ∈ L₂ := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have h₁bot : L₁ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot L₁).mp h₁ne
  have h₂bot : L₂ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot L₂).mp h₂ne
  have hdir_ne : L₁.direction ≠ L₂.direction := by
    intro hdir
    exact hpar (AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr
      ⟨hdir, iff_of_false h₁bot h₂bot⟩)
  have hinf_bot : L₁.direction ⊓ L₂.direction = ⊥ := by
    by_contra hne
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpos : 0 < Module.finrank ℝ (L₁.direction ⊓ L₂.direction : Submodule ℝ V) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨w, hw⟩, 0, by simpa using hw0⟩⟩
    have hle₁ : Module.finrank ℝ (L₁.direction ⊓ L₂.direction : Submodule ℝ V) ≤ 1 := by
      rw [← h₁dim]
      exact Submodule.finrank_mono inf_le_left
    have hfin1 : Module.finrank ℝ (L₁.direction ⊓ L₂.direction : Submodule ℝ V) = 1 := by omega
    have h₁eq : L₁.direction ⊓ L₂.direction = L₁.direction :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hfin1.trans h₁dim.symm)
    have h₂eq : L₁.direction ⊓ L₂.direction = L₂.direction :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hfin1.trans h₂dim.symm)
    exact hdir_ne (h₁eq.symm.trans h₂eq)
  have hsup_top : L₁.direction ⊔ L₂.direction = ⊤ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.direction L₂.direction
    rw [h₁dim, h₂dim, hinf_bot, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq (hsum.trans (Fact.out : Module.finrank ℝ V = 2).symm)
  rcases h₁ne with ⟨p₁, hp₁⟩
  rcases h₂ne with ⟨p₂, hp₂⟩
  have hmem_sup : p₂ -ᵥ p₁ ∈ L₁.direction ⊔ L₂.direction := hsup_top.symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem_sup with ⟨v₁, hv₁, v₂, hv₂, hv⟩
  refine ⟨v₁ +ᵥ p₁, ⟨AffineSubspace.vadd_mem_of_mem_direction hv₁ hp₁, ?_⟩, ?_⟩
  · have hv₂' : (v₁ +ᵥ p₁) -ᵥ p₂ = -v₂ := by
      calc
        (v₁ +ᵥ p₁) -ᵥ p₂ = v₁ + (p₁ -ᵥ p₂) := vadd_vsub_assoc _ _ _
        _ = v₁ - (p₂ -ᵥ p₁) := by rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev]
        _ = v₁ - (v₁ + v₂) := by rw [hv]
        _ = -v₂ := by abel
    have hmem_neg : -v₂ ∈ L₂.direction := Submodule.neg_mem _ hv₂
    rw [← hv₂'] at hmem_neg
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp₂ _).mp hmem_neg
  · rintro q ⟨hq₁, hq₂⟩
    have hd₁ : q -ᵥ (v₁ +ᵥ p₁) ∈ L₁.direction :=
      AffineSubspace.vsub_mem_direction hq₁ (AffineSubspace.vadd_mem_of_mem_direction hv₁ hp₁)
    have hp_in_L₂ : v₁ +ᵥ p₁ ∈ L₂ := by
      have hv₂' : (v₁ +ᵥ p₁) -ᵥ p₂ = -v₂ := by
        calc
          (v₁ +ᵥ p₁) -ᵥ p₂ = v₁ + (p₁ -ᵥ p₂) := vadd_vsub_assoc _ _ _
          _ = v₁ - (p₂ -ᵥ p₁) := by rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev]
          _ = v₁ - (v₁ + v₂) := by rw [hv]
          _ = -v₂ := by abel
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp₂ _).mp
        (hv₂' ▸ Submodule.neg_mem _ hv₂)
    have hd₂ : q -ᵥ (v₁ +ᵥ p₁) ∈ L₂.direction :=
      AffineSubspace.vsub_mem_direction hq₂ hp_in_L₂
    have hbot : q -ᵥ (v₁ +ᵥ p₁) ∈ (⊥ : Submodule ℝ V) := hinf_bot ▸ ⟨hd₁, hd₂⟩
    exact vsub_eq_zero_iff_eq.mp ((Submodule.mem_bot _).mp hbot)

end PlanarLines

section PlanarFrames

/-- Given two distinct points `c₁ ≠ c₂` in a Euclidean plane, there is an affine isometry
equivalence `e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `c₁` to `(-d/2, 0)` and `c₂` to
`(d/2, 0)`, where `d = dist c₁ c₂`. -/
theorem exists_affineIsometryEquiv_centers_symm_xAxis (V : Type*) {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] {c₁ c₂ : P} (hc : c₁ ≠ c₂) :
    ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e c₁ = WithLp.toLp 2 ![-(dist c₁ c₂ / 2), 0] ∧
      e c₂ = WithLp.toLp 2 ![dist c₁ c₂ / 2, 0] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  let d := dist c₁ c₂
  have hd_pos : 0 < d := dist_pos.mpr hc
  let u₀ : V := d⁻¹ • (c₂ -ᵥ c₁)
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀, d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm_vsub' V,
      inv_mul_cancel₀ hd_pos.ne']
  let v : Fin 2 → V := ![u₀, 0]
  have hv_orth : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases Set.mem_singleton_iff.mp hi with rfl
    rcases Set.mem_singleton_iff.mp hj with rfl
    simp [v, u₀, inner_self_eq_norm_sq_to_K, hu₀]
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 2) := by
    simpa only [Fintype.card_fin] using (Fact.out : Module.finrank ℝ V = 2)
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀ : b 0 = u₀ := by simpa [v] using hb 0 (Set.mem_singleton 0)
  let m := midpoint ℝ c₁ c₂
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ m).symm.trans b.repr.toAffineIsometryEquiv
  refine ⟨e, ?_, ?_⟩
  · ext i
    have hm₁ : c₁ -ᵥ m = -(d / 2) • b 0 := by
      rw [hb₀]
      calc
        c₁ -ᵥ midpoint ℝ c₁ c₂ = (2⁻¹ : ℝ) • (c₁ -ᵥ c₂) := by
          rw [left_vsub_midpoint, invOf_eq_inv]
        _ = (2⁻¹ : ℝ) • -(c₂ -ᵥ c₁) := by rw [neg_vsub_eq_vsub_rev]
        _ = -(d / 2) • (d⁻¹ • (c₂ -ᵥ c₁)) := by
          rw [smul_neg, ← neg_smul, smul_smul]
          congr 1
          field_simp [hd_pos.ne']
    have he₁ : e c₁ = b.repr (c₁ -ᵥ m) := rfl
    rw [he₁, hm₁, map_smul, OrthonormalBasis.repr_self]
    fin_cases i <;> simp [d, PiLp.smul_apply]
  · ext i
    have hm₂ : c₂ -ᵥ m = (d / 2) • b 0 := by
      rw [hb₀]
      calc
        c₂ -ᵥ midpoint ℝ c₁ c₂ = (2⁻¹ : ℝ) • (c₂ -ᵥ c₁) := by
          rw [right_vsub_midpoint, invOf_eq_inv]
        _ = (d / 2) • (d⁻¹ • (c₂ -ᵥ c₁)) := by
          rw [smul_smul]
          congr 1
          field_simp [hd_pos.ne']
    have he₂ : e c₂ = b.repr (c₂ -ᵥ m) := rfl
    rw [he₂, hm₂, map_smul, OrthonormalBasis.repr_self]
    fin_cases i <;> simp [d, PiLp.smul_apply]

end PlanarFrames

section PlanarCircles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [hdim : Fact (Module.finrank ℝ V = 2)]

namespace Sphere

/-- In a Euclidean plane, the radical axis of two non-concentric spheres is one-dimensional. -/
theorem finrank_direction_radicalAxis_of_center_ne {s₁ s₂ : Sphere P} (hc : s₁.center ≠ s₂.center) :
    Module.finrank ℝ (s₁.radicalAxis s₂).direction = 1 := by
  rw [direction_radicalAxis_of_center_ne hc]
  exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr hc.symm)

/-- In a Euclidean plane, if two distinct points `x ≠ y` lie on both non-concentric spheres `s₁`
and `s₂`, then their radical axis equals `line[ℝ, x, y]`. -/
theorem radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne {s₁ s₂ : Sphere P}
    (hc : s₁.center ≠ s₂.center) {x y : P} (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) (hy₁ : y ∈ s₁)
    (hy₂ : y ∈ s₂) (hxy : x ≠ y) :
    s₁.radicalAxis s₂ = line[ℝ, x, y] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hx_rad : x ∈ s₁.radicalAxis s₂ := mem_radicalAxis_of_mem_of_mem hx₁ hx₂
  have hy_rad : y ∈ s₁.radicalAxis s₂ := mem_radicalAxis_of_mem_of_mem hy₁ hy₂
  have hle : line[ℝ, x, y] ≤ s₁.radicalAxis s₂ := by
    rw [affineSpan_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hx_rad
    · exact hy_rad
  have hfin_line : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hxy.symm)]
  have hdir : (line[ℝ, x, y]).direction = (s₁.radicalAxis s₂).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      (hfin_line.trans (finrank_direction_radicalAxis_of_center_ne hc).symm)
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle).symm

end Sphere

end PlanarCircles

section PlanarCircleCoords

namespace Sphere

/-- In a Euclidean plane, two spheres with nonnegative radii `r₁, r₂` satisfying
`|r₁ - r₂| < dist s₁.center s₂.center < r₁ + r₂` intersect in at least two distinct points. -/
theorem exists_ne_mem_of_dist_center_lt (V : Type*) {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] {s₁ s₂ : Sphere P} (hr₁ : 0 ≤ s₁.radius)
    (hr₂ : 0 ≤ s₂.radius) (hlo : |s₁.radius - s₂.radius| < dist s₁.center s₂.center)
    (hhi : dist s₁.center s₂.center < s₁.radius + s₂.radius) :
    ∃ x y, x ≠ y ∧ x ∈ s₁ ∧ x ∈ s₂ ∧ y ∈ s₁ ∧ y ∈ s₂ := by
  have hd_pos : 0 < dist s₁.center s₂.center := lt_of_le_of_lt (abs_nonneg _) hlo
  have hc : s₁.center ≠ s₂.center := dist_pos.mp hd_pos
  obtain ⟨e, -, -⟩ := exists_affineIsometryEquiv_centers_symm_xAxis V hc
  let c₁ := e s₁.center
  let c₂ := e s₂.center
  have hdist : dist c₁ c₂ = dist s₁.center s₂.center := e.dist_map _ _
  have hne_c : c₁ ≠ c₂ := by rwa [ne_eq, e.injective.eq_iff]
  have hlo' : |s₁.radius - s₂.radius| < dist c₁ c₂ := hdist ▸ hlo
  have hhi' : dist c₁ c₂ < s₁.radius + s₂.radius := hdist ▸ hhi
  let y₁ := circleInterPos c₁ c₂ s₁.radius s₂.radius
  let y₂ := circleInterNeg c₁ c₂ s₁.radius s₂.radius
  have hy₁₁ : dist y₁ c₁ = s₁.radius :=
    dist_circleInterPos_left hne_c hr₁ hr₂ hlo'.le hhi'.le
  have hy₁₂ : dist y₁ c₂ = s₂.radius :=
    dist_circleInterPos_right hne_c hr₁ hr₂ hlo'.le hhi'.le
  have hy₂₁ : dist y₂ c₁ = s₁.radius :=
    dist_circleInterNeg_left hne_c hr₁ hr₂ hlo'.le hhi'.le
  have hy₂₂ : dist y₂ c₂ = s₂.radius :=
    dist_circleInterNeg_right hne_c hr₁ hr₂ hlo'.le hhi'.le
  have hdisc_pos :
      0 < s₁.radius ^ 2 -
        ((dist c₁ c₂ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) / (2 * dist c₁ c₂)) ^ 2 := by
    have hd' : 0 < dist c₁ c₂ := hdist ▸ hd_pos
    have h1 : 0 < (s₁.radius + s₂.radius) ^ 2 - dist c₁ c₂ ^ 2 := by nlinarith
    have h2 : 0 < dist c₁ c₂ ^ 2 - (s₁.radius - s₂.radius) ^ 2 := by
      have : (s₁.radius - s₂.radius) ^ 2 < dist c₁ c₂ ^ 2 := by
        rw [← sq_abs (s₁.radius - s₂.radius)]
        nlinarith [abs_nonneg (s₁.radius - s₂.radius)]
      linarith
    have hid :
        4 * dist c₁ c₂ ^ 2 * (s₁.radius ^ 2 -
          ((dist c₁ c₂ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) / (2 * dist c₁ c₂)) ^ 2) =
          ((s₁.radius + s₂.radius) ^ 2 - dist c₁ c₂ ^ 2) *
            (dist c₁ c₂ ^ 2 - (s₁.radius - s₂.radius) ^ 2) := by
      field_simp [hd'.ne']
      ring
    nlinarith [mul_pos h1 h2, sq_pos_of_pos hd']
  have hcross₁ : 0 < planarCross (c₂ - c₁) (y₁ - c₁) := by
    rw [planarCross_circleInterPos hne_c]
    exact mul_pos (hdist ▸ hd_pos) (Real.sqrt_pos.mpr (lt_of_lt_of_le hdisc_pos (le_max_right 0 _)))
  have hcross₂ : planarCross (c₂ - c₁) (y₂ - c₁) < 0 := by
    rw [planarCross_circleInterNeg hne_c]
    exact neg_neg_of_pos (mul_pos (hdist ▸ hd_pos)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le hdisc_pos (le_max_right 0 _))))
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by linarith [h ▸ hcross₁]
  refine ⟨e.symm y₁, e.symm y₂, fun h ↦ hy_ne (e.symm.injective h), ?_, ?_, ?_, ?_⟩
  · simpa only [mem_sphere, ← e.dist_map (e.symm y₁) s₁.center,
      AffineIsometryEquiv.apply_symm_apply] using hy₁₁
  · simpa only [mem_sphere, ← e.dist_map (e.symm y₁) s₂.center,
      AffineIsometryEquiv.apply_symm_apply] using hy₁₂
  · simpa only [mem_sphere, ← e.dist_map (e.symm y₂) s₁.center,
      AffineIsometryEquiv.apply_symm_apply] using hy₂₁
  · simpa only [mem_sphere, ← e.dist_map (e.symm y₂) s₂.center,
      AffineIsometryEquiv.apply_symm_apply] using hy₂₂

/-- Explicit planar coordinate characterization of the radical axis of two circles centered
symmetrically at `(-a, 0)` and `(a, 0)` with `a ≠ 0`. -/
theorem mem_radicalAxis_symm_xAxis_iff {a r₁ r₂ : ℝ} (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (⟨WithLp.toLp 2 ![-a, 0], r₁⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).radicalAxis
        ⟨WithLp.toLp 2 ![a, 0], r₂⟩ ↔
      x 0 = (r₁ ^ 2 - r₂ ^ 2) / (4 * a) := by
  have hdist₁ : dist x (WithLp.toLp 2 ![-a, 0]) ^ 2 = (x 0 + a) ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hdist₂ : dist x (WithLp.toLp 2 ![a, 0]) ^ 2 = (x 0 - a) ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [mem_radicalAxis_iff, power, power, hdist₁, hdist₂]
  constructor
  · intro h
    have h4 : 4 * a * x 0 = r₁ ^ 2 - r₂ ^ 2 := by linarith
    field_simp [ha]
    linarith
  · intro hx
    have h4 : 4 * a * x 0 = r₁ ^ 2 - r₂ ^ 2 := by
      rw [hx]
      field_simp [ha]
    linarith

end Sphere

end PlanarCircleCoords

/-! ### Section 3: Non-Vacuity Witnesses on the Euclidean Plane -/

section PlanarWitnesses

/-- Intersecting circles centered at `(-1, 0)` and `(1, 0)` of radius `2` share the two distinct
points `(0, ±√3)`, and their radical axis is the line `x 0 = 0`. -/
theorem exists_radicalAxis_intersecting_circles_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-1, 0], 2⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 2⟩
    ∃ x y, x ≠ y ∧ x ∈ s₁ ∧ x ∈ s₂ ∧ y ∈ s₁ ∧ y ∈ s₂ ∧
      s₁.radicalAxis s₂ = line[ℝ, x, y] ∧
      ∀ z, z ∈ s₁.radicalAxis s₂ ↔ z 0 = 0 := by
  let s₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-1, 0], 2⟩
  let s₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 2⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt 3]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -Real.sqrt 3]
  have hx₁ : x ∈ s₁ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [x, s₁, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hx₂ : x ∈ s₂ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [x, s₂, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hy₁ : y ∈ s₁ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [y, s₁, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hy₂ : y ∈ s₂ := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [y, s₂, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hxy : x ≠ y := by
    intro h
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [x, y, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hc : s₁.center ≠ s₂.center := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [s₁, s₂, Matrix.cons_val_zero] at h0
    norm_num at h0
  refine ⟨x, y, hxy, hx₁, hx₂, hy₁, hy₂,
    Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne (hdim := ⟨finrank_euclideanSpace_fin⟩)
      hc hx₁ hx₂ hy₁ hy₂ hxy,
    fun z ↦ ?_⟩
  simpa [s₁, s₂] using Sphere.mem_radicalAxis_symm_xAxis_iff (one_ne_zero) (r₁ := 2) (r₂ := 2) z

/-- Concentric circles of distinct radii `1` and `2` centered at `(0, 0)` have empty radical axis.
-/
theorem exists_radicalAxis_concentric_eq_bot_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 2⟩
    s₁.radicalAxis s₂ = ⊥ :=
  (Sphere.radicalAxis_eq_bot_iff_of_center_eq (s₁ := ⟨WithLp.toLp 2 ![0, 0], 1⟩)
    (s₂ := ⟨WithLp.toLp 2 ![0, 0], 2⟩) rfl).mpr (by norm_num)

/-- Three circles centered at `(-1, 0)`, `(1, 0)`, and `(0, 1)` with radii `2`, `2`, and `1`
admit the unique radical center `(0, 3/2)` with common power `-3/4`. -/
theorem existsUnique_radicalCenter_three_circles_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-1, 0], 2⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 2⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 1], 1⟩
    ∃! z, z ∈ s₁.radicalAxis s₂ ∧ z ∈ s₂.radicalAxis s₃ ∧ z ∈ s₁.radicalAxis s₃ ∧
      s₁.power z = -(3 / 4) ∧ s₂.power z = -(3 / 4) ∧ s₃.power z = -(3 / 4) := by
  let s₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-1, 0], 2⟩
  let s₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 2⟩
  let s₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 1], 1⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (3 / 2 : ℝ)]
  have hp₁ : s₁.power z₀ = -(3 / 4) := by
    rw [Sphere.power, EuclideanSpace.dist_sq_eq]
    simp [s₁, z₀, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hp₂ : s₂.power z₀ = -(3 / 4) := by
    rw [Sphere.power, EuclideanSpace.dist_sq_eq]
    simp [s₂, z₀, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hp₃ : s₃.power z₀ = -(3 / 4) := by
    rw [Sphere.power, EuclideanSpace.dist_sq_eq]
    simp [s₃, z₀, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  refine ⟨z₀, ⟨?_, ?_, ?_, hp₁, hp₂, hp₃⟩, ?_⟩
  · rw [Sphere.mem_radicalAxis_iff, hp₁, hp₂]
  · rw [Sphere.mem_radicalAxis_iff, hp₂, hp₃]
  · rw [Sphere.mem_radicalAxis_iff, hp₁, hp₃]
  · rintro z ⟨hz₁₂, hz₂₃, -⟩
    have hx : z 0 = 0 := by
      simpa [s₁, s₂] using (Sphere.mem_radicalAxis_symm_xAxis_iff one_ne_zero z).mp hz₁₂
    rw [Sphere.mem_radicalAxis_iff, Sphere.power, Sphere.power,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hz₂₃
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hx, Real.dist_eq,
      sq_abs] at hz₂₃
    have hy : z 1 = 3 / 2 := by linarith
    ext i
    fin_cases i <;> simp [z₀, hx, hy]

end PlanarWitnesses

end EuclideanGeometry
