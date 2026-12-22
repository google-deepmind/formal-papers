module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Sphere.SecondInter

/-!
# Concyclic Point Sets, Cyclic Quadrilaterals, and Sphere Inversion

Foundational coordinate-free theory of concyclic point sets, cyclic quadrilateral opposite-angle
relations, and sphere inversion in real Euclidean affine spaces in the `EuclideanGeometry`
namespace, extending Mathlib's `EuclideanGeometry.Concyclic` and `EuclideanGeometry.inversion`:

* **Concyclicity (`EuclideanGeometry.Concyclic`)**: affine-subspace criterion
  `concyclic_of_subset_sphere_of_le`, circumsphere center placement inside the affine span
  `Concyclic.exists_sphere_center_mem`, `concyclic_triple`, `AffineIsometry` invariance
  `Concyclic.map_affineIsometry` and `Concyclic.map`, two-circle intersection bound
  `eq_or_eq_of_mem_circle_inter`, and perpendicular-bisector characterizations of four concyclic
  points `concyclic_four_iff` and `concyclic_four_iff_of_not_collinear`.
* **Cyclic quadrilateral angles**: opposite-angle sum `cyclicQuad_opposite_angles_add_eq_pi`,
  normalized chord inner-product characterization `cyclicQuad_opposite_inner_add_eq_zero`,
  diagonal-intersection form `cyclicQuad_opposite_angles_add_eq_pi_of_sbtw`, and same-side
  inscribed-angle equality `cyclicQuad_same_side_angles_eq`.
* **Sphere inversion (`EuclideanGeometry.inversion`)**: collinearity of punctured circles through
  the inversion center `collinear_inversion_sdiff_of_mem` and
  `collinear_inversion_sdiff_of_mem_sphere`, and preservation of concyclicity away from the center
  `concyclic_inversion_of_notMem` and `concyclic_inversion_of_notMem_affineSpan`.

## Main declarations

* `EuclideanGeometry.concyclic_of_subset_sphere_of_le`,
  `EuclideanGeometry.Concyclic.exists_sphere_center_mem`,
  `EuclideanGeometry.concyclic_triple`,
  `EuclideanGeometry.Concyclic.map_affineIsometry`, `EuclideanGeometry.Concyclic.map`,
  `EuclideanGeometry.not_collinear_of_mem_sphere_of_pairwise_ne`,
  `EuclideanGeometry.eq_or_eq_of_mem_circle_inter`,
  `EuclideanGeometry.concyclic_four_iff`,
  `EuclideanGeometry.concyclic_four_iff_of_not_collinear`.
* `EuclideanGeometry.angle_add_angle_eq_pi_iff_inner_unit_add_eq_zero`,
  `EuclideanGeometry.cyclicQuad_opposite_angles_add_eq_pi`,
  `EuclideanGeometry.cyclicQuad_opposite_inner_add_eq_zero`,
  `EuclideanGeometry.cyclicQuad_opposite_angles_add_eq_pi_of_sbtw`,
  `EuclideanGeometry.cyclicQuad_same_side_angles_eq`.
* `EuclideanGeometry.collinear_inversion_sdiff_of_mem_sphere`,
  `EuclideanGeometry.collinear_inversion_sdiff_of_mem`,
  `EuclideanGeometry.concyclic_inversion_of_notMem`,
  `EuclideanGeometry.concyclic_inversion_of_notMem_affineSpan`.

## References

* Adam Doliwa, *Bäcklund transformations as integrable discretization. The geometric approach*,
  arXiv:2308.15959 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set AffineSubspace
open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Concyclic Point Sets -/

/-- A subset of a sphere lying inside an affine subspace of dimension at most `2` is
concyclic. -/
theorem concyclic_of_subset_sphere_of_le {S : Set P} {c : P} {R : ℝ}
    {pl : AffineSubspace ℝ P} [FiniteDimensional ℝ pl.direction]
    (hS : S ⊆ Metric.sphere c R) (hpl : S ⊆ (pl : Set P))
    (hdim : Module.finrank ℝ pl.direction ≤ 2) :
    Concyclic S := by
  have hle : vectorSpan ℝ S ≤ pl.direction :=
    (direction_affineSpan ℝ S).symm ▸ AffineSubspace.direction_le (affineSpan_le.2 hpl)
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := Submodule.finiteDimensional_of_le hle
  exact ⟨(cospherical_def S).2 ⟨c, R, hS⟩,
    coplanar_iff_finrank_le_two.2 ((Submodule.finrank_mono hle).trans hdim)⟩

/-- Projecting any point `c` orthogonally onto the affine span of a nonempty finite-dimensional
subset yields a point in that affine span satisfying the Pythagorean identity. -/
private lemma exists_proj_mem_pythagoras {S : Set P} (hne : S.Nonempty) (c : P)
    (hfd : FiniteDimensional ℝ (vectorSpan ℝ S)) :
    ∃ c' ∈ affineSpan ℝ S, ∀ y ∈ affineSpan ℝ S,
      dist y c ^ 2 = dist y c' ^ 2 + dist c' c ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K : Submodule ℝ V := vectorSpan ℝ S
  have : FiniteDimensional ℝ K := hfd
  let c' : P := K.starProjection (c -ᵥ x₀) +ᵥ x₀
  have hc'_mem : c' ∈ affineSpan ℝ S :=
    AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ S).symm ▸ Submodule.starProjection_apply_mem K (c -ᵥ x₀))
      (mem_affineSpan ℝ hx₀)
  refine ⟨c', hc'_mem, fun y hy ↦ ?_⟩
  have hy_mem : y -ᵥ c' ∈ K := by
    change y -ᵥ c' ∈ vectorSpan ℝ S
    exact (direction_affineSpan ℝ S).symm ▸ vsub_mem_direction hy hc'_mem
  have hinner : ⟪y -ᵥ c', c' -ᵥ c⟫ = 0 := by
    have hc_eq : c -ᵥ c' = (c -ᵥ x₀) - K.starProjection (c -ᵥ x₀) := by
      dsimp [c']; rw [vsub_vadd_eq_vsub_sub]
    rw [← neg_vsub_eq_vsub_rev c c', inner_neg_right, real_inner_comm, hc_eq,
      Submodule.starProjection_inner_eq_zero (c -ᵥ x₀) (y -ᵥ c') hy_mem, neg_zero]
  rw [dist_eq_norm_vsub V y c, dist_eq_norm_vsub V y c', dist_eq_norm_vsub V c' c,
    ← vsub_add_vsub_cancel y c' c, norm_add_sq_real, hinner, mul_zero, add_zero]

/-- A nonempty concyclic set admits a circumsphere whose center lies in its affine span. -/
theorem Concyclic.exists_sphere_center_mem {S : Set P} (hne : S.Nonempty)
    (h : Concyclic S) :
    ∃ s : Sphere P, s.center ∈ affineSpan ℝ S ∧ S ⊆ (s : Set P) := by
  obtain ⟨c, R, hS⟩ := (cospherical_def S).1 h.Cospherical
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := h.Coplanar.finiteDimensional_vectorSpan
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨c', hc', hpyth⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ c hfd
  refine ⟨⟨c', dist x₀ c'⟩, hc', fun x hx ↦ ?_⟩
  rw [Sphere.mem_coe, mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  change dist x c' ^ 2 = dist x₀ c' ^ 2
  have hx_eq := hpyth x (mem_affineSpan ℝ hx)
  have hx₀_eq := hpyth x₀ (mem_affineSpan ℝ hx₀)
  rw [hS x hx] at hx_eq
  rw [hS x₀ hx₀] at hx₀_eq
  linarith

private lemma range_vec3_eq {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Three non-collinear points are concyclic. -/
theorem concyclic_triple {p₁ p₂ p₃ : P} (h : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set P)) :
    Concyclic ({p₁, p₂, p₃} : Set P) := by
  have hind : AffineIndependent ℝ ![p₁, p₂, p₃] := affineIndependent_iff_not_collinear_set.2 h
  let t : Affine.Triangle ℝ P := ⟨![p₁, p₂, p₃], hind⟩
  have hsub : ({p₁, p₂, p₃} : Set P) ⊆ (t.circumsphere : Set P) := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact t.mem_circumsphere 0
    · exact t.mem_circumsphere 1
    · exact t.mem_circumsphere 2
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P)) :=
    finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hle : Module.finrank ℝ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P)) ≤ 2 := by
    rw [← range_vec3_eq p₁ p₂ p₃, hind.finrank_vectorSpan (Fintype.card_fin 3)]
  exact ⟨(cospherical_def _).2 ⟨t.circumsphere.center, t.circumsphere.radius, hsub⟩,
    coplanar_iff_finrank_le_two.2 hle⟩

/-- Invariance of `Concyclic` under an `AffineIsometry`. -/
theorem Concyclic.map_affineIsometry {V₂ P₂ : Type*} [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (f : P →ᵃⁱ[ℝ] P₂) {S : Set P} (h : Concyclic S) :
    Concyclic (f '' S) := by
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := h.Coplanar.finiteDimensional_vectorSpan
  have hdim : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 :=
    coplanar_iff_finrank_le_two.1 h.Coplanar
  have hspan : vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f.linearIsometry.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_vsub, LinearIsometry.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, f.map_vsub x y⟩
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (f.map_vsub x y).symm⟩
  have hfd_img : FiniteDimensional ℝ (vectorSpan ℝ (f '' S)) := by
    rw [hspan]
    exact Module.Finite.map _ _
  have hfin_img : Module.finrank ℝ (vectorSpan ℝ (f '' S)) ≤ 2 := by
    rw [hspan]
    exact (Submodule.finrank_map_le _ _).trans hdim
  exact ⟨f.isometry.cospherical h.Cospherical, coplanar_iff_finrank_le_two.2 hfin_img⟩

/-- Invariance of `Concyclic` under an `AffineIsometryEquiv`. -/
theorem Concyclic.map {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (f : P ≃ᵃⁱ[ℝ] P₂) {S : Set P} (h : Concyclic S) :
    Concyclic (f '' S) :=
  h.map_affineIsometry f.toAffineIsometry

/-- Three pairwise distinct points lying on a sphere are not collinear. -/
theorem not_collinear_of_mem_sphere_of_pairwise_ne {s : Sphere P} {p₁ p₂ p₃ : P}
    (hp₁ : p₁ ∈ s) (hp₂ : p₂ ∈ s) (hp₃ : p₃ ∈ s)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set P) := by
  intro hcol
  have hp₃_mem : p₃ ∈ AffineSubspace.mk' p₁ (ℝ ∙ (p₂ -ᵥ p₁)) := by
    have hmem : p₃ ∈ line[ℝ, p₁, p₂] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h₁₂
    have heq : AffineSubspace.mk' p₁ (ℝ ∙ (p₂ -ᵥ p₁)) = line[ℝ, p₁, p₂] := by
      rw [AffineSubspace.eq_iff_direction_eq_of_mem (AffineSubspace.self_mem_mk' p₁ _)
        (left_mem_affineSpan_pair ℝ p₁ p₂)]
      simp [direction_affineSpan, vectorSpan_pair_rev]
    exact heq ▸ hmem
  rcases (s.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hp₁ hp₃_mem).2 hp₃ with
    h31 | h3si
  · exact h₁₃ h31.symm
  · have hp₂_mem : p₂ ∈ AffineSubspace.mk' p₁ (ℝ ∙ (p₂ -ᵥ p₁)) := by
      rw [AffineSubspace.mem_mk']
      exact Submodule.mem_span_singleton_self _
    rcases (s.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hp₁ hp₂_mem).2 hp₂ with
      h21 | h2si
    · exact h₁₂ h21.symm
    · exact h₂₃ (h2si.trans h3si.symm)

private lemma eq_or_eq_of_mem_sphere_of_collinear {s : Sphere P} {x y z : P}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hcol : Collinear ℝ ({x, y, z} : Set P)) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! hne
  exact not_collinear_of_mem_sphere_of_pairwise_ne hx hy hz hne.1 hne.2.1 hne.2.2 hcol

/-- Two distinct circles (each given as the intersection of a sphere with a two-dimensional
affine plane containing its center) share at most two points. -/
theorem eq_or_eq_of_mem_circle_inter {s₁ s₂ : Sphere P} {pl₁ pl₂ : AffineSubspace ℝ P}
    [FiniteDimensional ℝ pl₁.direction] [FiniteDimensional ℝ pl₂.direction]
    (hs₁ : s₁.center ∈ pl₁) (hs₂ : s₂.center ∈ pl₂)
    (hd₁ : Module.finrank ℝ pl₁.direction = 2) (hd₂ : Module.finrank ℝ pl₂.direction = 2)
    (hne : ((s₁ : Set P) ∩ pl₁) ≠ ((s₂ : Set P) ∩ pl₂))
    {x y z : P} (hx₁ : x ∈ s₁) (hxpl₁ : x ∈ pl₁) (hx₂ : x ∈ s₂) (hxpl₂ : x ∈ pl₂)
    (hy₁ : y ∈ s₁) (hypl₁ : y ∈ pl₁) (hy₂ : y ∈ s₂) (hypl₂ : y ∈ pl₂)
    (hz₁ : z ∈ s₁) (hzpl₁ : z ∈ pl₁) (hz₂ : z ∈ s₂) (hzpl₂ : z ∈ pl₂) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hpl : pl₁ = pl₂
  · subst hpl
    have hsc : s₁.center ≠ s₂.center := by
      intro hceq
      apply hne
      have hr : s₁.radius = s₂.radius := by
        rw [← Sphere.mem_coe'.1 hx₁, ← Sphere.mem_coe'.1 hx₂, hceq]
      have hs : s₁ = s₂ := Sphere.ext hceq hr
      rw [hs]
    by_contra! hne3
    rcases eq_of_dist_eq_of_dist_eq_of_mem_of_finrank_eq_two hd₁ hs₁ hs₂ hxpl₁ hypl₁ hzpl₁
      hsc hne3.1 (Sphere.mem_coe'.1 hx₁) (Sphere.mem_coe'.1 hy₁) (Sphere.mem_coe'.1 hz₁)
      (Sphere.mem_coe'.1 hx₂) (Sphere.mem_coe'.1 hy₂) (Sphere.mem_coe'.1 hz₂) with hzx | hzy
    · exact hne3.2.1 hzx.symm
    · exact hne3.2.2 hzy.symm
  · have hdir_ne : pl₁.direction ≠ pl₂.direction := by
      intro hdeq
      exact hpl (AffineSubspace.ext_of_direction_eq hdeq ⟨x, hxpl₁, hxpl₂⟩)
    have hinf_lt : Module.finrank ℝ (pl₁.direction ⊓ pl₂.direction : Submodule ℝ V) < 2 := by
      by_contra! hge
      have heq₁ : pl₁.direction ⊓ pl₂.direction = pl₁.direction :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have heq₂ : pl₁.direction ⊓ pl₂.direction = pl₂.direction :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact hdir_ne (heq₁.symm.trans heq₂)
    have hcol : Collinear ℝ ({x, y, z} : Set P) := by
      have hsub : vectorSpan ℝ ({x, y, z} : Set P) ≤ pl₁.direction ⊓ pl₂.direction := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨p, hp, q, hq, rfl⟩
        have hp₁ : p ∈ pl₁ := by rcases hp with rfl | rfl | rfl <;> assumption
        have hq₁ : q ∈ pl₁ := by rcases hq with rfl | rfl | rfl <;> assumption
        have hp₂ : p ∈ pl₂ := by rcases hp with rfl | rfl | rfl <;> assumption
        have hq₂ : q ∈ pl₂ := by rcases hq with rfl | rfl | rfl <;> assumption
        exact ⟨vsub_mem_direction hp₁ hq₁, vsub_mem_direction hp₂ hq₂⟩
      rw [collinear_iff_finrank_le_one]
      exact Nat.le_of_lt_succ ((Submodule.finrank_mono hsub).trans_lt hinf_lt)
    exact eq_or_eq_of_mem_sphere_of_collinear hx₁ hy₁ hz₁ hcol

/-! ### Four Concyclic Points and Cyclic Quadrilateral Angles -/

/-- Perpendicular-bisector characterization of four concyclic points: four points `p₀, p₁, p₂, p₃`
are concyclic if and only if the perpendicular bisectors of `[p₀, p₁]`, `[p₁, p₂]`, and `[p₂, p₃]`
have a common point and either `p₀, p₁, p₂` are collinear or `p₃` lies in
`affineSpan ℝ {p₀, p₁, p₂}`. -/
theorem concyclic_four_iff (p₀ p₁ p₂ p₃ : P) :
    Concyclic ({p₀, p₁, p₂, p₃} : Set P) ↔
      (∃ c : P, c ∈ AffineSubspace.perpBisector p₀ p₁ ∧
        c ∈ AffineSubspace.perpBisector p₁ p₂ ∧
        c ∈ AffineSubspace.perpBisector p₂ p₃) ∧
      (Collinear ℝ ({p₀, p₁, p₂} : Set P) ∨
        p₃ ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set P)) := by
  have hcon : Concyclic ({p₀, p₁, p₂, p₃} : Set P) ↔
      Cospherical ({p₀, p₁, p₂, p₃} : Set P) ∧ Coplanar ℝ ({p₀, p₁, p₂, p₃} : Set P) :=
    ⟨fun h ↦ ⟨h.Cospherical, h.Coplanar⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hcon]
  have hsphere : Cospherical ({p₀, p₁, p₂, p₃} : Set P) ↔
      (∃ c : P, c ∈ AffineSubspace.perpBisector p₀ p₁ ∧
        c ∈ AffineSubspace.perpBisector p₁ p₂ ∧
        c ∈ AffineSubspace.perpBisector p₂ p₃) := by
    constructor
    · rintro ⟨c, R, hS⟩
      have h0 : dist c p₀ = R := dist_comm c p₀ ▸ hS p₀ (by simp)
      have h1 : dist c p₁ = R := dist_comm c p₁ ▸ hS p₁ (by simp)
      have h2 : dist c p₂ = R := dist_comm c p₂ ▸ hS p₂ (by simp)
      have h3 : dist c p₃ = R := dist_comm c p₃ ▸ hS p₃ (by simp)
      exact ⟨c, mem_perpBisector_iff_dist_eq.2 (h0.trans h1.symm),
        mem_perpBisector_iff_dist_eq.2 (h1.trans h2.symm),
        mem_perpBisector_iff_dist_eq.2 (h2.trans h3.symm)⟩
    · rintro ⟨c, h01, h12, h23⟩
      rw [mem_perpBisector_iff_dist_eq] at h01 h12 h23
      refine ⟨c, dist p₀ c, ?_⟩
      rintro p (rfl | rfl | rfl | rfl)
      · rfl
      · rw [dist_comm p c, dist_comm p₀ c]; exact h01.symm
      · rw [dist_comm p c, dist_comm p₀ c]; exact (h01.trans h12).symm
      · rw [dist_comm p c, dist_comm p₀ c]; exact ((h01.trans h12).trans h23).symm
  have hcopl : Coplanar ℝ ({p₀, p₁, p₂, p₃} : Set P) ↔
      Collinear ℝ ({p₀, p₁, p₂} : Set P) ∨ p₃ ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set P) := by
    constructor
    · intro hcop
      by_cases hcol : Collinear ℝ ({p₀, p₁, p₂} : Set P)
      · exact Or.inl hcol
      · right
        have hind : AffineIndependent ℝ ![p₀, p₁, p₂] :=
          affineIndependent_iff_not_collinear_set.2 hcol
        have hfr2 : Module.finrank ℝ (vectorSpan ℝ ({p₀, p₁, p₂} : Set P)) = 2 := by
          rw [← range_vec3_eq p₀ p₁ p₂, hind.finrank_vectorSpan (Fintype.card_fin 3)]
        have hle : vectorSpan ℝ ({p₀, p₁, p₂} : Set P) ≤
            vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) :=
          vectorSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
        have hfd4 : FiniteDimensional ℝ (vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)) :=
          hcop.finiteDimensional_vectorSpan
        have hfin4 : Module.finrank ℝ (vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)) ≤ 2 :=
          coplanar_iff_finrank_le_two.1 hcop
        have heq_dir : vectorSpan ℝ ({p₀, p₁, p₂} : Set P) =
            vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) :=
          Submodule.eq_of_le_of_finrank_le hle (by omega)
        have heq_aff : affineSpan ℝ ({p₀, p₁, p₂} : Set P) =
            affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) := by
          refine AffineSubspace.ext_of_direction_eq ?_ ⟨p₀, mem_affineSpan ℝ (by simp),
            mem_affineSpan ℝ (by simp)⟩
          rw [direction_affineSpan, direction_affineSpan, heq_dir]
        rw [heq_aff]
        exact mem_affineSpan ℝ (by simp)
    · rintro (hcol | hp₃)
      · have hset : ({p₀, p₁, p₂, p₃} : Set P) = insert p₃ ({p₀, p₁, p₂} : Set P) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset]
        exact hcol.coplanar_insert p₃
      · have hset : ({p₀, p₁, p₂, p₃} : Set P) = insert p₃ ({p₀, p₁, p₂} : Set P) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset, coplanar_insert_iff_of_mem_affineSpan hp₃]
        exact (collinear_pair ℝ p₁ p₂).coplanar_insert p₀
  exact and_congr hsphere hcopl

/-- Perpendicular-bisector characterization of four concyclic points when the first three
points are non-collinear. -/
theorem concyclic_four_iff_of_not_collinear {p₀ p₁ p₂ p₃ : P}
    (h : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set P)) :
    Concyclic ({p₀, p₁, p₂, p₃} : Set P) ↔
      p₃ ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set P) ∧
      ∃ c ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set P),
        c ∈ AffineSubspace.perpBisector p₀ p₁ ∧
        c ∈ AffineSubspace.perpBisector p₁ p₂ ∧
        c ∈ AffineSubspace.perpBisector p₂ p₃ := by
  constructor
  · intro hcirc
    have h4 := (concyclic_four_iff p₀ p₁ p₂ p₃).1 hcirc
    have hp₃ : p₃ ∈ affineSpan ℝ ({p₀, p₁, p₂} : Set P) := h4.2.resolve_left h
    refine ⟨hp₃, ?_⟩
    obtain ⟨s, hs_mem, hs_sub⟩ := hcirc.exists_sphere_center_mem ⟨p₀, by simp⟩
    have hsub1 : affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) ≤ affineSpan ℝ ({p₀, p₁, p₂} : Set P) :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl | rfl | rfl)
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact hp₃)
    have hsub2 : affineSpan ℝ ({p₀, p₁, p₂} : Set P) ≤ affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) :=
      affineSpan_mono ℝ (by rintro x (rfl | rfl | rfl) <;> simp)
    have heq : affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P) = affineSpan ℝ ({p₀, p₁, p₂} : Set P) :=
      le_antisymm hsub1 hsub2
    refine ⟨s.center, heq ▸ hs_mem, ?_, ?_, ?_⟩ <;> rw [mem_perpBisector_iff_dist_eq']
    · rw [Sphere.mem_coe'.1 (hs_sub (by simp)), Sphere.mem_coe'.1 (hs_sub (by simp))]
    · rw [Sphere.mem_coe'.1 (hs_sub (by simp)), Sphere.mem_coe'.1 (hs_sub (by simp))]
    · rw [Sphere.mem_coe'.1 (hs_sub (by simp)), Sphere.mem_coe'.1 (hs_sub (by simp))]
  · rintro ⟨hp₃, c, _, h01, h12, h23⟩
    exact (concyclic_four_iff p₀ p₁ p₂ p₃).2 ⟨⟨c, h01, h12, h23⟩, Or.inr hp₃⟩

/-- Equivalence between two unoriented vector angles summing to `π` and the sum of their unit-vector
inner products vanishing. -/
theorem angle_add_angle_eq_pi_iff_inner_unit_add_eq_zero (u₁ v₁ u₃ v₃ : V) :
    InnerProductGeometry.angle u₁ v₁ + InnerProductGeometry.angle u₃ v₃ = Real.pi ↔
      ⟪‖u₁‖⁻¹ • u₁, ‖v₁‖⁻¹ • v₁⟫ + ⟪‖u₃‖⁻¹ • u₃, ‖v₃‖⁻¹ • v₃⟫ = 0 := by
  have hcos : ∀ u v : V, ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫ = Real.cos (InnerProductGeometry.angle u v) := by
    intro u v
    rw [InnerProductGeometry.cos_angle, inner_smul_left, inner_smul_right, conj_trivial]
    simp only [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm]
  rw [hcos u₁ v₁, hcos u₃ v₃]
  constructor
  · intro hsum
    have h1 : InnerProductGeometry.angle u₁ v₁ = Real.pi - InnerProductGeometry.angle u₃ v₃ := by
      linarith
    rw [h1, Real.cos_pi_sub, neg_add_cancel]
  · intro hzero
    have hcos_eq : Real.cos (InnerProductGeometry.angle u₁ v₁) =
        Real.cos (Real.pi - InnerProductGeometry.angle u₃ v₃) := by
      rw [Real.cos_pi_sub]
      linarith
    have h1_mem : InnerProductGeometry.angle u₁ v₁ ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have h3_mem : Real.pi - InnerProductGeometry.angle u₃ v₃ ∈ Set.Icc 0 Real.pi :=
      ⟨sub_nonneg.2 (InnerProductGeometry.angle_le_pi _ _),
        sub_le_self _ (InnerProductGeometry.angle_nonneg _ _)⟩
    linarith [Real.injOn_cos h1_mem h3_mem hcos_eq]

private lemma finrank_affineSpan_four_eq_two {p₀ p₁ p₂ p₃ : P}
    (hcirc : Concyclic ({p₀, p₁, p₂, p₃} : Set P))
    (hncol : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set P)) :
    Module.finrank ℝ (affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)).direction = 2 := by
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] :=
    affineIndependent_iff_not_collinear_set.2 hncol
  have hfr2 : Module.finrank ℝ (vectorSpan ℝ ({p₀, p₁, p₂} : Set P)) = 2 := by
    rw [← range_vec3_eq p₀ p₁ p₂, hind.finrank_vectorSpan (Fintype.card_fin 3)]
  have hle : vectorSpan ℝ ({p₀, p₁, p₂} : Set P) ≤
      (affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)).direction := by
    rw [direction_affineSpan]
    exact vectorSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
  have hfd_vec : FiniteDimensional ℝ (vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)) :=
    hcirc.Coplanar.finiteDimensional_vectorSpan
  have hfd : FiniteDimensional ℝ (affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)).direction :=
    (direction_affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)).symm ▸ hfd_vec
  exact le_antisymm ((direction_affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)).symm ▸
    coplanar_iff_finrank_le_two.1 hcirc.Coplanar) (hfr2 ▸ Submodule.finrank_mono hle)

private lemma cyclicQuad_opp_subspace (pl : AffineSubspace ℝ P) [Nonempty pl]
    [Fact (Module.finrank ℝ pl.direction = 2)] [Module.Oriented ℝ pl.direction (Fin 2)]
    {q₀ q₁ q₂ q₃ : pl} (hcosph : Cospherical ({q₀, q₁, q₃, q₂} : Set pl))
    (hqopp : line[ℝ, q₀, q₂].SOppSide q₁ q₃) (hq₀₂ : q₀ ≠ q₂) :
    ∠ q₀ q₁ q₂ + ∠ q₀ q₃ q₂ = Real.pi := by
  have hq₁₀ : q₁ ≠ q₀ := fun h ↦ hqopp.left_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hqopp.left_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₀ : q₃ ≠ q₀ := fun h ↦ hqopp.right_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₂ : q₃ ≠ q₂ := fun h ↦ hqopp.right_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have h2z : (2 : ℤ) • ∡ q₀ q₁ q₂ = (2 : ℤ) • ∡ q₀ q₃ q₂ :=
    hcosph.two_zsmul_oangle_eq hq₁₀ hq₁₂ hq₃₀ hq₃₂
  have hsign : (∡ q₀ q₃ q₂).sign = -(∡ q₀ q₁ q₂).sign :=
    hqopp.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ q₀ q₂)
      (right_mem_affineSpan_pair ℝ q₀ q₂)
  have hsign_ne : (∡ q₀ q₁ q₂).sign ≠ 0 := by
    intro h0
    have hcolq : Collinear ℝ ({q₀, q₁, q₂} : Set pl) :=
      oangle_sign_eq_zero_iff_collinear.1 h0
    exact hqopp.left_notMem (hcolq.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hq₀₂)
  have hoangle : ∡ q₀ q₁ q₂ = ∡ q₀ q₃ q₂ + Real.pi := by
    rcases Real.Angle.two_zsmul_eq_iff.1 h2z with heq | heq
    · rw [heq] at hsign hsign_ne
      exact absurd (SignType.neg_eq_self_iff.1 hsign.symm) hsign_ne
    · exact heq
  have hcos_eq : Real.cos (∠ q₀ q₁ q₂) = Real.cos (Real.pi - ∠ q₀ q₃ q₂) := by
    rw [angle_eq_abs_oangle_toReal hq₁₀.symm hq₁₂.symm,
      angle_eq_abs_oangle_toReal hq₃₀.symm hq₃₂.symm,
      Real.cos_pi_sub, Real.cos_abs, Real.cos_abs,
      Real.Angle.cos_toReal, Real.Angle.cos_toReal, hoangle, Real.Angle.cos_add_pi]
  have h1_mem : ∠ q₀ q₁ q₂ ∈ Set.Icc 0 Real.pi :=
    ⟨angle_nonneg q₀ q₁ q₂, angle_le_pi q₀ q₁ q₂⟩
  have h3_mem : Real.pi - ∠ q₀ q₃ q₂ ∈ Set.Icc 0 Real.pi :=
    ⟨sub_nonneg.2 (angle_le_pi q₀ q₃ q₂), sub_le_self _ (angle_nonneg q₀ q₃ q₂)⟩
  linarith [Real.injOn_cos h1_mem h3_mem hcos_eq]

private lemma cyclicQuad_same_subspace (pl : AffineSubspace ℝ P) [Nonempty pl]
    [Fact (Module.finrank ℝ pl.direction = 2)] [Module.Oriented ℝ pl.direction (Fin 2)]
    {q₀ q₁ q₂ q₃ : pl} (hcosph : Cospherical ({q₀, q₁, q₃, q₂} : Set pl))
    (hqsame : line[ℝ, q₀, q₂].SSameSide q₁ q₃) (hq₀₂ : q₀ ≠ q₂) :
    ∠ q₀ q₁ q₂ = ∠ q₀ q₃ q₂ := by
  have hq₁₀ : q₁ ≠ q₀ := fun h ↦ hqsame.left_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hqsame.left_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₀ : q₃ ≠ q₀ := fun h ↦ hqsame.right_notMem (h ▸ left_mem_affineSpan_pair ℝ q₀ q₂)
  have hq₃₂ : q₃ ≠ q₂ := fun h ↦ hqsame.right_notMem (h ▸ right_mem_affineSpan_pair ℝ q₀ q₂)
  have h2z : (2 : ℤ) • ∡ q₀ q₁ q₂ = (2 : ℤ) • ∡ q₀ q₃ q₂ :=
    hcosph.two_zsmul_oangle_eq hq₁₀ hq₁₂ hq₃₀ hq₃₂
  have hsign : (∡ q₀ q₃ q₂).sign = (∡ q₀ q₁ q₂).sign :=
    hqsame.oangle_sign_eq (left_mem_affineSpan_pair ℝ q₀ q₂)
      (right_mem_affineSpan_pair ℝ q₀ q₂)
  have hsign_ne : (∡ q₀ q₁ q₂).sign ≠ 0 := by
    intro h0
    have hcolq : Collinear ℝ ({q₀, q₁, q₂} : Set pl) :=
      oangle_sign_eq_zero_iff_collinear.1 h0
    exact hqsame.left_notMem (hcolq.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hq₀₂)
  have hoangle : ∡ q₀ q₁ q₂ = ∡ q₀ q₃ q₂ := by
    rcases Real.Angle.two_zsmul_eq_iff.1 h2z with heq | heq
    · exact heq
    · rw [heq, Real.Angle.sign_add_pi] at hsign
      rw [heq, Real.Angle.sign_add_pi] at hsign_ne
      exact absurd (SignType.neg_eq_self_iff.1 hsign.symm) fun h ↦ hsign_ne (by simp [h])
  rw [angle_eq_abs_oangle_toReal hq₁₀.symm hq₁₂.symm,
    angle_eq_abs_oangle_toReal hq₃₀.symm hq₃₂.symm, hoangle]

open scoped Module.Oriented.Arbitrary in
/-- **Cyclic quadrilateral opposite-angle sum theorem**: for four concyclic points
`p₀, p₁, p₂, p₃` with `p₁` and `p₃` on strictly opposite sides of the diagonal line
`line[ℝ, p₀, p₂]`, the opposite interior angles at `p₁` and `p₃` sum to `π`. -/
theorem cyclicQuad_opposite_angles_add_eq_pi {p₀ p₁ p₂ p₃ : P}
    (hcirc : Concyclic ({p₀, p₁, p₂, p₃} : Set P))
    (hopp : line[ℝ, p₀, p₂].SOppSide p₁ p₃) :
    InnerProductGeometry.angle (p₁ -ᵥ p₀) (p₁ -ᵥ p₂) +
      InnerProductGeometry.angle (p₃ -ᵥ p₀) (p₃ -ᵥ p₂) = Real.pi := by
  have hp₁_not : p₁ ∉ line[ℝ, p₀, p₂] := hopp.left_notMem
  have hp₀p₂ : p₀ ≠ p₂ := by
    intro hp02
    subst hp02
    rcases hopp.exists_sbtw with ⟨x, hx, hsbtw⟩
    simp only [Set.mem_singleton_iff, Set.insert_eq_of_mem, affineSpan_singleton] at hx
    rw [hx] at hsbtw
    have hcol : Collinear ℝ ({p₁, p₀, p₃} : Set P) := hsbtw.wbtw.collinear
    obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 hcirc.Cospherical
    exact not_collinear_of_mem_sphere_of_pairwise_ne
      (hs (by simp)) (hs (by simp)) (hs (by simp))
      hsbtw.left_ne hsbtw.left_ne_right hsbtw.ne_right hcol
  have hncol : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set P) := fun hcol ↦
    hp₁_not (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hp₀p₂)
  let pl : AffineSubspace ℝ P := affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)
  have hp₀pl : p₀ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₁pl : p₁ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₂pl : p₂ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₃pl : p₃ ∈ pl := mem_affineSpan ℝ (by simp)
  have : Nonempty pl := ⟨⟨p₀, hp₀pl⟩⟩
  have : Fact (Module.finrank ℝ pl.direction = 2) :=
    ⟨finrank_affineSpan_four_eq_two hcirc hncol⟩
  let q₀ : pl := ⟨p₀, hp₀pl⟩
  let q₁ : pl := ⟨p₁, hp₁pl⟩
  let q₂ : pl := ⟨p₂, hp₂pl⟩
  let q₃ : pl := ⟨p₃, hp₃pl⟩
  have hcosph : Cospherical ({q₀, q₁, q₃, q₂} : Set pl) := by
    obtain ⟨s, hs_mem, hs_sub⟩ := hcirc.exists_sphere_center_mem ⟨p₀, by simp⟩
    refine ⟨⟨s.center, hs_mem⟩, s.radius, ?_⟩
    rintro q (rfl | rfl | rfl | rfl)
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert _ _))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hqopp : line[ℝ, q₀, q₂].SOppSide q₁ q₃ := by
    refine (Function.Injective.sOppSide_map_iff (f := pl.subtype) Subtype.coe_injective).1 ?_
    rw [AffineSubspace.map_span, Set.image_pair]
    exact hopp
  have hq₀₂ : q₀ ≠ q₂ := fun h ↦ hp₀p₂ (congrArg Subtype.val h)
  have hang_sum : ∠ q₀ q₁ q₂ + ∠ q₀ q₃ q₂ = Real.pi :=
    cyclicQuad_opp_subspace pl hcosph hqopp hq₀₂
  have hmap₁ : ∠ p₀ p₁ p₂ = ∠ q₀ q₁ q₂ := (pl.subtypeₐᵢ.angle_map q₀ q₁ q₂).symm
  have hmap₃ : ∠ p₀ p₃ p₂ = ∠ q₀ q₃ q₂ := (pl.subtypeₐᵢ.angle_map q₀ q₃ q₂).symm
  rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev p₁ p₀, ← neg_vsub_eq_vsub_rev p₁ p₂,
    InnerProductGeometry.angle_neg_neg] at hmap₁
  rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev p₃ p₀, ← neg_vsub_eq_vsub_rev p₃ p₂,
    InnerProductGeometry.angle_neg_neg] at hmap₃
  linarith

/-- Normalized chord inner-product characterization of opposite angles in a cyclic quadrilateral. -/
theorem cyclicQuad_opposite_inner_add_eq_zero {p₀ p₁ p₂ p₃ : P}
    (hcirc : Concyclic ({p₀, p₁, p₂, p₃} : Set P))
    (hopp : line[ℝ, p₀, p₂].SOppSide p₁ p₃) :
    ⟪‖p₁ -ᵥ p₀‖⁻¹ • (p₁ -ᵥ p₀), ‖p₁ -ᵥ p₂‖⁻¹ • (p₁ -ᵥ p₂)⟫ +
      ⟪‖p₃ -ᵥ p₀‖⁻¹ • (p₃ -ᵥ p₀), ‖p₃ -ᵥ p₂‖⁻¹ • (p₃ -ᵥ p₂)⟫ = 0 :=
  (angle_add_angle_eq_pi_iff_inner_unit_add_eq_zero _ _ _ _).1
    (cyclicQuad_opposite_angles_add_eq_pi hcirc hopp)

/-- Opposite-angle sum in a cyclic quadrilateral whose diagonals `[p₀, p₂]` and `[p₁, p₃]`
intersect at an interior point `x`. -/
theorem cyclicQuad_opposite_angles_add_eq_pi_of_sbtw {p₀ p₁ p₂ p₃ x : P}
    (hcirc : Concyclic ({p₀, p₁, p₂, p₃} : Set P))
    (h₀₂ : Sbtw ℝ p₀ x p₂) (h₁₃ : Sbtw ℝ p₁ x p₃)
    (hncol : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set P)) :
    InnerProductGeometry.angle (p₁ -ᵥ p₀) (p₁ -ᵥ p₂) +
      InnerProductGeometry.angle (p₃ -ᵥ p₀) (p₃ -ᵥ p₂) = Real.pi := by
  have hp₁_not : p₁ ∉ line[ℝ, p₀, p₂] := fun hp₁ ↦
    hncol (Set.insert_comm p₀ p₁ {p₂} ▸ collinear_insert_of_mem_affineSpan_pair hp₁)
  exact cyclicQuad_opposite_angles_add_eq_pi hcirc
    (h₁₃.sOppSide_of_notMem_of_mem hp₁_not h₀₂.wbtw.mem_affineSpan)

open scoped Module.Oriented.Arbitrary in
/-- Inscribed angles subtending the same chord on the same side of `line[ℝ, p₀, p₂]` are equal. -/
theorem cyclicQuad_same_side_angles_eq {p₀ p₁ p₂ p₃ : P}
    (hcirc : Concyclic ({p₀, p₁, p₂, p₃} : Set P))
    (hsame : line[ℝ, p₀, p₂].SSameSide p₁ p₃) :
    InnerProductGeometry.angle (p₁ -ᵥ p₀) (p₁ -ᵥ p₂) =
      InnerProductGeometry.angle (p₃ -ᵥ p₀) (p₃ -ᵥ p₂) := by
  have hp₁_not : p₁ ∉ line[ℝ, p₀, p₂] := hsame.left_notMem
  have hp₃_not : p₃ ∉ line[ℝ, p₀, p₂] := hsame.right_notMem
  by_cases hp02 : p₀ = p₂
  · subst hp02
    by_cases hp13 : p₁ = p₃
    · subst hp13
      rfl
    · exfalso
      rcases hsame.1 with ⟨x, hx, y, hy, hss⟩
      simp only [Set.mem_singleton_iff, Set.insert_eq_of_mem, affineSpan_singleton] at hx hy
      rw [hx, hy] at hss
      have hcol : Collinear ℝ ({p₀, p₁, p₃} : Set P) := by
        rcases hss with h1 | h2 | ⟨r₁, r₂, _, hr₂, hr⟩
        · exact absurd (vsub_eq_zero_iff_eq.1 h1) (fun h ↦ hp₁_not (by simp [h]))
        · exact absurd (vsub_eq_zero_iff_eq.1 h2) (fun h ↦ hp₃_not (by simp [h]))
        · rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨p₀, p₁ -ᵥ p₀, ?_⟩
          rintro z (rfl | rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · refine ⟨r₂⁻¹ * r₁, ?_⟩
            rw [mul_smul, hr, smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul, vsub_vadd]
      obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 hcirc.Cospherical
      exact not_collinear_of_mem_sphere_of_pairwise_ne
        (hs (by simp)) (hs (by simp)) (hs (by simp))
        (fun h ↦ hp₁_not (by simp [h])) (fun h ↦ hp₃_not (by simp [h])) hp13 hcol
  have hncol : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set P) := fun hcol ↦
    hp₁_not (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hp02)
  let pl : AffineSubspace ℝ P := affineSpan ℝ ({p₀, p₁, p₂, p₃} : Set P)
  have hp₀pl : p₀ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₁pl : p₁ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₂pl : p₂ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₃pl : p₃ ∈ pl := mem_affineSpan ℝ (by simp)
  have : Nonempty pl := ⟨⟨p₀, hp₀pl⟩⟩
  have : Fact (Module.finrank ℝ pl.direction = 2) :=
    ⟨finrank_affineSpan_four_eq_two hcirc hncol⟩
  let q₀ : pl := ⟨p₀, hp₀pl⟩
  let q₁ : pl := ⟨p₁, hp₁pl⟩
  let q₂ : pl := ⟨p₂, hp₂pl⟩
  let q₃ : pl := ⟨p₃, hp₃pl⟩
  have hcosph : Cospherical ({q₀, q₁, q₃, q₂} : Set pl) := by
    obtain ⟨s, hs_mem, hs_sub⟩ := hcirc.exists_sphere_center_mem ⟨p₀, by simp⟩
    refine ⟨⟨s.center, hs_mem⟩, s.radius, ?_⟩
    rintro q (rfl | rfl | rfl | rfl)
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert _ _))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · exact Sphere.mem_coe'.1 (hs_sub (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hqsame : line[ℝ, q₀, q₂].SSameSide q₁ q₃ := by
    refine (Function.Injective.sSameSide_map_iff (f := pl.subtype) Subtype.coe_injective).1 ?_
    rw [AffineSubspace.map_span, Set.image_pair]
    exact hsame
  have hq₀₂ : q₀ ≠ q₂ := fun h ↦ hp02 (congrArg Subtype.val h)
  have hang_eq : ∠ q₀ q₁ q₂ = ∠ q₀ q₃ q₂ :=
    cyclicQuad_same_subspace pl hcosph hqsame hq₀₂
  have hmap₁ : ∠ p₀ p₁ p₂ = ∠ q₀ q₁ q₂ := (pl.subtypeₐᵢ.angle_map q₀ q₁ q₂).symm
  have hmap₃ : ∠ p₀ p₃ p₂ = ∠ q₀ q₃ q₂ := (pl.subtypeₐᵢ.angle_map q₀ q₃ q₂).symm
  rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev p₁ p₀, ← neg_vsub_eq_vsub_rev p₁ p₂,
    InnerProductGeometry.angle_neg_neg] at hmap₁
  rw [EuclideanGeometry.angle, ← neg_vsub_eq_vsub_rev p₃ p₀, ← neg_vsub_eq_vsub_rev p₃ p₂,
    InnerProductGeometry.angle_neg_neg] at hmap₃
  linarith

/-! ### Sphere Inversion -/

private lemma inversion_vsub_center_norm (o : P) (r : ℝ) (x : P) :
    inversion o r x -ᵥ o = (r ^ 2 / ‖x -ᵥ o‖ ^ 2) • (x -ᵥ o) := by
  rw [inversion_vsub_center, dist_eq_norm_vsub V x o, div_pow]

/-- Inversion centered at a point `o` lying on both `affineSpan ℝ S` and a sphere containing `S`
maps `S \ {o}` to a collinear set. -/
theorem collinear_inversion_sdiff_of_mem_sphere {o c : P} {r R : ℝ} {S : Set P}
    (hS : S ⊆ Metric.sphere c R) (hcop : Coplanar ℝ S)
    (hopl : o ∈ affineSpan ℝ S) (hoS : o ∈ Metric.sphere c R) :
    Collinear ℝ (inversion o r '' (S \ {o})) := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine (collinear_singleton ℝ o).subset ?_
    rintro _ ⟨x, _, rfl⟩
    simp
  rcases (S \ {o}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀, hx₀ne⟩
  · rw [hemp, Set.image_empty]
    exact collinear_empty ℝ P
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := hcop.finiteDimensional_vectorSpan
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := coplanar_iff_finrank_le_two.1 hcop
  obtain ⟨c', hc'pl, hpyth⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ c hfd
  have hdist_eq : ∀ x ∈ S, dist x c' = dist o c' := by
    intro x hx
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    have hx_eq := hpyth x (mem_affineSpan ℝ hx)
    have ho_eq := hpyth o hopl
    rw [Metric.mem_sphere.1 (hS hx)] at hx_eq
    rw [Metric.mem_sphere.1 hoS] at ho_eq
    linarith
  have hc'ne : c' ≠ o := by
    intro hceq
    have hx₀_eq : dist x₀ o = dist o o := by simpa [hceq] using hdist_eq x₀ hx₀
    rw [dist_self, dist_eq_zero] at hx₀_eq
    exact hx₀ne hx₀_eq
  let pl : AffineSubspace ℝ P := affineSpan ℝ S
  have hc'v : c' -ᵥ o ∈ pl.direction := vsub_mem_direction hc'pl hopl
  let φ : pl.direction →ₗ[ℝ] ℝ := (innerₛₗ ℝ (c' -ᵥ o)).domRestrict pl.direction
  have hfdpl : FiniteDimensional ℝ pl.direction := (direction_affineSpan ℝ S).symm ▸ hfd
  have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨φ ⟨c' -ᵥ o, hc'v⟩, LinearMap.mem_range_self φ _⟩, 0, ?_⟩
      intro h0
      have hval : φ ⟨c' -ᵥ o, hc'v⟩ = 0 := congrArg Subtype.val h0
      have hinner : (⟪c' -ᵥ o, c' -ᵥ o⟫ : ℝ) = 0 := hval
      exact inner_self_ne_zero.2 (vsub_ne_zero.2 hc'ne) hinner
    have hlepl : Module.finrank ℝ pl.direction ≤ 2 := (direction_affineSpan ℝ S).symm ▸ hle
    omega
  have hsub : vectorSpan ℝ (inversion o r '' (S \ {o})) ≤
      (LinearMap.ker φ).map pl.direction.subtype := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨x₁, ⟨hx₁, hx₁ne⟩, rfl⟩, _, ⟨x₂, ⟨hx₂, hx₂ne⟩, rfl⟩, rfl⟩
    have hinner_half : ∀ x ∈ S, x ≠ o →
        ⟪inversion o r x -ᵥ o, c' -ᵥ o⟫ = r ^ 2 / 2 := by
      intro x hx hxne
      have hnorm_sq : ‖x -ᵥ c'‖ ^ 2 = ‖c' -ᵥ o‖ ^ 2 := by
        rw [← dist_eq_norm_vsub V x c', ← dist_eq_norm_vsub V c' o, dist_comm c' o, hdist_eq x hx]
      have h2inner : 2 * ⟪x -ᵥ o, c' -ᵥ o⟫ = ‖x -ᵥ o‖ ^ 2 := by
        have hexp : ‖x -ᵥ c'‖ ^ 2 =
            ‖x -ᵥ o‖ ^ 2 - 2 * ⟪x -ᵥ o, c' -ᵥ o⟫ + ‖c' -ᵥ o‖ ^ 2 := by
          rw [← vsub_sub_vsub_cancel_right x c' o, norm_sub_sq_real]
        linarith
      have hinner_ne : ⟪x -ᵥ o, c' -ᵥ o⟫ ≠ 0 := by
        have hpos : 0 < ‖x -ᵥ o‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (vsub_ne_zero.2 hxne))
        linarith
      rw [inversion_vsub_center_norm, real_inner_smul_left, ← h2inner]
      field_simp
    have hv₁ : inversion o r x₁ -ᵥ o ∈ pl.direction := by
      rw [inversion_vsub_center_norm]
      exact pl.direction.smul_mem _ (vsub_mem_direction (mem_affineSpan ℝ hx₁) hopl)
    have hv₂ : inversion o r x₂ -ᵥ o ∈ pl.direction := by
      rw [inversion_vsub_center_norm]
      exact pl.direction.smul_mem _ (vsub_mem_direction (mem_affineSpan ℝ hx₂) hopl)
    have hdiff_mem : inversion o r x₁ -ᵥ inversion o r x₂ ∈ pl.direction := by
      rw [← vsub_sub_vsub_cancel_right (inversion o r x₁) (inversion o r x₂) o]
      exact pl.direction.sub_mem hv₁ hv₂
    refine ⟨⟨_, hdiff_mem⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (⟪c' -ᵥ o, inversion o r x₁ -ᵥ inversion o r x₂⟫ : ℝ) = 0
    have hdiff_eq : inversion o r x₁ -ᵥ inversion o r x₂ =
        (inversion o r x₁ -ᵥ o) - (inversion o r x₂ -ᵥ o) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [real_inner_comm, hdiff_eq, inner_sub_left,
      hinner_half x₁ hx₁ hx₁ne, hinner_half x₂ hx₂ hx₂ne, sub_self]
  have hfd_img : FiniteDimensional ℝ (vectorSpan ℝ (inversion o r '' (S \ {o}))) :=
    Submodule.finiteDimensional_of_le hsub
  rw [collinear_iff_finrank_le_one]
  exact ((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)).trans hfin_ker

/-- Inversion centered at a point `o ∈ S` of a concyclic set `S` maps `S \ {o}` to a
collinear set. -/
theorem collinear_inversion_sdiff_of_mem {o : P} {r : ℝ} {S : Set P}
    (hS : Concyclic S) (ho : o ∈ S) :
    Collinear ℝ (inversion o r '' (S \ {o})) := by
  obtain ⟨c, R, hsub⟩ := (cospherical_def S).1 hS.Cospherical
  exact collinear_inversion_sdiff_of_mem_sphere hsub hS.Coplanar (mem_affineSpan ℝ ho) (hsub o ho)

/-- Helper: image of a coplanar set under sphere inversion is coplanar when `o ∉ affineSpan ℝ S`. -/
private lemma coplanar_inversion_of_notMem_affineSpan {o c : P} {r R : ℝ} {S : Set P}
    (hS : S ⊆ Metric.sphere c R) (hcop : Coplanar ℝ S) (hr : r ≠ 0)
    (ho : o ∉ affineSpan ℝ S) :
    Coplanar ℝ (inversion o r '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.image_empty]
    exact coplanar_empty ℝ P
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := hcop.finiteDimensional_vectorSpan
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := coplanar_iff_finrank_le_two.1 hcop
  let pl : AffineSubspace ℝ P := affineSpan ℝ S
  have hfdpl : FiniteDimensional ℝ pl.direction := (direction_affineSpan ℝ S).symm ▸ hfd
  have hlepl : Module.finrank ℝ pl.direction ≤ 2 := (direction_affineSpan ℝ S).symm ▸ hle
  obtain ⟨c', hc'pl, hpyth_c⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ c hfd
  have hR'_eq : ∀ x ∈ S, dist x c' ^ 2 = R ^ 2 - dist c' c ^ 2 := by
    intro x hx
    have hp := hpyth_c x (mem_affineSpan ℝ hx)
    rw [Metric.mem_sphere.1 (hS hx)] at hp
    linarith
  let R'sq : ℝ := R ^ 2 - dist c' c ^ 2
  obtain ⟨p₀, hp₀pl, hpyth_o⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ o hfd
  have hp₀ne : p₀ ≠ o := fun h ↦ ho (h ▸ hp₀pl)
  set dsq : ℝ := ‖p₀ -ᵥ o‖ ^ 2
  have hdsq_pos : 0 < dsq := sq_pos_of_pos (norm_pos_iff.2 (vsub_ne_zero.2 hp₀ne))
  have hpyth_p₀ : ∀ x ∈ S, ‖x -ᵥ o‖ ^ 2 = ‖x -ᵥ p₀‖ ^ 2 + dsq := by
    intro x hx
    have hp := hpyth_o x (mem_affineSpan ℝ hx)
    simpa only [dist_eq_norm_vsub V, dsq] using hp
  have hinner_p₀ : ∀ x ∈ S, ⟪x -ᵥ o, p₀ -ᵥ o⟫ = dsq := by
    intro x hx
    have h1 := hpyth_p₀ x hx
    have h2 : ‖x -ᵥ p₀‖ ^ 2 = ‖x -ᵥ o‖ ^ 2 - 2 * ⟪x -ᵥ o, p₀ -ᵥ o⟫ + dsq := by
      rw [← vsub_sub_vsub_cancel_right x p₀ o, norm_sub_sq_real]
    linarith
  set α : ℝ := ‖c' -ᵥ p₀‖ ^ 2 + dsq - R'sq
  let n : V := (-2 : ℝ) • (c' -ᵥ p₀) + (α / dsq - 2) • (p₀ -ᵥ o)
  let W : Submodule ℝ V := pl.direction ⊔ ℝ ∙ (p₀ -ᵥ o)
  have hnW : n ∈ W := by
    refine W.add_mem (Submodule.mem_sup_left (pl.direction.smul_mem _
      (vsub_mem_direction hc'pl hp₀pl))) (Submodule.mem_sup_right
      (Submodule.mem_span_singleton.2 ⟨α / dsq - 2, rfl⟩))
  have horth_c'p₀ : ⟪c' -ᵥ p₀, p₀ -ᵥ o⟫ = 0 := by
    have hp := hpyth_o c' hc'pl
    have h1 : ‖c' -ᵥ o‖ ^ 2 = ‖c' -ᵥ p₀‖ ^ 2 + dsq := by
      simpa only [dist_eq_norm_vsub V, dsq] using hp
    have h2 : ‖c' -ᵥ o‖ ^ 2 = ‖c' -ᵥ p₀‖ ^ 2 + 2 * ⟪c' -ᵥ p₀, p₀ -ᵥ o⟫ + dsq := by
      rw [← vsub_add_vsub_cancel c' p₀ o, norm_add_sq_real]
    linarith
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hnorm : ‖n‖ ^ 2 = 0 := by rw [hn0, norm_zero, sq, mul_zero]
    have hna : ‖(-2 : ℝ) • (c' -ᵥ p₀)‖ ^ 2 = 4 * ‖c' -ᵥ p₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      norm_num
    have hnb : ‖(α / dsq - 2) • (p₀ -ᵥ o)‖ ^ 2 = (α / dsq - 2) ^ 2 * dsq := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnab : ⟪(-2 : ℝ) • (c' -ᵥ p₀), (α / dsq - 2) • (p₀ -ᵥ o)⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, horth_c'p₀, mul_zero, mul_zero]
    have hexp : ‖n‖ ^ 2 = 4 * ‖c' -ᵥ p₀‖ ^ 2 + (α / dsq - 2) ^ 2 * dsq := by
      dsimp [n]
      rw [norm_add_sq_real, hna, hnb, hnab, mul_zero, add_zero]
    have hterm1 : ‖c' -ᵥ p₀‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (α / dsq - 2), hdsq_pos]
    have hterm2 : (α / dsq - 2) ^ 2 * dsq = 0 := by
      nlinarith [sq_nonneg ‖c' -ᵥ p₀‖]
    have hα : α / dsq = 2 := by
      rcases mul_eq_zero.1 hterm2 with hsq | hd0
      · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      · linarith
    have hR'sq_nonneg : 0 ≤ R'sq := by
      have := hR'_eq x₀ hx₀
      linarith [sq_nonneg (dist x₀ c')]
    have hα_eq : α = 2 * dsq := (div_eq_iff hdsq_pos.ne').1 hα
    dsimp [α] at hα_eq
    linarith
  have hinner_n : ∀ x ∈ S, ⟪inversion o r x -ᵥ o, n⟫ = -r ^ 2 := by
    intro x hx
    have hxne : x ≠ o := by
      rintro rfl
      exact ho (mem_affineSpan ℝ hx)
    have hux_ne : ‖x -ᵥ o‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hxne)
    have hxc' : ‖x -ᵥ c'‖ ^ 2 = R'sq := by
      simpa only [dist_eq_norm_vsub V, R'sq] using hR'_eq x hx
    have h2inner_c' : 2 * ⟪x -ᵥ o, c' -ᵥ o⟫ = ‖x -ᵥ o‖ ^ 2 + α := by
      have h1 : ‖x -ᵥ c'‖ ^ 2 =
          ‖x -ᵥ o‖ ^ 2 - 2 * ⟪x -ᵥ o, c' -ᵥ o⟫ + ‖c' -ᵥ o‖ ^ 2 := by
        rw [← vsub_sub_vsub_cancel_right x c' o, norm_sub_sq_real]
      have h2 : ‖c' -ᵥ o‖ ^ 2 = ‖c' -ᵥ p₀‖ ^ 2 + dsq := by
        have := hpyth_o c' hc'pl
        simpa only [dist_eq_norm_vsub V, dsq] using this
      linarith
    have hc'o : c' -ᵥ o = (c' -ᵥ p₀) + (p₀ -ᵥ o) := (vsub_add_vsub_cancel c' p₀ o).symm
    have hinner_cp₀ : ⟪x -ᵥ o, c' -ᵥ p₀⟫ = (‖x -ᵥ o‖ ^ 2 + α) / 2 - dsq := by
      have h1 : ⟪x -ᵥ o, c' -ᵥ o⟫ = ⟪x -ᵥ o, c' -ᵥ p₀⟫ + ⟪x -ᵥ o, p₀ -ᵥ o⟫ := by
        rw [hc'o, inner_add_right]
      rw [hinner_p₀ x hx] at h1
      linarith
    rw [inversion_vsub_center_norm, real_inner_smul_left]
    dsimp [n]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hinner_cp₀, hinner_p₀ x hx]
    field_simp
    ring
  let φ : W →ₗ[ℝ] ℝ := (innerₛₗ ℝ n).domRestrict W
  have hdimW : Module.finrank ℝ W ≤ 3 := by
    have hle_sup := Submodule.finrank_add_le_finrank_add_finrank pl.direction (ℝ ∙ (p₀ -ᵥ o))
    have h1 : Module.finrank ℝ (ℝ ∙ (p₀ -ᵥ o)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.2 hp₀ne)
    exact le_trans hle_sup (by omega)
  have hdim_ker : Module.finrank ℝ (LinearMap.ker φ) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
      rw [Module.finrank_pos_iff]
      refine ⟨⟨φ ⟨n, hnW⟩, LinearMap.mem_range_self φ _⟩, 0, ?_⟩
      intro h0
      have hval : φ ⟨n, hnW⟩ = 0 := congrArg Subtype.val h0
      have hinner : (⟪n, n⟫ : ℝ) = 0 := hval
      exact inner_self_ne_zero.2 hn_ne hinner
    omega
  have hsub : vectorSpan ℝ (inversion o r '' S) ≤
      (LinearMap.ker φ).map W.subtype := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
    have hvW : ∀ x ∈ S, inversion o r x -ᵥ o ∈ W := by
      intro x hx
      rw [inversion_vsub_center_norm, ← vsub_add_vsub_cancel x p₀ o]
      exact W.smul_mem _ (W.add_mem
        (Submodule.mem_sup_left (vsub_mem_direction (mem_affineSpan ℝ hx) hp₀pl))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have hdiffW : inversion o r x₁ -ᵥ inversion o r x₂ ∈ W := by
      rw [← vsub_sub_vsub_cancel_right (inversion o r x₁) (inversion o r x₂) o]
      exact W.sub_mem (hvW x₁ hx₁) (hvW x₂ hx₂)
    refine ⟨⟨_, hdiffW⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (⟪n, inversion o r x₁ -ᵥ inversion o r x₂⟫ : ℝ) = 0
    have hdiff_eq : inversion o r x₁ -ᵥ inversion o r x₂ =
        (inversion o r x₁ -ᵥ o) - (inversion o r x₂ -ᵥ o) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [real_inner_comm, hdiff_eq, inner_sub_left,
      hinner_n x₁ hx₁, hinner_n x₂ hx₂, sub_self]
  have hfd_img : FiniteDimensional ℝ (vectorSpan ℝ (inversion o r '' S)) :=
    Submodule.finiteDimensional_of_le hsub
  exact coplanar_iff_finrank_le_two.2
    (((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)).trans hdim_ker)

private lemma coplanar_inversion {o c : P} {r R : ℝ} {S : Set P}
    (hS : S ⊆ Metric.sphere c R) (hcop : Coplanar ℝ S) (hr : r ≠ 0) :
    Coplanar ℝ (inversion o r '' S) := by
  by_cases hopl : o ∈ affineSpan ℝ S
  · have himg : inversion o r '' S ⊆ (affineSpan ℝ S : Set P) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mapsTo_inversion_affineSubspace_of_mem hopl (mem_affineSpan ℝ hx)
    have hsub : vectorSpan ℝ (inversion o r '' S) ≤ (affineSpan ℝ S).direction :=
      (direction_affineSpan ℝ (inversion o r '' S)).symm ▸
        AffineSubspace.direction_le (affineSpan_le.2 himg)
    have hfd_vec : FiniteDimensional ℝ (vectorSpan ℝ S) := hcop.finiteDimensional_vectorSpan
    have hfd_dir : FiniteDimensional ℝ (affineSpan ℝ S).direction :=
      (direction_affineSpan ℝ S).symm ▸ hfd_vec
    have hfd_img : FiniteDimensional ℝ (vectorSpan ℝ (inversion o r '' S)) :=
      Submodule.finiteDimensional_of_le hsub
    exact coplanar_iff_finrank_le_two.2
      ((Submodule.finrank_mono hsub).trans ((direction_affineSpan ℝ S).symm ▸
        coplanar_iff_finrank_le_two.1 hcop))
  · exact coplanar_inversion_of_notMem_affineSpan hS hcop hr hopl

/-- Sphere inversion preserves concyclicity of any coplanar subset `S` of a sphere not
containing `o`. -/
theorem concyclic_inversion_of_notMem {o c : P} {r R : ℝ} {S : Set P}
    (hS : S ⊆ Metric.sphere c R) (hcop : Coplanar ℝ S) (ho : o ∉ Metric.sphere c R) :
    Concyclic (inversion o r '' S) := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine (concyclic_singleton o).subset ?_
    rintro _ ⟨x, _, rfl⟩
    simp
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.image_empty]
    exact concyclic_empty
  have hcopl_img : Coplanar ℝ (inversion o r '' S) :=
    coplanar_inversion hS hcop hr
  have hR_nonneg : 0 ≤ R := Metric.mem_sphere.1 (hS hx₀) ▸ dist_nonneg
  let α : ℝ := ‖c -ᵥ o‖ ^ 2 - R ^ 2
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hnorm_eq : ‖c -ᵥ o‖ = R := by
      have hsq : ‖c -ᵥ o‖ ^ 2 = R ^ 2 := sub_eq_zero.1 hα0
      exact (sq_eq_sq₀ (norm_nonneg _) hR_nonneg).1 hsq
    exact ho (Metric.mem_sphere'.2 (by simpa [dist_eq_norm_vsub V c o] using hnorm_eq))
  let c' : P := (r ^ 2 / α) • (c -ᵥ o) +ᵥ o
  let R' : ℝ := r ^ 2 * R / |α|
  have hsub_sphere : inversion o r '' S ⊆ Metric.sphere c' R' := by
    rintro _ ⟨x, hx, rfl⟩
    have hxne : x ≠ o := by
      rintro rfl
      exact ho (hS hx)
    have hux_ne : ‖x -ᵥ o‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hxne)
    rw [Metric.mem_sphere, dist_eq_norm_vsub V, ← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    have hxc : ‖x -ᵥ c‖ ^ 2 = R ^ 2 := by
      rw [← dist_eq_norm_vsub V x c, Metric.mem_sphere.1 (hS hx)]
    have hinner : ⟪x -ᵥ o, c -ᵥ o⟫ = (‖x -ᵥ o‖ ^ 2 + α) / 2 := by
      have hexp : ‖x -ᵥ c‖ ^ 2 = ‖x -ᵥ o‖ ^ 2 - 2 * ⟪x -ᵥ o, c -ᵥ o⟫ + ‖c -ᵥ o‖ ^ 2 := by
        rw [← vsub_sub_vsub_cancel_right x c o, norm_sub_sq_real]
      linarith
    have hvc : ‖c -ᵥ o‖ ^ 2 = α + R ^ 2 := by ring
    have hdiff : inversion o r x -ᵥ c' =
        (r ^ 2 / ‖x -ᵥ o‖ ^ 2) • (x -ᵥ o) - (r ^ 2 / α) • (c -ᵥ o) := by
      rw [← vsub_sub_vsub_cancel_right (inversion o r x) c' o,
        inversion_vsub_center_norm, vadd_vsub]
    have ha2 : ‖(r ^ 2 / ‖x -ᵥ o‖ ^ 2) • (x -ᵥ o)‖ ^ 2 = r ^ 4 / ‖x -ᵥ o‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      field_simp
    have hb2 : ‖(r ^ 2 / α) • (c -ᵥ o)‖ ^ 2 = r ^ 4 * (α + R ^ 2) / α ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, hvc]
      ring
    have hab : ⟪(r ^ 2 / ‖x -ᵥ o‖ ^ 2) • (x -ᵥ o), (r ^ 2 / α) • (c -ᵥ o)⟫ =
        r ^ 4 * (‖x -ᵥ o‖ ^ 2 + α) / (2 * ‖x -ᵥ o‖ ^ 2 * α) := by
      rw [real_inner_smul_left, real_inner_smul_right, hinner]
      field_simp
    rw [hdiff, norm_sub_sq_real, ha2, hb2, hab]
    dsimp [R']
    rw [div_pow, sq_abs]
    field_simp
    ring
  exact ⟨(cospherical_def _).2 ⟨c', R', hsub_sphere⟩, hcopl_img⟩

/-- Sphere inversion preserves concyclicity of any coplanar subset `S` of a sphere whose
affine span does not contain `o` (even if `o` lies on the ambient sphere). -/
theorem concyclic_inversion_of_notMem_affineSpan {o c : P} {r R : ℝ} {S : Set P}
    (hS : S ⊆ Metric.sphere c R) (hcop : Coplanar ℝ S) (ho : o ∉ affineSpan ℝ S) :
    Concyclic (inversion o r '' S) := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine (concyclic_singleton o).subset ?_
    rintro _ ⟨x, _, rfl⟩
    simp
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Set.image_empty]
    exact concyclic_empty
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := hcop.finiteDimensional_vectorSpan
  obtain ⟨c', hc'pl, hpyth⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ c hfd
  have hsub_c' : S ⊆ Metric.sphere c' (dist x₀ c') := by
    intro x hx
    rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
    have hx_eq := hpyth x (mem_affineSpan ℝ hx)
    have hx₀_eq := hpyth x₀ (mem_affineSpan ℝ hx₀)
    rw [Metric.mem_sphere.1 (hS hx)] at hx_eq
    rw [Metric.mem_sphere.1 (hS hx₀)] at hx₀_eq
    linarith
  by_cases ho' : o ∈ Metric.sphere c' (dist x₀ c')
  · obtain ⟨p₀, hp₀pl, hpyth_o⟩ := exists_proj_mem_pythagoras ⟨x₀, hx₀⟩ o hfd
    have hp₀ne : p₀ ≠ o := fun h ↦ ho (h ▸ hp₀pl)
    have hdist_op₀ : 0 < dist o p₀ := dist_pos.2 hp₀ne.symm
    have horth : ∀ y ∈ affineSpan ℝ S, ⟪y -ᵥ p₀, o -ᵥ p₀⟫ = 0 := by
      intro y hy
      have hp := hpyth_o y hy
      have h1 : dist y o ^ 2 = dist y p₀ ^ 2 + 2 * ⟪y -ᵥ p₀, p₀ -ᵥ o⟫ + dist p₀ o ^ 2 := by
        rw [dist_eq_norm_vsub V y o, dist_eq_norm_vsub V y p₀, dist_eq_norm_vsub V p₀ o,
          ← vsub_add_vsub_cancel y p₀ o, norm_add_sq_real]
      have h2 : ⟪y -ᵥ p₀, p₀ -ᵥ o⟫ = -⟪y -ᵥ p₀, o -ᵥ p₀⟫ := by
        rw [← neg_vsub_eq_vsub_rev o p₀, inner_neg_right]
      linarith
    let c'' : P := (-(o -ᵥ p₀)) +ᵥ c'
    let R'' : ℝ := √(dist x₀ c' ^ 2 + dist o p₀ ^ 2)
    have hsub_c'' : S ⊆ Metric.sphere c'' R'' := by
      intro x hx
      rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      have hxc'' : x -ᵥ c'' = (x -ᵥ c') + (o -ᵥ p₀) := by
        dsimp [c'']
        rw [vsub_vadd_eq_vsub_sub, sub_neg_eq_add]
      have hinner_xc' : ⟪x -ᵥ c', o -ᵥ p₀⟫ = 0 := by
        have h1 := horth x (mem_affineSpan ℝ hx)
        have h2 := horth c' hc'pl
        rw [← vsub_sub_vsub_cancel_right x c' p₀, inner_sub_left, h1, h2, sub_zero]
      rw [dist_eq_norm_vsub V x c'', hxc'', norm_add_sq_real, hinner_xc', mul_zero, add_zero,
        ← dist_eq_norm_vsub V x c', ← dist_eq_norm_vsub V o p₀, Metric.mem_sphere.1 (hsub_c' hx)]
    have ho'' : o ∉ Metric.sphere c'' R'' := by
      rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      have hoc'' : o -ᵥ c'' = (2 : ℝ) • (o -ᵥ p₀) - (c' -ᵥ p₀) := by
        dsimp [c'']
        rw [vsub_vadd_eq_vsub_sub, sub_neg_eq_add, ← vsub_sub_vsub_cancel_right o c' p₀]
        module
      have hinner_c'p₀ : ⟪o -ᵥ p₀, c' -ᵥ p₀⟫ = 0 := by
        rw [real_inner_comm]
        exact horth c' hc'pl
      have hdist_oc'' : dist o c'' ^ 2 = 4 * dist o p₀ ^ 2 + dist c' p₀ ^ 2 := by
        rw [dist_eq_norm_vsub V o c'', hoc'', norm_sub_sq_real, norm_smul, real_inner_smul_left,
          hinner_c'p₀, mul_zero, mul_zero, sub_zero, Real.norm_eq_abs, mul_pow, sq_abs,
          ← dist_eq_norm_vsub V o p₀, ← dist_eq_norm_vsub V c' p₀]
        norm_num
      have hdist_oc' : dist x₀ c' ^ 2 = dist o p₀ ^ 2 + dist c' p₀ ^ 2 := by
        have hp := hpyth_o c' hc'pl
        rw [dist_comm c' o, Metric.mem_sphere.1 ho', dist_comm p₀ o] at hp
        linarith
      nlinarith [sq_pos_of_pos hdist_op₀]
    exact concyclic_inversion_of_notMem hsub_c'' hcop ho''
  · exact concyclic_inversion_of_notMem hsub_c' hcop ho'

end EuclideanGeometry
