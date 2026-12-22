module

public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pedal Points, the Wallace-Simson Theorem, and Angle-Bisector Reflections

This module develops pedal points of simplices and triangles, triangle sidelines and Simson affine
spans, the full planar Wallace-Simson theorem characterizing the circumcircle via collinearity of
pedal points, and interior angle-bisector lines and reflections over Euclidean affine spaces:

* **Simplex pedal points, triangle sidelines, and Simson affine spans**: `Affine.Simplex.pedalPoint`
  projects any ambient point orthogonally onto the facet opposite a vertex, specializing at that
  vertex to `Affine.Simplex.altitudeFoot`, with unique orthogonal characterization and isometric
  covariance. Specializing to triangles ($n = 2$), `Affine.Triangle.sideline` and
  `Affine.Triangle.simsonLine` have complete incidence, dimension, empty three-sideline
  intersection, and non-coincidence APIs (`Affine.Triangle.exists_pedalPoint_ne`).
* **Planar Wallace-Simson theorem**: in any two-dimensional Euclidean affine plane
  (`[Fact (Module.finrank ℝ V = 2)]`), the three pedal points of `p` on `t` are collinear if and
  only if `p ∈ t.circumsphere` (`Affine.Triangle.collinear_pedalPoint_iff_mem_circumsphere`), in
  which case `t.simsonLine p` is one-dimensional and is the unique affine line containing all three
  pedal points.
* **Interior angle-bisector lines and sideline reflections**: in any Euclidean affine space,
  `Affine.Triangle.angleBisectorVec` and `Affine.Triangle.angleBisectorLine` define the interior
  angle bisector at vertex `i`, bisect the unoriented interior angle, swap the two unit edge
  vectors under orthogonal linear reflection, and reflect `t.sideline j` onto `t.sideline k`.
* **Planar complex benchmarks**: explicit positive and negative Wallace-Simson witnesses on the
  inscribed right-isosceles triangle `(1, I, -1)` in `ℂ`.

## Main declarations

* `Affine.Simplex.pedalPoint`, `Affine.Simplex.pedalPoint_vertex_eq_altitudeFoot`,
  `Affine.Simplex.eq_pedalPoint_iff`, `Affine.Simplex.pedalPoint_map`: simplex pedal points,
  altitude-foot specialization, orthogonal characterization, and isometric covariance.
* `Affine.Triangle.sideline`, `Affine.Triangle.simsonLine`,
  `Affine.Triangle.finrank_direction_sideline`, `Affine.Triangle.exists_pedalPoint_ne`: triangle
  sidelines, Simson affine spans, direction rank, and non-coincidence of pedal points.
* `Affine.Triangle.collinear_pedalPoint_iff_mem_circumsphere`,
  `Affine.Triangle.finrank_direction_simsonLine_of_mem_circumsphere`,
  `Affine.Triangle.simsonLine_eq_of_forall_pedalPoint_mem`: the planar Wallace-Simson equivalence
  and uniqueness of the Simson line.
* `Affine.Triangle.angleBisectorVec`, `Affine.Triangle.angleBisectorLine`,
  `Affine.Triangle.angleBisectorVec_ne_zero`, `Affine.Triangle.angle_angleBisectorVec_vadd`,
  `Affine.Triangle.reflection_angleBisectorLine_self`,
  `Affine.Triangle.image_reflection_angleBisectorLine_sideline`: interior angle bisectors, angle
  bisection, and sideline reflection symmetry.
* `EuclideanGeometry.unitCircleRightTriangle`,
  `EuclideanGeometry.collinear_pedalPoint_unitCircleRightTriangle_neg_I`,
  `EuclideanGeometry.not_collinear_pedalPoint_unitCircleRightTriangle_zero`: positive and negative
  Wallace-Simson benchmarks in `ℂ`.

## References

* Michael Q. Rieck, *The Deltoid Curve and Triangle Transformations*, arXiv:2307.09219 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open AffineSubspace EuclideanGeometry
open scoped RealInnerProductSpace

namespace Affine

namespace Simplex

section PedalPoint

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- The `i`-th pedal point of an ambient point `p` with respect to an `n`-simplex `s` ($n \ge 1$):
the orthogonal projection of `p` onto the affine span of the facet opposite vertex `i`. -/
noncomputable def pedalPoint {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) (p : P) : P :=
  (s.faceOpposite i).orthogonalProjectionSpan p

/-- Definitional unfolding of `Affine.Simplex.pedalPoint`. -/
theorem pedalPoint_def {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) (p : P) :
    s.pedalPoint i p = (s.faceOpposite i).orthogonalProjectionSpan p := rfl

/-- Projecting vertex `s.points i` onto its opposite facet yields `s.altitudeFoot i`. -/
@[simp] theorem pedalPoint_vertex_eq_altitudeFoot {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) : s.pedalPoint i (s.points i) = s.altitudeFoot i := rfl

/-- Reindexing a simplex permutes its pedal points contravariantly along the index equivalence. -/
@[simp] theorem pedalPoint_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) (i : Fin (m + 1)) (p : P) :
    (s.reindex e).pedalPoint i p = s.pedalPoint (e.symm i) p :=
  orthogonalProjectionSpan_congr (s.range_faceOpposite_reindex e i) rfl

/-- The `i`-th pedal point lies in the affine span of `(s.faceOpposite i).points`. -/
theorem pedalPoint_mem_affineSpan_faceOpposite {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (p : P) :
    s.pedalPoint i p ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) :=
  orthogonalProjection_mem p

/-- The `i`-th pedal point lies in `affineSpan ℝ (s.points '' {i}ᶜ)`. -/
@[simp] theorem pedalPoint_mem_affineSpan_image_compl {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (p : P) : s.pedalPoint i p ∈ affineSpan ℝ (s.points '' {i}ᶜ) := by
  rw [← s.range_faceOpposite_points]
  exact s.pedalPoint_mem_affineSpan_faceOpposite i p

/-- Every pedal point of `s` lies in the affine span of the vertices of `s`. -/
theorem pedalPoint_mem_affineSpan {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) : s.pedalPoint i p ∈ affineSpan ℝ (Set.range s.points) :=
  mem_of_le_of_mem (affineSpan_mono ℝ (Set.image_subset_range _ _))
    (s.pedalPoint_mem_affineSpan_image_compl i p)

/-- The displacement from `s.pedalPoint i p` to `p` is orthogonal to the opposite facet span. -/
theorem vsub_pedalPoint_mem_direction_orthogonal {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (p : P) :
    p -ᵥ s.pedalPoint i p ∈ (affineSpan ℝ (s.points '' {i}ᶜ)).directionᗮ := by
  rw [← s.range_faceOpposite_points]
  exact vsub_orthogonalProjection_mem_direction_orthogonal _ p

/-- Unique orthogonal characterization of `s.pedalPoint i p`: a point `q` equals `s.pedalPoint i p`
if and only if `q` lies in `affineSpan ℝ (s.points '' {i}ᶜ)` and `p -ᵥ q` is orthogonal to the
direction of that facet span. -/
theorem eq_pedalPoint_iff {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) (p : P)
    {q : P} :
    q = s.pedalPoint i p ↔
      q ∈ affineSpan ℝ (s.points '' {i}ᶜ) ∧
        p -ᵥ q ∈ (affineSpan ℝ (s.points '' {i}ᶜ)).directionᗮ := by
  rw [eq_comm, pedalPoint_def, orthogonalProjectionSpan, coe_orthogonalProjection_eq_iff_mem,
    s.range_faceOpposite_points]

/-- `s.pedalPoint i p` equals `p` if and only if `p` lies in `affineSpan ℝ (s.points '' {i}ᶜ)`. -/
@[simp] theorem pedalPoint_eq_self_iff {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    {p : P} : s.pedalPoint i p = p ↔ p ∈ affineSpan ℝ (s.points '' {i}ᶜ) := by
  rw [eq_comm, s.eq_pedalPoint_iff i p]
  simp [vsub_self]

/-- Affine isometries commute with `Affine.Simplex.pedalPoint`. -/
@[simp] theorem pedalPoint_map {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂)
    (i : Fin (n + 1)) (p : P) :
    (s.map f.toAffineMap f.injective).pedalPoint i (f p) = f (s.pedalPoint i p) := by
  symm
  rw [(s.map f.toAffineMap f.injective).eq_pedalPoint_iff i (f p)]
  have himg : (s.map f.toAffineMap f.injective).points '' {i}ᶜ =
      f.toAffineMap '' (s.points '' {i}ᶜ) := by
    rw [Simplex.map_points, Set.image_comp]
  rw [himg, ← AffineSubspace.map_span]
  refine ⟨AffineSubspace.mem_map_of_mem f.toAffineMap (s.pedalPoint_mem_affineSpan_image_compl i p),
    ?_⟩
  rw [AffineSubspace.map_direction, Submodule.mem_orthogonal]
  intro u hu
  rcases Submodule.mem_map.mp hu with ⟨v, hv, rfl⟩
  have hvsub : f p -ᵥ f (s.pedalPoint i p) = f.linearIsometry (p -ᵥ s.pedalPoint i p) := by
    rw [← AffineIsometry.coe_toAffineMap, ← AffineMap.linear_apply_vsub,
      AffineIsometry.linear_eq_linearIsometry]
    rfl
  rw [hvsub, AffineIsometry.linear_eq_linearIsometry, LinearIsometry.coe_toLinearMap,
    f.linearIsometry.inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal hv (s.vsub_pedalPoint_mem_direction_orthogonal i p)

end PedalPoint

end Simplex

namespace Triangle

section SidelineAndSimson

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

private lemma compl_singleton_eq_pair {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    ({i}ᶜ : Set (Fin 3)) = {j, k} := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, Fin.ext_iff]
  omega

private lemma finset_compl_singleton_eq_pair {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) : ({i}ᶜ : Finset (Fin 3)) = {j, k} := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]
  omega

/-- The `i`-th sideline of an affine triangle `t`: the affine line spanned by the two vertices
other than `t.points i`. -/
noncomputable def sideline (t : Triangle ℝ P) (i : Fin 3) : AffineSubspace ℝ P :=
  affineSpan ℝ (t.points '' {i}ᶜ)

/-- Definitional unfolding of `Affine.Triangle.sideline`. -/
theorem sideline_def (t : Triangle ℝ P) (i : Fin 3) :
    t.sideline i = affineSpan ℝ (t.points '' {i}ᶜ) := rfl

/-- Direction submodule of `t.sideline i`. -/
theorem direction_sideline (t : Triangle ℝ P) (i : Fin 3) :
    (t.sideline i).direction = vectorSpan ℝ (t.points '' {i}ᶜ) :=
  direction_affineSpan ℝ _

/-- Every vertex `t.points j` with `j ≠ i` lies on `t.sideline i`. -/
theorem mem_sideline_of_ne (t : Triangle ℝ P) {i j : Fin 3} (hj : j ≠ i) :
    t.points j ∈ t.sideline i :=
  subset_affineSpan ℝ _ ⟨j, hj, rfl⟩

/-- Every triangle sideline is nonempty. -/
instance instNonemptySideline (t : Triangle ℝ P) (i : Fin 3) : Nonempty (t.sideline i) :=
  ⟨⟨t.points (i + 1), t.mem_sideline_of_ne (by fin_cases i <;> decide)⟩⟩

/-- The direction of every triangle sideline is finite-dimensional. -/
instance instFiniteDimensionalDirectionSideline (t : Triangle ℝ P) (i : Fin 3) :
    FiniteDimensional ℝ (t.sideline i).direction := by
  rw [direction_sideline]
  exact FiniteDimensional.span_of_finite ℝ ((Set.toFinite _).vsub (Set.toFinite _))

/-- The direction of every triangle sideline admits an orthogonal projection. -/
instance instHasOrthogonalProjectionDirectionSideline (t : Triangle ℝ P) (i : Fin 3) :
    (t.sideline i).direction.HasOrthogonalProjection := inferInstance

/-- The `i`-th pedal point of `p` lies on `t.sideline i`. -/
@[simp] theorem pedalPoint_mem_sideline (t : Triangle ℝ P) (i : Fin 3) (p : P) :
    t.pedalPoint i p ∈ t.sideline i :=
  t.pedalPoint_mem_affineSpan_image_compl i p

/-- The displacement `p -ᵥ t.pedalPoint i p` is orthogonal to `(t.sideline i).direction`. -/
theorem vsub_pedalPoint_mem_sideline_direction_orthogonal (t : Triangle ℝ P) (i : Fin 3) (p : P) :
    p -ᵥ t.pedalPoint i p ∈ (t.sideline i).directionᗮ :=
  t.vsub_pedalPoint_mem_direction_orthogonal i p

/-- Sideline-form orthogonal characterization of `t.pedalPoint i p`. -/
theorem eq_pedalPoint_sideline_iff (t : Triangle ℝ P) (i : Fin 3) (p : P) {q : P} :
    q = t.pedalPoint i p ↔ q ∈ t.sideline i ∧ p -ᵥ q ∈ (t.sideline i).directionᗮ :=
  t.eq_pedalPoint_iff i p

/-- `t.pedalPoint i p = p` if and only if `p ∈ t.sideline i`. -/
theorem pedalPoint_eq_self_sideline_iff (t : Triangle ℝ P) (i : Fin 3) {p : P} :
    t.pedalPoint i p = p ↔ p ∈ t.sideline i :=
  t.pedalPoint_eq_self_iff i

/-- Vertex `t.points i` never lies on its opposite sideline `t.sideline i`. -/
@[simp] theorem notMem_sideline_self (t : Triangle ℝ P) (i : Fin 3) :
    t.points i ∉ t.sideline i := by
  have h := t.independent.notMem_affineSpan_sdiff i Set.univ
  have hs : (Set.univ \ {i} : Set (Fin 3)) = {i}ᶜ := by ext x; simp
  rwa [hs] at h

/-- Vertex `t.points j` lies on `t.sideline i` if and only if `j ≠ i`. -/
@[simp, grind =] theorem mem_sideline_iff_ne (t : Triangle ℝ P) (i j : Fin 3) :
    t.points j ∈ t.sideline i ↔ j ≠ i := by
  refine ⟨fun h hj ↦ ?_, t.mem_sideline_of_ne⟩
  subst hj
  exact t.notMem_sideline_self j h

/-- For pairwise distinct indices `i, j, k : Fin 3`, `t.sideline i` equals the affine line
`line[ℝ, t.points j, t.points k]`. -/
theorem sideline_eq_line (t : Triangle ℝ P) {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) : t.sideline i = line[ℝ, t.points j, t.points k] := by
  rw [sideline_def, compl_singleton_eq_pair hji hki hjk, Set.image_pair]

/-- Mapping a triangle by an affine isometry maps each sideline via `f.toAffineMap`. -/
theorem sideline_map (t : Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin 3) :
    sideline (t.map f.toAffineMap f.injective) i = (t.sideline i).map f.toAffineMap := by
  rw [sideline_def, sideline_def, AffineSubspace.map_span, Simplex.map_points, Set.image_comp]

/-- Every sideline of a triangle has one-dimensional direction. -/
@[simp] theorem finrank_direction_sideline (t : Triangle ℝ P) (i : Fin 3) :
    Module.finrank ℝ (t.sideline i).direction = 1 := by
  classical
  have hc : ({i}ᶜ : Finset (Fin 3)).card = 1 + 1 := by fin_cases i <;> decide
  rw [direction_sideline, ← Finset.coe_singleton, ← Finset.coe_compl, ← Finset.coe_image,
    t.independent.finrank_vectorSpan_image_finset hc]

/-- The three sidelines of an affine triangle have empty common intersection. -/
theorem iInter_sideline_eq_empty (t : Triangle ℝ P) :
    (⋂ i : Fin 3, (t.sideline i : Set P)) = ∅ := by
  ext q
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  by_contra! hmem
  have h01 : q ∈ (t.sideline 0 ⊓ t.sideline 1 : AffineSubspace ℝ P) := ⟨hmem 0, hmem 1⟩
  rw [sideline_def, sideline_def, t.independent.inf_affineSpan_eq_affineSpan_inter] at h01
  have hinter : ({0}ᶜ ∩ {1}ᶜ : Set (Fin 3)) = {2} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [hinter, Set.image_singleton, mem_affineSpan_singleton] at h01
  exact t.notMem_sideline_self 2 (h01 ▸ hmem 2)

/-- The Simson affine span of a point `p` with respect to a triangle `t`, spanned by its three
pedal points on the sidelines of `t` (the Simson line when `p ∈ t.circumsphere`). -/
noncomputable def simsonLine (t : Triangle ℝ P) (p : P) : AffineSubspace ℝ P :=
  affineSpan ℝ (Set.range fun i : Fin 3 ↦ t.pedalPoint i p)

/-- Definitional unfolding of `Affine.Triangle.simsonLine`. -/
theorem simsonLine_def (t : Triangle ℝ P) (p : P) :
    t.simsonLine p = affineSpan ℝ (Set.range fun i : Fin 3 ↦ t.pedalPoint i p) := rfl

/-- Each pedal point `t.pedalPoint i p` belongs to `t.simsonLine p`. -/
@[simp] theorem pedalPoint_mem_simsonLine (t : Triangle ℝ P) (p : P) (i : Fin 3) :
    t.pedalPoint i p ∈ t.simsonLine p :=
  mem_affineSpan ℝ (Set.mem_range_self i)

/-- Every `t.simsonLine p` is nonempty. -/
instance instNonemptySimsonLine (t : Triangle ℝ P) (p : P) : Nonempty (t.simsonLine p) :=
  ⟨⟨t.pedalPoint 0 p, t.pedalPoint_mem_simsonLine p 0⟩⟩

/-- The direction of `t.simsonLine p` is finite-dimensional. -/
instance instFiniteDimensionalDirectionSimsonLine (t : Triangle ℝ P) (p : P) :
    FiniteDimensional ℝ (t.simsonLine p).direction := by
  rw [simsonLine_def, direction_affineSpan]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).vsub (Set.finite_range _))

/-- The direction of `t.simsonLine p` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionDirectionSimsonLine (t : Triangle ℝ P) (p : P) :
    (t.simsonLine p).direction.HasOrthogonalProjection := inferInstance

/-- Affine isometries transport `Affine.Triangle.simsonLine` covariantly. -/
@[simp] theorem simsonLine_map (t : Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) (p : P) :
    simsonLine (t.map f.toAffineMap f.injective) (f p) = (t.simsonLine p).map f.toAffineMap := by
  rw [simsonLine_def, simsonLine_def, AffineSubspace.map_span]
  congr 1
  ext q
  simp [Simplex.pedalPoint_map]

/-- For every triangle `t` and every ambient point `p`, at least two of the three pedal points of
`p` on `t` are distinct. -/
theorem exists_pedalPoint_ne (t : Triangle ℝ P) (p : P) :
    ∃ i j : Fin 3, t.pedalPoint i p ≠ t.pedalPoint j p := by
  by_contra! hall
  have hmem : t.pedalPoint 0 p ∈ ⋂ i : Fin 3, (t.sideline i : Set P) :=
    Set.mem_iInter.mpr fun i ↦ hall 0 i ▸ t.pedalPoint_mem_sideline i p
  rw [t.iInter_sideline_eq_empty] at hmem
  exact hmem

end SidelineAndSimson

section WallaceSimson

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma add_conj_eq_zero_of_real_inner_eq_zero {u v : ℂ} (h : ⟪u, v⟫ = 0) :
    u * starRingEnd ℂ v + starRingEnd ℂ u * v = 0 := by
  rw [Complex.inner] at h
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h ⊢
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_im]
    ring

private lemma complex_two_mul_unit_pedal {a b q x : ℂ} {r : ℝ}
    (ha : a * starRingEnd ℂ a = 1) (hb : b * starRingEnd ℂ b = 1) (hab : a ≠ b)
    (hx : x = (r : ℂ) * (b - a) + a) (horth : ⟪q - x, b - a⟫ = 0) :
    2 * x = q + a + b - a * b * starRingEnd ℂ q := by
  set ca := starRingEnd ℂ a
  set cb := starRingEnd ℂ b
  set cq := starRingEnd ℂ q
  set cx := starRingEnd ℂ x
  have hcx : cx = (r : ℂ) * (cb - ca) + ca := by
    simp only [cx, ca, cb, hx, map_add, map_mul, map_sub, Complex.conj_ofReal]
  have hsum : a * b * cx + x = a + b := by
    rw [hcx, hx]
    linear_combination (r : ℂ) * a * hb + (b - (r : ℂ) * b) * ha
  have horth_c : (q - x) * (cb - ca) + (cq - cx) * (b - a) = 0 := by
    simpa only [ca, cb, cq, cx, map_sub] using add_conj_eq_zero_of_real_inner_eq_zero horth
  have hprod : (-(q - x) + a * b * (cq - cx)) * (b - a) = 0 := by
    linear_combination a * b * horth_c - a * (q - x) * hb + b * (q - x) * ha
  have hlin : -(q - x) + a * b * (cq - cx) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hab.symm)
  linear_combination hlin + hsum

private lemma collinear_range_fin_three_complex_iff (m : Fin 3 → ℂ) :
    Collinear ℝ (Set.range m) ↔
      2 * (m 0 - m 2) * starRingEnd ℂ (2 * (m 1 - m 2)) -
        starRingEnd ℂ (2 * (m 0 - m 2)) * (2 * (m 1 - m 2)) = 0 := by
  set u : ℂ := 2 * (m 0 - m 2)
  set v : ℂ := 2 * (m 1 - m 2)
  rw [collinear_iff_of_mem (Set.mem_range_self (2 : Fin 3))]
  constructor
  · rintro ⟨w, hw⟩
    rcases hw (m 0) (Set.mem_range_self 0) with ⟨r₀, hr₀⟩
    rcases hw (m 1) (Set.mem_range_self 1) with ⟨r₁, hr₁⟩
    have hu : u = 2 * (r₀ : ℂ) * w := by simp only [u, hr₀, vadd_eq_add, Complex.real_smul]; ring
    have hv : v = 2 * (r₁ : ℂ) * w := by simp only [v, hr₁, vadd_eq_add, Complex.real_smul]; ring
    rw [hu, hv]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal]
    ring
  · intro hdet
    by_cases hv : v = 0
    · have hm12 : m 1 = m 2 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left two_ne_zero)
      refine ⟨m 0 - m 2, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hm12]⟩
      · exact ⟨0, by simp⟩
    · refine ⟨v, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · set z : ℂ := u * starRingEnd ℂ v
        have hz_conj : starRingEnd ℂ z = z := by
          simp only [z, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          exact (sub_eq_zero.mp hdet).symm
        have hz_im : z.im = 0 := by
          have := congrArg Complex.im hz_conj
          simp only [Complex.conj_im] at this
          linarith
        have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz_im]
        have hnsq_ne : (Complex.normSq v : ℝ) ≠ 0 := Complex.normSq_eq_zero.not.mpr hv
        have hnsq_c : (Complex.normSq v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_ne
        have huv : u * (Complex.normSq v : ℂ) = (z.re : ℂ) * v := by
          calc
            u * (Complex.normSq v : ℂ) = u * (v * starRingEnd ℂ v) := by rw [Complex.mul_conj]
            _ = z * v := by simp only [z]; ring
            _ = (z.re : ℂ) * v := congrArg (· * v) hz_eq
        refine ⟨z.re / (2 * Complex.normSq v), ?_⟩
        simp only [Fin.zero_eta, vadd_eq_add, Complex.real_smul]
        apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hnsq_c)
        have hcast : ((z.re / (2 * Complex.normSq v) : ℝ) : ℂ) * v *
            (2 * (Complex.normSq v : ℂ)) = (z.re : ℂ) * v := by
          push_cast; field_simp [hnsq_c]
        calc
          m 0 * (2 * (Complex.normSq v : ℂ))
              = u * (Complex.normSq v : ℂ) + m 2 * (2 * (Complex.normSq v : ℂ)) := by
                simp only [u]; ring
          _ = (z.re : ℂ) * v + m 2 * (2 * (Complex.normSq v : ℂ)) := by rw [huv]
          _ = (((z.re / (2 * Complex.normSq v) : ℝ) : ℂ) * v + m 2) *
                (2 * (Complex.normSq v : ℂ)) := by rw [add_mul, hcast]
      · refine ⟨1 / 2, ?_⟩
        simp only [Fin.mk_one, v, vadd_eq_add, Complex.real_smul]; push_cast; ring
      · exact ⟨0, by simp⟩

private lemma collinear_range_comp_affineMap {P₁ P₂ ι : Type*} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[ℝ] P₂) {g : ι → P₁} (hg : Collinear ℝ (Set.range g)) :
    Collinear ℝ (Set.range (f ∘ g)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hg ⊢
  rcases hg with ⟨p₀, v, hv⟩
  refine ⟨f p₀, f.linear v, ?_⟩
  rintro _ ⟨i, rfl⟩
  rcases hv (g i) (Set.mem_range_self i) with ⟨r, hr⟩
  exact ⟨r, by simp [hr, AffineMap.map_vadd]⟩

private lemma collinear_range_comp_affineEquiv {P₁ P₂ ι : Type*} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (g : ι → P₁) :
    Collinear ℝ (Set.range (e ∘ g)) ↔ Collinear ℝ (Set.range g) := by
  refine ⟨fun h ↦ ?_, collinear_range_comp_affineMap e.toAffineMap⟩
  have hsymm := collinear_range_comp_affineMap e.symm.toAffineMap h
  have hcomp : (e.symm.toAffineMap ∘ (e ∘ g)) = g := by ext i; simp
  rwa [hcomp] at hsymm

private lemma complex_unit_simson_det {z m : Fin 3 → ℂ} {q : ℂ}
    (hz : ∀ k, z k * starRingEnd ℂ (z k) = 1)
    (hm0 : 2 * m 0 = q + z 1 + z 2 - z 1 * z 2 * starRingEnd ℂ q)
    (hm1 : 2 * m 1 = q + z 0 + z 2 - z 0 * z 2 * starRingEnd ℂ q)
    (hm2 : 2 * m 2 = q + z 0 + z 1 - z 0 * z 1 * starRingEnd ℂ q) :
    z 0 * z 1 * z 2 *
        (2 * (m 0 - m 2) * starRingEnd ℂ (2 * (m 1 - m 2)) -
          starRingEnd ℂ (2 * (m 0 - m 2)) * (2 * (m 1 - m 2))) =
      -(z 0 - z 2) * (z 1 - z 2) * (z 0 - z 1) * (1 - q * starRingEnd ℂ q) := by
  set u : ℂ := 2 * (m 0 - m 2)
  set v : ℂ := 2 * (m 1 - m 2)
  have hu : u = -(z 0 - z 2) * (1 - z 1 * starRingEnd ℂ q) := by
    calc
      u = 2 * m 0 - 2 * m 2 := by simp only [u]; ring
      _ = -(z 0 - z 2) * (1 - z 1 * starRingEnd ℂ q) := by rw [hm0, hm2]; ring
  have hv : v = -(z 1 - z 2) * (1 - z 0 * starRingEnd ℂ q) := by
    calc
      v = 2 * m 1 - 2 * m 2 := by simp only [v]; ring
      _ = -(z 1 - z 2) * (1 - z 0 * starRingEnd ℂ q) := by rw [hm1, hm2]; ring
  have hc02 : -z 0 * z 2 * (starRingEnd ℂ (z 0) - starRingEnd ℂ (z 2)) = z 0 - z 2 := by
    linear_combination -z 2 * hz 0 + z 0 * hz 2
  have hc1q : z 1 * (1 - starRingEnd ℂ (z 1) * q) = z 1 - q := by linear_combination -q * hz 1
  have hc12 : -z 1 * z 2 * (starRingEnd ℂ (z 1) - starRingEnd ℂ (z 2)) = z 1 - z 2 := by
    linear_combination -z 2 * hz 1 + z 1 * hz 2
  have hc0q : z 0 * (1 - starRingEnd ℂ (z 0) * q) = z 0 - q := by linear_combination -q * hz 0
  have hcu : z 0 * z 1 * z 2 * starRingEnd ℂ u = (z 0 - z 2) * (z 1 - q) := by
    rw [hu]
    simp only [map_mul, map_neg, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      z 0 * z 1 * z 2 * (-(starRingEnd ℂ (z 0) - starRingEnd ℂ (z 2)) *
          (1 - starRingEnd ℂ (z 1) * q))
          = (-z 0 * z 2 * (starRingEnd ℂ (z 0) - starRingEnd ℂ (z 2))) *
              (z 1 * (1 - starRingEnd ℂ (z 1) * q)) := by ring
      _ = (z 0 - z 2) * (z 1 - q) := by rw [hc02, hc1q]
  have hcv : z 0 * z 1 * z 2 * starRingEnd ℂ v = (z 1 - z 2) * (z 0 - q) := by
    rw [hv]
    simp only [map_mul, map_neg, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      z 0 * z 1 * z 2 * (-(starRingEnd ℂ (z 1) - starRingEnd ℂ (z 2)) *
          (1 - starRingEnd ℂ (z 0) * q))
          = (-z 1 * z 2 * (starRingEnd ℂ (z 1) - starRingEnd ℂ (z 2))) *
              (z 0 * (1 - starRingEnd ℂ (z 0) * q)) := by ring
      _ = (z 1 - z 2) * (z 0 - q) := by rw [hc12, hc0q]
  calc
    z 0 * z 1 * z 2 * (u * starRingEnd ℂ v - starRingEnd ℂ u * v)
        = u * (z 0 * z 1 * z 2 * starRingEnd ℂ v) -
            (z 0 * z 1 * z 2 * starRingEnd ℂ u) * v := by ring
    _ = -(z 0 - z 2) * (z 1 - z 2) * (z 0 - z 1) * (1 - q * starRingEnd ℂ q) := by
        rw [hcu, hcv, hu, hv]; ring

/-- **Wallace-Simson theorem**: in a two-dimensional Euclidean affine plane, the three pedal points
of `p` on the sidelines of `t` are collinear if and only if `p` lies on `t.circumsphere`. -/
theorem collinear_pedalPoint_iff_mem_circumsphere [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) (p : P) :
    Collinear ℝ (Set.range fun i : Fin 3 ↦ t.pedalPoint i p) ↔ p ∈ t.circumsphere := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let bV : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
  let eV : V ≃ₗᵢ[ℝ] ℂ := (Complex.isometryOfOrthonormal bV).symm
  let ψ : P ≃ᵃⁱ[ℝ] ℂ :=
    (AffineIsometryEquiv.vaddConst ℝ t.circumcenter).symm.trans eV.toAffineIsometryEquiv
  have hR_pos : 0 < t.circumradius := t.circumradius_pos
  have hR_ne : t.circumradius ≠ 0 := hR_pos.ne'
  have hRc_ne : (t.circumradius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
  let scaleEquiv : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ (t.circumradius : ℂ)⁻¹ * z
      invFun := fun z ↦ (t.circumradius : ℂ) * z
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm]
      left_inv := fun z ↦ mul_inv_cancel_left₀ hRc_ne z
      right_inv := fun z ↦ inv_mul_cancel_left₀ hRc_ne z }
  let φ : P ≃ᵃ[ℝ] ℂ := ψ.toAffineEquiv.trans scaleEquiv.toAffineEquiv
  set z : Fin 3 → ℂ := fun k ↦ φ (t.points k)
  set q : ℂ := φ p
  set m : Fin 3 → ℂ := fun k ↦ φ (t.pedalPoint k p)
  have hψ_apply (x : P) : ψ x = eV (x -ᵥ t.circumcenter) := rfl
  have hφ_apply (x : P) : φ x = (t.circumradius : ℂ)⁻¹ * ψ x := rfl
  have hψ_norm (x : P) : ‖ψ x‖ = dist x t.circumcenter := by
    rw [hψ_apply, eV.norm_map, dist_eq_norm_vsub]
  have hz_unit (k : Fin 3) : z k * starRingEnd ℂ (z k) = 1 := by
    have hnorm : ‖z k‖ = 1 := by
      simp only [z, hφ_apply, norm_mul, norm_inv, Complex.norm_of_nonneg hR_pos.le,
        hψ_norm, t.dist_circumcenter_eq_circumradius k, inv_mul_cancel₀ hR_ne]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hz_inj : Function.Injective z := φ.injective.comp t.independent.injective
  have hpedal {i j l : Fin 3} (hji : j ≠ i) (hli : l ≠ i) (hjl : j ≠ l) :
      2 * m i = q + z j + z l - z j * z l * starRingEnd ℂ q := by
    have hmem_line : t.pedalPoint i p ∈ line[ℝ, t.points j, t.points l] := by
      rw [← t.sideline_eq_line hji hli hjl]; exact t.pedalPoint_mem_sideline i p
    rcases mem_vectorSpan_pair_rev.mp (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      hmem_line (left_mem_affineSpan_pair ℝ _ _)) with ⟨r, hr⟩
    have hpt : t.pedalPoint i p = r • (t.points l -ᵥ t.points j) +ᵥ t.points j := by
      rw [hr, vsub_vadd]
    have hmi : m i = (r : ℂ) * (z l - z j) + z j := by
      have hψ_vadd : ψ (t.pedalPoint i p) = r • (ψ (t.points l) - ψ (t.points j)) +
          ψ (t.points j) := by
        rw [hpt, hψ_apply, hψ_apply, hψ_apply, vadd_vsub_assoc, map_add, map_smul,
          ← map_sub, vsub_sub_vsub_cancel_right]
      simp only [m, z, hφ_apply, hψ_vadd, Complex.real_smul]; ring
    have horth_P : ⟪p -ᵥ t.pedalPoint i p, t.points l -ᵥ t.points j⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (vsub_mem_direction (t.mem_sideline_of_ne hli) (t.mem_sideline_of_ne hji))
        (t.vsub_pedalPoint_mem_sideline_direction_orthogonal i p)
    have horth_ψ : ⟪ψ p - ψ (t.pedalPoint i p), ψ (t.points l) - ψ (t.points j)⟫ = 0 := by
      rw [hψ_apply, hψ_apply, ← map_sub, vsub_sub_vsub_cancel_right,
        hψ_apply, hψ_apply, ← map_sub, vsub_sub_vsub_cancel_right, eV.inner_map_map, horth_P]
    have horth_C : ⟪q - m i, z l - z j⟫ = 0 := by
      have hq_sub : q - m i = t.circumradius⁻¹ • (ψ p - ψ (t.pedalPoint i p)) := by
        simp only [q, m, hφ_apply, Complex.real_smul, Complex.ofReal_inv, mul_sub]
      have hz_sub : z l - z j = t.circumradius⁻¹ • (ψ (t.points l) - ψ (t.points j)) := by
        simp only [z, hφ_apply, Complex.real_smul, Complex.ofReal_inv, mul_sub]
      rw [hq_sub, hz_sub, real_inner_smul_left, real_inner_smul_right, horth_ψ, mul_zero, mul_zero]
    exact complex_two_mul_unit_pedal (hz_unit j) (hz_unit l) (hz_inj.ne hjl) hmi horth_C
  have hkey := complex_unit_simson_det hz_unit
    (hpedal (by decide) (by decide) (by decide))
    (hpedal (by decide) (by decide) (by decide))
    (hpedal (by decide) (by decide) (by decide))
  have hprod_z_ne : z 0 * z 1 * z 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (left_ne_zero_of_mul_eq_one (hz_unit 0))
        (left_ne_zero_of_mul_eq_one (hz_unit 1)))
      (left_ne_zero_of_mul_eq_one (hz_unit 2))
  have hdiff_ne : -(z 0 - z 2) * (z 1 - z 2) * (z 0 - z 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hz_inj.ne (by decide))))
        (sub_ne_zero.mpr (hz_inj.ne (by decide))))
      (sub_ne_zero.mpr (hz_inj.ne (by decide)))
  rw [(collinear_range_comp_affineEquiv φ (fun i : Fin 3 ↦ t.pedalPoint i p)).symm]
  change Collinear ℝ (Set.range m) ↔ p ∈ t.circumsphere
  rw [collinear_range_fin_three_complex_iff, ← mul_right_inj' hprod_z_ne, mul_zero, hkey,
    mul_eq_zero, or_iff_right hdiff_ne, sub_eq_zero, eq_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, Complex.ofReal_inj, sq_eq_one_iff,
    or_iff_left (by linarith [norm_nonneg q])]
  simp only [q, hφ_apply, norm_mul, norm_inv, Complex.norm_of_nonneg hR_pos.le, hψ_norm,
    inv_mul_eq_one₀ hR_ne, eq_comm]
  rfl

/-- When `p` lies on `t.circumsphere` in a two-dimensional Euclidean plane, its Simson line
`t.simsonLine p` has direction of `finrank` equal to `1`. -/
@[simp] theorem finrank_direction_simsonLine_of_mem_circumsphere [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) :
    Module.finrank ℝ (t.simsonLine p).direction = 1 := by
  have hcol : Collinear ℝ (Set.range fun i : Fin 3 ↦ t.pedalPoint i p) :=
    (t.collinear_pedalPoint_iff_mem_circumsphere p).mpr hp
  have hle : Module.finrank ℝ (t.simsonLine p).direction ≤ 1 := by
    rw [simsonLine_def, direction_affineSpan]; exact hcol.finrank_le_one
  rcases t.exists_pedalPoint_ne p with ⟨i, j, hij⟩
  have hmem_dir : t.pedalPoint i p -ᵥ t.pedalPoint j p ∈ (t.simsonLine p).direction :=
    vsub_mem_direction (t.pedalPoint_mem_simsonLine p i) (t.pedalPoint_mem_simsonLine p j)
  have hne_bot : (t.simsonLine p).direction ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem_dir; exact hij hmem_dir
  have hpos : 0 < Module.finrank ℝ (t.simsonLine p).direction :=
    Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hne_bot)
  omega

/-- Uniqueness of the Simson line: if `p ∈ t.circumsphere` in a two-dimensional Euclidean plane
and `L` is any affine line (`Module.finrank ℝ L.direction = 1`) containing all three pedal points
of `p`, then `t.simsonLine p = L`. -/
theorem simsonLine_eq_of_forall_pedalPoint_mem [Fact (Module.finrank ℝ V = 2)]
    {t : Triangle ℝ P} {p : P} (hp : p ∈ t.circumsphere) {L : AffineSubspace ℝ P}
    (hL : Module.finrank ℝ L.direction = 1) (hmem : ∀ i : Fin 3, t.pedalPoint i p ∈ L) :
    t.simsonLine p = L := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  have hle : t.simsonLine p ≤ L := by
    rw [simsonLine_def, affineSpan_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  refine (eq_iff_direction_eq_of_mem (t.pedalPoint_mem_simsonLine p 0) (hmem 0)).mpr ?_
  refine Submodule.eq_of_le_of_finrank_eq (direction_le hle) ?_
  rw [finrank_direction_simsonLine_of_mem_circumsphere hp, hL]

end WallaceSimson

section AngleBisector

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The interior angle-bisector direction vector at vertex `i` of a triangle `t`, equal to the sum
of the two unit edge vectors issuing from `t.points i`. -/
noncomputable def angleBisectorVec (t : Triangle ℝ P) (i : Fin 3) : V :=
  ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ‖t.points j -ᵥ t.points i‖⁻¹ • (t.points j -ᵥ t.points i)

/-- Definitional unfolding of `Affine.Triangle.angleBisectorVec`. -/
theorem angleBisectorVec_def (t : Triangle ℝ P) (i : Fin 3) :
    t.angleBisectorVec i =
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ‖t.points j -ᵥ t.points i‖⁻¹ • (t.points j -ᵥ t.points i) :=
  rfl

/-- Expansion of `t.angleBisectorVec i` for pairwise distinct vertices `i, j, k : Fin 3`. -/
theorem angleBisectorVec_eq_add (t : Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    t.angleBisectorVec i =
      ‖t.points j -ᵥ t.points i‖⁻¹ • (t.points j -ᵥ t.points i) +
        ‖t.points k -ᵥ t.points i‖⁻¹ • (t.points k -ᵥ t.points i) := by
  rw [angleBisectorVec_def, finset_compl_singleton_eq_pair hij.symm hik.symm hjk,
    Finset.sum_pair hjk]

/-- The interior angle-bisector vector `t.angleBisectorVec i` is always nonzero. -/
theorem angleBisectorVec_ne_zero (t : Triangle ℝ P) (i : Fin 3) :
    t.angleBisectorVec i ≠ 0 := by
  have hex : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  rcases hex with ⟨j, k, hij, hik, hjk⟩
  rw [t.angleBisectorVec_eq_add hij hik hjk]
  intro hzero
  set a : ℝ := ‖t.points j -ᵥ t.points i‖⁻¹
  set b : ℝ := ‖t.points k -ᵥ t.points i‖⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (norm_pos_iff.mpr
    (vsub_ne_zero.mpr (t.independent.injective.ne hij.symm)))
  have hb_pos : 0 < b := inv_pos.mpr (norm_pos_iff.mpr
    (vsub_ne_zero.mpr (t.independent.injective.ne hik.symm)))
  have hab_ne : a + b ≠ 0 := (add_pos ha_pos hb_pos).ne'
  have hvsub : (a + b) • (t.points i -ᵥ t.points k) = a • (t.points j -ᵥ t.points k) := by
    have hrel : a • ((t.points j -ᵥ t.points k) - (t.points i -ᵥ t.points k)) +
        b • (-(t.points i -ᵥ t.points k)) = 0 := by
      simpa only [vsub_sub_vsub_cancel_right, neg_vsub_eq_vsub_rev] using hzero
    calc
      (a + b) • (t.points i -ᵥ t.points k)
          = a • (t.points j -ᵥ t.points k) -
              (a • ((t.points j -ᵥ t.points k) - (t.points i -ᵥ t.points k)) +
                b • (-(t.points i -ᵥ t.points k))) := by module
      _ = a • (t.points j -ᵥ t.points k) := by rw [hrel, sub_zero]
  have hpi : t.points i = ((a + b)⁻¹ * a) • (t.points j -ᵥ t.points k) +ᵥ t.points k := by
    rw [eq_vadd_iff_vsub_eq, mul_smul, ← hvsub, inv_smul_smul₀ hab_ne]
  have hmem : t.points i ∈ t.sideline i := by
    rw [t.sideline_eq_line hik.symm hij.symm hjk.symm, hpi, vadd_left_mem_affineSpan_pair]
    exact ⟨(a + b)⁻¹ * a, rfl⟩
  exact t.notMem_sideline_self i hmem

/-- The interior angle-bisector affine line of a triangle `t` at vertex `i`. -/
noncomputable def angleBisectorLine (t : Triangle ℝ P) (i : Fin 3) : AffineSubspace ℝ P :=
  AffineSubspace.mk' (t.points i) (ℝ ∙ t.angleBisectorVec i)

/-- Definitional unfolding of `Affine.Triangle.angleBisectorLine`. -/
theorem angleBisectorLine_def (t : Triangle ℝ P) (i : Fin 3) :
    t.angleBisectorLine i = AffineSubspace.mk' (t.points i) (ℝ ∙ t.angleBisectorVec i) := rfl

/-- Direction submodule of `t.angleBisectorLine i`. -/
@[simp] theorem direction_angleBisectorLine (t : Triangle ℝ P) (i : Fin 3) :
    (t.angleBisectorLine i).direction = (ℝ ∙ t.angleBisectorVec i) :=
  direction_mk' (t.points i) _

/-- Vertex `t.points i` lies on `t.angleBisectorLine i`. -/
@[simp] theorem mem_angleBisectorLine_self (t : Triangle ℝ P) (i : Fin 3) :
    t.points i ∈ t.angleBisectorLine i :=
  self_mem_mk' (t.points i) _

/-- Every `t.angleBisectorLine i` is nonempty, witnessed by `t.points i`. -/
instance instNonemptyAngleBisectorLine (t : Triangle ℝ P) (i : Fin 3) :
    Nonempty (t.angleBisectorLine i) :=
  ⟨⟨t.points i, t.mem_angleBisectorLine_self i⟩⟩

/-- The direction of `t.angleBisectorLine i` is finite-dimensional. -/
instance instFiniteDimensionalDirectionAngleBisectorLine (t : Triangle ℝ P) (i : Fin 3) :
    FiniteDimensional ℝ (t.angleBisectorLine i).direction := by
  rw [direction_angleBisectorLine]; infer_instance

/-- The direction of `t.angleBisectorLine i` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionDirectionAngleBisectorLine (t : Triangle ℝ P) (i : Fin 3) :
    (t.angleBisectorLine i).direction.HasOrthogonalProjection := inferInstance

/-- Every interior angle-bisector line of a triangle has one-dimensional direction. -/
@[simp] theorem finrank_direction_angleBisectorLine (t : Triangle ℝ P) (i : Fin 3) :
    Module.finrank ℝ (t.angleBisectorLine i).direction = 1 := by
  rw [direction_angleBisectorLine]
  exact finrank_span_singleton (t.angleBisectorVec_ne_zero i)

/-- `t.angleBisectorVec i +ᵥ t.points i` bisects the unoriented interior angle of `t` at vertex `i`
for all pairwise distinct `i, j, k : Fin 3`. -/
theorem angle_angleBisectorVec_vadd (t : Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.angle (t.points j) (t.points i) (t.angleBisectorVec i +ᵥ t.points i) =
      EuclideanGeometry.angle (t.angleBisectorVec i +ᵥ t.points i) (t.points i) (t.points k) := by
  set x : V := t.points j -ᵥ t.points i
  set y : V := t.points k -ᵥ t.points i
  have hx_ne : x ≠ 0 := vsub_ne_zero.mpr (t.independent.injective.ne hij.symm)
  have hy_ne : y ≠ 0 := vsub_ne_zero.mpr (t.independent.injective.ne hik.symm)
  have hx_pos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx_ne)
  have hy_pos : 0 < ‖y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy_ne)
  set u : V := ‖x‖⁻¹ • x
  set v : V := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  have hbis : t.angleBisectorVec i = u + v := t.angleBisectorVec_eq_add hij hik hjk
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vadd_vsub, hbis,
    ← InnerProductGeometry.angle_smul_left_of_pos x (u + v) hx_pos,
    InnerProductGeometry.angle_comm (u + v) y,
    ← InnerProductGeometry.angle_smul_left_of_pos y (u + v) hy_pos]
  change InnerProductGeometry.angle u (u + v) = InnerProductGeometry.angle v (u + v)
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hu_norm, hv_norm,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu_norm, hv_norm, real_inner_comm u v, add_comm]

private lemma reflection_span_add_of_norm_eq {u v : V} (h : ‖u‖ = ‖v‖) :
    (ℝ ∙ (u + v)).reflection u = v := by
  set R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (u + v)).reflection
  have hadd : R (u + v) = u + v :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hsub : R (u - v) = -(u - v) := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm,
      real_inner_add_sub_eq_zero_iff]
    exact h
  have htwo : (2 : ℝ) • R u = (2 : ℝ) • v := by
    calc
      (2 : ℝ) • R u = R ((u + v) + (u - v)) := by rw [← map_smul, two_smul]; congr 1; abel
      _ = R (u + v) + R (u - v) := map_add R (u + v) (u - v)
      _ = (u + v) + -(u - v) := by rw [hadd, hsub]
      _ = (2 : ℝ) • v := by rw [two_smul]; abel
  exact smul_right_injective V two_ne_zero htwo

/-- Orthogonal linear reflection across `(t.angleBisectorLine i).direction` swaps the unit edge
vector toward `t.points k` with the unit edge vector toward `t.points j`. -/
theorem reflection_direction_angleBisectorLine_unit_edge (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (t.angleBisectorLine i).direction.reflection
        (‖t.points k -ᵥ t.points i‖⁻¹ • (t.points k -ᵥ t.points i)) =
      ‖t.points j -ᵥ t.points i‖⁻¹ • (t.points j -ᵥ t.points i) := by
  set u : V := ‖t.points j -ᵥ t.points i‖⁻¹ • (t.points j -ᵥ t.points i)
  set v : V := ‖t.points k -ᵥ t.points i‖⁻¹ • (t.points k -ᵥ t.points i)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
      (vsub_ne_zero.mpr (t.independent.injective.ne hij.symm)))]
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
      (vsub_ne_zero.mpr (t.independent.injective.ne hik.symm)))]
  have hdir : (t.angleBisectorLine i).direction = (ℝ ∙ (v + u)) := by
    rw [direction_angleBisectorLine, t.angleBisectorVec_eq_add hik hij hjk.symm]
  have hcongr : ∀ (K₁ K₂ : Submodule ℝ V) [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
      K₁ = K₂ → K₁.reflection v = K₂.reflection v := by rintro K₁ _ _ _ rfl; rfl
  rw [hcongr (t.angleBisectorLine i).direction (ℝ ∙ (v + u)) hdir]
  exact reflection_span_add_of_norm_eq (hv_norm.trans hu_norm.symm)

/-- Orthogonal affine reflection across `t.angleBisectorLine i` fixes vertex `t.points i`. -/
@[simp] theorem reflection_angleBisectorLine_self (t : Triangle ℝ P) (i : Fin 3) :
    EuclideanGeometry.reflection (t.angleBisectorLine i) (t.points i) = t.points i :=
  (EuclideanGeometry.reflection_eq_self_iff (t.points i)).mpr (t.mem_angleBisectorLine_self i)

/-- Orthogonal affine reflection across `t.angleBisectorLine i` maps the affine subspace
`t.sideline j` onto `t.sideline k` for pairwise distinct `i, j, k : Fin 3`. -/
theorem map_reflection_angleBisectorLine_sideline (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (t.sideline j).map
        (EuclideanGeometry.reflection (t.angleBisectorLine i)).toAffineMap = t.sideline k := by
  let R := EuclideanGeometry.reflection (t.angleBisectorLine i)
  have hsid_j : t.sideline j = line[ℝ, t.points i, t.points k] :=
    t.sideline_eq_line hij hjk.symm hik
  have hsid_k : t.sideline k = line[ℝ, t.points i, t.points j] :=
    t.sideline_eq_line hik hjk hij
  set x : V := t.points j -ᵥ t.points i
  set y : V := t.points k -ᵥ t.points i
  have hx_ne : x ≠ 0 := vsub_ne_zero.mpr (t.independent.injective.ne hij.symm)
  have hy_ne : y ≠ 0 := vsub_ne_zero.mpr (t.independent.injective.ne hik.symm)
  have hy_decomp : y = ‖y‖ • (‖y‖⁻¹ • y) := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne), one_smul]
  have hRk : R (t.points k) = (‖y‖ * ‖x‖⁻¹) • x +ᵥ t.points i := by
    rw [EuclideanGeometry.reflection_apply_of_mem _ _ (t.mem_angleBisectorLine_self i)]
    change (t.angleBisectorLine i).direction.reflection y +ᵥ t.points i = _
    conv_lhs => rw [hy_decomp]
    rw [map_smul, t.reflection_direction_angleBisectorLine_unit_edge hij hik hjk, smul_smul]
  have hRk_mem : R (t.points k) ∈ line[ℝ, t.points i, t.points j] := by
    rw [hRk, vadd_left_mem_affineSpan_pair]; exact ⟨‖y‖ * ‖x‖⁻¹, rfl⟩
  have hRk_ne : t.points i ≠ R (t.points k) := by
    intro heq
    have hsmul : (‖y‖ * ‖x‖⁻¹) • x = 0 := by
      simpa [hRk] using congrArg (· -ᵥ t.points i) heq.symm
    have hcoef_ne : ‖y‖ * ‖x‖⁻¹ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hy_ne) (inv_ne_zero (norm_ne_zero_iff.mpr hx_ne))
    exact hx_ne ((smul_eq_zero.mp hsmul).resolve_left hcoef_ne)
  have hR_coe (p : P) : R.toAffineMap p = R p := rfl
  rw [hsid_j, hsid_k, AffineSubspace.map_span, Set.image_pair, hR_coe, hR_coe,
    t.reflection_angleBisectorLine_self i]
  have hcol : Collinear ℝ ({R (t.points k), t.points i, t.points j} : Set P) :=
    collinear_insert_of_mem_affineSpan_pair hRk_mem
  have h1 := hcol.affineSpan_eq_of_ne
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _) hRk_ne
  have h2 := hcol.affineSpan_eq_of_ne
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (t.independent.injective.ne hij)
  exact h1.trans h2.symm

/-- Orthogonal affine reflection across `t.angleBisectorLine i` maps `(t.sideline j : Set P)` onto
`(t.sideline k : Set P)` for pairwise distinct `i, j, k : Fin 3`. -/
theorem image_reflection_angleBisectorLine_sideline (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.reflection (t.angleBisectorLine i) '' (t.sideline j : Set P) =
      (t.sideline k : Set P) := by
  have h := congrArg (fun S : AffineSubspace ℝ P ↦ (S : Set P))
    (t.map_reflection_angleBisectorLine_sideline hij hik hjk)
  rw [AffineSubspace.coe_map] at h
  exact h

/-- For pairwise distinct `i, j, k : Fin 3`, the reflection of `p` across `t.angleBisectorLine i`
lies on `t.sideline k` if and only if `p` lies on `t.sideline j`. -/
theorem reflection_angleBisectorLine_mem_sideline_iff (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : P) :
    EuclideanGeometry.reflection (t.angleBisectorLine i) p ∈ t.sideline k ↔ p ∈ t.sideline j := by
  change EuclideanGeometry.reflection (t.angleBisectorLine i) p ∈ (t.sideline k : Set P) ↔
    p ∈ (t.sideline j : Set P)
  rw [← t.image_reflection_angleBisectorLine_sideline hij hik hjk,
    (EuclideanGeometry.reflection (t.angleBisectorLine i)).injective.mem_set_image]

end AngleBisector

end Triangle

end Affine

namespace EuclideanGeometry

section ComplexBenchmarks

private lemma fact_finrank_real_complex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]⟩

/-- Ordered vertex triple `![1, I, -1]` of the inscribed right-isosceles triangle on the unit
circle of `ℂ`. -/
def unitCircleRightVertices : Fin 3 → ℂ := ![1, Complex.I, -1]

/-- Definitional unfolding of `EuclideanGeometry.unitCircleRightVertices`. -/
theorem unitCircleRightVertices_def :
    unitCircleRightVertices = ![(1 : ℂ), Complex.I, -1] := rfl

@[simp, grind =] theorem unitCircleRightVertices_zero : unitCircleRightVertices 0 = 1 := rfl

@[simp, grind =] theorem unitCircleRightVertices_one : unitCircleRightVertices 1 = Complex.I := rfl

@[simp, grind =] theorem unitCircleRightVertices_two : unitCircleRightVertices 2 = -1 := rfl

/-- The triple `![1, I, -1]` in `ℂ` is affinely independent over `ℝ`. -/
theorem affineIndependent_unitCircleRightVertices :
    AffineIndependent ℝ unitCircleRightVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ unitCircleRightVertices (0 : Fin 3)]
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hsum : g ⟨1, by decide⟩ • (Complex.I - 1) + g ⟨2, by decide⟩ • ((-1 : ℂ) - 1) = 0 := by
    have h12 : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x
      · exact False.elim (hx rfl)
      · simp
      · simp
    rw [h12, Finset.sum_pair (by decide)] at hg
    simpa [vsub_eq_sub] using hg
  have him : g ⟨1, by decide⟩ = 0 := by
    have := congrArg Complex.im hsum; simpa [Complex.real_smul] using this
  have hre : g ⟨2, by decide⟩ = 0 := by
    have := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.one_re, Complex.neg_re,
      Complex.zero_re, him, zero_mul, sub_zero] at this
    linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact False.elim (hx rfl)
  · exact him
  · exact hre

/-- Inscribed right-isosceles `Affine.Triangle ℝ ℂ` with vertices `(1, I, -1)` on the unit circle.
-/
def unitCircleRightTriangle : Affine.Triangle ℝ ℂ :=
  ⟨unitCircleRightVertices, affineIndependent_unitCircleRightVertices⟩

/-- Definitional unfolding of `EuclideanGeometry.unitCircleRightTriangle`. -/
theorem unitCircleRightTriangle_def :
    unitCircleRightTriangle =
      ⟨unitCircleRightVertices, affineIndependent_unitCircleRightVertices⟩ := rfl

@[simp] theorem unitCircleRightTriangle_points :
    unitCircleRightTriangle.points = unitCircleRightVertices := rfl

/-- The circumcenter of `unitCircleRightTriangle` is `0 : ℂ`. -/
@[simp] theorem circumcenter_unitCircleRightTriangle :
    unitCircleRightTriangle.circumcenter = 0 := by
  have h0_mem : (0 : ℂ) ∈ affineSpan ℝ (Set.range unitCircleRightTriangle.points) := by
    have hline : AffineMap.lineMap (unitCircleRightTriangle.points 0)
        (unitCircleRightTriangle.points 2) (1 / 2 : ℝ) = 0 := by
      simp [AffineMap.lineMap_apply_module']; norm_num
    rw [← hline]
    exact AffineMap.lineMap_mem (1 / 2 : ℝ)
      (mem_affineSpan ℝ (Set.mem_range_self 0)) (mem_affineSpan ℝ (Set.mem_range_self 2))
  refine (unitCircleRightTriangle.eq_circumcenter_of_dist_eq h0_mem (r := 1) fun i ↦ ?_).symm
  fin_cases i <;> simp

/-- The circumradius of `unitCircleRightTriangle` is `1`. -/
@[simp] theorem circumradius_unitCircleRightTriangle :
    unitCircleRightTriangle.circumradius = 1 := by
  rw [← unitCircleRightTriangle.dist_circumcenter_eq_circumradius 0,
    circumcenter_unitCircleRightTriangle]
  simp

/-- A complex number `z : ℂ` lies on `unitCircleRightTriangle.circumsphere` iff `‖z‖ = 1`. -/
@[simp, grind =] theorem mem_circumsphere_unitCircleRightTriangle_iff {z : ℂ} :
    z ∈ unitCircleRightTriangle.circumsphere ↔ ‖z‖ = 1 := by
  change dist z unitCircleRightTriangle.circumsphere.center =
    unitCircleRightTriangle.circumsphere.radius ↔ ‖z‖ = 1
  simp

/-- Positive circumcircle witness: `-I` belongs to `unitCircleRightTriangle.circumsphere`. -/
theorem neg_I_mem_circumsphere_unitCircleRightTriangle :
    -Complex.I ∈ unitCircleRightTriangle.circumsphere := by simp

/-- Positive planar Wallace-Simson benchmark: the pedal points of `-I` on `unitCircleRightTriangle`
are collinear over `ℝ`. -/
theorem collinear_pedalPoint_unitCircleRightTriangle_neg_I :
    Collinear ℝ (Set.range fun i : Fin 3 ↦ unitCircleRightTriangle.pedalPoint i (-Complex.I)) := by
  have := fact_finrank_real_complex
  exact (unitCircleRightTriangle.collinear_pedalPoint_iff_mem_circumsphere (-Complex.I)).mpr
    neg_I_mem_circumsphere_unitCircleRightTriangle

/-- The Simson line of `-I` with respect to `unitCircleRightTriangle` has direction dimension `1`.
-/
theorem finrank_direction_simsonLine_unitCircleRightTriangle_neg_I :
    Module.finrank ℝ (unitCircleRightTriangle.simsonLine (-Complex.I)).direction = 1 := by
  have := fact_finrank_real_complex
  exact Affine.Triangle.finrank_direction_simsonLine_of_mem_circumsphere
    neg_I_mem_circumsphere_unitCircleRightTriangle

/-- Negative circumcircle witness: `0 : ℂ` does not lie on `unitCircleRightTriangle.circumsphere`.
-/
theorem zero_notMem_circumsphere_unitCircleRightTriangle :
    (0 : ℂ) ∉ unitCircleRightTriangle.circumsphere := by simp

/-- Negative planar Wallace-Simson benchmark: the pedal points of `0 : ℂ` on
`unitCircleRightTriangle` are not collinear over `ℝ`. -/
theorem not_collinear_pedalPoint_unitCircleRightTriangle_zero :
    ¬ Collinear ℝ (Set.range fun i : Fin 3 ↦ unitCircleRightTriangle.pedalPoint i 0) := by
  have := fact_finrank_real_complex
  rw [unitCircleRightTriangle.collinear_pedalPoint_iff_mem_circumsphere 0]
  exact zero_notMem_circumsphere_unitCircleRightTriangle

end ComplexBenchmarks

end EuclideanGeometry
