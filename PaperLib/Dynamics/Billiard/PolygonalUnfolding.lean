module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Polygonal Billiard Unfolding, Reflection Groups, and Fagnano's Orthic Orbit Theorem

Foundational Euclidean and group-theoretic constructions for polygonal and generalized polygonal
billiards, the Fox--Kershner--Katok--Zemlyakov unfolding surface (with discrete reflection-group
topology), simple Euclidean polygons, rational dihedral reflection groups and genus formulas, and
Fagnano's period-three orthic billiard trajectory in acute triangles.

## Main definitions

* `Dynamics.reflectionMatrix`, `Dynamics.reflectionOrthogonal`,
  `Dynamics.GeneralizedPolygon`, `Dynamics.polygonReflectionGroup`,
  `Dynamics.IsRationalPolygon`, `Dynamics.IsIrrationalPolygon`,
  `Dynamics.localSideGroup`, `Dynamics.unfoldedSetoid`,
  `Dynamics.UnfoldedSurface`, `Dynamics.unfoldedMk`,
  `Dynamics.unfoldedProj`, `Dynamics.UnfoldedRegularSurface`,
  `Dynamics.IsSimpleEuclideanPolygon`.
* `Dynamics.polygonRank`, `Dynamics.rationalPolygonGenus`,
  `Dynamics.rotMatrix`, `Dynamics.angleReflMatrix`,
  `Dynamics.dihedralRep`.
* `Dynamics.IsAcuteTriangle`, `Dynamics.IsRightTriangle`,
  `Dynamics.IsObtuseTriangle`, `Dynamics.maxTriangleAngle`,
  `Dynamics.IsPeriodicTriangleBilliardOrbit`, `Dynamics.orthicTriangle`.

## Main results

* `Dynamics.isQuotientMap_unfoldedMk`, `Dynamics.continuous_unfoldedProj`,
  `Dynamics.isEmbedding_unfoldedRegularSurface_val`,
  `Dynamics.not_isSimpleEuclideanPolygon_of_empty_interior`,
  `Dynamics.isSimpleEuclideanPolygon_of_triangle`.
* `Dynamics.polygonRank_eq_zero_of_rational`,
  `Dynamics.polygonRank_irrational_triangle`,
  `Dynamics.rationalPolygonGenus_eq`, `Dynamics.dihedralRep_injective`,
  `Dynamics.isRationalPolygon_of_rationalSideAngles`,
  `Dynamics.isRationalPolygon_of_rationalTriangle`.
* `Dynamics.fagnano_orthic_equal_angles`, `Dynamics.fagnano_orthic_reflection`,
  `Dynamics.isPeriodicTriangleBilliardOrbit_orthic`.

## References

* R. H. Fox and R. B. Kershner, *Concerning the transitive properties of geodesics on a rational
  polyhedron*, Duke Math. J. **2** (1936), 147–150.
* A. N. Zemlyakov and A. B. Katok, *Topological transitivity of billiards in polygons*, Mat.
  Zametki **18** (1975), 291–300.
* S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, AMS, 2005.
* K. D. Anderson, *Dynamics of a Rotated Orthogonal Gravitational Wedge Billiard*,
  arXiv:2206.04997 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped EuclideanGeometry MatrixGroups Pointwise RealInnerProductSpace

namespace Dynamics

/-! ### 1. Generalized Polygons, Reflection Groups, and Unfolding Quotients -/

section Polygons

private lemma isOrthogonal_fin2_of {a b c d : ℝ}
    (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h12 : a * c + b * d = 0) :
    Matrix.of ![![a, b], ![c, d]] ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith [h1, h2, h12, show a * a + b * b = a ^ 2 + b ^ 2 by ring,
      show c * c + d * d = c ^ 2 + d ^ 2 by ring, show c * a + d * b = a * c + b * d by ring]

/-- Orthogonal reflection matrix in `O(2, ℝ)` across the line parallel to `v` (`1` if `v = 0`). -/
def reflectionMatrix (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if v = 0 then 1 else
    let n2 := ‖v‖ ^ 2
    Matrix.of ![![((v 0) ^ 2 - (v 1) ^ 2) / n2, (2 * v 0 * v 1) / n2],
      ![(2 * v 0 * v 1) / n2, ((v 1) ^ 2 - (v 0) ^ 2) / n2]]

/-- Definitional unfolding of `Dynamics.reflectionMatrix`. -/
theorem reflectionMatrix_def (v : EuclideanSpace ℝ (Fin 2)) :
    reflectionMatrix v = if v = 0 then 1 else
      let n2 := ‖v‖ ^ 2
      Matrix.of ![![((v 0) ^ 2 - (v 1) ^ 2) / n2, (2 * v 0 * v 1) / n2],
        ![(2 * v 0 * v 1) / n2, ((v 1) ^ 2 - (v 0) ^ 2) / n2]] := by rfl

private lemma norm_sq_euclideanFin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- `reflectionMatrix v` belongs to `O(2, ℝ)`. -/
theorem reflectionMatrix_mem_orthogonalGroup (v : EuclideanSpace ℝ (Fin 2)) :
    reflectionMatrix v ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [reflectionMatrix_def]; split_ifs with hv
  · exact Submonoid.one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)
  · have _hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hns : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := (norm_sq_euclideanFin2 v).symm
    refine isOrthogonal_fin2_of ?_ ?_ ?_ <;> field_simp
    · linear_combination (v 0 ^ 2 + v 1 ^ 2 + ‖v‖ ^ 2) * hns
    · linear_combination (v 0 ^ 2 + v 1 ^ 2 + ‖v‖ ^ 2) * hns
    · ring

/-- Reflection across the segment direction `q - p` as an element of `O(2, ℝ)`. -/
def reflectionOrthogonal (p q : EuclideanSpace ℝ (Fin 2)) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨reflectionMatrix (q - p), reflectionMatrix_mem_orthogonalGroup (q - p)⟩

/-- Definitional unfolding of `Dynamics.reflectionOrthogonal`. -/
theorem reflectionOrthogonal_def (p q : EuclideanSpace ℝ (Fin 2)) :
    (reflectionOrthogonal p q : Matrix (Fin 2) (Fin 2) ℝ) = reflectionMatrix (q - p) := by rfl

@[simp]
theorem coe_reflectionOrthogonal (p q : EuclideanSpace ℝ (Fin 2)) :
    (reflectionOrthogonal p q : Matrix (Fin 2) (Fin 2) ℝ) = reflectionMatrix (q - p) := by rfl

/-- Coordinate-free action of `reflectionMatrix v` on `EuclideanSpace ℝ (Fin 2)` for `v ≠ 0`. -/
theorem toEuclideanLin_reflectionMatrix {v x : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (reflectionMatrix v).toEuclideanLin x = (2 * ⟪x, v⟫ / ‖v‖ ^ 2) • v - x := by
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hns : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := norm_sq_euclideanFin2 v
  have hn' : (v 0) ^ 2 + (v 1) ^ 2 ≠ 0 := hns ▸ hn
  have hinner : ⟪x, v⟫ = x 0 * v 0 + x 1 * v 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  ext i; fin_cases i <;>
    simp only [reflectionMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner, hns,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hv, ↓reduceIte] <;>
    field_simp <;> ring

/-- Generalized polygon in `ℝ²`: a closed subset whose frontier is a locally finite union of
nondegenerate closed Euclidean segments. -/
structure GeneralizedPolygon where
  /-- The underlying closed planar domain `P ⊆ ℝ²`. -/
  carrier : Set (EuclideanSpace ℝ (Fin 2))
  /-- Endpoint pairs parametrizing the boundary segments of `P`. -/
  sides : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  /-- Closedness of `P`. -/
  isClosed : IsClosed carrier
  /-- Nondegeneracy of each boundary segment. -/
  sides_nondegenerate : ∀ s ∈ sides, s.1 ≠ s.2
  /-- Frontier decomposition into boundary segments. -/
  frontier_eq_biUnion : frontier carrier = ⋃ s ∈ sides, segment ℝ s.1 s.2
  /-- Local finiteness of the boundary segment family. -/
  locallyFinite : LocallyFinite fun s : sides ↦ segment ℝ s.val.1 s.val.2

/-- Every compact subset of `ℝ²` intersects only finitely many sides of a generalized polygon. -/
theorem GeneralizedPolygon.finite_inter_compact (P : GeneralizedPolygon)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    {s : P.sides | (K ∩ segment ℝ s.val.1 s.val.2).Nonempty}.Finite := by
  simpa only [Set.inter_comm K] using P.locallyFinite.finite_nonempty_inter_compact hK

/-- Subgroup `R ≤ O(2, ℝ)` generated by the linear parts of reflections across the sides of `P`. -/
def polygonReflectionGroup (P : GeneralizedPolygon) :
    Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  Subgroup.closure {g | ∃ s ∈ P.sides, g = reflectionOrthogonal s.1 s.2}

/-- Definitional unfolding of `Dynamics.polygonReflectionGroup`. -/
theorem polygonReflectionGroup_def (P : GeneralizedPolygon) :
    polygonReflectionGroup P =
      Subgroup.closure {g | ∃ s ∈ P.sides, g = reflectionOrthogonal s.1 s.2} := by rfl

/-- A generalized polygon is rational when its side-reflection subgroup `R ≤ O(2, ℝ)` is finite. -/
def IsRationalPolygon (P : GeneralizedPolygon) : Prop := Finite (polygonReflectionGroup P)

@[simp, grind =]
theorem isRationalPolygon_iff (P : GeneralizedPolygon) :
    IsRationalPolygon P ↔ Finite (polygonReflectionGroup P) := Iff.rfl

/-- A generalized polygon is irrational when its side-reflection subgroup `R ≤ O(2, ℝ)` is
infinite. -/
def IsIrrationalPolygon (P : GeneralizedPolygon) : Prop := ¬ IsRationalPolygon P

@[simp, grind =]
theorem isIrrationalPolygon_iff (P : GeneralizedPolygon) :
    IsIrrationalPolygon P ↔ ¬ IsRationalPolygon P := Iff.rfl

/-- Local side-reflection subgroup `R_z ≤ polygonReflectionGroup P` generated by sides containing
`z`. -/
def localSideGroup (P : GeneralizedPolygon) (z : EuclideanSpace ℝ (Fin 2)) :
    Subgroup (polygonReflectionGroup P) :=
  Subgroup.closure {g : polygonReflectionGroup P | ∃ s ∈ P.sides, z ∈ segment ℝ s.1 s.2 ∧
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) = reflectionOrthogonal s.1 s.2}

/-- Definitional unfolding of `Dynamics.localSideGroup`. -/
theorem localSideGroup_def (P : GeneralizedPolygon) (z : EuclideanSpace ℝ (Fin 2)) :
    localSideGroup P z =
      Subgroup.closure {g : polygonReflectionGroup P | ∃ s ∈ P.sides, z ∈ segment ℝ s.1 s.2 ∧
        (g : Matrix.orthogonalGroup (Fin 2) ℝ) = reflectionOrthogonal s.1 s.2} := by rfl

/-- At interior points of `P`, the local side-reflection subgroup is trivial. -/
theorem localSideGroup_eq_bot_of_mem_interior (P : GeneralizedPolygon)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ interior P.carrier) :
    localSideGroup P z = ⊥ := by
  rw [localSideGroup_def, Subgroup.closure_eq_bot_iff]
  rintro g ⟨s, hs, hzs, -⟩
  exact False.elim ((P.frontier_eq_biUnion ▸ Set.mem_biUnion hs hzs).2 hz)

/-- Equivalence relation on `P × R` for the Fox--Kershner--Katok--Zemlyakov unfolding `M(P)`. -/
@[expose]
def unfoldedSetoid (P : GeneralizedPolygon) :
    Setoid (P.carrier × polygonReflectionGroup P) where
  r p q := p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ localSideGroup P p.1
  iseqv :=
    { refl p := ⟨rfl, by rw [inv_mul_cancel]; exact (localSideGroup P p.1).one_mem⟩
      symm {p q} hpq := ⟨hpq.1.symm, by
        rw [← hpq.1, show q.2⁻¹ * p.2 = (p.2⁻¹ * q.2)⁻¹ by group]
        exact (localSideGroup P p.1).inv_mem hpq.2⟩
      trans {p q r} hpq hqr := ⟨hpq.1.trans hqr.1, by
        rw [show p.2⁻¹ * r.2 = (p.2⁻¹ * q.2) * (q.2⁻¹ * r.2) by group]
        exact (localSideGroup P p.1).mul_mem hpq.2 (hpq.1 ▸ hqr.2)⟩ }

theorem unfoldedSetoid_rel_iff (P : GeneralizedPolygon)
    (p q : P.carrier × polygonReflectionGroup P) :
    (unfoldedSetoid P).r p q ↔ p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ localSideGroup P p.1 := Iff.rfl

/-- Unfolded topological space `M(P) = (P × R_disc) / ~` of a generalized polygon `P`, where the
reflection group `R = polygonReflectionGroup P` carries the discrete topology. -/
@[expose]
def UnfoldedSurface (P : GeneralizedPolygon) : Type := Quotient (unfoldedSetoid P)

/-- Quotient topology on `UnfoldedSurface P` induced by equipping `polygonReflectionGroup P` with
the discrete topology `⊥` (so `P × R_disc` is the disjoint union of sheets `⨆ r : R, P`). -/
instance instTopologicalSpaceUnfoldedSurface (P : GeneralizedPolygon) :
    TopologicalSpace (UnfoldedSurface P) :=
  @instTopologicalSpaceQuotient (P.carrier × polygonReflectionGroup P) (unfoldedSetoid P)
    (@instTopologicalSpaceProd P.carrier (polygonReflectionGroup P) inferInstance ⊥)

/-- Canonical quotient map `P × R → UnfoldedSurface P`. -/
def unfoldedMk (P : GeneralizedPolygon) (p : P.carrier × polygonReflectionGroup P) :
    UnfoldedSurface P :=
  Quotient.mk (unfoldedSetoid P) p

/-- Pointwise identification criterion for the unfolded quotient map `unfoldedMk P`. -/
theorem unfoldedMk_eq_iff (P : GeneralizedPolygon)
    (p q : P.carrier × polygonReflectionGroup P) :
    unfoldedMk P p = unfoldedMk P q ↔ p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ localSideGroup P p.1 := by
  exact Quotient.eq

/-- The canonical quotient map `unfoldedMk P` is surjective onto `UnfoldedSurface P`. -/
theorem unfoldedMk_surjective (P : GeneralizedPolygon) : Function.Surjective (unfoldedMk P) := by
  exact Quotient.mk_surjective

/-- Continuity of the canonical unfolded quotient map `unfoldedMk P` when
`polygonReflectionGroup P` carries the discrete topology. -/
theorem continuous_unfoldedMk (P : GeneralizedPolygon) :
    @Continuous (P.carrier × polygonReflectionGroup P) (UnfoldedSurface P)
      (@instTopologicalSpaceProd _ _ inferInstance ⊥) _ (unfoldedMk P) := by
  let _ : TopologicalSpace (polygonReflectionGroup P) := ⊥
  exact continuous_quotient_mk'

/-- `unfoldedMk P` is a topological quotient map from `P.carrier × polygonReflectionGroup P`
with the discrete reflection-group topology onto `UnfoldedSurface P`. -/
theorem isQuotientMap_unfoldedMk (P : GeneralizedPolygon) :
    @Topology.IsQuotientMap (P.carrier × polygonReflectionGroup P) (UnfoldedSurface P)
      (@instTopologicalSpaceProd _ _ inferInstance ⊥) _ (unfoldedMk P) := by
  let _ : TopologicalSpace (polygonReflectionGroup P) := ⊥
  exact isQuotientMap_quotient_mk'

/-- Universal property of continuity for functions lifted along `unfoldedSetoid P`. -/
theorem continuous_unfoldedLift (P : GeneralizedPolygon) {β : Type*} [TopologicalSpace β]
    (f : P.carrier × polygonReflectionGroup P → β)
    (hf : ∀ p q, (unfoldedSetoid P).r p q → f p = f q)
    (hc : @Continuous (P.carrier × polygonReflectionGroup P) β
      (@instTopologicalSpaceProd _ _ inferInstance ⊥) _ f) :
    Continuous (fun x : UnfoldedSurface P ↦ Quotient.lift f hf x) := by
  exact @Continuous.quotient_lift (P.carrier × polygonReflectionGroup P) β
    (@instTopologicalSpaceProd _ _ inferInstance ⊥) _ (unfoldedSetoid P) f hc hf

/-- Natural folding projection `π_P : M(P) → P`. -/
def unfoldedProj (P : GeneralizedPolygon) : UnfoldedSurface P → P.carrier :=
  Quotient.lift (fun p ↦ p.1) fun _ _ h ↦ h.1

@[simp]
theorem unfoldedProj_mk (P : GeneralizedPolygon) (p : P.carrier × polygonReflectionGroup P) :
    unfoldedProj P (unfoldedMk P p) = p.1 := by rfl

/-- The natural folding projection `unfoldedProj P : UnfoldedSurface P → P.carrier` is
continuous. -/
theorem continuous_unfoldedProj (P : GeneralizedPolygon) : Continuous (unfoldedProj P) := by
  let _ : TopologicalSpace (polygonReflectionGroup P) := ⊥
  exact continuous_quot_lift _ continuous_fst

/-- Punctured unfolded surface obtained by removing points where `localSideGroup P z` is infinite
(infinite-cone-angle vertices). -/
@[expose]
def UnfoldedRegularSurface (P : GeneralizedPolygon) : Type :=
  {x : UnfoldedSurface P // Finite (localSideGroup P (unfoldedProj P x).val)}

/-- Subspace topology on `UnfoldedRegularSurface P`. -/
instance instTopologicalSpaceUnfoldedRegularSurface (P : GeneralizedPolygon) :
    TopologicalSpace (UnfoldedRegularSurface P) :=
  inferInstanceAs (TopologicalSpace {x : UnfoldedSurface P //
    Finite (localSideGroup P (unfoldedProj P x).val)})

/-- The canonical inclusion `UnfoldedRegularSurface P → UnfoldedSurface P` is a topological
embedding. -/
theorem isEmbedding_unfoldedRegularSurface_val (P : GeneralizedPolygon) :
    Topology.IsEmbedding (Subtype.val : UnfoldedRegularSurface P → UnfoldedSurface P) := by
  exact Topology.IsEmbedding.subtypeVal

/-- Continuity of the canonical inclusion `UnfoldedRegularSurface P → UnfoldedSurface P`. -/
theorem continuous_unfoldedRegularSurface_val (P : GeneralizedPolygon) :
    Continuous (Subtype.val : UnfoldedRegularSurface P → UnfoldedSurface P) := by
  exact continuous_subtypeVal

/-- Interior points are identified in `UnfoldedSurface P` only within the same sheet `r = r'`. -/
theorem unfoldedSetoid_interior_iff (P : GeneralizedPolygon)
    {z : P.carrier} (hz : (z : EuclideanSpace ℝ (Fin 2)) ∈ interior P.carrier)
    (r r' : polygonReflectionGroup P) :
    (unfoldedSetoid P).r (z, r) (z, r') ↔ r = r' := by
  simp only [unfoldedSetoid_rel_iff, localSideGroup_eq_bot_of_mem_interior P hz, Subgroup.mem_bot,
    inv_mul_eq_one, true_and]

/-- A `GeneralizedPolygon` `P` is a simple Euclidean polygon when its carrier is compact with
nonempty interior and its boundary sides form a simple closed polygonal cycle of `n + 3` distinct
vertices (adjacent sides meeting only at their shared vertex, non-adjacent sides disjoint). -/
def IsSimpleEuclideanPolygon (P : GeneralizedPolygon) : Prop :=
  IsCompact P.carrier ∧
    (interior P.carrier).Nonempty ∧
    ∃ (n : ℕ) (v : Fin (n + 3) → EuclideanSpace ℝ (Fin 2)),
      Function.Injective v ∧
      P.sides = Set.range (fun i : Fin (n + 3) ↦ (v i, v (i + 1))) ∧
      ∀ i j : Fin (n + 3), i ≠ j →
        if j = i + 1 then
          segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v j) (v (j + 1)) = {v (i + 1)}
        else if i = j + 1 then
          segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v j) (v (j + 1)) = {v i}
        else
          Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))

theorem isSimpleEuclideanPolygon_iff (P : GeneralizedPolygon) :
    IsSimpleEuclideanPolygon P ↔
      IsCompact P.carrier ∧
        (interior P.carrier).Nonempty ∧
        ∃ (n : ℕ) (v : Fin (n + 3) → EuclideanSpace ℝ (Fin 2)),
          Function.Injective v ∧
          P.sides = Set.range (fun i : Fin (n + 3) ↦ (v i, v (i + 1))) ∧
          ∀ i j : Fin (n + 3), i ≠ j →
            if j = i + 1 then
              segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v j) (v (j + 1)) = {v (i + 1)}
            else if i = j + 1 then
              segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v j) (v (j + 1)) = {v i}
            else
              Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1))) :=
  Iff.rfl

/-- Degenerate `1`-dimensional generalized polygons (such as V-shaped unions of segments with empty
interior) are excluded by `IsSimpleEuclideanPolygon`. -/
theorem not_isSimpleEuclideanPolygon_of_empty_interior {P : GeneralizedPolygon}
    (h : interior P.carrier = ∅) : ¬ IsSimpleEuclideanPolygon P := fun hp ↦ by
  obtain ⟨x, hx⟩ := hp.2.1
  rw [h] at hx
  exact hx

/-- Every nondegenerate Euclidean triangle `T` realized as a `GeneralizedPolygon` satisfies
`IsSimpleEuclideanPolygon P`. -/
theorem isSimpleEuclideanPolygon_of_triangle (P : GeneralizedPolygon)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hcar : P.carrier = convexHull ℝ (Set.range T.points))
    (hsides : P.sides = Set.range (fun i : Fin 3 ↦ (T.points i, T.points (i + 1)))) :
    IsSimpleEuclideanPolygon P := by
  have hcomp : IsCompact P.carrier :=
    hcar ▸ (Set.finite_range T.points).isCompact_convexHull (𝕜 := ℝ)
  have hint : (interior P.carrier).Nonempty := by
    rw [hcar]
    have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ T.points i.succ - T.points 0
    have he_li : LinearIndependent ℝ e := by
      have hinj : Function.Injective (fun i : Fin 2 ↦ (⟨i.succ, Fin.succ_ne_zero i⟩ :
          {j : Fin 3 // j ≠ 0})) := fun i j h ↦ Fin.succ_injective _ (congrArg Subtype.val h)
      simpa [e, vsub_eq_sub, Function.comp_def] using hli0.comp _ hinj
    let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      basisOfLinearIndependentOfCardEqFinrank he_li (by simp)
    let c : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun x ↦ b.equivFun (x - T.points 0)
    have hc_cont : Continuous c :=
      b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    let p₀ : EuclideanSpace ℝ (Fin 2) :=
      T.points 0 + (1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1
    have hp₀_c : c p₀ = ![1 / 3, 1 / 3] := by
      have hsub : p₀ - T.points 0 = (1 / 3 : ℝ) • b 0 + (1 / 3 : ℝ) • b 1 := by
        simp [p₀, b, e, add_assoc]
      dsimp only [c]; rw [hsub, map_add, map_smul, map_smul]
      ext i; fin_cases i <;> simp
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < c x 0 ∧ 0 < c x 1 ∧ c x 0 + c x 1 < 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const ((continuous_apply 0).comp hc_cont)).inter
        ((isOpen_lt continuous_const ((continuous_apply 1).comp hc_cont)).inter
          (isOpen_lt (((continuous_apply 0).comp hc_cont).add ((continuous_apply 1).comp hc_cont))
            continuous_const))
    have hp₀_U : p₀ ∈ U := by simp [U, hp₀_c]; norm_num
    have hU_sub : U ⊆ convexHull ℝ (Set.range T.points) := by
      intro x ⟨hx0, hx1, hx01⟩
      let w : Fin 3 → ℝ := ![1 - c x 0 - c x 1, c x 0, c x 1]
      have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
        intro i; fin_cases i <;> simp [w] <;> linarith
      have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
      have hx_rep : x - T.points 0 = c x 0 • e 0 + c x 1 • e 1 := by
        have h := b.sum_equivFun (x - T.points 0)
        rw [Fin.sum_univ_two] at h
        simpa [c, b, e] using h.symm
      have hx_eq : Finset.univ.centerMass w T.points = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_three]
        have hcomb : (1 - c x 0 - c x 1) • T.points 0 + c x 0 • T.points 1 + c x 1 • T.points 2 =
            T.points 0 + (c x 0 • e 0 + c x 1 • e 1) := by
          simp only [e, sub_smul, smul_sub, one_smul]; abel
        change (1 - c x 0 - c x 1) • T.points 0 + c x 0 • T.points 1 + c x 1 • T.points 2 = x
        rw [hcomb, ← hx_rep, add_sub_cancel]
      rw [← hx_eq]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw_nonneg i) (by linarith)
        fun i _ ↦ Set.mem_range_self i
    exact ⟨p₀, mem_interior.mpr ⟨U, hU_sub, hU_open, hp₀_U⟩⟩
  have hseg_adj : ∀ k : Fin 3,
      segment ℝ (T.points k) (T.points (k + 1)) ∩
        segment ℝ (T.points (k + 1)) (T.points (k + 2)) = {T.points (k + 1)} := by
    intro k
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, ha, _, hab, hx1⟩, ⟨c, d, _, _, hcd, hx2⟩⟩
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points (k + 1)).mp T.independent
      let i0 : {i : Fin 3 // i ≠ k + 1} := ⟨k, by fin_cases k <;> decide⟩
      let i2 : {i : Fin 3 // i ≠ k + 1} := ⟨k + 2, by fin_cases k <;> decide⟩
      have hi02 : i0 ≠ i2 := by
        intro h; have := congrArg Subtype.val h; fin_cases k <;> simp [i0, i2] at this
      have h1 : x - T.points (k + 1) = a • (T.points k - T.points (k + 1)) := by
        calc x - T.points (k + 1)
            = (a • T.points k + b • T.points (k + 1)) - (a + b) • T.points (k + 1) := by
                rw [← hx1, hab, one_smul]
          _ = a • (T.points k - T.points (k + 1)) := by rw [add_smul, smul_sub]; abel
      have h2 : x - T.points (k + 1) = d • (T.points (k + 2) - T.points (k + 1)) := by
        calc x - T.points (k + 1)
            = (c • T.points (k + 1) + d • T.points (k + 2)) - (c + d) • T.points (k + 1) := by
                rw [← hx2, hcd, one_smul]
          _ = d • (T.points (k + 2) - T.points (k + 1)) := by rw [add_smul, smul_sub]; abel
      have hcomb : a • (T.points k -ᵥ T.points (k + 1)) +
          (-d) • (T.points (k + 2) -ᵥ T.points (k + 1)) = 0 := by
        simp only [vsub_eq_sub, neg_smul, ← sub_eq_add_neg, ← h1, ← h2, sub_self]
      have ha0 : a = 0 := by
        have hsum0 : ∑ j ∈ ({i0, i2} : Finset {i : Fin 3 // i ≠ k + 1}),
            (if j = i0 then a else -d) • (T.points j.val -ᵥ T.points (k + 1)) = 0 := by
          rw [Finset.sum_pair hi02]; simpa [i0, i2, hi02.symm] using hcomb
        have hzero := (linearIndependent_iff'.mp hli) {i0, i2}
          (fun j ↦ if j = i0 then a else -d) hsum0 i0 (Finset.mem_insert_self i0 {i2})
        simpa using hzero
      have hb1 : b = 1 := by linarith
      rw [← hx1, ha0, hb1, zero_smul, one_smul, zero_add]
    · rintro rfl
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  refine ⟨hcomp, hint, 0, T.points, T.independent.injective, hsides, ?_⟩
  intro i j hij
  split_ifs with h1 h2
  · subst h1
    simpa [add_assoc] using hseg_adj i
  · subst h2
    rw [Set.inter_comm]
    simpa [add_assoc] using hseg_adj j
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Polygon rank `ρ(P) = dim_ℚ(∑_j ℚ λ_j) - 1` for interior angles `λ_j π`. -/
def polygonRank {n : ℕ} (angles : Fin n → ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range angles)) - 1

/-- Definitional unfolding of `Dynamics.polygonRank`. -/
theorem polygonRank_def {n : ℕ} (angles : Fin n → ℝ) :
    polygonRank angles = Module.finrank ℚ (Submodule.span ℚ (Set.range angles)) - 1 := by rfl

/-- Every rational-angle tuple has `polygonRank = 0`. -/
theorem polygonRank_eq_zero_of_rational {n : ℕ} (angles : Fin n → ℚ) :
    polygonRank (fun i ↦ (angles i : ℝ)) = 0 := by
  rw [polygonRank_def]
  have hle : Submodule.span ℚ (Set.range fun i ↦ (angles i : ℝ)) ≤ Submodule.span ℚ {(1 : ℝ)} :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.mem_span_singleton.mpr ⟨angles i, by simp⟩
  have h1 : Module.finrank ℚ (Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)) = 1 :=
    finrank_span_singleton (K := ℚ) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmono := Submodule.finrank_mono hle
  omega

/-- A right triangle with irrational acute angle `α π` (`α ∉ ℚ`) has `polygonRank = 1`. -/
theorem polygonRank_irrational_triangle {α : ℝ} (hα : Irrational α) :
    polygonRank ![(1 / 2 : ℝ), α, 1 / 2 - α] = 1 := by
  rw [polygonRank_def]
  have hspan : Submodule.span ℚ (Set.range ![(1 / 2 : ℝ), α, 1 / 2 - α]) =
      Submodule.span ℚ ({(1 : ℝ), α} : Set ℝ) := by
    have hhalf_mem : (1 / 2 : ℝ) ∈ Submodule.span ℚ ({(1 : ℝ), α} : Set ℝ) := by
      simpa [Rat.smul_def] using Submodule.smul_mem (Submodule.span ℚ ({(1 : ℝ), α} : Set ℝ))
        (1 / 2 : ℚ) (Submodule.subset_span (Set.mem_insert (1 : ℝ) {α}))
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hhalf_mem
      · exact Submodule.subset_span (Set.mem_insert_of_mem (1 : ℝ) (Set.mem_singleton α))
      · exact Submodule.sub_mem _ hhalf_mem
          (Submodule.subset_span (Set.mem_insert_of_mem (1 : ℝ) (Set.mem_singleton α)))
    · rintro x (rfl | rfl)
      · have hhalf : (1 / 2 : ℝ) ∈ Submodule.span ℚ (Set.range ![(1 / 2 : ℝ), α, 1 / 2 - α]) :=
          Submodule.subset_span ⟨0, rfl⟩
        simpa [Rat.smul_def] using
          Submodule.smul_mem (Submodule.span ℚ (Set.range ![(1 / 2 : ℝ), α, 1 / 2 - α]))
            (2 : ℚ) hhalf
      · exact Submodule.subset_span ⟨1, rfl⟩
  have hli : LinearIndependent ℚ ![(1 : ℝ), α] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
      mul_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1; refine hα ⟨-(c 0 / c 1), ?_⟩
      have : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1; push_cast; field_simp; linarith
    have hc0 : c 0 = 0 := by simpa [hc1] using hc
    fin_cases i <;> assumption
  have hrange : Set.range ![(1 : ℝ), α] = ({(1 : ℝ), α} : Set ℝ) := by
    ext x; simp [eq_comm, or_comm]
  rw [hspan, ← hrange, finrank_span_eq_card hli]; simp

/-- Genus `1 + (N * (n - 2) - ∑_i N / q_i) / 2` of the unfolded surface of a rational `n`-gon
with reduced angle denominators `q_i` and `N = lcm(q_1, ..., q_n)`. -/
def rationalPolygonGenus (n : ℕ) (q : Fin n → ℕ) : ℕ :=
  let N := Finset.univ.lcm q
  1 + (N * (n - 2) - ∑ i, N / q i) / 2

/-- Definitional unfolding of `Dynamics.rationalPolygonGenus`. -/
theorem rationalPolygonGenus_def (n : ℕ) (q : Fin n → ℕ) :
    rationalPolygonGenus n q =
      1 + (Finset.univ.lcm q * (n - 2) - ∑ i, Finset.univ.lcm q / q i) / 2 := by rfl

/-- Exact rational-polygon genus formula `g = 1 + (N / 2) * (n - 2 - ∑_i 1 / q_i)` and Euler
characteristic identity `2 - 2g = V - E + F`. -/
theorem rationalPolygonGenus_eq {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hcop : ∀ i, Nat.Coprime (p i) (q i))
    (hsum : ∑ i, (p i : ℚ) / q i = (n : ℚ) - 2) :
    let N := Finset.univ.lcm q
    (rationalPolygonGenus n q : ℚ) =
      1 + ((N : ℚ) / 2) * ((n : ℚ) - 2 - ∑ i, (1 : ℚ) / q i) ∧
    (2 : ℤ) - 2 * rationalPolygonGenus n q =
      (∑ i, (N / q i : ℤ)) - (N * n : ℤ) + 2 * N := by
  intro N
  have hdvd : ∀ i, q i ∣ N := fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)
  have hN_sum : ∑ i, (N / q i) * p i = N * (n - 2) := by
    apply Nat.cast_injective (R := ℚ); push_cast [Nat.cast_sub (show 2 ≤ n by omega)]
    calc
      ∑ i, ((N / q i : ℕ) : ℚ) * (p i : ℚ) = ∑ i, (N : ℚ) * ((p i : ℚ) / q i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.cast_div (hdvd i) (Nat.cast_ne_zero.mpr (hq i).ne')]; ring
      _ = (N : ℚ) * ((n : ℚ) - 2) := by rw [← Finset.mul_sum, hsum]
  have hle : ∑ i, N / q i ≤ N * (n - 2) :=
    hN_sum ▸ Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hp i)
  let M : ℕ := N * (n - 2) - ∑ i, N / q i
  have heven : Even M := by
    have hdiff : M = ∑ i, (N / q i) * (p i - 1) := by
      dsimp [M]
      rw [← hN_sum,
        ← Finset.sum_tsub_distrib Finset.univ fun i _ ↦ Nat.le_mul_of_pos_right _ (hp i)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hdiff]; by_cases hNeven : Even N
    · refine Finset.even_sum _ fun i _ ↦ ?_
      rcases Nat.even_or_odd (N / q i) with hqe | hqo
      · exact hqe.mul_right _
      · have hqe : Even (q i) := by
          by_contra hqo2
          have hoddN : Odd N :=
            Nat.div_mul_cancel (hdvd i) ▸ hqo.mul (Nat.not_even_iff_odd.mp hqo2)
          exact (Nat.not_odd_iff_even.mpr hNeven) hoddN
        have hpo : Odd (p i) := by
          by_contra hpe
          have hpe' : Even (p i) := Nat.not_odd_iff_even.mp hpe
          have h2 := Nat.dvd_gcd hpe'.two_dvd hqe.two_dvd
          rw [(hcop i).gcd_eq_one] at h2; omega
        obtain ⟨k, hk⟩ := hpo; exact ⟨k * (N / q i), by rw [hk, Nat.add_sub_cancel]; ring⟩
    · rw [Nat.not_even_iff_odd] at hNeven
      have hNq : ∀ i, Odd (N / q i) := fun i ↦ by
        by_contra h
        have hevN : Even N :=
          Nat.div_mul_cancel (hdvd i) ▸ (Nat.not_odd_iff_even.mp h).mul_right _
        exact (Nat.not_even_iff_odd.mpr hNeven) hevN
      refine Nat.even_iff.mpr ?_
      have h1 : (∑ i, (N / q i) * (p i - 1)) % 2 = (∑ i, (p i - 1)) % 2 := by
        rw [Finset.sum_nat_mod, eq_comm, Finset.sum_nat_mod, eq_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.mul_mod (N / q i), Nat.odd_iff.mp (hNq i), one_mul, Nat.mod_mod]
      have h2 : (∑ i, p i) % 2 = (N * (n - 2)) % 2 := by
        rw [← hN_sum, Finset.sum_nat_mod, eq_comm, Finset.sum_nat_mod, eq_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.mul_mod (N / q i), Nat.odd_iff.mp (hNq i), one_mul, Nat.mod_mod]
      have h3 : ∑ i, (p i - 1) + n = ∑ i, p i := by
        calc
          ∑ i, (p i - 1) + n = ∑ i, (p i - 1) + ∑ _i : Fin n, 1 := by simp
          _ = ∑ i, (p i - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hp i)
      have h4 : (N * (n - 2)) % 2 = n % 2 := by
        rw [Nat.mul_mod, Nat.odd_iff.mp hNeven, one_mul, Nat.mod_mod]; omega
      omega
  have hdiv2 : 2 * (M / 2) = M := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hgen : rationalPolygonGenus n q = 1 + M / 2 := by rfl
  constructor
  · have hsum_q : (∑ i, ((N / q i : ℕ) : ℚ)) = (N : ℚ) * ∑ i, (1 : ℚ) / q i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Nat.cast_div (hdvd i) (Nat.cast_ne_zero.mpr (hq i).ne')]; ring
    have hMq : ((M / 2 : ℕ) : ℚ) = (M : ℚ) / 2 := by
      have : (2 : ℚ) * ((M / 2 : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hdiv2
      linarith
    have hMc : (M : ℚ) = (N : ℚ) * ((n : ℚ) - 2) - ∑ i, ((N / q i : ℕ) : ℚ) := by
      dsimp [M]; rw [Nat.cast_sub hle]; push_cast [Nat.cast_sub (show 2 ≤ n by omega)]; rfl
    rw [hgen, Nat.cast_add, Nat.cast_one, hMq, hMc, hsum_q]; ring
  · have hMz : 2 * ((M / 2 : ℕ) : ℤ) = (M : ℤ) := by exact_mod_cast hdiv2
    have hMc : (M : ℤ) = (N : ℤ) * ((n : ℤ) - 2) - ∑ i, (N / q i : ℤ) := by
      dsimp [M]; rw [Nat.cast_sub hle]; push_cast [Nat.cast_sub (show 2 ≤ n by omega)]; rfl
    rw [hgen, Nat.cast_add, Nat.cast_one]; linarith

/-- Planar rotation matrix by angle `φ`. -/
def rotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]

/-- Definitional unfolding of `Dynamics.rotMatrix`. -/
theorem rotMatrix_def (φ : ℝ) :
    rotMatrix φ = Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] := by rfl

/-- Planar reflection matrix across the line at angle `θ` to the horizontal axis. -/
def angleReflMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos (2 * θ), Real.sin (2 * θ)], ![Real.sin (2 * θ), -Real.cos (2 * θ)]]

/-- Definitional unfolding of `Dynamics.angleReflMatrix`. -/
theorem angleReflMatrix_def (θ : ℝ) :
    angleReflMatrix θ =
      Matrix.of ![![Real.cos (2 * θ), Real.sin (2 * θ)],
        ![Real.sin (2 * θ), -Real.cos (2 * θ)]] := by rfl

/-- `rotMatrix φ` belongs to `O(2, ℝ)`. -/
theorem rotMatrix_mem_orthogonalGroup (φ : ℝ) :
    rotMatrix φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  isOrthogonal_fin2_of (by nlinarith [Real.sin_sq_add_cos_sq φ])
    (by nlinarith [Real.sin_sq_add_cos_sq φ]) (by ring)

/-- `angleReflMatrix θ` belongs to `O(2, ℝ)`. -/
theorem angleReflMatrix_mem_orthogonalGroup (θ : ℝ) :
    angleReflMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  isOrthogonal_fin2_of (by nlinarith [Real.sin_sq_add_cos_sq (2 * θ)])
    (by nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]) (by ring)

private lemma rotMatrix_mul (φ₁ φ₂ : ℝ) : rotMatrix φ₁ * rotMatrix φ₂ = rotMatrix (φ₁ + φ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Real.cos_add,
      Real.sin_add, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma angleReflMatrix_mul_rot (θ φ : ℝ) :
    angleReflMatrix θ * rotMatrix φ = rotMatrix (-φ) * angleReflMatrix θ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [angleReflMatrix, rotMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Real.cos_neg, Real.sin_neg, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

private lemma rot_mul_angleReflMatrix (θ φ : ℝ) :
    rotMatrix φ * angleReflMatrix θ = angleReflMatrix θ * rotMatrix (-φ) := by
  simpa using (angleReflMatrix_mul_rot θ (-φ)).symm

private lemma angleReflMatrix_sq (θ : ℝ) : angleReflMatrix θ * angleReflMatrix θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [angleReflMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]

private lemma rotMatrix_zmod_eq_int {N : ℕ} [NeZero N] (a : ZMod N) (k : ℤ)
    (hk : (a.val : ZMod N) = (k : ZMod N)) :
    rotMatrix (2 * (a.val : ℝ) * Real.pi / N) = rotMatrix (2 * (k : ℝ) * Real.pi / N) := by
  have hdvd : (N : ℤ) ∣ ((a.val : ℤ) - k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hk
  obtain ⟨m, hm⟩ := hdvd; have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm_r : (a.val : ℝ) = k + m * N := by
    have : (a.val : ℤ) = k + m * N := by linarith
    exact_mod_cast this
  rw [show 2 * (a.val : ℝ) * Real.pi / N = 2 * (k : ℝ) * Real.pi / N + (m : ℝ) * (2 * Real.pi) by
    rw [hm_r]; field_simp, ← rotMatrix_mul]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * m)
  have hid : rotMatrix ((m : ℝ) * (2 * Real.pi)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix, Real.cos_int_mul_two_pi, hsin]
  rw [hid, mul_one]

private lemma rotMatrix_zmod_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    rotMatrix (2 * ((a + b).val : ℝ) * Real.pi / N) =
      rotMatrix (2 * (a.val : ℝ) * Real.pi / N) * rotMatrix (2 * (b.val : ℝ) * Real.pi / N) := by
  rw [rotMatrix_mul, rotMatrix_zmod_eq_int (a + b) (a.val + b.val) (by simp)]; push_cast; ring_nf

private lemma rotMatrix_zmod_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    rotMatrix (-(2 * (a.val : ℝ) * Real.pi / N)) =
      rotMatrix (2 * ((-a).val : ℝ) * Real.pi / N) := by
  rw [eq_comm, rotMatrix_zmod_eq_int (-a) (-(a.val : ℤ)) (by simp)]; push_cast; ring_nf

/-- Orthogonal representation of `DihedralGroup N` into `O(2, ℝ)` anchored at angle `θ₀`. -/
def dihedralRep (N : ℕ) [NeZero N] (θ₀ : ℝ) :
    DihedralGroup N →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun
    | .r k => ⟨rotMatrix (2 * (k.val : ℝ) * Real.pi / N), rotMatrix_mem_orthogonalGroup _⟩
    | .sr k => ⟨angleReflMatrix θ₀ * rotMatrix (2 * (k.val : ℝ) * Real.pi / N),
        Submonoid.mul_mem _ (angleReflMatrix_mem_orthogonalGroup _)
          (rotMatrix_mem_orthogonalGroup _)⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change (rotMatrix (2 * ((0 : ZMod N).val : ℝ) * Real.pi / N)) i j = (1 : Matrix _ _ ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, ZMod.val_zero]
  map_mul' x y := by
    cases x with
    | r a => cases y with
      | r b =>
        apply Subtype.ext
        exact rotMatrix_zmod_add a b
      | sr b =>
        apply Subtype.ext
        change angleReflMatrix θ₀ * rotMatrix (2 * ((b - a).val : ℝ) * Real.pi / N) =
          rotMatrix _ * (angleReflMatrix θ₀ * rotMatrix _)
        rw [← Matrix.mul_assoc, rot_mul_angleReflMatrix, Matrix.mul_assoc, rotMatrix_zmod_neg,
          ← rotMatrix_zmod_add (-a) b, neg_add_eq_sub]
    | sr a => cases y with
      | r b =>
        apply Subtype.ext
        change angleReflMatrix θ₀ * rotMatrix (2 * ((a + b).val : ℝ) * Real.pi / N) =
          (angleReflMatrix θ₀ * rotMatrix _) * rotMatrix _
        rw [Matrix.mul_assoc, ← rotMatrix_zmod_add a b]
      | sr b =>
        apply Subtype.ext
        let φa := 2 * (a.val : ℝ) * Real.pi / N
        let φb := 2 * (b.val : ℝ) * Real.pi / N
        change rotMatrix (2 * ((b - a).val : ℝ) * Real.pi / N) =
          (angleReflMatrix θ₀ * rotMatrix φa) * (angleReflMatrix θ₀ * rotMatrix φb)
        symm
        calc (angleReflMatrix θ₀ * rotMatrix φa) * (angleReflMatrix θ₀ * rotMatrix φb)
            = angleReflMatrix θ₀ * (rotMatrix φa * angleReflMatrix θ₀) * rotMatrix φb := by
                simp only [Matrix.mul_assoc]
          _ = (angleReflMatrix θ₀ * angleReflMatrix θ₀) * (rotMatrix (-φa) * rotMatrix φb) := by
                rw [rot_mul_angleReflMatrix]; simp only [Matrix.mul_assoc]
          _ = rotMatrix (2 * ((b - a).val : ℝ) * Real.pi / N) := by
                dsimp [φa, φb]
                rw [angleReflMatrix_sq, one_mul, rotMatrix_zmod_neg,
                  ← rotMatrix_zmod_add (-a) b, neg_add_eq_sub]

/-- `dihedralRep N θ₀` is injective into `O(2, ℝ)`. -/
theorem dihedralRep_injective (N : ℕ) [NeZero N] (θ₀ : ℝ) :
    Function.Injective (dihedralRep N θ₀) := by
  rw [injective_iff_map_eq_one]; intro g hg
  have hdet : ((dihedralRep N θ₀ g : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by rw [hg]; simp
  cases g with
  | r k =>
    have h00 : Real.cos (2 * (k.val : ℝ) * Real.pi / N) = 1 := by
      simpa [dihedralRep, rotMatrix] using congrFun₂ (congrArg Subtype.val hg) 0 0
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp h00
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmk : (k.val : ℝ) = m * N := by
      have : 2 * (k.val : ℝ) * Real.pi / N = m * (2 * Real.pi) := hm.symm
      field_simp at this ⊢; linarith [Real.pi_pos]
    have hm0 : m = 0 := by
      have h0mz : 0 ≤ m := by
        exact_mod_cast nonneg_of_mul_nonneg_left (hmk ▸ Nat.cast_nonneg _) hN
      have hm1z : m < 1 := by
        exact_mod_cast (mul_lt_iff_lt_one_left hN).mp (hmk ▸ Nat.cast_lt.mpr (ZMod.val_lt k))
      omega
    rw [hm0, Int.cast_zero, zero_mul, Nat.cast_eq_zero] at hmk
    have hk0 : k = 0 := by rw [← ZMod.natCast_zmod_val k, hmk]; simp
    subst hk0; rfl
  | sr k =>
    have hdet_sr : (angleReflMatrix θ₀ * rotMatrix (2 * (k.val : ℝ) * Real.pi / N)).det = -1 := by
      rw [Matrix.det_mul]
      have hd1 : (angleReflMatrix θ₀).det = -1 := by
        simp only [angleReflMatrix, Matrix.det_fin_two_of]
        nlinarith [Real.sin_sq_add_cos_sq (2 * θ₀)]
      have hd2 : (rotMatrix (2 * (k.val : ℝ) * Real.pi / N)).det = 1 := by
        simp only [rotMatrix, Matrix.det_fin_two_of]
        nlinarith [Real.sin_sq_add_cos_sq (2 * (k.val : ℝ) * Real.pi / N)]
      rw [hd1, hd2]; norm_num
    have hdet1 : (angleReflMatrix θ₀ * rotMatrix (2 * (k.val : ℝ) * Real.pi / N)).det = 1 := by
      simpa [dihedralRep] using hdet
    linarith

private lemma reflectionMatrix_of_polar (θ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (hv0 : v 0 = r * Real.cos θ) (hv1 : v 1 = r * Real.sin θ) :
    reflectionMatrix v = angleReflMatrix θ := by
  have hvne : v ≠ 0 := fun h ↦ by
    have h0 : v 0 = 0 := by simp [h]
    have h1 : v 1 = 0 := by simp [h]
    rw [hv0] at h0; rw [hv1] at h1
    have hr2 : r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 0 := by
      linear_combination (r * Real.cos θ) * h0 + (r * Real.sin θ) * h1
    rw [Real.cos_sq_add_sin_sq, mul_one] at hr2; exact hr (eq_zero_of_pow_eq_zero hr2)
  have hns : ‖v‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_euclideanFin2, hv0, hv1]; nlinarith [Real.cos_sq_add_sin_sq θ]
  have _hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [reflectionMatrix_def, hvne, ↓reduceIte, angleReflMatrix, Matrix.of_apply, hns, hv0,
      hv1, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp
  · rw [Real.cos_two_mul, show (1 : ℝ) = Real.cos θ ^ 2 + Real.sin θ ^ 2 from
      (Real.cos_sq_add_sin_sq θ).symm]; ring
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sin_two_mul]; ring
  · rw [Real.cos_two_mul, show (1 : ℝ) = Real.cos θ ^ 2 + Real.sin θ ^ 2 from
      (Real.cos_sq_add_sin_sq θ).symm]; ring

/-- Any generalized polygon whose side reflections belong to `{angleReflMatrix (θ₀ + k π / N)}`
is rational and its reflection group has cardinality dividing `2 * N`. -/
theorem isRationalPolygon_of_rationalSideAngles (P : GeneralizedPolygon) (N : ℕ) [NeZero N]
    (θ₀ : ℝ)
    (hsides : ∀ s ∈ P.sides, ∃ k : ℤ,
      (reflectionOrthogonal s.1 s.2 : Matrix (Fin 2) (Fin 2) ℝ) =
        angleReflMatrix (θ₀ + k * Real.pi / N)) :
    IsRationalPolygon P ∧ Nat.card (polygonReflectionGroup P) ∣ 2 * N := by
  have hle : polygonReflectionGroup P ≤ (dihedralRep N θ₀).range := by
    rw [polygonReflectionGroup_def, Subgroup.closure_le]
    rintro g ⟨s, hs, rfl⟩; obtain ⟨k, hk⟩ := hsides s hs; let kz : ZMod N := (-k : ℤ)
    refine ⟨.sr kz, ?_⟩; apply Subtype.ext; ext i j
    have hm_eq : (dihedralRep N θ₀ (.sr kz) : Matrix (Fin 2) (Fin 2) ℝ) =
        angleReflMatrix θ₀ * rotMatrix (2 * (kz.val : ℝ) * Real.pi / N) := by rfl
    rw [hm_eq, hk, rotMatrix_zmod_eq_int kz (-k) (by simp [kz])]
    have hneg : 2 * ((-k : ℤ) : ℝ) * Real.pi / N = -(2 * (k : ℝ) * Real.pi / N) := by
      push_cast; ring
    have hexp : 2 * (θ₀ + (k : ℝ) * Real.pi / N) = 2 * θ₀ + 2 * (k : ℝ) * Real.pi / N := by ring
    rw [hneg]
    fin_cases i <;> fin_cases j <;>
      simp only [angleReflMatrix, rotMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        hexp, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hfin_range : Finite (dihedralRep N θ₀).range :=
    Finite.of_surjective _ (dihedralRep N θ₀).rangeRestrict_surjective
  have hfin_P : Finite (polygonReflectionGroup P) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hcard_range : Nat.card (dihedralRep N θ₀).range = 2 * N := by
    let e : DihedralGroup N ≃ (dihedralRep N θ₀).range :=
      Equiv.ofBijective (dihedralRep N θ₀).rangeRestrict
        ⟨fun a b h ↦ dihedralRep_injective N θ₀ (congrArg Subtype.val h),
         (dihedralRep N θ₀).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, DihedralGroup.card]
  exact ⟨hfin_P, hcard_range ▸ Subgroup.card_dvd_of_le hle⟩

/-- Dihedral finiteness for generalized polygons whose side vectors have directions in
`θ₀ + (π / N) ℤ`. -/
theorem isRationalPolygon_of_rationalTriangle (P : GeneralizedPolygon) (N : ℕ) [NeZero N]
    (θ₀ : ℝ) (hdir : ∀ s ∈ P.sides, ∃ (r : ℝ) (k : ℤ), r ≠ 0 ∧
      (s.2 - s.1) 0 = r * Real.cos (θ₀ + k * Real.pi / N) ∧
      (s.2 - s.1) 1 = r * Real.sin (θ₀ + k * Real.pi / N)) :
    IsRationalPolygon P ∧ Nat.card (polygonReflectionGroup P) ∣ 2 * N :=
  isRationalPolygon_of_rationalSideAngles P N θ₀ fun s hs ↦
    let ⟨_, k, hr, h0, h1⟩ := hdir s hs
    ⟨k, reflectionMatrix_of_polar (θ₀ + k * Real.pi / N) hr (s.2 - s.1) h0 h1⟩

end Polygons

/-! ### 2. Triangular Billiards and Fagnano's Orthic Periodic Orbit Theorem -/

section FagnanoBilliard

/-- A planar triangle `T` is acute when every vertex has strictly positive inner product between
its two emanating edge vectors. -/
def IsAcuteTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i : Fin 3, 0 < ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫

/-- Definitional unfolding of `Dynamics.IsAcuteTriangle`. -/
theorem isAcuteTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAcuteTriangle T ↔
      ∀ i : Fin 3, 0 < ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫ :=
  Iff.rfl

/-- A planar triangle `T` is a right triangle when some vertex has orthogonal emanating edges. -/
def IsRightTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ i : Fin 3, ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫ = 0

theorem isRightTriangle_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsRightTriangle T ↔
      ∃ i : Fin 3, ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫ = 0 :=
  Iff.rfl

/-- A planar triangle `T` is obtuse when some vertex has strictly negative inner product between
its emanating edges. -/
def IsObtuseTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ i : Fin 3, ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫ < 0

theorem isObtuseTriangle_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsObtuseTriangle T ↔
      ∃ i : Fin 3, ⟪T.points (i + 1) -ᵥ T.points i, T.points (i + 2) -ᵥ T.points i⟫ < 0 :=
  Iff.rfl

/-- Largest interior vertex angle of a planar triangle `T`. -/
def maxTriangleAngle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  max (∠ (T.points 1) (T.points 0) (T.points 2))
    (max (∠ (T.points 2) (T.points 1) (T.points 0))
      (∠ (T.points 0) (T.points 2) (T.points 1)))

/-- Definitional unfolding of `Dynamics.maxTriangleAngle`. -/
theorem maxTriangleAngle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    maxTriangleAngle T = max (∠ (T.points 1) (T.points 0) (T.points 2))
      (max (∠ (T.points 2) (T.points 1) (T.points 0))
        (∠ (T.points 0) (T.points 2) (T.points 1))) := by rfl

/-- Periodic polygonal billiard trajectory of combinatorial bounce length `k ≥ 2` inside a planar
triangle `T`: a cyclic sequence of bounce points strictly inside open sides of `T` whose open
chords lie in `T.closedInterior` avoiding all boundary lines and obey the optical reflection law
at every bounce. -/
def IsPeriodicTriangleBilliardOrbit (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (sideIdx : ZMod k → Fin 3)
    (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  2 ≤ k ∧
  (∀ j : ZMod k, bounce j ≠ bounce (j + 1)) ∧
  (∀ j : ZMod k,
    bounce j ∈ openSegment ℝ (T.points (sideIdx j + 1)) (T.points (sideIdx j + 2))) ∧
  (∀ j : ZMod k, ∀ p ∈ openSegment ℝ (bounce j) (bounce (j + 1)),
    p ∈ T.closedInterior ∧ ∀ m : Fin 3, p ∉ affineSpan ℝ (T.points '' {m}ᶜ)) ∧
  (∀ j : ZMod k,
    let vIn := ‖bounce j - bounce (j - 1)‖⁻¹ • (bounce j - bounce (j - 1))
    let vOut := ‖bounce (j + 1) - bounce j‖⁻¹ • (bounce (j + 1) - bounce j)
    let edge := T.points (sideIdx j + 2) - T.points (sideIdx j + 1)
    (reflectionMatrix edge).toEuclideanLin vIn = vOut)

/-- Definitional characterization of `Dynamics.IsPeriodicTriangleBilliardOrbit`. -/
theorem isPeriodicTriangleBilliardOrbit_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (sideIdx : ZMod k → Fin 3)
    (bounce : ZMod k → EuclideanSpace ℝ (Fin 2)) :
    IsPeriodicTriangleBilliardOrbit T k sideIdx bounce ↔
      2 ≤ k ∧
      (∀ j : ZMod k, bounce j ≠ bounce (j + 1)) ∧
      (∀ j : ZMod k,
        bounce j ∈ openSegment ℝ (T.points (sideIdx j + 1)) (T.points (sideIdx j + 2))) ∧
      (∀ j : ZMod k, ∀ p ∈ openSegment ℝ (bounce j) (bounce (j + 1)),
        p ∈ T.closedInterior ∧ ∀ m : Fin 3, p ∉ affineSpan ℝ (T.points '' {m}ᶜ)) ∧
      (∀ j : ZMod k,
        let vIn := ‖bounce j - bounce (j - 1)‖⁻¹ • (bounce j - bounce (j - 1))
        let vOut := ‖bounce (j + 1) - bounce j‖⁻¹ • (bounce (j + 1) - bounce j)
        let edge := T.points (sideIdx j + 2) - T.points (sideIdx j + 1)
        (reflectionMatrix edge).toEuclideanLin vIn = vOut) := Iff.rfl

/-- Characterization of acute triangles via interior vertex angles strictly less than `π / 2`. -/
theorem isAcuteTriangle_iff_angle_lt_pi_div_two
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsAcuteTriangle T ↔
      ∀ i : Fin 3, ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) < Real.pi / 2 := by
  refine forall_congr' fun i ↦ ?_
  have h1 : T.points (i + 1) -ᵥ T.points i ≠ 0 :=
    vsub_ne_zero.mpr (T.independent.injective.ne (by fin_cases i <;> decide))
  have h2 : T.points (i + 2) -ᵥ T.points i ≠ 0 :=
    vsub_ne_zero.mpr (T.independent.injective.ne (by fin_cases i <;> decide))
  rw [EuclideanGeometry.angle, ← Real.cos_pi_div_two,
    ← Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩,
    Real.cos_pi_div_two, InnerProductGeometry.cos_angle]
  exact (div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2))).symm

/-- Orthic triangle of `T`: the three altitude feet `T.altitudeFoot i`. -/
def orthicTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ T.altitudeFoot i

theorem orthicTriangle_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    orthicTriangle T i = T.altitudeFoot i := by rfl

private lemma fin3_compl_pair (i : Fin 3) : ({i}ᶜ : Set (Fin 3)) = {i + 1, i + 2} := by
  ext j; fin_cases i <;> fin_cases j <;> simp

private lemma triangle_edge_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : i ≠ j) : T.points i - T.points j ≠ 0 :=
  sub_ne_zero.mpr (T.independent.injective.ne hij)

private lemma acute_side_inner_pos {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsAcuteTriangle T) (i : Fin 3) :
    0 < ⟪T.points (i + 2) - T.points (i + 1), T.points i - T.points (i + 1)⟫ ∧
    0 < ⟪T.points (i + 1) - T.points (i + 2), T.points i - T.points (i + 2)⟫ := by
  refine ⟨?_, ?_⟩
  · have h := hT (i + 1)
    have h1 : i + 1 + 1 = i + 2 := add_assoc i 1 1
    have h2 : i + 1 + 2 = i := by fin_cases i <;> rfl
    simpa [h1, h2, vsub_eq_sub] using h
  · have h := hT (i + 2)
    have h1 : i + 2 + 1 = i := by fin_cases i <;> rfl
    have h2 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
    simpa [h1, h2, vsub_eq_sub, real_inner_comm] using h

private lemma altitudeFoot_lineMap_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    let B := T.points (i + 1); let C := T.points (i + 2); let A := T.points i
    T.altitudeFoot i = AffineMap.lineMap B C (⟪A - B, C - B⟫ / ‖C - B‖ ^ 2) := by
  intro B C A
  have hmem : T.altitudeFoot i ∈ affineSpan ℝ ({B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h := T.altitudeFoot_mem_affineSpan_image_compl i
    rwa [fin3_compl_pair, Set.image_insert_eq, Set.image_singleton] at h
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hBC : C - B ≠ 0 := triangle_edge_ne_zero T (by fin_cases i <;> decide)
  have hC : ⟪C - T.altitudeFoot i, A - T.altitudeFoot i⟫ = 0 := by
    simpa only [vsub_eq_sub] using
      T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := i) (j := i + 2)
        (by fin_cases i <;> decide)
  have hB : ⟪B - T.altitudeFoot i, A - T.altitudeFoot i⟫ = 0 := by
    simpa only [vsub_eq_sub] using
      T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := i) (j := i + 1)
        (by fin_cases i <;> decide)
  have horth : ⟪C - B, A - T.altitudeFoot i⟫ = 0 := by
    rw [show C - B = (C - T.altitudeFoot i) - (B - T.altitudeFoot i) by abel,
      inner_sub_left, hC, hB, sub_zero]
  rw [← hs, AffineMap.lineMap_apply_module'] at horth ⊢
  have hlin : ⟪C - B, A - B⟫ - s * ‖C - B‖ ^ 2 = 0 := by
    rw [show A - (s • (C - B) + B) = (A - B) - s • (C - B) by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at horth; linarith
  have hst : s = ⟪A - B, C - B⟫ / ‖C - B‖ ^ 2 := by
    have hnorm : ‖C - B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hBC)
    rw [real_inner_comm (A - B) (C - B)] at hlin; field_simp; linarith
  rw [hst, AffineMap.lineMap_apply_module']

/-- In an acute triangle `T`, each orthic vertex `orthicTriangle T i` lies strictly in the open
opposite side `openSegment ℝ (T.points (i + 1)) (T.points (i + 2))`. -/
theorem orthicTriangle_mem_openSegment
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T) (i : Fin 3) :
    orthicTriangle T i ∈ openSegment ℝ (T.points (i + 1)) (T.points (i + 2)) := by
  rw [orthicTriangle_apply, altitudeFoot_lineMap_eq, openSegment_eq_image_lineMap]
  obtain ⟨hposB, hposC⟩ := acute_side_inner_pos hT i
  have hBC := triangle_edge_ne_zero T (by fin_cases i <;> decide : i + 2 ≠ i + 1)
  have hnorm : 0 < ‖T.points (i + 2) - T.points (i + 1)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hBC) 2
  refine ⟨_, ⟨div_pos (by rwa [real_inner_comm]) hnorm, ?_⟩, rfl⟩
  rw [div_lt_one hnorm, ← sub_pos]
  have hid : ‖T.points (i + 2) - T.points (i + 1)‖ ^ 2 -
      ⟪T.points i - T.points (i + 1), T.points (i + 2) - T.points (i + 1)⟫ =
      ⟪T.points (i + 1) - T.points (i + 2), T.points i - T.points (i + 2)⟫ := by
    rw [← real_inner_self_eq_norm_sq,
      show T.points i - T.points (i + 1) =
        (T.points i - T.points (i + 2)) - (T.points (i + 1) - T.points (i + 2)) by abel,
      show T.points (i + 2) - T.points (i + 1) = -(T.points (i + 1) - T.points (i + 2)) by abel,
      inner_sub_left, inner_neg_left, inner_neg_right, inner_sub_right]
    simp only [inner_neg_right, real_inner_comm]; ring
  rwa [hid]

private lemma orthic_barycentric (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT : IsAcuteTriangle T) (i : Fin 3) :
    ∃ w : Fin 3 → ℝ, ∑ m, w m = 1 ∧ w i = 0 ∧ (∀ m, m ≠ i → 0 < w m) ∧
      Finset.univ.affineCombination ℝ T.points w = orthicTriangle T i := by
  have hi := orthicTriangle_mem_openSegment hT i; rw [openSegment_eq_image_lineMap] at hi
  obtain ⟨t, ht, hpt⟩ := hi
  let w : Fin 3 → ℝ := fun m ↦ if m = i + 1 then 1 - t else if m = i + 2 then t else 0
  have hsum : ∑ m, w m = 1 := by fin_cases i <;> simp [w, Fin.sum_univ_three]
  refine ⟨w, hsum, by fin_cases i <;> simp [w], fun m hm ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases m <;> simp [w] at hm ⊢ <;> linarith [ht.1, ht.2]
  · rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum, ← hpt,
      AffineMap.lineMap_apply_module']
    fin_cases i <;> simp [w, Fin.sum_univ_three, sub_smul, smul_sub] <;> abel

/-- All three orthic vertices of an acute triangle are pairwise distinct. -/
theorem orthicTriangle_injective
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T) :
    Function.Injective (orthicTriangle T) := by
  intro i j hij; by_contra hne
  obtain ⟨wi, hwi1, hwi0, -, hwi_eq⟩ := orthic_barycentric T hT i
  obtain ⟨wj, hwj1, -, hwjpos, hwj_eq⟩ := orthic_barycentric T hT j
  have hweq : wi = wj :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).mp T.independent
      wi wj hwi1 hwj1 (hwi_eq.trans (hij.trans hwj_eq.symm))
  have := hwjpos i hne; rw [← hweq, hwi0] at this; linarith

/-- Every open orthic chord lies in `T.closedInterior` and avoids all boundary lines of `T`. -/
theorem orthicTriangle_openSegment_mem_interior
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T)
    {i j : Fin 3} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (orthicTriangle T i) (orthicTriangle T j)) :
    p ∈ T.closedInterior ∧ ∀ k : Fin 3, p ∉ affineSpan ℝ (T.points '' {k}ᶜ) := by
  obtain ⟨wi, hwi1, hwi0, hwipos, hwi_eq⟩ := orthic_barycentric T hT i
  obtain ⟨wj, hwj1, hwj0, hwjpos, hwj_eq⟩ := orthic_barycentric T hT j
  rw [openSegment_eq_image_lineMap] at hp; obtain ⟨tp, htp, hpp⟩ := hp
  let w : Fin 3 → ℝ := fun m ↦ (1 - tp) * wi m + tp * wj m
  have hw1 : ∑ m, w m = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hwi1, hwj1]; ring
  have hwpos : ∀ m : Fin 3, 0 < w m := fun m ↦ by
    have hwi_nn : 0 ≤ wi m := if h : m = i then by rw [h, hwi0] else (hwipos m h).le
    have hwj_nn : 0 ≤ wj m := if h : m = j then by rw [h, hwj0] else (hwjpos m h).le
    by_cases hm : m = i
    · have : 0 < tp * wj m := mul_pos htp.1 (hwjpos m (hm ▸ hij))
      dsimp [w]; linarith [mul_nonneg (sub_nonneg.mpr htp.2.le) hwi_nn]
    · have : 0 < (1 - tp) * wi m := mul_pos (sub_pos.mpr htp.2) (hwipos m hm)
      dsimp [w]; linarith [mul_nonneg htp.1.le hwj_nn]
  have hp_comb : Finset.univ.affineCombination ℝ T.points w = p := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, ← hpp,
      AffineMap.lineMap_apply_module', ← hwi_eq, ← hwj_eq,
      Finset.univ.affineCombination_eq_linear_combination _ _ hwi1,
      Finset.univ.affineCombination_eq_linear_combination _ _ hwj1]
    ext idx
    simp only [w, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨hp_comb ▸ (Affine.Simplex.affineCombination_mem_closedInterior_iff hw1).mpr
      (fun m ↦ ⟨(hwpos m).le, hw1 ▸ Finset.single_le_sum (fun k _ ↦ (hwpos k).le)
        (Finset.mem_univ m)⟩), fun k hpk ↦ ?_⟩
  rw [← Affine.Simplex.range_faceOpposite_points, ← hp_comb,
    Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hw1] at hpk
  exact (hwpos k).ne' hpk

private lemma cos_angle_orthic_helper {A B C : EuclideanSpace ℝ (Fin 2)}
    (hAB : A - B ≠ 0) (hAC : A - C ≠ 0) (hBC : C - B ≠ 0) (hposB : 0 < ⟪C - B, A - B⟫) :
    let H₀ := B + (⟪A - B, C - B⟫ / ‖C - B‖ ^ 2) • (C - B)
    let H₂ := B + (⟪C - B, A - B⟫ / ‖A - B‖ ^ 2) • (A - B)
    Real.cos (∠ B H₀ H₂) = Real.cos (∠ B A C) := by
  intro H₀ H₂
  let u := A - B; let v := C - B
  set d := ⟪u, v⟫
  have hd_pos : 0 < d := by simpa [d, u, v, real_inner_comm] using hposB
  have _ha_pos := norm_pos_iff.mpr hAB; have hc_pos := norm_pos_iff.mpr hBC
  have _hac_pos := norm_pos_iff.mpr hAC
  have hBH0 : B - H₀ = (-(d / ‖v‖ ^ 2)) • v := by dsimp [H₀, u, v, d]; rw [neg_smul]; abel
  have hH2_eq : H₂ = B + (d / ‖u‖ ^ 2) • u := by simp only [H₂, u, v, d, real_inner_comm]
  have hH2H0 : H₂ - H₀ = (d / ‖u‖ ^ 2) • u - (d / ‖v‖ ^ 2) • v := by
    rw [hH2_eq]; dsimp only [H₀, u, v, d]; abel
  have hnorm_BH0 : ‖B - H₀‖ = d / ‖C - B‖ := by
    rw [hBH0, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hd_pos (sq_pos_of_pos hc_pos))]; dsimp [v]; field_simp
  have hnorm_H2H0 : ‖H₂ - H₀‖ = d * ‖A - C‖ / (‖A - B‖ * ‖C - B‖) := by
    have hsq : ‖H₂ - H₀‖ ^ 2 = (d * ‖A - C‖ / (‖A - B‖ * ‖C - B‖)) ^ 2 := by
      have hAC_sq : ‖A - C‖ ^ 2 = ‖u‖ ^ 2 - 2 * d + ‖v‖ ^ 2 := by
        rw [show A - C = u - v by dsimp [u, v]; abel, norm_sub_sq_real]
      have hsub_sq := norm_sub_sq_real ((d / ‖u‖ ^ 2) • u) ((d / ‖v‖ ^ 2) • v)
      rw [← hH2H0, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at hsub_sq
      dsimp only [d] at hsub_sq ⊢
      rw [hsub_sq]
      have hAC_r : ‖A - C‖ ^ 2 = ‖A - B‖ ^ 2 - 2 * ⟪u, v⟫ + ‖C - B‖ ^ 2 := hAC_sq
      dsimp [u, v] at hAC_r ⊢
      field_simp
      linear_combination (d : ℝ) ^ 2 * hAC_r.symm
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have hinner : ⟪B - H₀, H₂ - H₀⟫ = d ^ 2 / (‖A - B‖ ^ 2 * ‖C - B‖ ^ 2) * ⟪B - A, C - A⟫ := by
    have hid : ‖u‖ ^ 2 - d = ⟪B - A, C - A⟫ := by
      have h1 := norm_sub_sq_real (B - A) (C - A)
      have h2 := norm_sub_sq_real u v
      have h3 : ‖(B - A) - (C - A)‖ = ‖v‖ := by
        rw [show (B - A) - (C - A) = -v by dsimp [v]; abel, norm_neg]
      have h4 : ‖B - A‖ = ‖u‖ := norm_sub_rev B A
      have h5 : ‖C - A‖ = ‖u - v‖ := by
        rw [show C - A = -(u - v) by dsimp [u, v]; abel, norm_neg]
      rw [h3, h4, h5] at h1
      dsimp [d] at h2 ⊢; linarith
    have hdot : ⟪B - H₀, H₂ - H₀⟫ =
        (-(d / ‖v‖ ^ 2)) * ((d / ‖u‖ ^ 2) * ⟪v, u⟫ - (d / ‖v‖ ^ 2) * ⟪v, v⟫) := by
      rw [hBH0, hH2H0, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right]
    rw [hdot, real_inner_comm u v, real_inner_self_eq_norm_sq, ← hid]
    dsimp [u, v, d]; field_simp; ring
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
    InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    hinner, hnorm_BH0, hnorm_H2H0, norm_sub_rev B A, norm_sub_rev C A]
  field_simp

private lemma orthic_point_formulas (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) :
    orthicTriangle T i = T.points (i + 1) +
      (⟪T.points i - T.points (i + 1), T.points (i + 2) - T.points (i + 1)⟫ /
        ‖T.points (i + 2) - T.points (i + 1)‖ ^ 2) • (T.points (i + 2) - T.points (i + 1)) ∧
    orthicTriangle T (i + 2) = T.points (i + 1) +
      (⟪T.points (i + 2) - T.points (i + 1), T.points i - T.points (i + 1)⟫ /
        ‖T.points i - T.points (i + 1)‖ ^ 2) • (T.points i - T.points (i + 1)) ∧
    orthicTriangle T (i + 1) = T.points (i + 2) +
      (⟪T.points (i + 1) - T.points (i + 2), T.points i - T.points (i + 2)⟫ /
        ‖T.points i - T.points (i + 2)‖ ^ 2) • (T.points i - T.points (i + 2)) := by
  have hAB := triangle_edge_ne_zero T (by fin_cases i <;> decide : i ≠ i + 1)
  refine ⟨by simpa [orthicTriangle_apply, AffineMap.lineMap_apply_module', add_comm] using
      altitudeFoot_lineMap_eq T i, ?_, ?_⟩
  · have h := altitudeFoot_lineMap_eq T (i + 2)
    have h1 : i + 2 + 1 = i := by fin_cases i <;> rfl
    have h2 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
    simp only [h1, h2, AffineMap.lineMap_apply_module'] at h
    have hnum : ⟪T.points (i + 2) - T.points i, T.points (i + 1) - T.points i⟫ =
        ‖T.points i - T.points (i + 1)‖ ^ 2 -
          ⟪T.points (i + 2) - T.points (i + 1), T.points i - T.points (i + 1)⟫ := by
      rw [← real_inner_self_eq_norm_sq,
        show T.points (i + 2) - T.points i =
          (T.points (i + 2) - T.points (i + 1)) - (T.points i - T.points (i + 1)) by abel,
        show T.points (i + 1) - T.points i = -(T.points i - T.points (i + 1)) by abel,
        inner_sub_left, inner_neg_right, inner_neg_right]; ring
    rw [orthicTriangle_apply, h, norm_sub_rev (T.points (i + 1)) (T.points i), hnum, sub_div,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hAB)), sub_smul, one_smul,
      show T.points (i + 1) - T.points i = -(T.points i - T.points (i + 1)) by abel, smul_neg]
    abel
  · have h := altitudeFoot_lineMap_eq T (i + 1)
    have h1 : i + 1 + 1 = i + 2 := add_assoc i 1 1
    have h2 : i + 1 + 2 = i := by fin_cases i <;> rfl
    simp only [h1, h2, AffineMap.lineMap_apply_module'] at h
    rw [orthicTriangle_apply, h, add_comm]

/-- Fagnano's equal-angles law: at every orthic vertex of an acute triangle, the angle of
incidence equals the angle of reflection and both equal the opposite vertex angle. -/
theorem fagnano_orthic_equal_angles
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T) (i : Fin 3) :
    ∠ (T.points (i + 1)) (orthicTriangle T i) (orthicTriangle T (i + 2)) =
      ∠ (T.points (i + 2)) (orthicTriangle T i) (orthicTriangle T (i + 1)) ∧
    ∠ (T.points (i + 1)) (orthicTriangle T i) (orthicTriangle T (i + 2)) =
      ∠ (T.points (i + 1)) (T.points i) (T.points (i + 2)) := by
  have hAB := triangle_edge_ne_zero T (by fin_cases i <;> decide : i ≠ i + 1)
  have hAC := triangle_edge_ne_zero T (by fin_cases i <;> decide : i ≠ i + 2)
  have hBC := triangle_edge_ne_zero T (by fin_cases i <;> decide : i + 2 ≠ i + 1)
  have hCB := triangle_edge_ne_zero T (by fin_cases i <;> decide : i + 1 ≠ i + 2)
  obtain ⟨hposB, hposC⟩ := acute_side_inner_pos hT i
  obtain ⟨hH0, hH2, hH1⟩ := orthic_point_formulas T i
  have hH0_swap : orthicTriangle T i = T.points (i + 2) +
      (⟪T.points i - T.points (i + 2), T.points (i + 1) - T.points (i + 2)⟫ /
        ‖T.points (i + 1) - T.points (i + 2)‖ ^ 2) • (T.points (i + 1) - T.points (i + 2)) := by
    rw [hH0, norm_sub_rev (T.points (i + 2)) (T.points (i + 1))]
    have hnum : ⟪T.points i - T.points (i + 1), T.points (i + 2) - T.points (i + 1)⟫ =
        ‖T.points (i + 1) - T.points (i + 2)‖ ^ 2 -
          ⟪T.points i - T.points (i + 2), T.points (i + 1) - T.points (i + 2)⟫ := by
      rw [← real_inner_self_eq_norm_sq,
        show T.points i - T.points (i + 1) =
          (T.points i - T.points (i + 2)) - (T.points (i + 1) - T.points (i + 2)) by abel,
        show T.points (i + 2) - T.points (i + 1) = -(T.points (i + 1) - T.points (i + 2)) by abel,
        inner_sub_left, inner_neg_right, inner_neg_right]; ring
    rw [hnum, sub_div, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hCB)), sub_smul, one_smul,
      show T.points (i + 2) - T.points (i + 1) = -(T.points (i + 1) - T.points (i + 2)) by abel,
      smul_neg]; abel
  have hcos1 := cos_angle_orthic_helper hAB hAC hBC hposB; rw [← hH0, ← hH2] at hcos1
  have hcos2 := cos_angle_orthic_helper hAC hAB hCB hposC
  rw [← hH0_swap, ← hH1, EuclideanGeometry.angle_comm (T.points (i + 2))] at hcos2
  have h1 := Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hcos1
  have h2 := Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hcos2
  exact ⟨h1.trans h2.symm, h1⟩

private lemma orthonormal_fin2_basis_sq {e₁ e₂ x : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    ⟪x, e₁⟫ ^ 2 + ⟪x, e₂⟫ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_euclideanFin2, he₁, one_pow]
  have h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by rw [← norm_sq_euclideanFin2, he₂, one_pow]
  have h12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using horth
  have hb0 : e₂ 0 ^ 2 - e₁ 1 ^ 2 = 0 := by
    linear_combination -e₂ 0 ^ 2 * h1 + e₁ 1 ^ 2 * h2 + (e₁ 0 * e₂ 0 - e₁ 1 * e₂ 1) * h12
  have hb1 : e₂ 1 ^ 2 - e₁ 0 ^ 2 = 0 := by
    linear_combination -e₂ 1 ^ 2 * h1 + e₁ 0 ^ 2 * h2 - (e₁ 0 * e₂ 0 - e₁ 1 * e₂ 1) * h12
  have h0 : (e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) * e₁ 0 = 0 := by linear_combination e₂ 1 * h12 - e₁ 1 * hb1
  have h0' : (e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) * e₁ 1 = 0 := by linear_combination e₂ 0 * h12 - e₁ 0 * hb0
  have hab : e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := eq_zero_of_pow_eq_zero (n := 2)
    (by linear_combination -(e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) ^ 2 * h1 +
      (e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) * e₁ 0 * h0 + (e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) * e₁ 1 * h0')
  have hx1 : ⟪x, e₁⟫ = x 0 * e₁ 0 + x 1 * e₁ 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hx2 : ⟪x, e₂⟫ = x 0 * e₂ 0 + x 1 * e₂ 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hx1, hx2, norm_sq_euclideanFin2]
  linear_combination x 0 ^ 2 * (h1 + hb0) + x 1 ^ 2 * (h1 + hb1) + 2 * x 0 * x 1 * hab

/-- Fagnano's vector reflection law: at every orthic vertex `H_i` of an acute triangle, orthogonal
reflection across the side vector `T(i + 2) - T(i + 1)` maps the incoming unit velocity to the
outgoing unit velocity. -/
theorem fagnano_orthic_reflection
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T) (i : Fin 3) :
    let H₀ := orthicTriangle T i; let H₁ := orthicTriangle T (i + 1)
    let H₂ := orthicTriangle T (i + 2); let s := T.points (i + 2) - T.points (i + 1)
    (reflectionMatrix s).toEuclideanLin (‖H₀ - H₂‖⁻¹ • (H₀ - H₂)) = ‖H₁ - H₀‖⁻¹ • (H₁ - H₀) := by
  intro H₀ H₁ H₂ s
  let A := T.points i; let B := T.points (i + 1); let C := T.points (i + 2)
  have hne1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hne2 : i ≠ i + 2 := by fin_cases i <;> decide
  have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hs := triangle_edge_ne_zero T hne12.symm
  have h12 : H₀ - H₂ ≠ 0 := sub_ne_zero.mpr ((orthicTriangle_injective hT).ne hne2)
  have h01 : H₁ - H₀ ≠ 0 := sub_ne_zero.mpr ((orthicTriangle_injective hT).ne hne1.symm)
  have hn : A - H₀ ≠ 0 := sub_ne_zero.mpr (T.ne_altitudeFoot i)
  have hBH0_n : ⟪B - H₀, A - H₀⟫ = 0 := by
    change ⟪T.points (i + 1) -ᵥ T.altitudeFoot i, T.points i -ᵥ T.altitudeFoot i⟫ = 0
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hne1
  have hCH0_n : ⟪C - H₀, A - H₀⟫ = 0 := by
    change ⟪T.points (i + 2) -ᵥ T.altitudeFoot i, T.points i -ᵥ T.altitudeFoot i⟫ = 0
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hne2
  have horth_sn : ⟪s, A - H₀⟫ = 0 := by
    rw [show s = (C - H₀) - (B - H₀) by dsimp [s, C, B]; abel, inner_sub_left, hCH0_n,
      hBH0_n, sub_zero]
  let e₁ := ‖s‖⁻¹ • s; let e₂ := ‖A - H₀‖⁻¹ • (A - H₀)
  have he₁ : ‖e₁‖ = 1 := norm_smul_inv_norm hs; have he₂ : ‖e₂‖ = 1 := norm_smul_inv_norm hn
  have he_orth : ⟪e₁, e₂⟫ = 0 := by
    simp [e₁, e₂, real_inner_smul_left, real_inner_smul_right, horth_sn]
  let w₁ := ‖H₀ - H₂‖⁻¹ • (H₀ - H₂); let w₂ := ‖H₁ - H₀‖⁻¹ • (H₁ - H₀)
  have hw₁ : ‖w₁‖ = 1 := norm_smul_inv_norm h12; have hw₂ : ‖w₂‖ = 1 := norm_smul_inv_norm h01
  have h_e1_eq : ⟪w₁, e₁⟫ = ⟪w₂, e₁⟫ := by
    have hmem := orthicTriangle_mem_openSegment hT i
    rw [openSegment_eq_image_lineMap] at hmem; obtain ⟨t, ht, hHt⟩ := hmem
    have hBH0 : B - H₀ = (-t) • s := by
      change T.points (i + 1) - orthicTriangle T i = (-t) • (T.points (i + 2) - T.points (i + 1))
      rw [← hHt, AffineMap.lineMap_apply_module', neg_smul]; abel
    have hCH0 : C - H₀ = (1 - t) • s := by
      change T.points (i + 2) - orthicTriangle T i =
        (1 - t) • (T.points (i + 2) - T.points (i + 1))
      rw [← hHt, AffineMap.lineMap_apply_module', sub_smul, one_smul]; abel
    have hang1 : ⟪H₂ - H₀, B - H₀⟫ = ‖H₂ - H₀‖ * ‖B - H₀‖ * Real.cos (∠ B H₀ H₂) := by
      calc ⟪H₂ - H₀, B - H₀⟫ = ⟪B - H₀, H₂ - H₀⟫ := real_inner_comm _ _
        _ = Real.cos (∠ B H₀ H₂) * (‖B - H₀‖ * ‖H₂ - H₀‖) := by
          simpa [EuclideanGeometry.angle, vsub_eq_sub] using
            (InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - H₀) (H₂ - H₀)).symm
        _ = ‖H₂ - H₀‖ * ‖B - H₀‖ * Real.cos (∠ B H₀ H₂) := by ring
    have hang2 : ⟪H₁ - H₀, C - H₀⟫ = ‖H₁ - H₀‖ * ‖C - H₀‖ * Real.cos (∠ C H₀ H₁) := by
      calc ⟪H₁ - H₀, C - H₀⟫ = ⟪C - H₀, H₁ - H₀⟫ := real_inner_comm _ _
        _ = Real.cos (∠ C H₀ H₁) * (‖C - H₀‖ * ‖H₁ - H₀‖) := by
          simpa [EuclideanGeometry.angle, vsub_eq_sub] using
            (InnerProductGeometry.cos_angle_mul_norm_mul_norm (C - H₀) (H₁ - H₀)).symm
        _ = ‖H₁ - H₀‖ * ‖C - H₀‖ * Real.cos (∠ C H₀ H₁) := by ring
    have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    have h_lhs : ⟪w₁, e₁⟫ = Real.cos (∠ B H₀ H₂) := by
      have hw1_dot : ⟪H₀ - H₂, s⟫ = t⁻¹ * ⟪H₂ - H₀, B - H₀⟫ := by
        rw [hBH0, real_inner_smul_right, show H₀ - H₂ = -(H₂ - H₀) by abel, inner_neg_left]
        field_simp [ht.1.ne']
      have hnBH0 : ‖B - H₀‖ = t * ‖s‖ := by
        rw [hBH0, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
      have hnH20 : ‖H₂ - H₀‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero, ne_comm]; exact sub_ne_zero.mp h12
      rw [show ⟪w₁, e₁⟫ = ‖H₀ - H₂‖⁻¹ * ‖s‖⁻¹ * ⟪H₀ - H₂, s⟫ by
          simp only [w₁, e₁, real_inner_smul_left, real_inner_smul_right]; ring,
        hw1_dot, hang1, hnBH0, norm_sub_rev H₀ H₂]; field_simp [ht.1.ne', hnH20, hns]
    have h_rhs : ⟪w₂, e₁⟫ = Real.cos (∠ C H₀ H₁) := by
      have hw2_dot : ⟪H₁ - H₀, s⟫ = (1 - t)⁻¹ * ⟪H₁ - H₀, C - H₀⟫ := by
        rw [hCH0, real_inner_smul_right]; field_simp [sub_ne_zero.mpr ht.2.ne']
      have hnCH0 : ‖C - H₀‖ = (1 - t) * ‖s‖ := by
        rw [hCH0, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)]
      have hnH10 : ‖H₁ - H₀‖ ≠ 0 := norm_ne_zero_iff.mpr h01
      rw [show ⟪w₂, e₁⟫ = ‖H₁ - H₀‖⁻¹ * ‖s‖⁻¹ * ⟪H₁ - H₀, s⟫ by
          simp only [w₂, e₁, real_inner_smul_left, real_inner_smul_right]; ring,
        hw2_dot, hang2, hnCH0]; field_simp [sub_ne_zero.mpr ht.2.ne', hnH10, hns]
    rw [h_lhs, h_rhs, (fagnano_orthic_equal_angles hT i).1]
  obtain ⟨hposB, hposC⟩ := acute_side_inner_pos hT i
  obtain ⟨_, hH2, hH1⟩ := orthic_point_formulas T i
  have hw₁_neg : ⟪w₁, e₂⟫ < 0 := by
    have hAB := triangle_edge_ne_zero T hne1
    have hAB_n : ⟪A - B, A - H₀⟫ = ‖A - H₀‖ ^ 2 := by
      rw [show A - B = (A - H₀) - (B - H₀) by abel, inner_sub_left, hBH0_n, sub_zero,
        real_inner_self_eq_norm_sq]
    have h20 : 0 < ⟪H₂ - H₀, A - H₀⟫ := by
      rw [show H₂ - H₀ = (H₂ - B) + (B - H₀) by abel, inner_add_left, hBH0_n, add_zero]
      dsimp only [H₂, B]; rw [hH2, add_sub_cancel_left, real_inner_smul_left, hAB_n]
      exact mul_pos (div_pos hposB (pow_pos (norm_pos_iff.mpr hAB) 2))
        (pow_pos (norm_pos_iff.mpr hn) 2)
    rw [show ⟪w₁, e₂⟫ = -(‖H₀ - H₂‖⁻¹ * ‖A - H₀‖⁻¹ * ⟪H₂ - H₀, A - H₀⟫) by
      simp only [w₁, e₂, real_inner_smul_left, real_inner_smul_right,
        show H₀ - H₂ = -(H₂ - H₀) by abel, inner_neg_left]; ring]
    exact neg_lt_zero.mpr (mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr h12))
      (inv_pos.mpr (norm_pos_iff.mpr hn))) h20)
  have hw₂_pos : 0 < ⟪w₂, e₂⟫ := by
    have hAC := triangle_edge_ne_zero T hne2
    have hAC_n : ⟪A - C, A - H₀⟫ = ‖A - H₀‖ ^ 2 := by
      rw [show A - C = (A - H₀) - (C - H₀) by abel, inner_sub_left, hCH0_n, sub_zero,
        real_inner_self_eq_norm_sq]
    have h10 : 0 < ⟪H₁ - H₀, A - H₀⟫ := by
      rw [show H₁ - H₀ = (H₁ - C) + (C - H₀) by abel, inner_add_left, hCH0_n, add_zero]
      dsimp only [H₁, C]; rw [hH1, add_sub_cancel_left, real_inner_smul_left, hAC_n]
      exact mul_pos (div_pos hposC (pow_pos (norm_pos_iff.mpr hAC) 2))
        (pow_pos (norm_pos_iff.mpr hn) 2)
    rw [show ⟪w₂, e₂⟫ = ‖H₁ - H₀‖⁻¹ * ‖A - H₀‖⁻¹ * ⟪H₁ - H₀, A - H₀⟫ by
      simp only [w₂, e₂, real_inner_smul_left, real_inner_smul_right]; ring]
    exact mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr h01))
      (inv_pos.mpr (norm_pos_iff.mpr hn))) h10
  have h_e2_eq : -⟪w₁, e₂⟫ = ⟪w₂, e₂⟫ := by
    have hsq1 := orthonormal_fin2_basis_sq (x := w₁) he₁ he₂ he_orth
    have hsq2 := orthonormal_fin2_basis_sq (x := w₂) he₁ he₂ he_orth
    rw [hw₁, one_pow] at hsq1; rw [hw₂, one_pow, ← h_e1_eq] at hsq2
    have hsq_eq : (-⟪w₁, e₂⟫) ^ 2 = ⟪w₂, e₂⟫ ^ 2 := by linarith
    have hpos1 : 0 < -⟪w₁, e₂⟫ := neg_pos.mpr hw₁_neg
    nlinarith [hsq_eq, hpos1]
  rw [toEuclideanLin_reflectionMatrix hs]; apply sub_eq_zero.mp
  change ((2 * ⟪w₁, s⟫ / ‖s‖ ^ 2) • s - w₁) - w₂ = 0
  have hsq := orthonormal_fin2_basis_sq (x := ((2 * ⟪w₁, s⟫ / ‖s‖ ^ 2) • s - w₁) - w₂)
    he₁ he₂ he_orth
  have hzero1 : ⟪((2 * ⟪w₁, s⟫ / ‖s‖ ^ 2) • s - w₁) - w₂, e₁⟫ = 0 := by
    have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    have he1_s : ⟪s, e₁⟫ = ‖s‖ := by
      simp only [e₁, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have hw1_s : ⟪w₁, s⟫ = ‖s‖ * ⟪w₁, e₁⟫ := by simp only [e₁, real_inner_smul_right]; field_simp
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, he1_s, hw1_s]
    field_simp; linarith [h_e1_eq]
  have hzero2 : ⟪((2 * ⟪w₁, s⟫ / ‖s‖ ^ 2) • s - w₁) - w₂, e₂⟫ = 0 := by
    have hs_e2 : ⟪s, e₂⟫ = 0 := by simp [e₂, real_inner_smul_right, horth_sn]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hs_e2, mul_zero, zero_sub]
    linarith [h_e2_eq]
  rw [hzero1, hzero2] at hsq
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linarith))

/-- Fagnano's period-three billiard theorem: in every acute planar triangle `T`, the orthic
triangle forms a genuine periodic billiard trajectory of combinatorial period `3`. -/
theorem isPeriodicTriangleBilliardOrbit_orthic
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsAcuteTriangle T) :
    IsPeriodicTriangleBilliardOrbit T 3 id (orthicTriangle T) := by
  refine ⟨by decide, fun j ↦ ?_, fun j ↦ orthicTriangle_mem_openSegment hT j,
    fun j p hp ↦ orthicTriangle_openSegment_mem_interior hT (by fin_cases j <;> decide) hp,
    fun j ↦ ?_⟩
  · exact (orthicTriangle_injective hT).ne (by fin_cases j <;> decide)
  · fin_cases j
    · exact fagnano_orthic_reflection hT 0
    · exact fagnano_orthic_reflection hT 1
    · exact fagnano_orthic_reflection hT 2

end FagnanoBilliard

end Dynamics
