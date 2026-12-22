module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Polyhedral Decomposition in Finite-Dimensional, Banach, and Hilbert Spaces

This module develops a unified, universe-polymorphic theory of polyhedral sets across algebraic
vector spaces, real Banach spaces, and real Hilbert spaces strictly under standard Lean axioms:

1. **Definitions and membership APIs**: `Optimization.polyhedron`, `Optimization.banachPolyhedron`,
   `Optimization.hilbertPolyhedron`, `Optimization.hilbertSubspacePolyhedron`, and
   `Optimization.polyhedronLineality`, together with `_def`, `@[simp, grind =]` membership
   characterizations, convexity, and closedness.
2. **Finite-dimensional Minkowski--Weyl theorem for affine polyhedra**: every affine polyhedron in
   a finite-dimensional real vector space equals the Minkowski sum of a finitely generated polytope
   and a finitely generated pointed cone (`Optimization.minkowskiWeyl_polyhedron`), and conversely
   (`Optimization.exists_polyhedron_eq_convexHull_add_cone`), proved via homogenization in `V × ℝ`.
3. **Banach-space polyhedral decomposition**: any polyhedron cut out by finitely many continuous
   linear functionals on a real Banach space decomposes as `X₁ + (P ∩ X₂)` where `X₁` is the
   closed common kernel and `X₂` is a finite-dimensional algebraic complement
   (`Optimization.banachPolyhedron_decomposition`), and conversely any finite-dimensional polyhedron
   in `X₂` lifts to a continuous polyhedron on `X`
   (`Optimization.banachPolyhedron_of_compl_decomposition`).
4. **Hilbert-space orthogonal decomposition and pointedness**: every inner-product polyhedron on a
   real Hilbert space splits orthogonally as `Vᗮ + conv(y) + cone(z)` for `V = span(α)`
   (`Optimization.hilbertPolyhedron_decomposition`) and conversely
   (`Optimization.hilbertPolyhedron_of_orthogonal_decomposition`), while the reduced polyhedron on
   `V` has trivial lineality space (`Optimization.linealitySpace_reducedHilbertPolyhedron_eq_bot`)
   and contains no affine line (`Optimization.no_line_in_reducedHilbertPolyhedron`).
5. **Biorthogonal lifting and decomposition in Hilbert-space inclusions**: when an orthonormal
   family `αHat` in `Y` satisfies `∑ i, Metric.infDist (αHat i) S < 1`, there exists a dual family
   `β` in `S` with `⟪αHat i, β j⟫_ℝ = δ_{ij}`
   (`Optimization.exists_biorthogonal_of_sum_infDist_lt_one`); ambient normals project onto
   `S.topologicalClosure` without changing the subspace polyhedron
   (`Optimization.hilbertSubspacePolyhedron_eq_topologicalClosure_proj`), and a biorthogonal family
   decomposes `hilbertSubspacePolyhedron S α b` into a nullspace summand plus a finite-dimensional
   Minkowski--Weyl summand in `span(β)`
   (`Optimization.hilbertSubspacePolyhedron_biorthogonal_decomposition`).
6. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**: explicit decompositions
   for a non-empty strip with nontrivial lineality, an empty infeasible system, and a shifted
   nonnegative orthant with nontrivial recession cone.

## Main declarations

- `Optimization.polyhedron`, `Optimization.polyhedron_def`, `Optimization.mem_polyhedron_iff`,
  `Optimization.convex_polyhedron`.
- `Optimization.banachPolyhedron`, `Optimization.banachPolyhedron_def`,
  `Optimization.mem_banachPolyhedron_iff`, `Optimization.isClosed_banachPolyhedron`,
  `Optimization.convex_banachPolyhedron`.
- `Optimization.hilbertPolyhedron`, `Optimization.hilbertPolyhedron_def`,
  `Optimization.mem_hilbertPolyhedron_iff`, `Optimization.isClosed_hilbertPolyhedron`,
  `Optimization.convex_hilbertPolyhedron`.
- `Optimization.hilbertSubspacePolyhedron`, `Optimization.hilbertSubspacePolyhedron_def`,
  `Optimization.mem_hilbertSubspacePolyhedron_iff`.
- `Optimization.polyhedronLineality`, `Optimization.polyhedronLineality_def`,
  `Optimization.mem_polyhedronLineality_iff`.
- `Optimization.minkowskiWeyl_polyhedron`, `Optimization.exists_polyhedron_eq_convexHull_add_cone`.
- `Optimization.banachPolyhedron_decomposition`,
  `Optimization.banachPolyhedron_of_compl_decomposition`.
- `Optimization.hilbertPolyhedron_decomposition`,
  `Optimization.hilbertPolyhedron_of_orthogonal_decomposition`,
  `Optimization.linealitySpace_reducedHilbertPolyhedron_eq_bot`,
  `Optimization.no_line_in_reducedHilbertPolyhedron`.
- `Optimization.exists_biorthogonal_of_sum_infDist_lt_one`,
  `Optimization.hilbertSubspacePolyhedron_eq_topologicalClosure_proj`,
  `Optimization.hilbertSubspacePolyhedron_biorthogonal_decomposition`.
- `Optimization.hilbertPolyhedron_strip_witness_fin2`,
  `Optimization.hilbertPolyhedron_empty_witness_fin2`,
  `Optimization.hilbertPolyhedron_shiftedOrthant_witness_fin2`.

## References

* Michael Hintermüller, Jianfeng Ning, *Constrained Neural Parameterization for Optimization in
  Function Spaces*, arXiv:2606.00855 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise InnerProductSpace

namespace Optimization

/-! ### 1. Polyhedra and lineality space definitions -/

section Definitions

/-- An affine polyhedron `{x : V | ∀ i, f i x ≤ b i}` cut out by finitely many linear functionals
`f : Fin n → V →ₗ[ℝ] ℝ` and right-hand sides `b : Fin n → ℝ`. -/
@[expose] def polyhedron {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) (b : Fin n → ℝ) : Set V :=
  {x | ∀ i, f i x ≤ b i}

/-- Definitional unfolding of `Optimization.polyhedron`. -/
theorem polyhedron_def {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) (b : Fin n → ℝ) :
    polyhedron f b = {x | ∀ i, f i x ≤ b i} := rfl

/-- Membership in an affine polyhedron `Optimization.polyhedron f b`. -/
@[simp, grind =]
theorem mem_polyhedron_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {f : Fin n → V →ₗ[ℝ] ℝ} {b : Fin n → ℝ} {x : V} :
    x ∈ polyhedron f b ↔ ∀ i, f i x ≤ b i := .rfl

/-- Every affine polyhedron `Optimization.polyhedron f b` is convex. -/
theorem convex_polyhedron {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) (b : Fin n → ℝ) :
    Convex ℝ (polyhedron f b) := by
  intro x hx y hy a c ha hc hac i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc a * f i x + c * f i y ≤ a * b i + c * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = (a + c) * b i := by ring
    _ = b i := by rw [hac, one_mul]

/-- A continuous affine polyhedron `{x : X | ∀ i, α i x ≤ b i}` in a real normed space, cut out by
finitely many continuous linear functionals `α : Fin n → StrongDual ℝ X`. -/
@[expose] def banachPolyhedron {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (α : Fin n → StrongDual ℝ X) (b : Fin n → ℝ) : Set X :=
  {x | ∀ i, α i x ≤ b i}

/-- Definitional unfolding of `Optimization.banachPolyhedron`. -/
theorem banachPolyhedron_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (α : Fin n → StrongDual ℝ X) (b : Fin n → ℝ) :
    banachPolyhedron α b = {x | ∀ i, α i x ≤ b i} := rfl

/-- Membership in `Optimization.banachPolyhedron α b`. -/
@[simp, grind =]
theorem mem_banachPolyhedron_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {α : Fin n → StrongDual ℝ X} {b : Fin n → ℝ} {x : X} :
    x ∈ banachPolyhedron α b ↔ ∀ i, α i x ≤ b i := .rfl

/-- Every continuous affine polyhedron `Optimization.banachPolyhedron α b` is closed. -/
theorem isClosed_banachPolyhedron {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (α : Fin n → StrongDual ℝ X) (b : Fin n → ℝ) :
    IsClosed (banachPolyhedron α b) := by
  have heq : banachPolyhedron α b = ⋂ i, {x : X | α i x ≤ b i} := by
    ext x
    simp [banachPolyhedron]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (α i).continuous continuous_const

/-- Every continuous affine polyhedron `Optimization.banachPolyhedron α b` is convex. -/
theorem convex_banachPolyhedron {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (α : Fin n → StrongDual ℝ X) (b : Fin n → ℝ) :
    Convex ℝ (banachPolyhedron α b) :=
  convex_polyhedron (fun i ↦ (α i).toLinearMap) b

/-- An inner-product polyhedron `{x : X | ∀ i, ⟪α i, x⟫_ℝ ≤ b i}` in a real inner product space,
cut out by finitely many inner-product halfspaces. -/
@[expose] def hilbertPolyhedron {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
    (α : Fin n → X) (b : Fin n → ℝ) : Set X :=
  {x | ∀ i, ⟪α i, x⟫_ℝ ≤ b i}

/-- Definitional unfolding of `Optimization.hilbertPolyhedron`. -/
theorem hilbertPolyhedron_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
    (α : Fin n → X) (b : Fin n → ℝ) :
    hilbertPolyhedron α b = {x | ∀ i, ⟪α i, x⟫_ℝ ≤ b i} := rfl

/-- Membership in `Optimization.hilbertPolyhedron α b`. -/
@[simp, grind =]
theorem mem_hilbertPolyhedron_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n : ℕ} {α : Fin n → X} {b : Fin n → ℝ} {x : X} :
    x ∈ hilbertPolyhedron α b ↔ ∀ i, ⟪α i, x⟫_ℝ ≤ b i := .rfl

/-- Every inner-product polyhedron `Optimization.hilbertPolyhedron α b` is closed. -/
theorem isClosed_hilbertPolyhedron {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n : ℕ} (α : Fin n → X) (b : Fin n → ℝ) :
    IsClosed (hilbertPolyhedron α b) :=
  isClosed_banachPolyhedron (fun i ↦ innerSL ℝ (α i)) b

/-- Every inner-product polyhedron `Optimization.hilbertPolyhedron α b` is convex. -/
theorem convex_hilbertPolyhedron {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n : ℕ} (α : Fin n → X) (b : Fin n → ℝ) :
    Convex ℝ (hilbertPolyhedron α b) :=
  convex_banachPolyhedron (fun i ↦ innerSL ℝ (α i)) b

/-- The restriction `{u : S | ∀ i, ⟪α i, (u : Y)⟫_ℝ ≤ b i}` of an ambient inner-product polyhedron
to a submodule `S : Submodule ℝ Y`. -/
@[expose] def hilbertSubspacePolyhedron {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Submodule ℝ Y) {n : ℕ} (α : Fin n → Y) (b : Fin n → ℝ) : Set S :=
  {u : S | ∀ i, ⟪α i, (u : Y)⟫_ℝ ≤ b i}

/-- Definitional unfolding of `Optimization.hilbertSubspacePolyhedron`. -/
theorem hilbertSubspacePolyhedron_def {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Submodule ℝ Y) {n : ℕ} (α : Fin n → Y) (b : Fin n → ℝ) :
    hilbertSubspacePolyhedron S α b = {u : S | ∀ i, ⟪α i, (u : Y)⟫_ℝ ≤ b i} := rfl

/-- Membership in `Optimization.hilbertSubspacePolyhedron S α b`. -/
@[simp, grind =]
theorem mem_hilbertSubspacePolyhedron_iff {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {S : Submodule ℝ Y} {n : ℕ} {α : Fin n → Y} {b : Fin n → ℝ}
    {u : S} :
    u ∈ hilbertSubspacePolyhedron S α b ↔ ∀ i, ⟪α i, (u : Y)⟫_ℝ ≤ b i := .rfl

/-- The lineality space `⨅ i, LinearMap.ker (f i)` of an affine polyhedron defined by
`f : Fin n → V →ₗ[ℝ] ℝ`. -/
@[expose] def polyhedronLineality {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) : Submodule ℝ V :=
  ⨅ i, LinearMap.ker (f i)

/-- Definitional unfolding of `Optimization.polyhedronLineality`. -/
theorem polyhedronLineality_def {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) :
    polyhedronLineality f = ⨅ i, LinearMap.ker (f i) := rfl

/-- Membership in `Optimization.polyhedronLineality f`. -/
@[simp, grind =]
theorem mem_polyhedronLineality_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {f : Fin n → V →ₗ[ℝ] ℝ} {x : V} :
    x ∈ polyhedronLineality f ↔ ∀ i, f i x = 0 := by
  simp [polyhedronLineality]

end Definitions

/-! ### 2. Finite-dimensional Minkowski--Weyl theorem for affine polyhedra -/

section MinkowskiWeyl

private def homogenizeFunctional {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (b : ℝ) : Module.Dual ℝ (V × ℝ) :=
  b • LinearMap.snd ℝ V ℝ - f.comp (LinearMap.fst ℝ V ℝ)

private lemma homogenizeFunctional_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (b : ℝ) (w : V × ℝ) :
    homogenizeFunctional f b w = b * w.2 - f w.1 := by
  simp [homogenizeFunctional]

private lemma image_subtype_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (A B : Set W) :
    ((↑) : W → V) '' (A + B) = (((↑) : W → V) '' A) + (((↑) : W → V) '' B) := by
  ext x
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : V), ⟨a, ha, rfl⟩, (b : V), ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

private lemma image_subtype_convexHull_range {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) {p : ℕ} (y : Fin p → W) :
    ((↑) : W → V) '' convexHull ℝ (Set.range y) =
      convexHull ℝ (Set.range (fun i ↦ (y i : V))) := by
  rw [← Submodule.coe_subtype, LinearMap.image_convexHull, ← Set.range_comp]
  rfl

private lemma image_subtype_pointedCone_hull_range {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) {q : ℕ} (z : Fin q → W) :
    ((↑) : W → V) '' (PointedCone.hull ℝ (Set.range z) : Set W) =
      (PointedCone.hull ℝ (Set.range (fun j ↦ (z j : V))) : Set V) := by
  have hmap : PointedCone.map W.subtype (PointedCone.hull ℝ (Set.range z)) =
      PointedCone.hull ℝ (Set.range (fun j ↦ (z j : V))) := by
    change Submodule.map (W.subtype.restrictScalars (Nonneg ℝ))
        (Submodule.span (Nonneg ℝ) (Set.range z)) =
      Submodule.span (Nonneg ℝ) (Set.range (fun j ↦ (z j : V)))
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  simpa using congrArg (fun C : PointedCone ℝ V ↦ (C : Set V)) hmap

/-- **Minkowski--Weyl theorem (H-to-V direction for affine polyhedra)**: every affine polyhedron
`polyhedron f b` in a finite-dimensional real vector space is the Minkowski sum of the convex hull
of finitely many points `y : Fin p → V` and the conic hull of finitely many rays `z : Fin q → V`.
-/
theorem minkowskiWeyl_polyhedron {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {n : ℕ} (f : Fin n → V →ₗ[ℝ] ℝ) (b : Fin n → ℝ) :
    ∃ (p q : ℕ) (y : Fin p → V) (z : Fin q → V),
      polyhedron f b =
        convexHull ℝ (Set.range y) + (PointedCone.hull ℝ (Set.range z) : Set V) := by
  classical
  let φ₀ : Module.Dual ℝ (V × ℝ) := LinearMap.snd ℝ V ℝ
  let φ : Fin n → Module.Dual ℝ (V × ℝ) := fun i ↦ homogenizeFunctional (f i) (b i)
  let S : Set (Module.Dual ℝ (V × ℝ)) := insert φ₀ (Set.range φ)
  have hS_fin : S.Finite := (Set.finite_range φ).insert φ₀
  let K : PointedCone ℝ (V × ℝ) :=
    PointedCone.dual (LinearMap.id : Module.Dual ℝ (V × ℝ) →ₗ[ℝ] Module.Dual ℝ (V × ℝ)) S
  have hK_dfg : K.DualFG (LinearMap.id : Module.Dual ℝ (V × ℝ) →ₗ[ℝ] Module.Dual ℝ (V × ℝ)) :=
    PointedCone.DualFG.dual_of_finite LinearMap.id hS_fin
  obtain ⟨s, hs⟩ := hK_dfg.fg
  have hs_cone : PointedCone.hull ℝ (s : Set (V × ℝ)) = K := hs
  have hs_nonneg : ∀ w ∈ s, 0 ≤ w.2 := by
    intro w hws
    have hwK : w ∈ K := by
      rw [← hs_cone]
      exact PointedCone.subset_hull hws
    have h0 := hwK (Set.mem_insert φ₀ (Set.range φ))
    simpa [φ₀] using h0
  have hslice : {x : V | (x, (1 : ℝ)) ∈ K} = polyhedron f b := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_polyhedron_iff]
    constructor
    · intro hx i
      have hi := hx (Set.mem_insert_of_mem φ₀ ⟨i, rfl⟩)
      simp only [LinearMap.id_coe, id_eq, φ, homogenizeFunctional_apply, mul_one, sub_nonneg] at hi
      exact hi
    · intro hx g hg
      rcases Set.mem_insert_iff.mp hg with rfl | ⟨i, rfl⟩
      · simp [φ₀]
      · simp only [LinearMap.id_coe, id_eq, φ, homogenizeFunctional_apply, mul_one, sub_nonneg]
        exact hx i
  have hmw := Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg
  change {x : V | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set (V × ℝ))} = _ at hmw
  rw [hs_cone, hslice] at hmw
  let posFin := s.positiveSliceGenerators
  let zeroFin := s.zeroSliceGenerators
  let ePos := posFin.equivFin
  let eZero := zeroFin.equivFin
  refine ⟨posFin.card, zeroFin.card, fun i ↦ (ePos.symm i).val, fun j ↦ (eZero.symm j).val, ?_⟩
  have hPosRange : Set.range (fun i ↦ (ePos.symm i).val) = (posFin : Set V) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (ePos.symm i).property
    · intro hx
      refine ⟨ePos ⟨x, hx⟩, ?_⟩
      simp
  have hZeroRange : Set.range (fun j ↦ (eZero.symm j).val) = (zeroFin : Set V) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩
      exact (eZero.symm j).property
    · intro hx
      refine ⟨eZero ⟨x, hx⟩, ?_⟩
      simp
  rw [hPosRange, hZeroRange]
  exact hmw

/-- **Minkowski--Weyl theorem (V-to-H direction for affine polyhedra)**: in a finite-dimensional
real vector space, the Minkowski sum of the convex hull of finitely many points `y : Fin p → V`
and the conic hull of finitely many rays `z : Fin q → V` is cut out by finitely many linear
inequalities `polyhedron f b`. -/
theorem exists_polyhedron_eq_convexHull_add_cone {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {p q : ℕ} (y : Fin p → V) (z : Fin q → V) :
    ∃ (n : ℕ) (f : Fin n → V →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      convexHull ℝ (Set.range y) + (PointedCone.hull ℝ (Set.range z) : Set V) =
        polyhedron f b := by
  classical
  let s : Finset (V × ℝ) :=
    Finset.univ.image (fun i : Fin p ↦ (y i, (1 : ℝ))) ∪
      Finset.univ.image (fun j : Fin q ↦ (z j, (0 : ℝ)))
  have hs_nonneg : ∀ w ∈ s, 0 ≤ w.2 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_image.mp hw1 with ⟨i, -, rfl⟩
      norm_num
    · rcases Finset.mem_image.mp hw2 with ⟨j, -, rfl⟩
      simp
  have hPosRange : (s.positiveSliceGenerators : Set V) = Set.range y := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_positiveSliceGenerators, Set.mem_range]
    constructor
    · rintro ⟨w, hw, hwpos, rfl⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨i, -, rfl⟩
        exact ⟨i, by simp⟩
      · rcases Finset.mem_image.mp hw2 with ⟨j, -, rfl⟩
        simp at hwpos
    · rintro ⟨i, rfl⟩
      refine ⟨(y i, 1), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
        zero_lt_one, by simp⟩
  have hZeroRange : (s.zeroSliceGenerators : Set V) = Set.range z := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_zeroSliceGenerators, Set.mem_range]
    constructor
    · rintro ⟨w, hw, hw0, rfl⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨i, -, rfl⟩
        simp at hw0
      · rcases Finset.mem_image.mp hw2 with ⟨j, -, rfl⟩
        exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨(z j, 0),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), rfl, rfl⟩
  have hslice := Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg
  change {x : V | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set (V × ℝ))} = _ at hslice
  rw [hPosRange, hZeroRange] at hslice
  let C : PointedCone ℝ (V × ℝ) := PointedCone.hull ℝ (s : Set (V × ℝ))
  have hC_fg : C.FG := Submodule.fg_span s.finite_toSet
  obtain ⟨T, hT⟩ := hC_fg.cone_dualFG
  let eT := T.equivFin
  let φ : Fin T.card → Module.Dual ℝ (V × ℝ) := fun k ↦ (eT.symm k).val
  let f : Fin T.card → V →ₗ[ℝ] ℝ := fun k ↦ -(φ k).comp (LinearMap.inl ℝ V ℝ)
  let b : Fin T.card → ℝ := fun k ↦ φ k (0, 1)
  refine ⟨T.card, f, b, ?_⟩
  rw [← hslice]
  ext x
  simp only [Set.mem_ofPred_eq, mem_polyhedron_iff]
  have hdecomp : ∀ k : Fin T.card, φ k (x, (1 : ℝ)) = -f k x + b k := by
    intro k
    have hsplit : (x, (1 : ℝ)) = LinearMap.inl ℝ V ℝ x + (0, (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add]
    simp [f, b]
  constructor
  · intro hx k
    have hx' : (x, (1 : ℝ)) ∈ PointedCone.dual LinearMap.id (T : Set (Module.Dual ℝ (V × ℝ))) := by
      change (x, (1 : ℝ)) ∈ C at hx
      rwa [hT]
    have hk := hx' (Finset.mem_coe.mpr (eT.symm k).property)
    change 0 ≤ φ k (x, (1 : ℝ)) at hk
    linarith [hdecomp k]
  · intro hx
    change (x, (1 : ℝ)) ∈ C
    rw [← hT]
    intro g hg
    have hgT : g ∈ T := Finset.mem_coe.mp hg
    have hgeq : φ (eT ⟨g, hgT⟩) = g := by simp [φ]
    have hk := hx (eT ⟨g, hgT⟩)
    change 0 ≤ g (x, (1 : ℝ))
    rw [← hgeq, hdecomp]
    linarith

end MinkowskiWeyl

/-! ### 3. Banach-space polyhedral decomposition -/

section BanachDecomposition

/-- **Banach-space polyhedral decomposition**: for finitely many continuous linear functionals
`α : Fin n → StrongDual ℝ X` on a real normed (in particular, Banach) space `X`, the common kernel
`X₁` is closed and admits a finite-dimensional algebraic complement `X₂` such that
`banachPolyhedron α b = X₁ + (banachPolyhedron α b ∩ X₂)`. -/
theorem banachPolyhedron_decomposition {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (α : Fin n → StrongDual ℝ X) (b : Fin n → ℝ) :
    let X₁ : Submodule ℝ X := ⨅ i, LinearMap.ker (α i).toLinearMap
    IsClosed (X₁ : Set X) ∧
      ∃ X₂ : Submodule ℝ X, IsCompl X₁ X₂ ∧ FiniteDimensional ℝ X₂ ∧
        banachPolyhedron α b = (X₁ : Set X) + (banachPolyhedron α b ∩ (X₂ : Set X)) := by
  intro X₁
  have hX₁_closed : IsClosed (X₁ : Set X) := by
    have heq : (X₁ : Set X) = ⋂ i, {x : X | α i x = 0} := by
      ext x
      simp [X₁]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq (α i).continuous continuous_const
  refine ⟨hX₁_closed, ?_⟩
  let L : X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ α i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hker : LinearMap.ker L = X₁ := by
    ext x
    simp [L, X₁, funext_iff]
  have hquot_fd : FiniteDimensional ℝ (X ⧸ X₁) := by
    have heq : (X ⧸ X₁) ≃ₗ[ℝ] LinearMap.range L :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans L.quotKerEquivRange
    exact LinearEquiv.finiteDimensional heq.symm
  obtain ⟨X₂, hcompl⟩ := Submodule.exists_isCompl X₁
  have hX₂_fd : FiniteDimensional ℝ X₂ :=
    LinearEquiv.finiteDimensional (X₁.quotientEquivOfIsCompl X₂ hcompl)
  refine ⟨X₂, hcompl, hX₂_fd, ?_⟩
  ext x
  constructor
  · intro hx
    have hsup : x ∈ X₁ ⊔ X₂ := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hsup
    refine ⟨x₁, hx₁, x₂, ⟨fun i ↦ ?_, hx₂⟩, rfl⟩
    have hα₁ : α i x₁ = 0 := (Submodule.mem_iInf _).mp hx₁ i
    have hxi := hx i
    rw [map_add, hα₁, zero_add] at hxi
    exact hxi
  · rintro ⟨x₁, hx₁, x₂, ⟨hx₂, -⟩, rfl⟩ i
    have hα₁ : α i x₁ = 0 := (Submodule.mem_iInf _).mp hx₁ i
    rw [map_add, hα₁, zero_add]
    exact hx₂ i

/-- **Converse Banach-space polyhedral lifting**: if `X₁` and `X₂` are complementary submodules of
a real normed space `X` with `X₁` closed and `X₂` finite-dimensional, then any polyhedron
`P₂ = polyhedron f₂ b₂` in `X₂` lifts via the complementary projection onto `X₂` to a continuous
affine polyhedron `banachPolyhedron α b` satisfying `X₁ + ((↑) '' P₂) = banachPolyhedron α b`. -/
theorem banachPolyhedron_of_compl_decomposition {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (X₁ X₂ : Submodule ℝ X) (hcompl : IsCompl X₁ X₂)
    (hX₁ : IsClosed (X₁ : Set X)) [FiniteDimensional ℝ X₂]
    {m : ℕ} (f₂ : Fin m → X₂ →ₗ[ℝ] ℝ) (b₂ : Fin m → ℝ) :
    ∃ (α : Fin m → StrongDual ℝ X) (b : Fin m → ℝ),
      (X₁ : Set X) + (((↑) : X₂ → X) '' polyhedron f₂ b₂) = banachPolyhedron α b := by
  have : IsClosed (X₁ : Set X) := hX₁
  let p₂ : X →ₗ[ℝ] X₂ := X₂.projectionOnto X₁ hcompl.symm
  let qEquiv : (X ⧸ X₁) ≃ₗ[ℝ] X₂ := X₁.quotientEquivOfIsCompl X₂ hcompl
  have hquot_fd : FiniteDimensional ℝ (X ⧸ X₁) :=
    LinearEquiv.finiteDimensional qEquiv.symm
  have hp₂_factor : p₂ = qEquiv.toLinearMap.comp X₁.mkQ := by
    ext x
    have hsup : x ∈ X₁ ⊔ X₂ := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hsup
    have hmk : X₁.mkQ (x₁ + x₂) = Submodule.Quotient.mk ((⟨x₂, hx₂⟩ : X₂) : X) := by
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X₁).mpr hx₁, zero_add]
      rfl
    have hp_val : p₂ (x₁ + x₂) = ⟨x₂, hx₂⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_right hcompl.symm hx₁, zero_add]
      exact Submodule.projectionOnto_apply_left hcompl.symm ⟨x₂, hx₂⟩
    simp only [LinearMap.comp_apply, hmk, hp_val, qEquiv]
    exact congrArg Subtype.val
      (Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl ⟨x₂, hx₂⟩).symm
  have hp₂_cont : Continuous p₂ := by
    rw [hp₂_factor]
    exact qEquiv.toLinearMap.continuous_of_finiteDimensional.comp X₁.continuous_mkQ
  let α : Fin m → StrongDual ℝ X := fun k ↦
    ⟨(f₂ k).comp p₂, (f₂ k).continuous_of_finiteDimensional.comp hp₂_cont⟩
  refine ⟨α, b₂, ?_⟩
  ext x
  constructor
  · rintro ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ k
    change f₂ k (p₂ (x₁ + (x₂ : X))) ≤ b₂ k
    rw [map_add, Submodule.projectionOnto_apply_of_mem_right hcompl.symm hx₁,
      Submodule.projectionOnto_apply_left hcompl.symm x₂, zero_add]
    exact hx₂ k
  · intro hx
    let x₂ : X₂ := p₂ x
    let x₁ : X := x - (x₂ : X)
    have hx₁ : x₁ ∈ X₁ := by
      rw [← Submodule.ker_projectionOnto hcompl.symm, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (Submodule.projectionOnto_apply_left hcompl.symm x₂).symm
    have hx₂ : x₂ ∈ polyhedron f₂ b₂ := fun k ↦ hx k
    refine ⟨x₁, hx₁, (x₂ : X), ⟨x₂, hx₂, rfl⟩, ?_⟩
    simp [x₁]

end BanachDecomposition

/-! ### 4. Hilbert-space orthogonal decomposition and pointedness -/

section HilbertDecomposition

/-- **Hilbert-space polyhedral decomposition**: in a real inner product (in particular, Hilbert)
space `X`, any inner-product polyhedron `hilbertPolyhedron α b` decomposes orthogonally as
`Vᗮ + conv(y) + cone(z)`, where `V = Submodule.span ℝ (Set.range α)` and `y`, `z` are finite
families in `V`. -/
theorem hilbertPolyhedron_decomposition {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {n : ℕ} (α : Fin n → X) (b : Fin n → ℝ) :
    let V : Submodule ℝ X := Submodule.span ℝ (Set.range α)
    ∃ (p q : ℕ) (y : Fin p → V) (z : Fin q → V),
      hilbertPolyhedron α b =
        (Vᗮ : Set X) + convexHull ℝ (Set.range (fun i ↦ (y i : X))) +
          (PointedCone.hull ℝ (Set.range (fun j ↦ (z j : X))) : Set X) := by
  intro V
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range α)
  have hcompl : IsCompl Vᗮ V := V.isCompl_orthogonal.symm
  let fV : Fin n → V →ₗ[ℝ] ℝ := fun i ↦ (innerSL ℝ (α i)).toLinearMap.comp V.subtype
  obtain ⟨p, q, y, z, hmw⟩ := minkowskiWeyl_polyhedron fV b
  refine ⟨p, q, y, z, ?_⟩
  rw [add_assoc, ← image_subtype_convexHull_range V y,
    ← image_subtype_pointedCone_hull_range V z, ← image_subtype_add V, ← hmw]
  ext x
  constructor
  · intro hx
    have hsup : x ∈ Vᗮ ⊔ V := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hsup
    refine ⟨u, hu, v, ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩, rfl⟩
    have hαi : α i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have horth : ⟪α i, u⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hαi hu
    have hxi := hx i
    change ⟪α i, u + v⟫_ℝ ≤ b i at hxi
    rw [inner_add_right, horth, zero_add] at hxi
    exact hxi
  · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ i
    have hαi : α i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have horth : ⟪α i, u⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hαi hu
    change ⟪α i, u + (v : X)⟫_ℝ ≤ b i
    rw [inner_add_right, horth, zero_add]
    exact hv i

/-- **Converse Hilbert-space polyhedral reconstruction**: for any finite-dimensional submodule `V`
of a real inner product (in particular, Hilbert) space `X` and finite families `y`, `z` in `V`,
the orthogonal sum `Vᗮ + conv(y) + cone(z)` is an inner-product polyhedron
`hilbertPolyhedron (fun k ↦ (α' k : X)) b'` with normals `α' k ∈ V`. -/
theorem hilbertPolyhedron_of_orthogonal_decomposition {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (V : Submodule ℝ X) [FiniteDimensional ℝ V]
    {p q : ℕ} (y : Fin p → V) (z : Fin q → V) :
    ∃ (m : ℕ) (α' : Fin m → V) (b' : Fin m → ℝ),
      (Vᗮ : Set X) + convexHull ℝ (Set.range (fun i ↦ (y i : X))) +
          (PointedCone.hull ℝ (Set.range (fun j ↦ (z j : X))) : Set X) =
        hilbertPolyhedron (fun k ↦ (α' k : X)) b' := by
  obtain ⟨m, f', b', hmw⟩ := exists_polyhedron_eq_convexHull_add_cone y z
  let α' : Fin m → V := fun k ↦
    (InnerProductSpace.toDual ℝ V).symm (f' k).toContinuousLinearMap
  have hα'_inner : ∀ k (v : V), ⟪α' k, v⟫_ℝ = f' k v := by
    intro k v
    simp [α', InnerProductSpace.toDual_symm_apply]
  have hcompl : IsCompl Vᗮ V := V.isCompl_orthogonal.symm
  refine ⟨m, α', b', ?_⟩
  rw [add_assoc, ← image_subtype_convexHull_range V y,
    ← image_subtype_pointedCone_hull_range V z, ← image_subtype_add V, hmw]
  ext x
  constructor
  · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ k
    have horth : ⟪(α' k : X), u⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal (α' k).property hu
    change ⟪(α' k : X), u + (v : X)⟫_ℝ ≤ b' k
    rw [inner_add_right, horth, zero_add]
    change ⟪α' k, v⟫_ℝ ≤ b' k
    rw [hα'_inner]
    exact hv k
  · intro hx
    have hsup : x ∈ Vᗮ ⊔ V := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hsup
    refine ⟨u, hu, v, ⟨⟨v, hv⟩, fun k ↦ ?_, rfl⟩, rfl⟩
    have horth : ⟪(α' k : X), u⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal (α' k).property hu
    have hxk := hx k
    change ⟪(α' k : X), u + v⟫_ℝ ≤ b' k at hxk
    rw [inner_add_right, horth, zero_add] at hxk
    change f' k ⟨v, hv⟩ ≤ b' k
    rw [← hα'_inner]
    exact hxk

/-- **Trivial lineality on the normal span**: restricting the normal functionals `α` to
`V = Submodule.span ℝ (Set.range α)` yields a reduced polyhedron with trivial lineality space
`⊥`. -/
theorem linealitySpace_reducedHilbertPolyhedron_eq_bot {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {n : ℕ} (α : Fin n → X) :
    let V : Submodule ℝ X := Submodule.span ℝ (Set.range α)
    polyhedronLineality (fun i ↦ (innerSL ℝ (α i)).toLinearMap.comp V.subtype) = ⊥ := by
  intro V
  rw [eq_bot_iff]
  intro d hd
  rw [Submodule.mem_bot]
  have hd_orth : (d : X) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨i, rfl⟩
      exact (mem_polyhedronLineality_iff.mp hd) i
    | zero => simp
    | add u v _ _ ihu ihv => rw [inner_add_left, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [inner_smul_left, ihu, mul_zero]
  have hd_bot : (d : X) ∈ V ⊓ Vᗮ := ⟨d.property, hd_orth⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hd_bot
  exact Subtype.ext hd_bot

/-- **Line-freeness of the reduced Hilbert polyhedron**: on `V = Submodule.span ℝ (Set.range α)`,
the reduced polyhedron `hilbertSubspacePolyhedron V α b` contains no affine line
`{x₀ + t • d | t : ℝ}` with `d ≠ 0`. -/
theorem no_line_in_reducedHilbertPolyhedron {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {n : ℕ} (α : Fin n → X) (b : Fin n → ℝ)
    (x₀ d : Submodule.span ℝ (Set.range α)) (hd : d ≠ 0) :
    ¬ ∀ t : ℝ, x₀ + t • d ∈ hilbertSubspacePolyhedron (Submodule.span ℝ (Set.range α)) α b := by
  intro hline
  have hd_mem : d ∈ polyhedronLineality
      (fun i ↦ (innerSL ℝ (α i)).toLinearMap.comp
        (Submodule.span ℝ (Set.range α)).subtype) := by
    rw [mem_polyhedronLineality_iff]
    intro i
    change ⟪α i, (d : X)⟫_ℝ = 0
    have hbound : ∀ t : ℝ, ⟪α i, (x₀ : X)⟫_ℝ + t * ⟪α i, (d : X)⟫_ℝ ≤ b i := by
      intro t
      have ht := hline t i
      simpa [inner_add_right, inner_smul_right] using ht
    by_contra hne
    let t₀ : ℝ := (b i - ⟪α i, (x₀ : X)⟫_ℝ + 1) / ⟪α i, (d : X)⟫_ℝ
    have hval : t₀ * ⟪α i, (d : X)⟫_ℝ = b i - ⟪α i, (x₀ : X)⟫_ℝ + 1 :=
      div_mul_cancel₀ _ hne
    linarith [hbound t₀]
  rw [linealitySpace_reducedHilbertPolyhedron_eq_bot α, Submodule.mem_bot] at hd_mem
  exact hd hd_mem

end HilbertDecomposition

/-! ### 5. Biorthogonal lifting and decomposition in Hilbert-space inclusions -/

section BiorthogonalLifting

/-- **Biorthogonal lifting under small total distance**: if `αHat : Fin m → Y` is an orthonormal
family in a real inner product space `Y` and `S : Submodule ℝ Y` satisfies
`∑ i, Metric.infDist (αHat i) (S : Set Y) < 1`, then there exists `β : Fin m → S` biorthogonal to
`αHat` (`⟪αHat i, (β j : Y)⟫_ℝ = if i = j then 1 else 0`). -/
theorem exists_biorthogonal_of_sum_infDist_lt_one {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {m : ℕ} (S : Submodule ℝ Y) (αHat : Fin m → Y)
    (hortho : Orthonormal ℝ αHat)
    (hdist : ∑ i, Metric.infDist (αHat i) (S : Set Y) < 1) :
    ∃ β : Fin m → S, ∀ i j, ⟪αHat i, (β j : Y)⟫_ℝ = if i = j then 1 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hS_ne : (S : Set Y).Nonempty := ⟨0, S.zero_mem⟩
  let d : Fin m → ℝ := fun j ↦ Metric.infDist (αHat j) (S : Set Y)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let δ : ℝ := (1 - ∑ j, d j) / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hdist) (by linarith)
  let ε : Fin m → ℝ := fun j ↦ d j + δ
  have hε_sum : ∑ j, ε j < 1 := by
    have hsum : ∑ j : Fin m, ε j = ∑ j, d j + (m : ℝ) * δ := by
      simp [ε, Finset.sum_add_distrib]
    have hmul : (m : ℝ) * δ = (1 - ∑ j, d j) / 2 := by
      dsimp [δ]
      field_simp [hm_pos.ne']
    linarith
  have hex_γ : ∀ j : Fin m, ∃ γj : S, dist (αHat j) (γj : Y) < ε j := by
    intro j
    have hlt : Metric.infDist (αHat j) (S : Set Y) < ε j := lt_add_of_pos_right _ hδ_pos
    obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hS_ne).mp hlt
    exact ⟨⟨y, hyS⟩, hydist⟩
  choose γ hγ using hex_γ
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ⟪αHat i, (γ j : Y)⟫_ℝ
  have hA_err : ∀ i j : Fin m, |A i j - (if i = j then 1 else 0)| ≤ ε j := by
    intro i j
    have hortho_ij : ⟪αHat i, αHat j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp hortho i j
    have hsub : A i j - (if i = j then 1 else 0) = ⟪αHat i, (γ j : Y) - αHat j⟫_ℝ := by
      simp [A, ← hortho_ij, inner_sub_right]
    rw [hsub]
    calc |⟪αHat i, (γ j : Y) - αHat j⟫_ℝ|
        ≤ ‖αHat i‖ * ‖(γ j : Y) - αHat j‖ := abs_real_inner_le_norm _ _
      _ = 1 * dist (αHat j) (γ j : Y) := by
          rw [hortho.1 i, dist_comm, dist_eq_norm]
      _ ≤ ε j := by linarith [hγ j]
  have hA_inj : ∀ v : Fin m → ℝ, A.mulVec v = 0 → v = 0 := by
    intro v hv
    by_contra hv_ne
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
    have hi₀_pos : 0 < |v i₀| := by
      rw [abs_pos]
      intro h0
      apply hv_ne
      ext j
      have hj := hi₀_max j (Finset.mem_univ j)
      rw [h0, abs_zero] at hj
      exact abs_nonpos_iff.mp hj
    have hv_eq : v i₀ = ∑ j, ((if i₀ = j then 1 else 0) - A i₀ j) * v j := by
      have hrow := congrFun hv i₀
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
      have h1 : ∑ j : Fin m, (if i₀ = j then (1 : ℝ) else 0) * v j = v i₀ := by simp
      calc v i₀ = (∑ j, (if i₀ = j then (1 : ℝ) else 0) * v j) - ∑ j, A i₀ j * v j := by
            rw [h1, hrow, sub_zero]
        _ = ∑ j, ((if i₀ = j then 1 else 0) - A i₀ j) * v j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hle : |v i₀| ≤ (∑ j, ε j) * |v i₀| := by
      calc |v i₀|
          = |∑ j, ((if i₀ = j then 1 else 0) - A i₀ j) * v j| := congrArg abs hv_eq
        _ ≤ ∑ j, |((if i₀ = j then 1 else 0) - A i₀ j) * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |A i₀ j - (if i₀ = j then 1 else 0)| * |v j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ j, ε j * |v i₀| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul (hA_err i₀ j) (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hA_err i₀ j))
        _ = (∑ j, ε j) * |v i₀| := by rw [Finset.sum_mul]
    linarith [mul_lt_mul_of_pos_right hε_sum hi₀_pos]
  have hA_det : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hA_inj v hv_mul)
  let B : Matrix (Fin m) (Fin m) ℝ := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA_det
  refine ⟨fun j ↦ ∑ k : Fin m, B k j • γ k, fun i j ↦ ?_⟩
  have hinner : ⟪αHat i, ((∑ k : Fin m, B k j • γ k : S) : Y)⟫_ℝ = (A * B) i j := by
    rw [Submodule.coe_sum, inner_sum]
    simp only [SetLike.val_smul, inner_smul_right, Matrix.mul_apply, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hinner, hAB, Matrix.one_apply]

/-- **Closure-projection invariance for subspace polyhedra**: in a real Hilbert space `Y`,
replacing the ambient normal vectors `α i` by their orthogonal projections onto
`S.topologicalClosure` leaves `hilbertSubspacePolyhedron S α b` unchanged, while `S` embeds
densely into `S.topologicalClosure`. -/
theorem hilbertSubspacePolyhedron_eq_topologicalClosure_proj {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : Submodule ℝ Y) {n : ℕ}
    (α : Fin n → Y) (b : Fin n → ℝ) :
    hilbertSubspacePolyhedron S
        (fun i ↦ (Submodule.orthogonalProjectionOnto S.topologicalClosure (α i) : Y)) b =
      hilbertSubspacePolyhedron S α b ∧
      DenseRange (Submodule.inclusion S.le_topologicalClosure) := by
  refine ⟨?_, ?_⟩
  · ext u
    simp only [mem_hilbertSubspacePolyhedron_iff]
    refine forall_congr' fun i ↦ ?_
    have horth : ⟪α i - S.topologicalClosure.starProjection (α i), (u : Y)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := S.topologicalClosure)
        (α i) (u : Y) (S.le_topologicalClosure u.property)
    have hproj : ⟪(Submodule.orthogonalProjectionOnto S.topologicalClosure (α i) : Y), (u : Y)⟫_ℝ =
        ⟪α i, (u : Y)⟫_ℝ := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      linarith [inner_sub_left (𝕜 := ℝ) (α i) (S.topologicalClosure.starProjection (α i)) (u : Y)]
    rw [hproj]
  · rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro w
    have hw : (w : Y) ∈ closure (S : Set Y) := by
      rw [← Submodule.topologicalClosure_coe]
      exact w.property
    rw [Metric.mem_closure_iff] at hw ⊢
    intro ε hε
    obtain ⟨y, hyS, hydist⟩ := hw ε hε
    exact ⟨(⟨y, S.le_topologicalClosure hyS⟩ : S.topologicalClosure), ⟨⟨y, hyS⟩, rfl⟩, hydist⟩

/-- **Biorthogonal decomposition of a Hilbert subspace polyhedron**: given an orthonormal family
`αHat : Fin m → Y` spanning `Submodule.span ℝ (Set.range α)` and a biorthogonal family
`β : Fin m → S` (`⟪αHat i, (β j : Y)⟫_ℝ = if i = j then 1 else 0`), setting
`V₁ := {u - ∑ i, ⟪αHat i, (u : Y)⟫_ℝ • β i | u : S}` and `Xβ := Submodule.span ℝ (Set.range β)`,
the subspace polyhedron decomposes as
`hilbertSubspacePolyhedron S α b = V₁ + (hilbertSubspacePolyhedron S α b ∩ (Xβ : Set S))`,
and the second summand equals `conv(y) + cone(z)` for finite families `y`, `z` in `Xβ`. -/
theorem hilbertSubspacePolyhedron_biorthogonal_decomposition {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (S : Submodule ℝ Y) {n m : ℕ} (α : Fin n → Y) (b : Fin n → ℝ)
    (αHat : Fin m → Y)
    (hspan : Submodule.span ℝ (Set.range α) = Submodule.span ℝ (Set.range αHat))
    (β : Fin m → S) (hbiorth : ∀ i j, ⟪αHat i, (β j : Y)⟫_ℝ = if i = j then 1 else 0) :
    let V₁ : Set S := {w | ∃ u : S, u - ∑ i, ⟪αHat i, (u : Y)⟫_ℝ • β i = w}
    let Xβ : Submodule ℝ S := Submodule.span ℝ (Set.range β)
    hilbertSubspacePolyhedron S α b =
      V₁ + (hilbertSubspacePolyhedron S α b ∩ (Xβ : Set S)) ∧
      ∃ (p q : ℕ) (y : Fin p → Xβ) (z : Fin q → Xβ),
        hilbertSubspacePolyhedron S α b ∩ (Xβ : Set S) =
          convexHull ℝ (Set.range (fun i ↦ (y i : S))) +
            (PointedCone.hull ℝ (Set.range (fun j ↦ (z j : S))) : Set S) := by
  intro V₁ Xβ
  let proj : S → S := fun u ↦ ∑ i, ⟪αHat i, (u : Y)⟫_ℝ • β i
  let nullPart : S → S := fun u ↦ u - proj u
  have hproj_mem : ∀ u : S, proj u ∈ Xβ := by
    intro u
    exact Submodule.sum_mem Xβ fun i _ ↦ Submodule.smul_mem Xβ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hnull_ortho_hat : ∀ (u : S) (i : Fin m), ⟪αHat i, (nullPart u : Y)⟫_ℝ = 0 := by
    intro u i
    have hproj_inner : ⟪αHat i, (proj u : Y)⟫_ℝ = ⟪αHat i, (u : Y)⟫_ℝ := by
      dsimp only [proj]
      rw [Submodule.coe_sum, inner_sum]
      simp only [SetLike.val_smul, inner_smul_right, hbiorth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [nullPart, AddSubgroupClass.coe_sub, inner_sub_right, hproj_inner, sub_self]
  have hnull_ortho_α : ∀ (u : S) (k : Fin n), ⟪α k, (nullPart u : Y)⟫_ℝ = 0 := by
    intro u k
    have hspan_mem : ∀ y ∈ Submodule.span ℝ (Set.range αHat), ⟪y, (nullPart u : Y)⟫_ℝ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        exact hnull_ortho_hat u i
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul c x₁ _ ih₁ => rw [inner_smul_left, ih₁, mul_zero]
    apply hspan_mem
    rw [← hspan]
    exact Submodule.subset_span ⟨k, rfl⟩
  refine ⟨?_, ?_⟩
  · ext u
    constructor
    · intro hu
      refine ⟨nullPart u, ⟨u, rfl⟩, proj u, ⟨fun k ↦ ?_, hproj_mem u⟩, sub_add_cancel u (proj u)⟩
      have heq : ⟪α k, (u : Y)⟫_ℝ = ⟪α k, (nullPart u : Y)⟫_ℝ + ⟪α k, (proj u : Y)⟫_ℝ := by
        rw [← inner_add_right]
        congr 1
        simp [nullPart]
      rw [hnull_ortho_α u k, zero_add] at heq
      rw [← heq]
      exact hu k
    · rintro ⟨w, ⟨u₀, rfl⟩, v, ⟨hv, -⟩, rfl⟩ k
      change ⟪α k, (nullPart u₀ + v : S)⟫_ℝ ≤ b k
      rw [AddSubmonoid.coe_add, inner_add_right, hnull_ortho_α u₀ k, zero_add]
      exact hv k
  · have : FiniteDimensional ℝ Xβ := FiniteDimensional.span_of_finite ℝ (Set.finite_range β)
    let fβ : Fin n → Xβ →ₗ[ℝ] ℝ := fun k ↦
      (innerSL ℝ (α k)).toLinearMap.comp (S.subtype.comp Xβ.subtype)
    obtain ⟨p, q, y, z, hmw⟩ := minkowskiWeyl_polyhedron fβ b
    refine ⟨p, q, y, z, ?_⟩
    rw [← image_subtype_convexHull_range Xβ y, ← image_subtype_pointedCone_hull_range Xβ z,
      ← image_subtype_add Xβ, ← hmw]
    ext u
    simp only [Set.mem_inter_iff, mem_hilbertSubspacePolyhedron_iff, SetLike.mem_coe,
      Set.mem_image, mem_polyhedron_iff]
    constructor
    · rintro ⟨hu, huX⟩
      exact ⟨⟨u, huX⟩, hu, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property⟩

end BiorthogonalLifting

/-! ### 6. Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma single_one_ofLp (i j : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp j =
      if i = j then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j = if i = j then 1 else 0
  simp [Pi.single_apply, eq_comm]

private lemma inner_single_one_left (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- **Planar non-empty strip witness**: on `EuclideanSpace ℝ (Fin 2)`, the polyhedron
`{x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1}` has normal span `V = ℝ · e₀`, nontrivial 1-dimensional
lineality `Vᗮ = ℝ · e₁`, and decomposes explicitly as `Vᗮ + conv({0, e₀}) + {0}`. -/
theorem hilbertPolyhedron_strip_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
    let b : Fin 2 → ℝ := ![1, 0]
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range α)
    (hilbertPolyhedron α b).Nonempty ∧
      hilbertPolyhedron α b =
        (Vᗮ : Set (EuclideanSpace ℝ (Fin 2))) +
          convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀}) +
          (PointedCone.hull ℝ (∅ : Set (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ α b V
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ hilbertPolyhedron α b ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 := by
    intro x
    rw [mem_hilbertPolyhedron_iff, Fin.forall_fin_two]
    simp only [α, b, e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_neg_left, inner_single_one_left]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, h0⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h1, by linarith⟩
  have hne : (hilbertPolyhedron α b).Nonempty :=
    ⟨0, (hmem_iff 0).mpr ⟨by simp, by norm_num⟩⟩
  have hV_mem : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ V ↔ x.ofLp 1 = 0 := by
    intro x
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> simp [α, e₀]
      | zero => simp
      | add u v _ _ ihu ihv => simp [ihu, ihv]
      | smul c u _ ihu => simp [ihu]
    · intro hx1
      have hx_eq : x = x.ofLp 0 • e₀ := by
        ext j
        fin_cases j
        · simp [e₀]
        · simp [e₀, hx1]
      have hb0 : e₀ ∈ V := Submodule.subset_span ⟨0, by simp [α]⟩
      rw [hx_eq]
      exact V.smul_mem (x.ofLp 0) hb0
  have hV_orth : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ Vᗮ ↔ u.ofLp 0 = 0 := by
    intro u
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hu
      have h0 := hu e₀ ((hV_mem e₀).mpr (by simp [e₀]))
      simpa [e₀, inner_single_one_left] using h0
    · intro hu0 v hv
      have hv1 := (hV_mem v).mp hv
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hu0, hv1]
  have hcone_empty : (PointedCone.hull ℝ (∅ : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    simp
  refine ⟨hne, ?_⟩
  rw [hcone_empty]
  ext x
  rw [hmem_iff]
  constructor
  · rintro ⟨hx0, hx1⟩
    let u : EuclideanSpace ℝ (Fin 2) := x.ofLp 1 • EuclideanSpace.single 1 1
    let v : EuclideanSpace ℝ (Fin 2) := x.ofLp 0 • e₀
    have hu : u ∈ Vᗮ := (hV_orth u).mpr (by simp [u])
    have hv : v ∈ convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀}) := by
      rw [convexHull_pair]
      refine ⟨1 - x.ofLp 0, x.ofLp 0, sub_nonneg.mpr hx1, hx0, sub_add_cancel 1 (x.ofLp 0), ?_⟩
      simp [v]
    refine ⟨u + v, ⟨u, hu, v, hv, rfl⟩, 0, Set.mem_singleton _, ?_⟩
    change u + v + 0 = x
    rw [add_zero]
    ext j
    fin_cases j <;> simp [u, v, e₀]
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, _, rfl, rfl⟩
    change 0 ≤ (u + v + 0).ofLp 0 ∧ (u + v + 0).ofLp 0 ≤ 1
    rw [add_zero]
    rw [convexHull_pair] at hv
    rcases hv with ⟨a, c, ha, hc, hac, rfl⟩
    have hu0 := (hV_orth u).mp hu
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, e₀, single_one_ofLp, ↓reduceIte, hu0, mul_zero,
      zero_add, mul_one]
    exact ⟨hc, by linarith⟩

/-- **Planar empty-polyhedron witness**: on `EuclideanSpace ℝ (Fin 2)`, the inconsistent system
`x.ofLp 0 ≤ 0` and `-x.ofLp 0 ≤ -1` yields `hilbertPolyhedron α b = ∅`, matching
`Vᗮ + conv(∅) + cone(∅) = ∅`. -/
theorem hilbertPolyhedron_empty_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
    let b : Fin 2 → ℝ := ![0, -1]
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range α)
    hilbertPolyhedron α b = ∅ ∧
      hilbertPolyhedron α b =
        (Vᗮ : Set (EuclideanSpace ℝ (Fin 2))) +
          convexHull ℝ (∅ : Set (EuclideanSpace ℝ (Fin 2))) +
          (PointedCone.hull ℝ (∅ : Set (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ α b V
  have hempty : hilbertPolyhedron α b = ∅ := by
    ext x
    rw [mem_hilbertPolyhedron_iff, Fin.forall_fin_two]
    simp only [α, b, e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_neg_left, inner_single_one_left, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0
    linarith
  refine ⟨hempty, ?_⟩
  rw [hempty]
  simp

/-- **Planar shifted-orthant witness**: on `EuclideanSpace ℝ (Fin 2)`, the pointed polyhedron
`{x | 1 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1}` has trivial orthogonal complement `Vᗮ = ⊥` and decomposes as
`{0} + conv({e₀}) + cone({e₀, e₁})`. -/
theorem hilbertPolyhedron_shiftedOrthant_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![-e₀, -e₁]
    let b : Fin 2 → ℝ := ![-1, 0]
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range α)
    hilbertPolyhedron α b =
      (Vᗮ : Set (EuclideanSpace ℝ (Fin 2))) +
        convexHull ℝ ({e₀}) +
        (PointedCone.hull ℝ ({e₀, e₁}) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro e₀ e₁ α b V
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ hilbertPolyhedron α b ↔ 1 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 := by
    intro x
    rw [mem_hilbertPolyhedron_iff, Fin.forall_fin_two]
    simp only [α, b, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_neg_left, inner_single_one_left]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have hb0 : e₀ ∈ V := by
      have h : -e₀ ∈ V := Submodule.subset_span ⟨0, by simp [α]⟩
      simpa using V.neg_mem h
    have hb1 : e₁ ∈ V := by
      have h : -e₁ ∈ V := Submodule.subset_span ⟨1, by simp [α]⟩
      simpa using V.neg_mem h
    rw [hx_eq]
    exact V.add_mem (V.smul_mem (x.ofLp 0) hb0) (V.smul_mem (x.ofLp 1) hb1)
  have hV_orth : (Vᗮ : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    rw [hV_top, Submodule.top_orthogonal_eq_bot, Submodule.bot_coe]
  rw [hV_orth, convexHull_singleton]
  ext x
  rw [hmem_iff]
  constructor
  · rintro ⟨hx0, hx1⟩
    let r : EuclideanSpace ℝ (Fin 2) := (x.ofLp 0 - 1) • e₀ + x.ofLp 1 • e₁
    have hr : r ∈ (PointedCone.hull ℝ ({e₀, e₁}) : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply Submodule.add_mem
      · exact PointedCone.smul_mem _ (sub_nonneg.mpr hx0)
          (PointedCone.subset_hull (Set.mem_insert _ _))
      · exact PointedCone.smul_mem _ hx1
          (PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine ⟨0 + e₀, ⟨0, Set.mem_singleton _, e₀, Set.mem_singleton _, rfl⟩, r, hr, ?_⟩
    change 0 + e₀ + r = x
    rw [zero_add]
    ext j
    fin_cases j <;> simp [r, e₀, e₁]
  · rintro ⟨_, ⟨_, rfl, _, rfl, rfl⟩, r, hr, rfl⟩
    change 1 ≤ (0 + e₀ + r).ofLp 0 ∧ 0 ≤ (0 + e₀ + r).ofLp 1
    rw [zero_add]
    change r ∈ Submodule.span (Nonneg ℝ) ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) at hr
    rw [Submodule.mem_span_pair] at hr
    rcases hr with ⟨a, c, rfl⟩
    have h0 : (e₀ + (a • e₀ + c • e₁)).ofLp 0 = 1 + (a : ℝ) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, e₀, e₁,
        single_one_ofLp, ↓reduceIte]
      change 1 + ((a : ℝ) * 1 + (c : ℝ) * 0) = 1 + (a : ℝ)
      ring
    have h1 : (e₀ + (a • e₀ + c • e₁)).ofLp 1 = (c : ℝ) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, e₀, e₁,
        single_one_ofLp, ↓reduceIte]
      change 0 + ((a : ℝ) * 0 + (c : ℝ) * 1) = (c : ℝ)
      ring
    rw [h0, h1]
    exact ⟨by linarith [a.val_nonneg], c.val_nonneg⟩

end PlanarWitnesses

end Optimization
