module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Persistent Hodge Laplacians, Persistent Hodge Decompositions, and Harmonic Isomorphisms

Finite-dimensional real Hilbert chain complexes, isometric chain homomorphisms, persistent Hodge
Laplacians, orthogonal persistent Hodge decompositions, kernel-homology isomorphisms, spectral
counts, orthonormal-basis matrices, persistent harmonic spaces, and a concrete nontrivial witness.

## Main declarations

- `AlgebraicTopology.FiniteHilbertComplex`, `FiniteHilbertComplex.PrevChain`,
  `FiniteHilbertComplex.outBoundary`, `FiniteHilbertComplex.Homology`,
  `FiniteHilbertComplex.bettiNumber`, `FiniteHilbertComplex.ofSubmoduleFamily`.
- `AlgebraicTopology.IsometricChainHom`, `IsometricChainHom.id`, `IsometricChainHom.comp`,
  `IsometricChainHom.ofSubmoduleLE`, `IsometricChainHom.homologyMap`,
  `IsometricChainHom.persistentHomology`, `IsometricChainHom.persistentBetti`.
- `AlgebraicTopology.persistentDomain`, `AlgebraicTopology.persistentBoundary`,
  `AlgebraicTopology.persistentLaplacian`, `AlgebraicTopology.sup_persistentHodge_subspaces_eq_top`,
  `AlgebraicTopology.existsUnique_persistentHodge_decomposition`,
  `AlgebraicTopology.kerPersistentLaplacianHomologyEquiv`,
  `AlgebraicTopology.finrank_ker_persistentLaplacian_eq_persistentBetti`.
- `AlgebraicTopology.zeroEigenvalueCount`, `AlgebraicTopology.zeroEigenvalueCount_eq_finrank_ker`,
  `AlgebraicTopology.zeroEigenvalueCount_persistentLaplacian_eq_persistentBetti`,
  `AlgebraicTopology.ascEigenvalue`, `AlgebraicTopology.monotone_ascEigenvalue`,
  `AlgebraicTopology.ascEigenvalue_zero_eq_zero_of_ker_ne_bot`,
  `AlgebraicTopology.zero_lt_ascEigenvalue_one_iff_finrank_ker_le_one`,
  `AlgebraicTopology.leftBoundaryMatrix`, `AlgebraicTopology.toMatrix_persistentLaplacian`,
  `AlgebraicTopology.isHermitian_persistentLaplacianMatrix`,
  `AlgebraicTopology.posSemidef_persistentLaplacianMatrix`,
  `AlgebraicTopology.card_zero_eigenvalues₀_persistentLaplacianMatrix_eq_persistentBetti`.
- `AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian`,
  `FiniteHilbertComplex.harmonicSubspace`, `FiniteHilbertComplex.harmonicProjection`,
  `FiniteHilbertComplex.harmonicHomologyEquiv`, `AlgebraicTopology.persistentHarmonicSpace`,
  `AlgebraicTopology.persistentHarmonicSpaceEquiv`.
- `AlgebraicTopology.witnessEdgeComplex`, `AlgebraicTopology.witnessTriangleComplex`,
  `AlgebraicTopology.witnessInclusion`, `AlgebraicTopology.persistentBetti_witnessInclusion_zero`,
  `AlgebraicTopology.zeroEigenvalueCount_witnessInclusion_zero`.

## References

* Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei, *Persistent hyperdigraph homology and persistent
  hyperdigraph Laplacians*, arXiv:2304.00345 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

universe u v w

namespace AlgebraicTopology

/-! ### 1. Finite-dimensional real Hilbert chain complexes and isometric chain maps -/

/-- A graded finite-dimensional real Hilbert chain complex `(C_•, d_•)` with bounded linear
boundary operators `d_n : C_{n + 1} →L[ℝ] C_n` satisfying `d_n ∘ d_{n + 1} = 0`. -/
structure FiniteHilbertComplex where
  /-- Graded chain space `C_n` in degree `n`. -/
  chain : ℕ → Type u
  /-- Normed additive commutative group structure on each `C_n`. -/
  [normedAddCommGroup : ∀ n, NormedAddCommGroup (chain n)]
  /-- Real inner product space structure on each `C_n`. -/
  [innerProductSpace : ∀ n, InnerProductSpace ℝ (chain n)]
  /-- Completeness of each `C_n`. -/
  [completeSpace : ∀ n, CompleteSpace (chain n)]
  /-- Finite-dimensionality of each `C_n`. -/
  [finiteDimensional : ∀ n, FiniteDimensional ℝ (chain n)]
  /-- Degree-lowering boundary operator `d_n : C_{n + 1} →L[ℝ] C_n`. -/
  d : ∀ n, chain (n + 1) →L[ℝ] chain n
  /-- Chain complex identity `d_n ∘ d_{n + 1} = 0`. -/
  d_comp : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] FiniteHilbertComplex.normedAddCommGroup
  FiniteHilbertComplex.innerProductSpace FiniteHilbertComplex.completeSpace
  FiniteHilbertComplex.finiteDimensional

namespace FiniteHilbertComplex

@[simp, grind =] theorem d_comp_apply (A : FiniteHilbertComplex.{u}) (n : ℕ)
    (x : A.chain (n + 2)) : A.d n (A.d (n + 1) x) = 0 := DFunLike.congr_fun (A.d_comp n) x

/-- Target Hilbert space `C_n^{\mathrm{prev}}` for the outgoing boundary in degree `n`. -/
@[reducible] def PrevChain (A : FiniteHilbertComplex.{u}) : ℕ → Type u
  | 0 => EuclideanSpace ℝ PEmpty.{u + 1} | n + 1 => A.chain n

instance instNormedAddCommGroupPrevChain (A : FiniteHilbertComplex.{u}) :
    ∀ n, NormedAddCommGroup (A.PrevChain n)
  | 0 => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ PEmpty.{u + 1}))
  | n + 1 => A.normedAddCommGroup n

instance instInnerProductSpacePrevChain (A : FiniteHilbertComplex.{u}) :
    ∀ n, InnerProductSpace ℝ (A.PrevChain n)
  | 0 => inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ PEmpty.{u + 1}))
  | n + 1 => A.innerProductSpace n

instance instCompleteSpacePrevChain (A : FiniteHilbertComplex.{u}) :
    ∀ n, CompleteSpace (A.PrevChain n)
  | 0 => inferInstanceAs (CompleteSpace (EuclideanSpace ℝ PEmpty.{u + 1}))
  | n + 1 => A.completeSpace n

instance instFiniteDimensionalPrevChain (A : FiniteHilbertComplex.{u}) :
    ∀ n, FiniteDimensional ℝ (A.PrevChain n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ PEmpty.{u + 1}))
  | n + 1 => A.finiteDimensional n

instance instSubsingletonPrevChainZero (A : FiniteHilbertComplex.{u}) :
    Subsingleton (A.PrevChain 0) :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℝ PEmpty.{u + 1}))

/-- Outgoing boundary operator `d_n^{\mathrm{out}} : C_n →L[ℝ] C_n^{\mathrm{prev}}`. -/
def outBoundary (A : FiniteHilbertComplex.{u}) : (n : ℕ) → A.chain n →L[ℝ] A.PrevChain n
  | 0 => 0 | n + 1 => A.d n

theorem outBoundary_def (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    A.outBoundary n = match n with | 0 => 0 | m + 1 => A.d m := rfl

@[simp, grind =] theorem outBoundary_zero (A : FiniteHilbertComplex.{u}) :
    A.outBoundary 0 = 0 := rfl

@[simp, grind =] theorem outBoundary_succ (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    A.outBoundary (n + 1) = A.d n := rfl

@[simp, grind =] theorem outBoundary_comp_d (A : FiniteHilbertComplex.{u}) :
    (n : ℕ) → (A.outBoundary n).comp (A.d n) = 0
  | 0 => ContinuousLinearMap.zero_comp _ | n + 1 => A.d_comp n

/-- Every `n`-boundary of `A` is an `n`-cycle. -/
theorem range_d_le_ker_outBoundary (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    LinearMap.range (A.d n).toLinearMap ≤ LinearMap.ker (A.outBoundary n).toLinearMap := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, A.outBoundary_comp_d n, zero_apply]

/-- Concrete `n`-th real homology `H_n(A) = \ker d_n^{\mathrm{out}} / \mathrm{im} d_n`. -/
abbrev Homology (A : FiniteHilbertComplex.{u}) (n : ℕ) : Type u :=
  LinearMap.ker (A.outBoundary n).toLinearMap ⧸
    (LinearMap.range (A.d n).toLinearMap).comap
      (LinearMap.ker (A.outBoundary n).toLinearMap).subtype

/-- The `n`-th Betti number `β_n(A) = \dim_ℝ H_n(A)`. -/
def bettiNumber (A : FiniteHilbertComplex.{u}) (n : ℕ) : ℕ := Module.finrank ℝ (A.Homology n)

theorem bettiNumber_def (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    A.bettiNumber n = Module.finrank ℝ (A.Homology n) := rfl

/-- Subcomplex induced by a family of submodules closed under the boundary operators `X.d`. -/
def ofSubmoduleFamily (X : FiniteHilbertComplex.{u}) (S : ∀ n, Submodule ℝ (X.chain n))
    (hS : ∀ n, ∀ x ∈ S (n + 1), X.d n x ∈ S n) : FiniteHilbertComplex.{u} where
  chain n := S n; normedAddCommGroup _ := inferInstance; innerProductSpace _ := inferInstance
  completeSpace n := (Submodule.isClosed_of_finiteDimensional (S n)).completeSpace_coe
  finiteDimensional _ := inferInstance; d n := (X.d n).restrict (hS n)
  d_comp n := by ext x; exact X.d_comp_apply n x.val

@[simp, grind =] theorem coe_ofSubmoduleFamily_d (X : FiniteHilbertComplex.{u})
    (S : ∀ n, Submodule ℝ (X.chain n)) (hS : ∀ n, ∀ x ∈ S (n + 1), X.d n x ∈ S n)
    (n : ℕ) (x : S (n + 1)) : (((X.ofSubmoduleFamily S hS).d n x : S n).val) = X.d n x.val := rfl

end FiniteHilbertComplex

/-- An isometric chain homomorphism `j : A → B` between finite-dimensional real Hilbert chain
complexes: a degreewise linear isometry intertwining the boundary operators. -/
@[ext]
structure IsometricChainHom (A : FiniteHilbertComplex.{u}) (B : FiniteHilbertComplex.{v}) where
  /-- Degreewise linear isometry `j_n : A_n →ₗᵢ[ℝ] B_n`. -/
  map : ∀ n, A.chain n →ₗᵢ[ℝ] B.chain n
  /-- Chain map commutativity `d_n^B ∘ j_{n + 1} = j_n ∘ d_n^A`. -/
  comm : ∀ n, (B.d n).comp (map (n + 1)).toContinuousLinearMap =
    (map n).toContinuousLinearMap.comp (A.d n)

namespace IsometricChainHom

section

variable {A : FiniteHilbertComplex.{u}} {B : FiniteHilbertComplex.{v}}

@[simp, grind =] theorem map_d (j : IsometricChainHom A B) (n : ℕ) (x : A.chain (n + 1)) :
    B.d n (j.map (n + 1) x) = j.map n (A.d n x) := DFunLike.congr_fun (j.comm n) x

/-- The identity isometric chain homomorphism on `A`. -/
def id (A : FiniteHilbertComplex.{u}) : IsometricChainHom A A where
  map _ := LinearIsometry.id; comm _ := rfl

@[simp, grind =] theorem id_map (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    (id A).map n = LinearIsometry.id := rfl

/-- Composition of two isometric chain homomorphisms. -/
def comp {C : FiniteHilbertComplex.{w}} (g : IsometricChainHom B C) (f : IsometricChainHom A B) :
    IsometricChainHom A C where
  map n := (g.map n).comp (f.map n); comm n := by ext x; simp

@[simp, grind =] theorem comp_map {C : FiniteHilbertComplex.{w}} (g : IsometricChainHom B C)
    (f : IsometricChainHom A B) (n : ℕ) : (g.comp f).map n = (g.map n).comp (f.map n) := rfl

/-- Canonical inclusion isometric chain homomorphism between nested submodule subcomplexes. -/
def ofSubmoduleLE {X : FiniteHilbertComplex.{u}} {S T : ∀ n, Submodule ℝ (X.chain n)}
    (hS : ∀ n, ∀ x ∈ S (n + 1), X.d n x ∈ S n) (hT : ∀ n, ∀ x ∈ T (n + 1), X.d n x ∈ T n)
    (hST : ∀ n, S n ≤ T n) :
    IsometricChainHom (X.ofSubmoduleFamily S hS) (X.ofSubmoduleFamily T hT) where
  map n := ⟨Submodule.inclusion (hST n), fun _ ↦ rfl⟩; comm _ := rfl

@[simp, grind =] theorem coe_ofSubmoduleLE_map {X : FiniteHilbertComplex.{u}}
    {S T : ∀ n, Submodule ℝ (X.chain n)} (hS : ∀ n, ∀ x ∈ S (n + 1), X.d n x ∈ S n)
    (hT : ∀ n, ∀ x ∈ T (n + 1), X.d n x ∈ T n) (hST : ∀ n, S n ≤ T n) (n : ℕ) (x : S n) :
    (((ofSubmoduleLE hS hT hST).map n x : T n).val) = x.val := rfl

/-- An isometric chain map carries `n`-cycles of `A` to `n`-cycles of `B`. -/
theorem map_mem_ker_outBoundary (j : IsometricChainHom A B) : (n : ℕ) → ∀ ⦃x : A.chain n⦄,
    x ∈ LinearMap.ker (A.outBoundary n).toLinearMap →
      j.map n x ∈ LinearMap.ker (B.outBoundary n).toLinearMap
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      FiniteHilbertComplex.outBoundary_succ] at hx ⊢
    rw [j.map_d n x, hx, map_zero]

/-- Induced linear map `H_n(j) : H_n(A) →ₗ[ℝ] H_n(B)` on concrete homology. -/
def homologyMap (j : IsometricChainHom A B) (n : ℕ) : A.Homology n →ₗ[ℝ] B.Homology n :=
  Submodule.mapQ
    ((LinearMap.range (A.d n).toLinearMap).comap
      (LinearMap.ker (A.outBoundary n).toLinearMap).subtype)
    ((LinearMap.range (B.d n).toLinearMap).comap
      (LinearMap.ker (B.outBoundary n).toLinearMap).subtype)
    ((j.map n).toLinearMap.restrict (fun _ hx ↦ j.map_mem_ker_outBoundary n hx))
    (fun _ hx ↦ by
      rw [Submodule.mem_comap] at hx ⊢; obtain ⟨u, hu⟩ := hx; change A.d n u = _ at hu
      refine ⟨j.map (n + 1) u, ?_⟩; change B.d n (j.map (n + 1) u) = j.map n _; rw [j.map_d, hu])

@[simp, grind =] theorem homologyMap_mk (j : IsometricChainHom A B) (n : ℕ)
    (x : LinearMap.ker (A.outBoundary n).toLinearMap) :
    j.homologyMap n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨j.map n x.val, j.map_mem_ker_outBoundary n x.property⟩ := rfl

@[simp, grind =] theorem homologyMap_id (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    (id A).homologyMap n = LinearMap.id := by ext ⟨x, hx⟩; rfl

@[simp, grind =] theorem homologyMap_comp {C : FiniteHilbertComplex.{w}}
    (g : IsometricChainHom B C) (f : IsometricChainHom A B) (n : ℕ) :
    (g.comp f).homologyMap n = (g.homologyMap n).comp (f.homologyMap n) := by ext ⟨x, hx⟩; rfl

/-- The `n`-th persistent homology submodule `H_n^{A, B} = \mathrm{im} H_n(j) ≤ H_n(B)`. -/
def persistentHomology (j : IsometricChainHom A B) (n : ℕ) : Submodule ℝ (B.Homology n) :=
  LinearMap.range (j.homologyMap n)

theorem persistentHomology_def (j : IsometricChainHom A B) (n : ℕ) :
    j.persistentHomology n = LinearMap.range (j.homologyMap n) := rfl

@[simp, grind =] theorem persistentHomology_id (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    (id A).persistentHomology n = ⊤ := by
  rw [persistentHomology_def, homologyMap_id, LinearMap.range_id]

/-- The `n`-th persistent Betti number `β_n^{A, B} = \dim_ℝ H_n^{A, B}`. -/
def persistentBetti (j : IsometricChainHom A B) (n : ℕ) : ℕ :=
  Module.finrank ℝ (j.persistentHomology n)

theorem persistentBetti_def (j : IsometricChainHom A B) (n : ℕ) :
    j.persistentBetti n = Module.finrank ℝ (j.persistentHomology n) := rfl

@[simp, grind =] theorem persistentBetti_id (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    (id A).persistentBetti n = A.bettiNumber n := by
  rw [persistentBetti_def, persistentHomology_id, finrank_top, FiniteHilbertComplex.bettiNumber_def]

end

end IsometricChainHom

/-! ### 2. Persistent Hodge Laplacian and persistent Hodge decomposition -/

section PersistentHodgeDecomposition
variable {A : FiniteHilbertComplex.{u}} {B : FiniteHilbertComplex.{v}}

/-- The persistent `(n + 1)`-chain domain `C_{n + 1}^{A, B} = (d_n^B)^{-1}(\mathrm{im} j_n)`. -/
def persistentDomain (j : IsometricChainHom A B) (n : ℕ) : Submodule ℝ (B.chain (n + 1)) :=
  (LinearMap.range (j.map n).toLinearMap).comap (B.d n).toLinearMap

theorem persistentDomain_def (j : IsometricChainHom A B) (n : ℕ) :
    persistentDomain j n = (LinearMap.range (j.map n).toLinearMap).comap (B.d n).toLinearMap := rfl

@[simp, grind =] theorem mem_persistentDomain_iff (j : IsometricChainHom A B) (n : ℕ)
    {x : B.chain (n + 1)} :
    x ∈ persistentDomain j n ↔ B.d n x ∈ LinearMap.range (j.map n).toLinearMap := Iff.rfl

instance instCompleteSpacePersistentDomain (j : IsometricChainHom A B) (n : ℕ) :
    CompleteSpace (persistentDomain j n) :=
  (Submodule.isClosed_of_finiteDimensional (persistentDomain j n)).completeSpace_coe

/-- The persistent boundary operator `d_{n + 1}^{A, B} = (j_n)^* ∘ d_n^B |_{C_{n + 1}^{A, B}}`.
-/
def persistentBoundary (j : IsometricChainHom A B) (n : ℕ) :
    persistentDomain j n →L[ℝ] A.chain n :=
  (j.map n).toContinuousLinearMap.adjoint.comp ((B.d n).comp (persistentDomain j n).subtypeL)

theorem persistentBoundary_def (j : IsometricChainHom A B) (n : ℕ) :
    persistentBoundary j n = (j.map n).toContinuousLinearMap.adjoint.comp
      ((B.d n).comp (persistentDomain j n).subtypeL) := rfl

@[simp, grind =] theorem map_persistentBoundary (j : IsometricChainHom A B) (n : ℕ)
    (x : persistentDomain j n) : j.map n (persistentBoundary j n x) = B.d n x.val := by
  obtain ⟨u, hu⟩ := x.property; change j.map n u = B.d n x.val at hu
  change j.map n ((j.map n).toContinuousLinearMap.adjoint (B.d n x.val)) = B.d n x.val
  rw [← hu]; exact congrArg (j.map n) (DFunLike.congr_fun (j.map n).adjoint_comp_self u)

/-- `y ∈ \mathrm{im} d_{n + 1}^{A, B}` iff `j_n y ∈ \mathrm{im} d_n^B`. -/
theorem mem_range_persistentBoundary_iff (j : IsometricChainHom A B) (n : ℕ) {y : A.chain n} :
    y ∈ LinearMap.range (persistentBoundary j n).toLinearMap ↔
      j.map n y ∈ LinearMap.range (B.d n).toLinearMap := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.val, (map_persistentBoundary j n x).symm⟩
  · rintro ⟨z, hz⟩; change B.d n z = j.map n y at hz
    have hz_mem : z ∈ persistentDomain j n := by rw [mem_persistentDomain_iff, hz]; exact ⟨y, rfl⟩
    refine ⟨⟨z, hz_mem⟩, (j.map n).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_persistentBoundary, hz]

@[simp, grind =] theorem outBoundary_comp_persistentBoundary (j : IsometricChainHom A B) :
    (n : ℕ) → (A.outBoundary n).comp (persistentBoundary j n) = 0
  | 0 => ContinuousLinearMap.zero_comp _
  | n + 1 => by
    ext x; apply (j.map n).injective
    rw [ContinuousLinearMap.comp_apply, FiniteHilbertComplex.outBoundary_succ, ← j.map_d n,
      map_persistentBoundary, B.d_comp_apply, zero_apply, map_zero]

/-- Every persistent `n`-boundary lies in `\ker d_n^{\mathrm{out}, A}`. -/
theorem range_persistentBoundary_le_ker_outBoundary (j : IsometricChainHom A B) (n : ℕ) :
    LinearMap.range (persistentBoundary j n).toLinearMap ≤
      LinearMap.ker (A.outBoundary n).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, outBoundary_comp_persistentBoundary j n, zero_apply]

/-- The `n`-th persistent Hodge Laplacian `Δ_n^{A, B}` on `A_n`, defined as
`(persistentBoundary j n).hodgeLaplacian (A.outBoundary n)`. -/
def persistentLaplacian (j : IsometricChainHom A B) (n : ℕ) : A.chain n →L[ℝ] A.chain n :=
  (persistentBoundary j n).hodgeLaplacian (A.outBoundary n)

section
variable (j : IsometricChainHom A B) (n : ℕ)
theorem persistentLaplacian_def :
    persistentLaplacian j n = (persistentBoundary j n).hodgeLaplacian (A.outBoundary n) := rfl

@[simp, grind =] theorem persistentLaplacian_zero : persistentLaplacian j 0 =
    persistentBoundary j 0 ∘L ContinuousLinearMap.adjoint (persistentBoundary j 0) := by
  rw [persistentLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def,
    FiniteHilbertComplex.outBoundary_zero, map_zero, ContinuousLinearMap.zero_comp, add_zero]

@[simp, grind =] theorem persistentLaplacian_succ :
    persistentLaplacian j (n + 1) =
      persistentBoundary j (n + 1) ∘L ContinuousLinearMap.adjoint (persistentBoundary j (n + 1)) +
        ContinuousLinearMap.adjoint (A.d n) ∘L A.d n := by
  rw [persistentLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def]; rfl

/-- The persistent Hodge Laplacian `Δ_n^{A, B}` is positive. -/
theorem isPositive_persistentLaplacian : (persistentLaplacian j n).IsPositive :=
  (persistentBoundary j n).isPositive_hodgeLaplacian (A.outBoundary n)

/-- The persistent Hodge Laplacian `Δ_n^{A, B}` is self-adjoint. -/
theorem isSelfAdjoint_persistentLaplacian : IsSelfAdjoint (persistentLaplacian j n) :=
  (persistentBoundary j n).isSelfAdjoint_hodgeLaplacian (A.outBoundary n)

/-- As a linear endomorphism, `Δ_n^{A, B}` is symmetric. -/
theorem isSymmetric_persistentLaplacian : (persistentLaplacian j n).toLinearMap.IsSymmetric :=
  (isSelfAdjoint_persistentLaplacian j n).isSymmetric

/-- Quadratic form of `Δ_n^{A, B}`. -/
theorem inner_persistentLaplacian_self (x : A.chain n) : ⟪persistentLaplacian j n x, x⟫_ℝ =
    ‖ContinuousLinearMap.adjoint (persistentBoundary j n) x‖ ^ 2 + ‖A.outBoundary n x‖ ^ 2 := by
  simpa [persistentLaplacian_def] using
    (persistentBoundary j n).inner_hodgeLaplacian_apply_self (A.outBoundary n) x

/-- Kernel equality `\ker Δ_n^{A, B} = \ker (d_{n + 1}^{A, B})^* ⊓ \ker d_n^{\mathrm{out}, A}`. -/
theorem ker_persistentLaplacian : LinearMap.ker (persistentLaplacian j n).toLinearMap =
    LinearMap.ker (ContinuousLinearMap.adjoint (persistentBoundary j n)).toLinearMap ⊓
      LinearMap.ker (A.outBoundary n).toLinearMap :=
  (persistentBoundary j n).ker_hodgeLaplacian (A.outBoundary n)

/-- Kernel equality
`\ker Δ_n^{A, B} = (\mathrm{im} d_{n + 1}^{A, B})ᗮ ⊓ \ker d_n^{\mathrm{out}, A}`. -/
theorem ker_persistentLaplacian_eq_orthogonal_inf_ker :
    LinearMap.ker (persistentLaplacian j n).toLinearMap =
      (LinearMap.range (persistentBoundary j n).toLinearMap)ᗮ ⊓
        LinearMap.ker (A.outBoundary n).toLinearMap := by
  rw [ker_persistentLaplacian, ← ContinuousLinearMap.orthogonal_range]

private theorem orthogonal_ker_outBoundary (A : FiniteHilbertComplex.{u}) (n : ℕ) :
    (LinearMap.ker (A.outBoundary n).toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap := by
  rw [ContinuousLinearMap.orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- Persistent boundaries are orthogonal to `\ker Δ_n^{A, B}`. -/
theorem isOrtho_range_persistentBoundary_ker_persistentLaplacian :
    LinearMap.range (persistentBoundary j n).toLinearMap ⟂
      LinearMap.ker (persistentLaplacian j n).toLinearMap := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    ker_persistentLaplacian_eq_orthogonal_inf_ker]; exact inf_le_left

/-- `\ker Δ_n^{A, B}` is orthogonal to coboundaries `\mathrm{im} (d_n^{\mathrm{out}, A})^*`. -/
theorem isOrtho_ker_persistentLaplacian_range_adjoint_outBoundary :
    LinearMap.ker (persistentLaplacian j n).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_outBoundary A n, Submodule.orthogonal_orthogonal,
    ker_persistentLaplacian_eq_orthogonal_inf_ker]; exact inf_le_right

/-- Persistent boundaries are orthogonal to coboundaries `\mathrm{im} (d_n^{\mathrm{out}, A})^*`. -/
theorem isOrtho_range_persistentBoundary_range_adjoint_outBoundary :
    LinearMap.range (persistentBoundary j n).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_outBoundary A n, Submodule.orthogonal_orthogonal]
  exact range_persistentBoundary_le_ker_outBoundary j n

/-- Persistent boundaries and `\ker Δ_n^{A, B}` intersect trivially. -/
theorem disjoint_range_persistentBoundary_ker_persistentLaplacian :
    Disjoint (LinearMap.range (persistentBoundary j n).toLinearMap)
      (LinearMap.ker (persistentLaplacian j n).toLinearMap) :=
  (isOrtho_range_persistentBoundary_ker_persistentLaplacian j n).disjoint

/-- Cycle splitting `\ker d_n^{\mathrm{out}, A} = \mathrm{im} d_{n + 1}^{A, B} ⊔ \ker Δ_n^{A, B}`.
-/
theorem ker_outBoundary_eq_sup_persistent : LinearMap.ker (A.outBoundary n).toLinearMap =
    LinearMap.range (persistentBoundary j n).toLinearMap ⊔
      LinearMap.ker (persistentLaplacian j n).toLinearMap := by
  rw [ker_persistentLaplacian_eq_orthogonal_inf_ker]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_persistentBoundary_le_ker_outBoundary j n)).symm

/-- Every chain in `\ker Δ_n^{A, B}` is an `n`-cycle of `A`. -/
theorem ker_persistentLaplacian_le_ker_outBoundary :
    LinearMap.ker (persistentLaplacian j n).toLinearMap ≤
      LinearMap.ker (A.outBoundary n).toLinearMap := by
  rw [ker_persistentLaplacian_eq_orthogonal_inf_ker]; exact inf_le_right

/-- Three-way orthogonal persistent Hodge span:
`\mathrm{im} d_{n + 1}^{A, B} ⊔ \ker Δ_n^{A, B} ⊔ \mathrm{im} (d_n^{\mathrm{out}, A})^* = ⊤`. -/
theorem sup_persistentHodge_subspaces_eq_top :
    LinearMap.range (persistentBoundary j n).toLinearMap ⊔
        LinearMap.ker (persistentLaplacian j n).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap = ⊤ := by
  rw [← ker_outBoundary_eq_sup_persistent j n, ← orthogonal_ker_outBoundary A n]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Unique three-way orthogonal persistent Hodge decomposition of every `x ∈ A_n`. -/
theorem existsUnique_persistentHodge_decomposition (x : A.chain n) :
    ∃! bjc : LinearMap.range (persistentBoundary j n).toLinearMap ×
        LinearMap.ker (persistentLaplacian j n).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap,
      x = (bjc.1 : A.chain n) + (bjc.2.1 : A.chain n) + (bjc.2.2 : A.chain n) := by
  have hUV : (LinearMap.range (persistentBoundary j n).toLinearMap ⊔
        LinearMap.ker (persistentLaplacian j n).toLinearMap) ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary n)).toLinearMap :=
    Submodule.isOrtho_sup_left.mpr ⟨isOrtho_range_persistentBoundary_range_adjoint_outBoundary j n,
      isOrtho_ker_persistentLaplacian_range_adjoint_outBoundary j n⟩
  obtain ⟨uh, huh, c, hc, hx_eq⟩ := Submodule.mem_sup.mp
    ((sup_persistentHodge_subspaces_eq_top j n) ▸ Submodule.mem_top (x := x))
  obtain ⟨b, hb, h, hh, huh_eq⟩ := Submodule.mem_sup.mp huh
  refine ⟨(⟨b, hb⟩, ⟨h, hh⟩, ⟨c, hc⟩), by dsimp only; rw [huh_eq, hx_eq], ?_⟩
  rintro ⟨⟨b', hb'⟩, ⟨h', hh'⟩, ⟨c', hc'⟩⟩ hsum'; dsimp only at hsum'
  have heq1 : (b + h) + c = (b' + h') + c' := by rw [huh_eq, hx_eq, hsum']
  have hsub_UV : (b + h) - (b' + h') = c' - c :=
    eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, heq1]; abel)
  have hzero_UV : (b + h) - (b' + h') = 0 := (Submodule.mem_bot ℝ).mp (hUV.disjoint.le_bot
    ⟨Submodule.sub_mem _ (Submodule.add_mem_sup hb hh) (Submodule.add_mem_sup hb' hh'),
      hsub_UV ▸ Submodule.sub_mem _ hc' hc⟩)
  have hsub_UH : b - b' = h' - h := eq_sub_of_add_eq (by
    have hbh' : b + h = b' + h' := sub_eq_zero.mp hzero_UV
    rw [sub_add_eq_add_sub, hbh']; abel)
  have hzero_UH : b - b' = 0 := (Submodule.mem_bot ℝ).mp
    ((isOrtho_range_persistentBoundary_ker_persistentLaplacian j n).disjoint.le_bot
      ⟨Submodule.sub_mem _ hb hb', hsub_UH ▸ Submodule.sub_mem _ hh' hh⟩)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero_UH).symm) (Prod.ext
    (Subtype.ext (sub_eq_zero.mp (hsub_UH.symm.trans hzero_UH)))
    (Subtype.ext (sub_eq_zero.mp (hsub_UV.symm.trans hzero_UV))))

/-- `H_n(j)` identifies cycle classes differing by a persistent boundary in
`\mathrm{im} d_{n + 1}^{A, B}`. -/
theorem homologyMap_mk_eq_of_add_mem_range_persistentBoundary
    {z h : LinearMap.ker (A.outBoundary n).toLinearMap} {b : A.chain n}
    (hb : b ∈ LinearMap.range (persistentBoundary j n).toLinearMap) (hbh : b + h.val = z.val) :
    j.homologyMap n (Submodule.Quotient.mk h) = j.homologyMap n (Submodule.Quotient.mk z) := by
  have hq : (Submodule.Quotient.mk z : A.Homology n) = Submodule.Quotient.mk
      ⟨b, range_persistentBoundary_le_ker_outBoundary j n hb⟩ + Submodule.Quotient.mk h := by
    rw [← Submodule.Quotient.mk_add]; exact congrArg Submodule.Quotient.mk (Subtype.ext hbh.symm)
  have hb0 : j.homologyMap n (Submodule.Quotient.mk
      ⟨b, range_persistentBoundary_le_ker_outBoundary j n hb⟩) = 0 := by
    rw [IsometricChainHom.homologyMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, ← mem_range_persistentBoundary_iff j n]; exact hb
  rw [hq, map_add, hb0, zero_add]

/-- Canonical linear isomorphism `\ker Δ_n^{A, B} ≃ₗ[ℝ] H_n^{A, B}`. -/
def kerPersistentLaplacianHomologyEquiv :
    LinearMap.ker (persistentLaplacian j n).toLinearMap ≃ₗ[ℝ] j.persistentHomology n :=
  LinearEquiv.ofBijective
    { toFun := fun h ↦ ⟨j.homologyMap n (Submodule.Quotient.mk
          ⟨h.val, ker_persistentLaplacian_le_ker_outBoundary j n h.property⟩),
          ⟨Submodule.Quotient.mk ⟨h.val, ker_persistentLaplacian_le_ker_outBoundary j n h.property⟩,
            rfl⟩⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext (by
        change j.homologyMap n (Submodule.Quotient.mk ⟨h₁.val + h₂.val, _⟩) =
          j.homologyMap n (Submodule.Quotient.mk ⟨h₁.val, _⟩) +
            j.homologyMap n (Submodule.Quotient.mk ⟨h₂.val, _⟩)
        rw [← map_add, ← Submodule.Quotient.mk_add]; rfl)
      map_smul' := fun r h ↦ Subtype.ext (by
        change j.homologyMap n (Submodule.Quotient.mk ⟨r • h.val, _⟩) =
          r • j.homologyMap n (Submodule.Quotient.mk ⟨h.val, _⟩)
        rw [← map_smul, ← Submodule.Quotient.mk_smul]; rfl) }
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨h, hh⟩ h0
        have hq : Submodule.Quotient.mk ⟨j.map n h, j.map_mem_ker_outBoundary n
            (ker_persistentLaplacian_le_ker_outBoundary j n hh)⟩ = (0 : B.Homology n) := by
          simpa using congrArg Subtype.val h0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          ← mem_range_persistentBoundary_iff j n] at hq
        exact Subtype.ext ((Submodule.mem_bot ℝ).mp
          ((disjoint_range_persistentBoundary_ker_persistentLaplacian j n).le_bot ⟨hq, hh⟩)),
     by rintro ⟨_, ⟨q, rfl⟩⟩; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp
          (show z.val ∈ _ by rw [← ker_outBoundary_eq_sup_persistent j n]; exact z.property)
        exact ⟨⟨h, hh⟩, Subtype.ext (homologyMap_mk_eq_of_add_mem_range_persistentBoundary j n hb
          (h := ⟨h, ker_persistentLaplacian_le_ker_outBoundary j n hh⟩) hbh)⟩⟩

@[simp, grind =] theorem kerPersistentLaplacianHomologyEquiv_apply
    (h : LinearMap.ker (persistentLaplacian j n).toLinearMap) :
    ((kerPersistentLaplacianHomologyEquiv j n h : B.Homology n)) =
      j.homologyMap n (Submodule.Quotient.mk
        ⟨h.val, ker_persistentLaplacian_le_ker_outBoundary j n h.property⟩) := rfl

theorem kerPersistentLaplacianHomologyEquiv_symm_apply
    (z : LinearMap.ker (A.outBoundary n).toLinearMap) :
    ((kerPersistentLaplacianHomologyEquiv j n).symm ⟨j.homologyMap n (Submodule.Quotient.mk z),
        ⟨Submodule.Quotient.mk z, rfl⟩⟩ : A.chain n) =
      (LinearMap.ker (persistentLaplacian j n).toLinearMap).starProjection z.val := by
  obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp
    (show z.val ∈ _ by rw [← ker_outBoundary_eq_sup_persistent j n]; exact z.property)
  have hb0 : (LinearMap.ker (persistentLaplacian j n).toLinearMap).starProjection b = 0 :=
    LinearMap.mem_ker.mp ((LinearMap.ker
        (persistentLaplacian j n).toLinearMap).ker_starProjection.symm ▸
      Submodule.isOrtho_iff_le.mp (isOrtho_range_persistentBoundary_ker_persistentLaplacian j n) hb)
  have hproj : (LinearMap.ker (persistentLaplacian j n).toLinearMap).starProjection z.val = h := by
    rw [← hbh, map_add, hb0, Submodule.starProjection_eq_self_iff.mpr hh, zero_add]
  have hsymm : (kerPersistentLaplacianHomologyEquiv j n).symm
      ⟨j.homologyMap n (Submodule.Quotient.mk z), ⟨Submodule.Quotient.mk z, rfl⟩⟩ = ⟨h, hh⟩ := by
    rw [LinearEquiv.symm_apply_eq]; ext
    change j.homologyMap n (Submodule.Quotient.mk z) = j.homologyMap n
      (Submodule.Quotient.mk ⟨h, ker_persistentLaplacian_le_ker_outBoundary j n hh⟩)
    exact (homologyMap_mk_eq_of_add_mem_range_persistentBoundary j n hb
      (h := ⟨h, ker_persistentLaplacian_le_ker_outBoundary j n hh⟩) hbh).symm
  rw [hsymm, hproj]

/-- Dimension equality `\dim_ℝ \ker Δ_n^{A, B} = β_n^{A, B}`. -/
theorem finrank_ker_persistentLaplacian_eq_persistentBetti :
    Module.finrank ℝ (LinearMap.ker (persistentLaplacian j n).toLinearMap) = j.persistentBetti n :=
  (kerPersistentLaplacianHomologyEquiv j n).finrank_eq

end

end PersistentHodgeDecomposition

/-! ### 3. Zero-eigenvalue multiplicity, ascending eigenvalues, and orthonormal matrices -/

section SpectralCounts
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)

/-- Number of zero eigenvalues (with multiplicity) of a finite-dimensional symmetric operator. -/
def zeroEigenvalueCount : ℕ :=
  Finset.card {i : Fin (Module.finrank ℝ E) | hT.eigenvalues rfl i = 0}

theorem zeroEigenvalueCount_def : zeroEigenvalueCount T hT =
    Finset.card {i : Fin (Module.finrank ℝ E) | hT.eigenvalues rfl i = 0} := rfl

/-- The zero-eigenvalue count of a symmetric operator equals `\dim_ℝ \ker T`. -/
theorem zeroEigenvalueCount_eq_finrank_ker :
    zeroEigenvalueCount T hT = Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
  have h := hT.card_filter_eigenvalues_eq rfl (0 : ℝ)
  rw [Module.End.eigenspace_zero] at h; simpa [zeroEigenvalueCount_def] using h

/-- Eigenvalues of `T : E →L[ℝ] E` in ascending order `λ_0 ≤ λ_1 ≤ ⋯`. -/
def ascEigenvalue (k : Fin (Module.finrank ℝ E)) : ℝ := hT.eigenvalues rfl k.rev

theorem ascEigenvalue_def (k : Fin (Module.finrank ℝ E)) :
    ascEigenvalue T hT k = hT.eigenvalues rfl k.rev := rfl

/-- `ascEigenvalue T hT` is monotone nondecreasing in `k`. -/
theorem monotone_ascEigenvalue : Monotone (ascEigenvalue T hT) := fun _ _ hij ↦
  hT.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of a positive operator is nonnegative. -/
theorem ascEigenvalue_nonneg (hpos : T.IsPositive) (k : Fin (Module.finrank ℝ E)) :
    0 ≤ ascEigenvalue T hT k := hpos.toLinearMap.nonneg_eigenvalues rfl k.rev

/-- For a positive operator `T`, `ascEigenvalue T hT k = 0` iff `k < \dim_ℝ \ker T`. -/
theorem ascEigenvalue_eq_zero_iff (hpos : T.IsPositive) (k : Fin (Module.finrank ℝ E)) :
    ascEigenvalue T hT k = 0 ↔ (k : ℕ) < Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
  let S : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter fun i ↦ ascEigenvalue T hT i = 0
  have hcard : S.card = Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
    rw [← zeroEigenvalueCount_eq_finrank_ker T hT, zeroEigenvalueCount_def]
    refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
    dsimp only [S]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [← hcard]; constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ S := fun j hj ↦ by
      rw [Finset.mem_Iic] at hj; dsimp only [S]; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, le_antisymm ((monotone_ascEigenvalue T hT hj).trans hk.le)
        (ascEigenvalue_nonneg T hT hpos j)⟩
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; omega
  · intro hk; by_contra hne
    have hlt : 0 < ascEigenvalue T hT k :=
      lt_of_le_of_ne (ascEigenvalue_nonneg T hT hpos k) (Ne.symm hne)
    have hsub : S ⊆ Finset.Iio k := fun j hj ↦ by
      dsimp only [S] at hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_Iio]
      by_contra hge; linarith [monotone_ascEigenvalue T hT (not_lt.mp hge), hj.2]
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega

/-- If a positive operator `T` has nontrivial kernel, its smallest eigenvalue vanishes. -/
theorem ascEigenvalue_zero_eq_zero_of_ker_ne_bot (hpos : T.IsPositive)
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hdim : 0 < Module.finrank ℝ E) :
    ascEigenvalue T hT ⟨0, hdim⟩ = 0 := by
  rw [ascEigenvalue_eq_zero_iff T hT hpos, Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
  exact hker

/-- On a space of dimension `≥ 2`, the second smallest eigenvalue of a positive operator `T` is
strictly positive iff `\dim_ℝ \ker T ≤ 1`. -/
theorem zero_lt_ascEigenvalue_one_iff_finrank_ker_le_one (hpos : T.IsPositive)
    (hdim : 1 < Module.finrank ℝ E) :
    0 < ascEigenvalue T hT ⟨1, hdim⟩ ↔ Module.finrank ℝ (LinearMap.ker T.toLinearMap) ≤ 1 := by
  have hne : 0 < ascEigenvalue T hT ⟨1, hdim⟩ ↔ ascEigenvalue T hT ⟨1, hdim⟩ ≠ 0 :=
    (ascEigenvalue_nonneg T hT hpos ⟨1, hdim⟩).lt_iff_ne'
  rw [hne, ne_eq, ascEigenvalue_eq_zero_iff T hT hpos]; exact not_lt

/-- On a space of dimension `≥ 2`, if a positive operator `T` has nontrivial kernel, then its
second smallest eigenvalue is strictly positive iff `\dim_ℝ \ker T = 1`. -/
theorem zero_lt_ascEigenvalue_one_iff_finrank_ker_eq_one (hpos : T.IsPositive)
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hdim : 1 < Module.finrank ℝ E) :
    0 < ascEigenvalue T hT ⟨1, hdim⟩ ↔ Module.finrank ℝ (LinearMap.ker T.toLinearMap) = 1 := by
  have hpos_ker : 0 < Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]; exact hker
  rw [zero_lt_ascEigenvalue_one_iff_finrank_ker_le_one T hT hpos hdim]; omega
end
section
variable {A : FiniteHilbertComplex.{u}} {B : FiniteHilbertComplex.{v}}
  (j : IsometricChainHom A B) (n : ℕ)

/-- The zero-eigenvalue count of `Δ_n^{A, B}` equals `β_n^{A, B}`. -/
theorem zeroEigenvalueCount_persistentLaplacian_eq_persistentBetti :
    zeroEigenvalueCount (persistentLaplacian j n) (isSymmetric_persistentLaplacian j n) =
      j.persistentBetti n := by
  rw [zeroEigenvalueCount_eq_finrank_ker, finrank_ker_persistentLaplacian_eq_persistentBetti]

/-- If `0 < β_n^{A, B}`, then the smallest eigenvalue of `Δ_n^{A, B}` is `0`. -/
theorem ascEigenvalue_persistentLaplacian_zero_eq_zero (hbetti : 0 < j.persistentBetti n)
    (hdim : 0 < Module.finrank ℝ (A.chain n)) : ascEigenvalue (persistentLaplacian j n)
      (isSymmetric_persistentLaplacian j n) ⟨0, hdim⟩ = 0 := by
  apply ascEigenvalue_zero_eq_zero_of_ker_ne_bot _ _ (isPositive_persistentLaplacian j n) _ hdim
  rw [ne_eq, ← Submodule.finrank_eq_zero, finrank_ker_persistentLaplacian_eq_persistentBetti]
  exact hbetti.ne'

/-- When `\dim_ℝ A_n > 1`, the second smallest eigenvalue of `Δ_n^{A, B}` is positive iff
`β_n^{A, B} ≤ 1`. -/
theorem zero_lt_ascEigenvalue_persistentLaplacian_one_iff_persistentBetti_le_one
    (hdim : 1 < Module.finrank ℝ (A.chain n)) :
    0 < ascEigenvalue (persistentLaplacian j n) (isSymmetric_persistentLaplacian j n)
        ⟨1, hdim⟩ ↔ j.persistentBetti n ≤ 1 := by
  rw [zero_lt_ascEigenvalue_one_iff_finrank_ker_le_one _ _ (isPositive_persistentLaplacian j n)
    hdim, finrank_ker_persistentLaplacian_eq_persistentBetti]

/-- When `\dim_ℝ A_n > 1` and `0 < β_n^{A, B}`, the second smallest eigenvalue of `Δ_n^{A, B}` is
positive iff `β_n^{A, B} = 1`. -/
theorem zero_lt_ascEigenvalue_persistentLaplacian_one_iff_persistentBetti_eq_one
    (hbetti : 0 < j.persistentBetti n) (hdim : 1 < Module.finrank ℝ (A.chain n)) :
    0 < ascEigenvalue (persistentLaplacian j n) (isSymmetric_persistentLaplacian j n)
        ⟨1, hdim⟩ ↔ j.persistentBetti n = 1 := by
  rw [zero_lt_ascEigenvalue_persistentLaplacian_one_iff_persistentBetti_le_one j n hdim]; omega

end

end SpectralCounts

section BoundaryMatrices

variable {U V W ιU ιV ιW : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ιU] [Fintype ιV] [Fintype ιW]

/-- Orthonormal-basis matrix representation of `f : U →L[ℝ] V` with `(i, k)` entry
`⟪f (bu i), bv k⟫_ℝ`. -/
def leftBoundaryMatrix (f : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) : Matrix ιU ιV ℝ := Matrix.of fun i k ↦ ⟪f (bu i), bv k⟫_ℝ

theorem leftBoundaryMatrix_def (f : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) :
    leftBoundaryMatrix f bu bv = Matrix.of fun i k ↦ ⟪f (bu i), bv k⟫_ℝ := rfl

@[simp, grind =] theorem leftBoundaryMatrix_apply (f : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) (i : ιU) (k : ιV) :
    leftBoundaryMatrix f bu bv i k = ⟪f (bu i), bv k⟫_ℝ := rfl

@[simp, grind =] theorem leftBoundaryMatrix_adjoint [CompleteSpace U] [CompleteSpace V]
    (f : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U) (bv : OrthonormalBasis ιV ℝ V) :
    leftBoundaryMatrix (ContinuousLinearMap.adjoint f) bv bu = (leftBoundaryMatrix f bu bv)ᵀ := by
  ext k i; rw [leftBoundaryMatrix_apply, Matrix.transpose_apply, leftBoundaryMatrix_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- Left boundary matrices turn composition `g ∘ f` into matrix multiplication `B_f * B_g`. -/
theorem leftBoundaryMatrix_comp (g : V →L[ℝ] W) (f : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) (bw : OrthonormalBasis ιW ℝ W) :
    leftBoundaryMatrix (g.comp f) bu bw =
      leftBoundaryMatrix f bu bv * leftBoundaryMatrix g bv bw := by
  ext i l; rw [leftBoundaryMatrix_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  calc ⟪g (f (bu i)), bw l⟫_ℝ
      = ⟪g (∑ k : ιV, ⟪bv k, f (bu i)⟫_ℝ • bv k), bw l⟫_ℝ := by rw [bv.sum_repr' (f (bu i))]
    _ = ∑ k : ιV, ⟪f (bu i), bv k⟫_ℝ * ⟪g (bv k), bw l⟫_ℝ := by
        simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left, real_inner_comm (bv _)]

/-- Basis matrix `f.toMatrix bu.toBasis bv.toBasis` equals `(leftBoundaryMatrix f bu bv)ᵀ`. -/
theorem toMatrix_eq_leftBoundaryMatrix_transpose [DecidableEq ιU] (f : U →L[ℝ] V)
    (bu : OrthonormalBasis ιU ℝ U) (bv : OrthonormalBasis ιV ℝ V) :
    f.toLinearMap.toMatrix bu.toBasis bv.toBasis = (leftBoundaryMatrix f bu bv)ᵀ := by
  ext k i; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Matrix.transpose_apply, leftBoundaryMatrix_apply, ContinuousLinearMap.coe_coe, real_inner_comm]

@[simp, grind =] theorem leftBoundaryMatrix_add (f g : U →L[ℝ] V) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) :
    leftBoundaryMatrix (f + g) bu bv = leftBoundaryMatrix f bu bv + leftBoundaryMatrix g bu bv := by
  ext i k; simp [inner_add_left]

/-- Orthonormal-basis matrix formula for a general Hodge Laplacian `f ∘ f^* + g^* ∘ g`. -/
theorem toMatrix_hodgeLaplacian [CompleteSpace U] [CompleteSpace V] [CompleteSpace W]
    [DecidableEq ιV] (f : U →L[ℝ] V) (g : V →L[ℝ] W) (bu : OrthonormalBasis ιU ℝ U)
    (bv : OrthonormalBasis ιV ℝ V) (bw : OrthonormalBasis ιW ℝ W) :
    (f.hodgeLaplacian g).toLinearMap.toMatrix bv.toBasis bv.toBasis =
      (leftBoundaryMatrix f bu bv)ᵀ * leftBoundaryMatrix f bu bv +
        leftBoundaryMatrix g bv bw * (leftBoundaryMatrix g bv bw)ᵀ := by
  rw [toMatrix_eq_leftBoundaryMatrix_transpose, ContinuousLinearMap.hodgeLaplacian_def,
    leftBoundaryMatrix_add,
    leftBoundaryMatrix_comp (f := ContinuousLinearMap.adjoint f) (g := f) (bv := bu),
    leftBoundaryMatrix_comp (f := g) (g := ContinuousLinearMap.adjoint g) (bv := bw),
    leftBoundaryMatrix_adjoint, leftBoundaryMatrix_adjoint, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul]
  simp_rw [Matrix.transpose_transpose]

variable {A : FiniteHilbertComplex.{u}} {B : FiniteHilbertComplex.{v}}

/-- Orthonormal-basis matrix formula for the `n`-th persistent Hodge Laplacian `Δ_n^{A, B}`. -/
theorem toMatrix_persistentLaplacian {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (j : IsometricChainHom A B) (n : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ (persistentDomain j n)) (b₁ : OrthonormalBasis ι₁ ℝ (A.chain n))
    (b₂ : OrthonormalBasis ι₂ ℝ (A.PrevChain n)) :
    (persistentLaplacian j n).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (leftBoundaryMatrix (persistentBoundary j n) b₀ b₁)ᵀ *
          leftBoundaryMatrix (persistentBoundary j n) b₀ b₁ +
        leftBoundaryMatrix (A.outBoundary n) b₁ b₂ *
          (leftBoundaryMatrix (A.outBoundary n) b₁ b₂)ᵀ :=
  toMatrix_hodgeLaplacian (persistentBoundary j n) (A.outBoundary n) b₀ b₁ b₂

/-- The matrix of `Δ_n^{A, B}` in any orthonormal basis is positive semidefinite. -/
theorem posSemidef_persistentLaplacianMatrix {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (j : IsometricChainHom A B) (n : ℕ) (b₁ : OrthonormalBasis ι₁ ℝ (A.chain n)) :
    ((persistentLaplacian j n).toLinearMap.toMatrix b₁.toBasis b₁.toBasis).PosSemidef := by
  rw [toMatrix_persistentLaplacian j n (stdOrthonormalBasis ℝ (persistentDomain j n)) b₁
    (stdOrthonormalBasis ℝ (A.PrevChain n))]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add
    (Matrix.posSemidef_self_mul_conjTranspose _)

/-- The matrix of `Δ_n^{A, B}` in any orthonormal basis is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_persistentLaplacianMatrix {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (j : IsometricChainHom A B) (n : ℕ) (b₁ : OrthonormalBasis ι₁ ℝ (A.chain n)) :
    ((persistentLaplacian j n).toLinearMap.toMatrix b₁.toBasis b₁.toBasis).IsHermitian :=
  (posSemidef_persistentLaplacianMatrix j n b₁).isHermitian

/-- The number of zero sorted eigenvalues `eigenvalues₀` of the matrix of `Δ_n^{A, B}` in any
orthonormal basis equals `β_n^{A, B}`. -/
theorem card_zero_eigenvalues₀_persistentLaplacianMatrix_eq_persistentBetti {ι₁ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] (j : IsometricChainHom A B) (n : ℕ)
    (b₁ : OrthonormalBasis ι₁ ℝ (A.chain n)) :
    Finset.card {i : Fin (Fintype.card ι₁) |
        (isHermitian_persistentLaplacianMatrix j n b₁).eigenvalues₀ i = 0} =
      j.persistentBetti n := by
  classical
  let M := (persistentLaplacian j n).toLinearMap.toMatrix b₁.toBasis b₁.toBasis
  have hM := isHermitian_persistentLaplacianMatrix j n b₁
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin (Fintype.card ι₁) ↦ hM.eigenvalues₀ i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hnz : Finset.card {i : Fin (Fintype.card ι₁) | ¬ (hM.eigenvalues₀ i = 0)} = M.rank := by
    rw [hM.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  have hrank : M.rank =
      Module.finrank ℝ (LinearMap.range (persistentLaplacian j n).toLinearMap) := by
    rw [Matrix.rank_eq_finrank_range_toLin M b₁.toBasis b₁.toBasis, Matrix.toLin_toMatrix]
  have hnull := LinearMap.finrank_range_add_finrank_ker (persistentLaplacian j n).toLinearMap
  have hdim : Module.finrank ℝ (A.chain n) = Fintype.card ι₁ :=
    Module.finrank_eq_card_basis b₁.toBasis
  rw [hnz, hrank] at hsplit; rw [← finrank_ker_persistentLaplacian_eq_persistentBetti j n]; omega

end BoundaryMatrices

/-! ### 4. Harmonic subspaces and the persistent harmonic space isomorphism -/

namespace FiniteHilbertComplex

variable (A : FiniteHilbertComplex.{u}) (n : ℕ)

/-- The `n`-th Hodge Laplacian `Δ_n^A = Δ_n^{A, A}` of `A`. -/
def hodgeLaplacian : A.chain n →L[ℝ] A.chain n := persistentLaplacian (IsometricChainHom.id A) n

theorem hodgeLaplacian_def : A.hodgeLaplacian n = persistentLaplacian (IsometricChainHom.id A) n :=
  rfl

/-- The `n`-th harmonic subspace `ℋ_n(A) = \ker Δ_n^A ≤ A_n`. -/
def harmonicSubspace : Submodule ℝ (A.chain n) := LinearMap.ker (A.hodgeLaplacian n).toLinearMap

theorem harmonicSubspace_def :
    A.harmonicSubspace n = LinearMap.ker (A.hodgeLaplacian n).toLinearMap := rfl

@[simp, grind =] theorem mem_harmonicSubspace_iff {x : A.chain n} :
    x ∈ A.harmonicSubspace n ↔ A.hodgeLaplacian n x = 0 := LinearMap.mem_ker

/-- Orthogonal projection `π_n^A : A_n →L[ℝ] A_n` onto `A.harmonicSubspace n`. -/
def harmonicProjection : A.chain n →L[ℝ] A.chain n := (A.harmonicSubspace n).starProjection

theorem harmonicProjection_def :
    A.harmonicProjection n = (A.harmonicSubspace n).starProjection := rfl

/-- Every vector in `A.harmonicSubspace n` is an `n`-cycle of `A`. -/
theorem harmonicSubspace_le_ker_outBoundary :
    A.harmonicSubspace n ≤ LinearMap.ker (A.outBoundary n).toLinearMap :=
  ker_persistentLaplacian_le_ker_outBoundary (IsometricChainHom.id A) n

/-- Canonical Hodge isomorphism `ℋ_n(A) ≃ₗ[ℝ] H_n(A)`. -/
def harmonicHomologyEquiv : A.harmonicSubspace n ≃ₗ[ℝ] A.Homology n :=
  (kerPersistentLaplacianHomologyEquiv (IsometricChainHom.id A) n).trans
    (LinearEquiv.ofTop _ (IsometricChainHom.persistentHomology_id A n))

@[simp, grind =] theorem harmonicHomologyEquiv_apply (h : A.harmonicSubspace n) :
    A.harmonicHomologyEquiv n h =
      Submodule.Quotient.mk ⟨h.val, A.harmonicSubspace_le_ker_outBoundary n h.property⟩ := rfl

@[simp, grind =] theorem harmonicHomologyEquiv_symm_apply_mk
    (z : LinearMap.ker (A.outBoundary n).toLinearMap) :
    ((A.harmonicHomologyEquiv n).symm (Submodule.Quotient.mk z) : A.chain n) =
      A.harmonicProjection n z.val := by
  have h := kerPersistentLaplacianHomologyEquiv_symm_apply (IsometricChainHom.id A) n z
  have hmk : (⟨((IsometricChainHom.id A).homologyMap n) (Submodule.Quotient.mk z),
      ⟨Submodule.Quotient.mk z, rfl⟩⟩ : (IsometricChainHom.id A).persistentHomology n) =
      ⟨Submodule.Quotient.mk z, (IsometricChainHom.persistentHomology_id A n).symm ▸
        Submodule.mem_top⟩ := Subtype.ext (by simp)
  rw [hmk] at h; exact h

/-- The dimension of `A.harmonicSubspace n` equals `A.bettiNumber n`. -/
theorem finrank_harmonicSubspace : Module.finrank ℝ (A.harmonicSubspace n) = A.bettiNumber n :=
  (A.harmonicHomologyEquiv n).finrank_eq

end FiniteHilbertComplex

section PersistentHarmonicSpace

variable {A : FiniteHilbertComplex.{u}} {B : FiniteHilbertComplex.{v}}
  (j : IsometricChainHom A B) (n : ℕ)

/-- The `n`-th persistent harmonic subspace `ℋ_n^{A, B} ≤ ℋ_n(B)`. -/
def persistentHarmonicSpace : Submodule ℝ (B.harmonicSubspace n) :=
  LinearMap.range (((B.harmonicSubspace n).orthogonalProjectionOnto.toLinearMap.comp
    (j.map n).toLinearMap).comp (A.harmonicSubspace n).subtype)

theorem persistentHarmonicSpace_def : persistentHarmonicSpace j n = LinearMap.range
    (((B.harmonicSubspace n).orthogonalProjectionOnto.toLinearMap.comp
      (j.map n).toLinearMap).comp (A.harmonicSubspace n).subtype) := rfl

/-- `h' ∈ ℋ_n(B)` lies in `persistentHarmonicSpace j n` iff it is the harmonic projection in `B`
of `j_n h` for some `h ∈ ℋ_n(A)`. -/
theorem mem_persistentHarmonicSpace_iff {h' : B.harmonicSubspace n} :
    h' ∈ persistentHarmonicSpace j n ↔
      ∃ h ∈ A.harmonicSubspace n, B.harmonicProjection n (j.map n h) = h'.val := by
  rw [persistentHarmonicSpace_def, LinearMap.mem_range]; constructor
  · rintro ⟨h, hh⟩; refine ⟨h.val, h.property, ?_⟩
    rw [FiniteHilbertComplex.harmonicProjection_def, Submodule.starProjection_apply]
    exact congrArg Subtype.val hh
  · rintro ⟨h, hh, heq⟩; refine ⟨⟨h, hh⟩, Subtype.ext ?_⟩
    rw [FiniteHilbertComplex.harmonicProjection_def, Submodule.starProjection_apply] at heq
    exact heq

/-- Under `B.harmonicHomologyEquiv n`, `ℋ_n^{A, B}` is the preimage of `H_n^{A, B}`. -/
theorem persistentHarmonicSpace_eq_comap : persistentHarmonicSpace j n =
    (j.persistentHomology n).comap (B.harmonicHomologyEquiv n).toLinearMap := by
  ext h'; rw [mem_persistentHarmonicSpace_iff, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    IsometricChainHom.persistentHomology_def, LinearMap.mem_range]; constructor
  · rintro ⟨h, hh, heq⟩; refine ⟨A.harmonicHomologyEquiv n ⟨h, hh⟩, ?_⟩
    apply (B.harmonicHomologyEquiv n).symm.injective; rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext; rw [FiniteHilbertComplex.harmonicHomologyEquiv_apply,
      IsometricChainHom.homologyMap_mk, FiniteHilbertComplex.harmonicHomologyEquiv_symm_apply_mk]
    exact heq
  · rintro ⟨q, hq⟩; let h := (A.harmonicHomologyEquiv n).symm q; refine ⟨h.val, h.property, ?_⟩
    have hq' : j.homologyMap n (A.harmonicHomologyEquiv n h) = B.harmonicHomologyEquiv n h' := by
      simpa [h] using hq
    have hproj : (B.harmonicHomologyEquiv n).symm (j.homologyMap n (Submodule.Quotient.mk
        ⟨h.val, A.harmonicSubspace_le_ker_outBoundary n h.property⟩)) = h' := by
      rw [← FiniteHilbertComplex.harmonicHomologyEquiv_apply A n h, hq',
        LinearEquiv.symm_apply_apply]
    simpa [IsometricChainHom.homologyMap_mk,
      FiniteHilbertComplex.harmonicHomologyEquiv_symm_apply_mk] using congrArg Subtype.val hproj

/-- Persistent harmonic space isomorphism `ℋ_n^{A, B} ≃ₗ[ℝ] H_n^{A, B}`. -/
def persistentHarmonicSpaceEquiv : persistentHarmonicSpace j n ≃ₗ[ℝ] j.persistentHomology n :=
  LinearEquiv.ofBijective
    (((B.harmonicHomologyEquiv n).toLinearMap.domRestrict (persistentHarmonicSpace j n)).codRestrict
      (j.persistentHomology n) fun x ↦ by
        let y : B.harmonicSubspace n := x.val; have hy : y ∈ persistentHarmonicSpace j n :=
          x.property
        rw [persistentHarmonicSpace_eq_comap, Submodule.mem_comap] at hy; exact hy)
    ⟨fun x y hxy ↦ Subtype.ext ((B.harmonicHomologyEquiv n).injective
        (by simpa using congrArg Subtype.val hxy)),
      fun ⟨y, hy⟩ ↦ ⟨⟨(B.harmonicHomologyEquiv n).symm y, by
        rw [persistentHarmonicSpace_eq_comap, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]; exact hy⟩,
        Subtype.ext ((B.harmonicHomologyEquiv n).apply_symm_apply y)⟩⟩

@[simp, grind =] theorem persistentHarmonicSpaceEquiv_apply (h' : persistentHarmonicSpace j n) :
    ((persistentHarmonicSpaceEquiv j n h' : B.Homology n)) = B.harmonicHomologyEquiv n h'.val := rfl

@[simp, grind =] theorem persistentHarmonicSpaceEquiv_symm_apply (y : j.persistentHomology n) :
    (((persistentHarmonicSpaceEquiv j n).symm y : B.harmonicSubspace n)) =
      (B.harmonicHomologyEquiv n).symm y.val := by
  apply (B.harmonicHomologyEquiv n).injective
  have h : ((persistentHarmonicSpaceEquiv j n
      ((persistentHarmonicSpaceEquiv j n).symm y) : B.Homology n)) = y.val :=
    congrArg Subtype.val ((persistentHarmonicSpaceEquiv j n).apply_symm_apply y)
  rw [persistentHarmonicSpaceEquiv_apply] at h; rw [h, LinearEquiv.apply_symm_apply]

/-- Dimension equality `\dim_ℝ ℋ_n^{A, B} = β_n^{A, B}`. -/
theorem finrank_persistentHarmonicSpace_eq_persistentBetti :
    Module.finrank ℝ (persistentHarmonicSpace j n) = j.persistentBetti n :=
  (persistentHarmonicSpaceEquiv j n).finrank_eq

/-- Canonical linear isomorphism `\ker Δ_n^{A, B} ≃ₗ[ℝ] ℋ_n^{A, B}`. -/
def kerPersistentLaplacianEquivPersistentHarmonicSpace :
    LinearMap.ker (persistentLaplacian j n).toLinearMap ≃ₗ[ℝ] persistentHarmonicSpace j n :=
  (kerPersistentLaplacianHomologyEquiv j n).trans (persistentHarmonicSpaceEquiv j n).symm

end PersistentHarmonicSpace

/-! ### 5. Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and `(Fin 3)` -/

section ConcreteWitness

/-- Concrete two-vertex, one-edge Hilbert chain complex on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)`. -/
@[reducible] def witnessEdgeComplex : FiniteHilbertComplex.{0} where
  chain := fun
    | 0 => EuclideanSpace ℝ (Fin 2) | 1 => EuclideanSpace ℝ (Fin 1)
    | _ + 2 => EuclideanSpace ℝ (Fin 0)
  normedAddCommGroup := fun | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  innerProductSpace := fun | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  completeSpace := fun | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  finiteDimensional := fun | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  d := fun
    | 0 => ({ toFun := fun x ↦ WithLp.toLp 2 ![-(x 0), x 0]
              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
              map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp } :
              EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
    | 1 => 0 | _ + 2 => 0
  d_comp := fun
    | 0 => ContinuousLinearMap.comp_zero _
    | 1 => ContinuousLinearMap.zero_comp _ | _ + 2 => ContinuousLinearMap.zero_comp _

/-- Concrete filled-triangle Hilbert chain complex on `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 1)`. -/
@[reducible] def witnessTriangleComplex : FiniteHilbertComplex.{0} where
  chain := fun
    | 0 => EuclideanSpace ℝ (Fin 3) | 1 => EuclideanSpace ℝ (Fin 3)
    | 2 => EuclideanSpace ℝ (Fin 1) | _ + 3 => EuclideanSpace ℝ (Fin 0)
  normedAddCommGroup := fun
    | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | _ + 3 => inferInstance
  innerProductSpace := fun
    | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | _ + 3 => inferInstance
  completeSpace := fun
    | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | _ + 3 => inferInstance
  finiteDimensional := fun
    | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | _ + 3 => inferInstance
  d := fun
    | 0 => ({ toFun := fun x ↦ WithLp.toLp 2 ![-(x 0) - x 2, x 0 - x 1, x 1 + x 2]
              map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp; ring)
              map_smul' := fun r x ↦ by ext i; fin_cases i <;> (simp; ring) } :
              EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap
    | 1 => ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 0, -(x 0)]
              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
              map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp } :
              EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap
    | 2 => 0 | _ + 3 => 0
  d_comp := fun
    | 0 => by ext x i; fin_cases i <;> simp
    | 1 => ContinuousLinearMap.comp_zero _
    | 2 => ContinuousLinearMap.zero_comp _ | _ + 3 => ContinuousLinearMap.zero_comp _

/-- Isometric chain inclusion of `witnessEdgeComplex` into `witnessTriangleComplex`. -/
def witnessInclusion : IsometricChainHom witnessEdgeComplex witnessTriangleComplex where
  map := fun
    | 0 => { toLinearMap := { toFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 0]
                              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
                              map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
             norm_map' := fun y ↦ by
               rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
                 PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, Fin.sum_univ_two] }
    | 1 => { toLinearMap := { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0, 0]
                              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
                              map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
             norm_map' := fun x ↦ by
               rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
                 PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three] }
    | 2 => ⟨0, fun x ↦ by have hx : x = 0 := Subsingleton.elim x 0; simp [hx]⟩
    | _ + 3 => ⟨0, fun x ↦ by have hx : x = 0 := Subsingleton.elim x 0; simp [hx]⟩
  comm := fun
    | 0 => by ext x i; fin_cases i <;> simp
    | 1 => by ext x i; fin_cases i <;> simp | 2 => by ext x i; simp | _ + 3 => by ext x i; simp

/-- Non-vacuity witness: the `0`-th persistent Betti number of `witnessInclusion` is `1`. -/
theorem persistentBetti_witnessInclusion_zero : witnessInclusion.persistentBetti 0 = 1 := by
  rw [← finrank_ker_persistentLaplacian_eq_persistentBetti]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h; have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; simp [v₀] at h0
  have hker_eq : LinearMap.ker (persistentLaplacian witnessInclusion 0).toLinearMap =
      Submodule.span ℝ {v₀} := by
    ext y; rw [ker_persistentLaplacian_eq_orthogonal_inf_ker, Submodule.mem_inf]
    have hzero : y ∈ LinearMap.ker (witnessEdgeComplex.outBoundary 0).toLinearMap := by simp
    rw [iff_true_intro hzero, and_true, Submodule.mem_orthogonal', Submodule.mem_span_singleton]
    constructor
    · intro hy
      have hx_dom : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          persistentDomain witnessInclusion 0 := by
        rw [mem_persistentDomain_iff]; refine ⟨WithLp.toLp 2 ![-1, 1], ?_⟩
        ext i; fin_cases i <;> simp [witnessInclusion]
      have h1 := hy _ ⟨⟨WithLp.toLp 2 ![1, 0, 0], hx_dom⟩, rfl⟩
      rw [ContinuousLinearMap.coe_coe, ← (witnessInclusion.map 0).inner_map_map,
        map_persistentBoundary] at h1
      have hy01 : y 0 = y 1 := by
        simp [witnessInclusion, PiLp.inner_apply, Fin.sum_univ_three] at h1; linarith
      refine ⟨y 0, ?_⟩; ext i; fin_cases i <;> simp [v₀, hy01]
    · rintro ⟨c, rfl⟩ _ ⟨x, rfl⟩
      rw [ContinuousLinearMap.coe_coe, ← (witnessInclusion.map 0).inner_map_map,
        map_persistentBoundary]
      obtain ⟨u, hu⟩ := x.property
      have hx12 : x.val 1 + x.val 2 = 0 := by
        simpa [witnessInclusion] using (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hu).symm
      simp only [witnessInclusion, PiLp.inner_apply, Fin.sum_univ_three, v₀]; simp
      linear_combination -c * hx12
  rw [hker_eq, finrank_span_singleton hv₀_ne]

/-- Non-vacuity witness: the zero-eigenvalue count of `persistentLaplacian witnessInclusion 0` is
`1`. -/
theorem zeroEigenvalueCount_witnessInclusion_zero :
    zeroEigenvalueCount (persistentLaplacian witnessInclusion 0)
      (isSymmetric_persistentLaplacian witnessInclusion 0) = 1 := by
  rw [zeroEigenvalueCount_persistentLaplacian_eq_persistentBetti,
    persistentBetti_witnessInclusion_zero]

/-- Intended-domain non-vacuity theorem: there exist finite-dimensional real Hilbert chain
complexes with nontrivial differentials and an isometric chain map whose `0`-th persistent Betti
number and persistent Hodge Laplacian zero-eigenvalue count are both `1`. -/
theorem exists_nontrivial_persistentHodge_witness :
    ∃ (A B : FiniteHilbertComplex.{0}) (j : IsometricChainHom A B),
      j.persistentBetti 0 = 1 ∧ zeroEigenvalueCount (persistentLaplacian j 0)
        (isSymmetric_persistentLaplacian j 0) = 1 ∧ A.d 0 ≠ 0 ∧ B.d 1 ≠ 0 := by
  refine ⟨witnessEdgeComplex, witnessTriangleComplex, witnessInclusion,
    persistentBetti_witnessInclusion_zero, zeroEigenvalueCount_witnessInclusion_zero, ?_, ?_⟩
  · intro h0; have h := congrArg (fun f ↦ f (WithLp.toLp 2 ![1]) 0) h0; simp at h
  · intro h1; have h := congrArg (fun f ↦ f (WithLp.toLp 2 ![1]) 0) h1; simp at h
end ConcreteWitness
end AlgebraicTopology
