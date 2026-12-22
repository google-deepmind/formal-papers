module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Ciarlet Unisolvent Nodal Systems and Simplicial Lagrange Finite Elements

This module develops abstract Ciarlet unisolvent nodal degree-of-freedom systems, their dual nodal
bases, local nodal interpolation projectors, and pullback equivalence, followed by principal
simplicial multi-index lattices, geometric barycentric lattice nodes on affine simplices, and the
Nicolaides--Ciarlet unisolvency theorem for multivariate polynomial spaces of bounded total degree.

## Main declarations

* `Submodule.nodalEvalMap`: the nodal evaluation map `P →ₗ[R] (ι → R)` sending `p ∈ P` to
  `i ↦ σ i p`.
* `Submodule.IsUnisolvent`: unisolvency predicate asserting bijectivity of `Submodule.nodalEvalMap`.
* `Submodule.IsUnisolvent.nodalEquiv`, `Submodule.IsUnisolvent.nodalBasis`, and
  `Submodule.IsUnisolvent.nodalInterpolant`: the coordinate equivalence `P ≃ₗ[R] (ι → R)`, dual
  nodal basis of `P`, and local nodal interpolation operator `M →ₗ[R] M`.
* `Submodule.isUnisolvent_iff_forall_eq_zero`: over a field, when `finrank K P = Fintype.card ι`,
  unisolvency is equivalent to triviality of the joint kernel of `σ` on `P`.
* `Submodule.IsUnisolvent.map_linearEquiv`, `Submodule.pullbackFun`, `LinearMap.pullbackFun`, and
  `Submodule.IsUnisolvent.pullbackFun`: transport of unisolvency, dual bases, and nodal
  interpolants along linear equivalences and function pullbacks `v ↦ v ∘ T`.
* `MvPolynomial.principalLatticeFinset`, `MvPolynomial.PrincipalLattice`, and
  `MvPolynomial.barycentricSlack`: the principal simplicial multi-index lattice
  `{α : Fin d → ℕ | ∑ j, α j ≤ k}` of cardinality `(d + k).choose k` and its barycentric slack
  coordinate `k - ∑ j, α j`.
* `MvPolynomial.finrank_restrictTotalDegree`: dimension identity
  `finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) = (d + k).choose k`.
* `Affine.Simplex.principalWeights` and `Affine.Simplex.principalNode`: barycentric principal
  lattice weights and geometric nodes on an affine `d`-simplex, lying in the convex hull of its
  vertices.
* `MvPolynomial.leval`, `MvPolynomial.latticeGridNode`, `MvPolynomial.refSimplexNode`,
  `MvPolynomial.simplicialNewtonLagrange`, and `MvPolynomial.simplicialRefLagrange`: linear
  polynomial point evaluation, integer-grid and reference-simplex principal nodes, and the
  Newton--Lagrange and reference-simplex Lagrange basis polynomials.
* `MvPolynomial.isUnisolvent_restrictTotalDegree_latticeGridNode`,
  `MvPolynomial.isUnisolvent_restrictTotalDegree_refSimplexNode`,
  `MvPolynomial.eq_sum_simplicialNewtonLagrange`, `MvPolynomial.eq_sum_simplicialRefLagrange`,
  `MvPolynomial.sum_simplicialNewtonLagrange`, and `MvPolynomial.sum_simplicialRefLagrange`:
  Nicolaides–Ciarlet unisolvency, unique Lagrange expansion, and partition of unity on
  `MvPolynomial.restrictTotalDegree (Fin d) ℝ k`.
* `MvPolynomial.exists_unisolvent_restrictTotalDegree_fin_two`,
  `MvPolynomial.exists_not_unisolvent_restrictTotalDegree_fin_two`, and
  `MvPolynomial.exists_injective_not_unisolvent_restrictTotalDegree_fin_two`: non-vacuity and
  separation witnesses on planar `P_1` polynomials.

## References

* Jens Visbech, Allan Peter Engsig-Karup, Mario Ricchiuto, *A spectral element solution of the
  Poisson equation with shifted boundary polynomial corrections: influence of the surrogate to
  true boundary mapping and an asymptotically preserving Robin formulation*, arXiv:2310.17621
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module

/-! ### 1. Abstract Ciarlet Unisolvent Nodal Systems and Pullback Equivalence -/

namespace LinearMap

section PullbackFun

variable {R X Y : Type*} [CommSemiring R]

/-- Pullback of a linear functional `ℓ : (X → R) →ₗ[R] R` along a bijection `T : Y ≃ X`, sending
`w : Y → R` to `ℓ (w ∘ T.symm)`. -/
def pullbackFun (ℓ : (X → R) →ₗ[R] R) (T : Y ≃ X) : (Y → R) →ₗ[R] R :=
  ℓ.comp (LinearEquiv.funCongrLeft R R T.symm).toLinearMap

/-- Definitional formula for `LinearMap.pullbackFun`. -/
theorem pullbackFun_def (ℓ : (X → R) →ₗ[R] R) (T : Y ≃ X) :
    ℓ.pullbackFun T = ℓ.comp (LinearEquiv.funCongrLeft R R T.symm).toLinearMap := rfl

/-- Evaluation formula for `LinearMap.pullbackFun`: `(ℓ.pullbackFun T) w = ℓ (w ∘ T.symm)`. -/
@[simp, grind =]
theorem pullbackFun_apply (ℓ : (X → R) →ₗ[R] R) (T : Y ≃ X) (w : Y → R) :
    ℓ.pullbackFun T w = ℓ (w ∘ T.symm) := rfl

/-- Evaluating `ℓ.pullbackFun T` on a pulled-back function `v ∘ T` recovers `ℓ v`. -/
@[grind =]
theorem pullbackFun_comp_apply (ℓ : (X → R) →ₗ[R] R) (T : Y ≃ X) (v : X → R) :
    ℓ.pullbackFun T (v ∘ T) = ℓ v := by
  rw [pullbackFun_apply]; congr 1; ext x; simp

end PullbackFun

end LinearMap

namespace Submodule

section Semiring

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The nodal evaluation map `P →ₗ[R] (ι → R)` sending `p ∈ P` to the tuple `i ↦ σ i p` of degree
of freedom values. -/
def nodalEvalMap (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) : P →ₗ[R] (ι → R) :=
  LinearMap.pi fun i ↦ (σ i).comp P.subtype

/-- Definitional formula for `Submodule.nodalEvalMap` as a product of restricted linear forms. -/
theorem nodalEvalMap_def (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) :
    P.nodalEvalMap σ = LinearMap.pi fun i ↦ (σ i).comp P.subtype := rfl

/-- Coordinate evaluation of `Submodule.nodalEvalMap`: `(P.nodalEvalMap σ p) i = σ i p`. -/
@[simp, grind =]
theorem nodalEvalMap_apply (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) (p : P) (i : ι) :
    P.nodalEvalMap σ p i = σ i p.val := rfl

/-- A family of linear degrees of freedom `σ : ι → (M →ₗ[R] R)` is **unisolvent** on a submodule
`P : Submodule R M` if `P.nodalEvalMap σ : P →ₗ[R] (ι → R)` is bijective. -/
def IsUnisolvent (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) : Prop :=
  Function.Bijective (P.nodalEvalMap σ)

/-- Definitional unfolding of `Submodule.IsUnisolvent`. -/
theorem isUnisolvent_def (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) :
    P.IsUnisolvent σ = Function.Bijective (P.nodalEvalMap σ) := rfl

/-- Equivalence characterization of `Submodule.IsUnisolvent` as bijectivity of
`Submodule.nodalEvalMap`. -/
@[grind =]
theorem isUnisolvent_iff {P : Submodule R M} {σ : ι → (M →ₗ[R] R)} :
    P.IsUnisolvent σ ↔ Function.Bijective (P.nodalEvalMap σ) := Iff.rfl

/-- Unisolvency is equivalent to unique solvability in `P` of every prescribed nodal value tuple
`y : ι → R`. -/
theorem isUnisolvent_iff_existsUnique {P : Submodule R M} {σ : ι → (M →ₗ[R] R)} :
    P.IsUnisolvent σ ↔ ∀ y : ι → R, ∃! p : P, ∀ i : ι, σ i p.val = y i := by
  rw [isUnisolvent_iff, Function.bijective_iff_existsUnique]; simp [funext_iff]

/-- Injectivity of `P.nodalEvalMap σ` for a unisolvent pair `(P, σ)`. -/
theorem IsUnisolvent.injective {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) : Function.Injective (P.nodalEvalMap σ) := h.1

/-- Surjectivity of `P.nodalEvalMap σ` for a unisolvent pair `(P, σ)`. -/
theorem IsUnisolvent.surjective {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) : Function.Surjective (P.nodalEvalMap σ) := h.2

/-- Two elements of `P` with identical nodal values under a unisolvent family `σ` are equal. -/
theorem IsUnisolvent.eq_of_forall_apply_eq {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) {p q : M} (hp : p ∈ P) (hq : q ∈ P)
    (heq : ∀ i : ι, σ i p = σ i q) : p = q :=
  congrArg Subtype.val (h.injective (funext heq) : (⟨p, hp⟩ : P) = ⟨q, hq⟩)

/-- The linear equivalence `P ≃ₗ[R] (ι → R)` induced by a unisolvent nodal family `σ`. -/
noncomputable def IsUnisolvent.nodalEquiv {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) : P ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofBijective (P.nodalEvalMap σ) h

/-- Definitional formula for `Submodule.IsUnisolvent.nodalEquiv`. -/
theorem IsUnisolvent.nodalEquiv_def {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) :
    h.nodalEquiv = LinearEquiv.ofBijective (P.nodalEvalMap σ) h := rfl

/-- Coordinate evaluation of `Submodule.IsUnisolvent.nodalEquiv`: `h.nodalEquiv p i = σ i p`. -/
@[simp, grind =]
theorem IsUnisolvent.nodalEquiv_apply {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) (p : P) (i : ι) :
    h.nodalEquiv p i = σ i p.val := rfl

/-- Evaluating `σ i` on `h.nodalEquiv.symm y` recovers the `i`-th coordinate `y i`. -/
@[simp]
theorem IsUnisolvent.apply_nodalEquiv_symm {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) (y : ι → R) (i : ι) :
    σ i (h.nodalEquiv.symm y : M) = y i := by
  change h.nodalEquiv (h.nodalEquiv.symm y) i = y i
  rw [h.nodalEquiv.apply_symm_apply]

/-- Left-inverse cancellation of `h.nodalEquiv.symm` on `P.nodalEvalMap σ p`. -/
@[simp, grind =]
theorem IsUnisolvent.nodalEquiv_symm_nodalEvalMap {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) (p : P) :
    h.nodalEquiv.symm (P.nodalEvalMap σ p) = p :=
  h.nodalEquiv.symm_apply_apply p

/-- The dual nodal basis of `P` associated with a finite unisolvent degree-of-freedom family `σ`,
defined without decidable equality via `Module.Basis.ofEquivFun`. -/
noncomputable def IsUnisolvent.nodalBasis [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) : Module.Basis ι R P :=
  Module.Basis.ofEquivFun h.nodalEquiv

/-- Definitional formula for `Submodule.IsUnisolvent.nodalBasis`. -/
theorem IsUnisolvent.nodalBasis_def [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) :
    h.nodalBasis = Module.Basis.ofEquivFun h.nodalEquiv := rfl

/-- Coordinates of `p : P` in `h.nodalBasis` equal the nodal degree-of-freedom values `σ i p`. -/
@[simp, grind =]
theorem IsUnisolvent.nodalBasis_repr_apply [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (p : P) (i : ι) :
    h.nodalBasis.repr p i = σ i p.val := rfl

/-- Diagonal Kronecker delta identity `σ i (θ_i) = 1` for the dual nodal basis. -/
@[simp]
theorem IsUnisolvent.apply_nodalBasis_self [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (i : ι) :
    σ i (h.nodalBasis i : M) = 1 := by
  classical
  rw [nodalBasis_def, Module.Basis.coe_ofEquivFun, apply_nodalEquiv_symm, Pi.single_eq_same]

/-- Off-diagonal Kronecker delta identity `σ j (θ_i) = 0` for `i ≠ j`. -/
theorem IsUnisolvent.apply_nodalBasis_of_ne [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) {i j : ι} (hij : i ≠ j) :
    σ j (h.nodalBasis i : M) = 0 := by
  classical
  rw [nodalBasis_def, Module.Basis.coe_ofEquivFun, apply_nodalEquiv_symm,
    Pi.single_eq_of_ne hij.symm]

/-- Expansion of `h.nodalEquiv.symm y` in the dual nodal basis `h.nodalBasis`. -/
@[grind =]
theorem IsUnisolvent.nodalEquiv_symm_apply [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (y : ι → R) :
    h.nodalEquiv.symm y = ∑ i : ι, y i • h.nodalBasis i := by
  apply h.injective; ext j; classical
  calc
    σ j (h.nodalEquiv.symm y : M) = y j := h.apply_nodalEquiv_symm y j
    _ = ∑ i : ι, y i * if i = j then 1 else 0 := by simp
    _ = ∑ i : ι, y i * σ j (h.nodalBasis i : M) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr fun h' ↦ (hij h').elim, h.apply_nodalBasis_of_ne hij]
    _ = P.nodalEvalMap σ (∑ i : ι, y i • h.nodalBasis i) j := by simp [map_sum]

/-- Uniqueness characterization of the `i`-th dual nodal basis element by its Kronecker delta
values under `σ`. -/
theorem IsUnisolvent.eq_nodalBasis_of_kronecker [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) {i : ι} {q : P}
    (hself : σ i q.val = 1) (hne : ∀ j : ι, i ≠ j → σ j q.val = 0) :
    q = h.nodalBasis i := by
  apply h.injective; ext j
  by_cases hij : i = j
  · subst hij; simpa using hself
  · simp [hne j hij, h.apply_nodalBasis_of_ne hij]

/-- The local nodal interpolation operator `ℐ_{P, σ} : M →ₗ[R] M` associated with a unisolvent
pair `(P, σ)`, sending `v ↦ ∑ i, σ i v • θ_i`. -/
noncomputable def IsUnisolvent.nodalInterpolant [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) : M →ₗ[R] M where
  toFun v := ∑ i : ι, σ i v • (h.nodalBasis i : M)
  map_add' v w := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [map_smul, mul_smul, Finset.smul_sum]

/-- Explicit expansion formula for `Submodule.IsUnisolvent.nodalInterpolant`. -/
theorem IsUnisolvent.nodalInterpolant_def [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (v : M) :
    h.nodalInterpolant v = ∑ i : ι, σ i v • (h.nodalBasis i : M) := rfl

/-- Every nodal interpolant `h.nodalInterpolant v` belongs to `P`. -/
theorem IsUnisolvent.nodalInterpolant_mem [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (v : M) :
    h.nodalInterpolant v ∈ P :=
  sum_mem fun i _ ↦ smul_mem P (σ i v) (h.nodalBasis i).property

/-- **Nodal reproduction**: `σ j (ℐ_{P, σ} v) = σ j v` for every `v : M` and `j : ι`. -/
@[simp]
theorem IsUnisolvent.apply_nodalInterpolant [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (v : M) (j : ι) :
    σ j (h.nodalInterpolant v) = σ j v := by
  classical
  rw [nodalInterpolant_def, map_sum]
  calc
    ∑ i : ι, σ j (σ i v • (h.nodalBasis i : M))
      = ∑ i : ι, σ i v * if i = j then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp
          · rw [ite_eq_right_iff.mpr fun h' ↦ (hij h').elim, h.apply_nodalBasis_of_ne hij]
    _ = σ j v := by simp

/-- **Polynomial reproduction**: `ℐ_{P, σ} p = p` for every `p ∈ P`. -/
@[simp]
theorem IsUnisolvent.nodalInterpolant_of_mem [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) {p : M} (hp : p ∈ P) :
    h.nodalInterpolant p = p :=
  h.eq_of_forall_apply_eq (h.nodalInterpolant_mem p) hp fun j ↦ h.apply_nodalInterpolant p j

/-- **Idempotence**: `ℐ_{P, σ} (ℐ_{P, σ} v) = ℐ_{P, σ} v` for every `v : M`. -/
@[simp]
theorem IsUnisolvent.nodalInterpolant_idem [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (v : M) :
    h.nodalInterpolant (h.nodalInterpolant v) = h.nodalInterpolant v :=
  h.nodalInterpolant_of_mem (h.nodalInterpolant_mem v)

/-- Transport of unisolvency across a linear equivalence `Φ : M ≃ₗ[R] N`. -/
@[simp]
theorem isUnisolvent_map_linearEquiv_iff (P : Submodule R M) (σ : ι → (M →ₗ[R] R))
    (Φ : M ≃ₗ[R] N) :
    (P.map Φ.toLinearMap).IsUnisolvent (fun i ↦ (σ i).comp Φ.symm.toLinearMap) ↔
      P.IsUnisolvent σ := by
  let e : P ≃ₗ[R] P.map Φ.toLinearMap := P.equivMapOfInjective Φ.toLinearMap Φ.injective
  have hcomp :
      ((P.map Φ.toLinearMap).nodalEvalMap fun i ↦ (σ i).comp Φ.symm.toLinearMap) ∘ e =
        P.nodalEvalMap σ := by ext p i; simp [e]
  rw [isUnisolvent_iff, isUnisolvent_iff, ← hcomp]
  exact (Function.Bijective.of_comp_iff _ e.bijective).symm

/-- Forward transport of unisolvency along a linear equivalence `Φ : M ≃ₗ[R] N`. -/
theorem IsUnisolvent.map_linearEquiv {P : Submodule R M} {σ : ι → (M →ₗ[R] R)}
    (h : P.IsUnisolvent σ) (Φ : M ≃ₗ[R] N) :
    (P.map Φ.toLinearMap).IsUnisolvent (fun i ↦ (σ i).comp Φ.symm.toLinearMap) :=
  (isUnisolvent_map_linearEquiv_iff P σ Φ).mpr h

/-- The dual nodal basis of the transported system `(P.map Φ, σ ∘ Φ⁻¹)` is `Φ ∘ θ`. -/
@[simp]
theorem IsUnisolvent.coe_nodalBasis_map_linearEquiv [Finite ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (Φ : M ≃ₗ[R] N) (i : ι) :
    ((h.map_linearEquiv Φ).nodalBasis i : N) = Φ (h.nodalBasis i : M) := by
  have hq : (⟨Φ (h.nodalBasis i : M),
    mem_map_of_mem (h.nodalBasis i).property⟩ : P.map Φ.toLinearMap) =
      (h.map_linearEquiv Φ).nodalBasis i :=
    (h.map_linearEquiv Φ).eq_nodalBasis_of_kronecker (by simp) fun j hij ↦ by
      simpa using h.apply_nodalBasis_of_ne hij
  exact (congrArg Subtype.val hq).symm

/-- The nodal interpolant of the transported system intertwines `Φ : M ≃ₗ[R] N`. -/
theorem IsUnisolvent.nodalInterpolant_map_linearEquiv [Fintype ι] {P : Submodule R M}
    {σ : ι → (M →ₗ[R] R)} (h : P.IsUnisolvent σ) (Φ : M ≃ₗ[R] N) (v : M) :
    (h.map_linearEquiv Φ).nodalInterpolant (Φ v) = Φ (h.nodalInterpolant v) := by
  rw [nodalInterpolant_def, nodalInterpolant_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Φ.symm_apply_apply,
    h.coe_nodalBasis_map_linearEquiv Φ i, map_smul]

end Semiring

section PullbackFun

variable {R X Y ι : Type*} [CommSemiring R]

/-- Pullback submodule `T^*(P) = {v ∘ T | v ∈ P}` in `Y → R` along a bijection `T : Y ≃ X`. -/
def pullbackFun (P : Submodule R (X → R)) (T : Y ≃ X) : Submodule R (Y → R) :=
  P.map (LinearEquiv.funCongrLeft R R T).toLinearMap

/-- Definitional formula for `Submodule.pullbackFun` as image under `LinearEquiv.funCongrLeft`. -/
theorem pullbackFun_def (P : Submodule R (X → R)) (T : Y ≃ X) :
    P.pullbackFun T = P.map (LinearEquiv.funCongrLeft R R T).toLinearMap := rfl

/-- Membership characterization for `Submodule.pullbackFun`: `w ∈ P.pullbackFun T` iff
`w ∘ T.symm ∈ P`. -/
@[simp, grind =]
theorem mem_pullbackFun_iff {P : Submodule R (X → R)} {T : Y ≃ X} {w : Y → R} :
    w ∈ P.pullbackFun T ↔ w ∘ T.symm ∈ P := by
  rw [pullbackFun_def, mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvt : ((LinearEquiv.funCongrLeft R R T).toLinearMap v) ∘ T.symm = v := by ext x; simp
    rwa [hvt]
  · exact fun hw ↦ ⟨w ∘ T.symm, hw, by ext y; simp⟩

/-- **Pullback equivalence of unisolvency** along a bijection `T : Y ≃ X`. -/
@[simp]
theorem isUnisolvent_pullbackFun_iff (P : Submodule R (X → R))
    (σ : ι → ((X → R) →ₗ[R] R)) (T : Y ≃ X) :
    (P.pullbackFun T).IsUnisolvent (fun i ↦ (σ i).pullbackFun T) ↔ P.IsUnisolvent σ := by
  simpa [pullbackFun_def, LinearMap.pullbackFun_def, LinearEquiv.funCongrLeft_symm] using
    isUnisolvent_map_linearEquiv_iff P σ (LinearEquiv.funCongrLeft R R T)

/-- If `(P, σ)` is unisolvent on `X → R`, then `(P.pullbackFun T, σ.pullbackFun T)` is unisolvent
on `Y → R`. -/
theorem IsUnisolvent.pullbackFun {P : Submodule R (X → R)} {σ : ι → ((X → R) →ₗ[R] R)}
    (h : P.IsUnisolvent σ) (T : Y ≃ X) :
    (P.pullbackFun T).IsUnisolvent (fun i ↦ (σ i).pullbackFun T) :=
  (isUnisolvent_pullbackFun_iff P σ T).mpr h

/-- The dual nodal basis of `(P.pullbackFun T, σ.pullbackFun T)` satisfies `θ̂_i = θ_i ∘ T`. -/
@[simp]
theorem IsUnisolvent.coe_nodalBasis_pullbackFun [Finite ι] {P : Submodule R (X → R)}
    {σ : ι → ((X → R) →ₗ[R] R)} (h : P.IsUnisolvent σ) (T : Y ≃ X) (i : ι) :
    ((h.pullbackFun T).nodalBasis i : Y → R) = (h.nodalBasis i : X → R) ∘ T := by
  have hcomp : ((h.nodalBasis i : X → R) ∘ T) ∘ T.symm = (h.nodalBasis i : X → R) := by
    ext x; simp
  have hmem : (h.nodalBasis i : X → R) ∘ T ∈ P.pullbackFun T := by
    rw [mem_pullbackFun_iff, hcomp]; exact (h.nodalBasis i).property
  have hq : (⟨(h.nodalBasis i : X → R) ∘ T, hmem⟩ : P.pullbackFun T) =
      (h.pullbackFun T).nodalBasis i := by
    refine (h.pullbackFun T).eq_nodalBasis_of_kronecker ?_ fun j hij ↦ ?_
    · rw [LinearMap.pullbackFun_comp_apply, h.apply_nodalBasis_self]
    · rw [LinearMap.pullbackFun_comp_apply]; exact h.apply_nodalBasis_of_ne hij
  exact (congrArg Subtype.val hq).symm

/-- **Pullback intertwining of the nodal interpolant**:
`ℐ_{P̂, σ̂}(v ∘ T) = (ℐ_{P, σ} v) ∘ T`. -/
theorem IsUnisolvent.nodalInterpolant_pullbackFun_comp [Fintype ι] {P : Submodule R (X → R)}
    {σ : ι → ((X → R) →ₗ[R] R)} (h : P.IsUnisolvent σ) (T : Y ≃ X) (v : X → R) :
    (h.pullbackFun T).nodalInterpolant (v ∘ T) = (h.nodalInterpolant v) ∘ T := by
  ext y
  rw [nodalInterpolant_def, Function.comp_apply, nodalInterpolant_def, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, LinearMap.pullbackFun_comp_apply,
    h.coe_nodalBasis_pullbackFun T i, Function.comp_apply]

end PullbackFun

section Field

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Any submodule `P` admitting a finite unisolvent nodal family over a field is
finite-dimensional. -/
theorem IsUnisolvent.finite [Finite ι] {P : Submodule K V} {σ : ι → (V →ₗ[K] K)}
    (h : P.IsUnisolvent σ) : Module.Finite K P :=
  Module.Finite.of_basis h.nodalBasis

variable [Fintype ι]

/-- Any submodule `P` admitting a unisolvent family `σ` indexed by `ι` satisfies
`finrank K P = Fintype.card ι`. -/
theorem IsUnisolvent.finrank_eq {P : Submodule K V} {σ : ι → (V →ₗ[K] K)}
    (h : P.IsUnisolvent σ) : finrank K P = Fintype.card ι := by
  rw [h.nodalEquiv.finrank_eq, Module.finrank_pi]

/-- When `finrank K P = Fintype.card ι`, unisolvency of `(P, σ)` is equivalent to injectivity of
`P.nodalEvalMap σ`. -/
theorem isUnisolvent_iff_injective_of_finrank_eq {P : Submodule K V} (σ : ι → (V →ₗ[K] K))
    [Module.Finite K P] (hdim : finrank K P = Fintype.card ι) :
    P.IsUnisolvent σ ↔ Function.Injective (P.nodalEvalMap σ) := by
  have hdim_pi : finrank K P = finrank K (ι → K) := hdim.trans (Module.finrank_pi K).symm
  rw [isUnisolvent_iff, Function.Bijective, and_iff_left_iff_imp]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_pi).mp

/-- **Dimension-matched kernel criterion for unisolvency**: when `finrank K P = Fintype.card ι`,
`(P, σ)` is unisolvent if and only if every `p ∈ P` annihilated by all `σ i` is zero. -/
theorem isUnisolvent_iff_forall_eq_zero {P : Submodule K V} (σ : ι → (V →ₗ[K] K))
    [Module.Finite K P] (hdim : finrank K P = Fintype.card ι) :
    P.IsUnisolvent σ ↔ ∀ p ∈ P, (∀ i : ι, σ i p = 0) → p = 0 := by
  rw [isUnisolvent_iff_injective_of_finrank_eq σ hdim, injective_iff_map_eq_zero]
  exact ⟨fun hinj p hp hzero ↦ congrArg Subtype.val (hinj ⟨p, hp⟩ (funext hzero)),
    fun hzero ⟨p, hp⟩ hp0 ↦ Subtype.ext (hzero p hp fun i ↦ congrFun hp0 i)⟩

/-- **Dual-family criterion for unisolvency**: if `finrank K P = Fintype.card ι` and `P` contains
a family `φ : ι → V` satisfying `σ j (φ i) = δ_{ij}`, then `(P, σ)` is unisolvent. -/
theorem isUnisolvent_of_kronecker {P : Submodule K V} {σ : ι → (V →ₗ[K] K)}
    [Module.Finite K P] (hdim : finrank K P = Fintype.card ι) (φ : ι → V)
    (hmem : ∀ i : ι, φ i ∈ P) (hself : ∀ i : ι, σ i (φ i) = 1)
    (hne : ∀ ⦃i j : ι⦄, i ≠ j → σ j (φ i) = 0) :
    P.IsUnisolvent σ := by
  have hdim_pi : finrank K P = finrank K (ι → K) := hdim.trans (Module.finrank_pi K).symm
  have hsurj : Function.Surjective (P.nodalEvalMap σ) := fun y ↦ by
    refine ⟨∑ i : ι, y i • ⟨φ i, hmem i⟩, funext fun j ↦ ?_⟩
    classical
    calc
      P.nodalEvalMap σ (∑ i : ι, y i • ⟨φ i, hmem i⟩) j
        = ∑ i : ι, y i * σ j (φ i) := by simp [map_sum]
      _ = ∑ i : ι, y i * if i = j then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp [hself]
            · rw [ite_eq_right_iff.mpr fun h' ↦ (hij h').elim, hne hij]
      _ = y j := by simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_pi).mpr hsurj, hsurj⟩

end Field

end Submodule

/-! ### 2. Principal Simplicial Multi-Index Lattice and Polynomial Space Dimension -/

namespace MvPolynomial

/-- The finite set `Λ_{d, k}` of multi-indices `α : Fin d → ℕ` of total degree `∑ j, α j ≤ k`. -/
def principalLatticeFinset (d k : ℕ) : Finset (Fin d → ℕ) :=
  {α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1)) | ∑ j : Fin d, α j ≤ k}

/-- Definitional formula for `MvPolynomial.principalLatticeFinset`. -/
theorem principalLatticeFinset_def (d k : ℕ) :
    principalLatticeFinset d k =
      {α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (k + 1)) | ∑ j : Fin d, α j ≤ k} := rfl

/-- Membership characterization for `MvPolynomial.principalLatticeFinset d k`. -/
@[simp, grind =]
theorem mem_principalLatticeFinset_iff {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ principalLatticeFinset d k ↔ ∑ j : Fin d, α j ≤ k := by
  rw [principalLatticeFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hj : α j ≤ ∑ i : Fin d, α i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The principal simplicial multi-index lattice type
`Λ_{d, k} = {α : Fin d → ℕ // ∑ j, α j ≤ k}`. -/
abbrev PrincipalLattice (d k : ℕ) : Type :=
  {α : Fin d → ℕ // ∑ j : Fin d, α j ≤ k}

/-- Computable `Fintype` structure on `MvPolynomial.PrincipalLattice d k` backed by
`MvPolynomial.principalLatticeFinset d k`. -/
instance instFintypePrincipalLattice (d k : ℕ) : Fintype (PrincipalLattice d k) :=
  Fintype.ofFinset (p := {α : Fin d → ℕ | ∑ j : Fin d, α j ≤ k}) (principalLatticeFinset d k)
    fun _ ↦ mem_principalLatticeFinset_iff

/-- Canonical zero multi-index in `MvPolynomial.PrincipalLattice d k`. -/
instance instInhabitedPrincipalLattice (d k : ℕ) : Inhabited (PrincipalLattice d k) :=
  ⟨⟨0, by simp⟩⟩

/-- Each coordinate `α.1 j` of `α : PrincipalLattice d k` is at most `k`. -/
theorem PrincipalLattice.apply_le {d k : ℕ} (α : PrincipalLattice d k) (j : Fin d) :
    α.val j ≤ k :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.property

/-- The extended barycentric slack multi-index coordinate `α_d := k - ∑ j, α j` associated with
`α : PrincipalLattice d k`. -/
def barycentricSlack {d k : ℕ} (α : PrincipalLattice d k) : ℕ :=
  k - ∑ j : Fin d, α.val j

/-- Definitional formula for `MvPolynomial.barycentricSlack`. -/
theorem barycentricSlack_def {d k : ℕ} (α : PrincipalLattice d k) :
    barycentricSlack α = k - ∑ j : Fin d, α.val j := rfl

/-- Exact multi-index partition identity `(∑ j, α j) + α_d = k`. -/
@[simp, grind =]
theorem sum_add_barycentricSlack {d k : ℕ} (α : PrincipalLattice d k) :
    (∑ j : Fin d, α.val j) + barycentricSlack α = k :=
  Nat.add_sub_of_le α.property

/-- The barycentric slack coordinate `barycentricSlack α` is at most `k`. -/
theorem barycentricSlack_le {d k : ℕ} (α : PrincipalLattice d k) :
    barycentricSlack α ≤ k :=
  Nat.sub_le _ _

private noncomputable def boundedFinsuppEquivPrincipalLattice (d k : ℕ) :
    {s : Fin d →₀ ℕ // s.degree ≤ k} ≃ PrincipalLattice d k :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s ↦ by rw [Finsupp.degree_eq_sum]; rfl

/-- **Dimension of bounded-degree multivariate polynomials**:
`finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) = (d + k).choose k`. -/
theorem finrank_restrictTotalDegree (d k : ℕ) :
    finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) = (d + k).choose k := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, add_comm k d, Nat.choose_symm_add]

/-- **Stars-and-bars cardinality of `PrincipalLattice d k`**:
`Fintype.card (PrincipalLattice d k) = (d + k).choose k`. -/
theorem card_principalLattice (d k : ℕ) :
    Fintype.card (PrincipalLattice d k) = (d + k).choose k := by
  let b : Module.Basis (PrincipalLattice d k) ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :=
    (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ k).reindex
      (boundedFinsuppEquivPrincipalLattice d k)
  rw [← Module.finrank_eq_card_basis b, finrank_restrictTotalDegree]

/-- **Stars-and-bars cardinality of `principalLatticeFinset d k`**:
`(principalLatticeFinset d k).card = (d + k).choose k`. -/
theorem card_principalLatticeFinset (d k : ℕ) :
    (principalLatticeFinset d k).card = (d + k).choose k := by
  rw [← Fintype.card_coe]
  let e : (principalLatticeFinset d k : Type) ≃ PrincipalLattice d k :=
    { toFun := fun α ↦ ⟨α.val, mem_principalLatticeFinset_iff.mp α.property⟩
      invFun := fun α ↦ ⟨α.val, mem_principalLatticeFinset_iff.mpr α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_principalLattice]

/-- Equality of `finrank ℝ (restrictTotalDegree (Fin d) ℝ k)` and
`Fintype.card (PrincipalLattice d k)`. -/
theorem finrank_restrictTotalDegree_eq_card_principalLattice (d k : ℕ) :
    finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) =
      Fintype.card (PrincipalLattice d k) := by
  rw [finrank_restrictTotalDegree, card_principalLattice]

end MvPolynomial

/-! ### 3. Geometric Simplex Principal Lattice Weights and Nodes -/

namespace Affine.Simplex

/-- Barycentric weights on `Fin (d + 1)` associated with `α : MvPolynomial.PrincipalLattice d k`:
equal centroid weights `(d + 1 : ℝ)⁻¹` when `k = 0`, and
`(α_0 / k, ..., α_{d-1} / k, α_d / k)` via `Fin.snoc` when `k ≥ 1`. -/
noncomputable def principalWeights (d k : ℕ)
    (α : MvPolynomial.PrincipalLattice d k) : Fin (d + 1) → ℝ :=
  if k = 0 then fun _ ↦ (d + 1 : ℝ)⁻¹
  else Fin.snoc (fun j : Fin d ↦ (α.val j : ℝ) / (k : ℝ))
    ((MvPolynomial.barycentricSlack α : ℝ) / (k : ℝ))

/-- Definitional formula for `Affine.Simplex.principalWeights`. -/
theorem principalWeights_def (d k : ℕ) (α : MvPolynomial.PrincipalLattice d k) :
    principalWeights d k α =
      if k = 0 then fun _ ↦ (d + 1 : ℝ)⁻¹
      else Fin.snoc (fun j : Fin d ↦ (α.val j : ℝ) / (k : ℝ))
        ((MvPolynomial.barycentricSlack α : ℝ) / (k : ℝ)) := rfl

/-- At degree `k = 0`, every barycentric weight equals the uniform centroid weight `(d + 1)⁻¹`. -/
@[simp, grind =]
theorem principalWeights_zero (d : ℕ) (α : MvPolynomial.PrincipalLattice d 0)
    (i : Fin (d + 1)) :
    principalWeights d 0 α i = (d + 1 : ℝ)⁻¹ := by simp [principalWeights_def]

/-- First `d` barycentric weights `α_j / k` for `0 < k`. -/
theorem principalWeights_castSucc_of_pos {d k : ℕ} (hk : 0 < k)
    (α : MvPolynomial.PrincipalLattice d k) (j : Fin d) :
    principalWeights d k α (Fin.castSucc j) = (α.val j : ℝ) / (k : ℝ) := by
  rw [principalWeights_def, ite_eq_right_iff.mpr fun h ↦ (hk.ne' h).elim, Fin.snoc_castSucc]

/-- Final barycentric weight `α_d / k` for `0 < k`. -/
theorem principalWeights_last_of_pos {d k : ℕ} (hk : 0 < k)
    (α : MvPolynomial.PrincipalLattice d k) :
    principalWeights d k α (Fin.last d) = (MvPolynomial.barycentricSlack α : ℝ) / (k : ℝ) := by
  rw [principalWeights_def, ite_eq_right_iff.mpr fun h ↦ (hk.ne' h).elim, Fin.snoc_last]

/-- Every principal barycentric weight is nonnegative. -/
theorem principalWeights_nonneg {d k : ℕ} (α : MvPolynomial.PrincipalLattice d k)
    (i : Fin (d + 1)) :
    0 ≤ principalWeights d k α i := by
  by_cases hk : k = 0
  · subst hk; rw [principalWeights_zero]; positivity
  · rw [principalWeights_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]; positivity
    · intro j; rw [Fin.snoc_castSucc]; positivity

/-- The principal barycentric weights sum to `1`. -/
@[simp, grind =]
theorem sum_principalWeights {d k : ℕ} (α : MvPolynomial.PrincipalLattice d k) :
    ∑ i : Fin (d + 1), principalWeights d k α i = 1 := by
  by_cases hk : k = 0
  · subst hk
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    simp [principalWeights_zero, mul_inv_cancel₀ hd]
  · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [principalWeights_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_div, ← add_div]
    have hsum : (∑ x : Fin d, (α.val x : ℝ)) + (MvPolynomial.barycentricSlack α : ℝ) = (k : ℝ) := by
      exact_mod_cast MvPolynomial.sum_add_barycentricSlack α
    rw [hsum, div_self hkr]

section TorsorNodes

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- The geometric principal lattice node `x_{S, α} ∈ P` on an affine `d`-simplex `S`, defined as
the affine combination of `S.points` with `Affine.Simplex.principalWeights`. -/
noncomputable def principalNode {d k : ℕ} (S : Affine.Simplex ℝ P d)
    (α : MvPolynomial.PrincipalLattice d k) : P :=
  Finset.univ.affineCombination ℝ S.points (principalWeights d k α)

/-- Definitional formula for `Affine.Simplex.principalNode`. -/
theorem principalNode_def {d k : ℕ} (S : Affine.Simplex ℝ P d)
    (α : MvPolynomial.PrincipalLattice d k) :
    S.principalNode α = Finset.univ.affineCombination ℝ S.points (principalWeights d k α) := rfl

/-- At degree `k = 0`, the unique principal lattice node on `S` is its centroid. -/
@[simp]
theorem principalNode_zero {d : ℕ} (S : Affine.Simplex ℝ P d)
    (α : MvPolynomial.PrincipalLattice d 0) :
    S.principalNode α = S.centroid := by
  rw [principalNode_def, S.centroid_eq_affineCombination]
  congr 1; ext i; simp [Finset.centroidWeights_apply]

/-- Every geometric principal lattice node lies in `S.closedInterior`. -/
theorem principalNode_mem_closedInterior {d k : ℕ} (S : Affine.Simplex ℝ P d)
    (α : MvPolynomial.PrincipalLattice d k) :
    S.principalNode α ∈ S.closedInterior := by
  rw [principalNode_def, S.affineCombination_mem_closedInterior_iff (sum_principalWeights α)]
  refine fun i ↦ ⟨principalWeights_nonneg α i, ?_⟩
  rw [← sum_principalWeights α]
  exact Finset.single_le_sum (fun j _ ↦ principalWeights_nonneg α j) (Finset.mem_univ i)

end TorsorNodes

section VectorSpaceNodes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In a real vector space `E`, `S.principalNode α` equals the linear barycentric combination
`∑ i, principalWeights d k α i • S.points i`. -/
theorem principalNode_eq_sum_smul {d k : ℕ} (S : Affine.Simplex ℝ E d)
    (α : MvPolynomial.PrincipalLattice d k) :
    S.principalNode α = ∑ i : Fin (d + 1), principalWeights d k α i • S.points i :=
  Finset.univ.affineCombination_eq_linear_combination S.points (principalWeights d k α)
    (sum_principalWeights α)

/-- Every geometric principal lattice node on a simplex `S` in a real vector space lies in the
convex hull of its vertices. -/
theorem principalNode_mem_convexHull {d k : ℕ} (S : Affine.Simplex ℝ E d)
    (α : MvPolynomial.PrincipalLattice d k) :
    S.principalNode α ∈ convexHull ℝ (Set.range S.points) := by
  rw [S.convexHull_eq_closedInterior]
  exact S.principalNode_mem_closedInterior α

end VectorSpaceNodes

end Affine.Simplex

/-! ### 4. Newton--Lagrange Basis and Nicolaides--Ciarlet Simplicial Unisolvency -/

namespace MvPolynomial

/-- Linear map `MvPolynomial σ R →ₗ[R] R` evaluating a multivariate polynomial at `x : σ → R`. -/
noncomputable def leval {σ R : Type*} [CommSemiring R] (x : σ → R) :
    MvPolynomial σ R →ₗ[R] R :=
  (aeval x).toLinearMap

/-- Definitional formula for `MvPolynomial.leval`. -/
theorem leval_def {σ R : Type*} [CommSemiring R] (x : σ → R) :
    leval x = (aeval x).toLinearMap := rfl

/-- Applying `MvPolynomial.leval x` to a polynomial `p` evaluates `p` at `x`. -/
@[simp, grind =]
theorem leval_apply {σ R : Type*} [CommSemiring R] (x : σ → R) (p : MvPolynomial σ R) :
    leval x p = eval x p := rfl

/-- The integer grid node `z_α = (α_0, ..., α_{d-1}) ∈ ℝ^d` associated with
`α : PrincipalLattice d k`. -/
def latticeGridNode {d k : ℕ} (α : PrincipalLattice d k) : Fin d → ℝ :=
  fun j ↦ (α.val j : ℝ)

/-- Definitional formula for `MvPolynomial.latticeGridNode`. -/
theorem latticeGridNode_def {d k : ℕ} (α : PrincipalLattice d k) :
    latticeGridNode α = fun j ↦ (α.val j : ℝ) := rfl

/-- Coordinate evaluation of `MvPolynomial.latticeGridNode`: `latticeGridNode α j = α.1 j`. -/
@[simp, grind =]
theorem latticeGridNode_apply {d k : ℕ} (α : PrincipalLattice d k) (j : Fin d) :
    latticeGridNode α j = (α.val j : ℝ) := rfl

/-- Distinct multi-indices in `PrincipalLattice d k` determine distinct integer grid nodes. -/
theorem latticeGridNode_injective (d k : ℕ) :
    Function.Injective (latticeGridNode (d := d) (k := k)) :=
  fun _ _ h ↦ Subtype.ext (_root_.funext fun j ↦ Nat.cast_injective (congrFun h j))

/-- The reference simplex principal lattice node `x̂_α ∈ ℝ^d`: `0` when `k = 0`, and
`(α_0 / k, ..., α_{d-1} / k)` when `k ≥ 1`. -/
noncomputable def refSimplexNode {d k : ℕ} (α : PrincipalLattice d k) : Fin d → ℝ :=
  if k = 0 then 0 else fun j ↦ (α.val j : ℝ) / (k : ℝ)

/-- Definitional formula for `MvPolynomial.refSimplexNode`. -/
theorem refSimplexNode_def {d k : ℕ} (α : PrincipalLattice d k) :
    refSimplexNode α = if k = 0 then 0 else fun j ↦ (α.val j : ℝ) / (k : ℝ) := rfl

/-- At degree `k = 0`, the reference simplex node equals `0`. -/
@[simp, grind =]
theorem refSimplexNode_zero {d : ℕ} (α : PrincipalLattice d 0) :
    refSimplexNode α = 0 := rfl

/-- Coordinate formula `x̂_α j = α_j / k` for `0 < k`. -/
theorem refSimplexNode_apply_of_pos {d k : ℕ} (hk : 0 < k) (α : PrincipalLattice d k)
    (j : Fin d) :
    refSimplexNode α j = (α.val j : ℝ) / (k : ℝ) := by
  rw [refSimplexNode_def, ite_eq_right_iff.mpr fun h ↦ (hk.ne' h).elim]

/-- Scaling `refSimplexNode α` by `(k : ℝ)` recovers `latticeGridNode α` for all `d, k : ℕ`. -/
@[simp, grind =]
theorem smul_refSimplexNode {d k : ℕ} (α : PrincipalLattice d k) :
    (k : ℝ) • refSimplexNode α = latticeGridNode α := by
  ext j
  by_cases hk : k = 0
  · subst hk; simp [Nat.eq_zero_of_le_zero (α.apply_le j)]
  · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [Pi.smul_apply, smul_eq_mul, refSimplexNode_def,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim, latticeGridNode_apply, mul_div_cancel₀ _ hkr]

/-- Every coordinate of `refSimplexNode α` is nonnegative. -/
theorem refSimplexNode_nonneg {d k : ℕ} (α : PrincipalLattice d k) (j : Fin d) :
    0 ≤ refSimplexNode α j := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [refSimplexNode_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; positivity

/-- The coordinates of `refSimplexNode α` sum to at most `1`, placing `refSimplexNode α` in the
unit reference simplex `Δ̂^d`. -/
theorem sum_refSimplexNode_le_one {d k : ℕ} (α : PrincipalLattice d k) :
    ∑ j : Fin d, refSimplexNode α j ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [refSimplexNode_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim, ← Finset.sum_div,
      div_le_one hkp]
    exact_mod_cast α.property

private noncomputable def fallingFactor {d : ℕ} (q : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  ∏ m ∈ Finset.range n, C (((n : ℝ) - (m : ℝ))⁻¹) * (q - C (m : ℝ))

private lemma totalDegree_fallingFactor_le {d : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.totalDegree ≤ 1) (n : ℕ) :
    (fallingFactor q n).totalDegree ≤ n := by
  rw [fallingFactor]
  calc
    (∏ m ∈ Finset.range n, C (((n : ℝ) - (m : ℝ))⁻¹) * (q - C (m : ℝ))).totalDegree
      ≤ ∑ m ∈ Finset.range n,
          (C (((n : ℝ) - (m : ℝ))⁻¹) * (q - C (m : ℝ))).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ _m ∈ Finset.range n, 1 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hC : (C (m : ℝ) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
          rw [totalDegree_C]; exact Nat.zero_le 1
        have hsub : (q - C (m : ℝ)).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le hq hC)
        exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hsub)
    _ = n := by simp

private lemma eval_fallingFactor_self {d : ℕ} {q : MvPolynomial (Fin d) ℝ} {y : Fin d → ℝ}
    {n : ℕ} (hy : eval y q = (n : ℝ)) :
    eval y (fallingFactor q n) = 1 := by
  rw [fallingFactor, map_prod]
  refine Finset.prod_eq_one fun m hm ↦ ?_
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hm)
  simp [hy, inv_mul_cancel₀ (sub_ne_zero.mpr hlt.ne')]

private lemma eval_fallingFactor_of_lt {d : ℕ} {q : MvPolynomial (Fin d) ℝ} {y : Fin d → ℝ}
    {r n : ℕ} (hy : eval y q = (r : ℝ)) (hrn : r < n) :
    eval y (fallingFactor q n) = 0 := by
  rw [fallingFactor, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hrn) (by simp [hy])

/-- The integer-grid Newton--Lagrange basis polynomial `φ̂_α ∈ ℝ[X_0, ..., X_{d-1}]` associated
with `α : PrincipalLattice d k`:
`φ̂_α(y) = (∏_j ∏_{m < α_j} (y_j - m)/(α_j - m)) * ∏_{m < α_d} ((k - ∑_j y_j - m)/(α_d - m))`. -/
noncomputable def simplicialNewtonLagrange {d k : ℕ} (α : PrincipalLattice d k) :
    MvPolynomial (Fin d) ℝ :=
  (∏ j : Fin d,
      ∏ m ∈ Finset.range (α.val j),
        C (((α.val j : ℝ) - (m : ℝ))⁻¹) * (X j - C (m : ℝ))) *
    ∏ m ∈ Finset.range (barycentricSlack α),
      C (((barycentricSlack α : ℝ) - (m : ℝ))⁻¹) *
        (C (k : ℝ) - (∑ j : Fin d, X j) - C (m : ℝ))

/-- Definitional formula for `MvPolynomial.simplicialNewtonLagrange`. -/
theorem simplicialNewtonLagrange_def {d k : ℕ} (α : PrincipalLattice d k) :
    simplicialNewtonLagrange α =
      (∏ j : Fin d,
          ∏ m ∈ Finset.range (α.val j),
            C (((α.val j : ℝ) - (m : ℝ))⁻¹) * (X j - C (m : ℝ))) *
        ∏ m ∈ Finset.range (barycentricSlack α),
          C (((barycentricSlack α : ℝ) - (m : ℝ))⁻¹) *
            (C (k : ℝ) - (∑ j : Fin d, X j) - C (m : ℝ)) := rfl

private lemma simplicialNewtonLagrange_eq_fallingFactor {d k : ℕ} (α : PrincipalLattice d k) :
    simplicialNewtonLagrange α =
      (∏ j : Fin d, fallingFactor (X j) (α.val j)) *
        fallingFactor (C (k : ℝ) - ∑ j : Fin d, X j) (barycentricSlack α) := rfl

/-- At degree `k = 0`, `simplicialNewtonLagrange α = 1`. -/
@[simp]
theorem simplicialNewtonLagrange_zero {d : ℕ} (α : PrincipalLattice d 0) :
    simplicialNewtonLagrange α = 1 := by
  have hα : ∀ j : Fin d, α.val j = 0 := fun j ↦ Nat.eq_zero_of_le_zero (α.apply_le j)
  have hslack : barycentricSlack α = 0 := Nat.eq_zero_of_le_zero (barycentricSlack_le α)
  simp [simplicialNewtonLagrange_def, hα, hslack]

/-- The reference-simplex Lagrange basis polynomial `ℓ̂_α(x) = φ̂_α(k x)` associated with
`α : PrincipalLattice d k`. -/
noncomputable def simplicialRefLagrange {d k : ℕ} (α : PrincipalLattice d k) :
    MvPolynomial (Fin d) ℝ :=
  aeval (fun j : Fin d ↦ C (k : ℝ) * X j) (simplicialNewtonLagrange α)

/-- Definitional formula for `MvPolynomial.simplicialRefLagrange`. -/
theorem simplicialRefLagrange_def {d k : ℕ} (α : PrincipalLattice d k) :
    simplicialRefLagrange α =
      aeval (fun j : Fin d ↦ C (k : ℝ) * X j) (simplicialNewtonLagrange α) := rfl

/-- At degree `k = 0`, `simplicialRefLagrange α = 1`. -/
@[simp]
theorem simplicialRefLagrange_zero {d : ℕ} (α : PrincipalLattice d 0) :
    simplicialRefLagrange α = 1 := by simp [simplicialRefLagrange_def]

/-- Evaluating `simplicialRefLagrange α` at `x` equals evaluating `simplicialNewtonLagrange α` at
`(k : ℝ) • x`. -/
@[simp, grind =]
theorem eval_simplicialRefLagrange {d k : ℕ} (α : PrincipalLattice d k) (x : Fin d → ℝ) :
    eval x (simplicialRefLagrange α) = eval ((k : ℝ) • x) (simplicialNewtonLagrange α) := by
  have heq : (fun i : Fin d ↦ aeval x (C (k : ℝ) * X i)) = (k : ℝ) • x := by
    ext j; simp [aeval_eq_eval]
  rw [simplicialRefLagrange_def, ← aeval_eq_eval, comp_aeval_apply, heq, aeval_eq_eval]

/-- Every Newton--Lagrange polynomial `simplicialNewtonLagrange α` has total degree at most `k`. -/
theorem totalDegree_simplicialNewtonLagrange_le {d k : ℕ} (α : PrincipalLattice d k) :
    (simplicialNewtonLagrange α).totalDegree ≤ k := by
  rw [simplicialNewtonLagrange_eq_fallingFactor]
  have hXle : ∀ j : Fin d, (X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
    fun j ↦ (totalDegree_X j).le
  have hsumX : (∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ hXle j
  have hCk : (C (k : ℝ) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    rw [totalDegree_C]; exact Nat.zero_le 1
  have hslack_aff :
      (C (k : ℝ) - ∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hCk hsumX)
  have hprod :
      (∏ j : Fin d, fallingFactor (X j) (α.val j)).totalDegree ≤ ∑ j : Fin d, α.val j :=
    (totalDegree_finsetProd _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ totalDegree_fallingFactor_le (hXle j) (α.val j)
  calc
    ((∏ j : Fin d, fallingFactor (X j) (α.val j)) *
        fallingFactor (C (k : ℝ) - ∑ j : Fin d, X j) (barycentricSlack α)).totalDegree
      ≤ (∏ j : Fin d, fallingFactor (X j) (α.val j)).totalDegree +
          (fallingFactor (C (k : ℝ) - ∑ j : Fin d, X j) (barycentricSlack α)).totalDegree :=
        totalDegree_mul _ _
    _ ≤ (∑ j : Fin d, α.val j) + barycentricSlack α :=
        add_le_add hprod (totalDegree_fallingFactor_le hslack_aff (barycentricSlack α))
    _ = k := sum_add_barycentricSlack α

/-- Membership of `simplicialNewtonLagrange α` in `MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem simplicialNewtonLagrange_mem_restrictTotalDegree {d k : ℕ}
    (α : PrincipalLattice d k) :
    simplicialNewtonLagrange α ∈ restrictTotalDegree (Fin d) ℝ k :=
  (mem_restrictTotalDegree (Fin d) k _).mpr (totalDegree_simplicialNewtonLagrange_le α)

/-- Membership of `simplicialRefLagrange α` in `MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem simplicialRefLagrange_mem_restrictTotalDegree {d k : ℕ}
    (α : PrincipalLattice d k) :
    simplicialRefLagrange α ∈ restrictTotalDegree (Fin d) ℝ k := by
  refine aeval_mem_restrictTotalDegree (simplicialNewtonLagrange α) (fun j _ ↦ ?_)
    (simplicialNewtonLagrange_mem_restrictTotalDegree α)
  calc
    (C (k : ℝ) * (X j : MvPolynomial (Fin d) ℝ)).totalDegree
      ≤ (C (k : ℝ) : MvPolynomial (Fin d) ℝ).totalDegree +
          (X j : MvPolynomial (Fin d) ℝ).totalDegree := totalDegree_mul _ _
    _ = 0 + 1 := by rw [totalDegree_C, totalDegree_X]
    _ = 1 := zero_add 1

/-- Every reference-simplex Lagrange polynomial `simplicialRefLagrange α` has total degree at
most `k`. -/
theorem totalDegree_simplicialRefLagrange_le {d k : ℕ} (α : PrincipalLattice d k) :
    (simplicialRefLagrange α).totalDegree ≤ k :=
  (mem_restrictTotalDegree (Fin d) k _).mp (simplicialRefLagrange_mem_restrictTotalDegree α)

private lemma eval_slackAffine_latticeGridNode {d k : ℕ} (β : PrincipalLattice d k) :
    eval (latticeGridNode β) (C (k : ℝ) - ∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)) =
      (barycentricSlack β : ℝ) := by
  simp only [map_sub, eval_C, map_sum, eval_X, latticeGridNode_apply, barycentricSlack_def]
  rw [Nat.cast_sub β.property, Nat.cast_sum]

/-- Diagonal Kronecker delta `φ̂_α(z_α) = 1` on `latticeGridNode`. -/
@[simp, grind =]
theorem eval_simplicialNewtonLagrange_self {d k : ℕ} (α : PrincipalLattice d k) :
    eval (latticeGridNode α) (simplicialNewtonLagrange α) = 1 := by
  rw [simplicialNewtonLagrange_eq_fallingFactor, map_mul, map_prod]
  rw [Finset.prod_eq_one fun j _ ↦ eval_fallingFactor_self (by simp),
    eval_fallingFactor_self (eval_slackAffine_latticeGridNode α), mul_one]

/-- Off-diagonal Kronecker delta `φ̂_α(z_β) = 0` for `α ≠ β` on `latticeGridNode`. -/
theorem eval_simplicialNewtonLagrange_of_ne {d k : ℕ} {α β : PrincipalLattice d k}
    (h : α ≠ β) :
    eval (latticeGridNode β) (simplicialNewtonLagrange α) = 0 := by
  rw [simplicialNewtonLagrange_eq_fallingFactor, map_mul]
  by_cases hlt : ∃ j : Fin d, β.val j < α.val j
  · obtain ⟨j, hj⟩ := hlt
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    exact eval_fallingFactor_of_lt (by simp) hj
  · push Not at hlt
    have hne_coord : ∃ j₀ : Fin d, α.val j₀ ≠ β.val j₀ := by
      by_contra hall; push Not at hall
      exact h (Subtype.ext (_root_.funext hall))
    obtain ⟨j₀, hj₀⟩ := hne_coord
    have hsum_lt : ∑ j : Fin d, α.val j < ∑ j : Fin d, β.val j :=
      Finset.sum_lt_sum (fun j _ ↦ hlt j) ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hlt j₀) hj₀⟩
    have hslack_lt : barycentricSlack β < barycentricSlack α := by
      have hβ : ∑ j : Fin d, β.val j ≤ k := β.property
      rw [barycentricSlack_def, barycentricSlack_def]; omega
    rw [eval_fallingFactor_of_lt (eval_slackAffine_latticeGridNode β) hslack_lt, mul_zero]

/-- Combined Kronecker delta formula `φ̂_α(z_β) = δ_{α, β}` on `latticeGridNode`. -/
theorem eval_simplicialNewtonLagrange_latticeGridNode {d k : ℕ}
    (α β : PrincipalLattice d k) :
    eval (latticeGridNode β) (simplicialNewtonLagrange α) = if α = β then 1 else 0 := by
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim, eval_simplicialNewtonLagrange_of_ne h]

/-- Diagonal Kronecker delta `ℓ̂_α(x̂_α) = 1` on `refSimplexNode`. -/
@[grind =]
theorem eval_simplicialRefLagrange_self {d k : ℕ} (α : PrincipalLattice d k) :
    eval (refSimplexNode α) (simplicialRefLagrange α) = 1 := by simp

/-- Off-diagonal Kronecker delta `ℓ̂_α(x̂_β) = 0` for `α ≠ β` on `refSimplexNode`. -/
theorem eval_simplicialRefLagrange_of_ne {d k : ℕ} {α β : PrincipalLattice d k}
    (h : α ≠ β) :
    eval (refSimplexNode β) (simplicialRefLagrange α) = 0 := by
  rw [eval_simplicialRefLagrange, smul_refSimplexNode, eval_simplicialNewtonLagrange_of_ne h]

/-- Combined Kronecker delta formula `ℓ̂_α(x̂_β) = δ_{α, β}` on `refSimplexNode`. -/
theorem eval_simplicialRefLagrange_refSimplexNode {d k : ℕ}
    (α β : PrincipalLattice d k) :
    eval (refSimplexNode β) (simplicialRefLagrange α) = if α = β then 1 else 0 := by
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim, eval_simplicialRefLagrange_of_ne h]

/-- **Nicolaides--Ciarlet unisolvency on the integer lattice**: point evaluation at
`latticeGridNode` over `PrincipalLattice d k` is unisolvent on
`MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem isUnisolvent_restrictTotalDegree_latticeGridNode (d k : ℕ) :
    (restrictTotalDegree (Fin d) ℝ k).IsUnisolvent
      (fun α : PrincipalLattice d k ↦ leval (latticeGridNode α)) :=
  Submodule.isUnisolvent_of_kronecker
    (finrank_restrictTotalDegree_eq_card_principalLattice d k)
    simplicialNewtonLagrange simplicialNewtonLagrange_mem_restrictTotalDegree
    (fun _ ↦ by simp) (fun _ _ h ↦ by simpa using eval_simplicialNewtonLagrange_of_ne h)

/-- The Ciarlet dual nodal basis of `restrictTotalDegree (Fin d) ℝ k` for `latticeGridNode` is
`simplicialNewtonLagrange`. -/
@[simp, grind =]
theorem coe_nodalBasis_restrictTotalDegree_latticeGridNode (d k : ℕ)
    (α : PrincipalLattice d k) :
    ((isUnisolvent_restrictTotalDegree_latticeGridNode d k).nodalBasis α :
        MvPolynomial (Fin d) ℝ) = simplicialNewtonLagrange α := by
  have hq :
      (⟨simplicialNewtonLagrange α, simplicialNewtonLagrange_mem_restrictTotalDegree α⟩ :
          restrictTotalDegree (Fin d) ℝ k) =
        (isUnisolvent_restrictTotalDegree_latticeGridNode d k).nodalBasis α :=
    (isUnisolvent_restrictTotalDegree_latticeGridNode d k).eq_nodalBasis_of_kronecker
      (by simp) fun _ h ↦ by simpa using eval_simplicialNewtonLagrange_of_ne h
  exact (congrArg Subtype.val hq).symm

/-- **Nicolaides--Ciarlet unisolvency on the reference simplex**: point evaluation at
`refSimplexNode` over `PrincipalLattice d k` is unisolvent on
`MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem isUnisolvent_restrictTotalDegree_refSimplexNode (d k : ℕ) :
    (restrictTotalDegree (Fin d) ℝ k).IsUnisolvent
      (fun α : PrincipalLattice d k ↦ leval (refSimplexNode α)) :=
  Submodule.isUnisolvent_of_kronecker
    (finrank_restrictTotalDegree_eq_card_principalLattice d k)
    simplicialRefLagrange simplicialRefLagrange_mem_restrictTotalDegree
    (fun _ ↦ by simp) (fun _ _ h ↦ by simpa using eval_simplicialRefLagrange_of_ne h)

/-- The Ciarlet dual nodal basis of `restrictTotalDegree (Fin d) ℝ k` for `refSimplexNode` is
`simplicialRefLagrange`. -/
@[simp, grind =]
theorem coe_nodalBasis_restrictTotalDegree_refSimplexNode (d k : ℕ)
    (α : PrincipalLattice d k) :
    ((isUnisolvent_restrictTotalDegree_refSimplexNode d k).nodalBasis α :
        MvPolynomial (Fin d) ℝ) = simplicialRefLagrange α := by
  have hq :
      (⟨simplicialRefLagrange α, simplicialRefLagrange_mem_restrictTotalDegree α⟩ :
          restrictTotalDegree (Fin d) ℝ k) =
        (isUnisolvent_restrictTotalDegree_refSimplexNode d k).nodalBasis α :=
    (isUnisolvent_restrictTotalDegree_refSimplexNode d k).eq_nodalBasis_of_kronecker
      (by simp) fun _ h ↦ by simpa using eval_simplicialRefLagrange_of_ne h
  exact (congrArg Subtype.val hq).symm

/-- **Single-node degree-`0` unisolvency**: at `k = 0`, point evaluation at any single point
`x : ι → (Fin d → ℝ)` (`[Unique ι]`) is unisolvent on `restrictTotalDegree (Fin d) ℝ 0`. -/
theorem isUnisolvent_restrictTotalDegree_zero {d : ℕ} {ι : Type*} [Unique ι]
    (x : ι → (Fin d → ℝ)) :
    (restrictTotalDegree (Fin d) ℝ 0).IsUnisolvent (fun i : ι ↦ leval (x i)) := by
  cases nonempty_fintype ι
  have hdim : finrank ℝ (restrictTotalDegree (Fin d) ℝ 0) = Fintype.card ι := by
    rw [finrank_restrictTotalDegree, Nat.choose_zero_right, Fintype.card_unique]
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ restrictTotalDegree (Fin d) ℝ 0 := by
    rw [mem_restrictTotalDegree, totalDegree_one]
  exact Submodule.isUnisolvent_of_kronecker hdim (fun _ ↦ 1) (fun _ ↦ h1)
    (fun _ ↦ by simp) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)

/-- **Lagrange expansion on the integer grid**: every `p ∈ restrictTotalDegree (Fin d) ℝ k`
expands as `p = ∑ α, C (eval (latticeGridNode α) p) * simplicialNewtonLagrange α`. -/
theorem eq_sum_simplicialNewtonLagrange {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin d) ℝ k) :
    p = ∑ α : PrincipalLattice d k,
      C (eval (latticeGridNode α) p) * simplicialNewtonLagrange α := by
  have hrep := (isUnisolvent_restrictTotalDegree_latticeGridNode d k).nodalInterpolant_of_mem hp
  rw [Submodule.IsUnisolvent.nodalInterpolant_def] at hrep
  simpa [smul_eq_C_mul] using hrep.symm

/-- **Unique Lagrange expansion on the integer grid**. -/
theorem existsUnique_eq_sum_simplicialNewtonLagrange {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin d) ℝ k) :
    ∃! c : PrincipalLattice d k → ℝ,
      p = ∑ α : PrincipalLattice d k, C (c α) * simplicialNewtonLagrange α := by
  refine ⟨fun α ↦ eval (latticeGridNode α) p, eq_sum_simplicialNewtonLagrange hp, fun c hc ↦ ?_⟩
  ext β
  have heval := congrArg (eval (latticeGridNode β)) hc
  rw [map_sum] at heval
  calc
    c β = ∑ α : PrincipalLattice d k, c α * if α = β then 1 else 0 := by classical simp
    _ = ∑ α : PrincipalLattice d k,
          eval (latticeGridNode β) (C (c α) * simplicialNewtonLagrange α) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [map_mul, eval_C, eval_simplicialNewtonLagrange_latticeGridNode]
    _ = eval (latticeGridNode β) p := heval.symm

/-- **Lagrange expansion on the reference simplex**: every `p ∈ restrictTotalDegree (Fin d) ℝ k`
expands as `p = ∑ α, C (eval (refSimplexNode α) p) * simplicialRefLagrange α`. -/
theorem eq_sum_simplicialRefLagrange {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin d) ℝ k) :
    p = ∑ α : PrincipalLattice d k,
      C (eval (refSimplexNode α) p) * simplicialRefLagrange α := by
  have hrep := (isUnisolvent_restrictTotalDegree_refSimplexNode d k).nodalInterpolant_of_mem hp
  rw [Submodule.IsUnisolvent.nodalInterpolant_def] at hrep
  simpa [smul_eq_C_mul] using hrep.symm

/-- **Unique Lagrange expansion on the reference simplex**. -/
theorem existsUnique_eq_sum_simplicialRefLagrange {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin d) ℝ k) :
    ∃! c : PrincipalLattice d k → ℝ,
      p = ∑ α : PrincipalLattice d k, C (c α) * simplicialRefLagrange α := by
  refine ⟨fun α ↦ eval (refSimplexNode α) p, eq_sum_simplicialRefLagrange hp, fun c hc ↦ ?_⟩
  ext β
  have heval := congrArg (eval (refSimplexNode β)) hc
  rw [map_sum] at heval
  calc
    c β = ∑ α : PrincipalLattice d k, c α * if α = β then 1 else 0 := by classical simp
    _ = ∑ α : PrincipalLattice d k,
          eval (refSimplexNode β) (C (c α) * simplicialRefLagrange α) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [map_mul, eval_C, eval_simplicialRefLagrange_refSimplexNode]
    _ = eval (refSimplexNode β) p := heval.symm

/-- **Partition of unity for `simplicialNewtonLagrange`**:
`∑ α, simplicialNewtonLagrange α = 1`. -/
@[simp]
theorem sum_simplicialNewtonLagrange (d k : ℕ) :
    ∑ α : PrincipalLattice d k, simplicialNewtonLagrange α = 1 := by
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ restrictTotalDegree (Fin d) ℝ k := by
    rw [mem_restrictTotalDegree, totalDegree_one]; exact Nat.zero_le k
  simpa using (eq_sum_simplicialNewtonLagrange h1).symm

/-- **Partition of unity for `simplicialRefLagrange`**:
`∑ α, simplicialRefLagrange α = 1`. -/
@[simp]
theorem sum_simplicialRefLagrange (d k : ℕ) :
    ∑ α : PrincipalLattice d k, simplicialRefLagrange α = 1 := by
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ restrictTotalDegree (Fin d) ℝ k := by
    rw [mem_restrictTotalDegree, totalDegree_one]; exact Nat.zero_le k
  simpa using (eq_sum_simplicialRefLagrange h1).symm

/-! ### 5. Non-Vacuity and Separation Witnesses on Planar Linear Polynomials -/

/-- **Positive unisolvency witness** on `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`: planar
`P_1` polynomials admit a unisolvent 3-node evaluation system over `PrincipalLattice 2 1`. -/
theorem exists_unisolvent_restrictTotalDegree_fin_two :
    ∃ x : PrincipalLattice 2 1 → (Fin 2 → ℝ),
      (restrictTotalDegree (Fin 2) ℝ 1).IsUnisolvent (fun α ↦ leval (x α)) :=
  ⟨refSimplexNode, isUnisolvent_restrictTotalDegree_refSimplexNode 2 1⟩

/-- **Negative unisolvency witness (repeated nodes)** on
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`: coalescing evaluation nodes destroys unisolvency
even when the number of functionals matches `finrank ℝ (restrictTotalDegree (Fin 2) ℝ 1) = 3`. -/
theorem exists_not_unisolvent_restrictTotalDegree_fin_two :
    ∃ x : PrincipalLattice 2 1 → (Fin 2 → ℝ),
      ¬ (restrictTotalDegree (Fin 2) ℝ 1).IsUnisolvent (fun α ↦ leval (x α)) := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have hx0_mem : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ restrictTotalDegree (Fin 2) ℝ 1 :=
    (mem_restrictTotalDegree (Fin 2) 1 _).mpr (totalDegree_X 0).le
  have heq : (X 0 : MvPolynomial (Fin 2) ℝ) = 0 :=
    h.eq_of_forall_apply_eq hx0_mem (Submodule.zero_mem _) fun _ ↦ by simp
  have hone := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℝ))) heq
  norm_num at hone

/-- **Geometric collinearity obstruction** on `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`:
three pairwise distinct collinear nodes on the `x_0`-axis fail to be unisolvent on planar `P_1`,
showing that affine independence of the simplex vertices is indispensable. -/
theorem exists_injective_not_unisolvent_restrictTotalDegree_fin_two :
    ∃ x : Fin 3 → (Fin 2 → ℝ), Function.Injective x ∧
      ¬ (restrictTotalDegree (Fin 2) ℝ 1).IsUnisolvent (fun i ↦ leval (x i)) := by
  let x : Fin 3 → (Fin 2 → ℝ) := fun i j ↦ if j = 0 then (i.val : ℝ) else 0
  refine ⟨x, fun i₁ i₂ h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    simp only [x, ↓reduceIte, Nat.cast_inj] at h0
    exact Fin.ext h0
  · have hx1_mem : (X 1 : MvPolynomial (Fin 2) ℝ) ∈ restrictTotalDegree (Fin 2) ℝ 1 :=
      (mem_restrictTotalDegree (Fin 2) 1 _).mpr (totalDegree_X 1).le
    have heq : (X 1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      h.eq_of_forall_apply_eq hx1_mem (Submodule.zero_mem _) fun i ↦ by simp [x]
    have hone := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℝ))) heq
    norm_num at hone

end MvPolynomial

end
