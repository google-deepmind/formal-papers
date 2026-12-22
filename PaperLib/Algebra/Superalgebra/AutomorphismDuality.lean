/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import PaperLib.RingTheory.GradedAlgebra.Equiv

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Superalgebra Automorphism Duality, Exterior Anticommutation Extensions, and Infinite-Rank Centers

This module establishes three foundational results connecting `ZMod 2`-gradings, parity
involutions, and exterior algebras, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Superalgebra–automorphism duality when `2` is invertible**: every involutive `R`-algebra
   automorphism `φ : A ≃ₐ[R] A` equips `A` with an internal `R`-superalgebra structure
   `gradedAlgebraInvolutionGrading hφ` on its `±1`-eigenspace grading `involutionGrading`,
   mutually inverse to `parityInvolutionAlgEquiv`; `φ`-equivariant `R`-algebra isomorphisms upgrade
   to graded algebra equivalences (`gradedAlgEquivOfConj`), graded algebra equivalences intertwine
   parity involutions (`conj_of_gradedAlgEquiv`), and `ZMod 2`-homogeneous submodules are
   characterized by `W = (W ⊓ ℳ 0) ⊔ (W ⊓ ℳ 1)` (`isHomogeneous_submodule_iff_sup_inf`,
   `isHomogeneous_gradedAlgebra_iff_sup_inf`).
2. **Exterior algebra anticommutation extensions and basis-bijection automorphisms**: when `2` is
   invertible, any family `f : ι → A` of pairwise anticommuting elements
   (`f i * f j + f j * f i = 0`) indexed by a basis `b : Module.Basis ι R M` extends uniquely to
   an `R`-algebra homomorphism `ExteriorAlgebra.liftOfAntiComm`, and the canonical sorted basis
   extension `ExteriorAlgebra.linearExtendOfBasis` is an `R`-algebra homomorphism if and only if
   `f` pairwise anticommutes (`ExteriorAlgebra.isAlgHom_linearExtendOfBasis_iff`,
   `ExteriorAlgebra.mul_linearExtendOfBasis_iff`). Any basis bijection `e : ι ≃ ι'` induces
   algebra and graded superalgebra equivalences `ExteriorAlgebra.mapBasisEquiv` and
   `ExteriorAlgebra.gradedMapBasisEquiv`.
3. **Center of an infinite-rank exterior algebra**: when `2` is invertible and `M` admits an
   infinite basis `b : Module.Basis ι R M`, the center of `ExteriorAlgebra R M` coincides exactly
   with its even subalgebra `CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0`
   (`ExteriorAlgebra.mem_center_iff_mem_evenOdd_zero_of_infinite`,
   `ExteriorAlgebra.center_eq_even_of_infinite`), specialized to `ExteriorAlgebra ℚ (ℕ →₀ ℚ)` and
   contrasted with the nonzero central odd volume element on `ExteriorAlgebra ℚ (Fin 3 → ℚ)`
   showing `[Infinite ι]` is sharp.

## Main definitions

- `Superalgebra.gradedAlgebraInvolutionGrading`: `GradedAlgebra` instance on `involutionGrading`
  for an involutive `R`-algebra automorphism when `2` is invertible.
- `Superalgebra.gradedAlgEquivOfConj`: graded `R`-algebra equivalence induced by an involution-
  intertwining `R`-algebra isomorphism.
- `ExteriorAlgebra.liftOfAntiComm`: algebra homomorphism lift from pairwise anticommuting values on
  a basis when `2` is invertible.
- `ExteriorAlgebra.linearExtendOfBasis`: sorted `R`-linear extension along the exterior basis
  attached to a linearly ordered basis.
- `ExteriorAlgebra.mapBasisEquiv`, `ExteriorAlgebra.gradedMapBasisEquiv`: `R`-algebra and graded
  `R`-superalgebra equivalences induced by a bijection of bases.

## Main results

- `Superalgebra.involutionGrading_parityInvolution`,
  `Superalgebra.parityInvolution_involutionGrading_algEquiv`: inverse correspondence between
  `ZMod 2`-gradings and involutive `R`-algebra automorphisms.
- `Superalgebra.map_mem_involutionGrading_of_conj`, `Superalgebra.conj_of_gradedAlgEquiv`:
  eigenspace preservation and parity intertwining of graded algebra equivalences.
- `Superalgebra.isHomogeneous_submodule_iff_sup_inf`,
  `Superalgebra.isHomogeneous_gradedAlgebra_iff_sup_inf`: splitting characterization of
  `ZMod 2`-homogeneous submodules.
- `ExteriorAlgebra.constr_mul_self_eq_zero_of_antiComm`, `ExteriorAlgebra.hom_ext_basis`,
  `ExteriorAlgebra.isAlgHom_linearExtendOfBasis_iff`,
  `ExteriorAlgebra.mul_linearExtendOfBasis_iff`: square-zero linear extension, basis-generator
  extensionality, and anticommutation characterization of multiplicativity.
- `ExteriorAlgebra.map_mem_evenOdd`: parity preservation of `ExteriorAlgebra.map`.
- `ExteriorAlgebra.mem_center_iff_mem_evenOdd_zero_of_infinite`,
  `ExteriorAlgebra.center_eq_even_of_infinite`,
  `ExteriorAlgebra.center_exteriorAlgebra_nat_finsupp_rat_eq`,
  `ExteriorAlgebra.exists_odd_mem_center_fin_three_rat`,
  `ExteriorAlgebra.exists_mem_center_notMem_evenOdd_zero_fin_three_rat`: center characterization in
  infinite rank, specialization to `ExteriorAlgebra ℚ (ℕ →₀ ℚ)`, and rank-three odd central
  volume counterexample over `ℚ`.

## References

- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Mathematics **716**,
  Springer, 1979, `doi:10.1007/bfb0070929`.
- N. Bourbaki, *Algebra I: Chapters 1–3*, Springer, 1998, `ISBN 3-540-64243-9`.
- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics **11**, American Mathematical Society, 2004, `doi:10.1090/cln/011`.
* Alan Guimarães, *Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann
  algebra: a survey*, arXiv:2508.15628 (2025) (source licensed under CC BY 4.0).

## Tags

superalgebra, parity involution, exterior algebra, anticommutation, center, graded equivalence
-/

public section

open scoped GradedAlgebra

namespace Superalgebra

/-! ### Duality between `ZMod 2`-gradings and involutive algebra automorphisms -/

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` intertwining two involutive `R`-algebra
automorphisms `φA` and `φB` maps `involutionGrading φA.toLinearMap i` into
`involutionGrading φB.toLinearMap i`. -/
theorem map_mem_involutionGrading_of_conj {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {φA : A ≃ₐ[R] A} {φB : B ≃ₐ[R] B} (e : A ≃ₐ[R] B)
    (hconj : ∀ x, φB (e x) = e (φA x)) {i : ZMod 2} {x : A}
    (hx : x ∈ involutionGrading φA.toLinearMap i) :
    e x ∈ involutionGrading φB.toLinearMap i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply] at hx ⊢
    rw [hconj, hx]
  · rw [mem_involutionGrading_one_iff, AlgEquiv.toLinearMap_apply] at hx ⊢
    rw [hconj, hx, map_neg]

section AutomorphismDuality
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

/-- When `2` is invertible in `R`, any involutive `R`-algebra automorphism `φ : A ≃ₐ[R] A` induces
an internal `R`-superalgebra structure `GradedAlgebra (involutionGrading φ.toLinearMap)` on its
`±1`-eigenspaces, extending `decompositionInvolutionGrading`. -/
@[expose, instance_reducible]
def gradedAlgebraInvolutionGrading {φ : A ≃ₐ[R] A} (hφ : ∀ x, φ (φ x) = x) :
    GradedAlgebra (involutionGrading φ.toLinearMap) :=
  { decompositionInvolutionGrading (LinearMap.ext hφ) with
    one_mem := by
      rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply, map_one]
    mul_mem := fun {i j a b} ha hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add]
        rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply] at ha hb ⊢
        rw [map_mul, ha, hb]
      · rw [zero_add]
        rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply] at ha
        rw [mem_involutionGrading_one_iff, AlgEquiv.toLinearMap_apply] at hb ⊢
        rw [map_mul, ha, hb, mul_neg]
      · rw [add_zero]
        rw [mem_involutionGrading_one_iff, AlgEquiv.toLinearMap_apply] at ha ⊢
        rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply] at hb
        rw [map_mul, ha, hb, neg_mul]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply]
        rw [mem_involutionGrading_one_iff, AlgEquiv.toLinearMap_apply] at ha hb
        rw [map_mul, ha, hb, neg_mul_neg] }

/-- Taking the `±1`-eigenspace grading of the parity involution `parityInvolutionAlgEquiv 𝒜`
recovers the original `ZMod 2`-grading `𝒜` when `2` is invertible in `R`. -/
theorem involutionGrading_parityInvolution (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    involutionGrading (parityInvolutionAlgEquiv 𝒜).toLinearMap = 𝒜 := by
  funext i
  ext x
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_involutionGrading_zero_iff, AlgEquiv.toLinearMap_apply,
      parityInvolutionAlgEquiv_apply, ← mem_zero_iff_parityInvolution_eq_self]
  · rw [mem_involutionGrading_one_iff, AlgEquiv.toLinearMap_apply,
      parityInvolutionAlgEquiv_apply, ← mem_one_iff_parityInvolution_eq_neg]

/-- Taking the parity involution automorphism of `involutionGrading φ.toLinearMap` recovers the
original involutive `R`-algebra automorphism `φ`. -/
theorem parityInvolution_involutionGrading_algEquiv {φ : A ≃ₐ[R] A} (hφ : ∀ x, φ (φ x) = x) :
    let _ := gradedAlgebraInvolutionGrading hφ
    parityInvolutionAlgEquiv (involutionGrading φ.toLinearMap) = φ := by
  let _ := gradedAlgebraInvolutionGrading hφ
  ext x
  rw [parityInvolutionAlgEquiv_apply,
    parityInvolution_involutionGrading_eq (LinearMap.ext hφ), AlgEquiv.toLinearMap_apply]

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` intertwining two involutive `R`-algebra
automorphisms `φA` and `φB` lifts to a graded `R`-algebra equivalence between their `±1`-eigenspace
gradings when `2` is invertible in `R`. -/
@[expose]
def gradedAlgEquivOfConj {B : Type*} [Ring B] [Algebra R B]
    {φA : A ≃ₐ[R] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[R] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[R] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInvolutionGrading hφA
    let _ := gradedAlgebraInvolutionGrading hφB
    (involutionGrading φA.toLinearMap) ≃ₐᵍ[R] (involutionGrading φB.toLinearMap) :=
  let _ := gradedAlgebraInvolutionGrading hφA
  let _ := gradedAlgebraInvolutionGrading hφB
  { e, e.toAlgHom with
    map_mem := fun {_ _} hx ↦ map_mem_involutionGrading_of_conj e hconj hx }

/-- Definitional unfolding of `gradedAlgEquivOfConj`. -/
theorem gradedAlgEquivOfConj_def {B : Type*} [Ring B] [Algebra R B]
    {φA : A ≃ₐ[R] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[R] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[R] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInvolutionGrading hφA
    let _ := gradedAlgebraInvolutionGrading hφB
    gradedAlgEquivOfConj hφA hφB e hconj =
      { e, e.toAlgHom with
        map_mem := fun {_ _} hx ↦ map_mem_involutionGrading_of_conj e hconj hx } := rfl

/-- Pointwise evaluation of `gradedAlgEquivOfConj` agrees with `e`. -/
@[simp, grind =]
theorem gradedAlgEquivOfConj_apply {B : Type*} [Ring B] [Algebra R B]
    {φA : A ≃ₐ[R] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[R] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[R] B) (hconj : ∀ x, φB (e x) = e (φA x)) (x : A) :
    gradedAlgEquivOfConj hφA hφB e hconj x = e x := rfl

/-- Pointwise evaluation of the inverse of `gradedAlgEquivOfConj` agrees with `e.symm`. -/
theorem gradedAlgEquivOfConj_symm_apply {B : Type*} [Ring B] [Algebra R B]
    {φA : A ≃ₐ[R] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[R] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[R] B) (hconj : ∀ x, φB (e x) = e (φA x)) (y : B) :
    let _ := gradedAlgebraInvolutionGrading hφA
    let _ := gradedAlgebraInvolutionGrading hφB
    GradedAlgEquiv.symm (gradedAlgEquivOfConj hφA hφB e hconj) y = e.symm y := rfl

/-- The underlying `R`-algebra equivalence of `gradedAlgEquivOfConj` is `e`. -/
theorem gradedAlgEquivOfConj_toAlgEquiv {B : Type*} [Ring B] [Algebra R B]
    {φA : A ≃ₐ[R] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[R] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[R] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInvolutionGrading hφA
    let _ := gradedAlgebraInvolutionGrading hφB
    (gradedAlgEquivOfConj hφA hφB e hconj).toAlgEquiv = e := rfl

end AutomorphismDuality

/-- Every graded `R`-algebra equivalence `e : 𝒜 ≃ₐᵍ[R] ℬ` between `ZMod 2`-graded `R`-algebras
intertwines their canonical parity involution automorphisms `parityInvolutionAlgEquiv`. -/
theorem conj_of_gradedAlgEquiv {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[R] ℬ) (x : A) :
    parityInvolutionAlgEquiv ℬ (e x) = e (parityInvolutionAlgEquiv 𝒜 x) := by
  rw [parityInvolutionAlgEquiv_apply, parityInvolutionAlgEquiv_apply,
    parityInvolution_apply, parityInvolution_apply, map_sub,
    proj_apply, proj_apply, proj_apply, proj_apply,
    e.map_directSumDecompose, e.map_directSumDecompose]

/-! ### Homogeneous submodules via even-odd splitting -/

/-- A submodule `W` of an `R`-superspace `M = ℳ 0 ⊕ ℳ 1` is invariant under the homogeneous
projections `proj ℳ 0` and `proj ℳ 1` if and only if `W = (W ⊓ ℳ 0) ⊔ (W ⊓ ℳ 1)`. -/
theorem isHomogeneous_submodule_iff_sup_inf {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (W : Submodule R M) :
    (∀ d : ZMod 2, ∀ x ∈ W, proj ℳ d x ∈ W) ↔ (W ⊓ ℳ 0) ⊔ (W ⊓ ℳ 1) = W := by
  refine ⟨fun h ↦ le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_, fun h d x hx ↦ ?_⟩
  · rw [← proj_zero_add_proj_one ℳ x]
    exact Submodule.add_mem_sup ⟨h 0 x hx, proj_mem ℳ 0 x⟩ ⟨h 1 x hx, proj_mem ℳ 1 x⟩
  · rw [← h] at hx
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [proj_of_mem_same ℳ hx₀.2, proj_of_mem_ne ℳ hx₁.2 (by decide), add_zero]
      exact hx₀.1
    · rw [proj_of_mem_ne ℳ hx₀.2 (by decide), proj_of_mem_same ℳ hx₁.2, zero_add]
      exact hx₁.1

/-- An `R`-submodule `W` of a `ZMod 2`-graded `R`-algebra `(A, 𝒜)` is
`DirectSum.SetLike.IsHomogeneous` if and only if `W = (W ⊓ 𝒜 0) ⊔ (W ⊓ 𝒜 1)`. -/
theorem isHomogeneous_gradedAlgebra_iff_sup_inf {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (W : Submodule R A) :
    DirectSum.SetLike.IsHomogeneous 𝒜 W ↔ (W ⊓ 𝒜 0) ⊔ (W ⊓ 𝒜 1) = W := by
  rw [← isHomogeneous_submodule_iff_sup_inf 𝒜 W]
  exact ⟨fun h d x hx ↦ by rw [proj_apply]; exact h d hx,
    fun h d x hx ↦ by rw [← proj_apply]; exact h d x hx⟩

end Superalgebra

namespace ExteriorAlgebra

private lemma eq_zero_of_add_self_eq_zero {R M : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommMonoid M] [Module R M] {x : M} (hx : x + x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rwa [two_smul]
  calc
    x = (1 : R) • x := (one_smul R x).symm
    _ = (⅟(2 : R) * (2 : R)) • x := by rw [invOf_mul_self]
    _ = ⅟(2 : R) • ((2 : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-! ### Anticommutation lifting and sorted linear extension along a basis -/

section AntiCommLift
variable {R M A ι : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  (b : Module.Basis ι R M) [Semiring A] [Algebra R A]

/-- When `2` is invertible in `R` and `f : ι → A` pairwise anticommutes
(`f i * f j + f j * f i = 0`), the linear extension `b.constr R f : M →ₗ[R] A` satisfies
`b.constr R f m * b.constr R f m = 0` for every `m : M`. -/
theorem constr_mul_self_eq_zero_of_antiComm (f : ι → A)
    (hf : ∀ i j, f i * f j + f j * f i = 0) (m : M) :
    b.constr R f m * b.constr R f m = 0 := by
  classical
  set s := (b.repr m).support
  set c := b.repr m
  have hval : b.constr R f m = ∑ i ∈ s, c i • f i := by
    rw [b.constr_apply]
    rfl
  set S : A := b.constr R f m * b.constr R f m
  have hS : S = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) • (f i * f j) := by
    calc
      S = (∑ i ∈ s, c i • f i) * (∑ j ∈ s, c j • f j) := by rw [← hval]
      _ = ∑ i ∈ s, (c i • f i) * (∑ j ∈ s, c j • f j) := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) • (f i * f j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm (c i) (f i) (c j) (f j)
  have hadd : S + S = 0 := by
    calc
      S + S = (∑ i ∈ s, ∑ j ∈ s, (c i * c j) • (f i * f j)) +
          (∑ j ∈ s, ∑ i ∈ s, (c j * c i) • (f j * f i)) := by rw [hS]
      _ = (∑ i ∈ s, ∑ j ∈ s, (c i * c j) • (f i * f j)) +
          (∑ i ∈ s, ∑ j ∈ s, (c j * c i) • (f j * f i)) := by rw [Finset.sum_comm]
      _ = ∑ i ∈ s, ∑ j ∈ s, ((c i * c j) • (f i * f j) + (c j * c i) • (f j * f i)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) • (f i * f j + f j * f i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm (c j) (c i), ← smul_add]
      _ = 0 := by
          simp only [hf, smul_zero, Finset.sum_const_zero]
  exact eq_zero_of_add_self_eq_zero (R := R) hadd

/-- When `2` is invertible in `R`, any family `f : ι → A` of pairwise anticommuting elements
indexed by a basis `b : Module.Basis ι R M` lifts uniquely to an `R`-algebra homomorphism
`ExteriorAlgebra R M →ₐ[R] A` sending `ExteriorAlgebra.ι R (b i)` to `f i`. -/
@[expose]
noncomputable def liftOfAntiComm (f : ι → A)
    (hf : ∀ i j, f i * f j + f j * f i = 0) :
    ExteriorAlgebra R M →ₐ[R] A :=
  ExteriorAlgebra.lift R ⟨b.constr R f, constr_mul_self_eq_zero_of_antiComm b f hf⟩

/-- Definitional unfolding of `liftOfAntiComm`. -/
theorem liftOfAntiComm_def (f : ι → A) (hf : ∀ i j, f i * f j + f j * f i = 0) :
    liftOfAntiComm b f hf =
      ExteriorAlgebra.lift R ⟨b.constr R f, constr_mul_self_eq_zero_of_antiComm b f hf⟩ := rfl

/-- Evaluation of `liftOfAntiComm` on a basis generator `ExteriorAlgebra.ι R (b i)`. -/
@[simp, grind =]
theorem liftOfAntiComm_ι (f : ι → A) (hf : ∀ i j, f i * f j + f j * f i = 0) (i : ι) :
    liftOfAntiComm b f hf (_root_.ExteriorAlgebra.ι R (b i)) = f i := by
  rw [liftOfAntiComm_def, ExteriorAlgebra.lift_ι_apply, b.constr_basis]

end AntiCommLift

/-- Two `R`-algebra homomorphisms out of `ExteriorAlgebra R M` coincide if they agree on
`ExteriorAlgebra.ι R (b i)` for every index `i` of a basis `b : Module.Basis ι R M`. -/
theorem hom_ext_basis {R M A ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) [Semiring A] [Algebra R A]
    {f g : ExteriorAlgebra R M →ₐ[R] A}
    (h : ∀ i, f (_root_.ExteriorAlgebra.ι R (b i)) = g (_root_.ExteriorAlgebra.ι R (b i))) :
    f = g :=
  ExteriorAlgebra.hom_ext <| b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact h i

section LinearExtend
variable {R M A ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (b : Module.Basis ι R M) [Semiring A] [Algebra R A]

/-- The `R`-linear map `ExteriorAlgebra R M →ₗ[R] A` extending a family `f : ι → A` by sending
each exterior basis element `b.ExteriorAlgebra s` to `((s.sort (· ≤ ·)).map f).prod`. -/
@[expose]
noncomputable def linearExtendOfBasis (f : ι → A) : ExteriorAlgebra R M →ₗ[R] A :=
  b.ExteriorAlgebra.constr R fun s ↦ ((s.sort (· ≤ ·)).map f).prod

/-- Definitional unfolding of `linearExtendOfBasis`. -/
theorem linearExtendOfBasis_def (f : ι → A) :
    linearExtendOfBasis b f =
      b.ExteriorAlgebra.constr R fun s ↦ ((s.sort (· ≤ ·)).map f).prod := rfl

/-- Evaluation of `linearExtendOfBasis` on an exterior basis element `b.ExteriorAlgebra s`. -/
@[simp, grind =]
theorem linearExtendOfBasis_basis (f : ι → A) (s : Finset ι) :
    linearExtendOfBasis b f (b.ExteriorAlgebra s) = ((s.sort (· ≤ ·)).map f).prod :=
  b.ExteriorAlgebra.constr_basis R _ s

/-- `linearExtendOfBasis` sends `1 : ExteriorAlgebra R M` to `1 : A`. -/
@[simp, grind =]
theorem linearExtendOfBasis_one (f : ι → A) : linearExtendOfBasis b f 1 = 1 := by
  have h0 : b.ExteriorAlgebra ∅ = 1 := by
    rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_empty, List.map_nil, List.map_nil,
      List.prod_nil]
  rw [← h0, linearExtendOfBasis_basis, Finset.sort_empty, List.map_nil, List.prod_nil]

/-- Evaluation of `linearExtendOfBasis` on a basis generator `ExteriorAlgebra.ι R (b i)`. -/
@[simp, grind =]
theorem linearExtendOfBasis_ι (f : ι → A) (i : ι) :
    linearExtendOfBasis b f (_root_.ExteriorAlgebra.ι R (b i)) = f i := by
  have h1 : b.ExteriorAlgebra {i} = _root_.ExteriorAlgebra.ι R (b i) := by
    rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_singleton, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← h1, linearExtendOfBasis_basis, Finset.sort_singleton, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

/-- When `2` is invertible in `R`, the sorted linear extension `linearExtendOfBasis b f` is the
underlying linear map of an `R`-algebra homomorphism `ExteriorAlgebra R M →ₐ[R] A` if and only if
the target family `f` pairwise anticommutes (`f i * f j + f j * f i = 0`). -/
theorem isAlgHom_linearExtendOfBasis_iff [Invertible (2 : R)] (f : ι → A) :
    (∃ g : ExteriorAlgebra R M →ₐ[R] A, g.toLinearMap = linearExtendOfBasis b f) ↔
      ∀ i j, f i * f j + f j * f i = 0 := by
  refine ⟨fun ⟨g, hg⟩ i j ↦ ?_, fun hf ↦ ⟨liftOfAntiComm b f hf, ?_⟩⟩
  · have hi : g (_root_.ExteriorAlgebra.ι R (b i)) = f i := by
      rw [← AlgHom.toLinearMap_apply, hg, linearExtendOfBasis_ι]
    have hj : g (_root_.ExteriorAlgebra.ι R (b j)) = f j := by
      rw [← AlgHom.toLinearMap_apply, hg, linearExtendOfBasis_ι]
    rw [← hi, ← hj, ← map_mul g, ← map_mul g, ← map_add g, ExteriorAlgebra.ι_add_mul_swap,
      map_zero]
  · refine b.ExteriorAlgebra.ext fun s ↦ ?_
    rw [AlgHom.toLinearMap_apply, linearExtendOfBasis_basis, b.exteriorAlgebra_eq_prod_map_sort,
      map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    exact liftOfAntiComm_ι b f hf i

/-- When `2` is invertible in `R`, `linearExtendOfBasis b f` preserves multiplication on all pairs
of elements of `ExteriorAlgebra R M` if and only if `f` pairwise anticommutes. -/
theorem mul_linearExtendOfBasis_iff [Invertible (2 : R)] (f : ι → A) :
    (∀ x y, linearExtendOfBasis b f (x * y) =
        linearExtendOfBasis b f x * linearExtendOfBasis b f y) ↔
      ∀ i j, f i * f j + f j * f i = 0 := by
  refine ⟨fun hmul ↦ ?_, fun hf x y ↦ ?_⟩
  · exact (isAlgHom_linearExtendOfBasis_iff b f).mp
      ⟨AlgHom.ofLinearMap (linearExtendOfBasis b f) (linearExtendOfBasis_one b f) hmul, rfl⟩
  · obtain ⟨g, hg⟩ := (isAlgHom_linearExtendOfBasis_iff b f).mpr hf
    rw [← hg, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      map_mul]

end LinearExtend

section BasisBijectionEquiv
variable {R M N ι ι' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Every `R`-linear map `f : M →ₗ[R] N` induces a parity-preserving exterior algebra homomorphism
`ExteriorAlgebra.map f` with respect to `CliffordAlgebra.evenOdd`. -/
theorem map_mem_evenOdd (f : M →ₗ[R] N) {i : ZMod 2} {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i) :
    ExteriorAlgebra.map f x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R N) i := by
  have h11 : ∀ c : ZMod 2, (1 : ZMod 2) + (1 + c) = c := by decide
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ r
    · obtain ⟨m, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [ExteriorAlgebra.map_apply_ι]
      exact CliffordAlgebra.ι_mem_evenOdd_one _ (f m)
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    change ExteriorAlgebra.map f (_root_.ExteriorAlgebra.ι R m₁ *
      _root_.ExteriorAlgebra.ι R m₂ * x) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R N) i
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, mul_assoc,
      ← h11 i]
    exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (f m₁))
      (SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (f m₂)) ih)

/-- The `R`-algebra isomorphism `ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N` induced by a
bijection `e : ι ≃ ι'` between bases `b : Module.Basis ι R M` and `b' : Module.Basis ι' R N`. -/
@[expose]
noncomputable def mapBasisEquiv (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.map (b.equiv b' e).toLinearMap)
    (ExteriorAlgebra.map (b.equiv b' e).symm.toLinearMap)
    (by
      ext m
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply,
        LinearMap.comp_apply, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply])
    (by
      ext m
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply,
        LinearMap.comp_apply, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply])

/-- Definitional unfolding of `mapBasisEquiv`. -/
theorem mapBasisEquiv_def (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (e : ι ≃ ι') :
    mapBasisEquiv b b' e =
      AlgEquiv.ofAlgHom
        (ExteriorAlgebra.map (b.equiv b' e).toLinearMap)
        (ExteriorAlgebra.map (b.equiv b' e).symm.toLinearMap)
        (by
          ext m
          simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply,
            LinearMap.comp_apply, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply])
        (by
          ext m
          simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.toLinearMap_apply,
            LinearMap.comp_apply, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply]) := rfl

/-- Pointwise evaluation of `mapBasisEquiv` agrees with `ExteriorAlgebra.map (b.equiv b' e)`. -/
theorem mapBasisEquiv_apply (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (e : ι ≃ ι')
    (x : ExteriorAlgebra R M) :
    mapBasisEquiv b b' e x = ExteriorAlgebra.map (b.equiv b' e).toLinearMap x := rfl

/-- Action of `mapBasisEquiv` on a basis generator `ExteriorAlgebra.ι R (b i)`. -/
@[simp, grind =]
theorem mapBasisEquiv_ι (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (e : ι ≃ ι')
    (i : ι) :
    mapBasisEquiv b b' e (_root_.ExteriorAlgebra.ι R (b i)) =
      _root_.ExteriorAlgebra.ι R (b' (e i)) := by
  rw [mapBasisEquiv_apply, ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap, b.equiv_apply]

/-- The inverse of `mapBasisEquiv b b' e` is `mapBasisEquiv b' b e.symm`. -/
@[simp, grind =]
theorem mapBasisEquiv_symm (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (e : ι ≃ ι') :
    (mapBasisEquiv b b' e).symm = mapBasisEquiv b' b e.symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact hom_ext_basis b' fun j ↦ by
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_eq]
    change _ = mapBasisEquiv b b' e (mapBasisEquiv b' b e.symm (_root_.ExteriorAlgebra.ι R (b' j)))
    rw [mapBasisEquiv_ι, mapBasisEquiv_ι, Equiv.apply_symm_apply]

/-- `mapBasisEquiv` sends the identity equivalence on `ι` to `AlgEquiv.refl`. -/
@[simp, grind =]
theorem mapBasisEquiv_refl (b : Module.Basis ι R M) :
    mapBasisEquiv b b (Equiv.refl ι) = AlgEquiv.refl (R := R) (A₁ := ExteriorAlgebra R M) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact hom_ext_basis b fun i ↦ by
    rw [AlgEquiv.coe_toAlgHom, mapBasisEquiv_ι, Equiv.refl_apply]
    rfl

/-- `mapBasisEquiv` respects composition of basis bijections. -/
theorem mapBasisEquiv_trans {P ι'' : Type*} [AddCommGroup P] [Module R P]
    (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (b'' : Module.Basis ι'' R P)
    (e : ι ≃ ι') (e' : ι' ≃ ι'') :
    (mapBasisEquiv b b' e).trans (mapBasisEquiv b' b'' e') =
      mapBasisEquiv b b'' (e.trans e') := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact hom_ext_basis b fun i ↦ by
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, mapBasisEquiv_ι, Equiv.trans_apply]

/-- The graded `R`-superalgebra equivalence
`(CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) ≃ₐᵍ[R]
(CliffordAlgebra.evenOdd (0 : QuadraticForm R N))` induced by a bijection `e : ι ≃ ι'` between
bases `b : Module.Basis ι R M` and `b' : Module.Basis ι' R N`. -/
@[expose]
noncomputable def gradedMapBasisEquiv (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') :
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) ≃ₐᵍ[R]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R N)) :=
  { mapBasisEquiv b b' e, (mapBasisEquiv b b' e).toAlgHom with
    map_mem := fun {_ _} hx ↦ map_mem_evenOdd (b.equiv b' e).toLinearMap hx }

/-- Definitional unfolding of `gradedMapBasisEquiv`. -/
theorem gradedMapBasisEquiv_def (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') :
    gradedMapBasisEquiv b b' e =
      { mapBasisEquiv b b' e, (mapBasisEquiv b b' e).toAlgHom with
        map_mem := fun {_ _} hx ↦ map_mem_evenOdd (b.equiv b' e).toLinearMap hx } := rfl

/-- Pointwise evaluation of `gradedMapBasisEquiv` agrees with `mapBasisEquiv`. -/
theorem gradedMapBasisEquiv_apply (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') (x : ExteriorAlgebra R M) :
    gradedMapBasisEquiv b b' e x = mapBasisEquiv b b' e x := rfl

/-- The underlying `R`-algebra equivalence of `gradedMapBasisEquiv` is `mapBasisEquiv`. -/
@[simp]
theorem gradedMapBasisEquiv_toAlgEquiv (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') :
    (gradedMapBasisEquiv b b' e).toAlgEquiv = mapBasisEquiv b b' e := rfl

/-- Action of `gradedMapBasisEquiv` on a basis generator `ExteriorAlgebra.ι R (b i)`. -/
@[simp, grind =]
theorem gradedMapBasisEquiv_ι (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (e : ι ≃ ι')
    (i : ι) :
    gradedMapBasisEquiv b b' e (_root_.ExteriorAlgebra.ι R (b i)) =
      _root_.ExteriorAlgebra.ι R (b' (e i)) :=
  mapBasisEquiv_ι b b' e i

/-- The inverse of `gradedMapBasisEquiv b b' e` is `gradedMapBasisEquiv b' b e.symm`. -/
@[simp, grind =]
theorem gradedMapBasisEquiv_symm (b : Module.Basis ι R M) (b' : Module.Basis ι' R N)
    (e : ι ≃ ι') :
    GradedAlgEquiv.symm (gradedMapBasisEquiv b b' e) = gradedMapBasisEquiv b' b e.symm :=
  GradedAlgEquiv.toAlgEquiv_injective (mapBasisEquiv_symm b b' e)

/-- `gradedMapBasisEquiv` sends the identity equivalence on `ι` to `GradedAlgEquiv.refl`. -/
@[simp, grind =]
theorem gradedMapBasisEquiv_refl (b : Module.Basis ι R M) :
    gradedMapBasisEquiv b b (Equiv.refl ι) =
      GradedAlgEquiv.refl R (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) :=
  GradedAlgEquiv.toAlgEquiv_injective (mapBasisEquiv_refl b)

/-- `gradedMapBasisEquiv` respects composition of basis bijections. -/
theorem gradedMapBasisEquiv_trans {P ι'' : Type*} [AddCommGroup P] [Module R P]
    (b : Module.Basis ι R M) (b' : Module.Basis ι' R N) (b'' : Module.Basis ι'' R P)
    (e : ι ≃ ι') (e' : ι' ≃ ι'') :
    GradedAlgEquiv.trans (gradedMapBasisEquiv b b' e) (gradedMapBasisEquiv b' b'' e') =
      gradedMapBasisEquiv b b'' (e.trans e') :=
  GradedAlgEquiv.toAlgEquiv_injective (mapBasisEquiv_trans b b' b'' e e')

end BasisBijectionEquiv

/-! ### Center of an infinite-rank exterior algebra and sharpness witnesses -/

section InfiniteCenter

/-- When `2` is invertible in `R` and `M` admits a basis `b : Module.Basis ι R M` with
`[Infinite ι]`, an element of `ExteriorAlgebra R M` lies in the center
`Subalgebra.center R (ExteriorAlgebra R M)` if and only if it belongs to the even submodule
`CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0`. -/
theorem mem_center_iff_mem_evenOdd_zero_of_infinite {R M ι : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] [Infinite ι]
    (b : Module.Basis ι R M) {x : ExteriorAlgebra R M} :
    x ∈ Subalgebra.center R (ExteriorAlgebra R M) ↔
      x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ evenOdd_zero_le_center hx⟩
  classical
  -- Step 1: split `x = x₀ + x₁` into even and odd parts; `x₁` remains central.
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm R M)
  let x₀ := Superalgebra.proj 𝒜 0 x
  let x₁ := Superalgebra.proj 𝒜 1 x
  have hx₀ : x₀ ∈ 𝒜 0 := Superalgebra.proj_mem 𝒜 0 x
  have hx₁ : x₁ ∈ 𝒜 1 := Superalgebra.proj_mem 𝒜 1 x
  have hx₀₁ : x₀ + x₁ = x := Superalgebra.proj_zero_add_proj_one 𝒜 x
  have hx₀_center : x₀ ∈ Subalgebra.center R (ExteriorAlgebra R M) :=
    evenOdd_zero_le_center hx₀
  have hx₁_center : x₁ ∈ Subalgebra.center R (ExteriorAlgebra R M) := by
    have hsub : x - x₀ = x₁ := (eq_sub_of_add_eq' hx₀₁).symm
    rw [← hsub]
    exact (Subalgebra.center R (ExteriorAlgebra R M)).sub_mem hx hx₀_center
  -- Step 2: pick a basis index `j` outside the support of `x₁` so `b.coord j` kills `x₁`.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let used : Finset ι := (b.ExteriorAlgebra.repr x₁).support.biUnion id
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset used
  have hj_supp : ∀ s ∈ (b.ExteriorAlgebra.repr x₁).support, j ∉ s := fun s hs hjs ↦
    hj (Finset.mem_biUnion.mpr ⟨s, hs, hjs⟩)
  have hcontract_x₁ :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord j) x₁ = 0 := by
    have hx₁_sum :
        x₁ = ∑ s ∈ (b.ExteriorAlgebra.repr x₁).support,
          (b.ExteriorAlgebra.repr x₁ s) • b.ExteriorAlgebra s := by
      have hlin := b.ExteriorAlgebra.linearCombination_repr x₁
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    conv_lhs => rw [hx₁_sum]
    rw [map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [map_smul, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hj_supp s hs), smul_zero]
  -- Step 3: centrality and oddness force `2 • (ι R (b j) * x₁) = 0`, hence `ι R (b j) * x₁ = 0`.
  have hmul_zero : _root_.ExteriorAlgebra.ι R (b j) * x₁ = 0 := by
    have hcomm : _root_.ExteriorAlgebra.ι R (b j) * x₁ =
        x₁ * _root_.ExteriorAlgebra.ι R (b j) :=
      Subalgebra.mem_center_iff.mp hx₁_center (_root_.ExteriorAlgebra.ι R (b j))
    have hanticomm : _root_.ExteriorAlgebra.ι R (b j) * x₁ =
        -(_root_.ExteriorAlgebra.ι R (b j) * x₁) := by
      conv_lhs =>
        rw [ι_mul_eq_involute_mul, CliffordAlgebra.involute_eq_of_mem_odd hx₁, neg_mul, ← hcomm]
    exact eq_zero_of_add_self_eq_zero (R := R) (eq_neg_iff_add_eq_zero.mp hanticomm)
  -- Step 4: contract by `b.coord j` via the graded Leibniz rule to deduce `x₁ = 0`.
  have hx₁_zero : x₁ = 0 := by
    have hstep := congrArg
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord j)) hmul_zero
    rw [CliffordAlgebra.contractLeft_ι_mul, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
      one_smul, hcontract_x₁, mul_zero, sub_zero, map_zero] at hstep
    exact hstep
  rw [← hx₀₁, hx₁_zero, add_zero]
  exact hx₀

/-- When `2` is invertible in `R` and `M` admits an infinite basis `b : Module.Basis ι R M`, the
center subalgebra `Subalgebra.center R (ExteriorAlgebra R M)` equals `CliffordAlgebra.even 0`. -/
theorem center_eq_even_of_infinite {R M ι : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [Infinite ι] (b : Module.Basis ι R M) :
    Subalgebra.center R (ExteriorAlgebra R M) = CliffordAlgebra.even (0 : QuadraticForm R M) := by
  ext x
  exact mem_center_iff_mem_evenOdd_zero_of_infinite b

/-- Concrete infinite-rank specialization over `ℚ`: the center of `ExteriorAlgebra ℚ (ℕ →₀ ℚ)`
coincides with its even subalgebra `CliffordAlgebra.even (0 : QuadraticForm ℚ (ℕ →₀ ℚ))`. -/
theorem center_exteriorAlgebra_nat_finsupp_rat_eq :
    Subalgebra.center ℚ (ExteriorAlgebra ℚ (ℕ →₀ ℚ)) =
      CliffordAlgebra.even (0 : QuadraticForm ℚ (ℕ →₀ ℚ)) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact center_eq_even_of_infinite (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))

/-- Hypothesis-sharpness witness on `ExteriorAlgebra ℚ (Fin 3 → ℚ)`: the top-degree volume form
`ι ℚ (Pi.single 0 1) * ι ℚ (Pi.single 1 1) * ι ℚ (Pi.single 2 1)` belongs to the center
`Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin 3 → ℚ))` and is a nonzero element of the odd piece
`CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 1`. -/
theorem exists_odd_mem_center_fin_three_rat :
    ∃ x : ExteriorAlgebra ℚ (Fin 3 → ℚ),
      x ∈ Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin 3 → ℚ)) ∧
        x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 1 ∧ x ≠ 0 := by
  let e₀ : Fin 3 → ℚ := Pi.single 0 1
  let e₁ : Fin 3 → ℚ := Pi.single 1 1
  let e₂ : Fin 3 → ℚ := Pi.single 2 1
  let ω : ExteriorAlgebra ℚ (Fin 3 → ℚ) := ι ℚ e₀ * ι ℚ e₁ * ι ℚ e₂
  have hswap : ∀ u v : Fin 3 → ℚ, ι ℚ u * ι ℚ v = -(ι ℚ v * ι ℚ u) := fun u v ↦
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap u v)
  -- Step 1: every basis generator annihilates `ω` on both sides.
  have hbasis_comm : ∀ k : Fin 3, ι ℚ (Pi.single k (1 : ℚ)) * ω = ω * ι ℚ (Pi.single k 1) := by
    intro k
    have hlhs : ι ℚ (Pi.single k (1 : ℚ)) * ω = 0 := by
      fin_cases k
      · calc
          ι ℚ e₀ * ω = (ι ℚ e₀ * ι ℚ e₀) * ι ℚ e₁ * ι ℚ e₂ := by simp only [ω, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, zero_mul, zero_mul]
      · calc
          ι ℚ e₁ * ω = ((ι ℚ e₁ * ι ℚ e₀) * ι ℚ e₁) * ι ℚ e₂ := by simp only [ω, mul_assoc]
          _ = (-(ι ℚ e₀ * ι ℚ e₁) * ι ℚ e₁) * ι ℚ e₂ := by rw [hswap e₁ e₀]
          _ = -((ι ℚ e₀ * (ι ℚ e₁ * ι ℚ e₁)) * ι ℚ e₂) := by simp only [neg_mul, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, mul_zero, zero_mul, neg_zero]
      · calc
          ι ℚ e₂ * ω = (ι ℚ e₂ * ι ℚ e₀) * ι ℚ e₁ * ι ℚ e₂ := by simp only [ω, mul_assoc]
          _ = (-(ι ℚ e₀ * ι ℚ e₂) * ι ℚ e₁) * ι ℚ e₂ := by rw [hswap e₂ e₀]
          _ = -(ι ℚ e₀ * ((ι ℚ e₂ * ι ℚ e₁) * ι ℚ e₂)) := by simp only [neg_mul, mul_assoc]
          _ = -(ι ℚ e₀ * (-(ι ℚ e₁ * ι ℚ e₂) * ι ℚ e₂)) := by rw [hswap e₂ e₁]
          _ = ι ℚ e₀ * (ι ℚ e₁ * (ι ℚ e₂ * ι ℚ e₂)) := by
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, mul_zero, mul_zero]
    have hrhs : ω * ι ℚ (Pi.single k (1 : ℚ)) = 0 := by
      fin_cases k
      · calc
          ω * ι ℚ e₀ = ι ℚ e₀ * ι ℚ e₁ * (ι ℚ e₂ * ι ℚ e₀) := by simp only [ω, mul_assoc]
          _ = ι ℚ e₀ * ι ℚ e₁ * -(ι ℚ e₀ * ι ℚ e₂) := by rw [hswap e₂ e₀]
          _ = -(ι ℚ e₀ * (ι ℚ e₁ * ι ℚ e₀) * ι ℚ e₂) := by simp only [mul_neg, mul_assoc]
          _ = -(ι ℚ e₀ * -(ι ℚ e₀ * ι ℚ e₁) * ι ℚ e₂) := by rw [hswap e₁ e₀]
          _ = (ι ℚ e₀ * ι ℚ e₀) * ι ℚ e₁ * ι ℚ e₂ := by
              simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, zero_mul, zero_mul]
      · calc
          ω * ι ℚ e₁ = ι ℚ e₀ * ι ℚ e₁ * (ι ℚ e₂ * ι ℚ e₁) := by simp only [ω, mul_assoc]
          _ = ι ℚ e₀ * ι ℚ e₁ * -(ι ℚ e₁ * ι ℚ e₂) := by rw [hswap e₂ e₁]
          _ = -(ι ℚ e₀ * (ι ℚ e₁ * ι ℚ e₁) * ι ℚ e₂) := by simp only [mul_neg, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, mul_zero, zero_mul, neg_zero]
      · calc
          ω * ι ℚ e₂ = ι ℚ e₀ * ι ℚ e₁ * (ι ℚ e₂ * ι ℚ e₂) := by simp only [ω, mul_assoc]
          _ = 0 := by rw [ι_sq_zero, mul_zero]
    rw [hlhs, hrhs]
  -- Step 2: deduce centrality of `ω` by induction on `ExteriorAlgebra`.
  have hω_center : ω ∈ Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin 3 → ℚ)) := by
    rw [Subalgebra.mem_center_iff]
    intro a
    induction a using ExteriorAlgebra.induction with
    | algebraMap r => exact Algebra.commutes r ω
    | ι m =>
      have hm : m = m 0 • e₀ + m 1 • e₁ + m 2 • e₂ := by
        ext i
        fin_cases i <;> simp [e₀, e₁, e₂]
      rw [hm, map_add, map_add, map_smul, map_smul, map_smul, add_mul, add_mul, mul_add, mul_add,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, hbasis_comm 0, hbasis_comm 1, hbasis_comm 2]
    | mul u v ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
    | add u v ihu ihv => rw [add_mul, mul_add, ihu, ihv]
  -- Step 3: `ω` has parity `1` as a threefold product of degree-`1` generators.
  have hω_odd : ω ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 1 := by
    have h01 : ((1 : ZMod 2) + 1) + 1 = 1 := by decide
    rw [← h01]
    exact SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ e₀)
        (CliffordAlgebra.ι_mem_evenOdd_one _ e₁))
      (CliffordAlgebra.ι_mem_evenOdd_one _ e₂)
  -- Step 4: triple interior contraction by coordinate functionals sends `ω` to `1 ≠ 0`.
  have hω_ne : ω ≠ 0 := by
    intro hzero
    let φ₀ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 0
    let φ₁ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 1
    let φ₂ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 2
    have h0 :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₀ ω =
          ι ℚ e₁ * ι ℚ e₂ := by
      simp only [ω, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℚ (Fin 3 → ℚ))]
      simp [φ₀, e₀, e₁, e₂]
    have h1 :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₁
          (ι ℚ e₁ * ι ℚ e₂) = ι ℚ e₂ := by
      simp only [CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℚ (Fin 3 → ℚ))]
      simp [φ₁, e₁, e₂]
    have h2 :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₂ (ι ℚ e₂) = 1 := by
      rw [CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℚ (Fin 3 → ℚ))]
      simp [φ₂, e₂]
    have hzero' := congrArg
      (fun z ↦ CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₂
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₁
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ))) φ₀ z)))
      hzero
    rw [h0, h1, h2, map_zero, map_zero, map_zero] at hzero'
    exact one_ne_zero hzero'
  exact ⟨ω, hω_center, hω_odd, hω_ne⟩

/-- Counterexample showing `[Infinite ι]` is sharp in
`mem_center_iff_mem_evenOdd_zero_of_infinite`: `ExteriorAlgebra ℚ (Fin 3 → ℚ)` admits a central
element not in `CliffordAlgebra.evenOdd 0 0`. -/
theorem exists_mem_center_notMem_evenOdd_zero_fin_three_rat :
    ∃ x : ExteriorAlgebra ℚ (Fin 3 → ℚ),
      x ∈ Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin 3 → ℚ)) ∧
        x ∉ CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 0 := by
  obtain ⟨x, hx_center, hx_odd, hx_ne⟩ := exists_odd_mem_center_fin_three_rat
  refine ⟨x, hx_center, fun hx_even ↦ hx_ne ?_⟩
  have hbot : x ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 0 ⊓
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 3 → ℚ)) 1 :=
    ⟨hx_even, hx_odd⟩
  rwa [(CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ)))).inf_eq_bot,
    Submodule.mem_bot] at hbot

end InfiniteCenter

end ExteriorAlgebra
