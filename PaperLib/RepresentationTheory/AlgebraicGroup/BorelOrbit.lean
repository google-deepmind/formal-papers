/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic

import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.StabilizerDimension
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Closed Projective Orbits of Borel Subgroups

For a smooth affine algebraic group over an algebraically closed field `k`, represented by a
finite-type commutative Hopf algebra `H`, and a Borel subgroup cut out by a Hopf ideal `B`,
we construct a finite-dimensional `H`-comodule `N` and a unimodular vector `u : N` whose
projective orbit is closed in projective space and whose rational-point stabilizer is exactly
`B(k)`.

The representation is built by tensoring a Chevalley exterior-power representation cutting out
`B` as a line stabilizer with the flag Plücker tensor product `k ⊗ ⋀^1 V ⊗ ⋯ ⊗ ⋀^(n-1) V` of a
faithful representation `V` triangularized over `H ⧸ B` by the Lie--Kolchin theorem. Pure-tensor
`2 × 2` minors together with quadratic contraction-wedge equations cut out a closed projective
locus containing the orbit, every rational point of which stabilizes a complete flag in `V` and
hence has solvable rational-point stabilizer. Comparing orbit dimensions via the stabilizer
dimension formula and the maximal dimension of Borel subgroups yields closedness by the
closed-orbit lemma.

All results are proved under standard Lean axioms.

## Main Results

* `AlgebraicGroup.exists_closed_projectiveOrbit_of_isBorelOverAlgClosed`: existence of a
  finite-dimensional representation and unimodular vector whose projective orbit is closed with
  exact rational stabilizer `B(k)`.
-/

public section

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry WithConv
open TauCeti (Comodule)

namespace AlgebraicGroup

universe u

section LinearHelpers

private theorem exists_dual_eq_one (k : Type u) [Field k] {M : Type u} [AddCommGroup M]
    [Module k M] {v : M} (hv : v ≠ 0) : ∃ φ : Module.Dual k M, φ v = 1 := by
  have hli : LinearIndependent k (fun _ : Unit ↦ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc _
    exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hv
  let b := Module.Basis.span hli
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord ())
  have hbv : ((b () : Submodule.span k (Set.range fun _ : Unit ↦ v)) : M) = v := by
    simp [b, Module.Basis.span_apply]
  have h := LinearMap.congr_fun hφ (b ())
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, hbv, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h
  exact ⟨φ, h⟩

variable {k : Type u} [Field k]

private theorem isUnimodular_of_ne_zero {M : Type u} [AddCommGroup M] [Module k M]
    {v : M} (hv : v ≠ 0) : Module.IsUnimodular k v := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one k hv
  exact Module.isUnimodular_iff.mpr ⟨φ, hφ⟩

private theorem ne_zero_of_isUnimodular {M : Type u} [AddCommGroup M] [Module k M]
    {v : M} (hv : Module.IsUnimodular k v) : v ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hv
  exact fun h ↦ zero_ne_one (by rw [← hφ, h, map_zero])

private noncomputable def tensorDual {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (α : Module.Dual k A) (β : Module.Dual k B) :
    Module.Dual k (A ⊗[k] B) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b ↦ α a * β b)
    (fun _ _ _ ↦ by rw [map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))

private theorem tensorDual_tmul {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (α : Module.Dual k A) (β : Module.Dual k B) (a : A) (b : B) :
    tensorDual α β (a ⊗ₜ[k] b) = α a * β b := rfl

private noncomputable def projLeft {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (β : Module.Dual k B) : A ⊗[k] B →ₗ[k] A :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b ↦ β b • a)
    (fun _ _ _ ↦ by rw [smul_add]) (fun _ _ _ ↦ by rw [smul_comm])
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul]))

private theorem projLeft_tmul {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (β : Module.Dual k B) (a : A) (b : B) :
    projLeft β (a ⊗ₜ[k] b) = β b • a := rfl

private noncomputable def projRight {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (α : Module.Dual k A) : A ⊗[k] B →ₗ[k] B :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b ↦ α a • b)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ by rw [smul_add]) (fun _ _ _ ↦ by rw [smul_comm]))

private theorem projRight_tmul {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (α : Module.Dual k A) (a : A) (b : B) :
    projRight α (a ⊗ₜ[k] b) = α a • b := rfl

private theorem projRight_projLeft_tmul {A B C : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (α : Module.Dual k A) (γ : Module.Dual k C) (a : A) (b : B) (c : C) :
    projRight α (projLeft γ ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) = (γ c * α a) • b := by
  rw [projLeft_tmul, map_smul, projRight_tmul, smul_smul]

private theorem tmul_ne_zero_of_ne_zero {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⊗ₜ[k] b ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_dual_eq_one k ha
  obtain ⟨β, hβ⟩ := exists_dual_eq_one k hb
  exact fun h ↦ one_ne_zero (by
    have h0 := congrArg (tensorDual α β) h
    rwa [tensorDual_tmul, hα, hβ, mul_one, map_zero] at h0)

private theorem mem_span_tmul_iff {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {a₁ a₂ : A} {b₁ b₂ : B}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    a₁ ⊗ₜ[k] b₁ ∈ k ∙ (a₂ ⊗ₜ[k] b₂) ↔ a₁ ∈ k ∙ a₂ ∧ b₁ ∈ k ∙ b₂ := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨α, hα⟩ := exists_dual_eq_one k ha₁
    obtain ⟨β, hβ⟩ := exists_dual_eq_one k hb₁
    exact ⟨Submodule.mem_span_singleton.mpr ⟨c * β b₂, by
        simpa [projLeft_tmul, hβ, smul_smul] using congrArg (projLeft β) hc⟩,
      Submodule.mem_span_singleton.mpr ⟨c * α a₂, by
        simpa [projRight_tmul, hα, smul_smul] using congrArg (projRight α) hc⟩⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp hb
    refine Submodule.mem_span_singleton.mpr ⟨ca * cb, ?_⟩
    rw [← hca, ← hcb, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

private theorem map_span_singleton_eq_iff {M : Type u} [AddCommGroup M] [Module k M]
    {f : M →ₗ[k] M} (hf : Function.Injective f) {m : M} (hm : m ≠ 0) :
    (k ∙ m).map f = k ∙ m ↔ f m ∈ k ∙ m := by
  constructor
  · intro h; exact h ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self m)
  · intro h
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]; exact h
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
      have hc0 : c ≠ 0 := fun h0 ↦ hm (hf (by rw [← hc, h0, zero_smul, map_zero]))
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨c⁻¹ • m, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m), by
        rw [map_smul, ← hc, inv_smul_smul₀ hc0]⟩

private noncomputable def segreBilin {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (α₁ α₂ : Module.Dual k A) (β₁ β₂ : Module.Dual k B) :
    (A ⊗[k] B) →ₗ[k] (A ⊗[k] B) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun x y ↦ tensorDual α₁ β₁ x * tensorDual α₂ β₂ y -
      tensorDual α₁ β₂ x * tensorDual α₂ β₁ y)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

private theorem segreBilin_tmul_self {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (α₁ α₂ : Module.Dual k A) (β₁ β₂ : Module.Dual k B) (a : A) (b : B) :
    segreBilin α₁ α₂ β₁ β₂ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) = 0 := by
  change tensorDual α₁ β₁ (a ⊗ₜ[k] b) * tensorDual α₂ β₂ (a ⊗ₜ[k] b) -
    tensorDual α₁ β₂ (a ⊗ₜ[k] b) * tensorDual α₂ β₁ (a ⊗ₜ[k] b) = 0
  simp only [tensorDual_tmul]; ring

private theorem exists_eq_tmul_of_forall_segreBilin_eq_zero
    {A B : Type u} [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    {z : A ⊗[k] B}
    (hz : ∀ (α₁ α₂ : Module.Dual k A) (β₁ β₂ : Module.Dual k B),
      segreBilin α₁ α₂ β₁ β₂ z z = 0) :
    ∃ (a : A) (b : B), z = a ⊗ₜ[k] b := by
  classical
  let bA := Module.finBasis k A
  let bB := Module.finBasis k B
  let bAB := bA.tensorProduct bB
  by_cases h0 : z = 0
  · exact ⟨0, 0, by simp [h0]⟩
  · have hcoord : ∃ p, bAB.repr z p ≠ 0 := by
      by_contra h; push Not at h
      exact h0 (bAB.repr.injective (Finsupp.ext fun p ↦ by simpa using h p))
    obtain ⟨⟨i₀, j₀⟩, hne⟩ := hcoord
    have hcoeff (x : A ⊗[k] B) (i j) : tensorDual (bA.coord i) (bB.coord j) x =
      bAB.repr x (i, j) := by
      have hlin : tensorDual (bA.coord i) (bB.coord j) = bAB.coord (i, j) := by
        apply bAB.ext; rintro ⟨i', j'⟩
        simp [bAB, tensorDual_tmul, Module.Basis.coord_apply, Finsupp.single_apply]
        split_ifs <;> simp
      rw [hlin, Module.Basis.coord_apply]
    let c₀ := bAB.repr z (i₀, j₀)
    have hminor (i j) : c₀ * bAB.repr z (i, j) = bAB.repr z (i₀, j) * bAB.repr z (i, j₀) := by
      have h := hz (bA.coord i₀) (bA.coord i) (bB.coord j₀) (bB.coord j)
      change tensorDual (bA.coord i₀) (bB.coord j₀) z * tensorDual (bA.coord i) (bB.coord j) z -
        tensorDual (bA.coord i₀) (bB.coord j) z * tensorDual (bA.coord i) (bB.coord j₀) z = 0 at h
      rw [hcoeff, hcoeff, hcoeff, hcoeff] at h
      exact sub_eq_zero.mp h
    let a : A := c₀⁻¹ • ∑ i, bAB.repr z (i, j₀) • bA i
    let b : B := ∑ j, bAB.repr z (i₀, j) • bB j
    refine ⟨a, b, bAB.repr.injective (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)⟩
    rw [← hcoeff z i j, ← hcoeff (a ⊗ₜ[k] b) i j, tensorDual_tmul]
    have ha : bA.coord i a = c₀⁻¹ * bAB.repr z (i, j₀) := by
      simp [a, Module.Basis.coord_apply, Finsupp.single_apply]
    have hb : bB.coord j b = bAB.repr z (i₀, j) := by
      simp [b, Module.Basis.coord_apply, Finsupp.single_apply]
    rw [ha, hb, hcoeff z i j, mul_assoc, mul_comm (bAB.repr z (i, j₀)), ← hminor i j,
      inv_mul_cancel_left₀ hne]

private noncomputable def quadPoly {E : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup E] [Module k E] (b : Module.Basis ι k E) (B : E →ₗ[k] E →ₗ[k] k) :
    SymmetricAlgebra k (Module.Dual k E) :=
  ∑ i : ι, ∑ j : ι, B (b i) (b j) •
    (SymmetricAlgebra.ι k (Module.Dual k E) (b.coord i) *
      SymmetricAlgebra.ι k (Module.Dual k E) (b.coord j))

private theorem quadPoly_mem_homogeneousSubmodule {E : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup E] [Module k E] (b : Module.Basis ι k E) (B : E →ₗ[k] E →ₗ[k] k) :
    quadPoly b B ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E) 2 :=
  sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ (SetLike.mul_mem_graded
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k E) (b.coord i))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k E) (b.coord j)))

private theorem lift_eval_quadPoly {E : Type u} {ι : Type*} [Fintype ι]
    [AddCommGroup E] [Module k E] (b : Module.Basis ι k E) (B : E →ₗ[k] E →ₗ[k] k) (z : E) :
    SymmetricAlgebra.lift (Module.Dual.eval k E z) (quadPoly b B) = B z z := by
  have hB : B z z = ∑ i : ι, ∑ j : ι, (b.repr z i * b.repr z j) * B (b i) (b j) := by
    calc B z z = B (∑ i, b.repr z i • b i) (∑ j, b.repr z j • b j) := by rw [b.sum_repr]
      _ = ∑ j, ∑ i, (b.repr z i * b.repr z j) * B (b i) (b j) := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := Finset.sum_comm
  rw [hB]
  simp only [quadPoly, map_sum, map_smul, map_mul, SymmetricAlgebra.lift_ι_apply,
    Module.Dual.eval_apply, Module.Basis.coord_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem range_projectiveOrbitMap_subset_zeroLocus_quadPoly
    {H E : Type u} {ι : Type*} [Fintype ι] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
    [AddCommGroup E] [Module k E] [Comodule k H E] [Module.Finite k E]
    (b : Module.Basis ι k E) (ℱ : Set (E →ₗ[k] E →ₗ[k] k))
    (u : E) (hu : Module.IsUnimodular k u)
    (hvan : ∀ B ∈ ℱ, ∀ g : WithConv (H →ₐ[k] k),
      B (TauCeti.Comodule.basePointsRepresentation (H := H) E g u)
        (TauCeti.Comodule.basePointsRepresentation (H := H) E g u) = 0) :
    Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H) u hu) ⊆
      (ProjectiveSpectrum.zeroLocus
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E))
        (quadPoly b '' ℱ) :
        Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E)))) := by
  rintro _ ⟨x, rfl⟩
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E)
  let y : ProjectiveSpectrum 𝒜 := TauCeti.Comodule.projectiveOrbitMap (H := H) u hu x
  refine (ProjectiveSpectrum.mem_zeroLocus 𝒜 y (quadPoly b '' ℱ)).mpr ?_
  rintro _ ⟨B, hB, rfl⟩
  change quadPoly b B ∈ (TauCeti.Comodule.projectiveOrbitMap (H := H) u hu x).asHomogeneousIdeal
  rw [TauCeti.Comodule.mem_projectiveOrbitMap_iff u hu x (by decide : 0 < 2)
    (quadPoly_mem_homogeneousSubmodule b B)]
  have horb : TauCeti.Comodule.orbitCoordinates (H := H) u (quadPoly b B) = 0 := by
    have hmem : TauCeti.Comodule.orbitCoordinates (H := H) u (quadPoly b B) ∈
        TauCeti.HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) := by
      rw [TauCeti.HopfIdeal.mem_vanishingIdeal]
      intro g
      rw [← AlgHom.comp_apply, TauCeti.Comodule.comp_orbitCoordinates, lift_eval_quadPoly]
      exact hvan B hB g.val
    rw [TauCeti.HopfIdeal.vanishingIdeal_top] at hmem
    exact TauCeti.HopfIdeal.mem_bot.mp hmem
  rw [horb]; exact zero_mem _

private theorem bilin_eq_zero_of_mem_zeroLocus_quadPoly
    {H E : Type u} {ι : Type*} [Fintype ι] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup E] [Module k E] [Comodule k H E] [Module.Finite k E]
    (b : Module.Basis ι k E) (ℱ : Set (E →ₗ[k] E →ₗ[k] k))
    (z : E) (hz : Module.IsUnimodular k z)
    (hzZ : TauCeti.Comodule.projectiveOrbitMap (H := H) z hz
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      (ProjectiveSpectrum.zeroLocus
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E))
        (quadPoly b '' ℱ) :
        Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E)))))
    {B : E →ₗ[k] E →ₗ[k] k} (hB : B ∈ ℱ) : B z z = 0 := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E)
  let y : ProjectiveSpectrum 𝒜 := TauCeti.Comodule.projectiveOrbitMap (H := H) z hz
    (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H))
  have hmem : quadPoly b B ∈ (TauCeti.Comodule.projectiveOrbitMap (H := H) z hz
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H))).asHomogeneousIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus 𝒜 y (quadPoly b '' ℱ)).mp hzZ ⟨B, hB, rfl⟩
  have h1 : (1 : WithConv (H →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H :=
    AlgHom.ext AlgHom.convOne_apply
  rw [← h1] at hmem
  have hlift := (TauCeti.Comodule.mem_projectiveOrbitMap_kernelPoint_iff z hz 1
    (quadPoly_mem_homogeneousSubmodule b B)).mp hmem
  rwa [map_one, one_apply_eq_self, lift_eval_quadPoly] at hlift

end LinearHelpers

section ExteriorFlagHelpers

variable {k : Type u} [Field k]

private theorem linearIndependent_of_ιMulti_ne_zero {V : Type u} [AddCommGroup V] [Module k V]
    {r : ℕ} {v : Fin r → V} (hv : exteriorPower.ιMulti k r v ≠ 0) :
    LinearIndependent k v :=
  by_contra fun hdep ↦ hv (AlternatingMap.map_linearDependent (exteriorPower.ιMulti k r) v hdep)

private theorem ιMulti_ne_zero_of_linearIndependent {V : Type u} [AddCommGroup V] [Module k V]
    {r : ℕ} {v : Fin r → V} (hv : LinearIndependent k v) :
    exteriorPower.ιMulti k r v ≠ 0 := by
  classical
  choose g hg using fun i : Fin r ↦ LinearMap.exists_extend ((Module.Basis.span hv).coord i)
  have hgv (i j : Fin r) : g i (v j) = if i = j then 1 else 0 := by
    have hvj : v j = (Submodule.span k (Set.range v)).subtype (Module.Basis.span hv j) := by
      simp [Module.Basis.span_apply]
    rw [hvj, ← LinearMap.comp_apply, hg, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  intro h0
  have hp := congrArg (exteriorPower.pairingDual k V r (exteriorPower.ιMulti k r g)) h0
  rw [map_zero, exteriorPower.pairingDual_ιMulti_ιMulti] at hp
  have hm : Matrix.of (fun i j : Fin r ↦ g j (v i)) = 1 := by
    ext i j; simp [hgv, Matrix.one_apply, eq_comm]
  rw [hm, Matrix.det_one] at hp
  exact one_ne_zero hp

private theorem mem_span_iff_ι_mul_ιMulti_eq_zero {V : Type u} [AddCommGroup V] [Module k V]
    {r : ℕ} {v : Fin r → V} (hv : LinearIndependent k v) (w : V) :
    w ∈ Submodule.span k (Set.range v) ↔
      ExteriorAlgebra.ι k w * (exteriorPower.ιMulti k r v : ExteriorAlgebra k V) = 0 := by
  constructor
  · intro hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_mul_assoc]
    have h := (ExteriorAlgebra.ιMulti k (r + 1)).map_eq_zero_of_eq (Fin.cons (v j) v)
      (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
    rw [ExteriorAlgebra.ιMulti_succ_apply] at h
    simp only [Matrix.vecTail, Fin.cons_zero, Fin.cons_comp_succ] at h
    rw [exteriorPower.ιMulti_apply_coe, h, smul_zero]
  · intro hmul
    by_contra hw
    have hli : LinearIndependent k (Fin.cons w v) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ, Fin.cons_zero] at hc
      simp only [Fin.cons_succ] at hc
      have hc0 : c 0 = 0 := by
        by_contra hne
        apply hw
        have hweq : w = ∑ i : Fin r, (-(c 0)⁻¹ * c i.succ) • v i := by
          calc w = (c 0)⁻¹ • (c 0 • w) := by rw [inv_smul_smul₀ hne]
            _ = (c 0)⁻¹ • (- ∑ i : Fin r, c i.succ • v i) := by
              rw [eq_neg_of_add_eq_zero_left hc]
            _ = ∑ i : Fin r, (-(c 0)⁻¹ * c i.succ) • v i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← neg_smul, neg_mul]
        rw [hweq]
        exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hc0, zero_smul, zero_add] at hc
      exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp hv (fun i ↦ c i.succ) hc)
    apply ιMulti_ne_zero_of_linearIndependent hli
    apply Subtype.ext
    rw [Submodule.coe_zero, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    simpa [Matrix.vecTail, exteriorPower.ιMulti_apply_coe] using hmul

private def IsNestedFlag {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m : ℕ} (ω : ∀ i : Fin m, ⋀[k]^(i.val + 1) V) : Prop :=
  (∀ i : Fin m, ω i ∈ Set.range (exteriorPower.ιMulti k (i.val + 1))) ∧
    ∀ (i : Fin m) (hi : i.val + 1 < m) (η : ⋀[k]^i.val (Module.Dual k V)),
      ExteriorAlgebra.ι k (exteriorPower.contract k V i.val η (ω i)) *
        (ω ⟨i.val + 1, hi⟩ : ExteriorAlgebra k V) = 0

private theorem isNestedFlag_of_linearIndependent {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {n m : ℕ} (hm : m ≤ n) {v : Fin n → V}
    (hv : LinearIndependent k v) :
    IsNestedFlag (k := k) (m := m) (fun i ↦
      exteriorPower.ιMulti k (i.val + 1) (fun j : Fin (i.val + 1) ↦ v ⟨j.val, by omega⟩)) := by
  refine ⟨fun i ↦ ⟨_, rfl⟩, fun i hi η ↦ ?_⟩
  have hli : LinearIndependent k (fun j : Fin (i.val + 2) ↦ v ⟨j.val, by omega⟩) :=
    hv.comp _ (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  rw [← mem_span_iff_ι_mul_ιMulti_eq_zero hli]
  refine Submodule.span_mono ?_ (exteriorPower.contract_ιMulti_mem_span (R := k) η _)
  rintro _ ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩

private theorem map_preserves_span_of_exteriorPower_map_mem_span
    {V : Type u} [AddCommGroup V] [Module k V] {r : ℕ} {v : Fin r → V}
    (hv : LinearIndependent k v) (T : V ≃ₗ[k] V)
    (hT : exteriorPower.map r T.toLinearMap (exteriorPower.ιMulti k r v) ∈
      k ∙ exteriorPower.ιMulti k r v) :
    ∀ w ∈ Submodule.span k (Set.range v), T w ∈ Submodule.span k (Set.range v) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hT
  have hc0 : c ≠ 0 := fun h0 ↦ ιMulti_ne_zero_of_linearIndependent hv
    (exteriorPower.map_injective_field T.injective (by rw [← hc, h0, zero_smul, map_zero]))
  intro w hw
  rw [mem_span_iff_ι_mul_ιMulti_eq_zero hv] at hw ⊢
  have hmap : ExteriorAlgebra.map T.toLinearMap
      (ExteriorAlgebra.ι k w * (exteriorPower.ιMulti k r v : ExteriorAlgebra k V)) = 0 := by
    rw [hw, map_zero]
  have hι : ExteriorAlgebra.map T.toLinearMap (ExteriorAlgebra.ι k w) = ExteriorAlgebra.ι k (T w) :=
    LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι T.toLinearMap) w
  rw [map_mul, hι, ← exteriorPower.coe_map, ← hc,
    Submodule.coe_smul_of_tower, mul_smul_comm, smul_eq_zero] at hmap
  exact hmap.resolve_left hc0

private theorem exists_basis_upperTriangular_of_isNestedFlag
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {n : ℕ} (hn : Module.finrank k V = n)
    {ω : ∀ i : Fin (n - 1), ⋀[k]^(i.val + 1) V}
    (hω_ne : ∀ i, ω i ≠ 0) (hω : IsNestedFlag (k := k) ω) :
    ∃ f : Module.Basis (Fin n) k V,
      ∀ T : V ≃ₗ[k] V,
        (∀ i : Fin (n - 1), exteriorPower.map (i.val + 1) T.toLinearMap (ω i) ∈ k ∙ ω i) →
        (LinearMap.toMatrix f f T.toLinearMap).IsUpperTriangular := by
  classical
  let W : Fin (n - 1) → Submodule k V := fun i ↦
    LinearMap.range ((exteriorPower.contract k V i.val).flip (ω i))
  have hW_spec (i : Fin (n - 1)) :
      ∃ v : Fin (i.val + 1) → V, LinearIndependent k v ∧
        ω i = exteriorPower.ιMulti k (i.val + 1) v ∧
        W i = Submodule.span k (Set.range v) := by
    obtain ⟨v, hv⟩ := hω.1 i
    have hli := linearIndependent_of_ιMulti_ne_zero (hv.symm ▸ hω_ne i)
    refine ⟨v, hli, hv.symm, ?_⟩
    change LinearMap.range ((exteriorPower.contract k V i.val).flip (ω i)) = _
    rw [← hv, exteriorPower.range_contract_flip_ιMulti hli]
  have hW_finrank (i : Fin (n - 1)) : Module.finrank k (W i) = i.val + 1 := by
    obtain ⟨v, hli, _, hWi⟩ := hW_spec i
    rw [hWi, finrank_span_eq_card hli, Fintype.card_fin]
  have hW_step (i : Fin (n - 1)) (hi : i.val + 1 < n - 1) : W i ≤ W ⟨i.val + 1, hi⟩ := by
    obtain ⟨v', hli', hω', hW'⟩ := hW_spec ⟨i.val + 1, hi⟩
    rintro _ ⟨η, rfl⟩
    rw [hW', mem_span_iff_ι_mul_ιMulti_eq_zero hli', ← hω']
    exact hω.2 i hi η
  let F : Fin (n + 1) → Submodule k V := fun r ↦
    if hr0 : r.val = 0 then ⊥
    else if hrn : r.val < n then W ⟨r.val - 1, by omega⟩
    else ⊤
  have hF_zero (r : Fin (n + 1)) (hr : r.val = 0) : F r = ⊥ := dite_eq_left hr
  have hF_mid (r : Fin (n + 1)) (hr0 : r.val ≠ 0) (hrn : r.val < n) :
      F r = W ⟨r.val - 1, by omega⟩ := by
    dsimp only [F]; rw [dite_eq_right hr0, dite_eq_left hrn]
  have hF_top (r : Fin (n + 1)) (hr0 : r.val ≠ 0) (hrn : ¬ r.val < n) : F r = ⊤ := by
    dsimp only [F]; rw [dite_eq_right hr0, dite_eq_right hrn]
  have hF_finrank (r : Fin (n + 1)) : Module.finrank k (F r) = r.val := by
    by_cases hr0 : r.val = 0
    · rw [hF_zero r hr0, finrank_bot, hr0]
    · by_cases hrn : r.val < n
      · rw [hF_mid r hr0 hrn, hW_finrank]; dsimp only; omega
      · rw [hF_top r hr0 hrn, finrank_top, hn]; omega
  have hF_step (j : Fin n) : F j.castSucc ≤ F j.succ := by
    have hj_lt : j.val < n := j.isLt
    have hjc : j.castSucc.val = j.val := rfl
    have hjs : j.succ.val = j.val + 1 := rfl
    by_cases hj0 : j.val = 0
    · rw [hF_zero j.castSucc (by omega)]; exact bot_le
    · by_cases hjsn : j.succ.val < n
      · rw [hF_mid j.castSucc (by omega) (by omega), hF_mid j.succ (by omega) hjsn]
        have hi : (⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1 < n - 1 := by dsimp; omega
        have hidx1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ :=
          Fin.ext (by dsimp)
        have hidx2 : (⟨j.succ.val - 1, by omega⟩ : Fin (n - 1)) =
            ⟨(⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1, hi⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]; exact hW_step ⟨j.val - 1, by omega⟩ hi
      · rw [hF_top j.succ (by omega) hjsn]; exact le_top
  have hF_mono : Monotone F := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
    clear hab
    induction d generalizing b with
    | zero => rw [show a = b from Fin.ext (by omega)]
    | succ d ih =>
      have hb' : a.val + d < n := by omega
      let c : Fin (n + 1) := ⟨a.val + d, by omega⟩
      have h2 := hF_step ⟨a.val + d, hb'⟩
      rw [show (⟨a.val + d, hb'⟩ : Fin n).castSucc = c from Fin.ext rfl,
        show (⟨a.val + d, hb'⟩ : Fin n).succ = b from Fin.ext (by simp; omega)] at h2
      exact (ih (b := c) rfl).trans h2
  have hex (j : Fin n) : ∃ x ∈ F j.succ, x ∉ F j.castSucc :=
    exists_mem_notMem_of_lt (lt_of_le_of_ne (hF_step j) fun heq ↦ by
      have h := congrArg (fun S : Submodule k V ↦ Module.finrank k S) heq
      rw [hF_finrank, hF_finrank] at h; simp at h)
  choose fvec hfvec_mem hfvec_nmem using hex
  have hli : LinearIndependent k fvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by by_contra h; push Not at h; exact hne h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0).max' hsupp
    have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp)).2
    have hcomb : c j₀ • fvec j₀ = - ∑ j ∈ Finset.univ.erase j₀, c j • fvec j := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • fvec j) (Finset.mem_univ j₀)
      rw [hc] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit
    have hsum_mem : ∑ j ∈ Finset.univ.erase j₀, c j • fvec j ∈ F j₀.castSucc :=
      sum_mem fun j hj ↦ by
        by_cases hcj : c j = 0
        · rw [hcj, zero_smul]; exact zero_mem _
        · have hlt : j < j₀ := lt_of_le_of_ne
            (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩))
            (Finset.ne_of_mem_erase hj)
          exact Submodule.smul_mem _ _ (hF_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
            (hfvec_mem j))
    have hmem0 : (c j₀)⁻¹ • (c j₀ • fvec j₀) ∈ F j₀.castSucc :=
      Submodule.smul_mem _ (c j₀)⁻¹ (hcomb ▸ neg_mem hsum_mem)
    rw [inv_smul_smul₀ hj₀] at hmem0
    exact hfvec_nmem j₀ hmem0
  have hspan_top : Submodule.span k (Set.range fvec) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hn])
  let f : Module.Basis (Fin n) k V := Module.Basis.mk hli hspan_top.ge
  have hf_apply (j : Fin n) : f j = fvec j := Module.Basis.mk_apply hli hspan_top.ge j
  have hF_eq_span (r : Fin (n + 1)) :
      F r = Submodule.span k (f '' {j : Fin n | j.val < r.val}) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [hf_apply]
      exact hF_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hj)) (hfvec_mem j)
    · let e : {j : Fin n // j.val < r.val} ≃ Fin r.val :=
        { toFun := fun j ↦ ⟨j.val.val, j.property⟩
          invFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have himg : f '' {j : Fin n | j.val < r.val} =
          Set.range (⇑f ∘ (Subtype.val : {j : Fin n // j.val < r.val} → Fin n)) := by
        ext x; simp
      rw [himg, finrank_span_eq_card (f.linearIndependent.comp _ Subtype.val_injective),
        Fintype.card_congr e, Fintype.card_fin, hF_finrank]
  refine ⟨f, fun T hT i j hij ↦ ?_⟩
  rw [LinearMap.toMatrix_apply]
  have hFj_pres : ∀ w ∈ F j.succ, T w ∈ F j.succ := by
    have hjs : j.succ.val = j.val + 1 := rfl
    by_cases hjsn : j.succ.val < n
    · rw [hF_mid j.succ (by omega) hjsn]
      have hidx : j.succ.val - 1 < n - 1 := by omega
      obtain ⟨v, hli_v, hω_v, hW_v⟩ := hW_spec ⟨j.succ.val - 1, hidx⟩
      rw [hW_v]
      exact map_preserves_span_of_exteriorPower_map_mem_span hli_v T
        (hω_v ▸ hT ⟨j.succ.val - 1, hidx⟩)
    · rw [hF_top j.succ (by omega) hjsn]; exact fun _ _ ↦ Submodule.mem_top
  have hTfj : T (f j) ∈ Submodule.span k (f '' {l : Fin n | l.val < j.succ.val}) := by
    rw [← hF_eq_span, hf_apply]; exact hFj_pres _ (hfvec_mem j)
  have hle : Submodule.span k (f '' {l : Fin n | l.val < j.succ.val}) ≤
      LinearMap.ker (f.coord i) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    have hne : i ≠ l := fun heq ↦ by
      rw [← heq] at hl; have : j.val < i.val := hij
      simp only [Set.mem_ofPred_eq, Fin.val_succ] at hl; omega
    simp [hne]
  exact hle hTfj

end ExteriorFlagHelpers

section ComoduleHelpers

open TauCeti.Comodule TauCeti.CommHopfAlgCat

private structure FlagMod (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module k carrier
  comodule : Comodule k H carrier
  finite : Module.Finite k carrier

private noncomputable def flagMod (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ℕ → FlagMod k H
  | 0 =>
    { carrier := k, addCommGroup := inferInstance, module := inferInstance,
      comodule := TauCeti.Comodule.trivial (R := k) (C := H) (M := k), finite := inferInstance }
  | m + 1 =>
    let prev := flagMod k H V m
    let _ := prev.addCommGroup
    let _ := prev.module
    let _ := prev.comodule
    let _ := prev.finite
    let _ := TauCeti.Comodule.exteriorPower k H V (m + 1)
    { carrier := prev.carrier ⊗[k] ⋀[k]^(m + 1) V, addCommGroup := inferInstance,
      module := inferInstance,
      comodule := TauCeti.Comodule.tensor k H prev.carrier (⋀[k]^(m + 1) V),
      finite := inferInstance }

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

private noncomputable local instance instFlagModAddCommGroup
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] (m : ℕ) :
    AddCommGroup (flagMod k H V m).carrier := (flagMod k H V m).addCommGroup

private noncomputable local instance instFlagModModule
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] (m : ℕ) :
    Module k (flagMod k H V m).carrier := (flagMod k H V m).module

private noncomputable local instance instFlagModComodule
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] (m : ℕ) :
    Comodule k H (flagMod k H V m).carrier := (flagMod k H V m).comodule

private local instance instFlagModFinite
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] (m : ℕ) :
    Module.Finite k (flagMod k H V m).carrier := (flagMod k H V m).finite

private theorem basePointsRepresentation_injective
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] (g : WithConv (H →ₐ[k] k)) :
    Function.Injective (basePointsRepresentation (H := H) M g) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k M
    (Representation.asGroupHom (basePointsRepresentation (H := H) M) g)).injective

private theorem basePointsRepresentation_tensor_tmul
    {A B : Type u} [AddCommGroup A] [Module k A] [Comodule k H A]
    [AddCommGroup B] [Module k B] [Comodule k H B]
    (g : WithConv (H →ₐ[k] k)) (a : A) (b : B) :
    let _ : Comodule k H (A ⊗[k] B) := TauCeti.Comodule.tensor k H A B
    basePointsRepresentation (H := H) (A ⊗[k] B) g (a ⊗ₜ[k] b) =
      basePointsRepresentation (H := H) A g a ⊗ₜ[k]
        basePointsRepresentation (H := H) B g b := by
  let _ : Comodule k H (A ⊗[k] B) := TauCeti.Comodule.tensor k H A B
  dsimp only
  rw [basePointsRepresentation_apply]
  have h1 := endOfPoint_tensor_tmul (R := k) (H := H) (V := A) (W := B) g.ofConv (1 : k) 1 a b
  rw [mul_one] at h1
  rw [← h1]
  have hA : endOfPoint A g.ofConv (1 ⊗ₜ[k] a) = 1 ⊗ₜ[k] basePointsRepresentation (H :=
    H) A g a := by
    rw [endOfPoint_tmul, one_smul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
  have hB : endOfPoint B g.ofConv (1 ⊗ₜ[k] b) = 1 ⊗ₜ[k] basePointsRepresentation (H :=
    H) B g b := by
    rw [endOfPoint_tmul, one_smul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
  rw [hA, hB, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  simp

private theorem basePointsRepresentation_exteriorPower_eq_map
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (r : ℕ) (g : WithConv (H →ₐ[k] k)) :
    let _ : Comodule k H (⋀[k]^r V) := TauCeti.Comodule.exteriorPower k H V r
    basePointsRepresentation (H := H) (⋀[k]^r V) g =
      exteriorPower.map r (basePointsRepresentation (H := H) V g) := by
  let _ : Comodule k H (⋀[k]^r V) := TauCeti.Comodule.exteriorPower k H V r
  let _ : Comodule k H (ExteriorAlgebra k V) := TauCeti.Comodule.exteriorAlgebra k H V
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ Subtype.ext ?_)
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMulti_apply_coe]
  have hsub := baseChange_subtype_endOfPoint_ιMulti (R := k) (H := H) (M := V) r g.ofConv (1 : k) v
  have hlid : (TensorProduct.lid k (ExteriorAlgebra k V)).toLinearMap ∘ₗ
      (⋀[k]^r V).subtype.baseChange k =
      (⋀[k]^r V).subtype ∘ₗ (TensorProduct.lid k (⋀[k]^r V)).toLinearMap := by
    apply TensorProduct.ext'; intro _ _; simp
  have hlhs := LinearMap.congr_fun hlid
    (endOfPoint (⋀[k]^r V) g.ofConv (1 ⊗ₜ[k] exteriorPower.ιMulti k r v))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hlhs
  rw [← basePointsRepresentation_apply, Submodule.subtype_apply] at hlhs
  rw [← hlhs, hsub, one_smul, ExteriorAlgebra.ιMulti_apply]
  have hstep (i : Fin r)
    : (ExteriorAlgebra.ι k).baseChange k (endOfPoint V g.ofConv (1 ⊗ₜ[k] v i)) =
      1 ⊗ₜ[k] ExteriorAlgebra.ι k (basePointsRepresentation (H := H) V g (v i)) := by
    rw [endOfPoint_tmul, one_smul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
      LinearMap.baseChange_tmul]
  simp only [hstep]
  have hmul := map_list_prod
    (Algebra.TensorProduct.includeRight (R := k) (A := k) (B := ExteriorAlgebra k V))
    (List.ofFn fun i ↦ ExteriorAlgebra.ι k (basePointsRepresentation (H := H) V g (v i)))
  simp only [List.map_ofFn, Function.comp_def, Algebra.TensorProduct.includeRight_apply] at hmul
  rw [← hmul, TensorProduct.lid_tmul, one_smul]; rfl

private noncomputable def mkFlagTensor
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ {m : ℕ}, (∀ i : Fin m, ⋀[k]^(i.val + 1) V) → (flagMod k H V m).carrier
  | 0, _ => (1 : k)
  | m + 1, ω => mkFlagTensor (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m)

private theorem mkFlagTensor_ne_zero
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ {m : ℕ} {ω : ∀ i : Fin m, ⋀[k]^(i.val + 1) V},
      (∀ i, ω i ≠ 0) → mkFlagTensor (H := H) ω ≠ 0
  | 0, _, _ => by change (1 : k) ≠ 0; exact one_ne_zero
  | m + 1, _, hω =>
    tmul_ne_zero_of_ne_zero (A := (flagMod k H V m).carrier) (B := ⋀[k]^(m + 1) V)
      (mkFlagTensor_ne_zero fun i ↦ hω i.castSucc) (hω (Fin.last m))

private theorem basePointsRepresentation_mkFlagTensor
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V]
    (g : WithConv (H →ₐ[k] k)) :
    ∀ {m : ℕ} (ω : ∀ i : Fin m, ⋀[k]^(i.val + 1) V),
      basePointsRepresentation (H := H) (flagMod k H V m).carrier g (mkFlagTensor (H := H) ω) =
        mkFlagTensor (H := H) (fun i ↦
          exteriorPower.map (i.val + 1) (basePointsRepresentation (H := H) V g) (ω i))
  | 0, _ => by
    let _ : Comodule k H k := TauCeti.Comodule.trivial (R := k) (C := H) (M := k)
    exact basePointsRepresentation_eq_of_coact_eq_tmul_one (1 : k) rfl g
  | m + 1, ω => by
    let _ : Comodule k H (⋀[k]^(m + 1) V) := TauCeti.Comodule.exteriorPower k H V (m + 1)
    let _ : Comodule k H ((flagMod k H V m).carrier ⊗[k] ⋀[k]^(m + 1) V) :=
      TauCeti.Comodule.tensor k H (flagMod k H V m).carrier (⋀[k]^(m + 1) V)
    change basePointsRepresentation (H := H) ((flagMod k H V m).carrier ⊗[k] ⋀[k]^(m + 1) V) g
        (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m)) = _
    rw [basePointsRepresentation_tensor_tmul, basePointsRepresentation_mkFlagTensor g,
      basePointsRepresentation_exteriorPower_eq_map]; rfl

private theorem mem_span_mkFlagTensor_iff
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ {m : ℕ} {ω₁ ω₂ : ∀ i : Fin m, ⋀[k]^(i.val + 1) V},
      (∀ i, ω₁ i ≠ 0) →
      (mkFlagTensor (H := H) ω₁ ∈ k ∙ mkFlagTensor (H := H) ω₂ ↔ ∀ i, ω₁ i ∈ k ∙ ω₂ i)
  | 0, _, _, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ Submodule.mem_span_singleton_self (1 : k)⟩
  | m + 1, ω₁, ω₂, hω₁ => by
    change mkFlagTensor (H := H) (fun i ↦ ω₁ i.castSucc) ⊗ₜ[k] ω₁ (Fin.last m) ∈
        k ∙ (mkFlagTensor (H := H) (fun i ↦ ω₂ i.castSucc) ⊗ₜ[k] ω₂ (Fin.last m)) ↔ _
    rw [mem_span_tmul_iff (mkFlagTensor_ne_zero fun i ↦ hω₁ i.castSucc) (hω₁ (Fin.last m)),
      mem_span_mkFlagTensor_iff (fun i ↦ hω₁ i.castSucc)]
    exact ⟨fun ⟨hcast, hlast⟩ i ↦ Fin.lastCases hlast hcast i,
      fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩⟩

private noncomputable def contractWedgeBilin {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {E : Type u} [AddCommGroup E] [Module k E]
    (r s : ℕ) (π₁ : E →ₗ[k] ⋀[k]^(r + 1) V) (π₂ : E →ₗ[k] ⋀[k]^s V)
    (η : ⋀[k]^r (Module.Dual k V)) (ψ : Module.Dual k (⋀[k]^(1 + s) V)) :
    E →ₗ[k] E →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun x y ↦ ψ (exteriorPower.wedge k V 1 s
      ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V r η (π₁ x))) (π₂ y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])

private theorem coe_wedge_one_eq_ι_mul {V : Type u} [AddCommGroup V] [Module k V]
    (s : ℕ) (v : V) (θ : ⋀[k]^s V) :
    (exteriorPower.wedge k V 1 s ((exteriorPower.oneEquiv k V).symm v) θ : ExteriorAlgebra k V) =
      ExteriorAlgebra.ι k v * (θ : ExteriorAlgebra k V) := by
  rw [exteriorPower.coe_wedge, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  simp [ExteriorAlgebra.ιMulti_zero_apply]

private noncomputable def pullBilin {E F : Type u} [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] (π : E →ₗ[k] F) (B : F →ₗ[k] F →ₗ[k] k) :
    E →ₗ[k] E →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y ↦ B (π x) (π y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])

private noncomputable def flagBilinearForms
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ m, Set ((flagMod k H V m).carrier →ₗ[k] (flagMod k H V m).carrier →ₗ[k] k)
  | 0 => ∅
  | m + 1 =>
    {B | ∃ α₁ α₂ β₁ β₂, B = segreBilin (k := k) (A := (flagMod k H V m).carrier)
        (B := ⋀[k]^(m + 1) V) α₁ α₂ β₁ β₂} ∪
    {B | ∃ C ∈ flagBilinearForms m, ∃ β : Module.Dual k (⋀[k]^(m + 1) V),
        B = pullBilin (projLeft (k := k) (A := (flagMod k H V m).carrier) β) C} ∪
    {B | ∃ (α : Module.Dual k (flagMod k H V m).carrier) (η : ⋀[k]^m (Module.Dual k V))
        (ψ : Module.Dual k (⋀[k]^(1 + (m + 1)) V)),
        B = contractWedgeBilin m (m + 1)
          (projRight (k := k) (B := ⋀[k]^(m + 1) V) α)
          (projRight (k := k) (B := ⋀[k]^(m + 1) V) α) η ψ} ∪
    match m with
    | 0 => ∅
    | r + 1 =>
      {B | ∃ (α₀ : Module.Dual k (flagMod k H V r).carrier)
          (β₂ : Module.Dual k (⋀[k]^(r + 2) V))
          (γ : Module.Dual k (flagMod k H V (r + 1)).carrier)
          (η : ⋀[k]^r (Module.Dual k V))
          (ψ : Module.Dual k (⋀[k]^(1 + (r + 2)) V)),
          B = contractWedgeBilin r (r + 2)
            ((projRight (k := k) (A := (flagMod k H V r).carrier) (B := ⋀[k]^(r + 1) V) α₀).comp
              (projLeft (k := k) (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V) β₂))
            (projRight (k := k) (A := (flagMod k H V (r + 1)).carrier)
              (B := ⋀[k]^(r + 2) V) γ) η ψ}

private theorem flagBilinearForms_apply_mkFlagTensor_eq_zero
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ {m : ℕ} {ω : ∀ i : Fin m, ⋀[k]^(i.val + 1) V},
      IsNestedFlag (k := k) ω →
      ∀ B ∈ flagBilinearForms (H := H) (V := V) m,
        B (mkFlagTensor (H := H) ω) (mkFlagTensor (H := H) ω) = 0
  | 0, _, _, _, hB => False.elim hB
  | m + 1, ω, hω, B, hB => by
    have hω_cast : IsNestedFlag (k := k) (fun i : Fin m ↦ ω i.castSucc) :=
      ⟨fun i ↦ hω.1 i.castSucc, fun i hi η ↦ by
        have hi' : i.castSucc.val + 1 < m + 1 := by simp [Nat.lt_succ_of_lt hi]
        simpa using hω.2 i.castSucc hi' η⟩
    rcases hB with ((⟨α₁, α₂, β₁, β₂, rfl⟩ | ⟨C, hC, β, rfl⟩) | ⟨α, η, ψ, rfl⟩) | hnest
    · exact segreBilin_tmul_self α₁ α₂ β₁ β₂ _ _
    · change C (projLeft β (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m)))
        (projLeft β (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m))) = 0
      rw [projLeft_tmul, map_smul, map_smul, LinearMap.smul_apply,
        flagBilinearForms_apply_mkFlagTensor_eq_zero hω_cast C hC, smul_zero, smul_zero]
    · change ψ (exteriorPower.wedge k V 1 (m + 1)
        ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V m η
          (projRight α (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m)))))
        (projRight α (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m)))) = 0
      simp only [projRight_tmul, map_smul, LinearMap.smul_apply]
      have hdecomp : exteriorPower.wedge k V 1 (m + 1)
          ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V m η (ω (Fin.last m))))
          (ω (Fin.last m)) = 0 := Subtype.ext (by
        rw [Submodule.coe_zero, coe_wedge_one_eq_ι_mul]
        exact (exteriorPower.mem_range_ιMulti_iff_forall_ι_contract_mul_eq_zero
          (ω (Fin.last m))).mp (hω.1 (Fin.last m)) η)
      rw [hdecomp, map_zero, smul_zero, smul_zero]
    · cases m with
      | zero => exact False.elim hnest
      | succ r =>
        rcases hnest with ⟨α₀, β₂, γ, η, ψ, rfl⟩
        let a₀ : (flagMod k H V r).carrier :=
          mkFlagTensor (H := H) (fun i : Fin r ↦ ω i.castSucc.castSucc)
        let b₁ : ⋀[k]^(r + 1) V := ω (Fin.last r).castSucc
        let c₂ : ⋀[k]^(r + 2) V := ω (Fin.last (r + 1))
        let prev : (flagMod k H V (r + 1)).carrier := mkFlagTensor (H := H) (fun i ↦ ω i.castSucc)
        have h1 : projRight α₀ (projLeft (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V)
            β₂ ((a₀ ⊗ₜ[k] b₁) ⊗ₜ[k] c₂)) = (β₂ c₂ * α₀ a₀) • b₁ :=
          projRight_projLeft_tmul α₀ β₂ a₀ b₁ c₂
        have h2 : projRight (A := (flagMod k H V (r + 1)).carrier) γ (prev ⊗ₜ[k] c₂) =
            γ prev • c₂ := projRight_tmul γ prev c₂
        change ψ (exteriorPower.wedge k V 1 (r + 2)
          ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V r η
            (projRight α₀ (projLeft (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V)
              β₂ ((a₀ ⊗ₜ[k] b₁) ⊗ₜ[k] c₂)))))
          (projRight (A := (flagMod k H V (r + 1)).carrier) γ (prev ⊗ₜ[k] c₂))) = 0
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply]
        have hzero : exteriorPower.wedge k V 1 (r + 2)
            ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V r η b₁)) c₂ = 0 :=
          Subtype.ext (by
            rw [Submodule.coe_zero, coe_wedge_one_eq_ι_mul]
            exact hω.2 (Fin.last r).castSucc (by simp) η)
        rw [hzero, map_zero, smul_zero, smul_zero]

private theorem exists_isNestedFlag_of_flagBilinearForms
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V] :
    ∀ {m : ℕ} {f : (flagMod k H V m).carrier}, f ≠ 0 →
      (∀ B ∈ flagBilinearForms (H := H) (V := V) m, B f f = 0) →
      ∃ (c : k) (ω : ∀ i : Fin m, ⋀[k]^(i.val + 1) V),
        c ≠ 0 ∧ (∀ i, ω i ≠ 0) ∧ IsNestedFlag (k := k) ω ∧ f = c • mkFlagTensor (H := H) ω
  | 0, f, hf, _ => by
    let fk : k := f
    exact ⟨fk, fun i ↦ Fin.elim0 i, hf, fun i ↦ Fin.elim0 i,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, by change fk = fk • (1 : k); simp⟩
  | m + 1, f, hf, hB => by
    obtain ⟨f', ω_last, rfl⟩ :=
      exists_eq_tmul_of_forall_segreBilin_eq_zero (k := k) (A := (flagMod k H V m).carrier)
        (B := ⋀[k]^(m + 1) V) (z := f) fun α₁ α₂ β₁ β₂ ↦
        hB _ (Or.inl (Or.inl (Or.inl ⟨α₁, α₂, β₁, β₂, rfl⟩)))
    have hf' : f' ≠ 0 := fun h0 ↦ hf (by
      change f' ⊗ₜ[k] ω_last = 0; rw [h0, TensorProduct.zero_tmul])
    have hω_last : ω_last ≠ 0 := fun h0 ↦ hf (by
      change f' ⊗ₜ[k] ω_last = 0; rw [h0, TensorProduct.tmul_zero])
    obtain ⟨β_last, hβ_last⟩ := exists_dual_eq_one k hω_last
    have hB_prev : ∀ C ∈ flagBilinearForms (H := H) (V := V) m, C f' f' = 0 := fun C hC ↦ by
      have h := hB _ (Or.inl (Or.inl (Or.inr ⟨C, hC, β_last, rfl⟩)))
      change C (projLeft β_last (f' ⊗ₜ[k] ω_last)) (projLeft β_last (f' ⊗ₜ[k] ω_last)) = 0 at h
      simpa [projLeft_tmul, hβ_last] using h
    obtain ⟨c, ω', hc, hω'_ne, hω'_flag, hf'_eq⟩ :=
      exists_isNestedFlag_of_flagBilinearForms hf' hB_prev
    let ω : ∀ i : Fin (m + 1), ⋀[k]^(i.val + 1) V := Fin.lastCases ω_last ω'
    have hω_cast (i : Fin m) : ω i.castSucc = ω' i := Fin.lastCases_castSucc i
    have hω_last_eq : ω (Fin.last m) = ω_last := Fin.lastCases_last
    have hω_ne : ∀ i : Fin (m + 1), ω i ≠ 0 :=
      Fin.lastCases (by simpa [hω_last_eq] using hω_last)
        (fun i ↦ by simpa [hω_cast] using hω'_ne i)
    obtain ⟨α_prev, hα_prev⟩ := exists_dual_eq_one k hf'
    have hdecomp_last : ω_last ∈ Set.range (exteriorPower.ιMulti k (m + 1)) := by
      rw [exteriorPower.mem_range_ιMulti_iff_forall_ι_contract_mul_eq_zero]
      intro η
      have h0 : exteriorPower.wedge k V 1 (m + 1)
          ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V m η ω_last))
          ω_last = 0 := by
        rw [← Module.forall_dual_apply_eq_zero_iff k]
        intro ψ
        have h := hB _ (Or.inl (Or.inr ⟨α_prev, η, ψ, rfl⟩))
        change ψ (exteriorPower.wedge k V 1 (m + 1)
          ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V m η
            (projRight α_prev (f' ⊗ₜ[k] ω_last))))
          (projRight α_prev (f' ⊗ₜ[k] ω_last))) = 0 at h
        simpa [projRight_tmul, hα_prev] using h
      rw [← coe_wedge_one_eq_ι_mul, h0, Submodule.coe_zero]
    have hnest_all : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1)
        (η : ⋀[k]^i.val (Module.Dual k V)),
        ExteriorAlgebra.ι k (exteriorPower.contract k V i.val η (ω i)) *
          (ω ⟨i.val + 1, hi⟩ : ExteriorAlgebra k V) = 0 := by
      intro i hi η
      by_cases hilt : i.val + 1 < m
      · have hωi : ω i = ω' ⟨i.val, by omega⟩ := hω_cast ⟨i.val, by omega⟩
        have hωi1 : ω ⟨i.val + 1, hi⟩ = ω' ⟨i.val + 1, hilt⟩ := hω_cast ⟨i.val + 1, hilt⟩
        rw [hωi, hωi1]
        exact hω'_flag.2 ⟨i.val, by omega⟩ hilt η
      · cases m with
        | zero => omega
        | succ r =>
          have hir : i.val = r := by omega
          have hi_eq : i = (Fin.last r).castSucc := Fin.ext (by simp [hir])
          have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (r + 2)) = Fin.last (r + 1) :=
            Fin.ext (by simp [hir])
          subst hi_eq
          have hlast_r : ω (Fin.last r).castSucc = ω' (Fin.last r) := hω_cast (Fin.last r)
          let f₀ : (flagMod k H V r).carrier :=
            c • mkFlagTensor (H := H) (fun j : Fin r ↦ ω' j.castSucc)
          have hf₀_ne : f₀ ≠ 0 :=
            smul_ne_zero hc (mkFlagTensor_ne_zero fun j ↦ hω'_ne j.castSucc)
          have hf'_decomp : f' = f₀ ⊗ₜ[k] ω' (Fin.last r) := by
            rw [hf'_eq]
            change c • (mkFlagTensor (H := H) (fun j : Fin r ↦ ω' j.castSucc) ⊗ₜ[k]
              ω' (Fin.last r)) = _
            rw [TensorProduct.smul_tmul']
          obtain ⟨α₀, hα₀⟩ := exists_dual_eq_one k hf₀_ne
          have h0 : exteriorPower.wedge k V 1 (r + 2)
              ((exteriorPower.oneEquiv k V).symm
                (exteriorPower.contract k V r η (ω' (Fin.last r))))
              ω_last = 0 := by
            rw [← Module.forall_dual_apply_eq_zero_iff k]
            intro ψ
            have h := hB _ (Or.inr ⟨α₀, β_last, α_prev, η, ψ, rfl⟩)
            have h1 : projRight α₀
                (projLeft (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V)
                  β_last ((f₀ ⊗ₜ[k] ω' (Fin.last r)) ⊗ₜ[k] ω_last)) = ω' (Fin.last r) := by
              rw [projRight_projLeft_tmul, hβ_last, hα₀, mul_one, one_smul]
            have h2 : projRight (A := (flagMod k H V (r + 1)).carrier) α_prev
                (f' ⊗ₜ[k] ω_last) = ω_last := by
              rw [projRight_tmul, hα_prev, one_smul]
            change ψ (exteriorPower.wedge k V 1 (r + 2)
              ((exteriorPower.oneEquiv k V).symm (exteriorPower.contract k V r η
                (projRight α₀ (projLeft (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V)
                  β_last (f' ⊗ₜ[k] ω_last)))))
              (projRight (A := (flagMod k H V (r + 1)).carrier) α_prev (f' ⊗ₜ[k] ω_last))) = 0 at h
            rw [h2] at h
            have h1' : projRight α₀
                (projLeft (A := (flagMod k H V r).carrier ⊗[k] ⋀[k]^(r + 1) V)
                  β_last (f' ⊗ₜ[k] ω_last)) = ω' (Fin.last r) := by
              rw [hf'_decomp]; exact h1
            rwa [h1'] at h
          rw [hi1_eq, hω_last_eq, hlast_r, ← coe_wedge_one_eq_ι_mul]
          exact congrArg Subtype.val h0
    refine ⟨c, ω, hc, hω_ne,
      ⟨Fin.lastCases (by simpa [hω_last_eq] using hdecomp_last)
        (fun i ↦ by simpa [hω_cast] using hω'_flag.1 i), hnest_all⟩, ?_⟩
    change f' ⊗ₜ[k] ω_last =
      c • (mkFlagTensor (H := H) (fun i ↦ ω i.castSucc) ⊗ₜ[k] ω (Fin.last m))
    rw [hf'_eq, ← TensorProduct.smul_tmul', hω_last_eq]
    congr 2; congr 1; funext i; exact (hω_cast i).symm

private theorem topologicalKrullDim_le_of_add_eq
    {a b d₁ d₂ c : WithBot ℕ∞} (h₁ : a + d₁ = c) (h₂ : b + d₂ = c)
    (hd : d₂ ≤ d₁) (hd₂_bot : d₂ ≠ ⊥) (hd₂_top : d₂ ≠ ⊤) : a ≤ b := by
  have hle_sum : a + d₂ ≤ b + d₂ :=
    (add_le_add le_rfl hd).trans (h₁.trans h₂.symm).le
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, d₂ = (n₂ : WithBot ℕ∞) := by
    cases d₂ with
    | bot => exact absurd rfl hd₂_bot
    | coe x =>
      cases x with
      | top => exact absurd rfl hd₂_top
      | coe n => exact ⟨n, rfl⟩
  rw [hn₂] at hle_sum
  cases a with
  | bot => exact bot_le
  | coe xa =>
    cases b with
    | bot => exact absurd hle_sum (by simp)
    | coe xb =>
      have hcoe : xa + (n₂ : ℕ∞) ≤ xb + (n₂ : ℕ∞) :=
        WithBot.coe_le_coe.mp (by simpa [WithBot.coe_add] using hle_sum)
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (ENat.natCast_ne_top n₂)).mp hcoe)

private theorem isSolvable_of_faithful_upperTriangular
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV_faith : IsFaithful (k := k) (H := H) (V := V))
    {n : ℕ} (fV : Module.Basis (Fin n) k V) (D : TauCeti.HopfIdeal k H)
    (hD_ut : ∀ q : WithConv ((H ⧸ D.toIdeal) →ₐ[k] k),
      (LinearMap.toMatrix fV fV (basePointsRepresentation (H := H) V
        (quotientPointsHom (_root_.CommHopfAlgCat.of k H) D
          (CommAlgCat.of k k) q))).IsUpperTriangular) :
    Group.IsSolvable (WithConv ((H ⧸ D.toIdeal) →ₐ[k] k)) := by
  let toGL : WithConv (H →ₐ[k] k) →* GL (Fin n) k :=
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv fV).toMulEquiv).toMonoidHom.comp
      (Representation.asGroupHom (basePointsRepresentation (H := H) V))
  have hact (g : WithConv (H →ₐ[k] k)) (x : k ⊗[k] V) :
      pointsAction (A := k) V g x =
        (TensorProduct.lid k V).symm (basePointsRepresentation (H :=
          H) V g (TensorProduct.lid k V x)) := by
    apply (TensorProduct.lid k V).injective
    rw [LinearEquiv.apply_symm_apply]
    induction x using TensorProduct.inductionOn with
    | tmul r v =>
      change TensorProduct.lid k V ((pointsAction (A := k) V g : k ⊗[k] V →ₗ[k] k ⊗[k] V)
        (r ⊗ₜ[k] v)) = _
      rw [pointsAction_toLinearMap, endOfPoint_tmul, map_smul, TensorProduct.lid_tmul, map_smul,
        endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation, TensorProduct.lid_tmul, one_smul]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]
  have htoGL_inj : Function.Injective toGL := by
    intro g₁ g₂ heq
    have hrep := (Units.mapEquiv (LinearMap.toMatrixAlgEquiv fV).toMulEquiv).injective heq
    apply pointsAction_injective_of_isFaithful (K := k) hV_faith
    apply LinearEquiv.ext; intro x
    have hmap := LinearMap.congr_fun
      (congrArg (fun u : LinearMap.GeneralLinearGroup k V ↦ (u : V →ₗ[k] V)) hrep)
      (TensorProduct.lid k V x)
    rw [hact g₁ x, hact g₂ x]; exact congrArg (TensorProduct.lid k V).symm hmap
  let qD := quotientPointsHom (_root_.CommHopfAlgCat.of k H) D (CommAlgCat.of k k)
  let emb : WithConv ((H ⧸ D.toIdeal) →ₐ[k] k) →* TauCeti.upperTriangularGroup (Fin n) k :=
    (toGL.comp qD.hom).codRestrict (TauCeti.upperTriangularGroup (Fin n) k) fun q ↦
      TauCeti.UpperTriangularGroup.mem_iff.mpr (hD_ut q)
  exact Group.isSolvable_of_isSolvable_injective (f := emb) fun q₁ q₂ h ↦
    quotientPointsHom_injective (_root_.CommHopfAlgCat.of k H) D (CommAlgCat.of k k)
      (htoGL_inj (congrArg Subtype.val h))

private theorem line_stabilizer_of_baseChange_eq
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    {L : Submodule k M} (hL : Module.finrank k L = 1) :
    ∃ m : M, m ≠ 0 ∧ ∀ a : WithConv (H →ₐ[k] k),
      (L.baseChange k).map (endOfPoint M a.ofConv) = L.baseChange k ↔
        basePointsRepresentation (H := H) M a m ∈ k ∙ m := by
  have _ : Nontrivial L := Module.nontrivial_of_finrank_eq_succ hL
  obtain ⟨⟨m, hm_mem⟩, hm_ne0⟩ := exists_ne (0 : L)
  have hm_ne : m ≠ 0 := fun h ↦ hm_ne0 (Subtype.ext h)
  have hL_eq : L = k ∙ m := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem m L).mpr hm_mem)
    (by rw [finrank_span_singleton hm_ne, hL])).symm
  refine ⟨m, hm_ne, fun a ↦ ?_⟩
  rw [hL_eq, ← Submodule.stabilizerHopfIdeal_le_ker_iff (H := H) (k ∙ m) a]
  have hker :
      ((k ∙ m).stabilizerHopfIdeal H).toIdeal ≤ RingHom.ker (RingHomClass.toRingHom a.ofConv) ↔
      a ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) := by
    rw [mem_quotientPointsSubgroup_iff]; exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩
  rw [hker, Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff]
  exact map_span_singleton_eq_iff (basePointsRepresentation_injective (M := M) a) hm_ne

private theorem exists_chevalley_line_stabilizer
    [Algebra.FiniteType k H] (B : TauCeti.HopfIdeal k H) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M)
      (_ : Module.Finite k M) (m : M), m ≠ 0 ∧
      ∀ a : WithConv (H →ₐ[k] k),
        a ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) B (CommAlgCat.of k k) ↔
          basePointsRepresentation (H := H) M a m ∈ k ∙ m := by
  have _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨VC, dC, hVC_fin, LC, hLC_dim, _, hLC_stab⟩ :=
    TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer.{u, u, u}
      (H := _root_.CommHopfAlgCat.of k H) B (IsNoetherian.noetherian B.toIdeal)
  let _ : AddCommGroup VC := Module.addCommMonoidToAddCommGroup k
  let _ : Module.Finite k VC := hVC_fin
  let _ : Comodule k H (⋀[k]^dC VC) := TauCeti.Comodule.exteriorPower k H VC dC
  obtain ⟨m, hm_ne, hm_eq⟩ := line_stabilizer_of_baseChange_eq (H := H) hLC_dim
  exact ⟨⋀[k]^dC VC, inferInstance, inferInstance, inferInstance, inferInstance, m, hm_ne,
    fun a ↦ (hLC_stab (CommAlgCat.of k k) a).trans (hm_eq a)⟩

private theorem upperTriangular_preserves_flag
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (B : TauCeti.HopfIdeal k H) {n : ℕ} (bV : Module.Basis (Fin n) k V)
    (hbV_ut : ∀ p q : Fin n, q < p →
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) B).hom
        (coefficientMatrix (C := H) bV p q) = 0)
    (a : WithConv (H →ₐ[k] k))
    (ha : a ∈ quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) B (CommAlgCat.of k k))
    (i : Fin (n - 1)) :
    let ω₀ := exteriorPower.ιMulti k (i.val + 1) (fun j : Fin (i.val + 1) ↦ bV ⟨j.val, by omega⟩)
    exteriorPower.map (i.val + 1) (basePointsRepresentation (H := H) V a) ω₀ ∈ k ∙ ω₀ := by
  intro ω₀
  let T := basePointsRepresentation (H := H) V a
  let W_i : Submodule k V :=
    Submodule.span k (Set.range fun j : Fin (i.val + 1) ↦ bV ⟨j.val, by omega⟩)
  have hT_coord (p q : Fin n) (hpq : q < p) : bV.coord p (T (bV q)) = 0 := by
    have ha_ker : ∀ x ∈ B, a.ofConv x = 0 :=
      (mem_quotientPointsSubgroup_iff (_root_.CommHopfAlgCat.of k H) B (CommAlgCat.of k k) a).mp ha
    let aB := liftQuotientPoint (_root_.CommHopfAlgCat.of k H) B (CommAlgCat.of k k) a ha_ker
    have hcoeff : a.ofConv (coefficientMatrix (C := H) bV p q) =
        aB.ofConv ((CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) B).hom
          (coefficientMatrix (C := H) bV p q)) := by
      rw [CommHopfAlgCat.mkQuotient_apply]
      exact (liftQuotientPoint_mk (_root_.CommHopfAlgCat.of k H) B (CommAlgCat.of k k) a
        ha_ker _).symm
    rw [← apply_matrixCoefficient a (bV.coord p) (bV q), ← coefficientMatrix_apply, hcoeff,
      hbV_ut p q hpq, map_zero]
  have hT_maps : ∀ w ∈ W_i, T w ∈ W_i := fun w hw ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun _ _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hw
    rintro _ ⟨j, rfl⟩
    rw [← bV.sum_repr (T (bV ⟨j.val, by omega⟩))]
    refine sum_mem fun p _ ↦ ?_
    by_cases hp : p.val < i.val + 1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.val, hp⟩, rfl⟩)
    · have hz := hT_coord p ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      rw [Module.Basis.coord_apply] at hz; rw [hz, zero_smul]; exact zero_mem _
  have hli : LinearIndependent k (fun j : Fin (i.val + 1) ↦ bV ⟨j.val, by omega⟩) :=
    bV.linearIndependent.comp _ (fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  let bExt := (Module.Basis.span hli).exteriorPower (i.val + 1)
  have _ : FiniteDimensional k (⋀[k]^(i.val + 1) W_i) := Module.Finite.of_basis bExt
  have hdim_ext : Module.finrank k (⋀[k]^(i.val + 1) W_i) = 1 := by
    rw [Module.finrank_eq_card_basis bExt, Fintype.card_eq_one_iff]
    refine ⟨⟨Finset.univ, by simp [Set.powersetCard]⟩, fun ⟨s, hs⟩ ↦ Subtype.ext ?_⟩
    exact Finset.eq_univ_of_card s (by simpa [Set.powersetCard] using hs)
  have hω₀_ne : ω₀ ≠ 0 := ιMulti_ne_zero_of_linearIndependent hli
  have hω₀_mem : ω₀ ∈ LinearMap.range (exteriorPower.map (i.val + 1) W_i.subtype) :=
    ⟨exteriorPower.ιMulti k (i.val + 1) (fun j : Fin (i.val + 1) ↦
      ⟨bV ⟨j.val, by omega⟩, Submodule.subset_span ⟨j, rfl⟩⟩),
      by rw [exteriorPower.map_apply_ιMulti]; rfl⟩
  have hle_span : k ∙ ω₀ ≤ LinearMap.range (exteriorPower.map (i.val + 1) W_i.subtype) :=
    (Submodule.span_singleton_le_iff_mem ω₀ _).mpr hω₀_mem
  have hrange_fin : Module.finrank k
      (LinearMap.range (exteriorPower.map (i.val + 1) W_i.subtype)) = 1 :=
    le_antisymm ((LinearMap.finrank_range_le _).trans hdim_ext.le)
      ((finrank_span_singleton hω₀_ne).symm.trans_le (Submodule.finrank_mono hle_span))
  have hrange_eq : LinearMap.range (exteriorPower.map (i.val + 1) W_i.subtype) = k ∙ ω₀ :=
    (Submodule.eq_of_le_of_finrank_eq hle_span
      (by rw [finrank_span_singleton hω₀_ne, hrange_fin])).symm
  rw [← hrange_eq]
  obtain ⟨θ, hθ⟩ := hω₀_mem
  have hcomp : T ∘ₗ W_i.subtype = W_i.subtype ∘ₗ T.restrict hT_maps := rfl
  rw [← hθ, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp, exteriorPower.map_comp,
    LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

private theorem stabilizer_solvable_of_mem_flagBilin
    {M V : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V]
    (hV_faith : IsFaithful (k := k) (H := H) (V := V))
    {n : ℕ} (hdimV : Module.finrank k V = n)
    {z : M ⊗[k] (flagMod k H V (n - 1)).carrier} (hz : z ≠ 0)
    (hsegre : ∀ α₁ α₂ β₁ β₂,
      segreBilin (k := k) (A := M) (B := (flagMod k H V (n - 1)).carrier) α₁ α₂ β₁ β₂ z z = 0)
    (hflag : ∀ C ∈ flagBilinearForms (H := H) (V := V) (n - 1), ∀ α : Module.Dual k M,
      pullBilin (projRight (k := k) (A := M) (B := (flagMod k H V (n - 1)).carrier) α) C z z = 0) :
    let _ : Comodule k H (M ⊗[k] (flagMod k H V (n - 1)).carrier) :=
      TauCeti.Comodule.tensor k H M (flagMod k H V (n - 1)).carrier
    Group.IsSolvable (WithConv ((H ⧸ ((k ∙ z).stabilizerHopfIdeal H).toIdeal) →ₐ[k] k)) := by
  let FT := (flagMod k H V (n - 1)).carrier
  let _ : Comodule k H (M ⊗[k] FT) := TauCeti.Comodule.tensor k H M FT
  obtain ⟨m', f', rfl⟩ := exists_eq_tmul_of_forall_segreBilin_eq_zero hsegre
  have hm'_ne : m' ≠ 0 := fun h0 ↦ hz (by rw [h0, TensorProduct.zero_tmul])
  have hf'_ne : f' ≠ 0 := fun h0 ↦ hz (by rw [h0, TensorProduct.tmul_zero])
  obtain ⟨α', hα'⟩ := exists_dual_eq_one k hm'_ne
  have hf'_forms : ∀ C ∈ flagBilinearForms (H := H) (V := V) (n - 1), C f' f' = 0 :=
    fun C hC ↦ by
      have h := hflag C hC α'
      change C (projRight α' (m' ⊗ₜ[k] f')) (projRight α' (m' ⊗ₜ[k] f')) = 0 at h
      simpa [projRight_tmul, hα'] using h
  obtain ⟨c, ω, hc, hω_ne, hω_flag, rfl⟩ :=
    exists_isNestedFlag_of_flagBilinearForms hf'_ne hf'_forms
  obtain ⟨fV, hfV_ut⟩ := exists_basis_upperTriangular_of_isNestedFlag hdimV hω_ne hω_flag
  let zvec : M ⊗[k] FT := m' ⊗ₜ[k] (c • mkFlagTensor (H := H) ω)
  let D : TauCeti.HopfIdeal k H := (k ∙ zvec).stabilizerHopfIdeal H
  refine isSolvable_of_faithful_upperTriangular hV_faith fV D fun q ↦ ?_
  let a := quotientPointsHom (_root_.CommHopfAlgCat.of k H) D (CommAlgCat.of k k) q
  have ha_map : (k ∙ zvec).map (basePointsRepresentation (H := H) (M ⊗[k] FT) a) = k ∙ zvec :=
    (Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (k ∙ zvec) a).mp
      (quotientPointsHom_mem_quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) D
        (CommAlgCat.of k k) q)
  have ha_mem : basePointsRepresentation (H := H) (M ⊗[k] FT) a zvec ∈ k ∙ zvec :=
    ha_map ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self zvec)
  have haz : basePointsRepresentation (H := H) (M ⊗[k] FT) a zvec =
      basePointsRepresentation (H := H) M a m' ⊗ₜ[k]
        (c • mkFlagTensor (H := H) (fun i ↦
          exteriorPower.map (i.val + 1) (basePointsRepresentation (H := H) V a) (ω i))) := by
    change basePointsRepresentation (H := H) (M ⊗[k] FT) a
      (m' ⊗ₜ[k] (c • mkFlagTensor (H := H) ω)) = _
    rw [basePointsRepresentation_tensor_tmul, map_smul, basePointsRepresentation_mkFlagTensor]
  have ham'_ne : basePointsRepresentation (H := H) M a m' ≠ 0 := fun h0 ↦
    hm'_ne (basePointsRepresentation_injective (M := M) a (by rw [h0, map_zero]))
  have haω_ne (i : Fin (n - 1)) :
      exteriorPower.map (i.val + 1) (basePointsRepresentation (H := H) V a) (ω i) ≠ 0 := fun h0 ↦
    hω_ne i (exteriorPower.map_injective_field
      (basePointsRepresentation_injective (M := V) a) (by rw [h0, map_zero]))
  rw [haz] at ha_mem
  have hft_mem :=
    ((mem_span_tmul_iff ham'_ne (smul_ne_zero hc (mkFlagTensor_ne_zero haω_ne))).mp ha_mem).2
  have hft_mem' : mkFlagTensor (H := H) (fun i ↦
        exteriorPower.map (i.val + 1) (basePointsRepresentation (H := H) V a) (ω i)) ∈
      k ∙ mkFlagTensor (H := H) ω := by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hft_mem
    rw [smul_comm] at hd
    exact Submodule.mem_span_singleton.mpr ⟨d, smul_right_injective FT hc hd⟩
  let Ta : V ≃ₗ[k] V := LinearMap.GeneralLinearGroup.generalLinearEquiv k V
    (Representation.asGroupHom (basePointsRepresentation (H := H) V) a)
  exact hfV_ut Ta ((mem_span_mkFlagTensor_iff haω_ne).mp hft_mem')

end ComoduleHelpers

section MainTheorem

attribute [local instance] instFlagModAddCommGroup instFlagModModule
  instFlagModComodule instFlagModFinite

/-- **Projective realization of `G / B`.** Over an algebraically closed field `k`, for a smooth
affine algebraic group represented by a finite-type commutative Hopf algebra `H` and a Borel
subgroup cut out by a Hopf ideal `B`, there exists a finite-dimensional `H`-comodule `N` and a
unimodular vector `u : N` whose projective orbit is closed and whose rational-point stabilizer is
precisely `B(k)`. -/
theorem exists_closed_projectiveOrbit_of_isBorelOverAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    (B : TauCeti.HopfIdeal k H.obj)
    (hB : TauCeti.HopfIdeal.IsBorelOverAlgClosed k H B) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module k N) (_ : Comodule k H N)
      (_ : Module.Finite k N) (u : N) (hu : Module.IsUnimodular k u),
      IsClosed (Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H) u hu)) ∧
      ∀ a : WithConv (H →ₐ[k] k),
        a ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) ↔
          TauCeti.Comodule.projectiveOrbitMap (H := H) u hu (AlgHom.kernelPoint a.ofConv) =
            TauCeti.Comodule.projectiveOrbitMap (H := H) u hu
              (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) := by
  classical
  let _ : Algebra.Smooth k H := (TauCeti.smoothCommHopfAlgProperty_iff H.obj).mp hsmooth
  let _ : IsReduced H := TauCeti.isReduced_of_smooth k H
  obtain ⟨Vcat, hV_faith⟩ := TauCeti.Comodule.exists_isFaithful (k := k) (H := H)
  let V : Type u := Vcat
  let _ : FiniteDimensional k V := hV_faith.finite
  have hB_cand : TauCeti.HopfIdeal.IsBorelCandidate k H B :=
    ((TauCeti.HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  let HB := TauCeti.FiniteTypeCommHopfAlgCat.quotient H B
  let _ : Algebra.Smooth k HB := (TauCeti.smoothCommHopfAlgProperty_iff HB.obj).mp hB_cand.smooth
  let _ : IsReduced HB := TauCeti.isReduced_of_smooth k HB
  let qB := (CommHopfAlgCat.mkQuotient H.obj B).hom
  let _ : Comodule k HB V := TauCeti.Comodule.Corestrict qB.toCoalgHom
  obtain ⟨n, bV, hbV_ut, _⟩ :=
    TauCeti.Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable
      (k := k) (H := HB) (M := V) hB_cand.geometricallyConnected hB_cand.geometricallySolvable
  have hbV_ut' (p q : Fin n) (hpq : q < p) :
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) B).hom
        (TauCeti.Comodule.coefficientMatrix (C := H) bV p q) = 0 := by
    have h := hbV_ut hpq
    rwa [TauCeti.Comodule.coefficientMatrix_corestrict (R := k) (C := H) (D := HB) bV qB.toCoalgHom,
      Matrix.map_apply] at h
  have hdimV : Module.finrank k V = n := by rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  obtain ⟨M, _, _, _, _, m, hm_ne, hm_stab⟩ := exists_chevalley_line_stabilizer (k := k) (H := H) B
  let FT : Type u := (flagMod k H V (n - 1)).carrier
  let E : Type u := M ⊗[k] FT
  let _ : Comodule k H E := TauCeti.Comodule.tensor k H M FT
  let ω₀ : ∀ i : Fin (n - 1), ⋀[k]^(i.val + 1) V := fun i ↦
    exteriorPower.ιMulti k (i.val + 1) (fun j : Fin (i.val + 1) ↦ bV ⟨j.val, by omega⟩)
  have hω₀_ne (i : Fin (n - 1)) : ω₀ i ≠ 0 := ιMulti_ne_zero_of_linearIndependent
    (bV.linearIndependent.comp _ (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)))
  let u : E := m ⊗ₜ[k] mkFlagTensor (H := H) ω₀
  have hu_ne : u ≠ 0 := tmul_ne_zero_of_ne_zero hm_ne (mkFlagTensor_ne_zero hω₀_ne)
  have hu : Module.IsUnimodular k u := isUnimodular_of_ne_zero hu_ne
  have hact_u (g : WithConv (H →ₐ[k] k)) :
      TauCeti.Comodule.basePointsRepresentation (H := H) E g u =
        TauCeti.Comodule.basePointsRepresentation (H := H) M g m ⊗ₜ[k]
          mkFlagTensor (H := H) (fun i ↦ exteriorPower.map (i.val + 1)
            (TauCeti.Comodule.basePointsRepresentation (H := H) V g) (ω₀ i)) := by
    change TauCeti.Comodule.basePointsRepresentation (H := H) (M ⊗[k] FT) g
      (m ⊗ₜ[k] mkFlagTensor (H := H) ω₀) = _
    rw [basePointsRepresentation_tensor_tmul, basePointsRepresentation_mkFlagTensor]
  have hu_stab (a : WithConv (H →ₐ[k] k)) :
      a ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) ↔
        TauCeti.Comodule.projectiveOrbitMap (H := H) u hu (AlgHom.kernelPoint a.ofConv) =
          TauCeti.Comodule.projectiveOrbitMap (H := H) u hu
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) := by
    rw [TauCeti.Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff u hu a,
      map_span_singleton_eq_iff (basePointsRepresentation_injective (M := E) a) hu_ne, hact_u]
    have ham_ne : TauCeti.Comodule.basePointsRepresentation (H := H) M a m ≠ 0 := fun h0 ↦
      hm_ne (basePointsRepresentation_injective (M := M) a (by rw [h0, map_zero]))
    have haω_ne (i : Fin (n - 1)) :
        exteriorPower.map (i.val + 1)
          (TauCeti.Comodule.basePointsRepresentation (H := H) V a) (ω₀ i) ≠ 0 := fun h0 ↦
      hω₀_ne i (exteriorPower.map_injective_field
        (basePointsRepresentation_injective (M := V) a) (by rw [h0, map_zero]))
    change _ ↔ _ ∈ k ∙ (m ⊗ₜ[k] mkFlagTensor (H := H) ω₀)
    rw [mem_span_tmul_iff ham_ne (mkFlagTensor_ne_zero haω_ne), mem_span_mkFlagTensor_iff haω_ne]
    exact ⟨fun ha ↦ ⟨(hm_stab a).mp ha, fun i ↦ upperTriangular_preserves_flag B bV hbV_ut' a ha i⟩,
      fun ⟨hm', _⟩ ↦ (hm_stab a).mpr hm'⟩
  let ℱ : Set (E →ₗ[k] E →ₗ[k] k) :=
    {P | ∃ α₁ α₂ β₁ β₂, P = segreBilin (k := k) (A := M) (B := FT) α₁ α₂ β₁ β₂} ∪
    {P | ∃ C ∈ flagBilinearForms (H := H) (V := V) (n - 1), ∃ α : Module.Dual k M,
        P = pullBilin (projRight (k := k) (A := M) (B := FT) α) C}
  let bE := Module.finBasis k E
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k E)
  let Z : Set (Proj 𝒜) := ProjectiveSpectrum.zeroLocus 𝒜 (quadPoly bE '' ℱ)
  have huZ : Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H) u hu) ⊆ Z := by
    refine range_projectiveOrbitMap_subset_zeroLocus_quadPoly bE ℱ u hu fun P hP g ↦ ?_
    rw [hact_u]
    rcases hP with ⟨α₁, α₂, β₁, β₂, rfl⟩ | ⟨C, hC, α, rfl⟩
    · exact segreBilin_tmul_self α₁ α₂ β₁ β₂ _ _
    · change C (projRight α _) (projRight α _) = 0
      rw [projRight_tmul, map_smul, map_smul, LinearMap.smul_apply]
      have hli_g : LinearIndependent k
          (fun j : Fin n ↦ TauCeti.Comodule.basePointsRepresentation (H := H) V g (bV j)) :=
        bV.linearIndependent.map' _
          (LinearMap.ker_eq_bot.mpr (basePointsRepresentation_injective (M := V) g))
      have hflag_g : IsNestedFlag (k := k) (fun i : Fin (n - 1) ↦
          exteriorPower.map (i.val + 1)
            (TauCeti.Comodule.basePointsRepresentation (H := H) V g) (ω₀ i)) := by
        convert isNestedFlag_of_linearIndependent (m := n - 1) (by omega) hli_g using 1
        funext i; exact exteriorPower.map_apply_ιMulti _ _
      rw [flagBilinearForms_apply_mkFlagTensor_eq_zero hflag_g C hC, smul_zero, smul_zero]
  have hclosed : IsClosed (Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H) u hu)) := by
    refine TauCeti.Comodule.isClosed_range_projectiveOrbitMap_of_forall_mem
      u hu (ProjectiveSpectrum.isClosed_zeroLocus 𝒜 (quadPoly bE '' ℱ)) huZ fun z hz hzZ ↦ ?_
    let D : TauCeti.HopfIdeal k H.obj := (k ∙ z).stabilizerHopfIdeal H
    have hD_stab (a : WithConv (H →ₐ[k] k)) :
        a ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) D
            (CommAlgCat.of k k) ↔
          TauCeti.Comodule.projectiveOrbitMap (H := H) z hz (AlgHom.kernelPoint a.ofConv) =
            TauCeti.Comodule.projectiveOrbitMap (H := H) z hz
              (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) := by
      rw [Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff,
        TauCeti.Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff]
    have _ : Group.IsSolvable (WithConv ((H ⧸ D.toIdeal) →ₐ[k] k)) :=
      stabilizer_solvable_of_mem_flagBilin hV_faith hdimV (ne_zero_of_isUnimodular hz)
        (fun α₁ α₂ β₁ β₂ ↦
          bilin_eq_zero_of_mem_zeroLocus_quadPoly bE ℱ z hz hzZ (Or.inl ⟨α₁, α₂, β₁, β₂, rfl⟩))
        (fun C hC α ↦
          bilin_eq_zero_of_mem_zeroLocus_quadPoly bE ℱ z hz hzZ (Or.inr ⟨C, hC, α, rfl⟩))
    have _ : Nontrivial (H ⧸ D.toIdeal) :=
      (Bialgebra.counitAlgHom k (H ⧸ D.toIdeal)).toRingHom.domain_nontrivial
    have hD_fin : FiniteRingKrullDim (H ⧸ D.toIdeal) :=
      TauCeti.finiteRingKrullDim_of_finiteType (k := k) (H ⧸ D.toIdeal)
    exact topologicalKrullDim_le_of_add_eq
      (TauCeti.Comodule.topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_eq
        (H := H) u hu B hu_stab)
      (TauCeti.Comodule.topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_eq
        (H := H) z hz D hD_stab)
      (hB.ringKrullDim_quotient_le D)
      (finiteRingKrullDim_iff_ne_bot_and_top.mp hD_fin).1
      (finiteRingKrullDim_iff_ne_bot_and_top.mp hD_fin).2
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, u, hu, hclosed, hu_stab⟩

end MainTheorem

end AlgebraicGroup
