/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Equiv
public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Truncation
public import PaperLib.CategoryTheory.AInfinity.DGUnitallyPositive
public import PaperLib.CategoryTheory.AInfinity.Minimal
public import TauCeti.Algebra.Homology.DG.Algebra.BaseChange

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# Differential Graded Base Change Functoriality, Zig-Zags, and Cohomology-Injective Reconstruction

This module develops functoriality of scalar base change for internally `ℤ`-graded differential
graded algebras (`TauCeti.IsDGAlgebra.baseChange`), good-truncation and unitally positive minimal
model zig-zag invariance, and the cohomology-injective reconstruction property
(`TauCeti.IsInjCohomReconstruction`):

1. **Base change functoriality (`TauCeti.IsDGAlgebra.baseChange`)**:
   base-changed DG `S`-algebra morphism `DGAlgHom.baseChangeRight S f : S ⊗[R] A → S ⊗[R] B`,
   base-changed DG equivalence `DGAlgEquiv.baseChangeRight S e`, and functorial identity and
   composition laws.
2. **Cohomology-injectivity and zig-zags**:
   good-truncation functoriality `restrictGoodTruncation`, quasi-isomorphism preservation
   `isQuasiIso_restrictGoodTruncation_of_isQuasiIso`, and the equivalence relations
   `HasDGQuasiIsoZigZag` and `HasUnitallyPositiveAInfinityIsoZigZag` with zig-zag transport
   `unitallyPositiveEquiv_of_hasDGQuasiIsoZigZag`.
3. **Cohomology-injective reconstruction (`TauCeti.IsInjCohomReconstruction`)**: proved in Lean with
   standard axioms, predicate asserting that a DG `K`-algebra morphism `φ : DGAlgHom hA hB` over a
   field
   `K` induces an injective cohomology map `Function.Injective φ.cohomologyMap`, satisfies
   `Nontrivial hB.Cohomology`, and reconstructs `hA` up to `HasDGQuasiIsoZigZag` from the
   unitally positive minimal model `hB.unitallyPositiveMinimalModel`, together with nontrivial
   `TrivSqZeroExt` positive and negative witnesses.

## Main declarations

* `TauCeti.DGAlgHom.baseChangeRight`, `TauCeti.DGAlgEquiv.baseChangeRight`.
* `TauCeti.map_mem_goodTruncation`, `TauCeti.restrictGoodTruncation`,
  `TauCeti.coe_restrictGoodTruncation_apply`,
  `TauCeti.goodTruncationIncl_comp_restrictGoodTruncation`,
  `TauCeti.restrictGoodTruncation_id`, `TauCeti.restrictGoodTruncation_comp`,
  `TauCeti.isQuasiIso_restrictGoodTruncation_of_isQuasiIso`,
  `TauCeti.HasDGQuasiIsoZigZag`, `TauCeti.HasDGQuasiIsoZigZag.of_span`,
  `TauCeti.HasDGQuasiIsoZigZag.goodTruncation`,
  `TauCeti.exists_span_isQuasiIso_goodTruncation`,
  `TauCeti.HasUnitallyPositiveAInfinityIsoZigZag`, `TauCeti.nontrivial_of_hasDGQuasiIsoZigZag`,
  `TauCeti.unitallyPositiveEquiv_of_hasDGQuasiIsoZigZag`.
* `TauCeti.IsInjCohomReconstruction`, `TauCeti.isInjCohomReconstruction_def`,
  `TauCeti.isInjCohomReconstruction_iff`, `TauCeti.isInjCohomReconstruction_of_isQuasiIso`,
  `TauCeti.IsInjCohomReconstruction.comp_dgAlgEquiv`.
* `TauCeti.exists_cohomologyInjective_trivSqZeroExt_witness`,
  `TauCeti.exists_not_cohomologyMap_injective_witness`.

## References

* Michael Wemyss, *The taming of 3-fold flops*, arXiv:2610.31079 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum TensorProduct
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

universe uR uS uA uB uC uK

/-! ### Base change functoriality for differential graded algebras -/

section BaseChangeFunctoriality

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

/-- Functorial action of a DG `R`-algebra morphism `f : DGAlgHom hA hB` on the base change
`S ⊗[R] A → S ⊗[R] B` over `S`. -/
noncomputable def DGAlgHom.baseChangeRight (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) :
    DGAlgHom (hA.baseChange S) (hB.baseChange S) where
  toGradedAlgHom :=
    { toAlgHom := Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft : S →ₐ[S] S ⊗[R] B)
        ((Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).comp f.toGradedAlgHom.toAlgHom)
        (fun s a ↦ by
          change Commute (s ⊗ₜ[R] (1 : B)) ((1 : S) ⊗ₜ[R] f a)
          simp [Commute, SemiconjBy])
      map_mem := fun {i x} hx ↦ by
        obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
        clear hx
        induction y with
        | tmul s a =>
          simpa [Submodule.coe_toBaseChange_tmul, mul_one] using
            Submodule.tmul_mem_baseChange_of_mem s (GradedFunLike.map_mem f a.property)
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [Submodule.coe_add, map_add]
          exact add_mem hx₁ hx₂ }
  map_d' x := by
    induction x with
    | tmul s a =>
      simp [LinearMap.baseChange_tmul, mul_one]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

/-- Action of `f.baseChangeRight S` on a pure tensor `s ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem DGAlgHom.baseChangeRight_tmul (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) (s : S) (a : A) :
    f.baseChangeRight S (s ⊗ₜ[R] a) = s ⊗ₜ[R] f a := by
  dsimp [DGAlgHom.baseChangeRight]
  simp [mul_one]

/-- Base change preserves the identity DG algebra morphism. -/
@[simp]
theorem DGAlgHom.baseChangeRight_id (S : Type uS) [CommRing S] [Algebra R S]
    (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgHom.id hA).baseChangeRight S = DGAlgHom.id (hA.baseChange S) := by
  apply DGAlgHom.toGradedAlgHom_injective
  apply GradedAlgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s a
  simp

/-- Base change preserves composition of DG algebra morphisms. -/
@[simp]
theorem DGAlgHom.baseChangeRight_comp (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
    (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    (g.comp f).baseChangeRight S = (g.baseChangeRight S).comp (f.baseChangeRight S) := by
  apply DGAlgHom.toGradedAlgHom_injective
  apply GradedAlgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s a
  simp

/-- Functorial action of a DG `R`-algebra equivalence `e : DGAlgEquiv hA hB` on base change
`S ⊗[R] A ≃ S ⊗[R] B`. -/
noncomputable def DGAlgEquiv.baseChangeRight (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (e : DGAlgEquiv hA hB) :
    DGAlgEquiv (hA.baseChange S) (hB.baseChange S) where
  toAlgEquiv := AlgEquiv.ofAlgHom
    (e.toDGAlgHom.baseChangeRight S).toGradedAlgHom.toAlgHom
    (e.symm.toDGAlgHom.baseChangeRight S).toGradedAlgHom.toAlgHom
    (Algebra.TensorProduct.ext' fun s b ↦ by simp)
    (Algebra.TensorProduct.ext' fun s a ↦ by simp)
  map_mem' hx := GradedFunLike.map_mem (e.toDGAlgHom.baseChangeRight S) hx
  map_d' x := (e.toDGAlgHom.baseChangeRight S).map_d x

/-- Action of `e.baseChangeRight S` on a pure tensor `s ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem DGAlgEquiv.baseChangeRight_tmul (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (e : DGAlgEquiv hA hB) (s : S) (a : A) :
    e.baseChangeRight S (s ⊗ₜ[R] a) = s ⊗ₜ[R] e a :=
  e.toDGAlgHom.baseChangeRight_tmul S s a

end BaseChangeFunctoriality

section GoodTruncationAndZigZags

section GoodTruncationMorphisms

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

/-- Every morphism of differential graded algebras preserves the good nonpositive cochain
truncation: if `x ∈ τ_{≤ 0} A` then `f x ∈ τ_{≤ 0} B`. -/
theorem map_mem_goodTruncation (f : DGAlgHom hA hB) {x : A} (hx : x ∈ hA.goodTruncation) :
    f x ∈ hB.goodTruncation := by
  rw [IsDGAlgebra.mem_goodTruncation_iff] at hx ⊢
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hproj0 : GradedRing.proj ℬ 0 (f x) = f (GradedRing.proj 𝒜 0 x) := by
      simp [GradedRing.proj_apply]
    rw [hproj0, f.map_d, hx.1, map_zero]
  · have hprojp : GradedRing.proj ℬ p (f x) = f (GradedRing.proj 𝒜 p x) := by
      simp [GradedRing.proj_apply]
    rw [hprojp, hx.2 p hp, map_zero]

/-- **Functoriality of good truncation `τ_{≤ 0}`**: any morphism `f : DGAlgHom hA hB` of
differential graded `R`-algebras restricts to a morphism
`restrictGoodTruncation f : DGAlgHom hA.isDGAlgebra_goodTruncation hB.isDGAlgebra_goodTruncation`.
-/
noncomputable def restrictGoodTruncation (f : DGAlgHom hA hB) :
    DGAlgHom hA.isDGAlgebra_goodTruncation hB.isDGAlgebra_goodTruncation where
  toGradedAlgHom :=
    { toAlgHom :=
        (f.toGradedAlgHom.toAlgHom.comp hA.goodTruncation.val).codRestrict hB.goodTruncation
          (fun x ↦ map_mem_goodTruncation f x.property)
      map_mem := fun {p x} hx ↦
        (Subalgebra.mem_grading_iff _ ℬ).mpr
          (GradedFunLike.map_mem f ((Subalgebra.mem_grading_iff _ 𝒜).mp hx)) }
  map_d' x := by
    apply Subtype.ext
    exact f.map_d x.val

/-- Underlying value of `restrictGoodTruncation f`. -/
@[simp, grind =]
theorem coe_restrictGoodTruncation_apply (f : DGAlgHom hA hB) (x : hA.goodTruncation) :
    (restrictGoodTruncation f x : B) = f x.val :=
  rfl

/-- Naturality of the canonical inclusion `goodTruncationIncl`:
`goodTruncationIncl ∘ restrictGoodTruncation f = f ∘ goodTruncationIncl`. -/
@[simp]
theorem goodTruncationIncl_comp_restrictGoodTruncation (f : DGAlgHom hA hB) :
    hB.goodTruncationIncl.comp (restrictGoodTruncation f) = f.comp hA.goodTruncationIncl := by
  ext x
  simp

/-- `restrictGoodTruncation` preserves identities. -/
@[simp]
theorem restrictGoodTruncation_id (hA : IsDGAlgebra 𝒜 dA) :
    restrictGoodTruncation (DGAlgHom.id hA) = DGAlgHom.id hA.isDGAlgebra_goodTruncation := by
  ext x
  simp

/-- `restrictGoodTruncation` preserves composition of DG algebra morphisms. -/
@[simp]
theorem restrictGoodTruncation_comp (g : DGAlgHom hB hC) (f : DGAlgHom hA hB) :
    restrictGoodTruncation (g.comp f) =
      (restrictGoodTruncation g).comp (restrictGoodTruncation f) := by
  ext x
  simp

/-- **Quasi-isomorphism invariance of good truncation `τ_{≤ 0}`**: if `f : DGAlgHom hA hB`
is a quasi-isomorphism, then its restriction
`restrictGoodTruncation f : τ_{≤ 0} A → τ_{≤ 0} B` is also a quasi-isomorphism. -/
theorem isQuasiIso_restrictGoodTruncation_of_isQuasiIso (f : DGAlgHom hA hB)
    (hf : DGAlgHom.IsQuasiIso f) : DGAlgHom.IsQuasiIso (restrictGoodTruncation f) := by
  rw [DGAlgHom.isQuasiIso_iff] at hf ⊢
  have hcomm :
      hB.goodTruncationIncl.cohomologyMap.comp (restrictGoodTruncation f).cohomologyMap =
        f.cohomologyMap.comp hA.goodTruncationIncl.cohomologyMap := by
    rw [← DGAlgHom.cohomologyMap_comp, ← DGAlgHom.cohomologyMap_comp,
      goodTruncationIncl_comp_restrictGoodTruncation]
  have hcomm_apply : ∀ x,
      hB.goodTruncationIncl.cohomologyMap ((restrictGoodTruncation f).cohomologyMap x) =
        f.cohomologyMap (hA.goodTruncationIncl.cohomologyMap x) := fun x ↦
    congrArg (fun g ↦ g x) hcomm
  have hinj : Function.Injective (restrictGoodTruncation f).cohomologyMap := by
    refine Function.Injective.of_comp (f := hB.goodTruncationIncl.cohomologyMap) ?_
    have hcomp_eq :
        (hB.goodTruncationIncl.cohomologyMap ∘ (restrictGoodTruncation f).cohomologyMap) =
          f.cohomologyMap ∘ hA.goodTruncationIncl.cohomologyMap :=
      funext hcomm_apply
    rw [hcomp_eq]
    exact hf.1.comp hA.cohomologyMap_goodTruncationIncl_injective
  refine ⟨hinj, fun y ↦ ?_⟩
  have hmem :
      y ∈ LinearMap.range (restrictGoodTruncation f).cohomologyMap.toAlgHom.toLinearMap := by
    induction y using DirectSum.Decomposition.inductionOn
        hB.isDGAlgebra_goodTruncation.cohomologyGrading with
    | zero => exact zero_mem _
    | add x₁ x₂ hx₁ hx₂ => exact add_mem hx₁ hx₂
    | homogeneous c =>
      rename_i p
      rcases lt_or_ge 0 p with hp | hp
      · have hc0 : (c : hB.isDGAlgebra_goodTruncation.Cohomology) = 0 :=
          (Submodule.eq_bot_iff _).mp
            (hB.cohomologyGrading_goodTruncation_eq_bot_of_pos hp) c.val c.property
        rw [hc0]
        exact zero_mem _
      · let yB : hB.Cohomology := hB.goodTruncationIncl.cohomologyMap c.val
        have hyB_deg : yB ∈ hB.cohomologyGrading p :=
          GradedFunLike.map_mem hB.goodTruncationIncl.cohomologyMap c.property
        obtain ⟨xA, hxA⟩ := hf.2 yB
        have hxA_deg : xA ∈ hA.cohomologyGrading p := by
          have hdec : f.cohomologyMap (DirectSum.decompose hA.cohomologyGrading xA p : _) =
              f.cohomologyMap xA := by
            rw [map_directSumDecompose, hxA, DirectSum.decompose_of_mem_same _ hyB_deg]
          rw [← hf.1 hdec]
          exact (DirectSum.decompose hA.cohomologyGrading xA p).property
        obtain ⟨xT, _, hxT⟩ := hA.cohomologyGrading_le_map_goodTruncationIncl_of_nonpos hp hxA_deg
        refine ⟨xT, ?_⟩
        apply hB.cohomologyMap_goodTruncationIncl_injective
        change hB.goodTruncationIncl.cohomologyMap
            ((restrictGoodTruncation f).cohomologyMap xT) = yB
        have hxT' : hA.goodTruncationIncl.cohomologyMap xT = xA := hxT
        rw [hcomm_apply, hxT', hxA]
  exact hmem

end GoodTruncationMorphisms

section ZigZags

/-- Equivalence relation generated by quasi-isomorphisms of differential graded `R`-algebras
living in the same universe `uA` (zig-zags of DG quasi-isomorphisms). -/
inductive HasDGQuasiIsoZigZag {R : Type uR} [CommRing R] :
    ∀ {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[R] A}, IsDGAlgebra 𝒜 dA →
      ∀ {B : Type uA} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
      {dB : B →ₗ[R] B}, IsDGAlgebra ℬ dB → Prop
  | refl {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) :
      HasDGQuasiIsoZigZag hA hA
  | of_hom {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
      (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) :
      HasDGQuasiIsoZigZag hA hB
  | symm {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} :
      HasDGQuasiIsoZigZag hA hB → HasDGQuasiIsoZigZag hB hA
  | trans {A B C : Type uA} [Ring A] [Ring B] [Ring C]
      [Algebra R A] [Algebra R B] [Algebra R C]
      {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
      {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC} :
      HasDGQuasiIsoZigZag hA hB → HasDGQuasiIsoZigZag hB hC → HasDGQuasiIsoZigZag hA hC

/-- A span `A ← C → B` of DG quasi-isomorphisms induces `HasDGQuasiIsoZigZag hA hB`. -/
theorem HasDGQuasiIsoZigZag.of_span {R : Type uR} [CommRing R]
    {A B C : Type uA} [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
    (f : DGAlgHom hC hA) (hf : DGAlgHom.IsQuasiIso f) (g : DGAlgHom hC hB)
    (hg : DGAlgHom.IsQuasiIso g) :
    HasDGQuasiIsoZigZag hA hB :=
  HasDGQuasiIsoZigZag.trans (HasDGQuasiIsoZigZag.symm (HasDGQuasiIsoZigZag.of_hom f hf))
    (HasDGQuasiIsoZigZag.of_hom g hg)

/-- A DG algebra equivalence `e : DGAlgEquiv hA hB` induces `HasDGQuasiIsoZigZag hA hB`. -/
theorem HasDGQuasiIsoZigZag.of_equiv {R : Type uR} [CommRing R]
    {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (e : DGAlgEquiv hA hB) : HasDGQuasiIsoZigZag hA hB :=
  HasDGQuasiIsoZigZag.of_hom e.toDGAlgHom e.isQuasiIso

/-- **Zig-zag preservation under good truncation `τ_{≤ 0}`**: if two DG `R`-algebras are
connected by a zig-zag of DG quasi-isomorphisms, then their good truncations `τ_{≤ 0} A` and
`τ_{≤ 0} B` are connected by a zig-zag of DG quasi-isomorphisms. -/
theorem HasDGQuasiIsoZigZag.goodTruncation {R : Type uR} [CommRing R]
    {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : HasDGQuasiIsoZigZag hA hB) :
    HasDGQuasiIsoZigZag hA.isDGAlgebra_goodTruncation hB.isDGAlgebra_goodTruncation := by
  induction h with
  | refl _ => exact HasDGQuasiIsoZigZag.refl _
  | of_hom f hf =>
    exact HasDGQuasiIsoZigZag.of_hom (restrictGoodTruncation f)
      (isQuasiIso_restrictGoodTruncation_of_isQuasiIso f hf)
  | symm _ ih => exact HasDGQuasiIsoZigZag.symm ih
  | trans _ _ ih₁ ih₂ => exact HasDGQuasiIsoZigZag.trans ih₁ ih₂

/-- **Span preservation under good truncation `τ_{≤ 0}`** (universe-polymorphic): any span
`A ← C → B` of DG quasi-isomorphisms restricts to a span `τ_{≤ 0} A ← τ_{≤ 0} C → τ_{≤ 0} B` of
DG quasi-isomorphisms. -/
theorem exists_span_isQuasiIso_goodTruncation {R : Type uR} [CommRing R]
    {A : Type uA} {B : Type uB} {C : Type uC}
    [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
    (f : DGAlgHom hC hA) (hf : DGAlgHom.IsQuasiIso f) (g : DGAlgHom hC hB)
    (hg : DGAlgHom.IsQuasiIso g) :
    ∃ (f' : DGAlgHom hC.isDGAlgebra_goodTruncation hA.isDGAlgebra_goodTruncation)
      (g' : DGAlgHom hC.isDGAlgebra_goodTruncation hB.isDGAlgebra_goodTruncation),
      DGAlgHom.IsQuasiIso f' ∧ DGAlgHom.IsQuasiIso g' :=
  ⟨restrictGoodTruncation f, restrictGoodTruncation g,
    isQuasiIso_restrictGoodTruncation_of_isQuasiIso f hf,
    isQuasiIso_restrictGoodTruncation_of_isQuasiIso g hg⟩

/-- Equivalence relation on unital DG `K`-algebras with nontrivial cohomology generated by
strictly unital `A∞`-isomorphisms between their unitally positive minimal models
`unitallyPositiveMinimalModel`. -/
inductive HasUnitallyPositiveAInfinityIsoZigZag (K : Type uK) [Field K] :
    ∀ {A : Type uA} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[K] A} (hA : IsDGAlgebra 𝒜 dA), Nontrivial hA.Cohomology →
      ∀ {B : Type uA} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
      {dB : B →ₗ[K] B} (hB : IsDGAlgebra ℬ dB), Nontrivial hB.Cohomology → Prop
  | refl {A : Type uA} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[K] A} (hA : IsDGAlgebra 𝒜 dA) (hntA : Nontrivial hA.Cohomology) :
      HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hA hntA
  | of_iso {A B : Type uA} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
      {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
      (hntA : Nontrivial hA.Cohomology) (hntB : Nontrivial hB.Cohomology)
      (f : AInfinityHom (hA.unitallyPositiveMinimalModel hntA)
        (hB.unitallyPositiveMinimalModel hntB))
      (hfIso : f.IsIso)
      (hfUni : f.IsStrictlyUnital
        (hA.strictUnit_unitallyPositiveMinimalModel hntA)
        (hB.strictUnit_unitallyPositiveMinimalModel hntB)) :
      HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hB hntB
  | symm {A B : Type uA} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
      {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
      {hntA : Nontrivial hA.Cohomology} {hntB : Nontrivial hB.Cohomology} :
      HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hB hntB →
      HasUnitallyPositiveAInfinityIsoZigZag K hB hntB hA hntA
  | trans {A B C : Type uA} [Ring A] [Ring B] [Ring C]
      [Algebra K A] [Algebra K B] [Algebra K C]
      {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} {𝒞 : ℤ → Submodule K C}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
      {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {dC : C →ₗ[K] C}
      {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
      {hntA : Nontrivial hA.Cohomology} {hntB : Nontrivial hB.Cohomology}
      {hntC : Nontrivial hC.Cohomology} :
      HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hB hntB →
      HasUnitallyPositiveAInfinityIsoZigZag K hB hntB hC hntC →
      HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hC hntC

/-- A zig-zag of DG quasi-isomorphisms preserves nontriviality of cohomology in both directions.
-/
theorem nontrivial_of_hasDGQuasiIsoZigZag {R : Type uR} [CommRing R]
    {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : HasDGQuasiIsoZigZag hA hB) :
    (Nontrivial hA.Cohomology → Nontrivial hB.Cohomology) ∧
      (Nontrivial hB.Cohomology → Nontrivial hA.Cohomology) := by
  induction h with
  | refl _ => exact ⟨id, id⟩
  | of_hom f hf =>
    have hbij := DGAlgHom.isQuasiIso_iff.mp hf
    exact ⟨fun _ ↦ (Equiv.ofBijective f.cohomologyMap hbij).symm.nontrivial,
      fun _ ↦ (Equiv.ofBijective f.cohomologyMap hbij).nontrivial⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₂.1 ∘ ih₁.1, ih₁.2 ∘ ih₂.2⟩

/-- **Zig-zag invariance of unitally positive minimal models**: any zig-zag of DG
quasi-isomorphisms between unital DG `K`-algebras with nontrivial cohomology transports to a zig-zag
of strictly unital `A∞`-isomorphisms between their unitally positive minimal models. -/
theorem unitallyPositiveEquiv_of_hasDGQuasiIsoZigZag (K : Type uK) [Field K]
    {A B : Type uA} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (h : HasDGQuasiIsoZigZag hA hB)
    (hntA : Nontrivial hA.Cohomology) (hntB : Nontrivial hB.Cohomology) :
    HasUnitallyPositiveAInfinityIsoZigZag K hA hntA hB hntB := by
  induction h with
  | refl _ => exact HasUnitallyPositiveAInfinityIsoZigZag.refl _ hntA
  | of_hom φ hφ =>
    have hbij := DGAlgHom.isQuasiIso_iff.mp hφ
    exact HasUnitallyPositiveAInfinityIsoZigZag.of_iso hntA hntB
      (IsDGAlgebra.unitallyPositiveEquivOfQuasiIso φ hbij hntA)
      (IsDGAlgebra.isIso_unitallyPositiveEquivOfQuasiIso φ hbij hntA)
      (IsDGAlgebra.isStrictlyUnital_unitallyPositiveEquivOfQuasiIso φ hbij hntA)
  | symm _ ih => exact HasUnitallyPositiveAInfinityIsoZigZag.symm (ih hntB hntA)
  | trans h₁ _ ih₁ ih₂ =>
    have hntM := (nontrivial_of_hasDGQuasiIsoZigZag h₁).1 hntA
    exact HasUnitallyPositiveAInfinityIsoZigZag.trans (ih₁ hntA hntM) (ih₂ hntM hntB)

end ZigZags

end GoodTruncationAndZigZags

/-! ### Cohomology-injective reconstruction -/

section CohomologyInjectiveReconstruction

variable {K : Type uK} [Field K]

/-- Over a field `K`, a morphism `φ : DGAlgHom hA hB` of unital DG `K`-algebras satisfies
**cohomology-injective reconstruction** (`IsInjCohomReconstruction`) if:
1. `φ.cohomologyMap` is injective (`H*(A) ↪ H*(B)`),
2. `hB.Cohomology` is nontrivial (`H*(B) ≠ 0`), and
3. there exists a unital DG `K`-algebra `C` realizing the unitally positive minimal model
   `hB.unitallyPositiveMinimalModel` up to a strictly unital `A∞`-isomorphism zig-zag
   (`HasUnitallyPositiveAInfinityIsoZigZag`) that is quasi-isomorphic to `hA` via
   `HasDGQuasiIsoZigZag hA hC`. -/
def IsInjCohomReconstruction {A B : Type uA} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) : Prop :=
  Function.Injective φ.cohomologyMap ∧
    ∃ (hntB : Nontrivial hB.Cohomology)
      (C : Type uA) (_ : Ring C) (_ : Algebra K C) (𝒞 : ℤ → Submodule K C)
      (instC : GradedAlgebra 𝒞) (dC : C →ₗ[K] C) (hC : @IsDGAlgebra K C _ _ _ 𝒞 instC dC)
      (hntC : Nontrivial hC.Cohomology),
      HasUnitallyPositiveAInfinityIsoZigZag K hB hntB hC hntC ∧
        HasDGQuasiIsoZigZag hA hC

/-- Definitional unfolding of `IsInjCohomReconstruction`. -/
theorem isInjCohomReconstruction_def {A B : Type uA} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (φ : DGAlgHom hA hB) :
    IsInjCohomReconstruction (K := K) φ =
      (Function.Injective φ.cohomologyMap ∧
        ∃ (hntB : Nontrivial hB.Cohomology)
          (C : Type uA) (_ : Ring C) (_ : Algebra K C) (𝒞 : ℤ → Submodule K C)
          (instC : GradedAlgebra 𝒞) (dC : C →ₗ[K] C) (hC : @IsDGAlgebra K C _ _ _ 𝒞 instC dC)
          (hntC : Nontrivial hC.Cohomology),
          HasUnitallyPositiveAInfinityIsoZigZag K hB hntB hC hntC ∧
            HasDGQuasiIsoZigZag hA hC) := rfl

/-- Characterization of `IsInjCohomReconstruction`. -/
@[simp, grind =]
theorem isInjCohomReconstruction_iff {A B : Type uA} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} (φ : DGAlgHom hA hB) :
    IsInjCohomReconstruction (K := K) φ ↔
      Function.Injective φ.cohomologyMap ∧
        ∃ (hntB : Nontrivial hB.Cohomology)
          (C : Type uA) (_ : Ring C) (_ : Algebra K C) (𝒞 : ℤ → Submodule K C)
          (instC : GradedAlgebra 𝒞) (dC : C →ₗ[K] C) (hC : @IsDGAlgebra K C _ _ _ 𝒞 instC dC)
          (hntC : Nontrivial hC.Cohomology),
          HasUnitallyPositiveAInfinityIsoZigZag K hB hntB hC hntC ∧
            HasDGQuasiIsoZigZag hA hC := Iff.rfl

/-- Accessor for cohomology-map injectivity from `IsInjCohomReconstruction`. -/
theorem IsInjCohomReconstruction.cohomologyMap_injective {A B : Type uA} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {φ : DGAlgHom hA hB}
    (h : IsInjCohomReconstruction (K := K) φ) :
    Function.Injective φ.cohomologyMap := h.1

/-- Accessor for target cohomology nontriviality from `IsInjCohomReconstruction`. -/
theorem IsInjCohomReconstruction.nontrivial_target_cohomology {A B : Type uA} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {φ : DGAlgHom hA hB}
    (h : IsInjCohomReconstruction (K := K) φ) :
    Nontrivial hB.Cohomology := h.2.choose

/-- Any quasi-isomorphism `φ : DGAlgHom hA hB` into a DG `K`-algebra with nontrivial cohomology
satisfies `IsInjCohomReconstruction`. -/
theorem isInjCohomReconstruction_of_isQuasiIso {A B : Type uA} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hqi : DGAlgHom.IsQuasiIso φ) (hntB : Nontrivial hB.Cohomology) :
    IsInjCohomReconstruction (K := K) φ := by
  refine ⟨(DGAlgHom.isQuasiIso_iff.mp hqi).1, hntB, B, inferInstance, inferInstance, ℬ,
    inferInstance, dB, hB, hntB, HasUnitallyPositiveAInfinityIsoZigZag.refl hB hntB,
    HasDGQuasiIsoZigZag.of_hom φ hqi⟩

/-- Precomposition with a differential graded algebra equivalence `e : DGAlgEquiv hA' hA`
preserves `IsInjCohomReconstruction`. -/
theorem IsInjCohomReconstruction.comp_dgAlgEquiv {A A' B : Type uA}
    [Ring A] [Ring A'] [Ring B] [Algebra K A] [Algebra K A'] [Algebra K B]
    {𝒜 : ℤ → Submodule K A} {𝒜' : ℤ → Submodule K A'} {ℬ : ℤ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra ℬ]
    {dA : A →ₗ[K] A} {dA' : A' →ₗ[K] A'} {dB : B →ₗ[K] B}
    {hA : IsDGAlgebra 𝒜 dA} {hA' : IsDGAlgebra 𝒜' dA'} {hB : IsDGAlgebra ℬ dB}
    {φ : DGAlgHom hA hB} (h : IsInjCohomReconstruction (K := K) φ) (e : DGAlgEquiv hA' hA) :
    IsInjCohomReconstruction (K := K) (φ.comp e.toDGAlgHom) := by
  rcases h with ⟨hinj, hntB, C, _, _, 𝒞, instC, dC, hC, hntC, hup, hzig⟩
  refine ⟨?_, hntB, C, inferInstance, inferInstance, 𝒞, instC, dC, hC, hntC, hup,
    HasDGQuasiIsoZigZag.trans (HasDGQuasiIsoZigZag.of_equiv e) hzig⟩
  intro x y hxy
  simp only [DGAlgHom.cohomologyMap_comp, GradedAlgHom.comp_apply] at hxy
  exact (DGAlgHom.isQuasiIso_iff.mp e.isQuasiIso).1 (hinj hxy)

end CohomologyInjectiveReconstruction

/-! ### Nontrivial `TrivSqZeroExt` positive and negative witnesses -/

section Witnesses

private abbrev tszeCarrier (R : Type uR) := TrivSqZeroExt R R

private def tszePiece (R : Type uR) [CommRing R] (p : ℤ) : Submodule R (tszeCarrier R) :=
  if p = 0 then LinearMap.range (TrivSqZeroExt.inlAlgHom R R R).toLinearMap
  else if p = 1 then LinearMap.range (TrivSqZeroExt.inrHom R R)
  else ⊥

private theorem mem_tszePiece_zero {R : Type uR} [CommRing R] {x : tszeCarrier R} :
    x ∈ tszePiece R 0 ↔ x.snd = 0 := by
  simp only [tszePiece, ↓reduceIte, LinearMap.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ rfl, fun hx ↦ ⟨x.fst, by ext <;> simp [hx]⟩⟩

private theorem mem_tszePiece_one {R : Type uR} [CommRing R] {x : tszeCarrier R} :
    x ∈ tszePiece R 1 ↔ x.fst = 0 := by
  simp only [tszePiece, one_ne_zero, ↓reduceIte, LinearMap.mem_range, TrivSqZeroExt.inrHom_apply]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ rfl, fun hx ↦ ⟨x.snd, by ext <;> simp [hx]⟩⟩

private theorem tszePiece_eq_bot {R : Type uR} [CommRing R] {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    tszePiece R p = ⊥ := by
  simp [tszePiece, hp0, hp1]

@[instance_reducible]
private noncomputable def gradedAlgebraTsze (R : Type uR) [CommRing R] :
    GradedAlgebra (tszePiece R) := by
  classical
  let proj0 : tszeCarrier R →ₗ[R] tszePiece R 0 :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inl x.fst, mem_tszePiece_zero.mpr rfl⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp }
  let proj1 : tszeCarrier R →ₗ[R] tszePiece R 1 :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inr x.snd, mem_tszePiece_one.mpr rfl⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp }
  let dec : tszeCarrier R →+ ⨁ i : ℤ, tszePiece R i :=
    (DirectSum.lof R ℤ (fun i ↦ tszePiece R i) 0).toAddMonoidHom.comp proj0.toAddMonoidHom +
      (DirectSum.lof R ℤ (fun i ↦ tszePiece R i) 1).toAddMonoidHom.comp proj1.toAddMonoidHom
  refine
    { one_mem := mem_tszePiece_zero.mpr rfl
      mul_mem := fun {i j a b} ha hb ↦ ?_
      decompose' := dec
      left_inv := fun x ↦ by ext <;> simp [dec, proj0, proj1, DirectSum.lof_eq_of]
      right_inv := fun s ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero, mem_tszePiece_zero]
        simp [mem_tszePiece_zero.mp ha, mem_tszePiece_zero.mp hb]
      · rcases eq_or_ne j 1 with rfl | hj1
        · rw [zero_add, mem_tszePiece_one]; simp [mem_tszePiece_one.mp hb]
        · rw [(Submodule.eq_bot_iff _).mp (tszePiece_eq_bot hj0 hj1) b hb, mul_zero]
          exact zero_mem _
    · rcases eq_or_ne i 1 with rfl | hi1
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [add_zero, mem_tszePiece_one]; simp [mem_tszePiece_one.mp ha]
        · rcases eq_or_ne j 1 with rfl | hj1
          · have hab : a * b = 0 := by
              ext <;> simp [mem_tszePiece_one.mp ha, mem_tszePiece_one.mp hb]
            rw [hab]; exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (tszePiece_eq_bot hj0 hj1) b hb, mul_zero]
            exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (tszePiece_eq_bot hi0 hi1) a ha, zero_mul]
        exact zero_mem _
  · induction s using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hx0 := mem_tszePiece_zero.mp x.property
        have hp0 : proj0 x.val = x := by apply Subtype.ext; ext <;> simp [proj0, hx0]
        have hp1 : proj1 x.val = 0 := by apply Subtype.ext; ext <;> simp [proj1, hx0]
        simp [dec, DirectSum.lof_eq_of, hp0, hp1]
      · rcases eq_or_ne k 1 with rfl | hk1
        · have hx1 := mem_tszePiece_one.mp x.property
          have hp0 : proj0 x.val = 0 := by apply Subtype.ext; ext <;> simp [proj0, hx1]
          have hp1 : proj1 x.val = x := by apply Subtype.ext; ext <;> simp [proj1, hx1]
          simp [dec, DirectSum.lof_eq_of, hp0, hp1]
        · have hx_bot : x = 0 := Subtype.ext
            ((Submodule.eq_bot_iff _).mp (tszePiece_eq_bot hk0 hk1) x.val x.property)
          subst hx_bot; simp

private def tszeNegPiece (R : Type uR) [CommRing R] (p : ℤ) : Submodule R (tszeCarrier R) :=
  if p = 0 then LinearMap.range (TrivSqZeroExt.inlAlgHom R R R).toLinearMap
  else if p = -1 then LinearMap.range (TrivSqZeroExt.inrHom R R)
  else ⊥

private theorem mem_tszeNegPiece_zero {R : Type uR} [CommRing R] {x : tszeCarrier R} :
    x ∈ tszeNegPiece R 0 ↔ x.snd = 0 := by
  simp only [tszeNegPiece, ↓reduceIte, LinearMap.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ rfl, fun hx ↦ ⟨x.fst, by ext <;> simp [hx]⟩⟩

private theorem mem_tszeNegPiece_neg_one {R : Type uR} [CommRing R] {x : tszeCarrier R} :
    x ∈ tszeNegPiece R (-1) ↔ x.fst = 0 := by
  simp only [tszeNegPiece, (by decide : (-1 : ℤ) ≠ 0), ↓reduceIte, LinearMap.mem_range,
    TrivSqZeroExt.inrHom_apply]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ rfl, fun hx ↦ ⟨x.snd, by ext <;> simp [hx]⟩⟩

private theorem tszeNegPiece_eq_bot {R : Type uR} [CommRing R] {p : ℤ}
    (hp0 : p ≠ 0) (hp1 : p ≠ -1) : tszeNegPiece R p = ⊥ := by
  simp [tszeNegPiece, hp0, hp1]

@[instance_reducible]
private noncomputable def gradedAlgebraTszeNeg (R : Type uR) [CommRing R] :
    GradedAlgebra (tszeNegPiece R) := by
  classical
  let proj0 : tszeCarrier R →ₗ[R] tszeNegPiece R 0 :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inl x.fst, mem_tszeNegPiece_zero.mpr rfl⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp }
  let projm1 : tszeCarrier R →ₗ[R] tszeNegPiece R (-1) :=
    { toFun := fun x ↦ ⟨TrivSqZeroExt.inr x.snd, mem_tszeNegPiece_neg_one.mpr rfl⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp }
  let dec : tszeCarrier R →+ ⨁ i : ℤ, tszeNegPiece R i :=
    (DirectSum.lof R ℤ (fun i ↦ tszeNegPiece R i) 0).toAddMonoidHom.comp proj0.toAddMonoidHom +
      (DirectSum.lof R ℤ (fun i ↦ tszeNegPiece R i) (-1)).toAddMonoidHom.comp
        projm1.toAddMonoidHom
  refine
    { one_mem := mem_tszeNegPiece_zero.mpr rfl
      mul_mem := fun {i j a b} ha hb ↦ ?_
      decompose' := dec
      left_inv := fun x ↦ by ext <;> simp [dec, proj0, projm1, DirectSum.lof_eq_of]
      right_inv := fun s ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero, mem_tszeNegPiece_zero]
        simp [mem_tszeNegPiece_zero.mp ha, mem_tszeNegPiece_zero.mp hb]
      · rcases eq_or_ne j (-1) with rfl | hj1
        · rw [zero_add, mem_tszeNegPiece_neg_one]; simp [mem_tszeNegPiece_neg_one.mp hb]
        · rw [(Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hj0 hj1) b hb, mul_zero]
          exact zero_mem _
    · rcases eq_or_ne i (-1) with rfl | hi1
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [add_zero, mem_tszeNegPiece_neg_one]; simp [mem_tszeNegPiece_neg_one.mp ha]
        · rcases eq_or_ne j (-1) with rfl | hj1
          · have hab : a * b = 0 := by
              ext <;> simp [mem_tszeNegPiece_neg_one.mp ha, mem_tszeNegPiece_neg_one.mp hb]
            rw [hab]; exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hj0 hj1) b hb, mul_zero]
            exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hi0 hi1) a ha, zero_mul]
        exact zero_mem _
  · induction s using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hx0 := mem_tszeNegPiece_zero.mp x.property
        have hp0 : proj0 x.val = x := by apply Subtype.ext; ext <;> simp [proj0, hx0]
        have hp1 : projm1 x.val = 0 := by apply Subtype.ext; ext <;> simp [projm1, hx0]
        simp [dec, DirectSum.lof_eq_of, hp0, hp1]
      · rcases eq_or_ne k (-1) with rfl | hk1
        · have hx1 := mem_tszeNegPiece_neg_one.mp x.property
          have hp0 : proj0 x.val = 0 := by apply Subtype.ext; ext <;> simp [proj0, hx1]
          have hp1 : projm1 x.val = x := by apply Subtype.ext; ext <;> simp [projm1, hx1]
          simp [dec, DirectSum.lof_eq_of, hp0, hp1]
        · have hx_bot : x = 0 := Subtype.ext
            ((Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hk0 hk1) x.val x.property)
          subst hx_bot; simp

private def tszeContractDiff (R : Type uR) [CommRing R] : tszeCarrier R →ₗ[R] tszeCarrier R where
  toFun x := TrivSqZeroExt.inl x.snd
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem isDGAlgebra_tszeContract (R : Type uR) [CommRing R] :
    let _ := gradedAlgebraTszeNeg R
    IsDGAlgebra (tszeNegPiece R) (tszeContractDiff R) := by
  let _ := gradedAlgebraTszeNeg R
  refine
    { map_mem := fun {p a} ha ↦ ?_
      sq_zero := fun _ ↦ by ext <;> simp [tszeContractDiff]
      leibniz := fun {p a} ha b ↦ ?_ }
  · rcases eq_or_ne p (-1) with rfl | hp1
    · rw [neg_add_cancel, mem_tszeNegPiece_zero]; rfl
    · have ha0 : a.snd = 0 := by
        rcases eq_or_ne p 0 with rfl | hp0
        · exact mem_tszeNegPiece_zero.mp ha
        · rw [(Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hp0 hp1) a ha]; rfl
      have hda : tszeContractDiff R a = 0 := by ext <;> simp [tszeContractDiff, ha0]
      rw [hda]; exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · have ha0 := mem_tszeNegPiece_zero.mp ha
      ext <;> simp [tszeContractDiff, ha0]
    · rcases eq_or_ne p (-1) with rfl | hp1
      · have ha0 := mem_tszeNegPiece_neg_one.mp ha
        ext <;> simp [tszeContractDiff, ha0, mul_comm]
      · have haz : a = 0 := (Submodule.eq_bot_iff _).mp (tszeNegPiece_eq_bot hp0 hp1) a ha
        subst haz; simp

/-- **Positive witness for `IsInjCohomReconstruction`**: over any field `K`, the identity morphism
on `(K ⊕ K[-1], d = 0)` satisfies cohomology injectivity, nontrivial cohomology, and
`IsInjCohomReconstruction`, and base change preserves the identity morphism. -/
theorem exists_cohomologyInjective_trivSqZeroExt_witness (K : Type uK) [Field K] :
    ∃ (A : Type uK) (_ : CommRing A) (_ : Algebra K A) (𝒜 : ℤ → Submodule K A)
      (inst : GradedAlgebra 𝒜) (h : @IsDGAlgebra K A _ _ _ 𝒜 inst 0),
      Nontrivial h.Cohomology ∧ IsInjCohomReconstruction (K := K) (DGAlgHom.id h) ∧
        (DGAlgHom.id h).baseChangeRight K = DGAlgHom.id (h.baseChange K) := by
  let _ := gradedAlgebraTsze K
  let hA : IsDGAlgebra (tszePiece K) (0 : tszeCarrier K →ₗ[K] tszeCarrier K) :=
    isDGAlgebra_zero _
  have hnt : Nontrivial hA.Cohomology :=
    (algEquivCohomologyOfZero (tszePiece K)).toEquiv.symm.nontrivial
  exact ⟨tszeCarrier K, inferInstance, inferInstance, tszePiece K, gradedAlgebraTsze K, hA,
    hnt, isInjCohomReconstruction_of_isQuasiIso (DGAlgHom.id hA)
      (by rw [DGAlgHom.isQuasiIso_iff, DGAlgHom.cohomologyMap_id]; exact Function.bijective_id)
      hnt, DGAlgHom.baseChangeRight_id K hA⟩

/-- **Negative witness for cohomology injectivity and `IsInjCohomReconstruction`**: over any field
`K`, the inclusion of `K` (concentrated in degree `0`, `d = 0`) into the acyclic DG algebra
`K ⊕ K[1]` with `d(r, m) = (m, 0)` sends `1` to `0` in cohomology, hence fails both
cohomology-map injectivity and `IsInjCohomReconstruction`. -/
theorem exists_not_cohomologyMap_injective_witness (K : Type uK) [Field K] :
    ∃ (A B : Type uK) (instRA : Ring A) (instRB : Ring B)
      (instAA : Algebra K A) (instAB : Algebra K B)
      (𝒜 : ℤ → @Submodule K A _ _ (@Algebra.toModule K A _ instRA.toSemiring instAA))
      (ℬ : ℤ → @Submodule K B _ _ (@Algebra.toModule K B _ instRB.toSemiring instAB))
      (instGA : @GradedAlgebra ℤ K A _ _ _ instRA.toSemiring instAA 𝒜)
      (instGB : @GradedAlgebra ℤ K B _ _ _ instRB.toSemiring instAB ℬ)
      (dA : @LinearMap K K _ _ (.id K) A A _ _
        (@Algebra.toModule K A _ instRA.toSemiring instAA)
        (@Algebra.toModule K A _ instRA.toSemiring instAA))
      (dB : @LinearMap K K _ _ (.id K) B B _ _
        (@Algebra.toModule K B _ instRB.toSemiring instAB)
        (@Algebra.toModule K B _ instRB.toSemiring instAB))
      (hA : @IsDGAlgebra K A _ instRA instAA 𝒜 instGA dA)
      (hB : @IsDGAlgebra K B _ instRB instAB ℬ instGB dB)
      (φ : @DGAlgHom K A B _ instRA instRB instAA instAB 𝒜 ℬ instGA instGB dA dB hA hB),
      Nontrivial hA.Cohomology ∧ ¬ Nontrivial hB.Cohomology ∧
        ¬ Function.Injective φ.cohomologyMap ∧ ¬ IsInjCohomReconstruction (K := K) φ := by
  let _ := gradedAlgebraTszeNeg K
  let hA : IsDGAlgebra (trivialGrading K K) (0 : K →ₗ[K] K) := isDGAlgebra_trivialGrading K
  let hB : IsDGAlgebra (tszeNegPiece K) (tszeContractDiff K) := isDGAlgebra_tszeContract K
  let φ : DGAlgHom hA hB :=
    { toGradedAlgHom :=
        { toAlgHom := Algebra.ofId K (tszeCarrier K)
          map_mem := fun {p x} hx ↦ by
            rcases eq_or_ne p 0 with rfl | hp0
            · rw [mem_tszeNegPiece_zero]; simp [Algebra.algebraMap_eq_smul_one]
            · have hx0 : x = 0 := by
                rw [trivialGrading_eq_bot K K hp0] at hx
                exact hx
              subst hx0; simp }
      map_d' := fun x ↦ by
        change tszeContractDiff K (algebraMap K (tszeCarrier K) x) = 0
        exact hB.map_algebraMap x }
  have hntA : Nontrivial hA.Cohomology :=
    (algEquivCohomologyOfZero (trivialGrading K K)).toEquiv.symm.nontrivial
  have hsubB : Subsingleton hB.Cohomology := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hkill : ∀ z : hB.cycles, Ideal.Quotient.mk hB.boundaries.asIdeal z = 0 := fun z ↦ by
      rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
      have hdz : tszeContractDiff K z.val = 0 := hB.mem_cycles.mp z.property
      have hsnd : z.val.snd = 0 := by simpa [tszeContractDiff] using congrArg TrivSqZeroExt.fst hdz
      exact ⟨TrivSqZeroExt.inr z.val.fst, by ext <;> simp [tszeContractDiff, hsnd]⟩
    rw [hkill u, hkill v]
  have hnot_ntB : ¬ Nontrivial hB.Cohomology := not_nontrivial_iff_subsingleton.mpr hsubB
  have hnot_inj : ¬ Function.Injective φ.cohomologyMap := fun hinj ↦
    hnot_ntB (by
      have ⟨x, y, hxy⟩ := hntA
      exact ⟨φ.cohomologyMap x, φ.cohomologyMap y, fun heq ↦ hxy (hinj heq)⟩)
  exact ⟨K, tszeCarrier K, inferInstance, inferInstance, inferInstance, inferInstance,
    trivialGrading K K, tszeNegPiece K, inferInstance, gradedAlgebraTszeNeg K, 0,
    tszeContractDiff K, hA, hB, φ, hntA, hnot_ntB, hnot_inj, fun hr ↦ hnot_inj hr.1⟩

end Witnesses

end TauCeti
