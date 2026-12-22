module

public import PaperLib.CategoryTheory.AInfinity.UnitallyPositive
public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology

import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Unitally Positive Minimal Models of Unital DG Algebras

Comparison between differential graded cohomology and underlying `A∞` cohomology for unital DG
algebras, construction of unitally positive minimal models `K · 1 ⊕ H^{>0}(A)` over a field,
quasi-isomorphism invariance of unitally positive minimal models, and nontrivial plus
hypothesis-sharpness witnesses.

## Main declarations

* `TauCeti.IsDGAlgebra.coe_mem_aInfinity_cycles`, `cohomologyEquivAInfinity`,
  `isHomogeneous_cohomologyEquivAInfinity`, `nontrivial_cohomology_iff_aInfinity`.
* `TauCeti.DGAlgHom.cohomologyEquivAInfinity_cohomologyMap`,
  `isQuasiIso_toAInfinityHom_iff_bijective_cohomologyMap`.
* `TauCeti.IsDGAlgebra.unitalMinimalModel`, `unitallyPositiveMinimalModel`,
  `isMinimal_unitallyPositiveMinimalModel`, `strictUnit_unitallyPositiveMinimalModel`,
  `nontrivial_cohomology_of_quasiIso`.
* `TauCeti.IsDGAlgebra.unitallyPositiveEquivOfQuasiIso`,
  `isStrictlyUnital_unitallyPositiveEquivOfQuasiIso`,
  `isIso_unitallyPositiveEquivOfQuasiIso`, `coe_linearPart_unitallyPositiveEquivOfQuasiIso`.
* `TauCeti.IsDGAlgebra.exists_nontrivial_unitallyPositiveMinimalModel`,
  `exists_nontrivial_acyclic_unital_dgAlgebra`.

## References

* Michael Wemyss, *The taming of 3-fold flops*, arXiv:2610.31079 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped DirectSum

namespace TauCeti

universe uR uA uB uK

/-! ### Section 1: Cohomology comparison between unital DG and `A∞` algebras -/

namespace IsDGAlgebra

section CommRing

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)

/-- Every cycle of a unital DG algebra is a cycle of its underlying `A∞` algebra. -/
theorem coe_mem_aInfinity_cycles (z : hA.cycles) :
    (z : A) ∈ hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cycles := by
  simpa using hA.mem_cycles.mp z.property

/-- Canonical graded linear equivalence between DG cohomology and underlying `A∞` cohomology. -/
noncomputable def cohomologyEquivAInfinity :
    hA.Cohomology ≃ₗ[R] hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.Cohomology :=
  let AA := hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let fwd : hA.cycles →ₗ[R] AA.Cohomology :=
    { toFun := fun z ↦ AA.cohomologyClass (hA.coe_mem_aInfinity_cycles z)
      map_add' := fun _ _ ↦ AA.cohomologyClass_add _ _
      map_smul' := fun r _ ↦ AA.cohomologyClass_smul r _ }
  let L : hA.Cohomology →ₗ[R] AA.Cohomology :=
    (hA.boundaries.asIdeal.restrictScalars R).liftQ fwd fun z hz ↦ by
      rw [LinearMap.mem_ker]; simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [AA.cohomologyClass_eq_zero_iff, AA.mem_boundaries]
      obtain ⟨b, hb⟩ := hA.mem_boundaries.mp (TwoSidedIdeal.mem_asIdeal.mp hz)
      exact ⟨b, by simpa [AA] using hb⟩
  LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    change AA.cohomologyClass (hA.coe_mem_aInfinity_cycles z) = 0 at hx
    rw [AA.cohomologyClass_eq_zero_iff, AA.mem_boundaries] at hx; obtain ⟨b, hb⟩ := hx
    exact hA.quotientMk_eq_zero_iff.mpr (hA.mem_boundaries.mpr ⟨b, by simpa [AA] using hb⟩),
    fun y ↦ by
      obtain ⟨w, hw, rfl⟩ := AA.exists_cohomologyClass_eq y
      exact ⟨Ideal.Quotient.mk hA.boundaries.asIdeal
        ⟨w, hA.mem_cycles.mpr (by simpa [AA] using AA.mem_cycles.mp hw)⟩, rfl⟩⟩

@[simp] theorem cohomologyEquivAInfinity_mk (z : hA.cycles) :
    hA.cohomologyEquivAInfinity (Ideal.Quotient.mk hA.boundaries.asIdeal z) =
      hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
        (hA.coe_mem_aInfinity_cycles z) := (rfl)

@[simp] theorem cohomologyEquivAInfinity_one :
    hA.cohomologyEquivAInfinity 1 = hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
      hA.strictUnit_one.cohomologicalUnit.cycle := by
  change hA.cohomologyEquivAInfinity (Ideal.Quotient.mk hA.boundaries.asIdeal 1) = _
  rw [cohomologyEquivAInfinity_mk]

@[simp] theorem cohomologyEquivAInfinity_mul (x y : hA.Cohomology) :
    hA.cohomologyEquivAInfinity (x * y) =
      hA.cohomologyEquivAInfinity x * hA.cohomologyEquivAInfinity y := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, cohomologyEquivAInfinity_mk, cohomologyEquivAInfinity_mk,
    cohomologyEquivAInfinity_mk, AInfinityAlgebra.cohomology_mul_eq_cohomologyMul,
    AInfinityAlgebra.cohomologyMul_cohomologyClass]
  exact AInfinityAlgebra.cohomologyClass_congr _ _ _ (by simp)

/-- `cohomologyEquivAInfinity` preserves the cohomological `ℤ`-grading. -/
theorem isHomogeneous_cohomologyEquivAInfinity :
    LinearMap.IsHomogeneous hA.cohomologyEquivAInfinity.toLinearMap hA.cohomologyGrading
      hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyGrading.piece 0 := by
  rw [LinearMap.isHomogeneous_def]; intro p x hx; rw [add_zero]
  obtain ⟨z, hz, rfl⟩ := hA.mem_cohomologyGrading.mp hx
  rw [LinearEquiv.coe_toLinearMap, cohomologyEquivAInfinity_mk]
  exact hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass_mem_cohomologyGrading_piece _
    (by simpa using hz)

/-- DG cohomology is nontrivial if and only if the underlying `A∞` cohomology is nontrivial. -/
theorem nontrivial_cohomology_iff_aInfinity :
    Nontrivial hA.Cohomology ↔ Nontrivial hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.Cohomology :=
  hA.cohomologyEquivAInfinity.toEquiv.nontrivial_congr

end CommRing

end IsDGAlgebra

namespace DGAlgHom

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

/-- `cohomologyEquivAInfinity` intertwines DG and `A∞` cohomology maps. -/
@[simp] theorem cohomologyEquivAInfinity_cohomologyMap (φ : DGAlgHom hA hB) (x : hA.Cohomology) :
    hB.cohomologyEquivAInfinity (φ.cohomologyMap x) =
      φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom.cohomologyMap
        (hA.cohomologyEquivAInfinity x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cohomologyMap_mk, IsDGAlgebra.cohomologyEquivAInfinity_mk,
    IsDGAlgebra.cohomologyEquivAInfinity_mk, AInfinityHom.cohomologyMap_cohomologyClass]
  exact AInfinityAlgebra.cohomologyClass_congr _ _ _ (by simp)

/-- The `A∞` morphism of a DG morphism is a quasi-isomorphism iff `cohomologyMap` is bijective. -/
theorem isQuasiIso_toAInfinityHom_iff_bijective_cohomologyMap (φ : DGAlgHom hA hB) :
    φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom.IsQuasiIso ↔
      Function.Bijective φ.cohomologyMap := by
  have hcomm : (⇑φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom.cohomologyMap) ∘
      ⇑hA.cohomologyEquivAInfinity = ⇑hB.cohomologyEquivAInfinity ∘ ⇑φ.cohomologyMap :=
    funext fun x ↦ (φ.cohomologyEquivAInfinity_cohomologyMap x).symm
  rw [AInfinityHom.isQuasiIso_def, ← EquivLike.bijective_comp hA.cohomologyEquivAInfinity, hcomm,
    EquivLike.comp_bijective]

end DGAlgHom

/-! ### Section 2: Unitally positive minimal models and quasi-isomorphism invariance -/

namespace IsDGAlgebra

section Field

variable {K : Type uK} {A : Type uA} {B : Type uB} [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B}

private theorem unitClass_ne_zero_of_nontrivial (hA : IsDGAlgebra 𝒜 dA)
    (hnt : Nontrivial hA.Cohomology) :
    hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
        hA.strictUnit_one.cohomologicalUnit.cycle ≠ 0 :=
  (AInfinityAlgebra.cohomologyClass_strictUnit_ne_zero_iff_nontrivial hA.strictUnit_one).mpr
    (hA.nontrivial_cohomology_iff_aInfinity.mp hnt)

/-- Strictly unital minimal `A∞` model on cohomology of a unital DG algebra over a field. -/
noncomputable def unitalMinimalModel (hA : IsDGAlgebra 𝒜 dA) (hnt : Nontrivial hA.Cohomology) :
    AInfinityAlgebra K hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.Cohomology :=
  hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.unitalMinimalModel hA.strictUnit_one
    (unitClass_ne_zero_of_nontrivial hA hnt)

/-- Unitally positive minimal `A∞` model `K · 1 ⊕ H^{>0}(A)` of a unital DG algebra over a field. -/
noncomputable def unitallyPositiveMinimalModel (hA : IsDGAlgebra 𝒜 dA)
    (hnt : Nontrivial hA.Cohomology) :
    AInfinityAlgebra K ((hA.unitalMinimalModel hnt).unitallyPositiveSubmodule
      (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
        hA.strictUnit_one.cohomologicalUnit.cycle)) :=
  (hA.unitalMinimalModel hnt).unitallyPositiveAlgebra
    (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.strictUnit_unitalMinimalModel hA.strictUnit_one
      (unitClass_ne_zero_of_nontrivial hA hnt))

/-- The unitally positive minimal model of a unital DG algebra is minimal. -/
theorem isMinimal_unitallyPositiveMinimalModel (hA : IsDGAlgebra 𝒜 dA)
    (hnt : Nontrivial hA.Cohomology) : (hA.unitallyPositiveMinimalModel hnt).IsMinimal :=
  (hA.unitalMinimalModel hnt).isMinimal_unitallyPositiveAlgebra _
    (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isMinimal_unitalMinimalModel _ _)

/-- The cohomology class `[1]` is a strict unit of `unitallyPositiveMinimalModel`. -/
theorem strictUnit_unitallyPositiveMinimalModel (hA : IsDGAlgebra 𝒜 dA)
    (hnt : Nontrivial hA.Cohomology) :
    (hA.unitallyPositiveMinimalModel hnt).StrictUnit
      ((hA.unitalMinimalModel hnt).unitallyPositiveUnit
        (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
          hA.strictUnit_one.cohomologicalUnit.cycle)) :=
  (hA.unitalMinimalModel hnt).strictUnit_unitallyPositiveAlgebra _

/-- A DG quasi-isomorphism transports nontriviality of cohomology from source to target. -/
theorem nontrivial_cohomology_of_quasiIso {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology) : Nontrivial hB.Cohomology :=
  (Equiv.ofBijective φ.cohomologyMap hqi).symm.nontrivial

private theorem isStrictlyUnital_minimalTransferComp {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology) :
    ((hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.unitalMinimalModelProjection hB.strictUnit_one
        (unitClass_ne_zero_of_nontrivial hB (nontrivial_cohomology_of_quasiIso φ hqi hntA))).comp
      (φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom.comp
        (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.unitalMinimalModelInclusion hA.strictUnit_one
          (unitClass_ne_zero_of_nontrivial hA hntA)))).IsStrictlyUnital
      (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.strictUnit_unitalMinimalModel hA.strictUnit_one
        (unitClass_ne_zero_of_nontrivial hA hntA))
      (hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.strictUnit_unitalMinimalModel hB.strictUnit_one
        (unitClass_ne_zero_of_nontrivial hB (nontrivial_cohomology_of_quasiIso φ hqi hntA))) :=
  (hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isStrictlyUnital_unitalMinimalModelProjection _
      _).comp (φ.toAInfinityStrictUnitalHom.isStrictlyUnital_toAInfinityHom.comp
    (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isStrictlyUnital_unitalMinimalModelInclusion _ _))

/-- **Quasi-isomorphism invariance of unitally positive minimal models.** A quasi-isomorphism `φ`
of unital DG algebras over a field induces a strictly unital `A∞` isomorphism between their
unitally positive minimal models `K · 1 ⊕ H^{>0}`. -/
noncomputable def unitallyPositiveEquivOfQuasiIso {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology) :
    AInfinityHom (hA.unitallyPositiveMinimalModel hntA)
      (hB.unitallyPositiveMinimalModel (nontrivial_cohomology_of_quasiIso φ hqi hntA)) :=
  (isStrictlyUnital_minimalTransferComp φ hqi hntA).restrictUnitallyPositive

/-- `unitallyPositiveEquivOfQuasiIso` is strictly unital. -/
theorem isStrictlyUnital_unitallyPositiveEquivOfQuasiIso {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology) :
    (unitallyPositiveEquivOfQuasiIso φ hqi hntA).IsStrictlyUnital
      (hA.strictUnit_unitallyPositiveMinimalModel hntA)
      (hB.strictUnit_unitallyPositiveMinimalModel
        (nontrivial_cohomology_of_quasiIso φ hqi hntA)) :=
  (isStrictlyUnital_minimalTransferComp φ hqi hntA).isStrictlyUnital_restrictUnitallyPositive

/-- `unitallyPositiveEquivOfQuasiIso` is an `A∞` isomorphism. -/
theorem isIso_unitallyPositiveEquivOfQuasiIso {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology) : (unitallyPositiveEquivOfQuasiIso φ hqi hntA).IsIso :=
  (isStrictlyUnital_minimalTransferComp φ hqi hntA).isIso_restrictUnitallyPositive_of_isQuasiIso
    (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isMinimal_unitalMinimalModel _ _)
    (hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isMinimal_unitalMinimalModel _ _)
    ((hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isQuasiIso_unitalMinimalModelProjection _ _).comp
      (((φ.isQuasiIso_toAInfinityHom_iff_bijective_cohomologyMap).mpr hqi).comp
        (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.isQuasiIso_unitalMinimalModelInclusion _ _)))

/-- The linear part of `unitallyPositiveEquivOfQuasiIso` agrees with `φ.cohomologyMap` on
`K · 1 ⊕ H^{>0}(A)`. -/
theorem coe_linearPart_unitallyPositiveEquivOfQuasiIso {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} (φ : DGAlgHom hA hB) (hqi : Function.Bijective φ.cohomologyMap)
    (hntA : Nontrivial hA.Cohomology)
    (x : (hA.unitalMinimalModel hntA).unitallyPositiveSubmodule
      (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
        hA.strictUnit_one.cohomologicalUnit.cycle)) :
    (((unitallyPositiveEquivOfQuasiIso φ hqi hntA).linearPart x : _) :
        hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.Cohomology) =
      hB.cohomologyEquivAInfinity (φ.cohomologyMap (hA.cohomologyEquivAInfinity.symm (x : _))) := by
  let AA := hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let BB := hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  have hlin := AInfinityHom.coe_linearPart_restrictUnitallyPositive
    (isStrictlyUnital_minimalTransferComp φ hqi hntA) x
  change (((unitallyPositiveEquivOfQuasiIso φ hqi hntA).linearPart x : _) : BB.Cohomology) = _
    at hlin
  rw [hlin, AInfinityHom.linearPart_comp, AInfinityHom.linearPart_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, AInfinityAlgebra.linearPart_unitalMinimalModelProjection,
    AInfinityAlgebra.linearPart_unitalMinimalModelInclusion]
  have hzA := AA.unitalCohomologyContraction_incl_mem_cycles hA.strictUnit_one
    (unitClass_ne_zero_of_nontrivial hA hntA) (x : _)
  have hzB := φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom.linearPart_mem_cycles
    hzA
  rw [BB.unitalCohomologyContraction_proj_of_mem_cycles hB.strictUnit_one
      (unitClass_ne_zero_of_nontrivial hB (nontrivial_cohomology_of_quasiIso φ hqi hntA)) hzB,
    ← AInfinityHom.cohomologyMap_cohomologyClass
      φ.toAInfinityStrictUnitalHom.toAInfinityStrictHom.toAInfinityHom hzA,
    AA.cohomologyClass_unitalCohomologyContraction_incl, φ.cohomologyEquivAInfinity_cohomologyMap,
    LinearEquiv.apply_symm_apply]

end Field

/-! ### Section 3: Nontrivial and hypothesis-sharpness witnesses -/

section Witnesses

private noncomputable def tszePiece (K : Type uK) [Field K] (deg p : ℤ) :
    Submodule K (TrivSqZeroExt K K) :=
  if p = 0 then LinearMap.range (TrivSqZeroExt.inlAlgHom K K K).toLinearMap
  else if p = deg then LinearMap.range (TrivSqZeroExt.inrHom K K) else ⊥

private noncomputable def tszeDecomposeHom (K : Type uK) [Field K] {deg : ℤ} (hdeg : deg ≠ 0) :
    TrivSqZeroExt K K →+ ⨁ p : ℤ, tszePiece K deg p :=
  ((DirectSum.of (fun p : ℤ ↦ tszePiece K deg p) 0).comp
    ((LinearMap.codRestrict (tszePiece K deg 0) (TrivSqZeroExt.inlAlgHom K K K).toLinearMap
      fun r ↦ ⟨r, rfl⟩).toAddMonoidHom.comp (TrivSqZeroExt.fstHom K K K).toAddMonoidHom)) +
  ((DirectSum.of (fun p : ℤ ↦ tszePiece K deg p) deg).comp
    ((LinearMap.codRestrict (tszePiece K deg deg) (TrivSqZeroExt.inrHom K K)
      fun m ↦ by simp [tszePiece, hdeg]).toAddMonoidHom.comp
      (TrivSqZeroExt.sndHom K K).toAddMonoidHom))

@[instance_reducible]
private noncomputable def tszeGradedAlgebra (K : Type uK) [Field K] {deg : ℤ} (hdeg : deg ≠ 0) :
    GradedAlgebra (tszePiece K deg) where
  decompose' := tszeDecomposeHom K hdeg
  left_inv x := by
    simp only [tszeDecomposeHom, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
      DirectSum.coeAddMonoidHom_of]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  right_inv z := by
    change (tszeDecomposeHom K hdeg).comp (DirectSum.coeAddMonoidHom (tszePiece K deg)) z = z
    induction z using DirectSum.induction_on with
    | zero => exact map_zero _
    | add u v hu hv => rw [map_add, hu, hv]
    | of p y =>
      rcases y with ⟨y, hy⟩; rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
      simp only [tszeDecomposeHom, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      have hinl0 : ((LinearMap.codRestrict (tszePiece K deg 0)
          (TrivSqZeroExt.inlAlgHom K K K).toLinearMap (fun r ↦ ⟨r, rfl⟩)).toAddMonoidHom
            ((TrivSqZeroExt.fstHom K K K).toAddMonoidHom 0)) = 0 := by rw [map_zero, map_zero]
      have hinr0 : ((LinearMap.codRestrict (tszePiece K deg deg) (TrivSqZeroExt.inrHom K K)
          (fun m ↦ by simp [tszePiece, hdeg])).toAddMonoidHom
            ((TrivSqZeroExt.sndHom K K).toAddMonoidHom 0)) = 0 := by rw [map_zero, map_zero]
      by_cases hp0 : p = 0
      · subst hp0
        obtain ⟨r, rfl⟩ : ∃ r : K, TrivSqZeroExt.inl r = y := by simpa [tszePiece] using hy
        have h2 : ((LinearMap.codRestrict (tszePiece K deg deg) (TrivSqZeroExt.inrHom K K)
            (fun m ↦ by simp [tszePiece, hdeg])).toAddMonoidHom
              ((TrivSqZeroExt.sndHom K K).toAddMonoidHom (TrivSqZeroExt.inl r))) = 0 :=
          Subtype.ext rfl
        rw [h2, map_zero, add_zero]; congr 1
      · by_cases hpd : p = deg
        · obtain ⟨m, rfl⟩ : ∃ m : K, TrivSqZeroExt.inr m = y := by
            rw [hpd] at hy; simpa [tszePiece, hdeg] using hy
          subst hpd
          have h1 : ((LinearMap.codRestrict (tszePiece K p 0)
              (TrivSqZeroExt.inlAlgHom K K K).toLinearMap (fun r ↦ ⟨r, rfl⟩)).toAddMonoidHom
                ((TrivSqZeroExt.fstHom K K K).toAddMonoidHom (TrivSqZeroExt.inr m))) = 0 :=
            Subtype.ext rfl
          rw [h1, map_zero, zero_add]; congr 1
        · have hy0 : y = 0 := by simpa [tszePiece, hp0, hpd] using hy
          subst hy0; rw [hinl0, hinr0, show (⟨0, hy⟩ : tszePiece K deg p) = 0 from Subtype.ext rfl,
            map_zero, map_zero, map_zero, add_zero]
  one_mem := ⟨1, rfl⟩
  mul_mem {i j x y} hx hy := by
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨r, rfl⟩ : ∃ r : K, TrivSqZeroExt.inl r = x := by simpa [tszePiece] using hx
      rw [zero_add, TrivSqZeroExt.inl_mul_eq_smul]; exact (tszePiece K deg j).smul_mem r hy
    · by_cases hid : i = deg
      · obtain ⟨m, rfl⟩ : ∃ m : K, TrivSqZeroExt.inr m = x := by
          rw [hid] at hx; simpa [tszePiece, hdeg] using hx
        by_cases hj0 : j = 0
        · subst hj0; obtain ⟨s, rfl⟩ : ∃ s : K, TrivSqZeroExt.inl s = y :=
            by simpa [tszePiece] using hy
          rw [add_zero, hid, TrivSqZeroExt.inr_mul_inl]; simp [tszePiece, hdeg]
        · by_cases hjd : j = deg
          · obtain ⟨n, rfl⟩ : ∃ n : K, TrivSqZeroExt.inr n = y := by
              rw [hjd] at hy; simpa [tszePiece, hdeg] using hy
            rw [TrivSqZeroExt.inr_mul_inr]; exact Submodule.zero_mem _
          · rw [show y = 0 by simpa [tszePiece, hj0, hjd] using hy, mul_zero]
            exact Submodule.zero_mem _
      · rw [show x = 0 by simpa [tszePiece, hi0, hid] using hx, zero_mul]
        exact Submodule.zero_mem _

/-- **Positive witness.** Over any field `K`, `K ⊕ K[-1]` with zero differential has nontrivial
`unitallyPositiveMinimalModel` containing a nonzero element of degree `1`. -/
theorem exists_nontrivial_unitallyPositiveMinimalModel (K : Type uK) [Field K] :
    ∃ (E : Type uK) (_ : CommRing E) (_ : Algebra K E) (𝒜 : ℤ → Submodule K E)
      (inst : GradedAlgebra 𝒜) (h : @IsDGAlgebra K E _ _ _ 𝒜 inst 0)
      (hnt : Nontrivial h.Cohomology),
      Nontrivial ((h.unitalMinimalModel hnt).unitallyPositiveSubmodule
        (h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.cohomologyClass
          h.strictUnit_one.cohomologicalUnit.cycle)) ∧
      ∃ x ∈ (h.unitallyPositiveMinimalModel hnt).grading.piece 1, x ≠ 0 := by
  let inst := tszeGradedAlgebra K (one_ne_zero : (1 : ℤ) ≠ 0)
  let h : @IsDGAlgebra K (TrivSqZeroExt K K) _ _ _ (tszePiece K 1) inst 0 :=
    @isDGAlgebra_zero K (TrivSqZeroExt K K) _ _ _ (tszePiece K 1) inst
  have hnt : Nontrivial h.Cohomology := (@algEquivCohomologyOfZero K (TrivSqZeroExt K K) _ _ _
    (tszePiece K 1) inst).toEquiv.nontrivial_congr.mp inferInstance
  refine ⟨TrivSqZeroExt K K, inferInstance, inferInstance, tszePiece K 1, inst, h, hnt,
    ⟨⟨(h.unitalMinimalModel hnt).unitallyPositiveUnit _, 0, fun heq ↦
      unitClass_ne_zero_of_nontrivial h hnt (by simpa using congrArg Subtype.val heq)⟩⟩, ?_⟩
  let AA := h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  have hz : TrivSqZeroExt.inr (1 : K) ∈ AA.cycles := by simp [AA]
  have hc1 : AA.cohomologyClass hz ∈ (h.unitalMinimalModel hnt).grading.piece 1 := by
    rw [unitalMinimalModel, AInfinityAlgebra.unitalMinimalModel_grading]
    exact AA.cohomologyClass_mem_cohomologyGrading_piece hz (by simp [AA, tszePiece])
  have hne : AA.cohomologyClass hz ≠ 0 := by
    rw [ne_eq, AA.cohomologyClass_eq_zero_iff, AA.mem_boundaries]; rintro ⟨b, hb⟩; simp [AA] at hb
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hb.symm)
  let hunit := AA.strictUnit_unitalMinimalModel h.strictUnit_one
    (unitClass_ne_zero_of_nontrivial h hnt)
  have hmem := (h.unitalMinimalModel hnt).piece_le_unitallyPositiveSubmodule
    (AA.cohomologyClass h.strictUnit_one.cohomologicalUnit.cycle) zero_lt_one hc1
  refine ⟨⟨AA.cohomologyClass hz, hmem⟩, ?_, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  have hgr := AInfinityAlgebra.unitallyPositiveAlgebra_grading (h.unitalMinimalModel hnt) hunit
  change (⟨AA.cohomologyClass hz, hmem⟩ : _) ∈
    ((h.unitalMinimalModel hnt).unitallyPositiveAlgebra hunit).grading.piece 1
  rw [hgr]
  exact (AInfinityAlgebra.mem_unitallyPositiveGrading_piece (h.unitalMinimalModel hnt) hunit
    (p := 1) (x := ⟨AA.cohomologyClass hz, hmem⟩)).mpr hc1

/-- **Sharpness witness.** Over any field `K`, the contractible unital DG algebra `K ⊕ K[1]`
(`d ε = 1`) is nontrivial with `[1] = 0` and `¬ Nontrivial H*(A)`. -/
theorem exists_nontrivial_acyclic_unital_dgAlgebra (K : Type uK) [Field K] :
    ∃ (E : Type uK) (_ : CommRing E) (_ : Algebra K E) (𝒜 : ℤ → Submodule K E)
      (inst : GradedAlgebra 𝒜) (d : E →ₗ[K] E) (h : @IsDGAlgebra K E _ _ _ 𝒜 inst d),
      Nontrivial E ∧ (1 : h.Cohomology) = 0 ∧ ¬ Nontrivial h.Cohomology := by
  let inst := tszeGradedAlgebra K (by decide : (-1 : ℤ) ≠ 0)
  let d : TrivSqZeroExt K K →ₗ[K] TrivSqZeroExt K K :=
    (TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ TrivSqZeroExt.sndHom K K
  have hd : @IsDGAlgebra K (TrivSqZeroExt K K) _ _ _ (tszePiece K (-1)) inst d :=
    { map_mem := fun {p a} ha ↦ by
        by_cases hp0 : p = 0
        · subst hp0
          obtain ⟨r, rfl⟩ : ∃ r : K, TrivSqZeroExt.inl r = a := by simpa [tszePiece] using ha
          simp [d]
        · by_cases hpm : p = -1
          · subst hpm; rw [neg_add_cancel]; exact ⟨a.snd, rfl⟩
          · rw [show a = 0 by simpa [tszePiece, hp0, hpm] using ha, map_zero]
            exact Submodule.zero_mem _
      sq_zero := fun a ↦ TrivSqZeroExt.ext (by simp [d]) (by simp [d])
      leibniz := fun {p a} ha b ↦ by
        by_cases hp0 : p = 0
        · subst hp0
          obtain ⟨r, rfl⟩ : ∃ r : K, TrivSqZeroExt.inl r = a := by simpa [tszePiece] using ha
          exact TrivSqZeroExt.ext (by simp [d, mul_comm]) (by simp [d])
        · by_cases hpm : p = -1
          · subst hpm; obtain ⟨m, rfl⟩ : ∃ m : K, TrivSqZeroExt.inr m = a :=
              by simpa [tszePiece, hp0] using ha
            exact TrivSqZeroExt.ext (by simp [d, mul_comm]) (by simp [d])
          · rw [show a = 0 by simpa [tszePiece, hp0, hpm] using ha]; simp }
  have hone : (1 : hd.Cohomology) = 0 := by
    change Ideal.Quotient.mk hd.boundaries.asIdeal 1 = 0
    rw [hd.quotientMk_eq_zero_iff, hd.mem_boundaries]
    exact ⟨TrivSqZeroExt.inr 1, TrivSqZeroExt.ext (by simp [d]) (by simp [d])⟩
  exact ⟨TrivSqZeroExt K K, inferInstance, inferInstance, tszePiece K (-1), inst, d, hd,
    inferInstance, hone, fun hnt ↦ by let _ := hnt; exact one_ne_zero hone⟩

end Witnesses

end IsDGAlgebra

end TauCeti
