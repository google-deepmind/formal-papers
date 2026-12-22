module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent

import PaperLib.AlgebraicGeometry.Morphisms.InjectiveDominant
import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellInjectivity
import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellLie
import PaperLib.RepresentationTheory.AlgebraicGroup.BigCellMaps
import PaperLib.RepresentationTheory.AlgebraicGroup.CartanSubgroupSolvable
import Mathlib.Algebra.Lie.Solvable
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Dynamic Big-Cell Birationality for Connected Affine Algebraic Groups

For a connected finite-type commutative Hopf algebra `H` over an algebraically closed field `C`
of characteristic zero and a cocharacter `l : H →ₐc[C] C[T, T⁻¹]`, the dynamic big-cell
multiplication morphism induces a `C`-algebra isomorphism on fraction fields
`Frac(H) ≃ₐ[C] Frac(U⁻ ⊗[C] (Z₀ ⊗[C] U⁺))`.

## Main results

* `PaperLib.AlgebraicGroup.dynamicBigCell_fractionRing_algEquiv`: dynamic big-cell birationality
  `FractionRing H ≃ₐ[C] FractionRing (U⁻ ⊗[C] (Z₀ ⊗[C] U⁺))`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  Theorem 8.3.6 and §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Theorem 21.84.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open TauCeti.Bialgebra (CounitAlgebra)
open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight includeLeft_toAlgHom
  includeRight_toAlgHom)
open Ideal.Quotient (eq_zero_iff_mem mk_surjective)
open scoped TensorProduct

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private abbrev Der (C X : Type u) [Field C] [CommRing X] [Bialgebra C X] :=
  Derivation C X (CounitAlgebra C X C)

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private noncomputable abbrev BigCellAlg {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := (H ⧸ (negIdeal H l).toIdeal) ⊗[C]
  ((H ⧸ (leviIdeal H l).toIdeal) ⊗[C] (H ⧸ (posIdeal H l).toIdeal))

private noncomputable def πNeg {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (negIdeal H l).toIdeal

private noncomputable def πZero {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (leviIdeal H l).toIdeal

private noncomputable def πPos {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  Bialgebra.Quotient.mkBialgHom (R := C) (posIdeal H l).toIdeal

private noncomputable def inclMid {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : (H ⧸ (leviIdeal H l).toIdeal) →ₐc[C]
    BigCellAlg H l := includeRight.comp includeLeft

private noncomputable def inclRight {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : (H ⧸ (posIdeal H l).toIdeal) →ₐc[C]
    BigCellAlg H l := includeRight.comp includeRight

private lemma toConv_comp_bigCellMulHom {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) {A : Type u} [CommRing A] [Algebra C A]
    (f : BigCellAlg H l →ₐ[C] A) : WithConv.toConv (f.comp (bigCellMulHom H l)) =
      BialgHom.mapDomain (πNeg H l) (WithConv.toConv (f.comp (includeLeft).toAlgHom)) *
      (BialgHom.mapDomain (πZero H l) (WithConv.toConv (f.comp (inclMid H l).toAlgHom)) *
      BialgHom.mapDomain (πPos H l) (WithConv.toConv (f.comp (inclRight H l).toAlgHom))) := by
  let m := Algebra.TensorProduct.map (πNeg H l).toAlgHom
    (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom)
  let g := (f.comp m).comp (Algebra.TensorProduct.lTensor (H : Type u)
    (Bialgebra.comulAlgHom C H))
  let g₂ := (f.comp Algebra.TensorProduct.includeRight).comp
    (Algebra.TensorProduct.map (πZero H l).toAlgHom (πPos H l).toAlgHom)
  rw [show f.comp (bigCellMulHom H l) = g.comp (Bialgebra.comulAlgHom C H) from by
      rw [bigCellMulHom_def]; rfl,
    AlgHom.toConv_comp_comulAlgHom g,
    show g.comp Algebra.TensorProduct.includeLeft = (f.comp (includeLeft :
      (H ⧸ (negIdeal H l).toIdeal) →ₐc[C] BigCellAlg H l).toAlgHom).comp (πNeg H l).toAlgHom
      from by ext x; simp [g, m, includeLeft_toAlgHom],
    show g.comp Algebra.TensorProduct.includeRight = g₂.comp (Bialgebra.comulAlgHom C H) from by
      ext x; simp [g, m, g₂], AlgHom.toConv_comp_comulAlgHom g₂,
    show g₂.comp Algebra.TensorProduct.includeLeft = (f.comp (inclMid H l).toAlgHom).comp
      (πZero H l).toAlgHom from by ext x; simp [g₂, inclMid, BialgHom.comp_toAlgHom,
        includeLeft_toAlgHom, includeRight_toAlgHom],
    show g₂.comp Algebra.TensorProduct.includeRight = (f.comp (inclRight H l).toAlgHom).comp
      (πPos H l).toAlgHom from by
      ext x; simp [g₂, inclRight, BialgHom.comp_toAlgHom, includeRight_toAlgHom],
    BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]

section Birationality

private lemma exists_algHom_of_isMaximal_finiteType {C R : Type u} [Field C] [IsAlgClosed C]
    [CommRing R] [Algebra C R] [Algebra.FiniteType C R] (m : Ideal R) [m.IsMaximal] :
    ∃ ψ : R →ₐ[C] C, RingHom.ker ψ.toRingHom = m := by
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType C R›
  have hint := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
    ((Ideal.Quotient.mkₐ C m).comp g).toRingHom (mk_surjective.comp hg)
  rw [show (((Ideal.Quotient.mkₐ C m).comp g).toRingHom.comp MvPolynomial.C) =
    algebraMap C (R ⧸ m) by ext c; simp] at hint
  have : Algebra.IsAlgebraic C (R ⧸ m) := (⟨hint⟩ : Algebra.IsIntegral C _).isAlgebraic
  refine ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[C] C).comp (Ideal.Quotient.mkₐ C m), ?_⟩
  ext r; simp [RingHom.mem_ker, eq_zero_iff_mem]

private lemma bigCellMulHom_injOn_closedPoints {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    Set.InjOn (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (bigCellMulHom H l).toRingHom))
      (closedPoints (AlgebraicGeometry.Spec (.of (BigCellAlg H l)))) := by
  have : Algebra.FiniteType C (BigCellAlg H l) := bigCell_finiteType H l; intro p₁ hp₁ p₂ hp₂ hspec
  have : p₁.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p₁).mp (mem_closedPoints_iff.mp hp₁)
  have : p₂.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p₂).mp (mem_closedPoints_iff.mp hp₂)
  obtain ⟨ψ₁, hψ₁⟩ := exists_algHom_of_isMaximal_finiteType (C := C) p₁.asIdeal
  obtain ⟨ψ₂, hψ₂⟩ := exists_algHom_of_isMaximal_finiteType (C := C) p₂.asIdeal
  have hker_comp : RingHom.ker (ψ₁.comp (bigCellMulHom H l)).toRingHom =
      RingHom.ker (ψ₂.comp (bigCellMulHom H l)).toRingHom := by
    ext x; change (bigCellMulHom H l) x ∈ RingHom.ker ψ₁.toRingHom ↔
      (bigCellMulHom H l) x ∈ RingHom.ker ψ₂.toRingHom; rw [hψ₁, hψ₂]
    have hm : ∀ (p : AlgebraicGeometry.Spec (.of (BigCellAlg H l))) (y : H),
        y ∈ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (bigCellMulHom H l).toRingHom)
          p).asIdeal ↔ (bigCellMulHom H l) y ∈ p.asIdeal := fun p y ↦ by
      rw [congrArg PrimeSpectrum.asIdeal (AlgebraicGeometry.Spec.map_apply _ p)]; rfl
    exact (hm p₁ x).symm.trans ((eq_iff_iff.mp (congrArg
      (fun q : AlgebraicGeometry.Spec (.of (H : Type u)) ↦ x ∈ q.asIdeal) hspec)).trans (hm p₂ x))
  have hcomp_eq : ψ₁.comp (bigCellMulHom H l) = ψ₂.comp (bigCellMulHom H l) := by
    ext x; have hx : x - algebraMap C H ((ψ₁.comp (bigCellMulHom H l)) x) ∈
        RingHom.ker (ψ₁.comp (bigCellMulHom H l)).toRingHom := by
      rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        Algebra.algebraMap_self_apply, sub_self]
    rw [hker_comp, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hx; exact hx.symm
  let ι₁ : (H ⧸ (negIdeal H l).toIdeal) →ₐc[C] BigCellAlg H l := includeLeft
  let f₁Neg := ψ₁.comp ι₁.toAlgHom; let f₂Neg := ψ₂.comp ι₁.toAlgHom
  let f₁Pos := ψ₁.comp (inclRight H l).toAlgHom; let f₂Pos := ψ₂.comp (inclRight H l).toAlgHom
  let u₁Neg := BialgHom.mapDomain (πNeg H l) (WithConv.toConv f₁Neg)
  let z₁ := BialgHom.mapDomain (πZero H l) (WithConv.toConv (ψ₁.comp (inclMid H l).toAlgHom))
  let u₁Pos := BialgHom.mapDomain (πPos H l) (WithConv.toConv f₁Pos)
  let u₂Neg := BialgHom.mapDomain (πNeg H l) (WithConv.toConv f₂Neg)
  let z₂ := BialgHom.mapDomain (πZero H l) (WithConv.toConv (ψ₂.comp (inclMid H l).toAlgHom))
  let u₂Pos := BialgHom.mapDomain (πPos H l) (WithConv.toConv f₂Pos)
  have hprod : u₁Neg * (z₁ * u₁Pos) = u₂Neg * (z₂ * u₂Pos) := by
    rw [← toConv_comp_bigCellMulHom H l ψ₁, ← toConv_comp_bigCellMulHom H l ψ₂, hcomp_eq]
  have hunip : ∀ (m : H.obj →ₐc[C] LaurentPolynomial C)
      (f : (H ⧸ m.unipotentDefiningHopfIdeal.toIdeal) →ₐ[C] C), BialgHom.mapDomain
        (Bialgebra.Quotient.mkBialgHom (R := C) m.unipotentDefiningHopfIdeal.toIdeal)
        (WithConv.toConv f) ∈ Cocharacter.unipotent C m := fun m f ↦ by
    rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ _
  have hu₁Neg := hunip l.oppositeCocharacter f₁Neg; have hu₂Neg := hunip l.oppositeCocharacter f₂Neg
  have hu₁Pos := hunip l f₁Pos; have hu₂Pos := hunip l f₂Pos
  have hlevi : ∀ ψ : BigCellAlg H l →ₐ[C] C,
      BialgHom.mapDomain (πZero H l) (WithConv.toConv (ψ.comp (inclMid H l).toAlgHom)) ∈
        Cocharacter.levi C l := fun ψ ↦ by
    rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of C C),
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx; rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    change (ψ.comp (inclMid H l).toAlgHom) (πZero H l x) = 0
    rw [show πZero H l x =
      0 from eq_zero_iff_mem.mpr (HopfIdeal.le_identityComponent _ hx), map_zero]
  have hz₁ := hlevi ψ₁; have hz₂ := hlevi ψ₂
  have hneg_eq : u₂Neg⁻¹ * u₁Neg = (z₂ * u₂Pos) * (z₁ * u₁Pos)⁻¹ := by
    calc u₂Neg⁻¹ * u₁Neg = u₂Neg⁻¹ * (u₁Neg * (z₁ * u₁Pos)) * (z₁ * u₁Pos)⁻¹ := by group
      _ = u₂Neg⁻¹ * (u₂Neg * (z₂ * u₂Pos)) * (z₁ * u₁Pos)⁻¹ := by rw [hprod]
      _ = (z₂ * u₂Pos) * (z₁ * u₁Pos)⁻¹ := by group
  have hmem_neg := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₂Neg) hu₁Neg
  have hmem_pos : (z₂ * u₂Pos) * (z₁ * u₁Pos)⁻¹ ∈ Cocharacter.parabolic C l :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Cocharacter.levi_le_parabolic hz₂)
      (Cocharacter.unipotent_le_parabolic hu₂Pos)) (Subgroup.inv_mem _ (Subgroup.mul_mem _
        (Cocharacter.levi_le_parabolic hz₁) (Cocharacter.unipotent_le_parabolic hu₁Pos)))
  have hmem_levi : u₂Neg⁻¹ * u₁Neg ∈ Cocharacter.levi C l.oppositeCocharacter := by
    rw [Cocharacter.levi_oppositeCocharacter, ← Cocharacter.parabolic_inf_oppositeCocharacter l]
    exact ⟨hneg_eq ▸ hmem_pos, Cocharacter.unipotent_le_parabolic hmem_neg⟩
  have huNeg_eq : u₁Neg = u₂Neg := by
    have h1 := Cocharacter.eq_one_of_mem_unipotent_of_mem_levi hmem_neg hmem_levi
    change u₂Neg⁻¹ * u₁Neg = 1 at h1; exact (inv_mul_eq_one.mp h1).symm
  have hzu_inv : u₁Pos⁻¹ * z₁⁻¹ = u₂Pos⁻¹ * z₂⁻¹ := by
    have hzu' : z₁ * u₁Pos = z₂ * u₂Pos := by simpa [huNeg_eq] using congrArg (u₁Neg⁻¹ * ·) hprod
    simpa [mul_inv_rev] using congrArg (·⁻¹) hzu'
  obtain ⟨huPos_inv, hz_inv⟩ := Cocharacter.eq_of_unipotent_mul_levi_eq (Subgroup.inv_mem _ hu₁Pos)
    (Subgroup.inv_mem _ hu₂Pos) (Subgroup.inv_mem _ hz₁) (Subgroup.inv_mem _ hz₂) hzu_inv
  have h1 := congrArg WithConv.ofConv
    (BialgHom.mapDomain_injective_of_surjective (πNeg H l) mk_surjective huNeg_eq)
  have h2 := congrArg WithConv.ofConv
    (BialgHom.mapDomain_injective_of_surjective (πZero H l) mk_surjective (inv_injective hz_inv))
  have h3 := congrArg WithConv.ofConv
    (BialgHom.mapDomain_injective_of_surjective (πPos H l) mk_surjective (inv_injective huPos_inv))
  simp only [ι₁, inclMid, inclRight, BialgHom.comp_toAlgHom, f₁Neg, f₂Neg, f₁Pos, f₂Pos,
    includeLeft_toAlgHom, includeRight_toAlgHom] at h1 h2 h3
  have hψ_eq : ψ₁ = ψ₂ := Algebra.TensorProduct.ext h1 (Algebra.TensorProduct.ext
    (by ext x; exact AlgHom.congr_fun h2 x) (by ext x; exact AlgHom.congr_fun h3 x))
  apply PrimeSpectrum.ext; rw [← hψ₁, ← hψ₂, hψ_eq]

open CategoryTheory AlgebraicGeometry Scheme.Hom in
private lemma exists_fractionRing_algEquiv_of_injOn_closedPoints {C A B : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [CommRing A] [IsDomain A] [Algebra C A] [Algebra.FiniteType C A]
    [CommRing B] [IsDomain B] [Algebra C B] [Algebra.FiniteType C B] (φ : A →ₐ[C] B)
    (hφ_inj : Function.Injective φ) (hpts : Set.InjOn
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (closedPoints (Spec (.of B)))) :
    Nonempty (FractionRing A ≃ₐ[C] FractionRing B) := by
  obtain ⟨a, ha, _⟩ := exists_basicOpen_isIso_specMap_of_injOn_closedPoints φ hφ_inj hpts
  let X := Spec (CommRingCat.of A); let Y := Spec (CommRingCat.of B)
  let f : Y ⟶ X := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have : IsIntegral X := (affine_isIntegral_iff (CommRingCat.of A)).mpr inferInstance
  have : IsIntegral Y := (affine_isIntegral_iff (CommRingCat.of B)).mpr inferInstance
  let : X.Over (Spec (.of C)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap C A))⟩
  let : Y.Over (Spec (.of C)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap C B))⟩
  have : f.IsOver (Spec (.of C)) := ⟨by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap C A)) =
      Spec.map (CommRingCat.ofHom (algebraMap C B))
    rw [← Spec.map_comp]; congr 1; ext c; exact φ.commutes c⟩
  have hf_dom : IsDominant f := by
    rw [isDominant_iff_genericPoint_eq, genericPoint_eq_bot_of_affine,
      genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot φ.toRingHom).mp hφ_inj)
  let U : X.Opens := PrimeSpectrum.basicOpen a
  have : Nonempty U :=
    ⟨⟨(⊥ : PrimeSpectrum (CommRingCat.of A)),
      by change a ∉ (⊥ : PrimeSpectrum A).asIdeal; simp [ha]⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := nonempty_preimage_of_isDominant f U
  have : IsDominant U.ι :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion U.ι)
  have : IsDominant (f ⁻¹ᵁ U).ι :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion _)
  have : IsDominant (f ∣_ U) :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion _)
  have : IsIso (functionFieldMap f) := by
    have h1 := functionFieldMap_comp (f ∣_ U) U.ι; have h2 := functionFieldMap_comp (f ⁻¹ᵁ U).ι f
    have heq : functionFieldMap (f ∣_ U ≫ U.ι) = functionFieldMap ((f ⁻¹ᵁ U).ι ≫ f) := by
      rw [eq_functionFieldMap_iff, SpecMap_functionFieldMap_fromSpecStalk, morphismRestrict_ι f U]
    rw [show functionFieldMap f = (functionFieldMap U.ι ≫ functionFieldMap (f ∣_ U)) ≫
      inv (functionFieldMap (f ⁻¹ᵁ U).ι) by
      rw [← (h2.symm.trans heq.symm).trans h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
    infer_instance
  let eA := functionFieldAlgEquivOfIsOpenImmersion (k := C) (R := A) (Y := X)
    (𝟙 X) (Category.id_comp _) (FractionRing A)
  let eB := functionFieldAlgEquivOfIsOpenImmersion (k := C) (R := B) (Y := Y)
    (𝟙 Y) (Category.id_comp _) (FractionRing B)
  exact ⟨(eA.symm.trans (AlgEquiv.ofCommutes
    (e := (asIso (functionFieldMap f)).commRingCatIsoToRingEquiv)
    (functionFieldMap_algebraMap C f))).trans eB⟩

/-- **Dynamic big-cell birationality.**
For a connected finite-type commutative Hopf algebra `H` over an algebraically closed field `C`
of characteristic zero and any cocharacter `l : H →ₐc[C] LaurentPolynomial C`, the dynamic big-cell
multiplication morphism induces a `C`-algebra isomorphism on fraction fields
`Frac(H) ≃ₐ[C] Frac(U⁻ ⊗[C] (Z₀ ⊗[C] U⁺))`. -/
theorem dynamicBigCell_fractionRing_algEquiv
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H)) (l : H.obj →ₐc[C] LaurentPolynomial C) :
    Nonempty (FractionRing H ≃ₐ[C] FractionRing
      ((H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
        ((H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) ⊗[C]
          (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)))) := by
  obtain ⟨_, _⟩ := bigCell_isDomain H hconn l; have : Algebra.FiniteType C (BigCellAlg H l) :=
    bigCell_finiteType H l
  exact exists_fractionRing_algEquiv_of_injOn_closedPoints (A := (H : Type u)) (B := BigCellAlg H l)
    (bigCellMulHom H l) (bigCellMulHom_injective H hconn l) (bigCellMulHom_injOn_closedPoints H l)

end Birationality

section Witness

/-- Non-degenerate witness (`SL₂`): `SL₂` is connected, non-solvable, three-dimensional, and
admits a regular cocharacter whose dynamic big-cell multiplication morphism is birational. -/
private theorem exists_sl2_dynamicBigCell_witness
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :
    let SL2 := TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2
    ConnectedSpace (PrimeSpectrum SL2) ∧
      ¬ LieAlgebra.IsSolvable
        (Derivation C SL2 (TauCeti.Bialgebra.CounitAlgebra C SL2 C)) ∧
      Module.finrank C (Derivation C SL2 (TauCeti.Bialgebra.CounitAlgebra C SL2 C)) = 3 ∧
      ∃ l : SL2.obj →ₐc[C] LaurentPolynomial C,
        Nonempty (FractionRing SL2 ≃ₐ[C] FractionRing
          ((SL2.obj ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) ⊗[C]
            ((SL2.obj ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal)
              ⊗[C] (SL2.obj ⧸ l.unipotentDefiningHopfIdeal.toIdeal)))) ∧
        Module.finrank C (Derivation C
            (SL2.obj ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal)
            (TauCeti.Bialgebra.CounitAlgebra C
              (SL2.obj ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) C)) +
          (Module.finrank C (Derivation C
            (SL2.obj ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal)
            (TauCeti.Bialgebra.CounitAlgebra C
              (SL2.obj ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal)
              C)) +
          Module.finrank C (Derivation C (SL2.obj ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
            (TauCeti.Bialgebra.CounitAlgebra C
              (SL2.obj ⧸ l.unipotentDefiningHopfIdeal.toIdeal) C))) = 3 := by
  let SL2 := TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra C 2
  have hgeo : geometricallyConnectedCommHopfAlgProperty C SL2.obj := by
    rw [TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj]
    exact TauCeti.SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra C 2
  have hconn : ConnectedSpace (PrimeSpectrum SL2) := hgeo.connectedSpace
  have hnsolv : ¬ LieAlgebra.IsSolvable (Der C SL2) := not_isSolvable_lieAlgebra_sl2
  have hdim : Module.finrank C (Der C SL2) = 3 := by
    have htrans : ∀ {H₁ H₂ : _root_.CommHopfAlgCat.{u} C}, H₁ = H₂ →
        Module.finrank C (Der C H₁) = Module.finrank C (Der C H₂) := by rintro H₁ _ rfl; rfl
    rw [htrans (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj (R := C) 2),
      (TauCeti.SpecialLinear.tangentLieEquivSl (R := C) (B := C) 2).toLinearEquiv.finrank_eq]
    let e3 : LieAlgebra.SpecialLinear.sl (Fin 2) C ≃ₗ[C] (Fin 3 → C) :=
      { toFun := fun M ↦ ![(M : Matrix (Fin 2) (Fin 2) C) 0 0,
          (M : Matrix (Fin 2) (Fin 2) C) 0 1, (M : Matrix (Fin 2) (Fin 2) C) 1 0]
        invFun := fun v ↦ ⟨!![v 0, v 1; v 2, -v 0], by simp [LieAlgebra.SpecialLinear.mem_sl_iff,
          Matrix.trace]⟩
        map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
        map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
        left_inv := fun _ ↦ by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
        right_inv := fun _ ↦ by ext k; fin_cases k <;> rfl }
    rw [e3.finrank_eq]; simp
  obtain ⟨l, _⟩ := exists_regular_cocharacter_sl2 (C := C)
  exact ⟨hconn, hnsolv, hdim, l, dynamicBigCell_fractionRing_algEquiv SL2 hconn l,
    (finrank_bigCell_eq_finrank_lie SL2 l).trans hdim⟩

end Witness

end PaperLib.AlgebraicGroup
