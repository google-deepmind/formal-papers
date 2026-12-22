/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat

import PaperLib.RepresentationTheory.AlgebraicGroup.BorelOrbit
import PaperLib.RingTheory.RegularLocalRing.CotangentInjectivity
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Translation
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Borel's Covering Theorem for Connected Smooth Algebraic Groups

For a smooth connected affine algebraic group `G = Spec H` over an algebraically closed field `k`,
this module proves two closely related structural results for a subgroup `B` containing the
identity component of the centralizer of a diagonalizable subgroup `T = D(X)` with integral
coordinate ring `k[X]`:

1. **Dominance of conjugation**
   (`AlgebraicGroup.conjugationQuotientAlgHom_injective_of_le_centralizer`):
   if `B` is smooth and contains the identity component of the centralizer of `T`, then the
   coordinate comorphism `H →ₐ[k] H ⊗[k] (H ⧸ B)` of the conjugation map `G × B → G`,
   `(x, b) ↦ x b x⁻¹`, is injective. The proof chooses a regular rational point `t ∈ T(k)` on which
   every nontrivial adjoint weight is non-unit, translates the conjugation map so that `(1, t)`
   becomes `(1, 1)`, shows surjectivity of the induced pullback map on derivations via the adjoint
   weight decomposition, and applies the smooth cotangent injectivity criterion.
2. **Borel covering theorem**
   (`AlgebraicGroup.exists_conjugate_mem_isBorelOverAlgClosed_of_le_centralizer`):
   if `B` is a Borel subgroup containing the identity component of the centralizer of `T`, then
   every rational point `g ∈ G(k)` is conjugate in `G(k)` into `B(k)`. Combining the closed
   projective orbit `G / B` from
   `AlgebraicGroup.exists_closed_projectiveOrbit_of_isBorelOverAlgClosed` with the proper
   incidence projection of `{(y, g) ∈ Y × G | g · y = y}` shows that the union of conjugates of `B`
   is Zariski-closed in `G`; dominance forces it to be all of `G`, and lifting closed points
   extracts a rational conjugating element.

All declarations are proved under standard Lean axioms.

## Main Results

* `AlgebraicGroup.conjugationQuotientAlgHom`
* `AlgebraicGroup.conjugationQuotientAlgHom_injective_of_le_centralizer`
* `AlgebraicGroup.exists_conjugate_mem_isBorelOverAlgClosed_of_le_centralizer`
-/

public section

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGroup

universe u

section ConjugationDominance

/-- The coordinate comorphism `H →ₐ[k] H ⊗[k] (H ⧸ B)` of the conjugation action `G × B → G`,
`(x, b) ↦ x * b * x⁻¹`. -/
noncomputable def conjugationQuotientAlgHom {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H) :
    H →ₐ[k] H ⊗[k] (H ⧸ B.toIdeal) :=
  (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k B.toIdeal)).comp
    (TauCeti.HopfAlgebra.conjugationAlgHom (R := k) (H := H))

/-- Unfolding identity for `conjugationQuotientAlgHom`. -/
theorem conjugationQuotientAlgHom_def {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H) :
    conjugationQuotientAlgHom B =
      (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k B.toIdeal)).comp
        (TauCeti.HopfAlgebra.conjugationAlgHom (R := k) (H := H)) := by
  rfl

/-- Evaluating `conjugationQuotientAlgHom` at a pair of algebra-valued points `(x, b)` computes
the conjugate `x * b * x⁻¹`. -/
@[simp]
theorem productMap_comp_conjugationQuotientAlgHom {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H)
    {A : Type*} [CommRing A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) (b : WithConv ((H ⧸ B.toIdeal) →ₐ[k] A)) :
    (Algebra.TensorProduct.productMap x.ofConv b.ofConv).comp (conjugationQuotientAlgHom B) =
      (x * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b * x⁻¹).ofConv := by
  rw [conjugationQuotientAlgHom_def, ← AlgHom.comp_assoc]
  have hcomp :
      (Algebra.TensorProduct.productMap x.ofConv b.ofConv).comp
          (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k B.toIdeal)) =
        Algebra.TensorProduct.productMap x.ofConv
          (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b).ofConv := by
    apply Algebra.TensorProduct.ext <;> ext a <;>
      simp [BialgHom.mapDomain_apply]
  rw [hcomp, TauCeti.HopfAlgebra.productMap_comp_conjugationAlgHom]

private lemma isDomain_of_isReduced_of_irreducibleSpace {R : Type*} [CommRing R] [IsReduced R]
    [IrreducibleSpace (PrimeSpectrum R)] : IsDomain R := by
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ by
    obtain ⟨p⟩ := ‹IrreducibleSpace (PrimeSpectrum R)›.toNonempty
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ zero_mem _) isUnit_one)⟩⟩
  have hnd : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb⟩
    have hunion :
        (PrimeSpectrum.zeroLocus ({a} : Set R) : Set (PrimeSpectrum R)) ∪
          PrimeSpectrum.zeroLocus ({b} : Set R) = Set.univ := by
      ext p
      simp only [Set.mem_union, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
        SetLike.mem_coe, Set.mem_univ, iff_true]
      exact p.isPrime.mem_or_mem (hab ▸ zero_mem p.asIdeal)
    have hdisj :
        (PrimeSpectrum.zeroLocus ({a} : Set R) : Set (PrimeSpectrum R)) = Set.univ ∨
          PrimeSpectrum.zeroLocus ({b} : Set R) = Set.univ := by
      have hclosed_a : IsClosed (PrimeSpectrum.zeroLocus ({a} : Set R)) :=
        PrimeSpectrum.isClosed_zeroLocus _
      have hclosed_b : IsClosed (PrimeSpectrum.zeroLocus ({b} : Set R)) :=
        PrimeSpectrum.isClosed_zeroLocus _
      have h1 := isPreirreducible_iff_isClosed_union_isClosed.mp
        (PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum R))
        _ _ hclosed_a hclosed_b (by rw [hunion])
      rcases h1 with ha' | hb'
      · exact Or.inl (Set.univ_subset_iff.mp ha')
      · exact Or.inr (Set.univ_subset_iff.mp hb')
    rcases hdisj with ha' | hb'
    · have hnil : a ∈ nilradical R := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        intro P hP
        have hmem : (⟨P, hP⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus ({a} : Set R) := by
          rw [ha']; trivial
        simpa [PrimeSpectrum.mem_zeroLocus] using hmem
      exact ha (IsReduced.eq_zero a hnil)
    · have hnil : b ∈ nilradical R := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        intro P hP
        have hmem : (⟨P, hP⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus ({b} : Set R) := by
          rw [hb']; trivial
        simpa [PrimeSpectrum.mem_zeroLocus] using hmem
      exact hb (IsReduced.eq_zero b hnil)⟩
  exact @NoZeroDivisors.to_isDomain R _ hnt hnd

private lemma moduleFinite_cotangentSpace {k H : Type u} [Field k] [CommRing H]
    [Bialgebra k H] [Algebra.FiniteType k H] :
    Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H) := by
  classical
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (TauCeti.Bialgebra.AugmentationIdeal k H)
  refine Module.Finite.of_fg_top ⟨s.image (TauCeti.Bialgebra.cotangentMap k H), ?_⟩
  refine top_unique fun v _ ↦ ?_
  obtain ⟨x, rfl⟩ := (TauCeti.Bialgebra.AugmentationIdeal k H).toCotangent_surjective v
  rw [← TauCeti.Bialgebra.cotangentMap_augmentation]
  have hx : (x : H) ∈ Submodule.span H (s : Set H) := by
    rw [hs]; exact x.property
  rw [Submodule.mem_span_finset] at hx
  obtain ⟨c, -, hc⟩ := hx
  rw [← hc, map_sum, Finset.coe_image]
  refine sum_mem fun y hy ↦ ?_
  have hy_aug : y ∈ TauCeti.Bialgebra.AugmentationIdeal k H := by
    rw [← hs]; exact Submodule.subset_span hy
  have hy_counit : Coalgebra.counit (R := k) y = 0 := hy_aug
  rw [smul_eq_mul, TauCeti.Bialgebra.cotangentMap_mul, hy_counit, zero_smul, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)

private lemma exists_regular_torus_point {k : Type u} [Field k] [IsAlgClosed k]
    {H X : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommGroup X] [IsDomain (MonoidAlgebra k X)]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π) :
    have : Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H) := moduleFinite_cotangentSpace
    ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      ∀ α ∈ Derivation.nontrivialAdjointWeights π,
        t.ofConv (MonoidAlgebra.single α (1 : k)) ≠ 1 := by
  classical
  have : Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H) := moduleFinite_cotangentSpace
  have : Algebra.FiniteType k (MonoidAlgebra k X) :=
    Algebra.FiniteType.of_surjective π.toAlgHom hπ
  let S : Finset X := (Derivation.finite_nontrivialAdjointWeights π).toFinset
  let P : MonoidAlgebra k X := ∏ α ∈ S, (MonoidAlgebra.single α (1 : k) - 1)
  have hP : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro α hα
    have hα_mem : α ∈ Derivation.nontrivialAdjointWeights π :=
      (Set.Finite.mem_toFinset _).mp hα
    have hα_ne : α ≠ 1 := (Derivation.mem_nontrivialAdjointWeights.mp hα_mem).1
    intro h0
    have h1 : MonoidAlgebra.single α (1 : k) = 1 := sub_eq_zero.mp h0
    rw [MonoidAlgebra.one_def] at h1
    have hcoeff : MonoidAlgebra.coeff (MonoidAlgebra.single α (1 : k)) α =
        MonoidAlgebra.coeff (MonoidAlgebra.single (1 : X) (1 : k)) α :=
      congrArg (fun f ↦ MonoidAlgebra.coeff f α) h1
    simp [MonoidAlgebra.coeff_single, hα_ne.symm] at hcoeff
  obtain ⟨t₀, ht₀⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hP
  refine ⟨WithConv.toConv t₀, fun α hα h1 ↦ ht₀ ?_⟩
  have hαS : α ∈ S := (Set.Finite.mem_toFinset _).mpr hα
  rw [show t₀ P = ∏ β ∈ S, (t₀ (MonoidAlgebra.single β (1 : k)) - 1) by
    simp [P, map_prod]]
  exact Finset.prod_eq_zero hαS (by simp [h1])

private lemma toConv_comp_rightTranslationAlgAut {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    {A : Type*} [CommRing A] [Algebra k A]
    (f : WithConv (H →ₐ[k] A)) (g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (f.ofConv.comp (TauCeti.HopfAlgebra.rightTranslationAlgAut g).toAlgHom) =
      f * AlgHom.mapValue (Algebra.ofId k A) g := by
  rw [TauCeti.HopfAlgebra.rightTranslationAlgAut_toAlgHom]
  apply WithConv.ofConv_injective
  ext x
  change f.ofConv (TauCeti.HopfAlgebra.rightTranslationAlgHom g x) =
    (f * AlgHom.mapValue (Algebra.ofId k A) g).ofConv x
  rw [TauCeti.HopfAlgebra.rightTranslationAlgHom_apply, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | add y z hy hz => simp [hy, hz]
  | tmul y z =>
    simp [Algebra.smul_def, AlgHom.mapValue_apply, mul_comm]

private noncomputable def translatedConjAlgHom {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H)
    (tG : WithConv (H →ₐ[k] k)) (tB : WithConv ((H ⧸ B.toIdeal) →ₐ[k] k)) :
    H →ₐ[k] H ⊗[k] (H ⧸ B.toIdeal) :=
  (Algebra.TensorProduct.map (AlgHom.id k H)
      (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom).comp
    ((conjugationQuotientAlgHom B).comp
      (TauCeti.HopfAlgebra.rightTranslationAlgAut tG⁻¹).toAlgHom)

private lemma productMap_comp_translatedConjAlgHom {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H)
    (tG : WithConv (H →ₐ[k] k)) (tB : WithConv ((H ⧸ B.toIdeal) →ₐ[k] k))
    (ht : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) tB = tG)
    {A : Type*} [CommRing A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) (b : WithConv ((H ⧸ B.toIdeal) →ₐ[k] A)) :
    (Algebra.TensorProduct.productMap x.ofConv b.ofConv).comp
        (translatedConjAlgHom B tG tB) =
      (x * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b *
        AlgHom.mapValue (Algebra.ofId k A) tG * x⁻¹ *
        (AlgHom.mapValue (Algebra.ofId k A) tG)⁻¹).ofConv := by
  let tGA := AlgHom.mapValue (Algebra.ofId k A) tG
  let tBA := AlgHom.mapValue (Algebra.ofId k A) tB
  have h1 :
      (Algebra.TensorProduct.productMap x.ofConv b.ofConv).comp
          (Algebra.TensorProduct.map (AlgHom.id k H)
            (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom) =
        Algebra.TensorProduct.productMap x.ofConv (b * tBA).ofConv := by
    apply Algebra.TensorProduct.ext <;> ext a
    · simp
    · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      have hb := congrArg (fun u ↦ u.ofConv a) (toConv_comp_rightTranslationAlgAut b tB)
      simpa [tBA] using hb
  have hmap_tB :
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) tBA = tGA := by
    apply WithConv.ofConv_injective
    ext a
    simp only [tBA, tGA, BialgHom.mapDomain_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
    have hta := congrArg (fun u ↦ u.ofConv a) ht
    simpa [BialgHom.mapDomain_apply] using congrArg (algebraMap k A) hta
  rw [translatedConjAlgHom, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h1,
    productMap_comp_conjugationQuotientAlgHom]
  have hmul :
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) (b * tBA) =
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b * tGA := by
    rw [map_mul, hmap_tB]
  rw [hmul]
  have h2 := congrArg WithConv.ofConv (toConv_comp_rightTranslationAlgAut
    (x * (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b * tGA) * x⁻¹) tG⁻¹)
  simpa only [map_inv, tGA, mul_assoc] using h2

private lemma counit_comp_translatedConjAlgHom {k : Type u} [CommRing k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (B : TauCeti.HopfIdeal k H)
    (tG : WithConv (H →ₐ[k] k)) (tB : WithConv ((H ⧸ B.toIdeal) →ₐ[k] k))
    (ht : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) tB = tG) :
    (Bialgebra.counitAlgHom k (H ⊗[k] (H ⧸ B.toIdeal))).comp
        (translatedConjAlgHom B tG tB) =
      Bialgebra.counitAlgHom k H := by
  have hcounit :
      Bialgebra.counitAlgHom k (H ⊗[k] (H ⧸ B.toIdeal)) =
        Algebra.TensorProduct.productMap
          (1 : WithConv (H →ₐ[k] k)).ofConv
          (1 : WithConv ((H ⧸ B.toIdeal) →ₐ[k] k)).ofConv := by
    apply Algebra.TensorProduct.ext <;> ext a <;>
      simp [AlgHom.convOne_apply]
  rw [hcounit, productMap_comp_translatedConjAlgHom B tG tB ht]
  simp only [map_one, one_mul, inv_one, mul_one, mul_inv_cancel]
  ext a
  exact AlgHom.convOne_apply a

private noncomputable def pullCounitDerivation {k : Type u} [CommRing k]
    {A C : Type u} [CommRing A] [Bialgebra k A] [CommRing C] [Bialgebra k C]
    (φ : A →ₐ[k] C)
    (hφ : (Bialgebra.counitAlgHom k C).comp φ = Bialgebra.counitAlgHom k A) :
    Derivation k C (TauCeti.Bialgebra.CounitAlgebra k C k) →ₗ[k]
      Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k) :=
  let eA := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k
  let eC := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k C k
  let f : Derivation k C (TauCeti.Bialgebra.CounitAlgebra k C k) →
      Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k) := fun d ↦
    Derivation.mk'
      (eA.symm.toLinearEquiv.toLinearMap ∘ₗ eC.toLinearEquiv.toLinearMap ∘ₗ
        d.toLinearMap ∘ₗ φ.toLinearMap)
      (fun a b ↦ by
        apply eA.injective
        change eA (eA.symm (eC (d (φ (a * b))))) =
          eA (a • eA.symm (eC (d (φ b))) + b • eA.symm (eC (d (φ a))))
        rw [map_mul, Derivation.leibniz, map_add, AlgEquiv.apply_symm_apply, map_add]
        have hA1 := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul (R := k) (A := A) (B := k)
          a (eA.symm (eC (d (φ b))))
        have hA2 := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul (R := k) (A := A) (B := k)
          b (eA.symm (eC (d (φ a))))
        have hC1 := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul (R := k) (A := C) (B := k)
          (φ a) (d (φ b))
        have hC2 := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul (R := k) (A := C) (B := k)
          (φ b) (d (φ a))
        have ha : Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) a :=
          AlgHom.congr_fun hφ a
        have hb : Coalgebra.counit (R := k) (φ b) = Coalgebra.counit (R := k) b :=
          AlgHom.congr_fun hφ b
        change eC (φ a • d (φ b)) + eC (φ b • d (φ a)) =
          eA (a • eA.symm (eC (d (φ b)))) + eA (b • eA.symm (eC (d (φ a))))
        rw [hC1, hC2, hA1, hA2, ha, hb, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])
  { toFun := f
    map_add' := fun d₁ d₂ ↦ by
      ext a
      apply eA.injective
      change eA (eA.symm (eC ((d₁ + d₂) (φ a)))) =
        eA (eA.symm (eC (d₁ (φ a))) + eA.symm (eC (d₂ (φ a))))
      rw [add_apply, map_add, map_add]
    map_smul' := fun r d ↦ by
      ext a
      apply eA.injective
      change eA (eA.symm (eC ((r • d) (φ a)))) = eA ((r • f d) a)
      rw [AlgEquiv.apply_symm_apply, smul_apply, smul_apply, map_smul, map_smul]
      change r • eC (d (φ a)) = r • eA (eA.symm (eC (d (φ a))))
      rw [AlgEquiv.apply_symm_apply] }

private lemma pullCounitDerivation_apply {k : Type u} [CommRing k]
    {A C : Type u} [CommRing A] [Bialgebra k A] [CommRing C] [Bialgebra k C]
    (φ : A →ₐ[k] C)
    (hφ : (Bialgebra.counitAlgHom k C).comp φ = Bialgebra.counitAlgHom k A)
    (d : Derivation k C (TauCeti.Bialgebra.CounitAlgebra k C k)) (a : A) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k (pullCounitDerivation φ hφ d a) =
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k C k (d (φ a)) := by
  change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k)
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k A k).symm
        (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k C k (d (φ a)))) = _
  rw [AlgEquiv.apply_symm_apply]

private lemma adDerivation_cotangentLinearEquiv_of_mem_adjointWeightSpace
    {k : Type u} [Field k] {H X : Type u} [CommRing H] [HopfAlgebra k H]
    [Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H)]
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X)
    (t : WithConv (MonoidAlgebra k X →ₐ[k] k))
    {α : X} {v : Module.Dual k (TauCeti.Bialgebra.CotangentSpace k H)}
    (hv : v ∈ Derivation.adjointWeightSpace π α) :
    Derivation.adDerivation k
        (Derivation.pointInCounitAlgebra k (BialgHom.mapDomain π t))
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) v) =
      t.ofConv (MonoidAlgebra.single α (1 : k)) •
        Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) v := by
  have h1 :
      Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) v =
        Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := k) (1 ⊗ₜ[k] v) := by
    ext a
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
    rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply,
      Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
    simp
  rw [h1, ← Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k k)
      (BialgHom.mapDomain π t)]
  have hmap : (BialgHom.mapDomain π t).ofConv = t.ofConv.comp (π : H →ₐ[k] MonoidAlgebra k X) := by
    ext a; simp [BialgHom.mapDomain_apply]
  rw [hmap, Derivation.endOfPoint_tmul_of_mem_adjointWeightSpace π t.ofConv 1 hv, one_mul]
  ext a
  apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
  rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, smul_apply,
    map_smul, Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
  simp

/-- **Dominance of conjugation**: for a smooth connected affine algebraic group `G = Spec H` over
an algebraically closed field `k` and a smooth closed subgroup `B` containing the identity
component of the centralizer of a diagonalizable subgroup `D(X)` whose coordinate ring `k[X]` is
an integral domain, the conjugation comorphism `H →ₐ[k] H ⊗[k] (H ⧸ B)` is injective. -/
theorem conjugationQuotientAlgHom_injective_of_le_centralizer
    {k : Type u} [Field k] [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    {X : Type u} [CommGroup X] [IsDomain (MonoidAlgebra k X)]
    (π : H.obj.X →ₐc[k] MonoidAlgebra k X)
    (hπ : Function.Surjective π)
    (B : TauCeti.HopfIdeal k H.obj)
    (hBsmooth :
      TauCeti.smoothCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H B).obj)
    (hBC : B ≤ (BialgHom.centralizerHopfIdeal π).identityComponent) :
    Function.Injective (conjugationQuotientAlgHom (k := k) (H := H.obj.X) B) := by
  have : Algebra.Smooth k H.obj.X := (TauCeti.smoothCommHopfAlgProperty_iff H.obj).mp hsmooth
  have : Algebra.Smooth k (H.obj.X ⧸ B.toIdeal) :=
    (TauCeti.smoothCommHopfAlgProperty_iff
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient H B).obj).mp hBsmooth
  have : Algebra.Smooth k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) :=
    (TauCeti.smoothCommHopfAlgProperty_iff
      (CommHopfAlgCat.of k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)))).mp
      (TauCeti.smoothCommHopfAlgProperty.tensorProduct H.obj
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient H B).obj hsmooth hBsmooth)
  have : IsReduced H.obj.X := TauCeti.isReduced_of_smooth k H.obj.X
  have : IrreducibleSpace (PrimeSpectrum H.obj.X) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k H.obj
  have : IsDomain H.obj.X := isDomain_of_isReduced_of_irreducibleSpace
  have : Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H.obj.X) :=
    moduleFinite_cotangentSpace
  obtain ⟨t, ht_reg⟩ := exists_regular_torus_point π hπ
  let tG : WithConv (H.obj.X →ₐ[k] k) := BialgHom.mapDomain π t
  have hC0_le_K :
      (BialgHom.centralizerHopfIdeal π).identityComponent ≤
        TauCeti.HopfIdeal.kerOfSurjective π hπ := by
    have hK_conn : ConnectedSpace
        (PrimeSpectrum (TauCeti.FiniteTypeCommHopfAlgCat.quotient H
          (TauCeti.HopfIdeal.kerOfSurjective π hπ)).obj) := by
      let iso := CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso
        (CommHopfAlgCat.ofHom (R := k) (X := H.obj)
          (Y := CommHopfAlgCat.of k (MonoidAlgebra k X)) π) hπ
      have : IsDomain (H.obj.X ⧸ (TauCeti.HopfIdeal.kerOfSurjective π hπ).toIdeal) :=
        Function.Injective.isDomain iso.hom.hom.toAlgHom.toRingHom
          (ConcreteCategory.bijective_of_isIso iso.hom).1
      infer_instance
    have hK_gconn :
        TauCeti.geometricallyConnectedCommHopfAlgProperty k
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient H
            (TauCeti.HopfIdeal.kerOfSurjective π hπ)).obj :=
      (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr hK_conn
    exact TauCeti.HopfIdeal.identityComponent_le_of_le (H := H)
      (BialgHom.centralizerHopfIdeal_le_kerOfSurjective π hπ) hK_gconn
  have htG_mem : ∀ x ∈ B, tG.ofConv x = 0 := by
    intro x hx
    have hxK : x ∈ TauCeti.HopfIdeal.kerOfSurjective π hπ := hC0_le_K (hBC hx)
    have hπx : π x = 0 := (TauCeti.HopfIdeal.mem_kerOfSurjective π hπ).mp hxK
    rw [show tG.ofConv x = t.ofConv (π x) by simp [tG, BialgHom.mapDomain_apply], hπx, map_zero]
  let tB : WithConv ((H.obj.X ⧸ B.toIdeal) →ₐ[k] k) :=
    TauCeti.CommHopfAlgCat.liftQuotientPoint H.obj B (CommAlgCat.of k k) tG htG_mem
  have ht_eq : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) tB = tG := by
    apply WithConv.ofConv_injective
    ext a
    have hlift := TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint
      H.obj B (CommAlgCat.of k k) tG htG_mem
    have ha := congrArg (fun u : WithConv (H.obj.X →ₐ[k] k) ↦ u.ofConv a) hlift
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at ha
    simpa [BialgHom.mapDomain_apply, tB] using ha
  let ν := translatedConjAlgHom B tG tB
  have hν_counit :
      (Bialgebra.counitAlgHom k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal))).comp ν =
        Bialgebra.counitAlgHom k H.obj.X :=
    counit_comp_translatedConjAlgHom B tG tB ht_eq
  have hν_inj : Function.Injective ν := by
    let p := Bialgebra.counitAlgHom k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal))
    let eH := (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k).toLinearEquiv
    let eHB := (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k
      (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) k).toLinearEquiv
    refine PaperLib.RingTheory.RegularLocalRing.injective_of_surjective_derivation_of_smooth
      (M_A := TauCeti.Bialgebra.CounitAlgebra k H.obj.X k)
      (M_C := TauCeti.Bialgebra.CounitAlgebra k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) k)
      ν p eH eHB
      (fun a m ↦ by
        have hpa : p (ν a) = Coalgebra.counit (R := k) a := AlgHom.congr_fun hν_counit a
        rw [hpa]
        simpa [eH] using
          TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul (R := k) (A := H.obj.X) (B := k) a m)
      (fun c m ↦ by
        simpa [eHB, p] using
          TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul
            (R := k) (A := H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) (B := k) c m)
      ?_
    let pullDeriv := pullCounitDerivation ν hν_counit
    have hrange_top : LinearMap.range pullDeriv = ⊤ := by
      -- (1) B-directions lie in the range of pullDeriv.
      have hB_le : (B.lieSubalgebra (B := k)).toSubmodule ≤ LinearMap.range pullDeriv := by
        intro d hd
        let dB := (TauCeti.HopfIdeal.quotientLieEquiv (B := k) B).symm ⟨d, hd⟩
        let projB : H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal) →ₐ[k] (H.obj.X ⧸ B.toIdeal) :=
          (Algebra.TensorProduct.lid k (H.obj.X ⧸ B.toIdeal)).toAlgHom.comp
            (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H.obj.X)
              (AlgHom.id k (H.obj.X ⧸ B.toIdeal)))
        have hprojB_counit : (Bialgebra.counitAlgHom k (H.obj.X ⧸ B.toIdeal)).comp projB = p := by
          apply Algebra.TensorProduct.ext <;> ext a <;> simp [projB, p]
        refine ⟨pullCounitDerivation projB hprojB_counit dB, ?_⟩
        let CB := TauCeti.Bialgebra.CounitAlgebra k (H.obj.X ⧸ B.toIdeal) k
        let bε := (TauCeti.derivationMulEquivTangentKer k (H.obj.X ⧸ B.toIdeal) k
          (Multiplicative.ofAdd dB)).val
        let pε : H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal) →ₐ[k] DualNumber CB :=
          Algebra.TensorProduct.productMap
            (1 : WithConv (H.obj.X →ₐ[k] DualNumber CB)).ofConv bε.ofConv
        have hpε_eq : pε = bε.ofConv.comp projB := by
          apply Algebra.TensorProduct.ext'
          intro a b
          simp only [pε, projB, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.convOne_apply]
          change algebraMap k (DualNumber CB) (Coalgebra.counit a) * bε.ofConv b =
            bε.ofConv (Algebra.TensorProduct.lid k (H.obj.X ⧸ B.toIdeal)
              (Coalgebra.counit a ⊗ₜ[k] b))
          rw [Algebra.TensorProduct.lid_tmul, map_smul, Algebra.smul_def]
        have hpε_comp := productMap_comp_translatedConjAlgHom B tG tB ht_eq
          (1 : WithConv (H.obj.X →ₐ[k] DualNumber CB)) bε
        simp only [one_mul, inv_one, mul_one, mul_inv_cancel_right] at hpε_comp
        ext a
        apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k).injective
        rw [pullCounitDerivation_apply, pullCounitDerivation_apply]
        have h1 : (pε (ν a)).snd =
            ((BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) bε).ofConv a).snd :=
          congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hpε_comp a)
        rw [hpε_eq, AlgHom.comp_apply] at h1
        have h2 : (bε.ofConv (projB (ν a))).snd = dB (projB (ν a)) :=
          TauCeti.derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd dB) (projB (ν a))
        have h3 :
            ((BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) bε).ofConv a).snd =
              dB (Ideal.Quotient.mk B.toIdeal a) := by
          rw [show (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) bε).ofConv a =
              bε.ofConv (Ideal.Quotient.mk B.toIdeal a) by simp [BialgHom.mapDomain_apply]]
          exact TauCeti.derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd dB)
            (Ideal.Quotient.mk B.toIdeal a)
        rw [h2, h3] at h1
        have h4 : (TauCeti.HopfIdeal.quotientLieEquiv (B := k) B dB :
            Derivation k H.obj.X (TauCeti.Bialgebra.CounitAlgebra k H.obj.X k)) = d := by
          simp [dB]
        rw [h1, ← h4, TauCeti.HopfIdeal.quotientLieEquiv_apply_coe,
          TauCeti.HopfIdeal.quotientLieHom_apply, TauCeti.algEquivSelf_derivationComp_apply]
        rfl
      -- (2) G-directions: dG - Ad(tG)(dG) lies in the range of pullDeriv.
      have hG_mem : ∀ dG : Derivation k H.obj.X (TauCeti.Bialgebra.CounitAlgebra k H.obj.X k),
          dG - Derivation.adDerivation k (Derivation.pointInCounitAlgebra k tG) dG ∈
            LinearMap.range pullDeriv := by
        intro dG
        let projG : H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal) →ₐ[k] H.obj.X :=
          (Algebra.TensorProduct.rid k k H.obj.X).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id k H.obj.X)
              (Bialgebra.counitAlgHom k (H.obj.X ⧸ B.toIdeal)))
        have hprojG_counit : (Bialgebra.counitAlgHom k H.obj.X).comp projG = p := by
          apply Algebra.TensorProduct.ext <;> ext a <;> simp [projG, p]
        refine ⟨pullCounitDerivation projG hprojG_counit dG, ?_⟩
        let CH := TauCeti.Bialgebra.CounitAlgebra k H.obj.X k
        let xε := (TauCeti.derivationMulEquivTangentKer k H.obj.X k (Multiplicative.ofAdd dG))
        let xv : WithConv (H.obj.X →ₐ[k] DualNumber CH) := xε.val
        let pε : H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal) →ₐ[k] DualNumber CH :=
          Algebra.TensorProduct.productMap xv.ofConv
            (1 : WithConv ((H.obj.X ⧸ B.toIdeal) →ₐ[k] DualNumber CH)).ofConv
        have hpε_eq : pε = xv.ofConv.comp projG := by
          apply Algebra.TensorProduct.ext'
          intro a b
          simp only [pε, projG, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.convOne_apply]
          change xv.ofConv a * algebraMap k (DualNumber CH) (Coalgebra.counit b) =
            xv.ofConv (Algebra.TensorProduct.rid k k H.obj.X (a ⊗ₜ[k] Coalgebra.counit b))
          rw [Algebra.TensorProduct.rid_tmul, map_smul, Algebra.smul_def, mul_comm]
        have hpε_comp := productMap_comp_translatedConjAlgHom B tG tB ht_eq
          xv (1 : WithConv ((H.obj.X ⧸ B.toIdeal) →ₐ[k] DualNumber CH))
        simp only [map_one, mul_one] at hpε_comp
        let tCH : WithConv (H.obj.X →ₐ[k] CH) := Derivation.pointInCounitAlgebra k tG
        have ht_inl :
            AlgHom.mapValue (Algebra.ofId k (DualNumber CH)) tG =
              AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k CH CH) tCH := by
          apply WithConv.ofConv_injective
          ext a
          · simp only [AlgHom.mapValue_apply, AlgHom.comp_apply, Algebra.ofId_apply,
              TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.fst_inl, tCH]
            rw [Derivation.pointInCounitAlgebra_apply,
              show algebraMap k (DualNumber CH) (tG.ofConv a) =
                TrivSqZeroExt.inl (algebraMap k CH (tG.ofConv a)) from rfl,
              TrivSqZeroExt.fst_inl, TauCeti.Bialgebra.CounitAlgebra.algebraMap_base]
            rfl
          · simp only [AlgHom.mapValue_apply, AlgHom.comp_apply, Algebra.ofId_apply,
              TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl]
            rw [show algebraMap k (DualNumber CH) (tG.ofConv a) =
                TrivSqZeroExt.inl (algebraMap k CH (tG.ofConv a)) from rfl,
              TrivSqZeroExt.snd_inl]
        let tε := AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k CH CH) tCH
        have hy_mem : tε * xv⁻¹ * tε⁻¹ ∈ TauCeti.tangentKer k H.obj.X k := by
          rw [TauCeti.tangentKer_def, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv]
          have hx1 : TauCeti.dualNumberReduction k H.obj.X k xv = 1 := by
            have hxmem : xv ∈ TauCeti.tangentKer k H.obj.X k := xε.property
            rw [TauCeti.tangentKer_def, MonoidHom.mem_ker] at hxmem
            exact hxmem
          rw [hx1, inv_one, mul_one, mul_inv_cancel]
        let yε : TauCeti.tangentKer k H.obj.X k := ⟨tε * xv⁻¹ * tε⁻¹, hy_mem⟩
        have hyε_eq :
            ((TauCeti.derivationMulEquivTangentKer k H.obj.X k).symm yε).toAdd =
              -Derivation.adDerivation k tCH dG := by
          ext a
          rw [TauCeti.derivationMulEquivTangentKer_symm_apply]
          change ((tε * xv⁻¹ * tε⁻¹).ofConv a).snd = -(Derivation.adDerivation k tCH dG a)
          rw [show xv⁻¹ =
              (TauCeti.derivationMulEquivTangentKer k H.obj.X k (Multiplicative.ofAdd (-dG))).val
              from Derivation.derivationMulEquivTangentKer_val_inv dG]
          rw [Derivation.snd_conjugate_tangentPoint (-dG) tCH a]
          simp
        have hprod_eq :
            xv * tε * xv⁻¹ * tε⁻¹ =
              (TauCeti.derivationMulEquivTangentKer k H.obj.X k
                (Multiplicative.ofAdd (dG - Derivation.adDerivation k tCH dG))).val := by
          have hsub :
              dG - Derivation.adDerivation k tCH dG =
                dG + ((TauCeti.derivationMulEquivTangentKer k H.obj.X k).symm yε).toAdd := by
            rw [hyε_eq, sub_eq_add_neg]
          rw [hsub, ofAdd_add, map_mul]
          have hy_apply :
              TauCeti.derivationMulEquivTangentKer k H.obj.X k
                  (Multiplicative.ofAdd
                    ((TauCeti.derivationMulEquivTangentKer k H.obj.X k).symm yε).toAdd) = yε :=
            (TauCeti.derivationMulEquivTangentKer k H.obj.X k).apply_symm_apply yε
          rw [hy_apply]
          change xv * tε * xv⁻¹ * tε⁻¹ = xv * (tε * xv⁻¹ * tε⁻¹)
          simp [mul_assoc]
        ext a
        apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k).injective
        rw [pullCounitDerivation_apply, pullCounitDerivation_apply]
        have h1 : (pε (ν a)).snd =
            ((xv * AlgHom.mapValue (Algebra.ofId k (DualNumber CH)) tG *
              xv⁻¹ * (AlgHom.mapValue (Algebra.ofId k (DualNumber CH)) tG)⁻¹).ofConv a).snd :=
          congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hpε_comp a)
        rw [hpε_eq, AlgHom.comp_apply, ht_inl] at h1
        change (xv.ofConv (projG (ν a))).snd = ((xv * tε * xv⁻¹ * tε⁻¹).ofConv a).snd at h1
        rw [hprod_eq, TauCeti.derivationMulEquivTangentKer_apply_snd,
          TauCeti.derivationMulEquivTangentKer_apply_snd] at h1
        exact congrArg (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k) h1
      -- (3) Combine trivial weight space (via B ≤ centralizer identity component) and
      -- nontrivial weight spaces.
      have h1_le :
          (Derivation.adjointWeightSpace π 1).map
              (Derivation.cotangentLinearEquiv (R := k) (A := H.obj.X) (B := k)).toLinearMap ≤
            LinearMap.range pullDeriv := by
        rw [← BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule π,
          ← TauCeti.HopfIdeal.lieSubalgebra_identityComponent (H := H)
            (BialgHom.centralizerHopfIdeal π)]
        refine le_trans ?_ hB_le
        intro d hd
        rw [LieSubalgebra.mem_toSubmodule, TauCeti.HopfIdeal.mem_lieSubalgebra_iff] at hd ⊢
        exact fun x hx ↦ hd x (hBC hx)
      have hα_le :
          ∀ α ∈ Derivation.nontrivialAdjointWeights π,
            (Derivation.adjointWeightSpace π α).map
                (Derivation.cotangentLinearEquiv (R := k) (A := H.obj.X) (B := k)).toLinearMap ≤
              LinearMap.range pullDeriv := by
        intro α hα
        rintro _ ⟨v, hv, rfl⟩
        let dG := Derivation.cotangentLinearEquiv (R := k) (A := H.obj.X) (B := k) v
        have hmem := hG_mem dG
        rw [adDerivation_cotangentLinearEquiv_of_mem_adjointWeightSpace π t hv] at hmem
        let c : k := 1 - t.ofConv (MonoidAlgebra.single α (1 : k))
        have hsub : c • dG = dG - t.ofConv (MonoidAlgebra.single α (1 : k)) • dG := by
          ext a
          apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k).injective
          rw [smul_apply, sub_apply, smul_apply, map_smul, map_sub, map_smul,
            smul_eq_mul, smul_eq_mul]
          dsimp only [c]
          ring
        rw [← hsub] at hmem
        have hne : c ≠ 0 := sub_ne_zero.mpr (ht_reg α hα).symm
        have hres := Submodule.smul_mem (LinearMap.range pullDeriv) c⁻¹ hmem
        have hcancel : c⁻¹ • (c • dG) = dG := by
          ext a
          apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k).injective
          rw [smul_apply, smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        change dG ∈ LinearMap.range pullDeriv
        exact hcancel ▸ hres
      refine top_unique ?_
      rw [← LinearEquiv.range
        (Derivation.cotangentLinearEquiv (R := k) (A := H.obj.X) (B := k)),
        ← Submodule.map_top, ← Derivation.sup_iSup_adjointWeightSpace_eq_top π,
        Submodule.map_sup, Submodule.map_iSup]
      refine sup_le h1_le (iSup_le fun α ↦ ?_)
      rw [Submodule.map_iSup]
      exact iSup_le fun hα ↦ hα_le α hα
    intro d
    have hd : d ∈ LinearMap.range pullDeriv := by rw [hrange_top]; trivial
    obtain ⟨d', hd'⟩ := hd
    refine ⟨d', fun a ↦ ?_⟩
    have ha := congrArg (fun u : Derivation k H.obj.X
      (TauCeti.Bialgebra.CounitAlgebra k H.obj.X k) ↦
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf k H.obj.X k (u a)) hd'
    rw [pullCounitDerivation_apply] at ha
    exact ha
  intro a₁ a₂ ha
  have h1 :
      (Algebra.TensorProduct.map (AlgHom.id k H.obj.X)
        (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom)
        (conjugationQuotientAlgHom B a₁) =
      (Algebra.TensorProduct.map (AlgHom.id k H.obj.X)
        (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom)
        (conjugationQuotientAlgHom B a₂) :=
    congrArg _ ha
  let eG := TauCeti.HopfAlgebra.rightTranslationAlgAut tG⁻¹
  have h2 : ν (eG.symm a₁) = ν (eG.symm a₂) := by
    change (Algebra.TensorProduct.map (AlgHom.id k H.obj.X)
        (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom)
        (conjugationQuotientAlgHom B (eG (eG.symm a₁))) =
      (Algebra.TensorProduct.map (AlgHom.id k H.obj.X)
        (TauCeti.HopfAlgebra.rightTranslationAlgAut tB).toAlgHom)
        (conjugationQuotientAlgHom B (eG (eG.symm a₂)))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact h1
  exact eG.symm.injective (hν_inj h2)

end ConjugationDominance

section BorelCovering

private lemma specMap_algHom_closedPoint {k H : Type u} [Field k] [CommRing H] [Algebra k H]
    (f : H →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) =
      AlgHom.kernelPoint f := by
  apply PrimeSpectrum.ext
  change (IsLocalRing.maximalIdeal k).comap f.toRingHom = (AlgHom.kernelPoint f).asIdeal
  rw [AlgHom.kernelPoint_asIdeal, IsLocalRing.maximalIdeal_eq_bot]
  rfl

private noncomputable def dualBaseChangeEquiv {k H N : Type u} [Field k] [CommRing H]
    [Algebra k H] [AddCommGroup N] [Module k N] [Module.Finite k N] :
    (H ⊗[k] Module.Dual k N) ≃ₗ[H] Module.Dual H (H ⊗[k] N) :=
  let b := Module.finBasis k N
  (b.dualBasis.baseChange H).equiv (b.baseChange H).dualBasis (Equiv.refl _)

private lemma dualBaseChangeEquiv_tmul_tmul {k H N : Type u} [Field k] [CommRing H]
    [Algebra k H] [AddCommGroup N] [Module k N] [Module.Finite k N]
    (h h' : H) (φ : Module.Dual k N) (v : N) :
    dualBaseChangeEquiv (k := k) (H := H) (N := N) (h ⊗ₜ[k] φ) (h' ⊗ₜ[k] v) =
      h * h' * algebraMap k H (φ v) := by
  let b := Module.finBasis k N
  have hbasis : ∀ (i j : Fin (Module.finrank k N)),
      dualBaseChangeEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] b.dualBasis i) (1 ⊗ₜ[k] b j) =
        algebraMap k H (b.dualBasis i (b j)) := by
    intro i j
    have h1 : dualBaseChangeEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] b.dualBasis i) =
        (b.baseChange H).dualBasis i := by
      rw [← Module.Basis.baseChange_apply (S := H) b.dualBasis i]
      simp only [dualBaseChangeEquiv, b, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [h1, ← Module.Basis.baseChange_apply (S := H) b j,
      Module.Basis.dualBasis_apply_self, Module.Basis.dualBasis_apply_self]
    by_cases hij : i = j <;> simp [hij]
  rw [show h ⊗ₜ[k] φ = h • (1 ⊗ₜ[k] φ) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    show h' ⊗ₜ[k] v = h' • (1 ⊗ₜ[k] v) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_comm h' h]
  congr 1
  rw [← b.dualBasis.sum_repr φ, ← b.sum_repr v]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← algebraMap_smul H ((b.dualBasis.repr φ) j), ← algebraMap_smul H ((b.repr v) i),
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hbasis j i]

private noncomputable def dualActionEquiv {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [Module.Finite k N] :
    (H ⊗[k] Module.Dual k N) ≃ₗ[H] (H ⊗[k] Module.Dual k N) :=
  (dualBaseChangeEquiv (k := k) (H := H) (N := N)).trans
    ((TauCeti.Comodule.pointsAction (R := k) (H := H) (A := H) N
      (WithConv.toConv (AlgHom.id k H))).dualMap.trans
      (dualBaseChangeEquiv (k := k) (H := H) (N := N)).symm)

private noncomputable def evalDual {k H N : Type u} [Field k] [CommRing H] [Algebra k H]
    [AddCommGroup N] [Module k N] (g : H →ₐ[k] k) :
    H ⊗[k] Module.Dual k N →ₗ[k] Module.Dual k N :=
  (TensorProduct.lid k (Module.Dual k N)).toLinearMap ∘ₗ
    g.toLinearMap.rTensor (Module.Dual k N)

private lemma evalDual_tmul {k H N : Type u} [Field k] [CommRing H] [Algebra k H]
    [AddCommGroup N] [Module k N] (g : H →ₐ[k] k) (h : H) (φ : Module.Dual k N) :
    evalDual g (h ⊗ₜ[k] φ) = g h • φ := by
  simp [evalDual]

private lemma evalDual_dualActionEquiv_one_tmul {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [Module.Finite k N]
    (g : WithConv (H →ₐ[k] k)) (φ : Module.Dual k N) :
    evalDual g.ofConv (dualActionEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] φ)) =
      (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap φ := by
  ext v
  have hleft : ∀ w : H ⊗[k] Module.Dual k N,
      evalDual g.ofConv w v =
        g.ofConv (dualBaseChangeEquiv (k := k) (H := H) (N := N) w (1 ⊗ₜ[k] v)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul h ψ =>
      rw [evalDual_tmul, LinearMap.smul_apply, smul_eq_mul, dualBaseChangeEquiv_tmul_tmul,
        mul_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hleft]
  have heq :
      dualBaseChangeEquiv (k := k) (H := H) (N := N)
          (dualActionEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] φ)) (1 ⊗ₜ[k] v) =
        dualBaseChangeEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] φ)
          (TauCeti.Comodule.endOfPoint N (AlgHom.id k H) (1 ⊗ₜ[k] v)) := by
    simp only [dualActionEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change (dualBaseChangeEquiv (1 ⊗ₜ[k] φ))
      ((TauCeti.Comodule.pointsAction N (WithConv.toConv (AlgHom.id k H))) (1 ⊗ₜ[k] v)) = _
    rw [show ((TauCeti.Comodule.pointsAction N (WithConv.toConv (AlgHom.id k H))) (1 ⊗ₜ[k] v)) =
        TauCeti.Comodule.endOfPoint N (AlgHom.id k H) (1 ⊗ₜ[k] v) by
      exact LinearMap.congr_fun
        (TauCeti.Comodule.pointsAction_toLinearMap N (WithConv.toConv (AlgHom.id k H))) _]
  rw [heq]
  have hright : ∀ z : H ⊗[k] N,
      g.ofConv (dualBaseChangeEquiv (k := k) (H := H) (N := N) (1 ⊗ₜ[k] φ) z) =
        φ (TensorProduct.lid k N (g.ofConv.toLinearMap.rTensor N z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul h' w =>
      rw [dualBaseChangeEquiv_tmul_tmul, one_mul, map_mul, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  rw [hright, LinearMap.dualMap_apply, TauCeti.Comodule.basePointsRepresentation_apply]
  congr 2
  rw [TauCeti.Comodule.endOfPoint_tmul, TauCeti.Comodule.endOfPoint_tmul, one_smul, one_smul]
  induction TauCeti.Comodule.coact (R := k) (C := H) v using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul w h => simp

private noncomputable def evalTensorAlgHom {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k) :
    H ⊗[k] SymmetricAlgebra k M →ₐ[k] SymmetricAlgebra k M :=
  (Algebra.TensorProduct.lid k (SymmetricAlgebra k M)).toAlgHom.comp
    (Algebra.TensorProduct.map g (AlgHom.id k (SymmetricAlgebra k M)))

private lemma evalTensorAlgHom_tmul {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k)
    (h : H) (s : SymmetricAlgebra k M) :
    evalTensorAlgHom g (h ⊗ₜ[k] s) = g h • s := by
  change Algebra.TensorProduct.lid k (SymmetricAlgebra k M) (g h ⊗ₜ[k] s) = g h • s
  rw [Algebra.TensorProduct.lid_tmul]

private noncomputable def evalTensorGradedRingHom {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k) :
    (fun n ↦ (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M n).baseChange H) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k M where
  toRingHom := (evalTensorAlgHom (M := M) g).toRingHom
  map_mem := by
    intro n x hx
    rw [Submodule.baseChange_eq_span] at hx
    refine Submodule.span_induction (p := fun y _ ↦ evalTensorAlgHom g y ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule k M n) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, hs, rfl⟩
      rw [TensorProduct.mk_apply, evalTensorAlgHom_tmul, map_one, one_smul]
      exact hs
    · rw [map_zero]; exact zero_mem _
    · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
    · intro h y _ hy
      have hmul : ∀ z : H ⊗[k] SymmetricAlgebra k M,
          h • z = (h ⊗ₜ[k] (1 : SymmetricAlgebra k M)) * z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp [smul_add, mul_add, hu, hv]
        | tmul a s =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul y, map_mul, evalTensorAlgHom_tmul, Algebra.smul_def, mul_one,
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy

private noncomputable def evalSymGradedRingHom {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule H (H ⊗[k] M) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k M :=
  (evalTensorGradedRingHom (M := M) g).comp
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHomSymm
      (R := k) (S := H) (M := M)).toGradedRingHom

private lemma evalSymGradedRingHom_apply {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k)
    (x : SymmetricAlgebra H (H ⊗[k] M)) :
    evalSymGradedRingHom (M := M) g x =
      evalTensorAlgHom g
        ((SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)).symm x) := by
  change evalTensorAlgHom g
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHomSymm (R := k) (S := H) (M := M) x) = _
  rw [SymmetricAlgebra.scalarTensorGradedAlgHomSymm_apply]

private lemma evalSymGradedRingHom_surjective {k H M : Type u} [CommRing k] [CommRing H]
    [Algebra k H] [AddCommMonoid M] [Module k M] (g : H →ₐ[k] k) :
    Function.Surjective (evalSymGradedRingHom (M := M) g) := by
  intro s
  refine ⟨SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H) (1 ⊗ₜ[k] s), ?_⟩
  rw [evalSymGradedRingHom_apply, BialgEquiv.symm_apply_apply, evalTensorAlgHom_tmul,
    map_one, one_smul]

private lemma evalSymGradedRingHom_ι {k H N : Type u} [Field k] [CommRing H] [Algebra k H]
    [AddCommGroup N] [Module k N] (g : H →ₐ[k] k) (w : H ⊗[k] Module.Dual k N) :
    evalSymGradedRingHom (M := Module.Dual k N) g
        (SymmetricAlgebra.ι H (H ⊗[k] Module.Dual k N) w) =
      SymmetricAlgebra.ι k (Module.Dual k N) (evalDual g w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul h φ =>
    rw [evalSymGradedRingHom_apply, ← SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι,
      BialgEquiv.symm_apply_apply, evalTensorAlgHom_tmul, evalDual_tmul, map_smul]

private noncomputable def projActionMap {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [Module.Finite k N] :
    Limits.pullback
        (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N)))
        (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N)) :=
  (Proj.symmetricAlgebraBaseChangeIso k H (Module.Dual k N)).inv ≫
    (Proj.symmetricAlgebraMapIso H (dualActionEquiv (k := k) (H := H) (N := N))).hom ≫
    (Proj.symmetricAlgebraBaseChangeIso k H (Module.Dual k N)).hom ≫
    Limits.pullback.fst _ _

private lemma projActionMap_projToSpec {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [Module.Finite k N] :
    projActionMap (k := k) (H := H) (N := N) ≫
        TauCeti.SymmetricAlgebra.projToSpec k (Module.Dual k N) =
      Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) := by
  have h1 :
      (Proj.symmetricAlgebraMapIso H (dualActionEquiv (k := k) (H := H) (N := N))).hom ≫
        Proj.toSpecCoeff
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule H (H ⊗[k] Module.Dual k N)) =
      Proj.toSpecCoeff
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule H (H ⊗[k] Module.Dual k N)) := by
    rw [Proj.toSpecCoeff_homogeneousSubmodule, Proj.symmetricAlgebraMapIso_hom_projToSpec]
  rw [projActionMap, Category.assoc, Category.assoc, Category.assoc,
    ← Proj.toSpecCoeff_homogeneousSubmodule, Limits.pullback.condition,
    Proj.symmetricAlgebraBaseChangeIso_hom_snd_assoc,
    reassoc_of% h1, Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff_assoc]

private lemma lift_comp_projActionMap {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [Module.Finite k N]
    (g : WithConv (H →ₐ[k] k)) :
    Limits.pullback.lift
        (𝟙 (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N))))
        (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N)) ≫
          Spec.map (CommRingCat.ofHom g.ofConv.toRingHom))
        (by
          rw [Category.id_comp, Category.assoc, ← Spec.map_comp]
          have hcomp : CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom g.ofConv.toRingHom =
              𝟙 (CommRingCat.of k) := by
            ext c; simp
          rw [hcomp, Spec.map_id, Category.comp_id]) ≫
      projActionMap (k := k) (H := H) (N := N) =
    (TauCeti.Comodule.projectivePointTranslation (M := N) g).hom := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N)
  let 𝒜H := TauCeti.SymmetricAlgebra.homogeneousSubmodule H (H ⊗[k] Module.Dual k N)
  let evG := evalSymGradedRingHom (M := Module.Dual k N) g.ofConv
  have hevG_irr : HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant 𝒜H).map evG :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _ (evalSymGradedRingHom_surjective g.ofConv)
  let jg : Proj 𝒜 ⟶ Proj 𝒜H := Proj.map evG hevG_irr
  have hjg_fst : jg ≫ (Proj.symmetricAlgebraBaseChangeIso k H (Module.Dual k N)).hom ≫
      Limits.pullback.fst _ _ = 𝟙 (Proj 𝒜) := by
    rw [Proj.symmetricAlgebraBaseChangeIso_hom_fst, Proj.symmetricAlgebraScalarTensorIso_hom,
      Proj.baseChangeProjection_def, ← Category.assoc, ← Proj.map_comp, ← Proj.map_comp]
    have hcomp :
        (evG.comp
          (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := k) (S := H)
            (M := Module.Dual k N)).toGradedRingHom).comp
          (TauCeti.GradedAlgebra.baseChangeMap H 𝒜) = GradedRingHom.id 𝒜 := by
      ext s
      change evG (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := k) (S := H)
        (M := Module.Dual k N) (TauCeti.GradedAlgebra.baseChangeMap H 𝒜 s)) = s
      rw [evalSymGradedRingHom_apply, TensorProduct.scalarTensorGradedAlgHom_apply,
        BialgEquiv.symm_apply_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
        evalTensorAlgHom_tmul, map_one, one_smul]
    rw [show Proj.map
        ((evG.comp (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := k) (S := H)
          (M := Module.Dual k N)).toGradedRingHom).comp
          (TauCeti.GradedAlgebra.baseChangeMap H 𝒜)) _ =
        Proj.map (GradedRingHom.id 𝒜) (by simp) by
      congr 1]
    exact Proj.map_id
  have hjg_snd : jg ≫ (Proj.symmetricAlgebraBaseChangeIso k H (Module.Dual k N)).hom ≫
      Limits.pullback.snd _ _ =
      Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := by
    rw [Proj.symmetricAlgebraBaseChangeIso_hom_snd, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def,
      ← Category.assoc, Proj.map_toSpecZero, Category.assoc, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    ext h
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    change evG (algebraMap H (SymmetricAlgebra H (H ⊗[k] Module.Dual k N)) h) =
      algebraMap k (SymmetricAlgebra k (Module.Dual k N)) (g.ofConv h)
    rw [evalSymGradedRingHom_apply]
    have h0 : (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)).symm
        (algebraMap H (SymmetricAlgebra H (H ⊗[k] Module.Dual k N)) h) = h ⊗ₜ[k] 1 := by
      have h1 :
          SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)
              (h ⊗ₜ[k] (1 : SymmetricAlgebra k (Module.Dual k N))) =
            algebraMap H (SymmetricAlgebra H (H ⊗[k] Module.Dual k N)) h :=
        (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)).toAlgEquiv.commutes h
      rw [← h1, BialgEquiv.symm_apply_apply]
    rw [h0, evalTensorAlgHom_tmul, Algebra.smul_def, mul_one]
  have hw :
      𝟙 (Proj 𝒜) ≫ Proj.toSpecCoeff 𝒜 =
        (Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k H)) := by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom g.ofConv.toRingHom =
        𝟙 (CommRingCat.of k) := by
      ext c; simp
    rw [hcomp, Spec.map_id, Category.comp_id]
  have hjg_eq :
      Limits.pullback.lift (𝟙 (Proj 𝒜))
          (Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) hw ≫
        (Proj.symmetricAlgebraBaseChangeIso k H (Module.Dual k N)).inv = jg := by
    rw [Iso.comp_inv_eq]
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst, Category.assoc, hjg_fst]
    · rw [Limits.pullback.lift_snd, Category.assoc, hjg_snd]
  rw [projActionMap, ← Category.assoc, hjg_eq, Proj.symmetricAlgebraMapIso_hom,
    Proj.symmetricAlgebraBaseChangeIso_hom_fst, Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def, ← Category.assoc, ← Category.assoc, ← Proj.map_comp,
    ← Proj.map_comp, ← Proj.map_comp, TauCeti.Comodule.projectivePointTranslation_hom]
  have hgraded :
      ((evG.comp
          (SymmetricAlgebra.gradedMap H (dualActionEquiv (k := k) (H := H) (N :=
            N)).toLinearMap)).comp
          (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := k) (S := H)
            (M := Module.Dual k N)).toGradedRingHom).comp
          (TauCeti.GradedAlgebra.baseChangeMap H 𝒜) =
        SymmetricAlgebra.gradedMap k
          (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap := by
    ext s
    change evG (SymmetricAlgebra.gradedMap H
        (dualActionEquiv (k := k) (H := H) (N := N)).toLinearMap
          (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := k) (S := H)
            (M := Module.Dual k N) (TauCeti.GradedAlgebra.baseChangeMap H 𝒜 s))) =
      SymmetricAlgebra.gradedMap k
        (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap s
    rw [evalSymGradedRingHom_apply, SymmetricAlgebra.gradedMap_apply,
      TensorProduct.scalarTensorGradedAlgHom_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      SymmetricAlgebra.gradedMap_apply]
    have halg :
        ((((evalTensorAlgHom g.ofConv).comp
            ((SymmetricAlgebra.scalarTensorBialgEquiv
              (k := k) (K := H)).symm.toAlgEquiv.toAlgHom.restrictScalars k)).comp
            ((SymmetricAlgebra.map H
              (dualActionEquiv (k := k) (H := H) (N := N)).toLinearMap).restrictScalars k)).comp
            ((SymmetricAlgebra.scalarTensorBialgEquiv
              (k := k) (K := H)).toAlgEquiv.toAlgHom.restrictScalars k)).comp
            Algebra.TensorProduct.includeRight =
          SymmetricAlgebra.map k
            (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap := by
      apply SymmetricAlgebra.algHom_ext
      ext φ
      change evalTensorAlgHom g.ofConv
          ((SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)).symm
            (SymmetricAlgebra.map H (dualActionEquiv (k := k) (H := H) (N := N)).toLinearMap
              (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := H)
                (1 ⊗ₜ[k] SymmetricAlgebra.ι k (Module.Dual k N) φ)))) =
        SymmetricAlgebra.map k
          (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap
          (SymmetricAlgebra.ι k (Module.Dual k N) φ)
      rw [← evalSymGradedRingHom_apply]
      have hmapH := LinearMap.congr_fun
        (SymmetricAlgebra.map_comp_ι H (dualActionEquiv (k := k) (H := H) (N := N)).toLinearMap)
        (1 ⊗ₜ[k] φ)
      have hmapk := LinearMap.congr_fun
        (SymmetricAlgebra.map_comp_ι k
          (TauCeti.Comodule.basePointsRepresentation (H := H) N g).dualMap) φ
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmapH hmapk
      rw [SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι, hmapH, hmapk,
        LinearEquiv.coe_toLinearMap, evalSymGradedRingHom_ι, evalDual_dualActionEquiv_one_tmul]
    exact AlgHom.congr_fun halg s
  congr 1

private lemma projectivePointTranslation_hom_projToSpec {k H N : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N]
    (g : WithConv (H →ₐ[k] k)) :
    (TauCeti.Comodule.projectivePointTranslation (M := N) g).hom ≫
        TauCeti.SymmetricAlgebra.projToSpec k (Module.Dual k N) =
      TauCeti.SymmetricAlgebra.projToSpec k (Module.Dual k N) := by
  rw [TauCeti.Comodule.projectivePointTranslation_hom, ← Proj.toSpecCoeff_homogeneousSubmodule]
  refine Proj.map_toSpecCoeff _ _ _ fun r ↦ ?_
  rw [SymmetricAlgebra.gradedMap_gradedZeroRingHom, RingHom.id_apply]

/-- **Borel's covering theorem**: for a smooth connected affine algebraic group `G = Spec H` over
an algebraically closed field `k`, a diagonalizable subgroup `T = D(X)` with integral coordinate
ring `k[X]`, and a Borel subgroup `B` containing the identity component of the centralizer of `T`,
every `k`-rational point `g ∈ G(k)` is conjugate in `G(k)` into `B(k)`. -/
theorem exists_conjugate_mem_isBorelOverAlgClosed_of_le_centralizer
    {k : Type u} [Field k] [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    {X : Type u} [CommGroup X] [IsDomain (MonoidAlgebra k X)]
    (π : H.obj.X →ₐc[k] MonoidAlgebra k X)
    (hπ : Function.Surjective π)
    (B : TauCeti.HopfIdeal k H.obj)
    (hB : TauCeti.HopfIdeal.IsBorelOverAlgClosed k H B)
    (hBC : B ≤ (BialgHom.centralizerHopfIdeal π).identityComponent)
    (g : WithConv (H →ₐ[k] k)) :
    ∃ x : WithConv (H →ₐ[k] k),
      x⁻¹ * g * x ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
  have hBsmooth :
      TauCeti.smoothCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H B).obj :=
    ((TauCeti.HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop.smooth
  have hμ_inj : Function.Injective (conjugationQuotientAlgHom (k := k) (H := H.obj.X) B) :=
    conjugationQuotientAlgHom_injective_of_le_centralizer H hsmooth hconn π hπ B hBsmooth hBC
  have : Algebra.Smooth k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) :=
    (TauCeti.smoothCommHopfAlgProperty_iff
      (CommHopfAlgCat.of k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)))).mp
      (TauCeti.smoothCommHopfAlgProperty.tensorProduct H.obj
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient H B).obj hsmooth hBsmooth)
  have : IsReduced (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) :=
    TauCeti.isReduced_of_smooth k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal))
  have : Algebra.FiniteType k (H.obj.X ⧸ B.toIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k B.toIdeal) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k (H.obj.X ⊗[k] (H.obj.X ⧸ B.toIdeal)) := inferInstance
  -- Step 1: Obtain a closed projective orbit Y ≅ G / B with exact stabilizer B(k).
  obtain ⟨N, _, _, _, _, u, hu, hclosed, hstab⟩ :=
    exists_closed_projectiveOrbit_of_isBorelOverAlgClosed H hsmooth B hB
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k N)
  let P : Scheme.{u} := Proj 𝒜
  let pP : P ⟶ Spec (.of k) := TauCeti.SymmetricAlgebra.projToSpec k (Module.Dual k N)
  let Y : Scheme.{u} := TauCeti.Comodule.projectiveOrbitScheme (H := H.obj.X) u hu
  let ι : Y ⟶ P := TauCeti.Comodule.projectiveOrbitι (H := H.obj.X) u hu
  let pY : Y ⟶ Spec (.of k) := TauCeti.Comodule.projectiveOrbitToSpec (H := H.obj.X) u hu
  let G : Scheme.{u} := Spec (.of H.obj.X)
  let pG : G ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k H.obj.X))
  have hpY_proper : IsProper pY :=
    TauCeti.Comodule.isProper_projectiveOrbitToSpec_of_isClosed N u hu hclosed
  have hpY_def : pY = ι ≫ pP := TauCeti.Comodule.projectiveOrbitToSpec_def u hu
  -- Step 2: Form the product Y ×_k G and the incidence closed subscheme Z = {(y, g) | g · y = y}.
  let YG : Scheme.{u} := Limits.pullback pY pG
  let fstY : YG ⟶ Y := Limits.pullback.fst pY pG
  let sndG : YG ⟶ G := Limits.pullback.snd pY pG
  have hsndG_proper : IsProper sndG := inferInstance
  let mapYG : YG ⟶ Limits.pullback (Proj.toSpecCoeff 𝒜) pG :=
    Limits.pullback.map pY pG (Proj.toSpecCoeff 𝒜) pG ι (𝟙 G) (𝟙 (Spec (.of k)))
      (by rw [hpY_def, Proj.toSpecCoeff_homogeneousSubmodule, Category.comp_id])
      (by simp)
  let f₁ : YG ⟶ P := mapYG ≫ projActionMap (k := k) (H := H.obj.X) (N := N)
  let f₂ : YG ⟶ P := fstY ≫ ι
  have hf₁₂ : f₁ ≫ pP = f₂ ≫ pP := by
    rw [Category.assoc, projActionMap_projToSpec, Limits.pullback.lift_snd_assoc,
      Category.comp_id, Category.assoc, ← hpY_def, Limits.pullback.condition]
  let fPair : YG ⟶ Limits.pullback pP pP := Limits.pullback.lift f₁ f₂ hf₁₂
  let Z : Scheme.{u} := Limits.pullback fPair (Limits.pullback.diagonal pP)
  let iZ : Z ⟶ YG := Limits.pullback.fst fPair (Limits.pullback.diagonal pP)
  have hiZ_closed : IsClosedImmersion iZ := inferInstance
  let fZG : Z ⟶ G := iZ ≫ sndG
  have hfZG_closed : IsClosed (Set.range fZG) := by
    have hrange : Set.range fZG = sndG '' Set.range iZ := by
      ext x; simp [fZG, Set.mem_image, Set.mem_range]
    rw [hrange]
    exact sndG.isClosedMap _ (IsClosedImmersion.isClosedEmbedding iZ).isClosed_range
  -- Helper: action of a k-point (yPt, gPt) under f₁ is projectivePointTranslation g.
  have hpoint_act : ∀ (a : WithConv (H.obj.X →ₐ[k] k)) (yPt : Spec (.of k) ⟶ Y)
      (hyPt : yPt ≫ pY = 𝟙 (Spec (.of k))),
      let aPt : Spec (.of k) ⟶ G := Spec.map (CommRingCat.ofHom a.ofConv.toRingHom)
      have haPt : aPt ≫ pG = 𝟙 (Spec (.of k)) := by
        rw [← Spec.map_comp]
        have hc : CommRingCat.ofHom (algebraMap k H.obj.X) ≫
            CommRingCat.ofHom a.ofConv.toRingHom = 𝟙 (CommRingCat.of k) := by
          ext c; simp
        rw [hc, Spec.map_id]
      Limits.pullback.lift yPt aPt (by rw [hyPt, haPt]) ≫ f₁ =
        (yPt ≫ ι) ≫ (TauCeti.Comodule.projectivePointTranslation (M := N) a).hom := by
    intro a yPt hyPt aPt haPt
    have hlift :
        Limits.pullback.lift yPt aPt (by rw [hyPt, haPt]) ≫ mapYG =
          (yPt ≫ ι) ≫
            Limits.pullback.lift (𝟙 P) (Proj.toSpecCoeff 𝒜 ≫ aPt)
              (by
                rw [Category.id_comp, Category.assoc, haPt, Category.comp_id]) := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
          Category.assoc, Limits.pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id,
          Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
          ← Category.assoc, Proj.toSpecCoeff_homogeneousSubmodule]
        change aPt = (yPt ≫ ι ≫ pP) ≫ aPt
        rw [← hpY_def, hyPt, Category.id_comp]
    rw [show f₁ = mapYG ≫ projActionMap (k := k) (H := H.obj.X) (N := N) from rfl,
      ← Category.assoc, hlift, Category.assoc, lift_comp_projActionMap a]
  -- Step 3: Show Set.range fZG = Set.univ by dominance of conjugation.
  have hfZG_univ : Set.range fZG = Set.univ := by
    let S : Set (PrimeSpectrum H.obj.X) := Set.range fZG
    have hS_closed : IsClosed S := hfZG_closed
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal S).mp hS_closed
    have hJ_bot : J = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [Ideal.mem_bot]
      apply hμ_inj
      rw [map_zero]
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro φ
      rw [map_zero]
      let x : WithConv (H.obj.X →ₐ[k] k) :=
        WithConv.toConv (φ.comp Algebra.TensorProduct.includeLeft)
      let b : WithConv ((H.obj.X ⧸ B.toIdeal) →ₐ[k] k) :=
        WithConv.toConv (φ.comp Algebra.TensorProduct.includeRight)
      have hφ : φ = Algebra.TensorProduct.productMap x.ofConv b.ofConv := by
        apply Algebra.TensorProduct.ext <;> ext r <;> simp [x, b]
      rw [hφ, ← AlgHom.comp_apply, productMap_comp_conjugationQuotientAlgHom]
      let b' := BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) b
      let g' := x * b' * x⁻¹
      have hb'_eq : b' =
        TauCeti.CommHopfAlgCat.quotientPointsHom H.obj B (CommAlgCat.of k k) b := by
        apply WithConv.ofConv_injective
        ext r
        rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
        simp [b', BialgHom.mapDomain_apply]
      have hb'_mem :
          b' ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
        rw [hb'_eq]
        exact TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj B
          (CommAlgCat.of k k) b
      let g'Pt : Spec (.of k) ⟶ G := Spec.map (CommRingCat.ofHom g'.ofConv.toRingHom)
      let xPt : Spec (.of k) ⟶ G := Spec.map (CommRingCat.ofHom x.ofConv.toRingHom)
      have hxPt_pG : xPt ≫ pG = 𝟙 (Spec (.of k)) := by
        rw [← Spec.map_comp]
        have hc : CommRingCat.ofHom (algebraMap k H.obj.X) ≫
            CommRingCat.ofHom x.ofConv.toRingHom = 𝟙 (CommRingCat.of k) := by
          ext c; simp
        rw [hc, Spec.map_id]
      have hg'Pt_pG : g'Pt ≫ pG = 𝟙 (Spec (.of k)) := by
        rw [← Spec.map_comp]
        have hc : CommRingCat.ofHom (algebraMap k H.obj.X) ≫
            CommRingCat.ofHom g'.ofConv.toRingHom = 𝟙 (CommRingCat.of k) := by
          ext c; simp
        rw [hc, Spec.map_id]
      let yPt : Spec (.of k) ⟶ Y := xPt ≫ TauCeti.Comodule.toProjectiveOrbit (H := H.obj.X) u hu
      have hyPt : yPt ≫ pY = 𝟙 (Spec (.of k)) := by
        rw [Category.assoc, TauCeti.Comodule.toProjectiveOrbit_projectiveOrbitToSpec, hxPt_pG]
      let ptYG : Spec (.of k) ⟶ YG := Limits.pullback.lift yPt g'Pt (by rw [hyPt, hg'Pt_pG])
      have hpt_eq : ptYG ≫ f₁ = ptYG ≫ f₂ := by
        rw [hpoint_act g' yPt hyPt]
        change (yPt ≫ ι) ≫ (TauCeti.Comodule.projectivePointTranslation (M := N) g').hom =
          ptYG ≫ fstY ≫ ι
        rw [← Category.assoc, Limits.pullback.lift_fst]
        apply AlgebraicGeometry.ext_of_apply_closedPoint_eq pP
        · rw [Category.assoc, projectivePointTranslation_hom_projToSpec, Category.assoc,
            ← hpY_def, hyPt]
        · rw [Category.assoc, ← hpY_def, hyPt]
        · change (TauCeti.Comodule.projectivePointTranslation (M := N) g').hom
              ((yPt ≫ ι) (IsLocalRing.closedPoint k)) =
            (yPt ≫ ι) (IsLocalRing.closedPoint k)
          have hy_val : (yPt ≫ ι) (IsLocalRing.closedPoint k) =
              TauCeti.Comodule.projectiveOrbitMap (H := H.obj.X) u hu
                (AlgHom.kernelPoint x.ofConv) := by
            rw [show yPt ≫ ι = xPt ≫ TauCeti.Comodule.projectiveOrbitMap (H := H.obj.X) u hu by
              rw [Category.assoc, TauCeti.Comodule.toProjectiveOrbit_projectiveOrbitι]]
            change TauCeti.Comodule.projectiveOrbitMap (H := H.obj.X) u hu
                (xPt (IsLocalRing.closedPoint k)) = _
            rw [specMap_algHom_closedPoint]
          rw [hy_val, TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint]
          have hg'x : g' * x = x * b' := by simp [g', mul_assoc]
          rw [hg'x, ← TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
            (hstab b').mp hb'_mem]
          have h1 : (1 : WithConv (H.obj.X →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H.obj.X :=
            AlgHom.ext AlgHom.convOne_apply
          rw [← h1, TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
            mul_one]
      let ptZ : Spec (.of k) ⟶ Z :=
        Limits.pullback.lift ptYG (ptYG ≫ f₂) (by
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc,
              Limits.pullback.diagonal_fst, Category.comp_id, hpt_eq]
          · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc,
              Limits.pullback.diagonal_snd, Category.comp_id])
      have hmem_S : (AlgHom.kernelPoint g'.ofConv : PrimeSpectrum H.obj.X) ∈ S := by
        refine ⟨ptZ (IsLocalRing.closedPoint k), ?_⟩
        change (ptZ ≫ iZ ≫ sndG) (IsLocalRing.closedPoint k) = _
        rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
          specMap_algHom_closedPoint]
      rw [hJ] at hmem_S
      have ha_mem : a ∈ (AlgHom.kernelPoint g'.ofConv).asIdeal :=
        (PrimeSpectrum.mem_zeroLocus _ _).mp hmem_S ha
      rw [AlgHom.kernelPoint_asIdeal] at ha_mem
      exact ha_mem
    have hS_univ : S = Set.univ := by
      rw [hJ, hJ_bot]
      ext p
      simp
    exact hS_univ
  -- Step 4: Lift the closed point kernelPoint g to a k-point of Z and extract x ∈ G(k).
  have hJac : IsJacobsonRing H.obj.X := isJacobsonRing_of_finiteType (A := k) (B := H.obj.X)
  have : JacobsonSpace G := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp hJac
  have hfZG_lft : LocallyOfFiniteType fZG := inferInstance
  have hg_img : AlgHom.kernelPoint g.ofConv ∈ fZG '' closedPoints Z := by
    rw [AlgebraicGeometry.Scheme.Hom.image_closedPoints_eq_range_inter_closedPoints fZG, hfZG_univ]
    exact ⟨trivial, AlgHom.isClosed_singleton_kernelPoint g.ofConv⟩
  obtain ⟨z₀, hz₀_closed, hz₀_eq⟩ := hg_img
  have hpG_lft : LocallyOfFiniteType pG :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hfZG_pG_lft : LocallyOfFiniteType (fZG ≫ pG) := inferInstance
  let s : Spec (.of k) ⟶ Z := AlgebraicGeometry.pointOfClosedPoint (fZG ≫ pG) z₀ hz₀_closed
  have hs_comp : s ≫ fZG ≫ pG = 𝟙 (Spec (.of k)) :=
    AlgebraicGeometry.pointOfClosedPoint_comp (fZG ≫ pG) z₀ hz₀_closed
  let gPt : Spec (.of k) ⟶ G := Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)
  have hgPt_pG : gPt ≫ pG = 𝟙 (Spec (.of k)) := by
    rw [← Spec.map_comp]
    have hc : CommRingCat.ofHom (algebraMap k H.obj.X) ≫
        CommRingCat.ofHom g.ofConv.toRingHom = 𝟙 (CommRingCat.of k) := by
      ext c; simp
    rw [hc, Spec.map_id]
  have hs_fZG : s ≫ fZG = gPt := by
    apply AlgebraicGeometry.ext_of_apply_closedPoint_eq pG
    · rw [Category.assoc, hs_comp]
    · exact hgPt_pG
    · let ptK : Spec (.of k) := IsLocalRing.closedPoint k
      change fZG (s ptK) = gPt ptK
      rw [AlgebraicGeometry.pointOfClosedPoint_apply (fZG ≫ pG) z₀ hz₀_closed ptK,
        hz₀_eq, specMap_algHom_closedPoint]
  let sYG : Spec (.of k) ⟶ YG := s ≫ iZ
  let sY : Spec (.of k) ⟶ Y := sYG ≫ fstY
  have hsY_pY : sY ≫ pY = 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    change (s ≫ fZG) ≫ pG = 𝟙 (Spec (.of k))
    rw [hs_fZG, hgPt_pG]
  have hsYG_eq : sYG = Limits.pullback.lift sY gPt (by rw [hsY_pY, hgPt_pG]) := by
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst]
    · rw [Limits.pullback.lift_snd]; exact hs_fZG
  have hsYG_f₁₂ : sYG ≫ f₁ = sYG ≫ f₂ := by
    have hdiag : (s ≫ iZ) ≫ fPair =
        (s ≫ Limits.pullback.snd fPair (Limits.pullback.diagonal pP)) ≫
          Limits.pullback.diagonal pP := by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    have h1 := congrArg (· ≫ Limits.pullback.fst pP pP) hdiag
    have h2 := congrArg (· ≫ Limits.pullback.snd pP pP) hdiag
    simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
      Limits.pullback.diagonal_fst, Limits.pullback.diagonal_snd, Category.comp_id, fPair] at h1 h2
    exact h1.trans h2.symm
  rw [hsYG_eq, hpoint_act g sY hsY_pY, show f₂ = fstY ≫ ι from rfl, ← Category.assoc,
    Limits.pullback.lift_fst] at hsYG_f₁₂
  let y₀ : P := (sY ≫ ι) (IsLocalRing.closedPoint k)
  have hy₀_closed : IsClosed {y₀} :=
    TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (f := pP)
      (by rw [Category.assoc, ← hpY_def, hsY_pY])
  have hy₀_range : y₀ ∈ Set.range (TauCeti.Comodule.projectiveOrbitMap (H := H.obj.X) u hu) := by
    rw [← TauCeti.Comodule.range_projectiveOrbitι (H := H.obj.X) u hu]
    exact ⟨sY (IsLocalRing.closedPoint k), rfl⟩
  have hy₀_mem :
      y₀ ∈ Set.range (fun x : WithConv (H.obj.X →ₐ[k] k) ↦
        TauCeti.Comodule.projectiveOrbitMap (H := H.obj.X) u hu (AlgHom.kernelPoint x.ofConv)) := by
    rw [TauCeti.Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints u hu]
    exact ⟨hy₀_range, hy₀_closed⟩
  obtain ⟨x, hx⟩ := hy₀_mem
  refine ⟨x, (hstab (x⁻¹ * g * x)).mpr ?_⟩
  have hfix : (TauCeti.Comodule.projectivePointTranslation (M := N) g).hom y₀ = y₀ := by
    have h := congrArg (fun m : Spec (.of k) ⟶ P ↦ m (IsLocalRing.closedPoint k)) hsYG_f₁₂
    exact h
  rw [← hx, TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint] at hfix
  have hconj := congrArg (fun p : P ↦
    (TauCeti.Comodule.projectivePointTranslation (M := N) x⁻¹).hom p) hfix
  rw [TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
    TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
    inv_mul_cancel, ← mul_assoc] at hconj
  have h1 : (1 : WithConv (H.obj.X →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H.obj.X :=
    AlgHom.ext AlgHom.convOne_apply
  rwa [h1] at hconj

end BorelCovering

end AlgebraicGroup
