module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs
public import PaperLib.RingTheory.Morita.TiltingComplex.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import PaperLib.RingTheory.DerivedMorita.Rickard
import TauCeti.Algebra.DualNumber.Basic

/-!
# Derived Morita Invariance of Algebraic Hochschild Cohomology

This module establishes the derived Morita invariance of algebraic Hochschild cohomology
`PaperLib.HochschildCohomology.BimoduleCohomology R A A n` (`HHⁿ(A, A)`):

1. **Degree-zero invariance and isomorphism/commutative base cases (standard Lean axioms)**:
   combining Rickard's center invariance (`Z(A) ≃ₐ[R] Z(B)`) with
   `BimoduleCohomology.zeroEquiv : HH⁰(A, A) ≃ₗ[R] Z(A)` yields `HH⁰(A, A) ≃ₗ[R] HH⁰(B, B)` for
   arbitrary derived Morita equivalent `R`-algebras without `R`-projectivity assumptions, while
   `R`-algebra isomorphisms and commutative derived Morita equivalences preserve `HHⁿ` in all
   degrees under standard Lean axioms.
2. **Commutative `HH¹`, base-ring vanishing, and dual-number sharpness (standard Lean axioms)**:
   for commutative `R`-algebras `A`, `innerDerivations R A = ⊥` and `HH¹(A, A) ≃ₗ[R] Der_R(A)`.
   In particular `HH¹(R, R)` is subsingleton, whereas for `DualNumber K = K[ε]/(ε²)` over a field
   `K` we prove `finrank_K HH¹(K[ε], K[ε]) = 1` when `(2 : K) ≠ 0` and `2` when `(2 : K) = 0`,
   showing that dropping `IsDerivedMoritaEquivalent` breaks invariance of both `HH⁰` and `HH¹`
   dimensions even for finite-dimensional commutative projective `K`-algebras.
3. **Rickard–Keller derived invariance of `HHⁿ` (`megatheorem` and corollaries)**:
   `rickard_derivedInvariant_hochschildBimoduleCohomology` records the published theorem of
   Rickard (1991, Proposition 2.5 and Theorem 3.3) and Keller (1994, Section 4) that derived
   Morita equivalent `R`-projective associative `R`-algebras satisfy `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)`
   in every degree `n`, with `@[megatheorem_corollary]` transfers over fields, Morita
   equivalences, matrix algebras, and `D(Mod)`, `D^b(Mod)`, and `D^b_{fg}(Mod)` equivalences.

## Main results

* Proved under standard Lean axioms (`PaperLib.HochschildCohomology`):
  `nonempty_bimoduleCohomology_zero_equiv_of_isDerivedMoritaEquivalent`,
  `isDerivedMoritaEquivalent_and_bimoduleCohomology_equiv_of_algEquiv`,
  `nonempty_bimoduleCohomology_equiv_of_isDerivedMoritaEquivalent_commRing`,
  `BimoduleCohomology.oneEquivDerOfCommRing`,
  `subsingleton_bimoduleCohomology_self_one`,
  `finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero`,
  `finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero`,
  `not_isDerivedMoritaEquivalent_self_dualNumber`.
* Canonical `megatheorem`:
  `PaperLib.HochschildCohomology.rickard_derivedInvariant_hochschildBimoduleCohomology`.
* `@[megatheorem_corollary]` transfers (`PaperLib.HochschildCohomology`):
  `nonempty_bimoduleCohomology_equiv_of_isDerivedMoritaEquivalent_field`,
  `finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent`,
  `nonempty_bimoduleCohomology_equiv_of_isUnboundedDerivedEquivalent`,
  `nonempty_bimoduleCohomology_equiv_of_isBoundedDerivedEquivalent`,
  `nonempty_bimoduleCohomology_equiv_of_isBoundedFgDerivedEquivalent`,
  `finrank_bimoduleCohomology_eq_of_isBoundedFgDerivedEquivalent`.

## References

* J. Rickard, *Derived equivalences as derived functors*, J. London Math. Soc. (2) 43 (1991),
  37–48, Proposition 2.5 and Theorem 3.3.
* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), 63–102, §4.
* A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer (2014),
  Theorem 6.3.20.
* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory TauCeti PaperLib.HochschildCohomology PaperLib.RingTheory.Morita

universe w w₁ w₂ u u'

namespace PaperLib.HochschildCohomology

/-! ### Part 1: Degree-Zero Invariance and Algebra-Isomorphism Base Cases -/

section DegreeZeroAndAlgEquiv

/-- Under standard Lean axioms, any explicit derived Morita equivalence `E` between associative
`R`-algebras induces an `R`-linear isomorphism `HH⁰(A, A) ≃ₗ[R] HH⁰(B, B)` via Rickard's center
invariance theorem, without any `R`-projectivity assumption on `A` or `B`. -/
theorem nonempty_bimoduleCohomology_zero_equiv_of_derivedMoritaEquivalence
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (E : DerivedMoritaEquivalence R A B) :
    Nonempty (BimoduleCohomology R A A 0 ≃ₗ[R] BimoduleCohomology R B B 0) := by
  obtain ⟨eZ⟩ := E.nonempty_centerAlgEquiv
  exact ⟨(BimoduleCohomology.zeroEquiv R A).trans
    (eZ.toLinearEquiv.trans (BimoduleCohomology.zeroEquiv R B).symm)⟩

/-- Under standard Lean axioms, derived Morita equivalent associative `R`-algebras have
`R`-linearly isomorphic degree-zero Hochschild cohomology `HH⁰(A, A) ≃ₗ[R] HH⁰(B, B)`. -/
theorem nonempty_bimoduleCohomology_zero_equiv_of_isDerivedMoritaEquivalent
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (h : IsDerivedMoritaEquivalent R A B) :
    Nonempty (BimoduleCohomology R A A 0 ≃ₗ[R] BimoduleCohomology R B B 0) :=
  h.elim (nonempty_bimoduleCohomology_zero_equiv_of_derivedMoritaEquivalence R)

/-- Derived Morita equivalent `R`-algebras have equal `R`-module `finrank` in Hochschild degree
zero under standard Lean axioms. -/
theorem finrank_bimoduleCohomology_zero_eq_of_isDerivedMoritaEquivalent
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (h : IsDerivedMoritaEquivalent R A B) :
    Module.finrank R (BimoduleCohomology R A A 0) =
      Module.finrank R (BimoduleCohomology R B B 0) := by
  obtain ⟨e⟩ := nonempty_bimoduleCohomology_zero_equiv_of_isDerivedMoritaEquivalent R h
  exact e.finrank_eq

/-- Under standard Lean axioms, for any associative `R`-algebra `A` and `m ≥ 1`, `A` and
`Matrix (Fin m) (Fin m) A` have `R`-linearly isomorphic degree-zero Hochschild cohomology. -/
theorem nonempty_bimoduleCohomology_zero_equiv_matrix
    (R : Type w) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (m : ℕ) [NeZero m] :
    Nonempty (BimoduleCohomology R A A 0 ≃ₗ[R]
      BimoduleCohomology R (Matrix (Fin m) (Fin m) A) (Matrix (Fin m) (Fin m) A) 0) :=
  nonempty_bimoduleCohomology_zero_equiv_of_isDerivedMoritaEquivalent R
    (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.matrix R A m)

/-- Under standard Lean axioms, an `R`-algebra isomorphism `e : A ≃ₐ[R] B` yields both
`IsDerivedMoritaEquivalent R A B` and `R`-linear isomorphisms `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in
every degree `n`. -/
theorem isDerivedMoritaEquivalent_and_bimoduleCohomology_equiv_of_algEquiv
    {R : Type w} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    IsDerivedMoritaEquivalent R A B ∧
      ∀ n : ℕ, Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  ⟨PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv e,
    fun n ↦ ⟨PaperLib.AlgEquiv.bimoduleCohomologyEquiv e n⟩⟩

/-- Under standard Lean axioms, derived Morita equivalent commutative `R`-algebras have
`R`-linearly isomorphic Hochschild cohomology `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in all degrees `n`. -/
theorem nonempty_bimoduleCohomology_equiv_of_isDerivedMoritaEquivalent_commRing
    (R : Type w) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u'} [CommRing B] [Algebra R B]
    (h : IsDerivedMoritaEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) := by
  obtain ⟨e⟩ := TauCeti.isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing.mp h
  exact ⟨PaperLib.AlgEquiv.bimoduleCohomologyEquiv e n⟩

end DegreeZeroAndAlgEquiv

/-! ### Part 2: Commutative `HH¹`, Base-Ring Vanishing, and `DualNumber` Sharpness -/

section CommRingAndDualNumber

/-- Over any commutative `R`-algebra `A`, every inner derivation vanishes. -/
@[simp]
theorem innerDerivations_eq_bot_of_commRing
    (R : Type w) (A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    innerDerivations R A = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  obtain ⟨z, hz⟩ := mem_innerDerivations_iff.mp hD
  rw [Submodule.mem_bot]
  exact TauCeti.derivationLieAlgebra.ext fun a ↦ by
    rw [hz a, mul_comm a z, sub_self]; rfl

/-- For a commutative `R`-algebra `A`, `HH¹(A, A)` is canonically `R`-linearly isomorphic to
`TauCeti.derivationLieAlgebra R A`. -/
def BimoduleCohomology.oneEquivDerOfCommRing
    (R : Type w) (A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    BimoduleCohomology R A A 1 ≃ₗ[R] TauCeti.derivationLieAlgebra R A :=
  (BimoduleCohomology.oneEquivDerQuotIDer R A).trans
    ((Submodule.quotEquivOfEq _ _ (innerDerivations_eq_bot_of_commRing R A)).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl))

/-- Evaluating `BimoduleCohomology.oneEquivDerOfCommRing` on the class of the `1`-cocycle
associated to `D : derivationLieAlgebra R A` recovers `D`. -/
@[simp]
theorem BimoduleCohomology.oneEquivDerOfCommRing_mk
    {R : Type w} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (D : TauCeti.derivationLieAlgebra R A) :
    BimoduleCohomology.oneEquivDerOfCommRing R A
      (BimoduleCohomology.mk R A A 1 (derivationCocyclesEquiv R A D)) = D := by
  simp [BimoduleCohomology.oneEquivDerOfCommRing]

private lemma subsingleton_derivationLieAlgebra_self (R : Type u) [CommRing R] :
    Subsingleton (TauCeti.derivationLieAlgebra R R) :=
  ⟨fun D E ↦ TauCeti.derivationLieAlgebra.ext fun r ↦ by
    simpa using (TauCeti.derivationLieAlgebra.map_algebraMap D r).trans
      (TauCeti.derivationLieAlgebra.map_algebraMap E r).symm⟩

/-- Every `R`-linear derivation `R → R` of a commutative ring over itself vanishes, so
`HH¹(R, R)` is subsingleton. -/
theorem subsingleton_bimoduleCohomology_self_one (R : Type u) [CommRing R] :
    Subsingleton (BimoduleCohomology R R R 1) := by
  have := subsingleton_derivationLieAlgebra_self R
  exact (BimoduleCohomology.oneEquivDerOfCommRing R R).toEquiv.subsingleton

private def commCenterLinearEquivSelf (R : Type w) (A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] : Subalgebra.center R A ≃ₗ[R] A :=
  (AlgEquiv.ofBijective (Subalgebra.center R A).val ⟨Subtype.val_injective, fun a ↦
    ⟨⟨a, Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x a⟩, rfl⟩⟩).toLinearEquiv

/-- Over any field `K`, `HH⁰(K, K)` has `K`-dimension `1`. -/
theorem finrank_bimoduleCohomology_self_zero (K : Type u) [Field K] :
    Module.finrank K (BimoduleCohomology K K K 0) = 1 := by
  rw [((BimoduleCohomology.zeroEquiv K K).trans (commCenterLinearEquivSelf K K)).finrank_eq]
  exact Module.finrank_self K

/-- Over any field `K`, `HH¹(K, K)` has `K`-dimension `0`. -/
theorem finrank_bimoduleCohomology_self_one (K : Type u) [Field K] :
    Module.finrank K (BimoduleCohomology K K K 1) = 0 := by
  have := subsingleton_bimoduleCohomology_self_one K
  exact Module.finrank_zero_of_subsingleton

/-- Over any field `K`, `HH⁰(K[ε], K[ε])` of `DualNumber K` has `K`-dimension `2`. -/
theorem finrank_bimoduleCohomology_dualNumber_zero (K : Type u) [Field K] :
    Module.finrank K (BimoduleCohomology K (DualNumber K) (DualNumber K) 0) = 2 := by
  rw [((BimoduleCohomology.zeroEquiv K (DualNumber K)).trans
    (commCenterLinearEquivSelf K (DualNumber K))).finrank_eq,
    Module.finrank_eq_card_basis (TauCeti.dualNumberBasis K), Fintype.card_fin]

private def dualNumberSndLinearMap (R : Type u) [CommRing R] (w : DualNumber R) :
    DualNumber R →ₗ[R] DualNumber R where
  toFun x := x.snd • w
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [mul_smul]

private lemma dualNumberSndLinearMap_one {R : Type u} [CommRing R] (w : DualNumber R) :
    dualNumberSndLinearMap R w 1 = 0 := by simp [dualNumberSndLinearMap]

private lemma dualNumberSndLinearMap_eps {R : Type u} [CommRing R] (w : DualNumber R) :
    dualNumberSndLinearMap R w DualNumber.eps = w := by
  simp [dualNumberSndLinearMap]

private lemma mem_derivationLieAlgebra_dualNumberSndLinearMap
    {R : Type u} [CommRing R] {w : DualNumber R} (hw : 2 * w.fst = 0) :
    dualNumberSndLinearMap R w ∈ TauCeti.derivationLieAlgebra R (DualNumber R) := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y
  have hw_add : w.fst + w.fst = 0 := by rwa [two_mul] at hw
  ext
  · simp [dualNumberSndLinearMap]; ring
  · simp only [dualNumberSndLinearMap, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add, smul_eq_mul]
    calc (x.fst * y.snd + x.snd * y.fst) * w.snd
        = (x.fst * y.snd + x.snd * y.fst) * w.snd + x.snd * y.snd * (w.fst + w.fst) := by
            rw [hw_add, mul_zero, add_zero]
      _ = x.snd * w.fst * y.snd + x.snd * w.snd * y.fst +
            (x.fst * (y.snd * w.snd) + x.snd * (y.snd * w.fst)) := by ring

private lemma two_mul_apply_eps_fst_eq_zero {R : Type u} [CommRing R]
    (D : TauCeti.derivationLieAlgebra R (DualNumber R)) :
    2 * ((D : Module.End R (DualNumber R)) DualNumber.eps).fst = 0 := by
  let d := TauCeti.derivationEquivDerivationLieAlgebra.symm D
  have hleib := d.leibniz DualNumber.eps DualNumber.eps
  rw [DualNumber.eps_mul_eps, map_zero] at hleib
  have hcoe : d DualNumber.eps = (D : Module.End R (DualNumber R)) DualNumber.eps :=
    TauCeti.derivationEquivDerivationLieAlgebra_symm_apply D DualNumber.eps
  rw [hcoe] at hleib
  simpa [two_mul] using congrArg TrivSqZeroExt.snd hleib.symm

private lemma eq_dualNumberSndLinearMap {R : Type u} [CommRing R]
    (D : TauCeti.derivationLieAlgebra R (DualNumber R)) :
    (D : Module.End R (DualNumber R)) =
      dualNumberSndLinearMap R ((D : Module.End R (DualNumber R)) DualNumber.eps) := by
  refine TauCeti.dualNumber_linearMap_ext ?_ (dualNumberSndLinearMap_eps _).symm
  have h1 : (D : Module.End R (DualNumber R)) 1 = 0 := by
    rw [← TauCeti.derivationEquivDerivationLieAlgebra_symm_apply D 1]
    exact (TauCeti.derivationEquivDerivationLieAlgebra.symm D).map_one_eq_zero
  rw [h1, dualNumberSndLinearMap_one]

private def derivationDualNumberEquivOfTwoNeZero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    TauCeti.derivationLieAlgebra K (DualNumber K) ≃ₗ[K] K where
  toFun D := ((D : Module.End K (DualNumber K)) DualNumber.eps).snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨dualNumberSndLinearMap K (c • DualNumber.eps),
    mem_derivationLieAlgebra_dualNumberSndLinearMap (by simp)⟩
  left_inv D := TauCeti.derivationLieAlgebra.ext fun x ↦ by
    have hfst : ((D : Module.End K (DualNumber K)) DualNumber.eps).fst = 0 :=
      (mul_eq_zero.mp (two_mul_apply_eps_fst_eq_zero D)).resolve_left h2
    have hw : ((D : Module.End K (DualNumber K)) DualNumber.eps).snd •
        (DualNumber.eps : DualNumber K) = (D : Module.End K (DualNumber K)) DualNumber.eps := by
      ext <;> simp [hfst]
    change dualNumberSndLinearMap K _ x = (D : Module.End K (DualNumber K)) x
    rw [hw, ← eq_dualNumberSndLinearMap D]
  right_inv c := by simp [dualNumberSndLinearMap_eps]

private def derivationDualNumberEquivOfTwoEqZero {K : Type u} [Field K] (h2 : (2 : K) = 0) :
    TauCeti.derivationLieAlgebra K (DualNumber K) ≃ₗ[K] DualNumber K where
  toFun D := (D : Module.End K (DualNumber K)) DualNumber.eps
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨dualNumberSndLinearMap K w,
    mem_derivationLieAlgebra_dualNumberSndLinearMap (by simp [h2])⟩
  left_inv D := TauCeti.derivationLieAlgebra.ext fun x ↦ by
    change dualNumberSndLinearMap K ((D : Module.End K (DualNumber K)) DualNumber.eps) x = _
    rw [← eq_dualNumberSndLinearMap D]
  right_inv w := dualNumberSndLinearMap_eps w

/-- Over a field `K` with `(2 : K) ≠ 0`, `HH¹(K[ε], K[ε])` of `DualNumber K` has `K`-dimension
`1`, spanned by the Euler derivation `ε ↦ ε`. -/
theorem finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero
    {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (BimoduleCohomology K (DualNumber K) (DualNumber K) 1) = 1 := by
  rw [((BimoduleCohomology.oneEquivDerOfCommRing K (DualNumber K)).trans
    (derivationDualNumberEquivOfTwoNeZero h2)).finrank_eq, Module.finrank_self]

/-- Over a field `K` with `(2 : K) = 0`, `HH¹(K[ε], K[ε])` of `DualNumber K` has `K`-dimension
`2`, spanned by `ε ↦ 1` and `ε ↦ ε`. -/
theorem finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero
    {K : Type u} [Field K] (h2 : (2 : K) = 0) :
    Module.finrank K (BimoduleCohomology K (DualNumber K) (DualNumber K) 1) = 2 := by
  rw [((BimoduleCohomology.oneEquivDerOfCommRing K (DualNumber K)).trans
    (derivationDualNumberEquivOfTwoEqZero h2)).finrank_eq,
    Module.finrank_eq_card_basis (TauCeti.dualNumberBasis K), Fintype.card_fin]

/-- Over any field `K`, `HH¹(K, K)` and `HH¹(K[ε], K[ε])` are not `K`-linearly isomorphic. -/
theorem not_nonempty_bimoduleCohomology_one_equiv_self_dualNumber (K : Type u) [Field K] :
    ¬ Nonempty (BimoduleCohomology K K K 1 ≃ₗ[K]
      BimoduleCohomology K (DualNumber K) (DualNumber K) 1) := by
  rintro ⟨e⟩; have hlin := e.finrank_eq; rw [finrank_bimoduleCohomology_self_one K] at hlin
  by_cases h2 : (2 : K) = 0
  · rw [finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero h2] at hlin; omega
  · rw [finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero h2] at hlin; omega

/-- **Hypothesis-Sharpness Witness (`K` vs. `DualNumber K`)**: over any field `K`, both `K` and
`DualNumber K` are finite-dimensional projective `K`-algebras, yet they are not derived Morita
equivalent over `K` and have distinct `HH¹` dimensions (`0 ≠ 1` or `0 ≠ 2`). -/
theorem not_isDerivedMoritaEquivalent_self_dualNumber (K : Type u) [Field K] :
    ¬ IsDerivedMoritaEquivalent K K (DualNumber K) ∧
      Module.finrank K (BimoduleCohomology K K K 1) ≠
        Module.finrank K (BimoduleCohomology K (DualNumber K) (DualNumber K) 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := finrank_bimoduleCohomology_zero_eq_of_isDerivedMoritaEquivalent K h
    rw [finrank_bimoduleCohomology_self_zero K,
      finrank_bimoduleCohomology_dualNumber_zero K] at h0; omega
  · rw [finrank_bimoduleCohomology_self_one K]
    by_cases h2 : (2 : K) = 0
    · rw [finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero h2]; omega
    · rw [finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero h2]; omega

end CommRingAndDualNumber

/-! ### Part 3: Rickard–Keller Derived Invariance of Hochschild Cohomology -/

/-- **Rickard–Keller Derived Invariance of Algebraic Hochschild Cohomology**
(J. Rickard, *Derived equivalences as derived functors*, J. London Math. Soc. (2) 43 (1991),
37–48, Proposition 2.5 and Theorem 3.3, DOI `10.1112/jlms/s2-43.1.37`; B. Keller, *Deriving DG
categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), 63–102, §4, DOI `10.24033/asens.1689`;
A. Zimmermann, *Representation Theory: A Homological Algebra Point of View*, Springer (2014),
Theorem 6.3.20, DOI `10.1007/978-3-319-07968-4`): if `A` and `B` are `R`-projective associative
`R`-algebras over a commutative ring `R` that are derived Morita equivalent, then `HHⁿ(A, A)` and
`HHⁿ(B, B)` are `R`-linearly isomorphic in every degree `n`.

Justification: Proving this theorem directly requires > 5,000 LOC of absent homological-algebra
infrastructure: (1) lifting an arbitrary `R`-linear triangulated equivalence
`K^b(proj-A) ≃ K^b(proj-B)` to a two-sided tilting bimodule complex `X ∈ D^b(A ⊗_R Bᵒᵖ)` via
Rickard's derived functor construction and Keller's differential-graded (DG) category enhancement
theory; (2) proving that for arbitrary `R`-projective associative `R`-algebras `A` the bar complex
gives an `Aᵉ`-projective resolution of the diagonal bimodule `A` identifying
`BimoduleCohomology R A A n` with `Ext^n_{Aᵉ}(A, A) ≃ Hom_{D(Aᵉ)}(A, A[n])`; and (3) verifying
that two-sided derived tensoring `X^∨ ⊗_A^L (-) ⊗_A^L X` induces an `R`-linear triangulated
equivalence `D(Aᵉ) ≃ D(Bᵉ)` sending the diagonal bimodule `A` to `B` and yielding `R`-linear
isomorphisms in every degree `n`. -/
megatheorem rickard_derivedInvariant_hochschildBimoduleCohomology
    (R : Type w) [CommRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Projective R A]
    {B : Type u'} [Ring B] [Algebra R B] [Module.Projective R B]
    (h : IsDerivedMoritaEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n)

/-! ### Part 4: Corollaries Over Fields, Morita Equivalences, and Derived Categories -/

section MegatheoremCorollaries

/-- An explicit derived Morita equivalence `E` between `R`-projective `R`-algebras induces an
`R`-linear isomorphism `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_derivedMoritaEquivalence
    (R : Type w) [CommRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Projective R A]
    {B : Type u'} [Ring B] [Algebra R B] [Module.Projective R B]
    (E : DerivedMoritaEquivalence R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology R ⟨E⟩ n

/-- Classical Morita equivalence between `R`-projective associative `R`-algebras preserves
algebraic Hochschild cohomology `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_isMoritaEquivalent
    (R : Type w) [CommRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Projective R A]
    {B : Type u'} [Ring B] [Algebra R B] [Module.Projective R B]
    (h : IsMoritaEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology R h.isDerivedMoritaEquivalent n

/-- Matrix Morita invariance of algebraic Hochschild cohomology: for any `R`-projective
associative `R`-algebra `A` and `m ≥ 1`, `HHⁿ(A, A)` and
`HHⁿ(Matrix (Fin m) (Fin m) A, Matrix (Fin m) (Fin m) A)` are `R`-linearly isomorphic. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_matrix
    (R : Type w) [CommRing R] (A : Type u) [Ring A] [Algebra R A] [Module.Projective R A]
    (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R]
      BimoduleCohomology R (Matrix (Fin m) (Fin m) A) (Matrix (Fin m) (Fin m) A) n) := by
  have : Module.Projective R (Matrix (Fin m) (Fin m) A) :=
    Module.Projective.of_equiv
      ((DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin m × Fin m ↦ A)).trans
        ((LinearEquiv.curry R A (Fin m) (Fin m)).trans (Matrix.ofLinearEquiv R)))
  exact rickard_derivedInvariant_hochschildBimoduleCohomology R
    (PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.matrix R A m) n

/-- Derived Morita equivalent `R`-projective `R`-algebras have equal `R`-module `finrank` of
`HHⁿ` in every degree `n`. -/
@[megatheorem_corollary]
theorem finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent_of_projective
    (R : Type w) [CommRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Projective R A]
    {B : Type u'} [Ring B] [Algebra R B] [Module.Projective R B]
    (h : IsDerivedMoritaEquivalent R A B) (n : ℕ) :
    Module.finrank R (BimoduleCohomology R A A n) =
      Module.finrank R (BimoduleCohomology R B B n) := by
  obtain ⟨e⟩ := rickard_derivedInvariant_hochschildBimoduleCohomology R h n
  exact e.finrank_eq

/-- Over a field `K`, every `K`-algebra is automatically `K`-projective, so any derived Morita
equivalence between `K`-algebras `A` and `B` yields `HHⁿ(A, A) ≃ₗ[K] HHⁿ(B, B)`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_isDerivedMoritaEquivalent_field
    (K : Type w) [Field K] {A : Type u} [Ring A] [Algebra K A]
    {B : Type u'} [Ring B] [Algebra K B]
    (h : IsDerivedMoritaEquivalent K A B) (n : ℕ) :
    Nonempty (BimoduleCohomology K A A n ≃ₗ[K] BimoduleCohomology K B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology K h n

/-- Over a field `K`, derived Morita equivalent `K`-algebras have equal Hochschild cohomology
dimensions `finrank_K HHⁿ(A, A) = finrank_K HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent
    (K : Type w) [Field K] {A : Type u} [Ring A] [Algebra K A]
    {B : Type u'} [Ring B] [Algebra K B]
    (h : IsDerivedMoritaEquivalent K A B) (n : ℕ) :
    Module.finrank K (BimoduleCohomology K A A n) =
      Module.finrank K (BimoduleCohomology K B B n) := by
  obtain ⟨e⟩ := nonempty_bimoduleCohomology_equiv_of_isDerivedMoritaEquivalent_field K h n
  exact e.finrank_eq

section DerivedLevels

variable (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- An `R`-linear triangulated equivalence `D(Mod-A) ≌ D(Mod-B)` between `R`-projective
`R`-algebras induces `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_isUnboundedDerivedEquivalent
    [Module.Projective R A] [Module.Projective R B]
    (h : IsUnboundedDerivedEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology R
    (TauCeti.isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h) n

/-- An `R`-linear triangulated equivalence `D^b(Mod-A) ≌ D^b(Mod-B)` between `R`-projective
`R`-algebras induces `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_isBoundedDerivedEquivalent
    [Module.Projective R A] [Module.Projective R B]
    (h : IsBoundedDerivedEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology R
    (TauCeti.isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h) n

/-- An `R`-linear triangulated equivalence `D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)` between left
Noetherian `R`-projective `R`-algebras induces `HHⁿ(A, A) ≃ₗ[R] HHⁿ(B, B)` in every degree `n`. -/
@[megatheorem_corollary]
theorem nonempty_bimoduleCohomology_equiv_of_isBoundedFgDerivedEquivalent
    [Module.Projective R A] [Module.Projective R B] [IsNoetherianRing A] [IsNoetherianRing B]
    (h : IsBoundedFgDerivedEquivalent R A B) (n : ℕ) :
    Nonempty (BimoduleCohomology R A A n ≃ₗ[R] BimoduleCohomology R B B n) :=
  rickard_derivedInvariant_hochschildBimoduleCohomology R
    (TauCeti.isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h) n

end DerivedLevels

section FieldDerivedLevels

variable (K : Type w) [Field K] {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- Over a field `K`, an unbounded derived equivalence `D(Mod-A) ≌ D(Mod-B)` preserves
`finrank_K HHⁿ(A, A)` in every degree `n`. -/
@[megatheorem_corollary]
theorem finrank_bimoduleCohomology_eq_of_isUnboundedDerivedEquivalent
    (h : IsUnboundedDerivedEquivalent K A B) (n : ℕ) :
    Module.finrank K (BimoduleCohomology K A A n) =
      Module.finrank K (BimoduleCohomology K B B n) :=
  finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K
    (TauCeti.isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h) n

/-- Over a field `K`, a bounded derived equivalence `D^b(Mod-A) ≌ D^b(Mod-B)` preserves
`finrank_K HHⁿ(A, A)` in every degree `n`. -/
@[megatheorem_corollary]
theorem finrank_bimoduleCohomology_eq_of_isBoundedDerivedEquivalent
    (h : IsBoundedDerivedEquivalent K A B) (n : ℕ) :
    Module.finrank K (BimoduleCohomology K A A n) =
      Module.finrank K (BimoduleCohomology K B B n) :=
  finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K
    (TauCeti.isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h) n

/-- Over a field `K`, a bounded finitely generated derived equivalence
`D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)` between left Noetherian `K`-algebras preserves
`finrank_K HHⁿ(A, A)` in every degree `n`. -/
@[megatheorem_corollary]
theorem finrank_bimoduleCohomology_eq_of_isBoundedFgDerivedEquivalent
    [IsNoetherianRing A] [IsNoetherianRing B]
    (h : IsBoundedFgDerivedEquivalent K A B) (n : ℕ) :
    Module.finrank K (BimoduleCohomology K A A n) =
      Module.finrank K (BimoduleCohomology K B B n) :=
  finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K
    (TauCeti.isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h) n

end FieldDerivedLevels

end MegatheoremCorollaries

end PaperLib.HochschildCohomology

end
