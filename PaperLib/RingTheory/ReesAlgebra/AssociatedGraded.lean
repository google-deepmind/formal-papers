/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Associated Graded Isomorphism, Fiber Cones, and Analytic Spread of Rees Algebras

For ideals `I` and `J` of a commutative ring `R`, this module characterizes the extended scalar
ideal `J.map (algebraMap R (reesAlgebra I))` coefficientwise inside `reesAlgebra I`, supplements
`TauCeti.RingTheory.ReesAlgebra.AssociatedGraded`'s `reesAlgebra.toAssociatedGraded` and
`Ideal.ReesQuotient.equivAssociatedGraded` with naturality, support-sum expansion, base-change
algebra isomorphism, finite-type, and Noetherian permanence results, and develops fiber cones
`reesAlgebra.FiberCone I J`. Over a local ring `R`, it defines the special fiber ring
`Ideal.SpecialFiberRing I` and the analytic spread `Ideal.analyticSpread I`, proving
`(⊥ : Ideal R).analyticSpread = 0`.

## Main declarations

* `reesAlgebra.mem_map_algebraMap_iff`, `reesAlgebra.monomial_mem_map_algebraMap_iff`,
  `reesAlgebra.monomialDegreeOne_mem_map_algebraMap_iff`,
  `reesAlgebra.algebraMap_mem_map_algebraMap_iff`: coefficient characterization of extended scalar
  ideals `J.map (algebraMap R (reesAlgebra I))`.
* `reesAlgebra.toAssociatedGraded_eq_sum_support`,
  `reesAlgebra.toAssociatedGraded_monomialDegreeOne`,
  `reesAlgebra.associatedGraded_map_comp_toAssociatedGraded`: support-sum expansion, degree-one
  evaluation, and naturality for `reesAlgebra.toAssociatedGraded`.
* `reesAlgebra.tensorQuotientEquivAssociatedGraded`,
  `Ideal.AssociatedGraded.finiteType_quotient_of_fg`,
  `Ideal.AssociatedGraded.isNoetherianRing_of_fg`: associated graded base-change `(R ⧸ I)`-algebra
  isomorphism, finite-type generation over `R ⧸ I`, and Noetherianity.
* `reesAlgebra.FiberCone`, `reesAlgebra.FiberCone.mk`, `reesAlgebra.FiberCone.quotientEquiv`,
  `reesAlgebra.tensorQuotientEquivFiberCone`, `reesAlgebra.fiberConeSelfEquivAssociatedGraded`,
  `reesAlgebra.FiberCone.finiteType_of_fg`, `reesAlgebra.FiberCone.isNoetherianRing_of_fg`,
  `reesAlgebra.FiberCone.mapOfLe`, `reesAlgebra.fiberConeBotEquiv`, `Ideal.SpecialFiberRing`,
  `Ideal.analyticSpread`, `Ideal.analyticSpread_bot`: fiber cones modulo `J`, functoriality along
  subideals, special fiber rings over local rings, and analytic spread.
-/

public section

open Polynomial TensorProduct DirectSum

/-! ### Extended scalar ideals and the associated graded isomorphism -/

section AssociatedGradedIso

namespace reesAlgebra

variable {R : Type*} [CommRing R]

/-- Coefficient characterization of extended scalar ideals in `reesAlgebra I`: an element
`f : reesAlgebra I` belongs to `J.map (algebraMap R (reesAlgebra I))` if and only if
`(f : R[X]).coeff n ∈ J * I ^ n` for every `n : ℕ`. -/
theorem mem_map_algebraMap_iff (I J : Ideal R) (f : reesAlgebra I) :
    f ∈ J.map (algebraMap R (reesAlgebra I)) ↔ ∀ n : ℕ, (f : R[X]).coeff n ∈ J * I ^ n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at h
    induction h using Submodule.smul_induction_on' with
    | smul r hr m _ =>
      simpa only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using
        Ideal.mul_mem_mul hr ((mem_reesAlgebra_iff I _).mp m.property n)
    | add x _ y _ hx hy =>
      simpa only [Subalgebra.coe_add, coeff_add] using (J * I ^ n).add_mem hx hy
  · rw [reesAlgebra.as_sum_support f]
    refine Ideal.sum_mem _ fun n _ ↦ ?_
    have hmon {r : R} (hr : r ∈ J * I ^ n) :
        (⟨monomial n r, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hr)⟩ : reesAlgebra I) ∈
          J.map (algebraMap R (reesAlgebra I)) := by
      induction hr using Submodule.mul_induction_on' with
      | mem_mul_mem s hs t ht =>
        simp_rw [← smul_eq_mul s t, ← smul_monomial,
          ← SetLike.mk_smul_mk (hx := reesAlgebra.monomial_mem.mpr ht), Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hs)
      | add x hJx y hJy hx hy =>
        have hadd :
            (⟨monomial n (x + y), reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right
              ((J * I ^ n).add_mem hJx hJy))⟩ : reesAlgebra I) =
            ⟨monomial n x, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hJx)⟩ +
            ⟨monomial n y, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hJy)⟩ :=
          Subtype.ext (by rw [Subalgebra.coe_add]; exact map_add (monomial n) x y)
        rw [hadd]
        exact (J.map (algebraMap R (reesAlgebra I))).add_mem hx hy
    exact hmon (h n)

@[simp, grind =]
theorem monomial_mem_map_algebraMap_iff {I : Ideal R} (J : Ideal R) {n : ℕ} {r : R}
    (hr : monomial n r ∈ reesAlgebra I) :
    (⟨monomial n r, hr⟩ : reesAlgebra I) ∈
      J.map (algebraMap R (reesAlgebra I)) ↔ r ∈ J * I ^ n := by
  rw [mem_map_algebraMap_iff]
  refine ⟨fun h ↦ by simpa only [coeff_monomial_same] using h n, fun h m ↦ ?_⟩
  rcases eq_or_ne n m with rfl | hnm
  · simpa only [coeff_monomial_same] using h
  · change (monomial n r).coeff m ∈ J * I ^ m
    rw [coeff_monomial_of_ne r hnm.symm]
    exact (J * I ^ m).zero_mem

@[simp, grind =]
theorem monomialDegreeOne_mem_map_algebraMap_iff {I : Ideal R} (J : Ideal R) {a : R}
    (ha : a ∈ I) :
    monomialDegreeOne ha ∈ J.map (algebraMap R (reesAlgebra I)) ↔ a ∈ J * I := by
  have heq : monomialDegreeOne ha =
      ⟨monomial 1 a, reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using ha)⟩ :=
    Subtype.ext (coe_monomialDegreeOne ha)
  rw [heq, monomial_mem_map_algebraMap_iff, pow_one]

@[simp]
theorem algebraMap_mem_map_algebraMap_iff (I J : Ideal R) (r : R) :
    algebraMap R (reesAlgebra I) r ∈ J.map (algebraMap R (reesAlgebra I)) ↔ r ∈ J := by
  rw [mem_map_algebraMap_iff]
  refine ⟨fun h ↦ ?_, fun hr n ↦ ?_⟩
  · have h0 := h 0
    rwa [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_zero, pow_zero,
      Ideal.one_eq_top, Ideal.mul_top] at h0
  · rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · rwa [coeff_C_zero, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    · rw [coeff_C_of_ne_zero hn]
      exact (J * I ^ n).zero_mem

/-- Explicit sum expansion of `reesAlgebra.toAssociatedGraded` over polynomial support. -/
theorem toAssociatedGraded_eq_sum_support (I : Ideal R) (f : reesAlgebra I) :
    toAssociatedGraded I f =
      ∑ n ∈ (f : R[X]).support,
        Ideal.AssociatedGraded.mk I n ⟨(f : R[X]).coeff n,
            (mem_reesAlgebra_iff I _).mp f.property n⟩ := by
  conv_lhs => rw [reesAlgebra.as_sum_support f]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    toAssociatedGraded_monomial ((mem_reesAlgebra_iff I _).mp f.property n)

@[simp, grind =]
theorem toAssociatedGraded_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    toAssociatedGraded I (monomialDegreeOne ha) =
      Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa only [pow_one] using ha⟩ := by
  have ha1 : a ∈ I ^ 1 := by simpa only [pow_one] using ha
  have heq : monomialDegreeOne ha = ⟨monomial 1 a, reesAlgebra.monomial_mem.mpr ha1⟩ :=
    Subtype.ext (coe_monomialDegreeOne ha)
  rw [heq, toAssociatedGraded_monomial ha1]

section Naturality

variable {S : Type*} [CommRing S]

/-- Naturality of `reesAlgebra.toAssociatedGraded` with respect to ideal-compatible ring
homomorphisms: `Ideal.AssociatedGraded.map φ h` intertwines `toAssociatedGraded` with
`reesAlgebra.mapRingHom φ h`. -/
theorem associatedGraded_map_comp_toAssociatedGraded {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (h : I ≤ J.comap φ) :
    (Ideal.AssociatedGraded.map φ h).comp (toAssociatedGraded I).toRingHom =
      (toAssociatedGraded J).toRingHom.comp (mapRingHom φ h) := by
  refine RingHom.ext fun f ↦ ?_
  rw [reesAlgebra.as_sum_support f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfn : (f : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp f.property n
  have hfn' : φ ((f : R[X]).coeff n) ∈ J ^ n := Ideal.map_mem_pow_of_le_comap φ h hfn
  have hmon : mapRingHom φ h ⟨monomial n ((f : R[X]).coeff n), reesAlgebra.monomial_mem.mpr hfn⟩ =
      ⟨monomial n (φ ((f : R[X]).coeff n)), reesAlgebra.monomial_mem.mpr hfn'⟩ :=
    Subtype.ext ((coe_mapRingHom_apply φ h _).trans (Polynomial.map_monomial φ))
  change Ideal.AssociatedGraded.map φ h
      (toAssociatedGraded I ⟨monomial n ((f : R[X]).coeff n), reesAlgebra.monomial_mem.mpr hfn⟩) =
    toAssociatedGraded J
      (mapRingHom φ h ⟨monomial n ((f : R[X]).coeff n), reesAlgebra.monomial_mem.mpr hfn⟩)
  rw [toAssociatedGraded_monomial hfn, Ideal.AssociatedGraded.map_mk, hmon,
    toAssociatedGraded_monomial hfn']

end Naturality

private lemma quotTensor_tmul_eq_smul {J : Ideal R} {A : Type*} [CommRing A] [Algebra R A]
    (q : R ⧸ J) (a : A) : q ⊗ₜ[R] a = q • (1 ⊗ₜ[R] a) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Canonical `(R ⧸ I)`-algebra base-change isomorphism
`((R ⧸ I) ⊗[R] reesAlgebra I) ≃ₐ[R ⧸ I] I.AssociatedGraded`. -/
noncomputable def tensorQuotientEquivAssociatedGraded (I : Ideal R) :
    ((R ⧸ I) ⊗[R] reesAlgebra I) ≃ₐ[R ⧸ I] I.AssociatedGraded :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) I).symm.trans
    (Ideal.ReesQuotient.equivAssociatedGraded I)

theorem tensorQuotientEquivAssociatedGraded_def (I : Ideal R) :
    tensorQuotientEquivAssociatedGraded I =
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) I).symm.trans
        (Ideal.ReesQuotient.equivAssociatedGraded I) := (rfl)

@[simp, grind =]
theorem tensorQuotientEquivAssociatedGraded_tmul (I : Ideal R) (q : R ⧸ I) (f : reesAlgebra I) :
    tensorQuotientEquivAssociatedGraded I (q ⊗ₜ[R] f) = q • toAssociatedGraded I f := by
  rw [quotTensor_tmul_eq_smul, map_smul, tensorQuotientEquivAssociatedGraded_def,
    AlgEquiv.trans_apply]
  have h1 : (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) I).symm
      (1 ⊗ₜ[R] f) = Ideal.Quotient.mk _ f := by
    apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) I).injective
    simp
  rw [h1, Ideal.ReesQuotient.equivAssociatedGraded_quotientMk]

@[simp, grind =]
theorem tensorQuotientEquivAssociatedGraded_symm_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (tensorQuotientEquivAssociatedGraded I).symm (Ideal.AssociatedGraded.mk I n x) =
      1 ⊗ₜ[R] ⟨monomial n x.val, reesAlgebra.monomial_mem.mpr x.property⟩ := by
  apply (tensorQuotientEquivAssociatedGraded I).injective
  rw [AlgEquiv.apply_symm_apply, tensorQuotientEquivAssociatedGraded_tmul, one_smul,
    toAssociatedGraded_monomial x.property]

end reesAlgebra

namespace Ideal.AssociatedGraded

variable {R : Type*} [CommRing R]

/-- When `I : Ideal R` is finitely generated, `I.AssociatedGraded` is a finitely generated
`(R ⧸ I)`-algebra. -/
theorem finiteType_quotient_of_fg {I : Ideal R} (hI : I.FG) :
    Algebra.FiniteType (R ⧸ I) I.AssociatedGraded :=
  Algebra.FiniteType.equiv (Ideal.ReesQuotient.finiteType_of_fg I hI)
    (Ideal.ReesQuotient.equivAssociatedGraded I)

/-- When `I : Ideal R` is finitely generated and `R ⧸ I` is Noetherian, `I.AssociatedGraded` is a
Noetherian ring. -/
theorem isNoetherianRing_of_fg {I : Ideal R} [IsNoetherianRing (R ⧸ I)] (hI : I.FG) :
    IsNoetherianRing I.AssociatedGraded := by
  have := finiteType_quotient_of_fg hI
  exact Algebra.FiniteType.isNoetherianRing (R ⧸ I) I.AssociatedGraded

end Ideal.AssociatedGraded

end AssociatedGradedIso

/-! ### Fiber cones, special fiber ring, and analytic spread -/

section FiberCones

namespace reesAlgebra

variable {R : Type*} [CommRing R]

/-- The fiber cone `reesAlgebra I ⧸ J.map (algebraMap R (reesAlgebra I))` of an ideal `I` modulo
an ideal `J`, equipped with its canonical commutative ring, `R`-algebra, and `(R ⧸ J)`-algebra
structures. -/
@[expose] def FiberCone (I J : Ideal R) : Type _ :=
  reesAlgebra I ⧸ J.map (algebraMap R (reesAlgebra I))

/-- Canonical commutative ring structure on `FiberCone I J`. -/
noncomputable instance instCommRingFiberCone (I J : Ideal R) : CommRing (FiberCone I J) :=
  Ideal.Quotient.commRing (J.map (algebraMap R (reesAlgebra I)))

/-- Canonical `Inhabited` instance on `FiberCone I J`. -/
noncomputable instance instInhabitedFiberCone (I J : Ideal R) : Inhabited (FiberCone I J) := ⟨0⟩

/-- Canonical `R`-algebra structure on `FiberCone I J`. -/
noncomputable instance instAlgebraFiberCone (I J : Ideal R) : Algebra R (FiberCone I J) :=
  RingHom.toAlgebra
    { toFun r := Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))
        (algebraMap R (reesAlgebra I) r)
      map_one' := by
        change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra I) 1) = 1
        rw [map_one, map_one]
      map_mul' x y := by
        change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra I) (x * y)) = _
        rw [map_mul]
        exact map_mul (Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))) _ _
      map_zero' := by
        change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra I) 0) = 0
        rw [map_zero, map_zero]
      map_add' x y := by
        change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra I) (x + y)) = _
        rw [map_add]
        exact map_add (Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))) _ _ }

/-- Canonical `(R ⧸ J)`-algebra structure on `FiberCone I J`. -/
noncomputable instance instAlgebraQuotientFiberCone (I J : Ideal R) :
    Algebra (R ⧸ J) (FiberCone I J) :=
  (Ideal.Quotient.lift J (algebraMap R (FiberCone I J)) fun r hr ↦ by
    change Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))
      (algebraMap R (reesAlgebra I) r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr).toAlgebra

/-- Scalar-tower compatibility `IsScalarTower R (R ⧸ J) (FiberCone I J)`. -/
instance instIsScalarTowerFiberCone (I J : Ideal R) :
    IsScalarTower R (R ⧸ J) (FiberCone I J) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The canonical surjective `R`-algebra quotient projection
`reesAlgebra I →ₐ[R] FiberCone I J`. -/
@[expose] noncomputable def FiberCone.mk (I J : Ideal R) : reesAlgebra I →ₐ[R] FiberCone I J where
  toFun := Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))
  map_one' := rfl
  map_mul' x y := map_mul (Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))) x y
  map_zero' := rfl
  map_add' x y := map_add (Ideal.Quotient.mk (J.map (algebraMap R (reesAlgebra I)))) x y
  commutes' _ := rfl

/-- `FiberCone.mk I J` is surjective. -/
theorem FiberCone.mk_surjective (I J : Ideal R) : Function.Surjective (FiberCone.mk I J) :=
  fun y ↦ Ideal.Quotient.mk_surjective y

@[simp]
theorem FiberCone.algebraMap_quotient_mk (I J : Ideal R) (r : R) :
    algebraMap (R ⧸ J) (FiberCone I J) (Ideal.Quotient.mk J r) =
      algebraMap R (FiberCone I J) r :=
  (rfl)

@[simp, grind =]
theorem FiberCone.mk_eq_zero_iff (I J : Ideal R) (f : reesAlgebra I) :
    FiberCone.mk I J f = 0 ↔ f ∈ J.map (algebraMap R (reesAlgebra I)) := by
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Equality of classes under `FiberCone.mk I J` holds if and only if their difference belongs to
the extended scalar ideal `J.map (algebraMap R (reesAlgebra I))`. -/
theorem FiberCone.mk_eq_mk_iff (I J : Ideal R) (f g : reesAlgebra I) :
    FiberCone.mk I J f = FiberCone.mk I J g ↔ f - g ∈ J.map (algebraMap R (reesAlgebra I)) := by
  rw [← sub_eq_zero, ← map_sub, FiberCone.mk_eq_zero_iff]

/-- The kernel of `FiberCone.mk I J` as a ring homomorphism is the extended scalar ideal
`J.map (algebraMap R (reesAlgebra I))`. -/
@[simp]
theorem FiberCone.ker_mk (I J : Ideal R) :
    RingHom.ker (FiberCone.mk I J : reesAlgebra I →+* FiberCone I J) =
      J.map (algebraMap R (reesAlgebra I)) := by
  ext f
  exact FiberCone.mk_eq_zero_iff I J f

/-- Canonical `(R ⧸ J)`-algebra identification
`(reesAlgebra I ⧸ J.map (algebraMap R (reesAlgebra I))) ≃ₐ[R ⧸ J] FiberCone I J`. -/
noncomputable def FiberCone.quotientEquiv (I J : Ideal R) :
    (reesAlgebra I ⧸ J.map (algebraMap R (reesAlgebra I))) ≃ₐ[R ⧸ J] FiberCone I J :=
  AlgEquiv.ofCommutes (e :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_mul]
        exact (FiberCone.mk I J).map_mul a b
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add]
        exact (FiberCone.mk I J).map_add a b })
    (fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl)

@[simp, grind =]
theorem FiberCone.quotientEquiv_mk (I J : Ideal R) (f : reesAlgebra I) :
    FiberCone.quotientEquiv I J (Ideal.Quotient.mk _ f) = FiberCone.mk I J f :=
  (rfl)

@[simp, grind =]
theorem FiberCone.quotientEquiv_symm_mk (I J : Ideal R) (f : reesAlgebra I) :
    (FiberCone.quotientEquiv I J).symm (FiberCone.mk I J f) = Ideal.Quotient.mk _ f :=
  (rfl)

/-- Canonical `(R ⧸ J)`-algebra isomorphism `((R ⧸ J) ⊗[R] reesAlgebra I) ≃ₐ[R ⧸ J] FiberCone I J`.
-/
noncomputable def tensorQuotientEquivFiberCone (I J : Ideal R) :
    ((R ⧸ J) ⊗[R] reesAlgebra I) ≃ₐ[R ⧸ J] FiberCone I J :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) J).symm.trans
    (FiberCone.quotientEquiv I J)

theorem tensorQuotientEquivFiberCone_def (I J : Ideal R) :
    tensorQuotientEquivFiberCone I J =
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) J).symm.trans
        (FiberCone.quotientEquiv I J) := (rfl)

@[simp, grind =]
theorem tensorQuotientEquivFiberCone_tmul (I J : Ideal R) (q : R ⧸ J) (f : reesAlgebra I) :
    tensorQuotientEquivFiberCone I J (q ⊗ₜ[R] f) = q • FiberCone.mk I J f := by
  rw [quotTensor_tmul_eq_smul, map_smul]
  congr 1
  apply (tensorQuotientEquivFiberCone I J).symm.injective
  simp [tensorQuotientEquivFiberCone_def]

@[simp, grind =]
theorem tensorQuotientEquivFiberCone_symm_mk (I J : Ideal R) (f : reesAlgebra I) :
    (tensorQuotientEquivFiberCone I J).symm (FiberCone.mk I J f) = 1 ⊗ₜ[R] f :=
  (rfl)

/-- Canonical `(R ⧸ I)`-algebra isomorphism `FiberCone I I ≃ₐ[R ⧸ I] I.AssociatedGraded`
identifying the diagonal fiber cone with the associated graded ring. -/
noncomputable def fiberConeSelfEquivAssociatedGraded (I : Ideal R) :
    FiberCone I I ≃ₐ[R ⧸ I] I.AssociatedGraded :=
  (FiberCone.quotientEquiv I I).symm.trans (Ideal.ReesQuotient.equivAssociatedGraded I)

theorem fiberConeSelfEquivAssociatedGraded_def (I : Ideal R) :
    fiberConeSelfEquivAssociatedGraded I =
      (FiberCone.quotientEquiv I I).symm.trans (Ideal.ReesQuotient.equivAssociatedGraded I) :=
  (rfl)

@[simp, grind =]
theorem fiberConeSelfEquivAssociatedGraded_mk (I : Ideal R) (f : reesAlgebra I) :
    fiberConeSelfEquivAssociatedGraded I (FiberCone.mk I I f) = toAssociatedGraded I f :=
  Ideal.ReesQuotient.equivAssociatedGraded_quotientMk f

@[simp, grind =]
theorem fiberConeSelfEquivAssociatedGraded_symm_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (fiberConeSelfEquivAssociatedGraded I).symm (Ideal.AssociatedGraded.mk I n x) =
      FiberCone.mk I I ⟨monomial n x.val, reesAlgebra.monomial_mem.mpr x.property⟩ := by
  apply (fiberConeSelfEquivAssociatedGraded I).injective
  rw [AlgEquiv.apply_symm_apply, fiberConeSelfEquivAssociatedGraded_mk,
    toAssociatedGraded_monomial x.property]

/-- When `I : Ideal R` is finitely generated, `FiberCone I J` is a finitely generated
`(R ⧸ J)`-algebra. -/
theorem FiberCone.finiteType_of_fg {I : Ideal R} (hI : I.FG) (J : Ideal R) :
    Algebra.FiniteType (R ⧸ J) (FiberCone I J) := by
  have hft : Algebra.FiniteType R (reesAlgebra I) := reesAlgebra.finiteType_of_fg hI
  have hbc : Algebra.FiniteType (R ⧸ J) ((R ⧸ J) ⊗[R] reesAlgebra I) := hft.baseChange (R ⧸ J)
  exact Algebra.FiniteType.equiv hbc (tensorQuotientEquivFiberCone I J)

/-- When `I : Ideal R` is finitely generated and `R ⧸ J` is Noetherian, `FiberCone I J` is a
Noetherian ring. -/
theorem FiberCone.isNoetherianRing_of_fg {I : Ideal R} (J : Ideal R) [IsNoetherianRing (R ⧸ J)]
    (hI : I.FG) : IsNoetherianRing (FiberCone I J) := by
  have := FiberCone.finiteType_of_fg hI J
  exact Algebra.FiniteType.isNoetherianRing (R ⧸ J) (FiberCone I J)

/-- Scalar ideal compatibility for `reesAlgebra.inclusionAlgHom`: extending `J` to `reesAlgebra K`
lands in the preimage of `J` extended to `reesAlgebra I`. -/
theorem map_algebraMap_le_comap_inclusionAlgHom {K I : Ideal R} (hKI : K ≤ I) (J : Ideal R) :
    J.map (algebraMap R (reesAlgebra K)) ≤
      (J.map (algebraMap R (reesAlgebra I))).comap (inclusionAlgHom hKI) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  change inclusionAlgHom hKI (algebraMap R (reesAlgebra K) r) ∈
    J.map (algebraMap R (reesAlgebra I))
  rw [AlgHom.commutes]
  exact Ideal.mem_map_of_mem _ hr

/-- Canonical `(R ⧸ J)`-algebra homomorphism `FiberCone K J →ₐ[R ⧸ J] FiberCone I J` induced by
`K ≤ I` via `reesAlgebra.inclusionAlgHom`. -/
noncomputable def FiberCone.mapOfLe {K I : Ideal R} (hKI : K ≤ I) (J : Ideal R) :
    FiberCone K J →ₐ[R ⧸ J] FiberCone I J :=
  ((FiberCone.quotientEquiv I J).toAlgHom.comp
    (AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Ideal.quotientMapₐ (J.map (algebraMap R (reesAlgebra I))) (inclusionAlgHom hKI)
        (map_algebraMap_le_comap_inclusionAlgHom hKI J)))).comp
    (FiberCone.quotientEquiv K J).symm.toAlgHom

theorem FiberCone.mapOfLe_def {K I : Ideal R} (hKI : K ≤ I) (J : Ideal R) :
    FiberCone.mapOfLe hKI J =
      ((FiberCone.quotientEquiv I J).toAlgHom.comp
        (AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
          (Ideal.quotientMapₐ (J.map (algebraMap R (reesAlgebra I))) (inclusionAlgHom hKI)
            (map_algebraMap_le_comap_inclusionAlgHom hKI J)))).comp
        (FiberCone.quotientEquiv K J).symm.toAlgHom := (rfl)

@[simp, grind =]
theorem FiberCone.mapOfLe_mk {K I : Ideal R} (hKI : K ≤ I) (J : Ideal R) (f : reesAlgebra K) :
    FiberCone.mapOfLe hKI J (FiberCone.mk K J f) =
      FiberCone.mk I J (inclusionAlgHom hKI f) :=
  (rfl)

@[simp]
theorem FiberCone.mapOfLe_refl (I J : Ideal R) :
    FiberCone.mapOfLe (le_refl I) J = AlgHom.id (R ⧸ J) (FiberCone I J) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := FiberCone.mk_surjective I J x
  simp only [FiberCone.mapOfLe_mk, inclusionAlgHom_refl, AlgHom.id_apply]

/-- Functoriality of `FiberCone.mapOfLe` under composition of ideal inclusions `L ≤ K ≤ I`. -/
theorem FiberCone.mapOfLe_comp {L K I : Ideal R} (hLK : L ≤ K) (hKI : K ≤ I) (J : Ideal R) :
    (FiberCone.mapOfLe hKI J).comp (FiberCone.mapOfLe hLK J) =
      FiberCone.mapOfLe (hLK.trans hKI) J := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := FiberCone.mk_surjective L J x
  rw [AlgHom.comp_apply, FiberCone.mapOfLe_mk, FiberCone.mapOfLe_mk, FiberCone.mapOfLe_mk,
    ← AlgHom.comp_apply (inclusionAlgHom hKI), inclusionAlgHom_comp]

/-- The fiber cone `FiberCone (⊥ : Ideal R) J` of the zero ideal modulo `J` is canonically
isomorphic as an `(R ⧸ J)`-algebra to `R ⧸ J`. -/
noncomputable def fiberConeBotEquiv (J : Ideal R) :
    FiberCone (⊥ : Ideal R) J ≃ₐ[R ⧸ J] R ⧸ J :=
  (tensorQuotientEquivFiberCone (⊥ : Ideal R) J).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (botEquiv R)).trans
      (Algebra.TensorProduct.rid R (R ⧸ J) (R ⧸ J)))

theorem fiberConeBotEquiv_def (J : Ideal R) :
    fiberConeBotEquiv J =
      (tensorQuotientEquivFiberCone (⊥ : Ideal R) J).symm.trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl (botEquiv R)).trans
          (Algebra.TensorProduct.rid R (R ⧸ J) (R ⧸ J))) := (rfl)

@[simp, grind =]
theorem fiberConeBotEquiv_mk (J : Ideal R) (f : reesAlgebra (⊥ : Ideal R)) :
    fiberConeBotEquiv J (FiberCone.mk (⊥ : Ideal R) J f) =
      Ideal.Quotient.mk J ((f : R[X]).coeff 0) := by
  have hf : f = algebraMap R (reesAlgebra (⊥ : Ideal R)) ((f : R[X]).coeff 0) := by
    rw [← botEquiv_symm_apply, ← botEquiv_apply, AlgEquiv.symm_apply_apply]
  conv_lhs => rw [hf]
  rw [AlgHom.commutes, ← FiberCone.algebraMap_quotient_mk, AlgEquiv.commutes]
  rfl

@[simp, grind =]
theorem fiberConeBotEquiv_symm_mk (J : Ideal R) (r : R) :
    (fiberConeBotEquiv J).symm (Ideal.Quotient.mk J r) =
      FiberCone.mk (⊥ : Ideal R) J (algebraMap R (reesAlgebra (⊥ : Ideal R)) r) := by
  apply (fiberConeBotEquiv J).injective
  rw [AlgEquiv.apply_symm_apply, fiberConeBotEquiv_mk, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_eq, coeff_C_zero]

end reesAlgebra

namespace Ideal

section LocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The special fiber ring `reesAlgebra.FiberCone I (IsLocalRing.maximalIdeal R)` of an ideal `I`
over a local ring `R`. -/
abbrev SpecialFiberRing (I : Ideal R) : Type _ :=
  reesAlgebra.FiberCone I (IsLocalRing.maximalIdeal R)

/-- Canonical algebra structure over `IsLocalRing.ResidueField R` on `I.SpecialFiberRing`. -/
noncomputable instance instAlgebraResidueFieldSpecialFiberRing (I : Ideal R) :
    Algebra (IsLocalRing.ResidueField R) I.SpecialFiberRing :=
  inferInstanceAs (Algebra (R ⧸ IsLocalRing.maximalIdeal R)
    (reesAlgebra.FiberCone I (IsLocalRing.maximalIdeal R)))

/-- Scalar-tower compatibility `IsScalarTower R (IsLocalRing.ResidueField R) I.SpecialFiberRing`. -/
instance instIsScalarTowerResidueFieldSpecialFiberRing (I : Ideal R) :
    IsScalarTower R (IsLocalRing.ResidueField R) I.SpecialFiberRing :=
  inferInstanceAs (IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R)
    (reesAlgebra.FiberCone I (IsLocalRing.maximalIdeal R)))

/-- When `I` is finitely generated over a local ring `R`, `I.SpecialFiberRing` is of finite type
over `IsLocalRing.ResidueField R`. -/
theorem SpecialFiberRing.finiteType_of_fg {I : Ideal R} (hI : I.FG) :
    Algebra.FiniteType (IsLocalRing.ResidueField R) I.SpecialFiberRing :=
  reesAlgebra.FiberCone.finiteType_of_fg hI (IsLocalRing.maximalIdeal R)

/-- When `I` is finitely generated over a local ring `R`, `I.SpecialFiberRing` is a Noetherian
ring. -/
theorem SpecialFiberRing.isNoetherianRing_of_fg {I : Ideal R} (hI : I.FG) :
    IsNoetherianRing I.SpecialFiberRing := by
  have : IsNoetherianRing (R ⧸ IsLocalRing.maximalIdeal R) :=
    inferInstanceAs (IsNoetherianRing (IsLocalRing.ResidueField R))
  exact reesAlgebra.FiberCone.isNoetherianRing_of_fg (IsLocalRing.maximalIdeal R) hI

/-- The analytic spread `ringKrullDim I.SpecialFiberRing` of an ideal `I` in a local ring `R`,
taking values in `WithBot ℕ∞`. -/
noncomputable def analyticSpread (I : Ideal R) : WithBot ℕ∞ :=
  ringKrullDim I.SpecialFiberRing

theorem analyticSpread_def (I : Ideal R) :
    I.analyticSpread = ringKrullDim I.SpecialFiberRing := (rfl)

/-- Over a local ring `R`, the analytic spread of the zero ideal `⊥` is `0`. -/
@[simp, grind =]
theorem analyticSpread_bot : (⊥ : Ideal R).analyticSpread = 0 := by
  rw [analyticSpread_def,
    ringKrullDim_eq_of_ringEquiv
      (reesAlgebra.fiberConeBotEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv]
  exact ringKrullDim_eq_zero_of_field (F := IsLocalRing.ResidueField R)

end LocalRing

end Ideal

end FiberCones
