/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.RingTheory.ReesAlgebra.Grading

import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-!
# Symmetric Presentations and Ideals of Linear Type

Viewing an ideal `I` of a commutative ring `R` as an `R`-module, the universal property of
`SymmetricAlgebra R I` yields a canonical `ℕ`-graded `R`-algebra surjection onto `reesAlgebra I`.
An ideal `I` is *of linear type* (`Ideal.IsLinearType I`) if this homomorphism is injective
(equivalently, bijective). This module establishes:

1. **Canonical symmetric-to-Rees presentation and ideals of linear type**:
   `reesAlgebra.powEquivGrade`, `reesAlgebra.gradeOneEquiv`, `reesAlgebra.degreeOneToGrade`,
   `reesAlgebra.degreeOneLinearMap`, `reesAlgebra.fromSymmetricAlgebra`,
   `reesAlgebra.fromSymmetricAlgebraGraded`, `reesAlgebra.torsionIdeal`, `Ideal.IsLinearType`, and
   `reesAlgebra.equivOfIsLinearType`.
2. **Low-degree bijectivity and Micali's polynomial linear-syzygy criterion**:
   surjectivity of `reesAlgebra.fromSymmetricAlgebra`, low-degree `R`-linear isomorphisms
   `reesAlgebra.fromSymmetricAlgebraGradeZeroEquiv` and
   `reesAlgebra.fromSymmetricAlgebraGradeOneEquiv`, vanishing of degree-`0` and degree-`1`
   homogeneous projections on `reesAlgebra.torsionIdeal`, polynomial evaluation
   `reesAlgebra.mvPolynomialEval`, the linear-syzygy ideal `reesAlgebra.linearSyzygyIdeal`,
   `(MvPolynomial Λ R ⧸ linearSyzygyIdeal s hs) ≃ₐ[R] SymmetricAlgebra R I`, and Micali's criterion
   `Ideal.isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal`.
3. **Flat ascent, faithfully flat descent, and localness**:
   `Ideal.IsLinearType.map_of_flat`, `Ideal.IsLinearType.of_faithfullyFlat`,
   `Ideal.isLinearType_map_iff_of_faithfullyFlat`,
   `Ideal.isLinearType_iff_forall_isPrime_localization`, and
   `Ideal.isLinearType_iff_forall_isMaximal_localization`.

## Main declarations

* `reesAlgebra.powEquivGrade`, `reesAlgebra.gradeOneEquiv`, `reesAlgebra.degreeOneToGrade`,
  `reesAlgebra.degreeOneLinearMap`, `reesAlgebra.fromSymmetricAlgebra`,
  `reesAlgebra.fromSymmetricAlgebraGraded`, `reesAlgebra.torsionIdeal`.
* `Ideal.IsLinearType`, `Ideal.isLinearType_iff`, `Ideal.isLinearType_iff_bijective`,
  `Ideal.isLinearType_iff_torsionIdeal_eq_bot`, `Ideal.isLinearType_iff_isSymmetricAlgebra`,
  `reesAlgebra.equivOfIsLinearType`.
* `reesAlgebra.fromSymmetricAlgebra_surjective`, `reesAlgebra.fromSymmetricAlgebraGrade`,
  `reesAlgebra.fromSymmetricAlgebraGradeZeroEquiv`,
  `reesAlgebra.fromSymmetricAlgebraGradeOneEquiv`, `reesAlgebra.decompose_torsionIdeal_zero`,
  `reesAlgebra.decompose_torsionIdeal_one`.
* `reesAlgebra.mvPolynomialEval`, `reesAlgebra.linearSyzygyIdeal`,
  `reesAlgebra.mvPolynomialToSymmetric`, `reesAlgebra.quotientLinearSyzygyEquiv`,
  `Ideal.isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal`.
* `Ideal.IsLinearType.map_of_flat`, `Ideal.IsLinearType.of_faithfullyFlat`,
  `Ideal.isLinearType_map_iff_of_faithfullyFlat`,
  `Ideal.isLinearType_iff_forall_isPrime_localization`,
  `Ideal.isLinearType_iff_forall_isMaximal_localization`.
-/

public section

open Polynomial DirectSum
open scoped TensorProduct

namespace reesAlgebra

section DegreeMapsAndPresentation

variable {R : Type*} [CommRing R]

/-- Canonical `R`-linear isomorphism `↥(I ^ n) ≃ₗ[R] reesAlgebra.grade I n` sending `a ∈ I ^ n` to
`monomial n a` with inverse extracting the `n`-th polynomial coefficient. -/
noncomputable def powEquivGrade (I : Ideal R) (n : ℕ) : ↥(I ^ n) ≃ₗ[R] grade I n where
  toFun a := ⟨⟨monomial n a.val, monomial_mem.mpr a.property⟩, monomial_mem_grade a.property⟩
  invFun f := ⟨((f : reesAlgebra I) : R[X]).coeff n,
    (mem_reesAlgebra_iff I f.val.val).mp f.val.property n⟩
  left_inv a := Subtype.ext (coeff_monomial_same n a.val)
  right_inv f := Subtype.ext (Subtype.ext (mem_grade_iff_monomial_coeff.mp f.property))
  map_add' a b := Subtype.ext (Subtype.ext (map_add (monomial n) a.val b.val))
  map_smul' r a := Subtype.ext (Subtype.ext (map_smul (monomial n) r a.val))

theorem powEquivGrade_def (I : Ideal R) (n : ℕ) (a : ↥(I ^ n)) :
    powEquivGrade I n a =
      ⟨⟨monomial n a.val, monomial_mem.mpr a.property⟩, monomial_mem_grade a.property⟩ := (rfl)

@[simp, grind =] theorem coe_powEquivGrade_apply (I : Ideal R) (n : ℕ) (a : ↥(I ^ n)) :
    ((powEquivGrade I n a : reesAlgebra I) : R[X]) = monomial n a.val := (rfl)

@[simp, grind =] theorem coe_powEquivGrade_symm_apply (I : Ideal R) (n : ℕ) (f : grade I n) :
    ((powEquivGrade I n).symm f : R) = ((f : reesAlgebra I) : R[X]).coeff n := (rfl)

/-- Canonical `R`-linear isomorphism `I ≃ₗ[R] reesAlgebra.grade I 1` sending `a ∈ I` to
`reesAlgebra.monomialDegreeOne a.2`. -/
noncomputable def gradeOneEquiv (I : Ideal R) : I ≃ₗ[R] grade I 1 where
  toFun a := ⟨monomialDegreeOne a.property, monomialDegreeOne_mem_grade a.property⟩
  invFun f := ⟨((f : reesAlgebra I) : R[X]).coeff 1, by
    simpa only [pow_one] using (mem_reesAlgebra_iff I f.val.val).mp f.val.property 1⟩
  left_inv a := Subtype.ext <| by dsimp only; rw [coe_monomialDegreeOne, coeff_monomial_same]
  right_inv f := Subtype.ext <| Subtype.ext <| by
    dsimp only; rw [coe_monomialDegreeOne]; exact mem_grade_iff_monomial_coeff.mp f.property
  map_add' a b := by
    ext1; ext1; simp only [Submodule.coe_add, Subalgebra.coe_add, coe_monomialDegreeOne, map_add]
  map_smul' r a := by
    ext1; ext1; simp only [SetLike.val_smul, coe_monomialDegreeOne, RingHom.id_apply, smul_monomial]

theorem gradeOneEquiv_def (I : Ideal R) (a : I) :
    gradeOneEquiv I a = ⟨monomialDegreeOne a.property, monomialDegreeOne_mem_grade a.property⟩ :=
      (rfl)

@[simp, grind =] theorem coe_gradeOneEquiv_apply (I : Ideal R) (a : I) :
    (gradeOneEquiv I a : reesAlgebra I) = monomialDegreeOne a.property := (rfl)

@[simp, grind =] theorem coe_gradeOneEquiv_symm_apply (I : Ideal R) (f : grade I 1) :
    ((gradeOneEquiv I).symm f : R) = ((f : reesAlgebra I) : R[X]).coeff 1 := (rfl)

/-- Canonical `R`-linear map `I →ₗ[R] reesAlgebra.grade I 1` sending `a ∈ I` to `a X`. -/
noncomputable def degreeOneToGrade (I : Ideal R) : I →ₗ[R] grade I 1 :=
  (gradeOneEquiv I).toLinearMap

theorem degreeOneToGrade_def (I : Ideal R) :
    degreeOneToGrade I = (gradeOneEquiv I).toLinearMap := (rfl)

@[simp, grind =] theorem coe_degreeOneToGrade_apply (I : Ideal R) (a : I) :
    (degreeOneToGrade I a : reesAlgebra I) = monomialDegreeOne a.property := (rfl)

/-- `reesAlgebra.degreeOneToGrade I` is bijective. -/
theorem degreeOneToGrade_bijective (I : Ideal R) : Function.Bijective (degreeOneToGrade I) :=
  (gradeOneEquiv I).bijective

/-- Canonical degree-`1` `R`-linear embedding `I →ₗ[R] reesAlgebra I` (`a ↦ monomialDegreeOne a.2`).
-/
noncomputable def degreeOneLinearMap (I : Ideal R) : I →ₗ[R] reesAlgebra I :=
  (grade I 1).subtype ∘ₗ degreeOneToGrade I

theorem degreeOneLinearMap_def (I : Ideal R) :
    degreeOneLinearMap I = (grade I 1).subtype ∘ₗ degreeOneToGrade I := (rfl)

@[simp, grind =] theorem degreeOneLinearMap_apply (I : Ideal R) (a : I) :
    degreeOneLinearMap I a = monomialDegreeOne a.property := (rfl)

/-- `reesAlgebra.degreeOneLinearMap I` is injective. -/
theorem degreeOneLinearMap_injective (I : Ideal R) : Function.Injective (degreeOneLinearMap I) :=
  Subtype.val_injective.comp (gradeOneEquiv I).injective

/-- The image of `reesAlgebra.degreeOneLinearMap I` generates `reesAlgebra I` over `R`. -/
theorem adjoin_range_degreeOneLinearMap (I : Ideal R) :
    Algebra.adjoin R (Set.range (degreeOneLinearMap I)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hmem : (f : R[X]) ∈ Algebra.adjoin R
      (Submodule.map (monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) := by
    rw [adjoin_monomial_eq_reesAlgebra]; exact f.property
  have hset : (Submodule.map (monomial 1 : R →ₗ[R] R[X]) I : Set R[X]) =
      (reesAlgebra I).val '' Set.range (degreeOneLinearMap I) := by
    ext p
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image, Set.mem_range,
      Subalgebra.coe_val, degreeOneLinearMap_apply]
    exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨monomialDegreeOne ha, ⟨⟨a, ha⟩, rfl⟩,
        (coe_monomialDegreeOne ha).trans hp⟩,
      fun ⟨_, ⟨a, rfl⟩, hp⟩ ↦ ⟨a.val, a.property, (coe_monomialDegreeOne a.property).symm.trans hp⟩⟩
  rw [hset, ← AlgHom.map_adjoin] at hmem
  obtain ⟨g, hg, hgf⟩ := hmem
  exact Subtype.ext hgf ▸ hg

/-- Canonical symmetric-to-Rees `R`-algebra homomorphism `SymmetricAlgebra R I →ₐ[R] reesAlgebra I`.
-/
noncomputable def fromSymmetricAlgebra (I : Ideal R) : SymmetricAlgebra R I →ₐ[R] reesAlgebra I :=
  SymmetricAlgebra.lift (degreeOneLinearMap I)

theorem fromSymmetricAlgebra_def (I : Ideal R) :
    fromSymmetricAlgebra I = SymmetricAlgebra.lift (degreeOneLinearMap I) := (rfl)

@[simp, grind =] theorem fromSymmetricAlgebra_ι (I : Ideal R) (a : I) :
    fromSymmetricAlgebra I (SymmetricAlgebra.ι R I a) = monomialDegreeOne a.property :=
  SymmetricAlgebra.lift_ι_apply (degreeOneLinearMap I) a

@[simp] theorem fromSymmetricAlgebra_comp_ι (I : Ideal R) :
    (fromSymmetricAlgebra I).toLinearMap ∘ₗ SymmetricAlgebra.ι R I = degreeOneLinearMap I :=
  SymmetricAlgebra.lift_comp_ι (degreeOneLinearMap I)

/-- Canonical `ℕ`-graded ring homomorphism from `SymmetricAlgebra R I` to `reesAlgebra I`. -/
noncomputable def fromSymmetricAlgebraGraded (I : Ideal R) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R I →+*ᵍ grade I :=
  SymmetricAlgebra.gradedLift R (grade I) (degreeOneToGrade I)

theorem fromSymmetricAlgebraGraded_def (I : Ideal R) :
    fromSymmetricAlgebraGraded I =
      SymmetricAlgebra.gradedLift R (grade I) (degreeOneToGrade I) := (rfl)

@[simp, grind =] theorem fromSymmetricAlgebraGraded_apply (I : Ideal R) (z : SymmetricAlgebra R I) :
    fromSymmetricAlgebraGraded I z = fromSymmetricAlgebra I z :=
  SymmetricAlgebra.gradedLift_apply R (grade I) (degreeOneToGrade I) z

@[simp] theorem fromSymmetricAlgebraGraded_toRingHom (I : Ideal R) :
    (fromSymmetricAlgebraGraded I).toRingHom = (fromSymmetricAlgebra I).toRingHom :=
  RingHom.ext (fromSymmetricAlgebraGraded_apply I)

/-- `reesAlgebra.fromSymmetricAlgebra I` preserves homogeneous degree. -/
theorem fromSymmetricAlgebra_mem_grade {I : Ideal R} {n : ℕ} {z : SymmetricAlgebra R I}
    (hz : z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n) :
    fromSymmetricAlgebra I z ∈ grade I n := by
  rw [← fromSymmetricAlgebraGraded_apply]; exact (fromSymmetricAlgebraGraded I).map_mem hz

/-- `reesAlgebra.fromSymmetricAlgebraGraded I` is surjective. -/
theorem fromSymmetricAlgebraGraded_surjective (I : Ideal R) :
    Function.Surjective (fromSymmetricAlgebraGraded I) :=
  SymmetricAlgebra.gradedLift_surjective R (grade I) (adjoin_range_degreeOneLinearMap I)

/-- `reesAlgebra.fromSymmetricAlgebra I` is surjective. -/
theorem fromSymmetricAlgebra_surjective (I : Ideal R) :
    Function.Surjective (fromSymmetricAlgebra I) := fun f ↦ by
  obtain ⟨z, hz⟩ := fromSymmetricAlgebraGraded_surjective I f
  exact ⟨z, (fromSymmetricAlgebraGraded_apply I z).symm.trans hz⟩

/-- The *Rees torsion ideal* of `I`: `RingHom.ker (reesAlgebra.fromSymmetricAlgebra I)`. -/
noncomputable def torsionIdeal (I : Ideal R) : Ideal (SymmetricAlgebra R I) :=
  RingHom.ker (fromSymmetricAlgebra I : SymmetricAlgebra R I →+* reesAlgebra I)

theorem torsionIdeal_def (I : Ideal R) :
    torsionIdeal I =
      RingHom.ker (fromSymmetricAlgebra I : SymmetricAlgebra R I →+* reesAlgebra I) := (rfl)

@[simp, grind =] theorem mem_torsionIdeal_iff {I : Ideal R} {z : SymmetricAlgebra R I} :
    z ∈ torsionIdeal I ↔ fromSymmetricAlgebra I z = 0 := Iff.rfl

/-- `reesAlgebra.torsionIdeal I` is a homogeneous ideal of `SymmetricAlgebra R I`. -/
theorem torsionIdeal_isHomogeneous (I : Ideal R) :
    (torsionIdeal I).IsHomogeneous (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) := by
  intro n z hz
  rw [mem_torsionIdeal_iff] at hz ⊢
  rw [← fromSymmetricAlgebraGraded_apply, GradedRingHom.map_directSumDecompose,
    fromSymmetricAlgebraGraded_apply, hz, DirectSum.decompose_zero, DirectSum.zero_apply,
    ZeroMemClass.coe_zero]

end DegreeMapsAndPresentation

end reesAlgebra

namespace Ideal

/-- An ideal `I` of a commutative ring `R` is *of linear type* if
`reesAlgebra.fromSymmetricAlgebra I : SymmetricAlgebra R I →ₐ[R] reesAlgebra I` is injective. -/
class IsLinearType {R : Type*} [CommRing R] (I : Ideal R) : Prop where
  /-- Injectivity of `reesAlgebra.fromSymmetricAlgebra I`. -/
  fromSymmetricAlgebra_injective : Function.Injective (reesAlgebra.fromSymmetricAlgebra I)

section BasicAPI

variable {R : Type*} [CommRing R]

/-- Definitional characterization of `Ideal.IsLinearType` via injectivity of
`reesAlgebra.fromSymmetricAlgebra I`. -/
@[simp, grind =] theorem isLinearType_iff {I : Ideal R} :
    I.IsLinearType ↔ Function.Injective (reesAlgebra.fromSymmetricAlgebra I) :=
  ⟨fun h ↦ h.fromSymmetricAlgebra_injective, fun h ↦ ⟨h⟩⟩

/-- `I.IsLinearType` is equivalent to bijectivity of `reesAlgebra.fromSymmetricAlgebra I`. -/
theorem isLinearType_iff_bijective {I : Ideal R} :
    I.IsLinearType ↔ Function.Bijective (reesAlgebra.fromSymmetricAlgebra I) :=
  ⟨fun h ↦ ⟨h.fromSymmetricAlgebra_injective, reesAlgebra.fromSymmetricAlgebra_surjective I⟩,
    fun h ↦ ⟨h.1⟩⟩

/-- `I.IsLinearType` is equivalent to `reesAlgebra.torsionIdeal I = ⊥`. -/
theorem isLinearType_iff_torsionIdeal_eq_bot {I : Ideal R} :
    I.IsLinearType ↔ reesAlgebra.torsionIdeal I = ⊥ := by
  rw [isLinearType_iff, reesAlgebra.torsionIdeal_def]
  exact RingHom.injective_iff_ker_eq_bot
    (reesAlgebra.fromSymmetricAlgebra I : SymmetricAlgebra R I →+* reesAlgebra I)

/-- `I.IsLinearType` is equivalent to `IsSymmetricAlgebra (reesAlgebra.degreeOneLinearMap I)`. -/
theorem isLinearType_iff_isSymmetricAlgebra {I : Ideal R} :
    I.IsLinearType ↔ IsSymmetricAlgebra (reesAlgebra.degreeOneLinearMap I) :=
  isLinearType_iff_bijective

/-- Transfer of `Ideal.IsLinearType` across ideal equality. -/
theorem IsLinearType.congr {I J : Ideal R} (hIJ : I = J) (hI : I.IsLinearType) :
    J.IsLinearType := hIJ ▸ hI

end BasicAPI

end Ideal

namespace reesAlgebra

section EquivOfIsLinearType

variable {R : Type*} [CommRing R]

/-- Canonical `R`-algebra isomorphism `SymmetricAlgebra R I ≃ₐ[R] reesAlgebra I` when
`[I.IsLinearType]`. -/
noncomputable def equivOfIsLinearType (I : Ideal R) [I.IsLinearType] :
    SymmetricAlgebra R I ≃ₐ[R] reesAlgebra I :=
  (Ideal.isLinearType_iff_isSymmetricAlgebra.mp ‹I.IsLinearType›).equiv

theorem equivOfIsLinearType_def (I : Ideal R) [I.IsLinearType] (z : SymmetricAlgebra R I) :
    equivOfIsLinearType I z = fromSymmetricAlgebra I z := (rfl)

@[simp] theorem equivOfIsLinearType_toAlgHom (I : Ideal R) [I.IsLinearType] :
    (equivOfIsLinearType I).toAlgHom = fromSymmetricAlgebra I := (rfl)

@[simp, grind =] theorem equivOfIsLinearType_ι (I : Ideal R) [I.IsLinearType] (a : I) :
    equivOfIsLinearType I (SymmetricAlgebra.ι R I a) = monomialDegreeOne a.property :=
  fromSymmetricAlgebra_ι I a

@[simp, grind =]
theorem equivOfIsLinearType_symm_monomialDegreeOne (I : Ideal R) [I.IsLinearType] {a : R}
    (ha : a ∈ I) :
    (equivOfIsLinearType I).symm (monomialDegreeOne ha) = SymmetricAlgebra.ι R I ⟨a, ha⟩ :=
  (Ideal.isLinearType_iff_isSymmetricAlgebra.mp ‹I.IsLinearType›).equiv_symm_apply ⟨a, ha⟩

end EquivOfIsLinearType

section LowDegreeBijectivity

variable {R : Type*} [CommRing R]

/-- Restriction of `reesAlgebra.fromSymmetricAlgebra I` to homogeneous degree `n`. -/
noncomputable def fromSymmetricAlgebraGrade (I : Ideal R) (n : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n →ₗ[R] grade I n where
  toFun z := ⟨fromSymmetricAlgebra I z.val, fromSymmetricAlgebra_mem_grade z.property⟩
  map_add' x y := Subtype.ext (map_add (fromSymmetricAlgebra I) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (fromSymmetricAlgebra I) r x.val)

theorem fromSymmetricAlgebraGrade_def (I : Ideal R) (n : ℕ)
    (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n) :
    fromSymmetricAlgebraGrade I n z =
      ⟨fromSymmetricAlgebra I z.val, fromSymmetricAlgebra_mem_grade z.property⟩ := (rfl)

@[simp, grind =] theorem coe_fromSymmetricAlgebraGrade_apply (I : Ideal R) (n : ℕ)
    (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n) :
    (fromSymmetricAlgebraGrade I n z : reesAlgebra I) = fromSymmetricAlgebra I z.val := (rfl)

/-- `reesAlgebra.fromSymmetricAlgebraGrade I n` is surjective in every degree `n : ℕ`. -/
theorem fromSymmetricAlgebraGrade_surjective (I : Ideal R) (n : ℕ) :
    Function.Surjective (fromSymmetricAlgebraGrade I n) := by
  intro y
  obtain ⟨z, hz⟩ := fromSymmetricAlgebra_surjective I y.val
  refine ⟨decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n, Subtype.ext ?_⟩
  rw [coe_fromSymmetricAlgebraGrade_apply, ← fromSymmetricAlgebraGraded_apply,
    GradedRingHom.map_directSumDecompose, fromSymmetricAlgebraGraded_apply, hz,
    decompose_of_mem_same _ y.property]

private noncomputable def gradeZeroCoeffLinearMap (I : Ideal R) : grade I 0 →ₗ[R] R where
  toFun f := ((f : reesAlgebra I) : R[X]).coeff 0
  map_add' f g := coeff_add ((f : reesAlgebra I) : R[X]) ((g : reesAlgebra I) : R[X]) 0
  map_smul' r f := AddMonoidAlgebra.coeff_smul_apply r ((f : reesAlgebra I) : R[X]) 0

/-- `R`-linear isomorphism `TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 0 ≃ₗ[R]
reesAlgebra.grade I 0` induced by restricting `reesAlgebra.fromSymmetricAlgebra I`. -/
noncomputable def fromSymmetricAlgebraGradeZeroEquiv (I : Ideal R) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 0 ≃ₗ[R] grade I 0 :=
  LinearEquiv.ofLinearMap (fromSymmetricAlgebraGrade I 0)
    ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R I).symm.toLinearMap ∘ₗ
      gradeZeroCoeffLinearMap I)
    (LinearMap.ext fun f ↦ Subtype.ext <| Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        coe_fromSymmetricAlgebraGrade_apply,
        TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply,
        gradeZeroCoeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        AlgHom.commutes, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, ← monomial_zero_left]
      exact mem_grade_iff_monomial_coeff.mp f.property)
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have hz := TauCeti.SymmetricAlgebra.algebraMap_homogeneousSubmoduleZeroEquiv_apply R I z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply,
        gradeZeroCoeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [coe_fromSymmetricAlgebraGrade_apply, ← hz, AlgHom.commutes, Subalgebra.coe_algebraMap,
        Polynomial.algebraMap_eq, coeff_C_zero, hz])

theorem fromSymmetricAlgebraGradeZeroEquiv_def (I : Ideal R) :
    (fromSymmetricAlgebraGradeZeroEquiv I).toLinearMap = fromSymmetricAlgebraGrade I 0 := (rfl)

@[simp, grind =] theorem coe_fromSymmetricAlgebraGradeZeroEquiv_apply (I : Ideal R)
    (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 0) :
    (fromSymmetricAlgebraGradeZeroEquiv I z : reesAlgebra I) = fromSymmetricAlgebra I z.val := (rfl)

@[simp, grind =] theorem fromSymmetricAlgebraGradeZeroEquiv_symm_apply (I : Ideal R)
    (f : grade I 0) :
    (fromSymmetricAlgebraGradeZeroEquiv I).symm f =
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R I).symm
        (((f : reesAlgebra I) : R[X]).coeff 0) := (rfl)

/-- `R`-linear isomorphism `TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 1 ≃ₗ[R]
reesAlgebra.grade I 1` induced by restricting `reesAlgebra.fromSymmetricAlgebra I`. -/
noncomputable def fromSymmetricAlgebraGradeOneEquiv (I : Ideal R) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 1 ≃ₗ[R] grade I 1 :=
  LinearEquiv.ofLinearMap (fromSymmetricAlgebraGrade I 1)
    ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R I).symm.toLinearMap ∘ₗ
      (gradeOneEquiv I).symm.toLinearMap)
    (LinearMap.ext fun f ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        coe_fromSymmetricAlgebraGrade_apply,
        TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply,
        fromSymmetricAlgebra_ι, ← coe_gradeOneEquiv_apply, LinearEquiv.apply_symm_apply,
        LinearMap.id_apply])
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have hz := TauCeti.SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply R I z
      have happ : fromSymmetricAlgebraGrade I 1 z =
          gradeOneEquiv I (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R I z) := by
        apply Subtype.ext
        rw [coe_fromSymmetricAlgebraGrade_apply, ← hz, fromSymmetricAlgebra_ι,
          coe_gradeOneEquiv_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, happ,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply, hz])

theorem fromSymmetricAlgebraGradeOneEquiv_def (I : Ideal R) :
    (fromSymmetricAlgebraGradeOneEquiv I).toLinearMap = fromSymmetricAlgebraGrade I 1 := (rfl)

@[simp, grind =] theorem coe_fromSymmetricAlgebraGradeOneEquiv_apply (I : Ideal R)
    (z : TauCeti.SymmetricAlgebra.homogeneousSubmodule R I 1) :
    (fromSymmetricAlgebraGradeOneEquiv I z : reesAlgebra I) = fromSymmetricAlgebra I z.val := (rfl)

@[simp, grind =] theorem fromSymmetricAlgebraGradeOneEquiv_symm_apply (I : Ideal R)
    (f : grade I 1) :
    (fromSymmetricAlgebraGradeOneEquiv I).symm f =
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R I).symm
        ((gradeOneEquiv I).symm f) := (rfl)

private lemma fromSymmetricAlgebraGrade_decompose_eq_zero {I : Ideal R} {z : SymmetricAlgebra R I}
    (hz : z ∈ torsionIdeal I) (n : ℕ) :
    fromSymmetricAlgebraGrade I n
      (decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n) = 0 := by
  apply Subtype.ext; rw [coe_fromSymmetricAlgebraGrade_apply, ZeroMemClass.coe_zero]
  exact torsionIdeal_isHomogeneous I n hz

/-- The degree-`0` homogeneous component of every `z ∈ reesAlgebra.torsionIdeal I` vanishes. -/
theorem decompose_torsionIdeal_zero {I : Ideal R} {z : SymmetricAlgebra R I}
    (hz : z ∈ torsionIdeal I) :
    decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z 0 = 0 :=
  (fromSymmetricAlgebraGradeZeroEquiv I).map_eq_zero_iff.mp
    (fromSymmetricAlgebraGrade_decompose_eq_zero hz 0)

/-- The degree-`1` homogeneous component of every `z ∈ reesAlgebra.torsionIdeal I` vanishes. -/
theorem decompose_torsionIdeal_one {I : Ideal R} {z : SymmetricAlgebra R I}
    (hz : z ∈ torsionIdeal I) :
    decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z 1 = 0 :=
  (fromSymmetricAlgebraGradeOneEquiv I).map_eq_zero_iff.mp
    (fromSymmetricAlgebraGrade_decompose_eq_zero hz 1)

end LowDegreeBijectivity

section MicaliCriterion

variable {R : Type*} [CommRing R]

/-- Evaluation `R`-algebra homomorphism `MvPolynomial Λ R →ₐ[R] reesAlgebra I` sending
`MvPolynomial.X i` to `monomialDegreeOne (hs i)`. -/
noncomputable def mvPolynomialEval {I : Ideal R} {Λ : Type*} (s : Λ → R) (hs : ∀ i, s i ∈ I) :
    MvPolynomial Λ R →ₐ[R] reesAlgebra I :=
  MvPolynomial.aeval fun i ↦ monomialDegreeOne (hs i)

theorem mvPolynomialEval_def {I : Ideal R} {Λ : Type*} (s : Λ → R) (hs : ∀ i, s i ∈ I) :
    mvPolynomialEval s hs = MvPolynomial.aeval fun i ↦ monomialDegreeOne (hs i) := (rfl)

@[simp, grind =] theorem mvPolynomialEval_X {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) (i : Λ) :
    mvPolynomialEval s hs (MvPolynomial.X i) = monomialDegreeOne (hs i) :=
  MvPolynomial.aeval_X (fun j ↦ monomialDegreeOne (hs j)) i

private lemma coe_mvPolynomialEval_of_mem_homogeneousOne {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) {L : MvPolynomial Λ R}
    (hL : L ∈ MvPolynomial.homogeneousSubmodule Λ R 1) :
    (mvPolynomialEval s hs L : R[X]) = monomial 1 (MvPolynomial.aeval s L) := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hL
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx; rw [mvPolynomialEval_X, coe_monomialDegreeOne, MvPolynomial.aeval_X]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Subalgebra.coe_add, hx, hy, map_add, map_add (monomial 1)]
  | smul r x _ hx => rw [map_smul, Subalgebra.coe_smul, hx, map_smul, smul_monomial]

/-- On a homogeneous polynomial `P` of total degree `d`, `reesAlgebra.mvPolynomialEval s hs P` is
`monomial d (MvPolynomial.aeval s P)`. -/
theorem coe_mvPolynomialEval_of_isHomogeneous {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) {d : ℕ} {P : MvPolynomial Λ R} (hP : P.IsHomogeneous d) :
    (mvPolynomialEval s hs P : R[X]) = monomial d (MvPolynomial.aeval s P) := by
  have hp : P ∈ MvPolynomial.homogeneousSubmodule Λ R 1 ^ d := by
    rwa [MvPolynomial.homogeneousSubmodule_one_pow, MvPolynomial.mem_homogeneousSubmodule]
  clear hP
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, monomial_zero_left]
  | add x y k _ _ ihx ihy =>
    rw [map_add, Subalgebra.coe_add, ihx, ihy, map_add, map_add (monomial k)]
  | mem_mul m hm k x _ ih =>
    rw [map_mul, Subalgebra.coe_mul, coe_mvPolynomialEval_of_mem_homogeneousOne s hs hm, ih,
      monomial_mul_monomial, add_comm 1 k, ← map_mul (MvPolynomial.aeval s)]

/-- Homogeneous polynomials of total degree `d` map into `reesAlgebra.grade I d` under
`reesAlgebra.mvPolynomialEval s hs`. -/
theorem mvPolynomialEval_mem_grade_of_isHomogeneous {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) {d : ℕ} {P : MvPolynomial Λ R} (hP : P.IsHomogeneous d) :
    mvPolynomialEval s hs P ∈ grade I d := by
  rw [mem_grade_iff_monomial_coeff, coe_mvPolynomialEval_of_isHomogeneous s hs hP,
    coeff_monomial_same]

/-- For a homogeneous polynomial `P` of total degree `d`, `reesAlgebra.mvPolynomialEval s hs P = 0`
holds if and only if `MvPolynomial.aeval s P = 0`. -/
theorem mvPolynomialEval_eq_zero_iff_aeval_eq_zero {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) {d : ℕ} {P : MvPolynomial Λ R} (hP : P.IsHomogeneous d) :
    mvPolynomialEval s hs P = 0 ↔ MvPolynomial.aeval s P = 0 := by
  rw [← Subtype.coe_inj, coe_mvPolynomialEval_of_isHomogeneous s hs hP, ZeroMemClass.coe_zero,
    monomial_eq_zero_iff]

/-- The *linear-syzygy ideal* `reesAlgebra.linearSyzygyIdeal s hs` in `MvPolynomial Λ R`,
generated by homogeneous degree-`1` linear forms in `RingHom.ker (mvPolynomialEval s hs)`. -/
noncomputable def linearSyzygyIdeal {I : Ideal R} {Λ : Type*} (s : Λ → R) (hs : ∀ i, s i ∈ I) :
    Ideal (MvPolynomial Λ R) :=
  Ideal.span {L : MvPolynomial Λ R | L.IsHomogeneous 1 ∧ mvPolynomialEval s hs L = 0}

theorem linearSyzygyIdeal_def {I : Ideal R} {Λ : Type*} (s : Λ → R) (hs : ∀ i, s i ∈ I) :
    linearSyzygyIdeal s hs =
      Ideal.span {L : MvPolynomial Λ R | L.IsHomogeneous 1 ∧ mvPolynomialEval s hs L = 0} := (rfl)

/-- Every homogeneous degree-`1` polynomial in `RingHom.ker (mvPolynomialEval s hs)` belongs to
`reesAlgebra.linearSyzygyIdeal s hs`. -/
theorem mem_linearSyzygyIdeal_of_isHomogeneous_one {I : Ideal R} {Λ : Type*} {s : Λ → R}
    {hs : ∀ i, s i ∈ I} {L : MvPolynomial Λ R} (hL : L.IsHomogeneous 1)
    (hker : mvPolynomialEval s hs L = 0) : L ∈ linearSyzygyIdeal s hs :=
  Ideal.subset_span ⟨hL, hker⟩

/-- Equivalent description of `reesAlgebra.linearSyzygyIdeal s hs` via `MvPolynomial.aeval s`. -/
theorem linearSyzygyIdeal_eq_span_aeval {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    linearSyzygyIdeal s hs =
      Ideal.span {L : MvPolynomial Λ R | L.IsHomogeneous 1 ∧ MvPolynomial.aeval s L = 0} := by
  rw [linearSyzygyIdeal_def]; congr 1; ext L
  exact and_congr_right fun hL ↦ mvPolynomialEval_eq_zero_iff_aeval_eq_zero s hs hL

/-- `reesAlgebra.linearSyzygyIdeal s hs ≤ RingHom.ker (reesAlgebra.mvPolynomialEval s hs)`. -/
theorem linearSyzygyIdeal_le_ker_mvPolynomialEval {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    linearSyzygyIdeal s hs ≤
      RingHom.ker (mvPolynomialEval s hs : MvPolynomial Λ R →+* reesAlgebra I) :=
  Ideal.span_le.mpr fun _ hL ↦ hL.2

/-- Canonical `R`-algebra homomorphism `MvPolynomial Λ R →ₐ[R] SymmetricAlgebra R I` sending
`MvPolynomial.X i` to `SymmetricAlgebra.ι R I ⟨s i, hs i⟩`. -/
noncomputable def mvPolynomialToSymmetric {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) : MvPolynomial Λ R →ₐ[R] SymmetricAlgebra R I :=
  MvPolynomial.aeval fun i ↦ SymmetricAlgebra.ι R I ⟨s i, hs i⟩

theorem mvPolynomialToSymmetric_def {I : Ideal R} {Λ : Type*} (s : Λ → R) (hs : ∀ i, s i ∈ I) :
    mvPolynomialToSymmetric s hs =
      MvPolynomial.aeval fun i ↦ SymmetricAlgebra.ι R I ⟨s i, hs i⟩ := (rfl)

@[simp, grind =] theorem mvPolynomialToSymmetric_X {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) (i : Λ) :
    mvPolynomialToSymmetric s hs (MvPolynomial.X i) = SymmetricAlgebra.ι R I ⟨s i, hs i⟩ :=
  MvPolynomial.aeval_X (fun j ↦ SymmetricAlgebra.ι R I ⟨s j, hs j⟩) i

/-- `reesAlgebra.mvPolynomialEval s hs` factors through `reesAlgebra.mvPolynomialToSymmetric`. -/
theorem fromSymmetricAlgebra_comp_mvPolynomialToSymmetric {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    (fromSymmetricAlgebra I).comp (mvPolynomialToSymmetric s hs) = mvPolynomialEval s hs :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, mvPolynomialToSymmetric_X, fromSymmetricAlgebra_ι, mvPolynomialEval_X]

private noncomputable def generatorLinearMap {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) : (Λ →₀ R) →ₗ[R] I :=
  Finsupp.linearCombination R fun i ↦ (⟨s i, hs i⟩ : I)

private lemma generatorLinearMap_single_one {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) (i : Λ) :
    generatorLinearMap s hs (Finsupp.single i 1) = ⟨s i, hs i⟩ := by simp [generatorLinearMap]

private lemma generatorLinearMap_surjective {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    Function.Surjective (generatorLinearMap s hs) := by
  rintro ⟨a, ha⟩
  rw [← hspan, Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at ha
  obtain ⟨c, rfl⟩ := ha
  exact ⟨c, Subtype.ext <| by
    rw [generatorLinearMap, Finsupp.linearCombination_apply]
    exact map_finsuppSum I.subtype c fun i r ↦ r • (⟨s i, hs i⟩ : I)⟩

private lemma mvPolynomialToSymmetric_eq_map_comp {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    mvPolynomialToSymmetric s hs =
      (SymmetricAlgebra.map R (generatorLinearMap s hs)).comp
        (SymmetricAlgebra.equivMvPolynomial
          (Finsupp.basisSingleOne : Module.Basis Λ R (Λ →₀ R))).symm.toAlgHom :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [mvPolynomialToSymmetric_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basisSingleOne,
      SymmetricAlgebra.map_apply_ι, generatorLinearMap_single_one]

private lemma aeval_equivMvPolynomial_ι_eq {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) (c : Λ →₀ R) :
    MvPolynomial.aeval s
        (SymmetricAlgebra.equivMvPolynomial
          (Finsupp.basisSingleOne : Module.Basis Λ R (Λ →₀ R))
          (SymmetricAlgebra.ι R (Λ →₀ R) c)) =
      (generatorLinearMap s hs c : R) := by
  let b : Module.Basis Λ R (Λ →₀ R) := Finsupp.basisSingleOne
  let lhs : (Λ →₀ R) →ₗ[R] R :=
    (MvPolynomial.aeval s).toLinearMap ∘ₗ
      (SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ SymmetricAlgebra.ι R (Λ →₀ R)
  let rhs : (Λ →₀ R) →ₗ[R] R := I.subtype ∘ₗ generatorLinearMap s hs
  have hmaps : lhs = rhs := b.ext fun i ↦ by
    change MvPolynomial.aeval s
        (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R _ (b i))) =
      (generatorLinearMap s hs (b i) : R)
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X]
    simp only [b, Finsupp.coe_basisSingleOne, generatorLinearMap_single_one]
  exact DFunLike.congr_fun hmaps c

/-- `reesAlgebra.linearSyzygyIdeal s hs ≤ RingHom.ker (reesAlgebra.mvPolynomialToSymmetric s hs)`.
-/
theorem linearSyzygyIdeal_le_ker_mvPolynomialToSymmetric {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    linearSyzygyIdeal s hs ≤
      RingHom.ker (mvPolynomialToSymmetric s hs : MvPolynomial Λ R →+* SymmetricAlgebra R I) := by
  let b : Module.Basis Λ R (Λ →₀ R) := Finsupp.basisSingleOne
  let e := SymmetricAlgebra.equivMvPolynomial b
  rw [linearSyzygyIdeal_eq_span_aeval, Ideal.span_le]
  rintro L ⟨hL, haeval⟩
  have hmem : e.symm L ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Λ →₀ R) 1 := by
    rwa [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Λ →₀ R) b 1, e.apply_symm_apply]
  let c : Λ →₀ R :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R (Λ →₀ R) ⟨e.symm L, hmem⟩
  have hc_ι : SymmetricAlgebra.ι R (Λ →₀ R) c = e.symm L :=
    TauCeti.SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply R (Λ →₀ R) ⟨e.symm L, hmem⟩
  have hc_ker : generatorLinearMap s hs c = 0 := Subtype.ext <| by
    rw [← aeval_equivMvPolynomial_ι_eq s hs c, hc_ι, e.apply_symm_apply, haeval,
      ZeroMemClass.coe_zero]
  change mvPolynomialToSymmetric s hs L = 0
  rw [mvPolynomialToSymmetric_eq_map_comp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hc_ι,
    SymmetricAlgebra.map_apply_ι, hc_ker, map_zero]

/-- When `s` generates `I`, `reesAlgebra.mvPolynomialToSymmetric s hs` is surjective. -/
theorem mvPolynomialToSymmetric_surjective {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    Function.Surjective (mvPolynomialToSymmetric s hs) := by
  rw [mvPolynomialToSymmetric_eq_map_comp]
  exact (SymmetricAlgebra.map_surjective R _ (generatorLinearMap_surjective hs hspan)).comp
    (SymmetricAlgebra.equivMvPolynomial _).symm.surjective

/-- When `s` generates `I`, `reesAlgebra.mvPolynomialEval s hs` is surjective. -/
theorem mvPolynomialEval_surjective {I : Ideal R} {Λ : Type*} {s : Λ → R} (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) :
    Function.Surjective (mvPolynomialEval s hs) := by
  rw [← fromSymmetricAlgebra_comp_mvPolynomialToSymmetric s hs, AlgHom.coe_comp]
  exact (fromSymmetricAlgebra_surjective I).comp (mvPolynomialToSymmetric_surjective hs hspan)

/-- When `s` generates `I`, `RingHom.ker (mvPolynomialToSymmetric s hs) = linearSyzygyIdeal s hs`.
-/
theorem ker_mvPolynomialToSymmetric {I : Ideal R} {Λ : Type*} {s : Λ → R} (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) :
    RingHom.ker (mvPolynomialToSymmetric s hs : MvPolynomial Λ R →+* SymmetricAlgebra R I) =
      linearSyzygyIdeal s hs := by
  refine le_antisymm ?_ (linearSyzygyIdeal_le_ker_mvPolynomialToSymmetric s hs)
  let b : Module.Basis Λ R (Λ →₀ R) := Finsupp.basisSingleOne
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hker_map := SymmetricAlgebra.ker_map_of_surjective (generatorLinearMap s hs)
    (generatorLinearMap_surjective hs hspan)
  intro P hP
  have hsymm : e.symm P ∈ RingHom.ker
      (SymmetricAlgebra.map R (generatorLinearMap s hs) :
        SymmetricAlgebra R (Λ →₀ R) →+* SymmetricAlgebra R I) := by
    change SymmetricAlgebra.map R (generatorLinearMap s hs) (e.symm P) = 0
    have hP' : mvPolynomialToSymmetric s hs P = 0 := hP
    simpa only [mvPolynomialToSymmetric_eq_map_comp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      using hP'
  rw [hker_map] at hsymm
  have hmap : P ∈ (Ideal.span (SymmetricAlgebra.ι R (Λ →₀ R) ''
      LinearMap.ker (generatorLinearMap s hs))).map e.toRingHom := by
    rw [← e.apply_symm_apply P]; exact Ideal.mem_map_of_mem e.toRingHom hsymm
  rw [Ideal.map_span] at hmap
  rw [linearSyzygyIdeal_eq_span_aeval]
  refine (Ideal.span_mono ?_) hmap
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  refine ⟨(SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Λ →₀ R) b 1 _).mpr
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Λ →₀ R) c), ?_⟩
  change MvPolynomial.aeval s (e (SymmetricAlgebra.ι R (Λ →₀ R) c)) = 0
  rw [aeval_equivMvPolynomial_ι_eq s hs c, LinearMap.mem_ker.mp hc, ZeroMemClass.coe_zero]

/-- Canonical `R`-algebra isomorphism `(MvPolynomial Λ R ⧸ linearSyzygyIdeal s hs) ≃ₐ[R]
SymmetricAlgebra R I` for any generating family `s` of `I`. -/
noncomputable def quotientLinearSyzygyEquiv {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (MvPolynomial Λ R ⧸ linearSyzygyIdeal s hs) ≃ₐ[R] SymmetricAlgebra R I :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (linearSyzygyIdeal s hs) (mvPolynomialToSymmetric s hs)
      fun _ hP ↦ linearSyzygyIdeal_le_ker_mvPolynomialToSymmetric s hs hP)
    ⟨by
      rw [injective_iff_map_eq_zero]
      refine fun q hq ↦ Submodule.Quotient.induction_on _ q (fun P hP ↦ ?_) hq
      rw [Submodule.Quotient.mk_eq_zero, ← ker_mvPolynomialToSymmetric hs hspan]
      exact hP,
     fun z ↦ by
      obtain ⟨P, rfl⟩ := mvPolynomialToSymmetric_surjective hs hspan z
      exact ⟨Ideal.Quotient.mk (linearSyzygyIdeal s hs) P, rfl⟩⟩

theorem quotientLinearSyzygyEquiv_def {I : Ideal R} {Λ : Type*} {s : Λ → R} (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) :
    (quotientLinearSyzygyEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ (linearSyzygyIdeal s hs) (mvPolynomialToSymmetric s hs)
        (fun _ hP ↦ linearSyzygyIdeal_le_ker_mvPolynomialToSymmetric s hs hP) := (rfl)

@[simp, grind =] theorem quotientLinearSyzygyEquiv_mk {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (P : MvPolynomial Λ R) :
    quotientLinearSyzygyEquiv hs hspan (Ideal.Quotient.mk (linearSyzygyIdeal s hs) P) =
      mvPolynomialToSymmetric s hs P := (rfl)

/-- Inverse action of `reesAlgebra.quotientLinearSyzygyEquiv` on canonical generators. -/
theorem quotientLinearSyzygyEquiv_symm_ι {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (i : Λ) :
    (quotientLinearSyzygyEquiv hs hspan).symm (SymmetricAlgebra.ι R I ⟨s i, hs i⟩) =
      Ideal.Quotient.mk (linearSyzygyIdeal s hs) (MvPolynomial.X i) := by
  apply (quotientLinearSyzygyEquiv hs hspan).injective
  rw [AlgEquiv.apply_symm_apply, quotientLinearSyzygyEquiv_mk, mvPolynomialToSymmetric_X]

/-- Compatibility of `reesAlgebra.quotientLinearSyzygyEquiv` with
`reesAlgebra.fromSymmetricAlgebra I` and `reesAlgebra.mvPolynomialEval s hs`. -/
theorem fromSymmetricAlgebra_comp_quotientLinearSyzygyEquiv {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (fromSymmetricAlgebra I).comp (quotientLinearSyzygyEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ (linearSyzygyIdeal s hs) (mvPolynomialEval s hs)
        (fun _ hP ↦ linearSyzygyIdeal_le_ker_mvPolynomialEval s hs hP) := by
  refine AlgHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun P ↦ ?_
  change fromSymmetricAlgebra I
      (quotientLinearSyzygyEquiv hs hspan (Ideal.Quotient.mk (linearSyzygyIdeal s hs) P)) =
    mvPolynomialEval s hs P
  rw [quotientLinearSyzygyEquiv_mk, ← AlgHom.comp_apply,
    fromSymmetricAlgebra_comp_mvPolynomialToSymmetric]

end MicaliCriterion

end reesAlgebra

namespace Ideal

/-- **Micali's polynomial linear-syzygy criterion**: for any generating family `s : Λ → R` of `I`,
`I` is of linear type if and only if
`RingHom.ker (reesAlgebra.mvPolynomialEval s hs) = reesAlgebra.linearSyzygyIdeal s hs`. -/
theorem isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal {R : Type*} [CommRing R]
    {I : Ideal R} {Λ : Type*} {s : Λ → R} (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) :
    I.IsLinearType ↔
      RingHom.ker (reesAlgebra.mvPolynomialEval s hs : MvPolynomial Λ R →+* reesAlgebra I) =
        reesAlgebra.linearSyzygyIdeal s hs := by
  rw [isLinearType_iff_torsionIdeal_eq_bot, eq_bot_iff]
  constructor
  · intro hinj
    refine le_antisymm (fun P hP ↦ ?_) (reesAlgebra.linearSyzygyIdeal_le_ker_mvPolynomialEval s hs)
    rw [← reesAlgebra.ker_mvPolynomialToSymmetric hs hspan, RingHom.mem_ker]
    have hmem : reesAlgebra.mvPolynomialToSymmetric s hs P ∈ reesAlgebra.torsionIdeal I := by
      rw [reesAlgebra.mem_torsionIdeal_iff, ← AlgHom.comp_apply,
        reesAlgebra.fromSymmetricAlgebra_comp_mvPolynomialToSymmetric]
      exact hP
    exact mem_bot.mp (hinj hmem)
  · intro hker z hz
    obtain ⟨P, rfl⟩ := reesAlgebra.mvPolynomialToSymmetric_surjective hs hspan z
    have hP : P ∈ RingHom.ker
        (reesAlgebra.mvPolynomialEval s hs : MvPolynomial Λ R →+* reesAlgebra I) := by
      change reesAlgebra.mvPolynomialEval s hs P = 0
      rw [← reesAlgebra.fromSymmetricAlgebra_comp_mvPolynomialToSymmetric, AlgHom.comp_apply]
      exact hz
    rw [hker, ← reesAlgebra.ker_mvPolynomialToSymmetric hs hspan, RingHom.mem_ker] at hP
    exact mem_bot.mpr hP

section BaseChangeAndLocalness

variable {R : Type*} [CommRing R]

private noncomputable def idealExtendToRing (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] I →ₗ[S] S :=
  LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp I.subtype)

private lemma idealExtendToRing_tmul (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S] (s : S)
    (a : I) : idealExtendToRing I S (s ⊗ₜ[R] a) = s * algebraMap R S a.val := by
  simp [idealExtendToRing]

private lemma idealExtendToRing_mem (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] I) : idealExtendToRing I S x ∈ I.map (algebraMap R S) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [idealExtendToRing_tmul]
    exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem (algebraMap R S) a.property)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

private noncomputable def idealExtendLinearMap (I : Ideal R) (S : Type*) [CommRing S]
    [Algebra R S] : S ⊗[R] I →ₗ[S] I.map (algebraMap R S) :=
  (idealExtendToRing I S).codRestrict (I.map (algebraMap R S)) (idealExtendToRing_mem I S)

private lemma coe_idealExtendLinearMap_tmul (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    (s : S) (a : I) :
    (idealExtendLinearMap I S (s ⊗ₜ[R] a) : S) = s * algebraMap R S a.val :=
  idealExtendToRing_tmul I S s a

private lemma idealExtendLinearMap_surjective (I : Ideal R) (S : Type*) [CommRing S]
    [Algebra R S] : Function.Surjective (idealExtendLinearMap I S) := by
  rintro ⟨y, hy⟩
  suffices y ∈ LinearMap.range (idealExtendToRing I S) by
    obtain ⟨x, hx⟩ := this; exact ⟨x, Subtype.ext hx⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy; exact ⟨1 ⊗ₜ[R] ⟨a, ha⟩, by rw [idealExtendToRing_tmul, one_mul]⟩
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul s u _ hu => exact Submodule.smul_mem _ s hu

private lemma idealExtendLinearMap_injective (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    [Module.Flat R S] : Function.Injective (idealExtendLinearMap I S) := by
  have heq : (idealExtendToRing I S).restrictScalars R =
      (TensorProduct.rid R S).toLinearMap ∘ₗ I.subtype.lTensor S :=
    TensorProduct.ext' fun s a ↦ by simp [idealExtendToRing_tmul, Algebra.smul_def, mul_comm]
  have hinj_toRing : Function.Injective (idealExtendToRing I S) := by
    change Function.Injective ((idealExtendToRing I S).restrictScalars R)
    rw [heq]
    exact (TensorProduct.rid R S).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
  have hsub : (I.map (algebraMap R S)).subtype ∘ₗ idealExtendLinearMap I S =
      idealExtendToRing I S := LinearMap.subtype_comp_codRestrict _ _ _
  exact Function.Injective.of_comp (f := (I.map (algebraMap R S)).subtype)
    (by simpa only [← LinearMap.coe_comp, hsub] using hinj_toRing)

private noncomputable def symmetricExtendHom (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] SymmetricAlgebra R I →ₐ[S] SymmetricAlgebra S (I.map (algebraMap R S)) :=
  (SymmetricAlgebra.map S (idealExtendLinearMap I S)).comp
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := I)).toAlgEquiv.toAlgHom

private lemma symmetricExtendHom_bijective (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    [Module.Flat R S] : Function.Bijective (symmetricExtendHom I S) := by
  let eI : S ⊗[R] I ≃ₗ[S] I.map (algebraMap R S) :=
    LinearEquiv.ofBijective (idealExtendLinearMap I S)
      ⟨idealExtendLinearMap_injective I S, idealExtendLinearMap_surjective I S⟩
  have hmap : SymmetricAlgebra.map S (idealExtendLinearMap I S) =
      (SymmetricAlgebra.mapEquiv S eI).toAlgHom := (SymmetricAlgebra.mapEquiv_toAlgHom S eI).symm
  rw [symmetricExtendHom, hmap, AlgHom.coe_comp]
  exact (SymmetricAlgebra.mapEquiv S eI).bijective.comp
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := I)).bijective

private lemma fromSymmetricAlgebra_comp_symmetricExtendHom (I : Ideal R) (S : Type*) [CommRing S]
    [Algebra R S] :
    (reesAlgebra.fromSymmetricAlgebra (I.map (algebraMap R S))).comp (symmetricExtendHom I S) =
      (reesAlgebra.baseChangeHom I S).comp
        (Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra.fromSymmetricAlgebra I)) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    change ((reesAlgebra.fromSymmetricAlgebra (I.map (algebraMap R S)))
        (symmetricExtendHom I S (1 ⊗ₜ[R] SymmetricAlgebra.ι R I a)) : S[X]) =
      (reesAlgebra.baseChangeHom I S
        (Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra.fromSymmetricAlgebra I)
          (1 ⊗ₜ[R] SymmetricAlgebra.ι R I a)) : S[X])
    simp only [symmetricExtendHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      BialgEquiv.coe_toAlgEquiv, SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι,
      SymmetricAlgebra.map_apply_ι, reesAlgebra.fromSymmetricAlgebra_ι,
      reesAlgebra.coe_monomialDegreeOne, coe_idealExtendLinearMap_tmul, one_mul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, reesAlgebra.coe_baseChangeHom_tmul,
      one_smul, Polynomial.map_monomial]

private lemma isLinearType_map_iff_lTensor_injective (I : Ideal R) (S : Type*) [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    (I.map (algebraMap R S)).IsLinearType ↔
      Function.Injective ((reesAlgebra.fromSymmetricAlgebra I).toLinearMap.lTensor S) := by
  rw [isLinearType_iff]
  have hcomm := fromSymmetricAlgebra_comp_symmetricExtendHom I S
  have hbij_sym := symmetricExtendHom_bijective I S
  have hinj_rees := reesAlgebra.baseChangeHom_injective I S
  have hlTensor : ⇑((reesAlgebra.fromSymmetricAlgebra I).toLinearMap.lTensor S) =
      ⇑(Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra.fromSymmetricAlgebra I)) :=
    funext fun x ↦ AlgHom.lTensor_toLinearMap_apply S (reesAlgebra.fromSymmetricAlgebra I) x
  rw [hlTensor]
  constructor
  · intro hinj
    have hcomp : Function.Injective
        ((reesAlgebra.fromSymmetricAlgebra (I.map (algebraMap R S))).comp
          (symmetricExtendHom I S)) := hinj.comp hbij_sym.1
    rw [hcomm, AlgHom.coe_comp] at hcomp; exact Function.Injective.of_comp hcomp
  · intro hinj
    have hcomp : Function.Injective
        ((reesAlgebra.baseChangeHom I S).comp
          (Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra.fromSymmetricAlgebra I))) :=
      hinj_rees.comp hinj
    rw [← hcomm, AlgHom.coe_comp] at hcomp
    exact (Function.Injective.of_comp_iff' _ hbij_sym).mp hcomp

/-- **Flat ascent of linear type**: if `S` is a flat commutative `R`-algebra and `I` is of linear
type in `R`, then `I.map (algebraMap R S)` is of linear type in `S`. -/
theorem IsLinearType.map_of_flat (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    [Module.Flat R S] [I.IsLinearType] : (I.map (algebraMap R S)).IsLinearType := by
  rw [isLinearType_map_iff_lTensor_injective]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (isLinearType_iff.mp ‹I.IsLinearType›)

/-- **Faithfully flat descent of linear type**: if `S` is a faithfully flat commutative `R`-algebra
and `I.map (algebraMap R S)` is of linear type in `S`, then `I` is of linear type in `R`. -/
theorem IsLinearType.of_faithfullyFlat {I : Ideal R} (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (h : (I.map (algebraMap R S)).IsLinearType) : I.IsLinearType := by
  rw [isLinearType_map_iff_lTensor_injective,
    Module.FaithfullyFlat.lTensor_injective_iff_injective R S] at h
  exact isLinearType_iff.mpr h

/-- Along a faithfully flat algebra extension `R → S`, `I.map (algebraMap R S)` is of linear type
if and only if `I` is of linear type. -/
theorem isLinearType_map_iff_of_faithfullyFlat (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] :
    (I.map (algebraMap R S)).IsLinearType ↔ I.IsLinearType :=
  ⟨IsLinearType.of_faithfullyFlat S, fun hI ↦ @IsLinearType.map_of_flat R _ I S _ _ _ hI⟩

/-- **Localness at maximal ideals**: `I` is of linear type in `R` if and only if
`I.map (algebraMap R (Localization.AtPrime M))` is of linear type in `Localization.AtPrime M` for
every maximal ideal `M` of `R`. -/
theorem isLinearType_iff_forall_isMaximal_localization (I : Ideal R) :
    I.IsLinearType ↔
      ∀ (M : Ideal R) [M.IsMaximal],
        (I.map (algebraMap R (Localization.AtPrime M))).IsLinearType := by
  constructor
  · intro hI M hM
    have : M.IsPrime := hM.isPrime
    have : Module.Flat R (Localization.AtPrime M) :=
      IsLocalization.flat (Localization.AtPrime M) M.primeCompl
    exact @IsLinearType.map_of_flat R _ I (Localization.AtPrime M) _ _ _ hI
  · intro hmax
    rw [isLinearType_iff_torsionIdeal_eq_bot, eq_bot_iff]
    intro z hz
    rw [mem_bot]
    refine Module.eq_zero_of_localization_maximal
      (fun M _ ↦ Localization.AtPrime M ⊗[R] SymmetricAlgebra R I)
      (fun M _ ↦ TensorProduct.mk R (Localization.AtPrime M) (SymmetricAlgebra R I) 1) z ?_
    intro M hM
    have : M.IsPrime := hM.isPrime
    have : Module.Flat R (Localization.AtPrime M) :=
      IsLocalization.flat (Localization.AtPrime M) M.primeCompl
    have hinj := (isLinearType_map_iff_lTensor_injective I (Localization.AtPrime M)).mp (hmax M)
    apply hinj
    rw [TensorProduct.mk_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      reesAlgebra.mem_torsionIdeal_iff.mp hz, TensorProduct.tmul_zero, map_zero]

/-- **Localness at prime ideals**: `I` is of linear type in `R` if and only if
`I.map (algebraMap R (Localization.AtPrime P))` is of linear type in `Localization.AtPrime P` for
every prime ideal `P` of `R`. -/
theorem isLinearType_iff_forall_isPrime_localization (I : Ideal R) :
    I.IsLinearType ↔
      ∀ (P : Ideal R) [P.IsPrime],
        (I.map (algebraMap R (Localization.AtPrime P))).IsLinearType := by
  constructor
  · intro hI P hP
    have : Module.Flat R (Localization.AtPrime P) :=
      @IsLocalization.flat R (Localization.AtPrime P) _ _ _ P.primeCompl _
    exact @IsLinearType.map_of_flat R _ I (Localization.AtPrime P) _ _ _ hI
  · intro hprime
    rw [isLinearType_iff_forall_isMaximal_localization]
    intro M hM
    have : M.IsPrime := hM.isPrime
    exact hprime M

end BaseChangeAndLocalness

end Ideal
