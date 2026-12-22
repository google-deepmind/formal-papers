module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# Homogeneous Superalgebra Morphisms, Body Functoriality, and Graded Units

This module develops the morphism, unit-reflection, and Zariski-naturality theory of graded
algebras and supercommutative `ZMod 2`-graded algebras (superalgebras):

1. Bridges between Mathlib's bundled graded algebra homomorphisms `𝒜 →ₐᵍ[R] ℬ` and `TauCeti`'s
   degree-`0` homogeneous linear map predicate `LinearMap.IsHomogeneous`, together with the
   functorial degree-`0` `R`-algebra restriction `PaperLib.GradedAlgHom.gradeZeroAlgHom`.
2. Reflection of units from an ambient `AddMonoid`-graded semiring `A` to its degree-`0`
   subsemiring `↥(𝒜 0)` (`PaperLib.GradedRing.isUnit_coe_gradeZero_iff`).
3. Functoriality of the canonical body ideal `Superalgebra.bodyIdeal`, the soul ideal
   `Superalgebra.evenOddIdeal`, and the reduced body quotients `A ⧸ Superalgebra.bodyIdeal 𝒜` as
   rings (`PaperLib.Superalgebra.bodyQuotientRingHom`) and `R`-algebras
   (`PaperLib.Superalgebra.bodyQuotientAlgHom`), commuting with `Superalgebra.evenToBodyQuotient`.
4. Characterizations of units in a supercommutative `R`-superalgebra with `2` invertible via even
   projections and via the reduced body quotient, naturality of the Zariski homeomorphism
   `Superalgebra.primeSpectrumBodyQuotientHomeomorph`, and equivalence of `IsLocalHom` across `A`,
   `↥(𝒜 0)`, and `A ⧸ Superalgebra.bodyIdeal 𝒜`.
5. Explicit `[Nontrivial]` positive and negative witnesses distinguishing graded and non-graded
   `R`-algebra automorphisms via `PaperLib.Superalgebra.parityInvolutionGradedAlgHom` and
   `PaperLib.Superalgebra.shearConjEndAlgEquiv` on `(R × R) →ₗ[R] (R × R)`.

## Main definitions

- `PaperLib.GradedAlgHom.ofIsHomogeneousLinearMap`: constructs `𝒜 →ₐᵍ[R] ℬ` from an `R`-algebra
  homomorphism whose underlying linear map has degree `0`.
- `PaperLib.GradedAlgHom.gradeZeroAlgHom`: functorial `R`-algebra restriction
  `↥(𝒜 0) →ₐ[R] ↥(ℬ 0)` on degree-`0` subalgebras.
- `PaperLib.Superalgebra.bodyQuotientRingHom`, `PaperLib.Superalgebra.bodyQuotientAlgHom`: induced
  reduced body ring and `R`-algebra homomorphisms.
- `PaperLib.Superalgebra.parityInvolutionGradedAlgHom`: parity involution as a graded `R`-algebra
  endomorphism `𝒜 →ₐᵍ[R] 𝒜`.
- `PaperLib.Superalgebra.shearProdLinearEquiv`, `PaperLib.Superalgebra.shearConjEndAlgEquiv`:
  unipotent shear linear equivalence and induced conjugation `R`-algebra automorphism of
  `(R × R) →ₗ[R] (R × R)`.

## Main results

- `PaperLib.GradedAlgHom.isHomogeneous_toLinearMap`: underlying linear map of `𝒜 →ₐᵍ[R] ℬ` has
  degree `0`.
- `PaperLib.GradedAlgHom.toRingHom_gradeZeroAlgHom`: compatibility of `gradeZeroAlgHom` with
  `gradedZeroRingHom`.
- `PaperLib.GradedRing.isUnit_coe_gradeZero_iff`: an element of `↥(𝒜 0)` is a unit in `A` iff it
  is a unit in `↥(𝒜 0)`.
- `PaperLib.Superalgebra.map_bodyIdeal_le`, `PaperLib.Superalgebra.bodyIdeal_le_comap`,
  `PaperLib.Superalgebra.map_mem_bodyIdeal`, `PaperLib.Superalgebra.map_evenOddIdeal_le`:
  functoriality of the body and soul ideals along graded morphisms.
- `PaperLib.Superalgebra.evenToBodyQuotient_comp_gradeZeroAlgHom`: naturality square relating
  `gradeZeroAlgHom` and `bodyQuotientAlgHom` via `evenToBodyQuotient`.
- `PaperLib.Superalgebra.isUnit_iff_isUnit_evenProj`,
  `PaperLib.Superalgebra.isUnit_evenToBodyQuotient_iff`,
  `PaperLib.Superalgebra.isUnit_iff_isUnit_bodyQuotientMk`: unit characterizations when `2` is
  invertible.
- `PaperLib.Superalgebra.primeSpectrumBodyQuotientHomeomorph_naturality`,
  `PaperLib.Superalgebra.isLocalHom_toRingHom_iff_gradeZero`,
  `PaperLib.Superalgebra.isLocalHom_bodyQuotientAlgHom_iff_gradeZero`: Zariski spectrum naturality
  and `IsLocalHom` equivalences when `2` is invertible.
- `PaperLib.Superalgebra.parityInvolutionGradedAlgHom_end_prodGrading_ne_id`,
  `PaperLib.Superalgebra.not_isHomogeneous_shearConjEndAlgEquiv`: nontrivial graded and non-graded
  algebra automorphism witnesses.

## References

- N. Bourbaki, *Algebra I. Chapters 1–3*, Elements of Mathematics, Springer, Berlin, 1998,
  ISBN 3-540-64243-9.
- D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Math. Surveys (1980),
  DOI `10.1070/rm1980v035n01abeh001545`.
- C. Bartocci, U. Bruzzo, and D. Hernández Ruipérez, *The Geometry of Supermanifolds*, Kluwer
  Academic Publishers, Dordrecht, 1991, DOI `10.1007/978-94-011-3504-7`.
- Yu. I. Manin, *Gauge Field Theory and Complex Geometry*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 289, Springer, Berlin, 1997, DOI `10.1007/978-3-662-07386-5`.
- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, AMS, Providence, RI, 2004, DOI `10.1090/cln/011`.
-/

public section

namespace PaperLib

namespace GradedAlgHom

section HomogeneityAndGradeZero
variable {R A B ι : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
variable [DecidableEq ι] [AddMonoid ι]
variable {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The underlying `R`-linear map of any graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` is
homogeneous of degree `0`. -/
theorem isHomogeneous_toLinearMap (φ : 𝒜 →ₐᵍ[R] ℬ) :
    LinearMap.IsHomogeneous φ.toAlgHom.toLinearMap 𝒜 ℬ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero, AlgHom.toLinearMap_apply, _root_.GradedAlgHom.coe_toAlgHom]
    exact GradedFunLike.map_mem φ hx

/-- Construct a graded `R`-algebra homomorphism `𝒜 →ₐᵍ[R] ℬ` from an `R`-algebra homomorphism
`φ : A →ₐ[R] B` whose underlying `R`-linear map is homogeneous of degree `0`. -/
@[expose]
def ofIsHomogeneousLinearMap (φ : A →ₐ[R] B)
    (hφ : LinearMap.IsHomogeneous φ.toLinearMap 𝒜 ℬ 0) : 𝒜 →ₐᵍ[R] ℬ where
  toAlgHom := φ
  map_mem hx := by
    have hmem := hφ.map_mem hx
    rwa [add_zero] at hmem

/-- Definitional unfolding of `ofIsHomogeneousLinearMap`. -/
theorem ofIsHomogeneousLinearMap_def (φ : A →ₐ[R] B)
    (hφ : LinearMap.IsHomogeneous φ.toLinearMap 𝒜 ℬ 0) :
    ofIsHomogeneousLinearMap φ hφ =
      { toAlgHom := φ
        map_mem := fun hx ↦ by
          have hmem := hφ.map_mem hx
          rwa [add_zero] at hmem } := rfl

/-- The underlying function of `ofIsHomogeneousLinearMap φ hφ` is `φ`. -/
@[simp, grind =]
theorem coe_ofIsHomogeneousLinearMap (φ : A →ₐ[R] B)
    (hφ : LinearMap.IsHomogeneous φ.toLinearMap 𝒜 ℬ 0) :
    ⇑(ofIsHomogeneousLinearMap φ hφ) = φ := rfl

/-- The underlying `R`-algebra homomorphism of `ofIsHomogeneousLinearMap φ hφ` is `φ`. -/
@[simp, grind =]
theorem toAlgHom_ofIsHomogeneousLinearMap (φ : A →ₐ[R] B)
    (hφ : LinearMap.IsHomogeneous φ.toLinearMap 𝒜 ℬ 0) :
    (ofIsHomogeneousLinearMap φ hφ : A →ₐ[R] B) = φ := rfl

/-- Restriction of a graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` to an `R`-algebra
homomorphism `↥(𝒜 0) →ₐ[R] ↥(ℬ 0)` between the degree-`0` subalgebras. -/
@[expose]
def gradeZeroAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) : ↥(𝒜 0) →ₐ[R] ↥(ℬ 0) :=
  { φ.toGradedRingHom.gradedZeroRingHom with
    commutes' := fun r ↦ Subtype.ext (φ.commutes r) }

/-- Definitional unfolding of `gradeZeroAlgHom`. -/
theorem gradeZeroAlgHom_def (φ : 𝒜 →ₐᵍ[R] ℬ) :
    gradeZeroAlgHom φ =
      { φ.toGradedRingHom.gradedZeroRingHom with
        commutes' := fun r ↦ Subtype.ext (φ.commutes r) } := rfl

/-- Coercing `gradeZeroAlgHom φ a` to `B` equals `φ a`. -/
@[simp, grind =]
theorem coe_gradeZeroAlgHom_apply (φ : 𝒜 →ₐᵍ[R] ℬ) (a : ↥(𝒜 0)) :
    (gradeZeroAlgHom φ a : B) = φ a := rfl

/-- The underlying ring homomorphism of `gradeZeroAlgHom φ` coincides with
`φ.toGradedRingHom.gradedZeroRingHom`. -/
theorem toRingHom_gradeZeroAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (gradeZeroAlgHom φ).toRingHom = φ.toGradedRingHom.gradedZeroRingHom := rfl

/-- `gradeZeroAlgHom` maps the identity graded `R`-algebra homomorphism to `AlgHom.id`. -/
@[simp, grind =]
theorem gradeZeroAlgHom_id :
    gradeZeroAlgHom (_root_.GradedAlgHom.id R 𝒜) = AlgHom.id R ↥(𝒜 0) := by
  ext
  rfl

end HomogeneityAndGradeZero

section Comp
variable {R A B C ι : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
variable [Algebra R A] [Algebra R B] [Algebra R C] [DecidableEq ι] [AddMonoid ι]
variable {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} {𝒞 : ι → Submodule R C}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- `gradeZeroAlgHom` preserves composition of graded `R`-algebra homomorphisms. -/
@[simp, grind =]
theorem gradeZeroAlgHom_comp (ψ : ℬ →ₐᵍ[R] 𝒞) (φ : 𝒜 →ₐᵍ[R] ℬ) :
    gradeZeroAlgHom (ψ.comp φ) = (gradeZeroAlgHom ψ).comp (gradeZeroAlgHom φ) := by
  ext
  rfl

end Comp

end GradedAlgHom

namespace GradedRing

/-- In any internally `AddMonoid`-graded semiring `A`, an element `a : ↥(𝒜 0)` is a unit when
coerced to `A` if and only if `a` is a unit in the degree-`0` subsemiring `↥(𝒜 0)`. -/
@[simp, grind =]
theorem isUnit_coe_gradeZero_iff {ι σ A : Type*} [DecidableEq ι] [AddMonoid ι] [Semiring A]
    [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [_root_.GradedRing 𝒜] (a : ↥(𝒜 0)) :
    IsUnit (a : A) ↔ IsUnit a := by
  refine ⟨fun hu ↦ ?_, fun ha ↦ IsUnit.map (SetLike.GradeZero.subsemiring 𝒜).subtype ha⟩
  rcases hu with ⟨u, hu⟩
  refine ⟨⟨a, DirectSum.decompose 𝒜 (↑u⁻¹ : A) 0, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change (a : A) * (DirectSum.decompose 𝒜 (↑u⁻¹ : A) 0 : A) = 1
    rw [← DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 (j := 0) a.property, ← hu, u.mul_inv,
      DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]
  · change (DirectSum.decompose 𝒜 (↑u⁻¹ : A) 0 : A) * (a : A) = 1
    rw [← DirectSum.coe_decompose_mul_of_right_mem_zero 𝒜 (i := 0) a.property, ← hu, u.inv_mul,
      DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]

end GradedRing

namespace Superalgebra

open _root_.Superalgebra

/-! ### Functoriality of the body ideal, soul ideal, and reduced body quotients -/

section BodyIdealFunctoriality
variable {R S A B F : Type*} [Semiring R] [Semiring S] [Semiring A] [Semiring B]
variable [Module R A] [Module S B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule S B}
variable [FunLike F A B] [GradedFunLike F 𝒜 ℬ] [RingHomClass F A B]

/-- Any parity-preserving ring homomorphism pushes `bodyIdeal 𝒜` into `bodyIdeal ℬ`. -/
theorem map_bodyIdeal_le (φ : F) : (bodyIdeal 𝒜).map φ ≤ bodyIdeal ℬ := by
  rw [map_bodyIdeal, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact mem_bodyIdeal_of_mem_one (GradedFunLike.map_mem φ hx)

/-- The canonical body ideal `bodyIdeal 𝒜` is contained in the preimage of `bodyIdeal ℬ` under any
parity-preserving ring homomorphism. -/
theorem bodyIdeal_le_comap (φ : F) : bodyIdeal 𝒜 ≤ (bodyIdeal ℬ).comap φ :=
  Ideal.map_le_iff_le_comap.mp (map_bodyIdeal_le φ)

/-- Any parity-preserving ring homomorphism maps elements of `bodyIdeal 𝒜` into `bodyIdeal ℬ`. -/
theorem map_mem_bodyIdeal (φ : F) {x : A} (hx : x ∈ bodyIdeal 𝒜) : φ x ∈ bodyIdeal ℬ :=
  bodyIdeal_le_comap φ hx

end BodyIdealFunctoriality

section EvenOddIdealFunctoriality
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- For any graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ`, the degree-`0` restriction
`GradedAlgHom.gradeZeroAlgHom φ` pushes the soul ideal `evenOddIdeal 𝒜` into `evenOddIdeal ℬ`. -/
theorem map_evenOddIdeal_le (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (evenOddIdeal 𝒜).map (GradedAlgHom.gradeZeroAlgHom φ).toRingHom ≤ evenOddIdeal ℬ := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_evenOddIdeal_iff,
    GradedAlgHom.coe_gradeZeroAlgHom_apply]
  exact map_mem_bodyIdeal φ (mem_evenOddIdeal_iff.mp ha)

end EvenOddIdealFunctoriality

section BodyQuotientRingHom
variable {R S A B : Type*} [Semiring R] [Semiring S] [Ring A] [Ring B] [Module R A] [Module S B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule S B}
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
variable [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]

/-- Ring homomorphism `A ⧸ bodyIdeal 𝒜 →+* B ⧸ bodyIdeal ℬ` on reduced body rings induced by a
graded ring homomorphism `φ : 𝒜 →+*ᵍ ℬ` between supercommutative superspace rings. -/
@[expose]
def bodyQuotientRingHom (φ : 𝒜 →+*ᵍ ℬ) : A ⧸ bodyIdeal 𝒜 →+* B ⧸ bodyIdeal ℬ :=
  Ideal.quotientMap (bodyIdeal ℬ) φ.toRingHom fun _ hx ↦ map_mem_bodyIdeal φ hx

/-- Definitional unfolding of `bodyQuotientRingHom`. -/
theorem bodyQuotientRingHom_def (φ : 𝒜 →+*ᵍ ℬ) :
    bodyQuotientRingHom φ =
      Ideal.quotientMap (bodyIdeal ℬ) φ.toRingHom (fun _ hx ↦ map_mem_bodyIdeal φ hx) := rfl

/-- Evaluation of `bodyQuotientRingHom φ` on a body quotient coset `Ideal.Quotient.mk`. -/
@[simp, grind =]
theorem bodyQuotientRingHom_mk (φ : 𝒜 →+*ᵍ ℬ) (a : A) :
    bodyQuotientRingHom φ (Ideal.Quotient.mk (bodyIdeal 𝒜) a) =
      Ideal.Quotient.mk (bodyIdeal ℬ) (φ a) := rfl

/-- `bodyQuotientRingHom` maps the identity graded ring homomorphism to `RingHom.id`. -/
@[simp, grind =]
theorem bodyQuotientRingHom_id :
    bodyQuotientRingHom (GradedRingHom.id 𝒜) = RingHom.id (A ⧸ bodyIdeal 𝒜) :=
  RingHom.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

end BodyQuotientRingHom

section BodyQuotientRingHomComp
variable {R S T A B C : Type*} [Semiring R] [Semiring S] [Semiring T] [Ring A] [Ring B] [Ring C]
variable [Module R A] [Module S B] [Module T C]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule S B} {𝒞 : ZMod 2 → Submodule T C}
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] [DirectSum.Decomposition 𝒞]
variable [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ] [IsSuperCommutative 𝒞]

/-- `bodyQuotientRingHom` preserves composition of graded ring homomorphisms. -/
@[simp, grind =]
theorem bodyQuotientRingHom_comp (ψ : ℬ →+*ᵍ 𝒞) (φ : 𝒜 →+*ᵍ ℬ) :
    bodyQuotientRingHom (ψ.comp φ) = (bodyQuotientRingHom ψ).comp (bodyQuotientRingHom φ) :=
  RingHom.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

end BodyQuotientRingHomComp

section BodyQuotientAlgHom
variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]

/-- `R`-algebra homomorphism `A ⧸ bodyIdeal 𝒜 →ₐ[R] B ⧸ bodyIdeal ℬ` on reduced body algebras
induced by a graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` between supercommutative
`R`-superalgebras. -/
@[expose]
def bodyQuotientAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) : A ⧸ bodyIdeal 𝒜 →ₐ[R] B ⧸ bodyIdeal ℬ :=
  Ideal.quotientMapₐ (bodyIdeal ℬ) φ.toAlgHom fun _ hx ↦ map_mem_bodyIdeal φ hx

/-- Definitional unfolding of `bodyQuotientAlgHom`. -/
theorem bodyQuotientAlgHom_def (φ : 𝒜 →ₐᵍ[R] ℬ) :
    bodyQuotientAlgHom φ =
      Ideal.quotientMapₐ (bodyIdeal ℬ) φ.toAlgHom (fun _ hx ↦ map_mem_bodyIdeal φ hx) := rfl

/-- Evaluation of `bodyQuotientAlgHom φ` on a body quotient coset `Ideal.Quotient.mk`. -/
@[simp, grind =]
theorem bodyQuotientAlgHom_mk (φ : 𝒜 →ₐᵍ[R] ℬ) (a : A) :
    bodyQuotientAlgHom φ (Ideal.Quotient.mk (bodyIdeal 𝒜) a) =
      Ideal.Quotient.mk (bodyIdeal ℬ) (φ a) := rfl

/-- Evaluation of `bodyQuotientAlgHom φ` on `bodyQuotientMk 𝒜 a`. -/
@[grind =]
theorem bodyQuotientAlgHom_bodyQuotientMk_apply (φ : 𝒜 →ₐᵍ[R] ℬ) (a : A) :
    bodyQuotientAlgHom φ (bodyQuotientMk 𝒜 a) = bodyQuotientMk ℬ (φ a) := by
  rw [bodyQuotientMk_apply, bodyQuotientAlgHom_mk, bodyQuotientMk_apply]

/-- Forgetting the `R`-algebra structure on `bodyQuotientAlgHom φ` recovers
`bodyQuotientRingHom φ.toGradedRingHom`. -/
theorem toRingHom_bodyQuotientAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (bodyQuotientAlgHom φ).toRingHom = bodyQuotientRingHom φ.toGradedRingHom :=
  RingHom.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- The induced reduced body homomorphism `bodyQuotientAlgHom φ` intertwines the canonical body
quotient maps `bodyQuotientMk`. -/
theorem bodyQuotientAlgHom_comp_bodyQuotientMk (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (bodyQuotientAlgHom φ).comp (bodyQuotientMk 𝒜) = (bodyQuotientMk ℬ).comp φ.toAlgHom :=
  AlgHom.ext (bodyQuotientAlgHom_bodyQuotientMk_apply φ)

/-- `bodyQuotientAlgHom` maps the identity graded `R`-algebra homomorphism to `AlgHom.id`. -/
@[simp, grind =]
theorem bodyQuotientAlgHom_id :
    bodyQuotientAlgHom (_root_.GradedAlgHom.id R 𝒜) = AlgHom.id R (A ⧸ bodyIdeal 𝒜) :=
  AlgHom.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- Pointwise naturality of `evenToBodyQuotient` with respect to `gradeZeroAlgHom` and
`bodyQuotientAlgHom`. -/
@[grind =]
theorem evenToBodyQuotient_gradeZeroAlgHom_apply (φ : 𝒜 →ₐᵍ[R] ℬ) (a : ↥(𝒜 0)) :
    evenToBodyQuotient ℬ (GradedAlgHom.gradeZeroAlgHom φ a) =
      bodyQuotientAlgHom φ (evenToBodyQuotient 𝒜 a) := by
  rw [evenToBodyQuotient_apply, evenToBodyQuotient_apply, GradedAlgHom.coe_gradeZeroAlgHom_apply,
    bodyQuotientAlgHom_mk]

/-- Naturality square relating the even-subalgebra restriction `GradedAlgHom.gradeZeroAlgHom φ`
and the reduced body homomorphism `bodyQuotientAlgHom φ` via `evenToBodyQuotient`. -/
theorem evenToBodyQuotient_comp_gradeZeroAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) :
    (evenToBodyQuotient ℬ).comp (GradedAlgHom.gradeZeroAlgHom φ) =
      (bodyQuotientAlgHom φ).comp (evenToBodyQuotient 𝒜) :=
  AlgHom.ext (evenToBodyQuotient_gradeZeroAlgHom_apply φ)

end BodyQuotientAlgHom

section BodyQuotientAlgHomComp
variable {R A B C : Type*} [CommSemiring R] [Ring A] [Ring B] [Ring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B} {𝒞 : ZMod 2 → Submodule R C}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
variable [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ] [IsSuperCommutative 𝒞]

/-- `bodyQuotientAlgHom` preserves composition of graded `R`-algebra homomorphisms. -/
@[simp, grind =]
theorem bodyQuotientAlgHom_comp (ψ : ℬ →ₐᵍ[R] 𝒞) (φ : 𝒜 →ₐᵍ[R] ℬ) :
    bodyQuotientAlgHom (ψ.comp φ) = (bodyQuotientAlgHom ψ).comp (bodyQuotientAlgHom φ) :=
  AlgHom.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

end BodyQuotientAlgHomComp

/-! ### Unit characterizations in supercommutative superalgebras when `2` is invertible -/

/-- In a supercommutative `R`-superalgebra `A` with `2` invertible in `R`, an element `x : A` is a
unit in `A` if and only if its even projection `evenProj 𝒜 x` is a unit in `↥(𝒜 0)`. -/
theorem isUnit_iff_isUnit_evenProj {R A : Type*} [CommSemiring R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] {x : A} :
    IsUnit x ↔ IsUnit (evenProj 𝒜 x) := by
  rw [← GradedRing.isUnit_coe_gradeZero_iff 𝒜 (evenProj 𝒜 x), coe_evenProj_apply]
  have hnil : IsNilpotent (proj 𝒜 1 x) := isNilpotent_of_mem_one (proj_mem 𝒜 1 x)
  have hcomm₀ : Commute (proj 𝒜 1 x) (proj 𝒜 0 x) :=
    (commute_of_mem_zero (proj_mem 𝒜 0 x) (proj 𝒜 1 x)).symm
  refine ⟨fun hx ↦ ?_, fun h0 ↦ ?_⟩
  · have hcomm_x : Commute (-proj 𝒜 1 x) x := by
      have hcomm_add : Commute (-proj 𝒜 1 x) (proj 𝒜 0 x + proj 𝒜 1 x) :=
        (hcomm₀.add_right (Commute.refl (proj 𝒜 1 x))).neg_left
      rwa [proj_zero_add_proj_one 𝒜 x] at hcomm_add
    have hsum : proj 𝒜 0 x = x + -proj 𝒜 1 x := by
      rw [← sub_eq_add_neg]
      exact eq_sub_of_add_eq (proj_zero_add_proj_one 𝒜 x)
    rw [hsum]
    exact hnil.neg.isUnit_add_left_of_commute hx hcomm_x
  · rw [← proj_zero_add_proj_one 𝒜 x]
    exact hnil.isUnit_add_left_of_commute h0 hcomm₀

section UnitsBodyQuotient
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]

/-- When `2` is invertible in `R`, an even element `a : ↥(𝒜 0)` of a supercommutative
`R`-superalgebra maps to a unit under `evenToBodyQuotient 𝒜` if and only if `a` is a unit in
`↥(𝒜 0)`. -/
theorem isUnit_evenToBodyQuotient_iff {a : ↥(𝒜 0)} :
    IsUnit (evenToBodyQuotient 𝒜 a) ↔ IsUnit a := by
  have hloc : IsLocalHom (evenToBodyQuotient 𝒜 : ↥(𝒜 0) →+* A ⧸ bodyIdeal 𝒜) :=
    IsLocalHom.of_comap_surjective _ (isHomeomorph_comap_evenToBodyQuotient 𝒜).surjective
  exact isUnit_map_iff (evenToBodyQuotient 𝒜 : ↥(𝒜 0) →+* A ⧸ bodyIdeal 𝒜) a

/-- When `2` is invertible in `R`, an element `x : A` of a supercommutative `R`-superalgebra is a
unit in `A` if and only if its image `bodyQuotientMk 𝒜 x` in the reduced body algebra
`A ⧸ bodyIdeal 𝒜` is a unit. -/
theorem isUnit_iff_isUnit_bodyQuotientMk {x : A} :
    IsUnit x ↔ IsUnit (bodyQuotientMk 𝒜 x) := by
  have heq : evenToBodyQuotient 𝒜 (evenProj 𝒜 x) = bodyQuotientMk 𝒜 x := by
    rw [evenToBodyQuotient_apply, coe_evenProj_apply, ← bodyQuotientMk_apply,
      bodyQuotientMk_proj_zero]
  rw [isUnit_iff_isUnit_evenProj (𝒜 := 𝒜), ← isUnit_evenToBodyQuotient_iff, heq]

end UnitsBodyQuotient

/-! ### Prime spectrum naturality and `IsLocalHom` equivalences -/

private lemma evenProj_map {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →ₐᵍ[R] ℬ) (x : A) :
    evenProj ℬ (φ x) = GradedAlgHom.gradeZeroAlgHom φ (evenProj 𝒜 x) := by
  apply Subtype.ext
  rw [coe_evenProj_apply, GradedAlgHom.coe_gradeZeroAlgHom_apply, coe_evenProj_apply,
    proj_apply, proj_apply]
  exact (_root_.map_directSumDecompose 𝒜 ℬ φ).symm

section SpectrumAndLocalHom
variable {R A B : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Ring B]
variable [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]

/-- Pointwise naturality of `primeSpectrumBodyQuotientHomeomorph` with respect to any graded
`R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` when `2` is invertible in `R`. -/
@[grind =]
theorem primeSpectrumBodyQuotientHomeomorph_naturality_apply (φ : 𝒜 →ₐᵍ[R] ℬ)
    (p : PrimeSpectrum (B ⧸ bodyIdeal ℬ)) :
    PrimeSpectrum.comap (GradedAlgHom.gradeZeroAlgHom φ).toRingHom
        (primeSpectrumBodyQuotientHomeomorph ℬ p) =
      primeSpectrumBodyQuotientHomeomorph 𝒜
        (PrimeSpectrum.comap (bodyQuotientAlgHom φ).toRingHom p) := by
  apply PrimeSpectrum.ext
  ext a
  simp only [PrimeSpectrum.comap_asIdeal, primeSpectrumBodyQuotientHomeomorph_apply,
    Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [evenToBodyQuotient_gradeZeroAlgHom_apply]

/-- Naturality of the Zariski homeomorphism `primeSpectrumBodyQuotientHomeomorph` with respect to
any graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` when `2` is invertible in `R`. -/
theorem primeSpectrumBodyQuotientHomeomorph_naturality (φ : 𝒜 →ₐᵍ[R] ℬ) :
    PrimeSpectrum.comap (GradedAlgHom.gradeZeroAlgHom φ).toRingHom ∘
        primeSpectrumBodyQuotientHomeomorph ℬ =
      primeSpectrumBodyQuotientHomeomorph 𝒜 ∘
        PrimeSpectrum.comap (bodyQuotientAlgHom φ).toRingHom :=
  funext (primeSpectrumBodyQuotientHomeomorph_naturality_apply φ)

/-- When `2` is invertible in `R`, a graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` between
supercommutative `R`-superalgebras is a local ring homomorphism if and only if its degree-`0`
restriction `GradedAlgHom.gradeZeroAlgHom φ` is a local ring homomorphism. -/
theorem isLocalHom_toRingHom_iff_gradeZero (φ : 𝒜 →ₐᵍ[R] ℬ) :
    IsLocalHom φ.toAlgHom.toRingHom ↔
      IsLocalHom (GradedAlgHom.gradeZeroAlgHom φ).toRingHom := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_⟩, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← GradedRing.isUnit_coe_gradeZero_iff ℬ, GradedAlgHom.coe_gradeZeroAlgHom_apply] at ha
    exact (GradedRing.isUnit_coe_gradeZero_iff 𝒜 a).mp (h.map_nonunit (a : A) ha)
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.GradedAlgHom.coe_toAlgHom,
      isUnit_iff_isUnit_evenProj (𝒜 := ℬ), evenProj_map] at hx
    exact (isUnit_iff_isUnit_evenProj (𝒜 := 𝒜)).mpr (h.map_nonunit (evenProj 𝒜 x) hx)

/-- When `2` is invertible in `R`, the induced reduced body homomorphism `bodyQuotientAlgHom φ` is
a local ring homomorphism if and only if the degree-`0` restriction
`GradedAlgHom.gradeZeroAlgHom φ` is a local ring homomorphism. -/
theorem isLocalHom_bodyQuotientAlgHom_iff_gradeZero (φ : 𝒜 →ₐᵍ[R] ℬ) :
    IsLocalHom (bodyQuotientAlgHom φ).toRingHom ↔
      IsLocalHom (GradedAlgHom.gradeZeroAlgHom φ).toRingHom := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_⟩, fun h ↦ ⟨fun q hq ↦ ?_⟩⟩
  · have hbody : IsUnit ((bodyQuotientAlgHom φ).toRingHom (evenToBodyQuotient 𝒜 a)) := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← evenToBodyQuotient_gradeZeroAlgHom_apply]
      exact IsUnit.map (evenToBodyQuotient ℬ) ha
    exact isUnit_evenToBodyQuotient_iff.mp (h.map_nonunit (evenToBodyQuotient 𝒜 a) hbody)
  · obtain ⟨a, rfl⟩ := evenToBodyQuotient_surjective 𝒜 q
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← evenToBodyQuotient_gradeZeroAlgHom_apply,
      isUnit_evenToBodyQuotient_iff] at hq
    exact IsUnit.map (evenToBodyQuotient 𝒜) (h.map_nonunit a hq)

end SpectrumAndLocalHom

/-! ### Positive and negative `[Nontrivial]` witnesses for graded algebra endomorphisms -/

section ParityInvolutionGradedAlgHom
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The parity involution on an `R`-superalgebra bundled as a graded `R`-algebra endomorphism
`𝒜 →ₐᵍ[R] 𝒜`. -/
@[expose]
def parityInvolutionGradedAlgHom : 𝒜 →ₐᵍ[R] 𝒜 :=
  GradedAlgHom.ofIsHomogeneousLinearMap (parityInvolutionAlgEquiv 𝒜).toAlgHom <| by
    have heq : (parityInvolutionAlgEquiv 𝒜).toAlgHom.toLinearMap = parityInvolution 𝒜 :=
      LinearMap.ext fun _ ↦ rfl
    exact heq ▸ isHomogeneous_parityInvolution 𝒜

/-- Definitional unfolding of `parityInvolutionGradedAlgHom`. -/
theorem parityInvolutionGradedAlgHom_def :
    parityInvolutionGradedAlgHom 𝒜 =
      GradedAlgHom.ofIsHomogeneousLinearMap (parityInvolutionAlgEquiv 𝒜).toAlgHom
        (by
          have heq : (parityInvolutionAlgEquiv 𝒜).toAlgHom.toLinearMap = parityInvolution 𝒜 :=
            LinearMap.ext fun _ ↦ rfl
          exact heq ▸ isHomogeneous_parityInvolution 𝒜) := rfl

/-- Pointwise evaluation of `parityInvolutionGradedAlgHom 𝒜` agrees with `parityInvolution 𝒜`. -/
@[simp, grind =]
theorem parityInvolutionGradedAlgHom_apply (x : A) :
    parityInvolutionGradedAlgHom 𝒜 x = parityInvolution 𝒜 x := rfl

/-- The underlying `R`-algebra endomorphism of `parityInvolutionGradedAlgHom 𝒜` is
`(parityInvolutionAlgEquiv 𝒜).toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_parityInvolutionGradedAlgHom :
    (parityInvolutionGradedAlgHom 𝒜 : A →ₐ[R] A) = (parityInvolutionAlgEquiv 𝒜).toAlgHom := rfl

/-- `parityInvolutionGradedAlgHom 𝒜` is involutive under composition. -/
@[simp, grind =]
theorem parityInvolutionGradedAlgHom_comp_self :
    (parityInvolutionGradedAlgHom 𝒜).comp (parityInvolutionGradedAlgHom 𝒜) =
      _root_.GradedAlgHom.id R 𝒜 := by
  ext x
  exact parityInvolution_involutive 𝒜 x

end ParityInvolutionGradedAlgHom

/-- Over any nontrivial commutative ring `R` with `2` invertible, `parityInvolutionGradedAlgHom` on
the endomorphism superalgebra of `R × R` is a non-identity graded `R`-algebra endomorphism. -/
theorem parityInvolutionGradedAlgHom_end_prodGrading_ne_id (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    parityInvolutionGradedAlgHom
        (LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R R R) (prodGrading R R R)) ≠
      _root_.GradedAlgHom.id R
        (LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R R R) (prodGrading R R R)) := by
  intro h
  let S : (R × R) →ₗ[R] (R × R) := (LinearEquiv.prodComm R R R).toLinearMap
  have hS : S ∈ LinearMap.homogeneousSubmodule (R := R) (S := R)
      (prodGrading R R R) (prodGrading R R R) 1 :=
    LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm R)
  have evalS := DFunLike.congr_fun h S
  rw [parityInvolutionGradedAlgHom_apply, parityInvolution_of_mem_one _ hS,
    _root_.GradedAlgHom.id_apply] at evalS
  have h1 : -(1 : R) = 1 := by
    simpa [S] using congr_arg Prod.snd (LinearMap.congr_fun evalS (1, 0))
  have h2 : (2 : R) = 0 :=
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -(1 : R) + 1 := by rw [h1]
      _ = 0 := neg_add_cancel 1
  have hunit : (1 : R) = 0 :=
    calc (1 : R) = ⅟(2 : R) * 2 := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) h2
      _ = 0 := mul_zero _
  exact one_ne_zero hunit

/-- Unipotent shear `R`-linear automorphism `(x, y) ↦ (x + y, y)` of `R × R`. -/
@[expose]
def shearProdLinearEquiv (R : Type*) [CommRing R] : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  map_add' x y := Prod.ext (add_add_add_comm x.1 y.1 x.2 y.2) rfl
  map_smul' r x := Prod.ext (smul_add r x.1 x.2).symm rfl
  left_inv x := Prod.ext (add_sub_cancel_right x.1 x.2) rfl
  right_inv x := Prod.ext (sub_add_cancel x.1 x.2) rfl

/-- Definitional unfolding of `shearProdLinearEquiv`. -/
theorem shearProdLinearEquiv_def (R : Type*) [CommRing R] :
    shearProdLinearEquiv R =
      { toFun := fun x ↦ (x.1 + x.2, x.2)
        invFun := fun x ↦ (x.1 - x.2, x.2)
        map_add' := fun x y ↦ Prod.ext (add_add_add_comm x.1 y.1 x.2 y.2) rfl
        map_smul' := fun r x ↦ Prod.ext (smul_add r x.1 x.2).symm rfl
        left_inv := fun x ↦ Prod.ext (add_sub_cancel_right x.1 x.2) rfl
        right_inv := fun x ↦ Prod.ext (sub_add_cancel x.1 x.2) rfl } := rfl

/-- Pointwise evaluation of `shearProdLinearEquiv R` on `(x₁, x₂) : R × R`. -/
@[simp, grind =]
theorem shearProdLinearEquiv_apply (R : Type*) [CommRing R] (x : R × R) :
    shearProdLinearEquiv R x = (x.1 + x.2, x.2) := rfl

/-- Pointwise evaluation of `(shearProdLinearEquiv R).symm` on `(x₁, x₂) : R × R`. -/
@[simp, grind =]
theorem shearProdLinearEquiv_symm_apply (R : Type*) [CommRing R] (x : R × R) :
    (shearProdLinearEquiv R).symm x = (x.1 - x.2, x.2) := rfl

/-- Inner `R`-algebra automorphism `T ↦ U ∘ₗ T ∘ₗ U⁻¹` of `(R × R) →ₗ[R] (R × R)` given by
conjugation with `shearProdLinearEquiv R`. -/
@[expose]
def shearConjEndAlgEquiv (R : Type*) [CommRing R] :
    ((R × R) →ₗ[R] (R × R)) ≃ₐ[R] ((R × R) →ₗ[R] (R × R)) where
  toFun T :=
    (shearProdLinearEquiv R).toLinearMap.comp (T.comp (shearProdLinearEquiv R).symm.toLinearMap)
  invFun T :=
    (shearProdLinearEquiv R).symm.toLinearMap.comp (T.comp (shearProdLinearEquiv R).toLinearMap)
  left_inv T := LinearMap.ext fun x ↦ by simp
  right_inv T := LinearMap.ext fun x ↦ by simp
  map_mul' S T := LinearMap.ext fun x ↦ by simp
  map_add' S T := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' r T := LinearMap.ext fun x ↦ by simp

/-- Definitional unfolding of `shearConjEndAlgEquiv`. -/
theorem shearConjEndAlgEquiv_def (R : Type*) [CommRing R] :
    shearConjEndAlgEquiv R =
      { toFun := fun T ↦
          (shearProdLinearEquiv R).toLinearMap.comp
            (T.comp (shearProdLinearEquiv R).symm.toLinearMap)
        invFun := fun T ↦
          (shearProdLinearEquiv R).symm.toLinearMap.comp
            (T.comp (shearProdLinearEquiv R).toLinearMap)
        left_inv := fun T ↦ LinearMap.ext fun x ↦ by simp
        right_inv := fun T ↦ LinearMap.ext fun x ↦ by simp
        map_mul' := fun S T ↦ LinearMap.ext fun x ↦ by simp
        map_add' := fun S T ↦ by rw [LinearMap.add_comp, LinearMap.comp_add]
        map_smul' := fun r T ↦ LinearMap.ext fun x ↦ by simp } := rfl

/-- Pointwise evaluation of `shearConjEndAlgEquiv R` as conjugation by `shearProdLinearEquiv R`. -/
@[simp, grind =]
theorem shearConjEndAlgEquiv_apply (R : Type*) [CommRing R] (T : (R × R) →ₗ[R] (R × R)) :
    shearConjEndAlgEquiv R T =
      (shearProdLinearEquiv R).toLinearMap.comp
        (T.comp (shearProdLinearEquiv R).symm.toLinearMap) := rfl

/-- Pointwise evaluation of `(shearConjEndAlgEquiv R).symm`. -/
@[simp, grind =]
theorem shearConjEndAlgEquiv_symm_apply (R : Type*) [CommRing R] (T : (R × R) →ₗ[R] (R × R)) :
    (shearConjEndAlgEquiv R).symm T =
      (shearProdLinearEquiv R).symm.toLinearMap.comp
        (T.comp (shearProdLinearEquiv R).toLinearMap) := rfl

/-- Over any nontrivial commutative ring `R`, conjugation by `shearProdLinearEquiv R` is an
`R`-algebra automorphism of `(R × R) →ₗ[R] (R × R)` that does not preserve the internal
endomorphism superalgebra grading. -/
theorem not_isHomogeneous_shearConjEndAlgEquiv (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ LinearMap.IsHomogeneous (shearConjEndAlgEquiv R).toAlgHom.toLinearMap
        (LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R R R) (prodGrading R R R))
        (LinearMap.homogeneousSubmodule (R := R) (S := R)
          (prodGrading R R R) (prodGrading R R R)) 0 := by
  intro h
  have hP₀ : proj (prodGrading R R R) 0 ∈
      LinearMap.homogeneousSubmodule (R := R) (S := R)
        (prodGrading R R R) (prodGrading R R R) 0 :=
    LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_zero_proj_prodGrading_zero R)
  have hconj := h.map_mem hP₀
  rw [add_zero, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    LinearMap.mem_homogeneousSubmodule] at hconj
  have h01 : ((0 : R), (1 : R)) ∈ prodGrading R R R 1 := by rw [mem_prodGrading_one_iff]
  have himg := hconj.map_mem h01
  rw [add_zero, shearConjEndAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, shearProdLinearEquiv_symm_apply,
    zero_sub, proj_prodGrading_zero, shearProdLinearEquiv_apply, add_zero,
    mem_prodGrading_one_iff, neg_eq_zero] at himg
  exact one_ne_zero himg

end Superalgebra

end PaperLib
