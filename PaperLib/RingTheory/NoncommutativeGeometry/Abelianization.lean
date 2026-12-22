module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.Algebra.Algebra.CyclicQuotient

/-!
# Commutator Ideals, Cyclic Quotients, and Commutative Abelianization

This module develops the two-sided commutator ideal `TwoSidedIdeal.commutator A` of a (not
necessarily unital or associative) ring `A`, the semiring-congruence commutative abelianization
`Ring.Abelianization A` of an associative unital semiring `A`, its comparison with the cyclic
quotient `TauCeti.cyclicQuotient R A = A ⧸ TauCeti.commutatorSubmodule R A`, the abelianization
isomorphism for free associative algebras, and the matrix trace versus commutator ideal dichotomy.

## Main declarations

- `TwoSidedIdeal.commutator`, `TwoSidedIdeal.mul_sub_mul_mem_commutator`,
  `TwoSidedIdeal.map_mem_commutator`, `TwoSidedIdeal.commutator_eq_bot_iff_mul_comm`,
  `TwoSidedIdeal.commutator_le_ker_of_commRing`, `TwoSidedIdeal.commutatorSubmodule_le_commutator`:
  two-sided commutator ideal and comparison with `TauCeti.commutatorSubmodule`.
- `Ring.CommutatorRel`, `Ring.Abelianization`, `Ring.Abelianization.mk`,
  `Ring.Abelianization.mkAlgHom`, `Ring.Abelianization.liftEquiv`,
  `Ring.Abelianization.liftAlgEquiv`, `Ring.Abelianization.map`, `Ring.Abelianization.mapAlgHom`,
  `Ring.Abelianization.algEquivOfAlgEquiv`: commutative abelianization of semirings and algebras,
  its universal property, and functoriality.
- `Ring.Abelianization.ker_mk`, `Ring.Abelianization.quotientCommutatorEquiv`,
  `Ring.Abelianization.quotientCommutatorAlgEquiv`: identification of `Ring.Abelianization A` with
  `A ⧸ (TwoSidedIdeal.commutator A).asIdeal` over associative unital rings.
- `TauCeti.cyclicQuotientToAbelianization`, `TauCeti.cyclicQuotientToAbelianization_surjective`:
  canonical surjective `R`-linear map `TauCeti.cyclicQuotient R A →ₗ[R] Ring.Abelianization A`.
- `FreeAlgebra.abelianizationAlgEquiv`, `FreeAlgebra.abelianizationAlgEquiv_unique`: canonical
  `R`-algebra isomorphism `Ring.Abelianization (FreeAlgebra R X) ≃ₐ[R] MvPolynomial X R`.
- `TwoSidedIdeal.commutator_matrix_eq_top`, `Ring.Abelianization.subsingleton_matrix`,
  `TwoSidedIdeal.coe_commutatorSubmodule_matrix_ssubset_commutator`,
  `TauCeti.not_injective_cyclicQuotientToAbelianization_matrix`: matrix trace versus commutator
  ideal dichotomy and strict cyclic-to-abelianization kernel witnesses (reusing
  `Matrix.commutatorSubmodule_eq_ker_traceLinearMap` and `Matrix.cyclicQuotientTraceEquiv` from
  `PaperLib.Algebra.Algebra.CyclicQuotient`).
-/

@[expose] public section

/-! ### Two-sided commutator ideals -/

namespace TwoSidedIdeal

section NonUnitalNonAssocRing

variable (A : Type*) [NonUnitalNonAssocRing A]

/-- The two-sided commutator ideal $I_{\mathrm{comm}}(A)$ of a (not necessarily unital or
associative) ring `A`, defined as the smallest two-sided ideal containing all additive commutators
`x * y - y * x`. -/
def commutator : TwoSidedIdeal A :=
  TwoSidedIdeal.span (Set.range fun p : A × A ↦ p.1 * p.2 - p.2 * p.1)

/-- Explicit span formula for `TwoSidedIdeal.commutator`. -/
theorem commutator_def :
    commutator A = TwoSidedIdeal.span (Set.range fun p : A × A ↦ p.1 * p.2 - p.2 * p.1) := rfl

variable {A} {B F : Type*}

/-- Every additive commutator `x * y - y * x` belongs to `TwoSidedIdeal.commutator A`. -/
theorem mul_sub_mul_mem_commutator (x y : A) : x * y - y * x ∈ commutator A :=
  TwoSidedIdeal.subset_span ⟨(x, y), rfl⟩

/-- A two-sided ideal contains `TwoSidedIdeal.commutator A` iff it contains every additive
commutator `x * y - y * x`. -/
theorem commutator_le_iff {I : TwoSidedIdeal A} :
    commutator A ≤ I ↔ ∀ x y : A, x * y - y * x ∈ I := by
  rw [commutator_def, TwoSidedIdeal.span_le, Set.range_subset_iff]
  exact ⟨fun h x y ↦ h (x, y), fun h ⟨x, y⟩ ↦ h x y⟩

/-- A nonunital ring homomorphism into a nonunital nonassociative ring kills `commutator A` iff it
takes equal values on `x * y` and `y * x` for all `x, y : A`. -/
theorem commutator_le_ker_iff [NonUnitalNonAssocRing B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) :
    commutator A ≤ TwoSidedIdeal.ker f ↔ ∀ x y : A, f (x * y) = f (y * x) := by
  rw [commutator_le_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hzero : f (x * y - y * x) = 0 := (TwoSidedIdeal.mem_ker f).1 (h x y)
    rwa [map_sub, sub_eq_zero] at hzero
  · rw [TwoSidedIdeal.mem_ker, map_sub, h x y, sub_self]

/-- Any nonunital ring homomorphism carries `TwoSidedIdeal.commutator A` into
`TwoSidedIdeal.commutator B`. -/
theorem map_mem_commutator [NonUnitalNonAssocRing B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) {x : A} (hx : x ∈ commutator A) :
    f x ∈ commutator B := by
  have hle : commutator A ≤ (commutator B).comap f := by
    rw [commutator_le_iff]
    intro a b
    rw [TwoSidedIdeal.mem_comap, map_sub, map_mul, map_mul]
    exact mul_sub_mul_mem_commutator (f a) (f b)
  exact (TwoSidedIdeal.mem_comap f).1 (hle hx)

/-- The two-sided commutator ideal of `A` is `⊥` iff multiplication on `A` is commutative. -/
theorem commutator_eq_bot_iff_mul_comm : commutator A = ⊥ ↔ ∀ x y : A, x * y = y * x := by
  rw [← le_bot_iff, commutator_le_iff]
  simp only [TwoSidedIdeal.mem_bot, sub_eq_zero]

/-- Every nonunital ring homomorphism into a commutative (possibly nonunital) semiring vanishes on
`TwoSidedIdeal.commutator A`. -/
theorem commutator_le_ker_of_commRing [NonUnitalCommSemiring B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) : commutator A ≤ TwoSidedIdeal.ker f := by
  rw [commutator_le_iff]
  intro x y
  rw [TwoSidedIdeal.mem_ker, sub_eq_add_neg, map_add, map_mul, mul_comm (f x) (f y), ← map_mul,
    ← map_add, add_neg_cancel, map_zero]

end NonUnitalNonAssocRing

/-- On any commutative (possibly nonunital) ring, the two-sided commutator ideal vanishes. -/
@[simp, grind =]
theorem commutator_eq_bot_of_commRing (B : Type*) [NonUnitalCommRing B] : commutator B = ⊥ :=
  commutator_eq_bot_iff_mul_comm.2 mul_comm

section Algebra

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- Over any commutative semiring `R`, the additive commutator submodule
`TauCeti.commutatorSubmodule R A` of an associative unital `R`-algebra `A` is contained in
`(TwoSidedIdeal.commutator A).asIdeal` viewed as an `R`-submodule. -/
theorem commutatorSubmodule_le_commutator :
    TauCeti.commutatorSubmodule R A ≤ (commutator A).asIdeal.restrictScalars R := by
  let I : Ideal A := (commutator A).asIdeal
  let q : A →ₗ[R] A ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hker : LinearMap.ker q = I.restrictScalars R := by
    ext x; simp [q, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker, TauCeti.commutatorSubmodule_le_ker_iff]
  intro x y
  change Ideal.Quotient.mk I (x * y) = Ideal.Quotient.mk I (y * x)
  rw [Ideal.Quotient.eq]
  exact mul_sub_mul_mem_commutator x y

/-- Set-level inclusion `(TauCeti.commutatorSubmodule R A : Set A) ⊆ TwoSidedIdeal.commutator A`
for an associative unital `R`-algebra `A` over a commutative semiring `R`. -/
theorem coe_commutatorSubmodule_subset_commutator :
    (TauCeti.commutatorSubmodule R A : Set A) ⊆ commutator A :=
  commutatorSubmodule_le_commutator R A

end Algebra

end TwoSidedIdeal

/-! ### Commutative abelianization of semirings and algebras -/

namespace Ring

/-- Generating relation `(a * b, b * a)` for the commutative abelianization congruence on `A`. -/
def CommutatorRel (A : Type*) [Mul A] (x y : A) : Prop := ∃ a b : A, x = a * b ∧ y = b * a

/-- Explicit existential formula for `Ring.CommutatorRel`. -/
theorem commutatorRel_def (A : Type*) [Mul A] (x y : A) :
    CommutatorRel A x y = ∃ a b : A, x = a * b ∧ y = b * a := rfl

/-- `Ring.CommutatorRel A x y` holds iff `x = a * b` and `y = b * a` for some `a, b : A`. -/
@[grind =] theorem commutatorRel_iff {A : Type*} [Mul A] {x y : A} :
    CommutatorRel A x y ↔ ∃ a b : A, x = a * b ∧ y = b * a := Iff.rfl

/-- Every pair of reversed products `(a * b, b * a)` satisfies `Ring.CommutatorRel A`. -/
theorem commutatorRel_mul_comm {A : Type*} [Mul A] (a b : A) :
    CommutatorRel A (a * b) (b * a) := ⟨a, b, rfl, rfl⟩

/-- The commutative abelianization $A^{\mathrm{ab}}$ of an associative unital semiring `A`,
constructed as `RingQuot (Ring.CommutatorRel A)`. -/
def Abelianization (A : Type*) [Semiring A] : Type _ := RingQuot (CommutatorRel A)

namespace Abelianization

section Semiring

variable (A : Type*) [Semiring A]

/-- Semiring structure on `Ring.Abelianization A` inherited from `RingQuot`. -/
instance instSemiring : Semiring (Abelianization A) :=
  inferInstanceAs (Semiring (RingQuot (CommutatorRel A)))

/-- Default element `0` of `Ring.Abelianization A`. -/
instance instInhabited : Inhabited (Abelianization A) :=
  inferInstanceAs (Inhabited (RingQuot (CommutatorRel A)))

/-- Canonical surjective semiring homomorphism $\pi_{\mathrm{ab}} : A \to A^{\mathrm{ab}}$. -/
def mk : A →+* Abelianization A := RingQuot.mkRingHom (CommutatorRel A)

/-- Explicit `RingQuot.mkRingHom` formula for `Ring.Abelianization.mk`. -/
theorem mk_def : mk A = RingQuot.mkRingHom (CommutatorRel A) := rfl

/-- The canonical projection `Ring.Abelianization.mk A` is surjective. -/
theorem mk_surjective : Function.Surjective (mk A) :=
  RingQuot.mkRingHom_surjective (CommutatorRel A)

variable {A}

/-- Elements related by `Ring.CommutatorRel A` have equal images in `Ring.Abelianization A`. -/
theorem mk_rel {x y : A} (h : CommutatorRel A x y) : mk A x = mk A y := RingQuot.mkRingHom_rel h

/-- Products in opposite orders have equal images under `Ring.Abelianization.mk A`. -/
theorem mk_mul_comm (x y : A) : mk A (x * y) = mk A (y * x) := mk_rel (commutatorRel_mul_comm x y)

variable (A) in
/-- Commutative semiring structure on `Ring.Abelianization A` via `mk_surjective` and
`RingQuot.mkRingHom_rel`. -/
instance instCommSemiring : CommSemiring (Abelianization A) where
  __ := instSemiring A
  mul_comm := by
    intro x y
    obtain ⟨a, rfl⟩ := mk_surjective A x
    obtain ⟨b, rfl⟩ := mk_surjective A y
    rw [← map_mul, ← map_mul]
    exact mk_mul_comm a b

variable {B C : Type*}

/-- Two semiring homomorphisms out of `Ring.Abelianization A` coincide whenever their
precompositions with `Ring.Abelianization.mk A` coincide. -/
@[ext 1100] theorem hom_ext [NonAssocSemiring B] ⦃f g : Abelianization A →+* B⦄
    (h : f.comp (mk A) = g.comp (mk A)) : f = g := RingQuot.ringQuot_ext f g h

/-- Universal property of `Ring.Abelianization A`: precomposition with `mk A` is a bijection
`(Abelianization A →+* B) ≃ (A →+* B)` for every commutative semiring `B`. -/
def liftEquiv [CommSemiring B] : (Abelianization A →+* B) ≃ (A →+* B) where
  toFun φ := φ.comp (mk A)
  invFun f := RingQuot.lift ⟨f, by rintro _ _ ⟨a, b, rfl, rfl⟩; simp only [map_mul, mul_comm]⟩
  left_inv φ := by ext a; exact RingQuot.lift_mkRingHom_apply (φ.comp (mk A)) _ a
  right_inv f := by ext a; exact RingQuot.lift_mkRingHom_apply f _ a

/-- Forward evaluation of `Ring.Abelianization.liftEquiv` is precomposition with `mk A`. -/
@[simp, grind =] theorem liftEquiv_apply [CommSemiring B] (φ : Abelianization A →+* B) :
    liftEquiv φ = φ.comp (mk A) := rfl

/-- Evaluating `liftEquiv.symm f` on `mk A a` recovers `f a`. -/
@[simp, grind =] theorem liftEquiv_symm_mk [CommSemiring B] (f : A →+* B) (a : A) :
    (liftEquiv.symm f) (mk A a) = f a := RingQuot.lift_mkRingHom_apply f _ a

/-- Precomposing `liftEquiv.symm f` with `mk A` recovers `f`. -/
@[simp, grind =] theorem liftEquiv_symm_comp_mk [CommSemiring B] (f : A →+* B) :
    (liftEquiv.symm f).comp (mk A) = f := RingHom.ext (liftEquiv_symm_mk f)

/-- Functorial action of `Ring.Abelianization` on unital semiring homomorphisms. -/
def map [Semiring B] (f : A →+* B) : Abelianization A →+* Abelianization B :=
  liftEquiv.symm ((mk B).comp f)

/-- Explicit `liftEquiv.symm` formula for `Ring.Abelianization.map`. -/
theorem map_def [Semiring B] (f : A →+* B) : map f = liftEquiv.symm ((mk B).comp f) := rfl

/-- Action of `Ring.Abelianization.map f` on `mk A a`. -/
@[simp, grind =] theorem map_mk [Semiring B] (f : A →+* B) (a : A) : map f (mk A a) = mk B (f a) :=
  liftEquiv_symm_mk ((mk B).comp f) a

/-- Naturality square `(map f).comp (mk A) = (mk B).comp f`. -/
@[simp, grind =]
theorem map_comp_mk [Semiring B] (f : A →+* B) : (map f).comp (mk A) = (mk B).comp f :=
  RingHom.ext (map_mk f)

variable (A) in
/-- `Ring.Abelianization.map` preserves the identity semiring homomorphism. -/
@[simp, grind =] theorem map_id : map (RingHom.id A) = RingHom.id (Abelianization A) := by
  ext a; simp

/-- `Ring.Abelianization.map` preserves composition of semiring homomorphisms. -/
@[simp, grind =] theorem map_comp [Semiring B] [Semiring C] (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = (map g).comp (map f) := by
  ext a; simp

/-- Surjective semiring homomorphisms induce surjective maps on commutative abelianizations. -/
theorem map_surjective [Semiring B] {f : A →+* B} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  intro y
  obtain ⟨b, rfl⟩ := mk_surjective B y
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨mk A a, map_mk f a⟩

end Semiring

section Algebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- `R`-algebra structure on `Ring.Abelianization A` inherited from `RingQuot`. -/
instance instAlgebra : Algebra R (Abelianization A) :=
  inferInstanceAs (Algebra R (RingQuot (CommutatorRel A)))

/-- Canonical surjective `R`-algebra homomorphism $\pi_{\mathrm{ab}} : A \to A^{\mathrm{ab}}$. -/
def mkAlgHom : A →ₐ[R] Abelianization A := RingQuot.mkAlgHom R (CommutatorRel A)

/-- Explicit `RingQuot.mkAlgHom` formula for `Ring.Abelianization.mkAlgHom`. -/
theorem mkAlgHom_def : mkAlgHom R A = RingQuot.mkAlgHom R (CommutatorRel A) := rfl

/-- Underlying ring homomorphism of `Ring.Abelianization.mkAlgHom R A` is `mk A`. -/
@[simp, grind =] theorem coe_mkAlgHom : (mkAlgHom R A : A →+* Abelianization A) = mk A :=
  RingQuot.mkAlgHom_coe R (CommutatorRel A)

/-- Pointwise agreement of `Ring.Abelianization.mkAlgHom R A` with `Ring.Abelianization.mk A`. -/
theorem mkAlgHom_apply (a : A) : mkAlgHom R A a = mk A a := DFunLike.congr_fun (coe_mkAlgHom R A) a

/-- The canonical `R`-algebra projection `Ring.Abelianization.mkAlgHom R A` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R A) :=
  RingQuot.mkAlgHom_surjective R (CommutatorRel A)

end Algebra

section LiftAlg

variable (R A B : Type*) [CommSemiring R] [Semiring A] [CommSemiring B] [Algebra R A] [Algebra R B]

/-- Universal property of `Ring.Abelianization A` for `R`-algebra homomorphisms: precomposition
with `mkAlgHom R A` is a bijection `(Abelianization A →ₐ[R] B) ≃ (A →ₐ[R] B)` for every
commutative `R`-algebra `B`. -/
def liftAlgEquiv : (Abelianization A →ₐ[R] B) ≃ (A →ₐ[R] B) where
  toFun φ := φ.comp (mkAlgHom R A)
  invFun f := RingQuot.liftAlgHom R
    ⟨f, by rintro _ _ ⟨a, b, rfl, rfl⟩; simp only [map_mul, mul_comm]⟩
  left_inv φ := by
    refine RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun a ↦ ?_)
    exact RingQuot.liftAlgHom_mkAlgHom_apply R (φ.comp (mkAlgHom R A)) _ a
  right_inv f := AlgHom.ext fun a ↦ RingQuot.liftAlgHom_mkAlgHom_apply R f _ a

/-- Forward evaluation of `Ring.Abelianization.liftAlgEquiv` is precomposition with `mkAlgHom`. -/
@[simp, grind =] theorem liftAlgEquiv_apply (φ : Abelianization A →ₐ[R] B) :
    liftAlgEquiv R A B φ = φ.comp (mkAlgHom R A) := rfl

/-- Evaluating `(liftAlgEquiv R A B).symm f` on `mkAlgHom R A a` recovers `f a`. -/
@[simp, grind =] theorem liftAlgEquiv_symm_mkAlgHom (f : A →ₐ[R] B) (a : A) :
    ((liftAlgEquiv R A B).symm f) (mkAlgHom R A a) = f a :=
  RingQuot.liftAlgHom_mkAlgHom_apply R f _ a

/-- Evaluating `(liftAlgEquiv R A B).symm f` on `mk A a` recovers `f a`. -/
@[simp, grind =] theorem liftAlgEquiv_symm_mk (f : A →ₐ[R] B) (a : A) :
    ((liftAlgEquiv R A B).symm f) (mk A a) = f a := by
  rw [← mkAlgHom_apply R A, liftAlgEquiv_symm_mkAlgHom]

/-- Precomposing `(liftAlgEquiv R A B).symm f` with `mkAlgHom R A` recovers `f`. -/
@[simp, grind =] theorem liftAlgEquiv_symm_comp_mkAlgHom (f : A →ₐ[R] B) :
    ((liftAlgEquiv R A B).symm f).comp (mkAlgHom R A) = f :=
  AlgHom.ext (liftAlgEquiv_symm_mkAlgHom R A B f)

end LiftAlg

section Algebra

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Products in opposite orders have equal images under `Ring.Abelianization.mkAlgHom R A`. -/
theorem mkAlgHom_mul_comm (x y : A) : mkAlgHom R A (x * y) = mkAlgHom R A (y * x) := by
  rw [mkAlgHom_apply, mkAlgHom_apply, mk_mul_comm]

/-- Two `R`-algebra homomorphisms out of `Ring.Abelianization A` coincide whenever their
precompositions with `Ring.Abelianization.mkAlgHom R A` coincide. -/
@[ext 1100] theorem algHom_ext [Semiring B] [Algebra R B] ⦃f g : Abelianization A →ₐ[R] B⦄
    (h : f.comp (mkAlgHom R A) = g.comp (mkAlgHom R A)) : f = g := RingQuot.ringQuot_ext' R f g h

/-- Functorial action of `Ring.Abelianization` on `R`-algebra homomorphisms. -/
def mapAlgHom [Semiring B] [Algebra R B] (f : A →ₐ[R] B) :
    Abelianization A →ₐ[R] Abelianization B :=
  (liftAlgEquiv R A (Abelianization B)).symm ((mkAlgHom R B).comp f)

/-- Explicit `liftAlgEquiv.symm` formula for `Ring.Abelianization.mapAlgHom`. -/
theorem mapAlgHom_def [Semiring B] [Algebra R B] (f : A →ₐ[R] B) :
    mapAlgHom f = (liftAlgEquiv R A (Abelianization B)).symm ((mkAlgHom R B).comp f) := rfl

/-- Action of `Ring.Abelianization.mapAlgHom f` on `mkAlgHom R A a`. -/
@[simp, grind =] theorem mapAlgHom_mkAlgHom [Semiring B] [Algebra R B] (f : A →ₐ[R] B) (a : A) :
    mapAlgHom f (mkAlgHom R A a) = mkAlgHom R B (f a) :=
  liftAlgEquiv_symm_mkAlgHom R A (Abelianization B) ((mkAlgHom R B).comp f) a

/-- Action of `Ring.Abelianization.mapAlgHom f` on `mk A a`. -/
@[simp, grind =] theorem mapAlgHom_mk [Semiring B] [Algebra R B] (f : A →ₐ[R] B) (a : A) :
    mapAlgHom f (mk A a) = mk B (f a) := by
  rw [← mkAlgHom_apply R A, mapAlgHom_mkAlgHom, mkAlgHom_apply]

/-- Underlying ring homomorphism of `Ring.Abelianization.mapAlgHom f` is `map (f : A →+* B)`. -/
@[simp, grind =] theorem coe_mapAlgHom [Semiring B] [Algebra R B] (f : A →ₐ[R] B) :
    (mapAlgHom f : Abelianization A →+* Abelianization B) = map (f : A →+* B) := by
  ext a; simp

/-- Naturality square `(mapAlgHom f).comp (mkAlgHom R A) = (mkAlgHom R B).comp f`. -/
@[simp, grind =] theorem mapAlgHom_comp_mkAlgHom [Semiring B] [Algebra R B] (f : A →ₐ[R] B) :
    (mapAlgHom f).comp (mkAlgHom R A) = (mkAlgHom R B).comp f := AlgHom.ext (mapAlgHom_mkAlgHom f)

variable (R A) in
/-- `Ring.Abelianization.mapAlgHom` preserves the identity `R`-algebra homomorphism. -/
@[simp, grind =]
theorem mapAlgHom_id : mapAlgHom (AlgHom.id R A) = AlgHom.id R (Abelianization A) := by
  ext a; simp

/-- `Ring.Abelianization.mapAlgHom` preserves composition of `R`-algebra homomorphisms. -/
@[simp, grind =] theorem mapAlgHom_comp [Semiring B] [Semiring C] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    mapAlgHom (g.comp f) = (mapAlgHom g).comp (mapAlgHom f) := by
  ext a; simp

/-- `R`-algebra isomorphism `Abelianization A ≃ₐ[R] Abelianization B` induced by `e : A ≃ₐ[R] B`. -/
def algEquivOfAlgEquiv [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    Abelianization A ≃ₐ[R] Abelianization B :=
  AlgEquiv.ofAlgHom (mapAlgHom e.toAlgHom) (mapAlgHom e.symm.toAlgHom)
    (by ext b; simp) (by ext a; simp)

/-- Underlying `AlgHom` formula for `Ring.Abelianization.algEquivOfAlgEquiv`. -/
theorem algEquivOfAlgEquiv_def [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (algEquivOfAlgEquiv e).toAlgHom = mapAlgHom e.toAlgHom := rfl

/-- Action of `Ring.Abelianization.algEquivOfAlgEquiv e` on `mkAlgHom R A a`. -/
@[simp, grind =]
theorem algEquivOfAlgEquiv_mkAlgHom [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    algEquivOfAlgEquiv e (mkAlgHom R A a) = mkAlgHom R B (e a) := mapAlgHom_mkAlgHom e.toAlgHom a

/-- Action of `Ring.Abelianization.algEquivOfAlgEquiv e` on `mk A a`. -/
@[simp, grind =] theorem algEquivOfAlgEquiv_mk [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    algEquivOfAlgEquiv e (mk A a) = mk B (e a) := mapAlgHom_mk e.toAlgHom a

/-- Inverse of `Ring.Abelianization.algEquivOfAlgEquiv e` is `algEquivOfAlgEquiv e.symm`. -/
@[simp, grind =] theorem algEquivOfAlgEquiv_symm [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (algEquivOfAlgEquiv e).symm = algEquivOfAlgEquiv e.symm := rfl

variable (R A) in
/-- `Ring.Abelianization.algEquivOfAlgEquiv` sends `AlgEquiv.refl` to `AlgEquiv.refl`. -/
@[simp, grind =] theorem algEquivOfAlgEquiv_refl :
    algEquivOfAlgEquiv (AlgEquiv.refl : A ≃ₐ[R] A) = AlgEquiv.refl := by
  ext x
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective R A x
  simp

end Algebra

section Towers

/-- Scalar tower compatibility on `Ring.Abelianization A`. -/
instance instIsScalarTower (R S A : Type*) [CommSemiring R] [CommSemiring S] [SMul R S]
    [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] :
    IsScalarTower R S (Abelianization A) :=
  inferInstanceAs (IsScalarTower R S (RingQuot (CommutatorRel A)))

/-- Commuting scalar actions on `Ring.Abelianization A`. -/
instance instSMulCommClass (R S A : Type*) [CommSemiring R] [CommSemiring S]
    [Semiring A] [Algebra R A] [Algebra S A] [SMulCommClass R S A] :
    SMulCommClass R S (Abelianization A) :=
  inferInstanceAs (SMulCommClass R S (RingQuot (CommutatorRel A)))

end Towers

section Ring

variable (A : Type*) [Ring A]

/-- Ring structure on `Ring.Abelianization A` when `A` is a ring. -/
instance instRing : Ring (Abelianization A) :=
    inferInstanceAs (Ring (RingQuot (CommutatorRel A)))

/-- Commutative ring structure on `Ring.Abelianization A` when `A` is a ring. -/
instance instCommRing : CommRing (Abelianization A) :=
  { instRing A, instCommSemiring A with }

/-- Canonical ring homomorphism $A^{\mathrm{ab}} \to A / I_{\mathrm{comm}}(A)$ descending
`Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal`. -/
def toQuotientCommutator :
    Abelianization A →+* A ⧸ (TwoSidedIdeal.commutator A).asIdeal :=
  RingQuot.lift ⟨Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal, by
    rintro _ _ ⟨a, b, rfl, rfl⟩
    rw [Ideal.Quotient.eq]
    exact TwoSidedIdeal.mul_sub_mul_mem_commutator a b⟩

/-- Evaluation of `toQuotientCommutator A` on `mk A a`. -/
@[simp, grind =] theorem toQuotientCommutator_mk (a : A) :
    toQuotientCommutator A (mk A a) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a :=
  RingQuot.lift_mkRingHom_apply _ _ a

/-- Canonical ring isomorphism $A^{\mathrm{ab}} \simeq A / I_{\mathrm{comm}}(A)$ between the
semiring-congruence abelianization of an associative unital ring `A` and its quotient by
`(TwoSidedIdeal.commutator A).asIdeal`. -/
def quotientCommutatorEquiv :
    Abelianization A ≃+* A ⧸ (TwoSidedIdeal.commutator A).asIdeal :=
  RingEquiv.ofRingHom
    (toQuotientCommutator A)
    (Ideal.Quotient.lift (TwoSidedIdeal.commutator A).asIdeal (mk A) fun x hx ↦
      (TwoSidedIdeal.mem_ker (mk A)).1 <|
        TwoSidedIdeal.commutator_le_ker_of_commRing (mk A) (TwoSidedIdeal.mem_asIdeal.1 hx))
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp)
    (hom_ext <| RingHom.ext fun a ↦ by simp)

/-- Forward action of `quotientCommutatorEquiv A` on `mk A a`. -/
@[simp, grind =] theorem quotientCommutatorEquiv_mk (a : A) :
    quotientCommutatorEquiv A (mk A a) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a := by
  simp [quotientCommutatorEquiv]

/-- Inverse action of `quotientCommutatorEquiv A` on a quotient coset. -/
@[simp, grind =] theorem quotientCommutatorEquiv_symm_mk (a : A) :
    (quotientCommutatorEquiv A).symm
        (Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a) = mk A a := rfl

/-- Over an associative unital ring `A`, `RingHom.ker (mk A)` equals
`(TwoSidedIdeal.commutator A).asIdeal`. -/
@[simp, grind =] theorem ker_mk : RingHom.ker (mk A) = (TwoSidedIdeal.commutator A).asIdeal := by
  ext a
  rw [RingHom.mem_ker, ← (quotientCommutatorEquiv A).map_eq_zero_iff,
    quotientCommutatorEquiv_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- Over an associative unital ring `A`, `TwoSidedIdeal.ker (mk A)` equals
`TwoSidedIdeal.commutator A`. -/
@[simp, grind =]
theorem twoSidedIdeal_ker_mk : TwoSidedIdeal.ker (mk A) = TwoSidedIdeal.commutator A := by
  ext a
  rw [TwoSidedIdeal.mem_ker, ← RingHom.mem_ker, ker_mk, TwoSidedIdeal.mem_asIdeal]

variable {A}

/-- An element of a ring `A` maps to `0` in `Ring.Abelianization A` iff it belongs to
`TwoSidedIdeal.commutator A`. -/
theorem mk_eq_zero_iff {a : A} : mk A a = 0 ↔ a ∈ TwoSidedIdeal.commutator A := by
  rw [← RingHom.mem_ker, ker_mk, TwoSidedIdeal.mem_asIdeal]

/-- Two elements of a ring `A` have equal images in `Ring.Abelianization A` iff their difference
belongs to `TwoSidedIdeal.commutator A`. -/
theorem mk_eq_mk_iff {a b : A} : mk A a = mk A b ↔ a - b ∈ TwoSidedIdeal.commutator A := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

variable (A)

/-- The commutative abelianization of a ring `A` is subsingleton iff
`TwoSidedIdeal.commutator A = ⊤`. -/
theorem subsingleton_iff_commutator_eq_top :
    Subsingleton (Abelianization A) ↔ TwoSidedIdeal.commutator A = ⊤ := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm, ← map_one (mk A), mk_eq_zero_iff,
    TwoSidedIdeal.one_mem_iff]

/-- The commutative abelianization of a ring `A` is nontrivial iff
`TwoSidedIdeal.commutator A ≠ ⊤`. -/
theorem nontrivial_iff_commutator_ne_top :
    Nontrivial (Abelianization A) ↔ TwoSidedIdeal.commutator A ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff_commutator_eq_top]

end Ring

section RingAlgebraEquiv

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- Canonical `R`-algebra homomorphism $A^{\mathrm{ab}} \to_R A / I_{\mathrm{comm}}(A)$ descending
`Ideal.Quotient.mkₐ R (TwoSidedIdeal.commutator A).asIdeal`. -/
def toQuotientCommutatorAlgHom :
    Abelianization A →ₐ[R] A ⧸ (TwoSidedIdeal.commutator A).asIdeal :=
  RingQuot.liftAlgHom R ⟨Ideal.Quotient.mkₐ R (TwoSidedIdeal.commutator A).asIdeal, by
    rintro _ _ ⟨a, b, rfl, rfl⟩
    change Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal (a * b) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal (b * a)
    rw [Ideal.Quotient.eq]
    exact TwoSidedIdeal.mul_sub_mul_mem_commutator a b⟩

/-- Evaluation of `toQuotientCommutatorAlgHom R A` on `mkAlgHom R A a`. -/
@[simp, grind =] theorem toQuotientCommutatorAlgHom_mkAlgHom (a : A) :
    toQuotientCommutatorAlgHom R A (mkAlgHom R A a) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ _ a

/-- Canonical `R`-algebra isomorphism $A^{\mathrm{ab}} \simeq_R A / I_{\mathrm{comm}}(A)$ for an
associative unital `R`-algebra `A` over a commutative semiring `R`. -/
def quotientCommutatorAlgEquiv :
    Abelianization A ≃ₐ[R] A ⧸ (TwoSidedIdeal.commutator A).asIdeal :=
  AlgEquiv.ofAlgHom
    (toQuotientCommutatorAlgHom R A)
    (Ideal.Quotient.liftₐ (TwoSidedIdeal.commutator A).asIdeal (mkAlgHom R A) fun x hx ↦ by
      rw [mkAlgHom_apply]
      exact mk_eq_zero_iff.2 (TwoSidedIdeal.mem_asIdeal.1 hx))
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [← mkAlgHom_apply R A])
    (algHom_ext <| AlgHom.ext fun a ↦ by simp [← mkAlgHom_apply R A])

/-- Forward action of `quotientCommutatorAlgEquiv R A` on `mkAlgHom R A a`. -/
@[simp, grind =] theorem quotientCommutatorAlgEquiv_mkAlgHom (a : A) :
    quotientCommutatorAlgEquiv R A (mkAlgHom R A a) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a := by
  simp [quotientCommutatorAlgEquiv]

/-- Forward action of `quotientCommutatorAlgEquiv R A` on `mk A a`. -/
@[simp, grind =] theorem quotientCommutatorAlgEquiv_mk (a : A) :
    quotientCommutatorAlgEquiv R A (mk A a) =
      Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a := by
  rw [← mkAlgHom_apply R A, quotientCommutatorAlgEquiv_mkAlgHom]

/-- Inverse action of `quotientCommutatorAlgEquiv R A` on a quotient coset. -/
@[simp, grind =] theorem quotientCommutatorAlgEquiv_symm_mk (a : A) :
    (quotientCommutatorAlgEquiv R A).symm
        (Ideal.Quotient.mk (TwoSidedIdeal.commutator A).asIdeal a) = mk A a := by
  simp [quotientCommutatorAlgEquiv]

/-- Underlying ring isomorphism of `quotientCommutatorAlgEquiv R A` is
`quotientCommutatorEquiv A`. -/
@[simp, grind =] theorem toRingEquiv_quotientCommutatorAlgEquiv :
    (quotientCommutatorAlgEquiv R A).toRingEquiv = quotientCommutatorEquiv A := by
  ext x
  obtain ⟨a, rfl⟩ := mk_surjective A x
  simp

end RingAlgebraEquiv

end Abelianization

end Ring

/-! ### Cyclic quotient comparison map -/

namespace TauCeti

section CyclicComparison

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Canonical surjective `R`-linear comparison map
$q^{\mathrm{cyc}}_{A/R} : A / [A, A]_R \twoheadrightarrow A^{\mathrm{ab}}$ descending
`Ring.Abelianization.mkAlgHom R A` through `TauCeti.cyclicQuotient R A`. -/
def cyclicQuotientToAbelianization :
    TauCeti.cyclicQuotient R A →ₗ[R] Ring.Abelianization A :=
  Submodule.liftQ (TauCeti.commutatorSubmodule R A)
    (Ring.Abelianization.mkAlgHom R A).toLinearMap <|
    (TauCeti.commutatorSubmodule_le_ker_iff _).2 fun x y ↦
      Ring.Abelianization.mkAlgHom_mul_comm x y

/-- Explicit `Submodule.liftQ` formula for `TauCeti.cyclicQuotientToAbelianization`. -/
theorem cyclicQuotientToAbelianization_def :
    cyclicQuotientToAbelianization R A =
      Submodule.liftQ (TauCeti.commutatorSubmodule R A)
        (Ring.Abelianization.mkAlgHom R A).toLinearMap
        ((TauCeti.commutatorSubmodule_le_ker_iff _).2 fun x y ↦
          Ring.Abelianization.mkAlgHom_mul_comm x y) := rfl

/-- Evaluation of `TauCeti.cyclicQuotientToAbelianization R A` on a cyclic quotient coset. -/
@[simp, grind =] theorem cyclicQuotientToAbelianization_mk (a : A) :
    cyclicQuotientToAbelianization R A (Submodule.Quotient.mk a) =
      Ring.Abelianization.mk A a := Ring.Abelianization.mkAlgHom_apply R A a

/-- Precomposing `TauCeti.cyclicQuotientToAbelianization R A` with the cyclic quotient map
recovers `Ring.Abelianization.mkAlgHom R A`. -/
@[simp, grind =] theorem cyclicQuotientToAbelianization_comp_mkQ :
    (cyclicQuotientToAbelianization R A).comp (TauCeti.commutatorSubmodule R A).mkQ =
      (Ring.Abelianization.mkAlgHom R A).toLinearMap := Submodule.liftQ_mkQ _ _ _

/-- The comparison homomorphism `TauCeti.cyclicQuotientToAbelianization R A` is surjective. -/
theorem cyclicQuotientToAbelianization_surjective :
    Function.Surjective (cyclicQuotientToAbelianization R A) := by
  intro y
  obtain ⟨a, rfl⟩ := Ring.Abelianization.mk_surjective A y
  exact ⟨Submodule.Quotient.mk a, cyclicQuotientToAbelianization_mk R A a⟩

end CyclicComparison

end TauCeti

/-! ### Abelianization of free associative algebras -/

namespace FreeAlgebra

section Abelianization

variable (R X : Type*) [CommSemiring R]

/-- The commutative abelianization of `FreeAlgebra R X` over a commutative semiring `R` is
canonically isomorphic as an `R`-algebra to `MvPolynomial X R`. -/
noncomputable def abelianizationAlgEquiv :
    Ring.Abelianization (FreeAlgebra R X) ≃ₐ[R] MvPolynomial X R :=
  AlgEquiv.ofAlgHom
    ((Ring.Abelianization.liftAlgEquiv R (FreeAlgebra R X) (MvPolynomial X R)).symm
      (FreeAlgebra.lift R MvPolynomial.X))
    (MvPolynomial.aeval fun x : X ↦
      Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x))
    (MvPolynomial.algHom_ext fun x ↦ by simp)
    (Ring.Abelianization.algHom_ext <| FreeAlgebra.hom_ext <| funext fun x ↦ by simp)

/-- Forward `AlgHom` formula for `FreeAlgebra.abelianizationAlgEquiv`. -/
theorem abelianizationAlgEquiv_toAlgHom :
    (abelianizationAlgEquiv R X).toAlgHom =
      (Ring.Abelianization.liftAlgEquiv R (FreeAlgebra R X) (MvPolynomial X R)).symm
        (FreeAlgebra.lift R MvPolynomial.X) := AlgHom.ext fun _ ↦ rfl

/-- Inverse `AlgHom` formula for `FreeAlgebra.abelianizationAlgEquiv`. -/
theorem abelianizationAlgEquiv_symm_toAlgHom :
    (abelianizationAlgEquiv R X).symm.toAlgHom =
      MvPolynomial.aeval fun x : X ↦
        Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x) :=
  AlgHom.ext fun _ ↦ rfl

/-- `FreeAlgebra.abelianizationAlgEquiv R X` sends `mkAlgHom R _ (FreeAlgebra.ι R x)` to
`MvPolynomial.X x`. -/
@[simp, grind =] theorem abelianizationAlgEquiv_mkAlgHom_ι (x : X) :
    abelianizationAlgEquiv R X
        (Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
      MvPolynomial.X x := by
  simp [abelianizationAlgEquiv]

/-- `FreeAlgebra.abelianizationAlgEquiv R X` sends `mk _ (FreeAlgebra.ι R x)` to
`MvPolynomial.X x`. -/
@[simp, grind =] theorem abelianizationAlgEquiv_mk_ι (x : X) :
    abelianizationAlgEquiv R X
        (Ring.Abelianization.mk (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
      MvPolynomial.X x := by
  rw [← Ring.Abelianization.mkAlgHom_apply R (FreeAlgebra R X), abelianizationAlgEquiv_mkAlgHom_ι]

/-- `(FreeAlgebra.abelianizationAlgEquiv R X).symm` sends `MvPolynomial.X x` to
`mkAlgHom R _ (FreeAlgebra.ι R x)`. -/
@[simp, grind =] theorem abelianizationAlgEquiv_symm_X (x : X) :
    (abelianizationAlgEquiv R X).symm (MvPolynomial.X x) =
      Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x) := by
  simp [abelianizationAlgEquiv]

variable {R X} in
/-- Uniqueness of the `R`-algebra homomorphism `Ring.Abelianization (FreeAlgebra R X) →ₐ[R]
MvPolynomial X R` sending `mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x)` to
`MvPolynomial.X x`. -/
theorem abelianizationAlgHom_unique
    {φ : Ring.Abelianization (FreeAlgebra R X) →ₐ[R] MvPolynomial X R}
    (hφ : ∀ x : X,
      φ (Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
        MvPolynomial.X x) :
    φ = (abelianizationAlgEquiv R X).toAlgHom :=
  Ring.Abelianization.algHom_ext <| FreeAlgebra.hom_ext <| funext fun x ↦ by
    simpa only [AlgHom.comp_apply, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      abelianizationAlgEquiv_mkAlgHom_ι] using hφ x

variable {R X} in
/-- Uniqueness of the `R`-algebra isomorphism `Ring.Abelianization (FreeAlgebra R X) ≃ₐ[R]
MvPolynomial X R` sending `mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x)` to
`MvPolynomial.X x`. -/
theorem abelianizationAlgEquiv_unique
    {e : Ring.Abelianization (FreeAlgebra R X) ≃ₐ[R] MvPolynomial X R}
    (he : ∀ x : X,
      e (Ring.Abelianization.mkAlgHom R (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
        MvPolynomial.X x) :
    e = abelianizationAlgEquiv R X :=
  AlgEquiv.ext fun z ↦ DFunLike.congr_fun (abelianizationAlgHom_unique (φ := e.toAlgHom) he) z

/-- Whenever `R` is nontrivial, `Ring.Abelianization (FreeAlgebra R X)` is nontrivial. -/
instance instNontrivialAbelianization [Nontrivial R] :
    Nontrivial (Ring.Abelianization (FreeAlgebra R X)) :=
  (abelianizationAlgEquiv R X).toEquiv.nontrivial

end Abelianization

end FreeAlgebra

/-! ### Matrix trace versus commutator ideal dichotomy -/

namespace TauCeti

section MatrixTrace

variable {R n : Type*} [CommRing R] [Fintype n] [Nonempty n]

/-- When `R` is nontrivial and `n` is finite and nonempty, `TauCeti.cyclicQuotient R (Matrix n n R)`
is nontrivial. -/
instance instNontrivialCyclicQuotientMatrix [Nontrivial R] :
    Nontrivial (TauCeti.cyclicQuotient R (Matrix n n R)) :=
  (Matrix.cyclicQuotientTraceEquiv n R).toEquiv.nontrivial

end MatrixTrace

end TauCeti

namespace TwoSidedIdeal

/-- Whenever `R` is a unital ring and `n` is a finite index type with at least two distinct
elements, `TwoSidedIdeal.commutator (Matrix n n R) = ⊤`. -/
@[simp] theorem commutator_matrix_eq_top {R n : Type*} [Ring R] [Fintype n] [Nontrivial n] :
    commutator (Matrix n n R) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro M _
  have hsingle : ∀ a b : n, ∀ r : R, Matrix.single a b r ∈ commutator (Matrix n n R) := by
    intro a b r
    obtain ⟨j, hj⟩ := exists_ne a
    have hcomm : Matrix.single a a 1 - Matrix.single j j 1 ∈ commutator (Matrix n n R) := by
      simpa using mul_sub_mul_mem_commutator (Matrix.single a j (1 : R)) (Matrix.single j a 1)
    have hleft := (commutator (Matrix n n R)).mul_mem_left (Matrix.single a a r) _ hcomm
    have hboth := (commutator (Matrix n n R)).mul_mem_right _ (Matrix.single a b 1) hleft
    have hcalc :
        Matrix.single a a r * (Matrix.single a a 1 - Matrix.single j j 1) * Matrix.single a b 1 =
          Matrix.single a b r := by
      simp [mul_sub, hj.symm]
    rwa [hcalc] at hboth
  rw [Matrix.matrix_eq_sum_single M]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ hsingle a b (M a b)

/-- Whenever `R` is a nontrivial commutative ring and `n` is a finite index type with at least two
distinct elements, `TauCeti.commutatorSubmodule R (Matrix n n R)` is a strict subset of
`TwoSidedIdeal.commutator (Matrix n n R)`. -/
theorem coe_commutatorSubmodule_matrix_ssubset_commutator {R n : Type*} [CommRing R]
    [Nontrivial R] [Fintype n] [Nontrivial n] :
    (TauCeti.commutatorSubmodule R (Matrix n n R) : Set (Matrix n n R)) ⊂
      commutator (Matrix n n R) := by
  classical
  rw [commutator_matrix_eq_top, TwoSidedIdeal.coe_top, Set.ssubset_univ_iff]
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  intro h_eq
  have hmem_set : Matrix.single i₀ i₀ (1 : R) ∈
      (TauCeti.commutatorSubmodule R (Matrix n n R) : Set (Matrix n n R)) := by
    rw [h_eq]; trivial
  have hmem : Matrix.single i₀ i₀ (1 : R) ∈ TauCeti.commutatorSubmodule R (Matrix n n R) := hmem_set
  rw [Matrix.mem_commutatorSubmodule_iff_trace_eq_zero, Matrix.trace_single_eq_same] at hmem
  exact one_ne_zero hmem

/-- Strict `R`-submodule inequality between `TauCeti.commutatorSubmodule R (Matrix n n R)` and
`(commutator (Matrix n n R)).asIdeal.restrictScalars R` when `[Nontrivial R] [Nontrivial n]`. -/
theorem commutatorSubmodule_matrix_lt_commutator {R n : Type*} [CommRing R] [Nontrivial R]
    [Fintype n] [DecidableEq n] [Nontrivial n] :
    TauCeti.commutatorSubmodule R (Matrix n n R) <
      (commutator (Matrix n n R)).asIdeal.restrictScalars R :=
  SetLike.coe_ssubset_coe.1 coe_commutatorSubmodule_matrix_ssubset_commutator

end TwoSidedIdeal

namespace Ring.Abelianization

/-- Whenever `R` is a unital ring and `n` is a finite index type with at least two distinct
elements, `Ring.Abelianization (Matrix n n R)` is subsingleton. -/
theorem subsingleton_matrix {R n : Type*} [Ring R] [Fintype n] [DecidableEq n] [Nontrivial n] :
    Subsingleton (Abelianization (Matrix n n R)) :=
  (subsingleton_iff_commutator_eq_top (Matrix n n R)).2 TwoSidedIdeal.commutator_matrix_eq_top

/-- Instance witnessing that `Ring.Abelianization (Matrix n n R)` is subsingleton for
`[Nontrivial n]`. -/
instance instSubsingletonMatrix {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    [Nontrivial n] : Subsingleton (Abelianization (Matrix n n R)) := subsingleton_matrix

end Ring.Abelianization

namespace TauCeti

/-- Whenever `R` is a nontrivial commutative ring and `n` is a finite index type with at least two
distinct elements, `TauCeti.cyclicQuotientToAbelianization R (Matrix n n R)` is not injective. -/
theorem not_injective_cyclicQuotientToAbelianization_matrix {R n : Type*} [CommRing R]
    [Nontrivial R] [Fintype n] [DecidableEq n] [Nontrivial n] :
    ¬ Function.Injective (cyclicQuotientToAbelianization R (Matrix n n R)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (TauCeti.cyclicQuotient R (Matrix n n R))
  intro hinj
  exact hxy (hinj (Subsingleton.elim _ _))

end TauCeti

/-! ### Concrete nontriviality and dichotomy witnesses -/

namespace TwoSidedIdeal

/-- On the commutative ring `ℤ`, the two-sided commutator ideal vanishes. -/
theorem commutator_int_eq_bot : commutator ℤ = ⊥ := commutator_eq_bot_of_commRing ℤ

/-- On `Matrix (Fin 2) (Fin 2) ℤ`, the two-sided commutator ideal is `⊤` and hence nonzero. -/
theorem commutator_matrix_fin_two_int_ne_bot : commutator (Matrix (Fin 2) (Fin 2) ℤ) ≠ ⊥ := by
  rw [commutator_matrix_eq_top]
  intro htop
  have hmem : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ)) :=
    htop ▸ TwoSidedIdeal.mem_top _
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := (TwoSidedIdeal.mem_bot _).1 hmem
  exact one_ne_zero (congrFun (congrFun hone 0) 0)

/-- On `FreeAlgebra ℤ (Fin 2)`, the two-sided commutator ideal is nonzero. -/
theorem commutator_freeAlgebra_fin_two_int_ne_bot :
    commutator (FreeAlgebra ℤ (Fin 2)) ≠ ⊥ := by
  rw [Ne, commutator_eq_bot_iff_mul_comm]
  intro hcomm
  let ρ : FreeAlgebra ℤ (Fin 2) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    FreeAlgebra.lift ℤ ![Matrix.single 0 1 1, Matrix.single 1 0 1]
  have hρ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0)
    (congrArg ρ (hcomm (FreeAlgebra.ι ℤ 0) (FreeAlgebra.ι ℤ 1)))
  simp [ρ] at hρ

/-- On `FreeAlgebra ℤ (Fin 2)`, the two-sided commutator ideal is proper (`≠ ⊤`). -/
theorem commutator_freeAlgebra_fin_two_int_ne_top :
    commutator (FreeAlgebra ℤ (Fin 2)) ≠ ⊤ :=
  (Ring.Abelianization.nontrivial_iff_commutator_ne_top (FreeAlgebra ℤ (Fin 2))).1 inferInstance

end TwoSidedIdeal

namespace Ring

/-- Positive `[Nontrivial]` witness: `E₀₀` and `E₁₁` are related by `Ring.CommutatorRel` in
`Matrix (Fin 2) (Fin 2) ℤ` via `E₀₁ * E₁₀` and `E₁₀ * E₀₁`. -/
theorem commutatorRel_matrix_fin_two_int :
    CommutatorRel (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix.single 0 0 1) (Matrix.single 1 1 1) := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_, ?_⟩
  · simp
  · simp

/-- Negative `[Nontrivial]` witness: `0` and `1` are not related by `Ring.CommutatorRel` in
`Matrix (Fin 2) (Fin 2) ℤ` because matrix trace is cyclic and `tr 0 = 0 ≠ 2 = tr 1`. -/
theorem not_commutatorRel_matrix_fin_two_int :
    ¬ CommutatorRel (Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
  rintro ⟨a, b, ha, hb⟩
  have htr : Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [ha, hb, Matrix.trace_mul_comm]
  norm_num at htr

end Ring

namespace Ring.Abelianization

/-- Concrete `[Nontrivial]` witness: `Ring.Abelianization (FreeAlgebra ℤ (Fin 2))` is nontrivial. -/
theorem nontrivial_freeAlgebra_fin_two_int :
    Nontrivial (Abelianization (FreeAlgebra ℤ (Fin 2))) := inferInstance

/-- Concrete collapse witness: `Ring.Abelianization (Matrix (Fin 2) (Fin 2) ℤ)` is subsingleton. -/
theorem subsingleton_matrix_fin_two_int :
    Subsingleton (Abelianization (Matrix (Fin 2) (Fin 2) ℤ)) := subsingleton_matrix

end Ring.Abelianization

namespace TauCeti

/-- Concrete witness that `TauCeti.cyclicQuotientToAbelianization ℤ (Matrix (Fin 2) (Fin 2) ℤ)`
is not injective. -/
theorem not_injective_cyclicQuotientToAbelianization_matrix_fin_two_int :
    ¬ Function.Injective (cyclicQuotientToAbelianization ℤ (Matrix (Fin 2) (Fin 2) ℤ)) :=
  not_injective_cyclicQuotientToAbelianization_matrix

end TauCeti
