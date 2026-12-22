module

public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.RingTheory.Derivation.Bimodule
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NoncommRing

/-!
# Cuntz–Quillen Quasi-Free Algebras and Associative Infinitesimal Lifting

Cuntz–Quillen *quasi-free* (associatively formally smooth) unital `R`-algebras: two-sided ideal
products/powers and quotient `AlgHom`s; `Algebra.IsQuasiFree` with universe-polymorphic square-zero,
nilpotent, and presentation characterizations; `TauCeti.PullbackBimodule` and `BimoduleDerivation`
equivalences with `TrivSqZeroExt` lifts; square-zero idempotent lifting and `IsIdempotentElem`
corner `AlgHom`s; permanence properties; and the Heisenberg obstruction for `MvPolynomial σ R`.

## Main declarations

- `TwoSidedIdeal.asIdeal_ker`, `TwoSidedIdeal.pow_zero_eq_top`,
  `TwoSidedIdeal.map_mem_pow_of_mapsTo`, `TwoSidedIdeal.pow_eq_span_list_prod`,
  `TwoSidedIdeal.sq_eq_bot_iff`, `TwoSidedIdeal.isNilpotent_iff_asIdeal`,
  `TwoSidedIdeal.isNilpotent_iff`, `TwoSidedIdeal.Quotient.liftAlgHom`,
  `TwoSidedIdeal.Quotient.factorAlgHom`, `AlgHom.twoSidedKerSquareLift`.
- `Algebra.freePresentation`, `Algebra.freePresentationKer`, `Algebra.freeSquareZeroPresentation`,
  `Algebra.IsQuasiFree`, `Algebra.IsQuasiFree.exists_lift`, `Algebra.IsQuasiFree.lift`,
  `Algebra.IsQuasiFree.iff_lifting`, `Algebra.IsQuasiFree.iff_lifting_elem`,
  `Algebra.IsQuasiFree.exists_lift_of_isNilpotent`,
  `Algebra.IsQuasiFree.iff_exists_section_of_surjective`.
- `TauCeti.PullbackBimodule`, `TauCeti.PullbackBimodule.of`,
  `TauCeti.BimoduleDerivation.trivSqZeroExtLiftEquiv`,
  `TauCeti.BimoduleDerivation.trivSqZeroExtSectionEquiv`.
- `isIdempotentElem_three_mul_sq_sub_two_mul_cube`, `isIdempotentElem_lift_of_ker_sq_eq_bot`,
  `exists_isIdempotentElem_lift_of_ker_sq_eq_bot`,
  `IsIdempotentElem.ker_cornerAlgHom_sq_eq_bot`, `IsIdempotentElem.algHomOfMapOne`,
  `IsIdempotentElem.prodCornerAlgHom`, `Algebra.isQuasiFree_mvPolynomial_iff`,
  `Algebra.isQuasiFree_int_mvPolynomial_fin_one`,
  `Algebra.not_isQuasiFree_int_mvPolynomial_fin_two`.
-/

public section

open scoped TensorProduct

/-! ### Two-sided ideal powers, nilpotency, and quotient algebra maps -/

namespace TwoSidedIdeal
section Ring
variable {P Q : Type*} [Ring P] [Ring Q]

/-- The left ideal underlying `TwoSidedIdeal.ker f` is `RingHom.ker f`. -/
@[simp, grind =] theorem asIdeal_ker (f : P →+* Q) : (ker f).asIdeal = RingHom.ker f := by
  ext x; simp [mem_ker, RingHom.mem_ker]

/-- Zeroth two-sided ideal power equals `⊤`. -/
theorem pow_zero_eq_top (J : TwoSidedIdeal P) : J ^ 0 = ⊤ := by simp

/-- A ring homomorphism `φ : P →+* Q` mapping `J` into `K` maps `J ^ m` into `K ^ m`. -/
theorem map_mem_pow_of_mapsTo (φ : P →+* Q) {J : TwoSidedIdeal P} {K : TwoSidedIdeal Q}
    (hJK : ∀ x ∈ J, φ x ∈ K) (m : ℕ) {z : P} (hz : z ∈ J ^ m) : φ z ∈ K ^ m := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at hz ⊢; rw [← mem_asIdeal, asIdeal_mul] at hz
    exact Submodule.mul_induction_on hz
      (fun x hx y hy ↦ map_mul φ x y ▸ mul_mem_mul (ih (mem_asIdeal.mp hx))
        (hJK y (mem_asIdeal.mp hy)))
      (fun x y hx hy ↦ map_add φ x y ▸ (K ^ m * K).add_mem hx hy)

/-- `J ^ m` equals the two-sided ideal spanned by all `m`-fold products of elements of `J`. -/
theorem pow_eq_span_list_prod (J : TwoSidedIdeal P) (m : ℕ) :
    J ^ m = span {x : P | ∃ l : List P, l.length = m ∧ (∀ y ∈ l, y ∈ J) ∧ l.prod = x} := by
  let S : ℕ → Set P := fun k ↦ {x : P | ∃ l : List P, l.length = k ∧ (∀ y ∈ l, y ∈ J) ∧ l.prod = x}
  change J ^ m = span (S m)
  induction m with
  | zero =>
    rw [pow_zero_eq_top]; symm; rw [← one_mem_iff]; exact subset_span ⟨[], rfl, by simp, rfl⟩
  | succ m ih =>
    refine le_antisymm ?_ ?_
    · rw [pow_succ', mul_le, ih]; intro a ha z hz; revert a
      refine span_induction (p := fun z _ ↦ ∀ a ∈ J, a * z ∈ span (S (m + 1))) ?_
        (fun a _ ↦ (mul_zero a).symm ▸ (span (S (m + 1))).zero_mem)
        (fun x y _ _ hx hy a ha ↦ mul_add a x y ▸ (span (S (m + 1))).add_mem (hx a ha) (hy a ha))
        (fun x _ hx a ha ↦ mul_neg a x ▸ (span (S (m + 1))).neg_mem (hx a ha))
        (fun r x _ hx a ha ↦ _root_.mul_assoc a r x ▸ hx (a * r) (J.mul_mem_right a r ha))
        (fun r x _ hx a ha ↦
          _root_.mul_assoc a x r ▸ (span (S (m + 1))).mul_mem_right _ r (hx a ha)) hz
      rintro x ⟨l, hlen, hlJ, rfl⟩ a ha
      exact subset_span ⟨a :: l, by simp [hlen], List.forall_mem_cons.mpr ⟨ha, hlJ⟩, rfl⟩
    · rw [span_le, pow_succ']; rintro x ⟨_ | ⟨a, l'⟩, hlen, hlJ, rfl⟩
      · simp at hlen
      · rw [List.length_cons, Nat.add_right_cancel_iff] at hlen; rw [List.forall_mem_cons] at hlJ
        exact mul_mem_mul hlJ.1 (ih ▸ subset_span ⟨l', hlen, hlJ.2, rfl⟩)

/-- `J ^ 2 = ⊥` if and only if `x * y = 0` for all `x, y ∈ J`. -/
theorem sq_eq_bot_iff (J : TwoSidedIdeal P) : J ^ 2 = ⊥ ↔ ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := by
  rw [sq, ← le_bot_iff, mul_le]; simp

/-- `J` is nilpotent if and only if its underlying left ideal `J.asIdeal` is nilpotent. -/
theorem isNilpotent_iff_asIdeal (J : TwoSidedIdeal P) : IsNilpotent J ↔ IsNilpotent J.asIdeal :=
  exists_congr fun _ ↦ by simp [← asIdeal_inj]

/-- `J` is nilpotent if and only if `J ^ m = ⊥` for some `m : ℕ`. -/
theorem isNilpotent_iff (J : TwoSidedIdeal P) : IsNilpotent J ↔ ∃ m : ℕ, J ^ m = ⊥ :=
  exists_congr fun _ ↦ by simp
end Ring

namespace Quotient
variable {P : Type*} [Ring P]

/-- The two-sided kernel of the quotient ring homomorphism `mkRingHom I` is `I`. -/
@[simp, grind =] theorem ker_mkRingHom (I : TwoSidedIdeal P) :
    TwoSidedIdeal.ker (mkRingHom I) = I := by ext x; simp [TwoSidedIdeal.mem_ker]

variable {R B : Type*} [CommSemiring R] [Algebra R P]

/-- `R`-algebra homomorphisms out of `P ⧸ I` are determined by composition with `mkₐ R I`. -/
@[ext] theorem algHom_ext [Semiring B] [Algebra R B] {I : TwoSidedIdeal P} ⦃f g : P ⧸ I →ₐ[R] B⦄
    (h : f.comp (mkₐ R I) = g.comp (mkₐ R I)) : f = g :=
  AlgHom.ext <| Quotient.forall.mpr fun a ↦ by simpa using DFunLike.congr_fun h a

section Lift
variable [Semiring B] [Algebra R B]

/-- Descend an `R`-algebra homomorphism `f : P →ₐ[R] B` vanishing on `I` to `P ⧸ I →ₐ[R] B`. -/
def liftAlgHom (I : TwoSidedIdeal P) (f : P →ₐ[R] B) (hf : ∀ a ∈ I, f a = 0) : P ⧸ I →ₐ[R] B :=
  { toRingHom :=
      { lift I f.toNonUnitalRingHom hf with
        map_one' := by
          change lift I _ hf (1 : P ⧸ I) = 1; rw [← mk_one I, lift_mk]; exact map_one f }
    commutes' := fun r ↦ by
      change lift I f.toNonUnitalRingHom hf (Ideal.Quotient.mk I.asIdeal (algebraMap R P r)) = _
      rw [idealQuotientMk_asIdeal_eq_mk, lift_mk]; exact f.commutes r }

/-- Evaluating `TwoSidedIdeal.Quotient.liftAlgHom I f hf` on `mk I a` yields `f a`. -/
@[simp, grind =] theorem liftAlgHom_mk (I : TwoSidedIdeal P) (f : P →ₐ[R] B)
    (hf : ∀ a ∈ I, f a = 0) (a : P) : liftAlgHom I f hf (mk I a) = f a :=
  lift_mk I f.toNonUnitalRingHom hf a

/-- Precomposing `TwoSidedIdeal.Quotient.liftAlgHom I f hf` with `mkₐ R I` yields `f`. -/
@[simp, grind =] theorem liftAlgHom_comp_mkₐ (I : TwoSidedIdeal P) (f : P →ₐ[R] B)
    (hf : ∀ a ∈ I, f a = 0) : (liftAlgHom I f hf).comp (mkₐ R I) = f := by ext a; simp

/-- `liftAlgHom I f hf` is surjective whenever `f` is surjective. -/
theorem liftAlgHom_surjective_of_surjective {I : TwoSidedIdeal P} {f : P →ₐ[R] B}
    (hf : ∀ a ∈ I, f a = 0) (hsurj : Function.Surjective f) :
    Function.Surjective (liftAlgHom I f hf) := lift_surjective_of_surjective hf hsurj
end Lift

/-- Canonical `R`-algebra homomorphism `P ⧸ I →ₐ[R] P ⧸ J` for `I ≤ J`. -/
def factorAlgHom {I J : TwoSidedIdeal P} (h : I ≤ J) : P ⧸ I →ₐ[R] P ⧸ J :=
  liftAlgHom I (mkₐ R J) fun _ hx ↦ by simp [h hx]

/-- Evaluating `TwoSidedIdeal.Quotient.factorAlgHom h` on `mk I a` yields `mk J a`. -/
@[simp, grind =] theorem factorAlgHom_mk {I J : TwoSidedIdeal P} (h : I ≤ J) (a : P) :
    factorAlgHom (R := R) h (mk I a) = mk J a :=
  (liftAlgHom_mk I (mkₐ R J) _ a).trans (congrFun (coe_mkₐ J) a)

/-- Precomposing `TwoSidedIdeal.Quotient.factorAlgHom h` with `mkₐ R I` yields `mkₐ R J`. -/
@[simp, grind =] theorem factorAlgHom_comp_mkₐ {I J : TwoSidedIdeal P} (h : I ≤ J) :
    (factorAlgHom (R := R) h).comp (mkₐ R I) = mkₐ R J := liftAlgHom_comp_mkₐ _ _ _

/-- `factorAlgHom h` is surjective for any `I ≤ J`. -/
theorem factorAlgHom_surjective {I J : TwoSidedIdeal P} (h : I ≤ J) :
    Function.Surjective (factorAlgHom (R := R) h) :=
  liftAlgHom_surjective_of_surjective _ (mkₐ_surjective J)
end Quotient
end TwoSidedIdeal

namespace AlgHom
variable {R P A : Type*} [CommSemiring R] [Ring P] [Ring A] [Algebra R P] [Algebra R A]

/-- Universal descent of `π : P →ₐ[R] A` modulo `(TwoSidedIdeal.ker (π : P →+* A)) ^ 2`. -/
def twoSidedKerSquareLift (π : P →ₐ[R] A) : P ⧸ (TwoSidedIdeal.ker (π : P →+* A) ^ 2) →ₐ[R] A :=
  TwoSidedIdeal.Quotient.liftAlgHom (TwoSidedIdeal.ker (π : P →+* A) ^ 2) π fun _ hx ↦
    (TwoSidedIdeal.mem_ker (π : P →+* A)).mp (TwoSidedIdeal.pow_le_self two_ne_zero hx)

/-- Explicit formula for `AlgHom.twoSidedKerSquareLift`. -/
theorem twoSidedKerSquareLift_def (π : P →ₐ[R] A) :
    π.twoSidedKerSquareLift = TwoSidedIdeal.Quotient.liftAlgHom
      (TwoSidedIdeal.ker (π : P →+* A) ^ 2) π fun _ hx ↦ (TwoSidedIdeal.mem_ker (π : P →+* A)).mp
        (TwoSidedIdeal.pow_le_self two_ne_zero hx) := (rfl)

/-- Evaluating `π.twoSidedKerSquareLift` on a quotient coset recovers `π x`. -/
@[simp, grind =] theorem twoSidedKerSquareLift_mk (π : P →ₐ[R] A) (x : P) :
    π.twoSidedKerSquareLift
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (π : P →+* A) ^ 2) x) = π x :=
  TwoSidedIdeal.Quotient.liftAlgHom_mk _ _ _ x

/-- Precomposing `π.twoSidedKerSquareLift` with the quotient map recovers `π`. -/
@[simp, grind =] theorem twoSidedKerSquareLift_comp_mkₐ (π : P →ₐ[R] A) :
    π.twoSidedKerSquareLift.comp
      (TwoSidedIdeal.Quotient.mkₐ R (TwoSidedIdeal.ker (π : P →+* A) ^ 2)) = π :=
  TwoSidedIdeal.Quotient.liftAlgHom_comp_mkₐ _ _ _

/-- `π.twoSidedKerSquareLift` is surjective whenever `π` is surjective. -/
theorem twoSidedKerSquareLift_surjective {π : P →ₐ[R] A} (hπ : Function.Surjective π) :
    Function.Surjective π.twoSidedKerSquareLift :=
  TwoSidedIdeal.Quotient.liftAlgHom_surjective_of_surjective _ hπ

/-- The kernel of `π.twoSidedKerSquareLift` has square zero. -/
theorem ker_twoSidedKerSquareLift_sq_eq_bot (π : P →ₐ[R] A) :
    TwoSidedIdeal.ker π.twoSidedKerSquareLift.toRingHom ^ 2 = ⊥ := by
  rw [TwoSidedIdeal.sq_eq_bot_iff]
  refine TwoSidedIdeal.Quotient.forall.mpr fun x hx ↦
    TwoSidedIdeal.Quotient.forall.mpr fun y hy ↦ ?_
  rw [TwoSidedIdeal.mem_ker] at hx hy
  change π.twoSidedKerSquareLift (TwoSidedIdeal.Quotient.mk _ x) = 0 at hx
  change π.twoSidedKerSquareLift (TwoSidedIdeal.Quotient.mk _ y) = 0 at hy
  rw [twoSidedKerSquareLift_mk] at hx hy; rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, sq]
  exact TwoSidedIdeal.mul_mem_mul
    ((TwoSidedIdeal.mem_ker (π : P →+* A)).mpr hx) ((TwoSidedIdeal.mem_ker (π : P →+* A)).mpr hy)
end AlgHom

/-! ### Canonical free presentation, `Algebra.IsQuasiFree`, and lifting characterizations -/

namespace Algebra
universe u v w w₁ w₂
section Semiring
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Canonical surjective presentation `FreeAlgebra R A →ₐ[R] A` sending `ι R a` to `a`. -/
def freePresentation : FreeAlgebra R A →ₐ[R] A := FreeAlgebra.lift R _root_.id

/-- Explicit formula for `Algebra.freePresentation`. -/
theorem freePresentation_def : freePresentation R A = FreeAlgebra.lift R _root_.id := (rfl)

/-- `Algebra.freePresentation R A` sends the free generator `FreeAlgebra.ι R a` to `a`. -/
@[simp, grind =] theorem freePresentation_ι (a : A) :
    freePresentation R A (FreeAlgebra.ι R a) = a := by
  rw [freePresentation_def, FreeAlgebra.lift_ι_apply, id_eq]

/-- `Algebra.freePresentation R A` is surjective. -/
theorem freePresentation_surjective : Function.Surjective (freePresentation R A) :=
  fun a ↦ ⟨FreeAlgebra.ι R a, freePresentation_ι R A a⟩
end Semiring

section Ring
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- The two-sided kernel `J_A := ker(π_A)` of `Algebra.freePresentation R A`. -/
@[expose] def freePresentationKer : TwoSidedIdeal (FreeAlgebra R A) :=
  TwoSidedIdeal.ker (freePresentation R A : FreeAlgebra R A →+* A)

/-- Explicit formula for `Algebra.freePresentationKer`. -/
theorem freePresentationKer_def :
    freePresentationKer R A = TwoSidedIdeal.ker (freePresentation R A : _ →+* A) := (rfl)

/-- Membership in `Algebra.freePresentationKer R A` is vanishing under `freePresentation R A`. -/
@[simp, grind =] theorem mem_freePresentationKer {x : FreeAlgebra R A} :
    x ∈ freePresentationKer R A ↔ freePresentation R A x = 0 :=
  TwoSidedIdeal.mem_ker (freePresentation R A : FreeAlgebra R A →+* A)

/-- Canonical square-zero presentation `FreeAlgebra R A ⧸ (freePresentationKer R A ^ 2) →ₐ[R] A`. -/
@[expose] def freeSquareZeroPresentation :
    FreeAlgebra R A ⧸ (freePresentationKer R A ^ 2) →ₐ[R] A :=
  (freePresentation R A).twoSidedKerSquareLift

/-- Explicit formula for `Algebra.freeSquareZeroPresentation`. -/
theorem freeSquareZeroPresentation_def :
    freeSquareZeroPresentation R A = (freePresentation R A).twoSidedKerSquareLift := (rfl)

/-- Evaluating `Algebra.freeSquareZeroPresentation R A` on a quotient coset yields
`freePresentation R A x`. -/
@[simp, grind =] theorem freeSquareZeroPresentation_mk (x : FreeAlgebra R A) :
    freeSquareZeroPresentation R A
      (TwoSidedIdeal.Quotient.mk (freePresentationKer R A ^ 2) x) = freePresentation R A x :=
  (freePresentation R A).twoSidedKerSquareLift_mk x

/-- Cuntz–Quillen quasi-freeness: `Algebra.freeSquareZeroPresentation R A` admits a section. -/
@[mk_iff]
class IsQuasiFree : Prop where
  /-- Existence of an `R`-algebra section of `Algebra.freeSquareZeroPresentation R A`. -/
  exists_section : ∃ s : A →ₐ[R] FreeAlgebra R A ⧸ (freePresentationKer R A ^ 2),
    (freeSquareZeroPresentation R A).comp s = AlgHom.id R A
end Ring

namespace IsQuasiFree
section Lifting
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

private theorem descend_ker_sq {P : Type w} {E : Type w₁} {B : Type w₂}
    [Ring P] [Algebra R P] [Ring E] [Algebra R E] [Ring B] [Algebra R B]
    {π : P →ₐ[R] A} {p : E →ₐ[R] B} {f : A →ₐ[R] B} {Φ : P →ₐ[R] E}
    (hΦ : p.comp Φ = f.comp π) (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) :
    ∃ Φbar : P ⧸ (TwoSidedIdeal.ker (π : P →+* A) ^ 2) →ₐ[R] E,
      p.comp Φbar = f.comp π.twoSidedKerSquareLift := by
  have hmaps : ∀ z ∈ TwoSidedIdeal.ker (π : P →+* A), Φ z ∈ TwoSidedIdeal.ker p.toRingHom :=
    fun z hz ↦ by
      rw [TwoSidedIdeal.mem_ker] at hz ⊢; change π z = 0 at hz
      exact (DFunLike.congr_fun hΦ z).trans (by simp [hz])
  have hvanish : ∀ w ∈ TwoSidedIdeal.ker (π : P →+* A) ^ 2, Φ w = 0 := fun w hw ↦ by
    have hw' := TwoSidedIdeal.map_mem_pow_of_mapsTo Φ.toRingHom hmaps 2 hw
    rwa [hsq, TwoSidedIdeal.mem_bot] at hw'
  refine ⟨TwoSidedIdeal.Quotient.liftAlgHom (TwoSidedIdeal.ker (π : P →+* A) ^ 2) Φ hvanish,
    TwoSidedIdeal.Quotient.algHom_ext <| AlgHom.ext fun x ↦ ?_⟩
  simp only [AlgHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkₐ,
    TwoSidedIdeal.Quotient.liftAlgHom_mk, AlgHom.twoSidedKerSquareLift_mk]
  exact DFunLike.congr_fun hΦ x

section ExistsLift
variable [IsQuasiFree R A] {E : Type w₁} {B : Type w₂} [Ring E] [Algebra R E] [Ring B] [Algebra R B]

/-- Elementwise square-zero lifting for `[IsQuasiFree R A]` across surjective `p : E →ₐ[R] B`. -/
theorem exists_lift_elem (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : ∀ x y : E, p x = 0 → p y = 0 → x * y = 0) (f : A →ₐ[R] B) :
    ∃ g : A →ₐ[R] E, p.comp g = f := by
  obtain ⟨s, hs⟩ := IsQuasiFree.exists_section (R := R) (A := A)
  let Φ : FreeAlgebra R A →ₐ[R] E := FreeAlgebra.lift R (fun a ↦ Function.surjInv hp (f a))
  have hpΦ : p.comp Φ = f.comp (freePresentation R A) :=
    FreeAlgebra.hom_ext <| funext fun a ↦ by simp [Φ, Function.surjInv_eq hp]
  have hKsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥ := (TwoSidedIdeal.sq_eq_bot_iff _).mpr
    fun x hx y hy ↦ hsq x y ((TwoSidedIdeal.mem_ker _).mp hx) ((TwoSidedIdeal.mem_ker _).mp hy)
  obtain ⟨Φbar, hpΦbar⟩ := descend_ker_sq hpΦ hKsq
  exact ⟨Φbar.comp s, AlgHom.ext fun a ↦
    (DFunLike.congr_fun hpΦbar (s a)).trans (congrArg f (DFunLike.congr_fun hs a))⟩

/-- Square-zero lifting for `[IsQuasiFree R A]` when `TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥`. -/
theorem exists_lift (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (f : A →ₐ[R] B) : ∃ g : A →ₐ[R] E, p.comp g = f :=
  exists_lift_elem p hp (fun x y hx hy ↦
    (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq x ((TwoSidedIdeal.mem_ker p.toRingHom).mpr hx) y
      ((TwoSidedIdeal.mem_ker p.toRingHom).mpr hy)) f

/-- Square-zero lifting property formulated with `RingHom.ker p.toRingHom ^ 2 = ⊥`. -/
theorem exists_lift_of_ringHom_ker (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : RingHom.ker p.toRingHom ^ 2 = ⊥) (f : A →ₐ[R] B) : ∃ g : A →ₐ[R] E, p.comp g = f :=
  exists_lift p hp (by rwa [← TwoSidedIdeal.asIdeal_inj, TwoSidedIdeal.asIdeal_pow,
    TwoSidedIdeal.asIdeal_ker, TwoSidedIdeal.bot_asIdeal]) f

/-- Chosen `R`-algebra lift of `f : A →ₐ[R] B` across surjective square-zero `p : E →ₐ[R] B`. -/
noncomputable def lift (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (f : A →ₐ[R] B) : A →ₐ[R] E :=
  (exists_lift p hp hsq f).choose

/-- Composing `p` with the chosen lift `IsQuasiFree.lift p hp hsq f` recovers `f`. -/
@[simp, grind =] theorem comp_lift (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (f : A →ₐ[R] B) :
    p.comp (lift p hp hsq f) = f := (exists_lift p hp hsq f).choose_spec

/-- Pointwise lifting identity `p (IsQuasiFree.lift p hp hsq f a) = f a`. -/
@[simp, grind =] theorem apply_lift (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (f : A →ₐ[R] B) (a : A) :
    p (lift p hp hsq f a) = f a := DFunLike.congr_fun (comp_lift p hp hsq f) a
end ExistsLift

private theorem exists_lift_of_ker_pow_eq_bot [IsQuasiFree R A] {B : Type w₂}
    [Ring B] [Algebra R B] :
    ∀ (m : ℕ) {E : Type w₁} [Ring E] [Algebra R E] (p : E →ₐ[R] B),
      Function.Surjective p → TwoSidedIdeal.ker p.toRingHom ^ m = ⊥ →
      ∀ f : A →ₐ[R] B, ∃ g : A →ₐ[R] E, p.comp g = f
  | 0, E, _, _, p, hp, hm, _ => by
    rw [TwoSidedIdeal.pow_zero_eq_top] at hm
    have : Subsingleton E := subsingleton_of_zero_eq_one
      ((TwoSidedIdeal.mem_bot _).mp (hm ▸ TwoSidedIdeal.mem_top (x := (1 : E)))).symm
    have : Subsingleton B := hp.subsingleton
    exact ⟨AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _),
      AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  | 1, _, _, _, p, hp, hm, f => exists_lift p hp
    (by rw [pow_one] at hm; rw [hm]; exact TwoSidedIdeal.asIdeal_injective (by simp)) f
  | n + 2, E, _, _, p, hp, hm, f => by
    let K := TwoSidedIdeal.ker p.toRingHom; let I := K ^ (n + 1)
    let q : E →ₐ[R] E ⧸ I := TwoSidedIdeal.Quotient.mkₐ R I
    let pbar : E ⧸ I →ₐ[R] B := TwoSidedIdeal.Quotient.liftAlgHom I p fun _ hx ↦
      (TwoSidedIdeal.mem_ker p.toRingHom).mp (TwoSidedIdeal.pow_le_self (Nat.succ_ne_zero n) hx)
    have hker_pbar : TwoSidedIdeal.ker pbar.toRingHom ^ (n + 1) = ⊥ := by
      rw [TwoSidedIdeal.pow_eq_span_list_prod, ← le_bot_iff, TwoSidedIdeal.span_le]
      rintro u ⟨lu, hlen, hlu, rfl⟩; rw [SetLike.mem_coe, TwoSidedIdeal.mem_bot]
      let σ : E ⧸ I → E := Function.surjInv (TwoSidedIdeal.Quotient.mk_surjective I)
      have hσ : ∀ v : E ⧸ I, q (σ v) = v := fun v ↦ by
        simpa [q] using Function.surjInv_eq (TwoSidedIdeal.Quotient.mk_surjective I) v
      have hmap : lu = (lu.map σ).map q := by
        rw [List.map_map]; conv_lhs => rw [← List.map_id lu]
        exact List.map_congr_left fun v _ ↦ (hσ v).symm
      have hmemI : (lu.map σ).prod ∈ I := by
        change (lu.map σ).prod ∈ K ^ (n + 1); rw [TwoSidedIdeal.pow_eq_span_list_prod]
        refine TwoSidedIdeal.subset_span ⟨lu.map σ, by simp [hlen], fun y hy ↦ ?_, rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy; rw [TwoSidedIdeal.mem_ker]
        calc p.toRingHom (σ v) = pbar (q (σ v)) := by simp [pbar, q]
          _ = pbar v := by rw [hσ]
          _ = 0 := (TwoSidedIdeal.mem_ker pbar.toRingHom).mp (hlu v hv)
      rw [hmap, ← map_list_prod q, TwoSidedIdeal.Quotient.coe_mkₐ]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmemI
    obtain ⟨f', hf'⟩ := exists_lift_of_ker_pow_eq_bot (n + 1) pbar
      (TwoSidedIdeal.Quotient.liftAlgHom_surjective_of_surjective _ hp) hker_pbar f
    have hq_sq : TwoSidedIdeal.ker q.toRingHom ^ 2 = ⊥ := by
      have hker_q : TwoSidedIdeal.ker q.toRingHom = I := by
        ext x; simp [q, TwoSidedIdeal.mem_ker]
      rw [hker_q]
      change (K ^ (n + 1)) ^ 2 = ⊥; rw [sq, ← pow_add]
      exact le_bot_iff.mp
        (hm ▸ TwoSidedIdeal.pow_anti (I := K) (by omega : n + 2 ≤ (n + 1) + (n + 1)))
    obtain ⟨g, hg⟩ := exists_lift q (TwoSidedIdeal.Quotient.mkₐ_surjective I) hq_sq f'
    have hpbar_q : pbar.comp q = p := TwoSidedIdeal.Quotient.liftAlgHom_comp_mkₐ I p _
    exact ⟨g, by rw [← hpbar_q, AlgHom.comp_assoc, hg, hf']⟩

section NilpotentLift
variable [IsQuasiFree R A] {E : Type w₁} {B : Type w₂} [Ring E] [Algebra R E] [Ring B] [Algebra R B]

/-- Nilpotent lifting for `[IsQuasiFree R A]` when `IsNilpotent (TwoSidedIdeal.ker p.toRingHom)`. -/
theorem exists_lift_of_isNilpotent (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hnil : IsNilpotent (TwoSidedIdeal.ker p.toRingHom)) (f : A →ₐ[R] B) :
    ∃ g : A →ₐ[R] E, p.comp g = f := by
  obtain ⟨m, hm⟩ := (TwoSidedIdeal.isNilpotent_iff _).mp hnil
  exact exists_lift_of_ker_pow_eq_bot m p hp hm f

/-- Nilpotent lifting property formulated with `IsNilpotent (RingHom.ker p.toRingHom)`. -/
theorem exists_lift_of_isNilpotent_ringHom_ker (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hnil : IsNilpotent (RingHom.ker p.toRingHom)) (f : A →ₐ[R] B) :
    ∃ g : A →ₐ[R] E, p.comp g = f :=
  exists_lift_of_isNilpotent p hp
    (by rwa [TwoSidedIdeal.isNilpotent_iff_asIdeal, TwoSidedIdeal.asIdeal_ker]) f
end NilpotentLift

private theorem of_lifting_elem
    (H : ∀ ⦃E B : Type (max u v)⦄ [Ring E] [Algebra R E] [Ring B] [Algebra R B]
      (p : E →ₐ[R] B), Function.Surjective p → (∀ x y : E, p x = 0 → p y = 0 → x * y = 0) →
      ∀ f : A →ₐ[R] B, ∃ g : A →ₐ[R] E, p.comp g = f) : IsQuasiFree R A := by
  let q : FreeAlgebra R A ⧸ (freePresentationKer R A ^ 2) →ₐ[R]
      FreeAlgebra R A ⧸ freePresentationKer R A :=
    TwoSidedIdeal.Quotient.factorAlgHom (TwoSidedIdeal.pow_le_self two_ne_zero)
  have hq_sq : ∀ x y, q x = 0 → q y = 0 → x * y = 0 :=
    TwoSidedIdeal.Quotient.forall.mpr fun a ↦ TwoSidedIdeal.Quotient.forall.mpr fun b ha hb ↦ by
      simp only [q, TwoSidedIdeal.Quotient.factorAlgHom_mk,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem] at ha hb
      rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, sq]
      exact TwoSidedIdeal.mul_mem_mul ha hb
  let πbar : FreeAlgebra R A ⧸ freePresentationKer R A →ₐ[R] A :=
    TwoSidedIdeal.Quotient.liftAlgHom (freePresentationKer R A) (freePresentation R A) fun _ hx ↦
      (mem_freePresentationKer R A).mp hx
  have hπq : πbar.comp q = freeSquareZeroPresentation R A :=
    TwoSidedIdeal.Quotient.algHom_ext <| AlgHom.ext fun x ↦ by simp [πbar, q]
  let eA : (FreeAlgebra R A ⧸ freePresentationKer R A) ≃ₐ[R] A := AlgEquiv.ofBijective πbar
    ⟨TwoSidedIdeal.Quotient.lift_injective_of_ker_le _ le_rfl,
      TwoSidedIdeal.Quotient.liftAlgHom_surjective_of_surjective _
        (freePresentation_surjective R A)⟩
  obtain ⟨s, hs⟩ := H q
    (TwoSidedIdeal.Quotient.factorAlgHom_surjective (TwoSidedIdeal.pow_le_self two_ne_zero))
    hq_sq eA.symm.toAlgHom
  exact ⟨⟨s, by rw [← hπq, AlgHom.comp_assoc, hs]; exact eA.comp_symm⟩⟩
end Lifting

/-- Infinitesimal lifting characterization of quasi-free algebras via `TwoSidedIdeal.ker`. -/
theorem iff_lifting (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    IsQuasiFree R A ↔
      ∀ ⦃E B : Type (max u v)⦄ [Ring E] [Algebra R E] [Ring B] [Algebra R B]
        (p : E →ₐ[R] B), Function.Surjective p → TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥ →
        ∀ f : A →ₐ[R] B, ∃ g : A →ₐ[R] E, p.comp g = f :=
  ⟨fun _ _ _ _ _ _ _ p hp hsq f ↦ exists_lift p hp hsq f, fun H ↦ of_lifting_elem fun _ _ _ _ _ _
    p hp hsq f ↦ H p hp ((TwoSidedIdeal.sq_eq_bot_iff _).mpr fun x hx y hy ↦ hsq x y
      ((TwoSidedIdeal.mem_ker p.toRingHom).mp hx) ((TwoSidedIdeal.mem_ker p.toRingHom).mp hy)) f⟩

/-- Elementwise infinitesimal lifting characterization of quasi-free algebras. -/
theorem iff_lifting_elem (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    IsQuasiFree R A ↔
      ∀ ⦃E B : Type (max u v)⦄ [Ring E] [Algebra R E] [Ring B] [Algebra R B]
        (p : E →ₐ[R] B), Function.Surjective p → (∀ x y : E, p x = 0 → p y = 0 → x * y = 0) →
        ∀ f : A →ₐ[R] B, ∃ g : A →ₐ[R] E, p.comp g = f :=
  ⟨fun _ _ _ _ _ _ _ p hp hsq f ↦ exists_lift_elem p hp hsq f, of_lifting_elem⟩

/-- Presentation characterization: given a quasi-free `R`-algebra `P` and surjective `π : P →ₐ[R] A`
with `J := ker(π)`, `A` is quasi-free iff `π.twoSidedKerSquareLift : P ⧸ (J ^ 2) →ₐ[R] A` splits. -/
theorem iff_exists_section_of_surjective {R : Type u} {A : Type v} {P : Type w}
    [CommRing R] [Ring A] [Algebra R A] [Ring P] [Algebra R P] [IsQuasiFree R P]
    (π : P →ₐ[R] A) (hπ : Function.Surjective π) :
    IsQuasiFree R A ↔ ∃ s : A →ₐ[R] P ⧸ (TwoSidedIdeal.ker (π : P →+* A) ^ 2),
      π.twoSidedKerSquareLift.comp s = AlgHom.id R A := by
  refine ⟨fun _ ↦ exists_lift π.twoSidedKerSquareLift (π.twoSidedKerSquareLift_surjective hπ)
    π.ker_twoSidedKerSquareLift_sq_eq_bot (AlgHom.id R A), ?_⟩
  rintro ⟨s, hs⟩; rw [iff_lifting]; intro E B _ _ _ _ p hp hsq f
  obtain ⟨Φ, hΦ⟩ := exists_lift p hp hsq (f.comp π); obtain ⟨Φbar, hpΦbar⟩ := descend_ker_sq hΦ hsq
  exact ⟨Φbar.comp s, by rw [← AlgHom.comp_assoc, hpΦbar, AlgHom.comp_assoc, hs, AlgHom.comp_id]⟩
end IsQuasiFree
end Algebra

/-! ### Pulled-back bimodules and trivial square-zero lifts -/

namespace TauCeti
section PullbackBimodule
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Type synonym equipping `M` with the `A`-bimodule structure pulled back along `φ : A →ₐ[R] B`. -/
@[expose] def PullbackBimodule : (A →ₐ[R] B) → Type _ → Type _ := fun _ M ↦ M

namespace PullbackBimodule
variable (φ : A →ₐ[R] B) (M : Type*)

/-- Inherited additive abelian group structure on `PullbackBimodule φ M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (PullbackBimodule φ M) :=
  inferInstanceAs (AddCommGroup M)

/-- Inherited nontriviality on `PullbackBimodule φ M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (PullbackBimodule φ M) :=
  inferInstanceAs (Nontrivial M)

section AddCommMonoid
variable [AddCommMonoid M]

/-- Inherited additive commutative monoid structure on `PullbackBimodule φ M`. -/
instance instAddCommMonoid : AddCommMonoid (PullbackBimodule φ M) :=
  inferInstanceAs (AddCommMonoid M)

/-- Inherited base `R`-module structure on `PullbackBimodule φ M`. -/
instance instModuleGround [Module R M] : Module R (PullbackBimodule φ M) :=
  inferInstanceAs (Module R M)

/-- Canonical `R`-linear identification of `M` with `PullbackBimodule φ M`. -/
def of [Module R M] : M ≃ₗ[R] PullbackBimodule φ M := LinearEquiv.refl R M

/-- Left `A`-module action on `PullbackBimodule φ M` restricted along `φ`. -/
instance instModuleLeft [Module B M] : Module A (PullbackBimodule φ M) :=
  Module.compHom M φ.toRingHom

/-- Right `A`-module (`Aᵐᵒᵖ`-module) action on `PullbackBimodule φ M` restricted along `φ`. -/
instance instModuleRight [Module Bᵐᵒᵖ M] : Module Aᵐᵒᵖ (PullbackBimodule φ M) :=
  Module.compHom M
    { toFun := fun a ↦ MulOpposite.op (φ a.unop), map_one' := by simp, map_zero' := by simp,
      map_mul' := fun _ _ ↦ by simp [MulOpposite.op_mul], map_add' := fun _ _ ↦ by simp }

/-- Left `A`-scalar action on `PullbackBimodule.of φ M m` acts via `φ a`. -/
@[simp, grind =] theorem smul_left_of [Module R M] [Module B M] (a : A) (m : M) :
    a • of φ M m = of φ M (φ a • m) := (rfl)

/-- Right `Aᵐᵒᵖ`-scalar action on `PullbackBimodule.of φ M m` acts via `op (φ a.unop)`. -/
@[simp, grind =] theorem smul_right_of [Module R M] [Module Bᵐᵒᵖ M] (a : Aᵐᵒᵖ) (m : M) :
    a • of φ M m = of φ M (MulOpposite.op (φ a.unop) • m) := (rfl)

/-- `(PullbackBimodule.of φ M).symm` intertwines left `A`-multiplication with `φ a`. -/
@[simp, grind =] theorem symm_smul_left [Module R M] [Module B M]
    (a : A) (x : PullbackBimodule φ M) : (of φ M).symm (a • x) = φ a • (of φ M).symm x := (rfl)

/-- `(PullbackBimodule.of φ M).symm` intertwines right `Aᵐᵒᵖ`-multiplication with
`op (φ a.unop)`. -/
@[simp, grind =] theorem symm_smul_right [Module R M] [Module Bᵐᵒᵖ M]
    (a : Aᵐᵒᵖ) (x : PullbackBimodule φ M) :
    (of φ M).symm (a • x) = MulOpposite.op (φ a.unop) • (of φ M).symm x := (rfl)

/-- Left `R`-`A` scalar-tower compatibility on `PullbackBimodule φ M`. -/
instance instIsScalarTowerLeft [Module R M] [Module B M] [IsScalarTower R B M] :
    IsScalarTower R A (PullbackBimodule φ M) where
  smul_assoc r a x := by
    rw [← (of φ M).apply_symm_apply x, smul_left_of, smul_left_of, map_smul φ, smul_assoc,
      map_smul (of φ M)]

/-- Right `R`-`Aᵐᵒᵖ` scalar-tower compatibility on `PullbackBimodule φ M`. -/
instance instIsScalarTowerRight [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] :
    IsScalarTower R Aᵐᵒᵖ (PullbackBimodule φ M) where
  smul_assoc r a x := by
    rw [← (of φ M).apply_symm_apply x, smul_right_of, smul_right_of, MulOpposite.unop_smul,
      map_smul φ, MulOpposite.op_smul, smul_assoc, map_smul (of φ M)]

/-- Commuting left and right `A`-actions (`A`-bimodule compatibility) on `PullbackBimodule φ M`. -/
instance instSMulCommClass [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M] :
    SMulCommClass A Aᵐᵒᵖ (PullbackBimodule φ M) where
  smul_comm a b x := by
    let m : M := x
    exact show φ a • (MulOpposite.op (φ b.unop) • m) = MulOpposite.op (φ b.unop) • (φ a • m) from
      smul_comm (φ a) (MulOpposite.op (φ b.unop)) m
end AddCommMonoid
end PullbackBimodule
end PullbackBimodule

namespace BimoduleDerivation
open TrivSqZeroExt
section LiftEquiv
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  (φ : A →ₐ[R] B) (M : Type*) [AddCommMonoid M] [Module R M] [Module B M] [Module Bᵐᵒᵖ M]
  [SMulCommClass B Bᵐᵒᵖ M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]

private def liftAlgHomOfPullback (D : BimoduleDerivation R A (PullbackBimodule φ M)) :
    A →ₐ[R] TrivSqZeroExt B M :=
  AlgHom.ofLinearMap
    (((inlAlgHom R B M).comp φ).toLinearMap +
      (inrHom B M).restrictScalars R ∘ₗ (PullbackBimodule.of φ M).symm.toLinearMap ∘ₗ D.toLinearMap)
    (by simp) (fun a₁ a₂ ↦ by ext <;> simp [D.leibniz a₁ a₂])

/-- Equivalence of `BimoduleDerivation R A (PullbackBimodule φ M)` with `TrivSqZeroExt` lifts. -/
def trivSqZeroExtLiftEquiv :
    BimoduleDerivation R A (PullbackBimodule φ M) ≃
      {ψ : A →ₐ[R] TrivSqZeroExt B M // (fstHom R B M).comp ψ = φ} where
  toFun D := ⟨liftAlgHomOfPullback φ M D, by ext a; simp [liftAlgHomOfPullback]⟩
  invFun ψ :=
    { toLinearMap := (PullbackBimodule.of φ M).toLinearMap ∘ₗ
        (sndHom B M).restrictScalars R ∘ₗ ψ.val.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a₁ a₂ ↦ by
        simp [map_mul ψ.val, show fst (ψ.val a₁) = φ a₁ from DFunLike.congr_fun ψ.property a₁,
          show fst (ψ.val a₂) = φ a₂ from DFunLike.congr_fun ψ.property a₂] }
  left_inv D := by ext a; rw [← BimoduleDerivation.coe_toLinearMap]; simp [liftAlgHomOfPullback]
  right_inv ψ := Subtype.ext <| AlgHom.ext fun a ↦ TrivSqZeroExt.ext
    (by simpa [liftAlgHomOfPullback] using (DFunLike.congr_fun ψ.property a).symm)
    (by simp [liftAlgHomOfPullback])

/-- Explicit formula for `trivSqZeroExtLiftEquiv φ M D` evaluated on `a : A`. -/
theorem trivSqZeroExtLiftEquiv_apply (D : BimoduleDerivation R A (PullbackBimodule φ M)) (a : A) :
    (trivSqZeroExtLiftEquiv φ M D : A →ₐ[R] TrivSqZeroExt B M) a =
      inl (φ a) + inr ((PullbackBimodule.of φ M).symm (D a)) := by
  simp [trivSqZeroExtLiftEquiv, liftAlgHomOfPullback]

/-- First component of `trivSqZeroExtLiftEquiv φ M D` evaluated at `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtLiftEquiv_apply_fst
    (D : BimoduleDerivation R A (PullbackBimodule φ M)) (a : A) :
    fst ((trivSqZeroExtLiftEquiv φ M D : A →ₐ[R] TrivSqZeroExt B M) a) = φ a := by
  simp [trivSqZeroExtLiftEquiv_apply]

/-- Second component of `trivSqZeroExtLiftEquiv φ M D` evaluated at `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtLiftEquiv_apply_snd
    (D : BimoduleDerivation R A (PullbackBimodule φ M)) (a : A) :
    snd ((trivSqZeroExtLiftEquiv φ M D : A →ₐ[R] TrivSqZeroExt B M) a) =
      (PullbackBimodule.of φ M).symm (D a) := by simp [trivSqZeroExtLiftEquiv_apply]

/-- Evaluation of `(trivSqZeroExtLiftEquiv φ M).symm ψ` on `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtLiftEquiv_symm_apply
    (ψ : {ψ : A →ₐ[R] TrivSqZeroExt B M // (fstHom R B M).comp ψ = φ}) (a : A) :
    (trivSqZeroExtLiftEquiv φ M).symm ψ a = PullbackBimodule.of φ M (snd (ψ.val a)) := by
  rw [← BimoduleDerivation.coe_toLinearMap]; rfl
end LiftEquiv

section SectionEquiv
variable (R A M : Type*) [CommSemiring R] [Semiring A] [AddCommMonoid M] [Algebra R A]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Equivalence between `BimoduleDerivation R A M` and sections of `TrivSqZeroExt.fstHom R A M`. -/
def trivSqZeroExtSectionEquiv :
    BimoduleDerivation R A M ≃
      {ψ : A →ₐ[R] TrivSqZeroExt A M // (fstHom R A M).comp ψ = AlgHom.id R A} where
  toFun D :=
    ⟨AlgHom.ofLinearMap ((inlAlgHom R A M).toLinearMap +
        (inrHom A M).restrictScalars R ∘ₗ D.toLinearMap) (by simp)
      (fun a₁ a₂ ↦ by ext <;> simp [D.leibniz a₁ a₂]), by ext a; simp⟩
  invFun ψ :=
    { toLinearMap := (sndHom A M).restrictScalars R ∘ₗ ψ.val.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a₁ a₂ ↦ by
        simp [map_mul ψ.val, show fst (ψ.val a₁) = a₁ from DFunLike.congr_fun ψ.property a₁,
          show fst (ψ.val a₂) = a₂ from DFunLike.congr_fun ψ.property a₂] }
  left_inv D := by ext a; rw [← coe_toLinearMap]; simp
  right_inv ψ := Subtype.ext <| AlgHom.ext fun a ↦ TrivSqZeroExt.ext
    (by simpa using (DFunLike.congr_fun ψ.property a).symm) (by simp)

variable {R A M}

/-- Explicit formula for `trivSqZeroExtSectionEquiv R A M D` evaluated on `a : A`. -/
theorem trivSqZeroExtSectionEquiv_apply (D : BimoduleDerivation R A M) (a : A) :
    (trivSqZeroExtSectionEquiv R A M D : A →ₐ[R] TrivSqZeroExt A M) a = inl a + inr (D a) := by
  simp [trivSqZeroExtSectionEquiv]

/-- First component of `trivSqZeroExtSectionEquiv R A M D` evaluated at `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtSectionEquiv_apply_fst (D : BimoduleDerivation R A M)
    (a : A) : fst ((trivSqZeroExtSectionEquiv R A M D : A →ₐ[R] TrivSqZeroExt A M) a) = a := by
  simp [trivSqZeroExtSectionEquiv_apply]

/-- Second component of `trivSqZeroExtSectionEquiv R A M D` evaluated at `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtSectionEquiv_apply_snd (D : BimoduleDerivation R A M)
    (a : A) : snd ((trivSqZeroExtSectionEquiv R A M D : A →ₐ[R] TrivSqZeroExt A M) a) = D a := by
  simp [trivSqZeroExtSectionEquiv_apply]

/-- Evaluation of `(trivSqZeroExtSectionEquiv R A M).symm ψ` on `a : A`. -/
@[simp, grind =] theorem trivSqZeroExtSectionEquiv_symm_apply
    (ψ : {ψ : A →ₐ[R] TrivSqZeroExt A M // (fstHom R A M).comp ψ = AlgHom.id R A}) (a : A) :
    (trivSqZeroExtSectionEquiv R A M).symm ψ a = snd (ψ.val a) := by
  rw [← coe_toLinearMap]; rfl
end SectionEquiv
end BimoduleDerivation
end TauCeti

/-! ### Reusable idempotent-lifting and corner-algebra helpers -/

/-- If `(x ^ 2 - x) ^ 2 = 0` in a ring `E`, then `3 * x ^ 2 - 2 * x ^ 3` is idempotent. -/
theorem isIdempotentElem_three_mul_sq_sub_two_mul_cube {E : Type*} [Ring E] {x : E}
    (hx : (x ^ 2 - x) ^ 2 = 0) : IsIdempotentElem (3 * x ^ 2 - 2 * x ^ 3) := by
  rw [IsIdempotentElem, ← sub_eq_zero]
  have h : (3 * x ^ 2 - 2 * x ^ 3) * (3 * x ^ 2 - 2 * x ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) =
      (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by noncomm_ring
  rw [h, hx, zero_mul]

/-- Explicit idempotent lift `3 * x ^ 2 - 2 * x ^ 3` from `p x = b` when `ker p ^ 2 = ⊥`. -/
theorem isIdempotentElem_lift_of_ker_sq_eq_bot {E B : Type*} [Ring E] [Ring B] (p : E →+* B)
    (hsq : TwoSidedIdeal.ker p ^ 2 = ⊥) {b : B} (hb : IsIdempotentElem b) {x : E} (hx : p x = b) :
    IsIdempotentElem (3 * x ^ 2 - 2 * x ^ 3) ∧ p (3 * x ^ 2 - 2 * x ^ 3) = b := by
  have hmem : x ^ 2 - x ∈ TwoSidedIdeal.ker p := by
    rw [TwoSidedIdeal.mem_ker, map_sub, map_pow, hx, sq, hb.eq, sub_self]
  refine ⟨isIdempotentElem_three_mul_sq_sub_two_mul_cube
    (sq (x ^ 2 - x) ▸ (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq _ hmem _ hmem), ?_⟩
  calc p (3 * x ^ 2 - 2 * x ^ 3) = 3 * b ^ 2 - 2 * b ^ 3 := by simp [hx, map_ofNat]
    _ = 3 * b - 2 * b := by simp only [pow_succ, pow_zero, one_mul, hb.eq]
    _ = b := by noncomm_ring

/-- Idempotents lift across any surjective `p : E →+* B` with `TwoSidedIdeal.ker p ^ 2 = ⊥`. -/
theorem exists_isIdempotentElem_lift_of_ker_sq_eq_bot {E B : Type*} [Ring E] [Ring B]
    (p : E →+* B) (hp : Function.Surjective p) (hsq : TwoSidedIdeal.ker p ^ 2 = ⊥)
    {b : B} (hb : IsIdempotentElem b) : ∃ e : E, IsIdempotentElem e ∧ p e = b := by
  obtain ⟨x, hx⟩ := hp b
  exact ⟨3 * x ^ 2 - 2 * x ^ 3, isIdempotentElem_lift_of_ker_sq_eq_bot p hsq hb hx⟩

namespace IsIdempotentElem
section AlgHomOfMapOne
variable {R A E : Type*} [CommSemiring R] [Semiring A] [Semiring E] [Algebra R A] [Algebra R E]
  {e : E} (he : IsIdempotentElem e)

/-- Corestrict a multiplicative `φ : A →ₗ[R] E` sending `1 ↦ e` to `A →ₐ[R] he.Corner`. -/
def algHomOfMapOne (φ : A →ₗ[R] E) (h1 : φ 1 = e) (hmul : ∀ x y : A, φ (x * y) = φ x * φ y) :
    A →ₐ[R] he.Corner where
  toFun a := ⟨φ a, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← h1, ← hmul, one_mul], by rw [← h1, ← hmul, mul_one]⟩⟩
  map_one' := Subtype.ext h1
  map_mul' x y := Subtype.ext (hmul x y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  commutes' r := Subtype.ext <| by
    change φ (algebraMap R A r) = (algebraMap R he.Corner r).val
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Corner.val_algebraMap]

/-- Underlying element of `he.algHomOfMapOne φ h1 hmul a` equals `φ a`. -/
@[simp, grind =] theorem val_algHomOfMapOne_apply (φ : A →ₗ[R] E) (h1 : φ 1 = e)
    (hmul : ∀ x y : A, φ (x * y) = φ x * φ y) (a : A) :
    (he.algHomOfMapOne φ h1 hmul a).val = φ a := (rfl)
end AlgHomOfMapOne

/-- Corner restriction `he.cornerAlgHom he' p h` preserves square-zero kernel. -/
theorem ker_cornerAlgHom_sq_eq_bot {R E B : Type*} [CommSemiring R] [Ring E] [Ring B]
    [Algebra R E] [Algebra R B] {e : E} {e' : B} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (p : E →ₐ[R] B) (h : p e = e')
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) :
    TwoSidedIdeal.ker (he.cornerAlgHom he' p h).toRingHom ^ 2 = ⊥ := by
  rw [TwoSidedIdeal.sq_eq_bot_iff]; intro x hx y hy; rw [TwoSidedIdeal.mem_ker] at hx hy
  have hx' : x.val ∈ TwoSidedIdeal.ker p.toRingHom := (TwoSidedIdeal.mem_ker p.toRingHom).mpr <| by
    have hx0 := congrArg Subtype.val hx
    change (he.cornerAlgHom he' p h x).val = 0 at hx0; rwa [he.val_cornerAlgHom_apply] at hx0
  have hy' : y.val ∈ TwoSidedIdeal.ker p.toRingHom := (TwoSidedIdeal.mem_ker p.toRingHom).mpr <| by
    have hy0 := congrArg Subtype.val hy
    change (he.cornerAlgHom he' p h y).val = 0 at hy0; rwa [he.val_cornerAlgHom_apply] at hy0
  exact Subtype.ext ((TwoSidedIdeal.sq_eq_bot_iff _).mp hsq x.val hx' y.val hy')

/-- Combine maps into complementary corners `he.Corner` and `he.one_sub.Corner` on `A₁ × A₂`. -/
def prodCornerAlgHom {R A₁ A₂ E : Type*} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Ring E]
    [Algebra R A₁] [Algebra R A₂] [Algebra R E] {e : E} (he : IsIdempotentElem e)
    (g₁ : A₁ →ₐ[R] he.Corner) (g₂ : A₂ →ₐ[R] he.one_sub.Corner) : A₁ × A₂ →ₐ[R] E :=
  AlgHom.ofLinearMap
    { toFun := fun a ↦ (g₁ a.1).val + (g₂ a.2).val
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, Corner.val_add]; abel
      map_smul' := fun r a ↦ by simp [smul_add] }
    (by simp [add_sub_cancel])
    (fun a b ↦ by
      have h12 : (g₁ a.1).val * (g₂ b.2).val = 0 := by
        rw [← he.corner_val_mul (g₁ a.1), ← he.one_sub.mul_corner_val (g₂ b.2), mul_assoc,
          ← mul_assoc e, he.mul_one_sub_self, zero_mul, mul_zero]
      have h21 : (g₂ a.2).val * (g₁ b.1).val = 0 := by
        rw [← he.one_sub.corner_val_mul (g₂ a.2), ← he.mul_corner_val (g₁ b.1), mul_assoc,
          ← mul_assoc (1 - e), he.one_sub_mul_self, zero_mul, mul_zero]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul, map_mul,
        Corner.val_mul, add_mul, mul_add, h12, h21, add_zero, zero_add])

/-- Evaluation of `he.prodCornerAlgHom g₁ g₂` on a pair `a : A₁ × A₂`. -/
@[simp, grind =] theorem prodCornerAlgHom_apply {R A₁ A₂ E : Type*} [CommSemiring R]
    [Semiring A₁] [Semiring A₂] [Ring E] [Algebra R A₁] [Algebra R A₂] [Algebra R E] {e : E}
    (he : IsIdempotentElem e) (g₁ : A₁ →ₐ[R] he.Corner) (g₂ : A₂ →ₐ[R] he.one_sub.Corner)
    (a : A₁ × A₂) : he.prodCornerAlgHom g₁ g₂ a = (g₁ a.1).val + (g₂ a.2).val := (rfl)
end IsIdempotentElem

/-! ### Examples and permanence properties of quasi-free algebras -/

namespace Algebra.IsQuasiFree
universe u v w

/-- The ground commutative ring `R` is quasi-free over `R`. -/
instance instIsQuasiFreeSelf (R : Type u) [CommRing R] : IsQuasiFree R R := by
  rw [iff_lifting]; intro E _ _ _ _ _ _ _ _ _; exact ⟨Algebra.ofId R E, Subsingleton.elim _ _⟩

/-- Every free associative algebra `FreeAlgebra R X` is quasi-free over `R`. -/
instance instIsQuasiFreeFreeAlgebra (R : Type u) (X : Type v) [CommRing R] :
    IsQuasiFree R (FreeAlgebra R X) := by
  rw [iff_lifting]; intro E B _ _ _ _ p hp _ f
  exact ⟨FreeAlgebra.lift R (fun x ↦ Function.surjInv hp (f (FreeAlgebra.ι R x))),
    FreeAlgebra.hom_ext <| funext fun x ↦ by simp [Function.surjInv_eq hp]⟩

/-- The tensor algebra `TensorAlgebra R M` of any projective `R`-module `M` is quasi-free. -/
instance instIsQuasiFreeTensorAlgebra (R : Type u) (M : Type v) [CommRing R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] :
    IsQuasiFree R (TensorAlgebra R M) := by
  rw [iff_lifting]; intro E B _ _ _ _ p hp _ f
  obtain ⟨l, hl⟩ :=
    Module.projective_lifting_property p.toLinearMap (f.toLinearMap ∘ₗ TensorAlgebra.ι R) hp
  exact ⟨TensorAlgebra.lift R l,
    TensorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simpa using LinearMap.congr_fun hl m⟩

section Retract
variable {R : Type u} {A : Type w} {B : Type v} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B]

/-- Any `R`-algebra retract `B` of a quasi-free `R`-algebra `A` (`r ∘ i = id_B`) is quasi-free. -/
theorem of_retract [IsQuasiFree R A] (i : B →ₐ[R] A) (r : A →ₐ[R] B)
    (hri : r.comp i = AlgHom.id R B) : IsQuasiFree R B := by
  rw [iff_lifting]; intro E C _ _ _ _ p hp hsq f
  obtain ⟨g, hg⟩ := exists_lift p hp hsq (f.comp r)
  exact ⟨g.comp i, by rw [← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, hri, AlgHom.comp_id]⟩

/-- Quasi-freeness transfers across `R`-algebra equivalences. -/
theorem of_algEquiv [IsQuasiFree R A] (e : A ≃ₐ[R] B) : IsQuasiFree R B :=
  of_retract e.symm.toAlgHom e.toAlgHom (AlgHom.ext e.apply_symm_apply)

/-- Quasi-freeness is invariant under `R`-algebra isomorphism. -/
theorem iff_of_algEquiv (e : A ≃ₐ[R] B) : IsQuasiFree R A ↔ IsQuasiFree R B :=
  ⟨fun _ ↦ of_algEquiv e, fun _ ↦ of_algEquiv e.symm⟩
end Retract

/-- The binary product `A₁ × A₂` of two quasi-free `R`-algebras is quasi-free over `R`. -/
instance instIsQuasiFreeProd (R : Type u) (A₁ : Type v) (A₂ : Type w) [CommRing R]
    [Ring A₁] [Ring A₂] [Algebra R A₁] [Algebra R A₂] [IsQuasiFree R A₁] [IsQuasiFree R A₂] :
    IsQuasiFree R (A₁ × A₂) := by
  rw [iff_lifting]; intro E B _ _ _ _ p hp hsq f
  have hb₁ : IsIdempotentElem (f (1, 0)) := by rw [IsIdempotentElem, ← map_mul]; simp
  obtain ⟨e, he, hpe⟩ := exists_isIdempotentElem_lift_of_ker_sq_eq_bot p.toRingHom hp hsq hb₁
  have hpe_sub : p (1 - e) = f (0, 1) := by
    rw [map_sub, map_one, ← map_one f, show p e = f (1, 0) from hpe, ← map_sub]
    congr 1; ext <;> simp
  let f₁ : A₁ →ₐ[R] (he.map p.toNonUnitalRingHom).Corner :=
    (he.map p.toNonUnitalRingHom).algHomOfMapOne (f.toLinearMap ∘ₗ LinearMap.inl R A₁ A₂) hpe.symm
      fun x y ↦ (congrArg f (by ext <;> simp : (x * y, (0 : A₂)) = (x, 0) * (y, 0))).trans
        (map_mul f _ _)
  let f₂ : A₂ →ₐ[R] (he.one_sub.map p.toNonUnitalRingHom).Corner :=
    (he.one_sub.map p.toNonUnitalRingHom).algHomOfMapOne (f.toLinearMap ∘ₗ LinearMap.inr R A₁ A₂)
      hpe_sub.symm fun x y ↦
        (congrArg f (by ext <;> simp : ((0 : A₁), x * y) = (0, x) * (0, y))).trans (map_mul f _ _)
  obtain ⟨g₁, hg₁⟩ := exists_lift (he.cornerAlgHom (he.map p.toNonUnitalRingHom) p rfl)
    (he.cornerAlgHom_surjective (he.map p.toNonUnitalRingHom) rfl hp)
    (he.ker_cornerAlgHom_sq_eq_bot (he.map p.toNonUnitalRingHom) p rfl hsq) f₁
  obtain ⟨g₂, hg₂⟩ := exists_lift
    (he.one_sub.cornerAlgHom (he.one_sub.map p.toNonUnitalRingHom) p rfl)
    (he.one_sub.cornerAlgHom_surjective (he.one_sub.map p.toNonUnitalRingHom) rfl hp)
    (he.one_sub.ker_cornerAlgHom_sq_eq_bot (he.one_sub.map p.toNonUnitalRingHom) p rfl hsq) f₂
  refine ⟨he.prodCornerAlgHom g₁ g₂, AlgHom.ext fun ⟨a₁, a₂⟩ ↦ ?_⟩
  have h1 := congrArg Subtype.val (DFunLike.congr_fun hg₁ a₁)
  have h2 := congrArg Subtype.val (DFunLike.congr_fun hg₂ a₂)
  rw [AlgHom.comp_apply, he.val_cornerAlgHom_apply] at h1
  rw [AlgHom.comp_apply, he.one_sub.val_cornerAlgHom_apply] at h2
  rw [AlgHom.comp_apply, IsIdempotentElem.prodCornerAlgHom_apply, map_add, h1, h2]
  exact (map_add f (a₁, 0) (0, a₂)).symm.trans (congrArg f (by ext <;> simp))

/-- Base change: if `A` is quasi-free over `R`, then `S ⊗[R] A` is quasi-free over `S`. -/
instance instIsQuasiFreeTensorProduct (R : Type u) (S : Type w) (A : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A] [IsQuasiFree R A] :
    IsQuasiFree S (S ⊗[R] A) := by
  rw [iff_lifting]; intro E B _ _ _ _ p hp hsq f
  let _ : Algebra R E := Algebra.compHom E (algebraMap R S)
  let _ : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra R B := Algebra.compHom B (algebraMap R S)
  let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨g₀, hg₀⟩ := exists_lift (p.restrictScalars R) hp hsq ((AlgHom.liftEquiv R S A B).symm f)
  refine ⟨AlgHom.liftEquiv R S A E g₀, Algebra.TensorProduct.ext_ring <| AlgHom.ext fun a ↦ ?_⟩
  simpa using DFunLike.congr_fun hg₀ a

/-- The univariate polynomial algebra `Polynomial R` is quasi-free over `R`. -/
instance instIsQuasiFreePolynomial (R : Type u) [CommRing R] : IsQuasiFree R (Polynomial R) := by
  rw [iff_lifting]; intro E B _ _ _ _ p hp _ f; obtain ⟨x, hx⟩ := hp (f Polynomial.X)
  exact ⟨Polynomial.aeval x, Polynomial.algHom_ext (by simp [hx])⟩

/-- When `σ` has at most one element (`Subsingleton σ`), `MvPolynomial σ R` is quasi-free. -/
instance instIsQuasiFreeMvPolynomialOfSubsingleton (R : Type u) (σ : Type v)
    [CommRing R] [Subsingleton σ] : IsQuasiFree R (MvPolynomial σ R) := by
  let incl : MvPolynomial σ R →ₐ[R] Polynomial R := MvPolynomial.aeval (fun _ : σ ↦ Polynomial.X)
  rcases isEmpty_or_nonempty σ with hEmpty | hne
  · exact of_retract incl (Polynomial.aeval 0) (MvPolynomial.algHom_ext fun s ↦ hEmpty.elim s)
  · obtain ⟨s₀⟩ := hne
    exact of_retract incl (Polynomial.aeval (MvPolynomial.X s₀))
      (MvPolynomial.algHom_ext fun s ↦ by simp [incl, Subsingleton.elim s s₀])
end Algebra.IsQuasiFree

/-! ### Heisenberg obstruction for multivariate polynomial algebras and `ℤ` witnesses -/

namespace Algebra
section Heisenberg
private def heisenbergSubalgebra (R : Type*) [CommRing R] :
    Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨h1, h2, h3, h4, h5⟩; rcases hN with ⟨k1, k2, k3, k4, k5⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5]
  add_mem' {M N} hM hN := by simp_all
  algebraMap_mem' _ := by simp [Matrix.algebraMap_eq_diagonal]

private def heisenbergProj (R : Type*) [CommRing R] :
    heisenbergSubalgebra R →ₐ[R] TrivSqZeroExt R (R × R) where
  toFun M := TrivSqZeroExt.inl (M.val 0 0) + TrivSqZeroExt.inr (M.val 0 1, M.val 1 2)
  map_one' := by ext <;> simp
  map_mul' M N := by
    rcases M.property with ⟨h1, _, _, h4, _⟩; rcases N.property with ⟨k1, k2, k3, k4, k5⟩
    ext
    · simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, k1, k2]
    · simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, k4, k3, mul_comm]
    · simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, h1, h4, k5]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, Matrix.algebraMap_eq_diagonal]

variable {R : Type*} [CommRing R]

private lemma heisenbergProj_surjective : Function.Surjective (heisenbergProj R) := fun x ↦ by
  let M := x.fst • (1 : Matrix (Fin 3) (Fin 3) R) + Matrix.single 0 1 x.snd.1 +
    Matrix.single 1 2 x.snd.2
  exact ⟨⟨M, show M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 by simp [M]⟩,
    by ext <;> simp [heisenbergProj, M]⟩

private lemma heisenbergProj_coords (M : heisenbergSubalgebra R) {c a b : R}
    (h : heisenbergProj R M = TrivSqZeroExt.inl c + TrivSqZeroExt.inr (a, b)) :
    M.val 0 0 = c ∧ M.val 0 1 = a ∧ M.val 1 2 = b :=
  ⟨by simpa [heisenbergProj] using congrArg TrivSqZeroExt.fst h,
   by simpa [heisenbergProj] using congrArg (fun x ↦ (TrivSqZeroExt.snd x).1) h,
   by simpa [heisenbergProj] using congrArg (fun x ↦ (TrivSqZeroExt.snd x).2) h⟩

private lemma heisenbergProj_sq_zero {M N : heisenbergSubalgebra R}
    (hM : heisenbergProj R M = 0) (hN : heisenbergProj R N = 0) : M * N = 0 := by
  obtain ⟨m00, m01, m12⟩ :=
    heisenbergProj_coords M (c := 0) (a := 0) (b := 0) (hM.trans (by ext <;> simp))
  obtain ⟨n00, n01, n12⟩ :=
    heisenbergProj_coords N (c := 0) (a := 0) (b := 0) (hN.trans (by ext <;> simp))
  rcases M.property with ⟨m10, m20, m21, m11, m22⟩; rcases N.property with ⟨n10, n20, n21, n11, n22⟩
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;>
    simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, m00, m01, m12, m10, m20, m21,
      m11, m22, n00, n01, n12, n10, n20, n21, n11, n22]
end Heisenberg

/-- **Heisenberg obstruction**: over a nontrivial commutative ring `R`, `MvPolynomial σ R` is
quasi-free as an associative `R`-algebra if and only if `Subsingleton σ`. -/
theorem isQuasiFree_mvPolynomial_iff (R σ : Type*) [CommRing R] [Nontrivial R] :
    IsQuasiFree R (MvPolynomial σ R) ↔ Subsingleton σ := by
  refine ⟨fun hqf ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hns; obtain ⟨i, j, hij⟩ := not_subsingleton_iff_nontrivial.mp hns; classical
  let f : MvPolynomial σ R →ₐ[R] TrivSqZeroExt R (R × R) := MvPolynomial.aeval fun k ↦
    if k = i then TrivSqZeroExt.inr (1, 0) else if k = j then TrivSqZeroExt.inr (0, 1) else 0
  obtain ⟨g, hg⟩ := IsQuasiFree.exists_lift_elem (heisenbergProj R) heisenbergProj_surjective
    (fun _ _ ↦ heisenbergProj_sq_zero) f
  let Mi := g (MvPolynomial.X i); let Mj := g (MvPolynomial.X j)
  obtain ⟨ai, bi, ci⟩ := heisenbergProj_coords Mi (c := 0) (a := 1) (b := 0)
    (by simpa [Mi, f] using DFunLike.congr_fun hg (MvPolynomial.X i))
  obtain ⟨aj, bj, cj⟩ := heisenbergProj_coords Mj (c := 0) (a := 0) (b := 1)
    (by simpa [Mj, f, hij.symm] using DFunLike.congr_fun hg (MvPolynomial.X j))
  rcases Mi.property with ⟨_, _, _, _, di⟩; rcases Mj.property with ⟨_, _, _, _, dj⟩
  have hentry := congrArg (fun M : heisenbergSubalgebra R ↦ M.val 0 2)
    (show Mi * Mj = Mj * Mi by
      simp only [Mi, Mj, ← map_mul, mul_comm (MvPolynomial.X i) (MvPolynomial.X j)])
  have hlhs : (Mi * Mj).val 0 2 = 1 := by
    simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, ai, bi, cj, dj, aj]
  have hrhs : (Mj * Mi).val 0 2 = 0 := by
    simp [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, aj, bj, ci, di, ai]
  rw [hlhs, hrhs] at hentry; exact one_ne_zero hentry

/-- Positive `[Nontrivial]` witness over `ℤ`: `MvPolynomial (Fin 1) ℤ` is quasi-free over `ℤ`. -/
theorem isQuasiFree_int_mvPolynomial_fin_one : IsQuasiFree ℤ (MvPolynomial (Fin 1) ℤ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness over `ℤ`: `MvPolynomial (Fin 2) ℤ` is not quasi-free. -/
theorem not_isQuasiFree_int_mvPolynomial_fin_two : ¬ IsQuasiFree ℤ (MvPolynomial (Fin 2) ℤ) := by
  rw [isQuasiFree_mvPolynomial_iff]; exact not_subsingleton (Fin 2)
end Algebra
