module

public import PaperLib.Algebra.NonAssoc.Tortkara
public import PaperLib.Algebra.NonAssociative.Ideal
public import PaperLib.Algebra.NonAssociative.Variety
public import PaperLib.Algebra.TwoDimAlgebra.Basic

/-!
# Scalar-Invariant Ideals, Power Filtrations, and Free Anticommutative Algebras

This module provides a `PaperLib.NonAssocIdeal R A` compatibility layer unified onto
`NonAssocAlgebra.Ideal R A`, together with the canonical total-degree power filtration
(`PaperLib.NonAssocAlg.powSubmodule`, `PaperLib.NonAssocAlg.powIdeal`) with endomorphism and
automorphism descent, and the free anticommutative algebra (`PaperLib.FreeAnticommAlgebra R X`)
with its characteristic-free homogeneous $\mathbb{N}$-grading and exact power-ideal
characterization. The metabelian ideal and free metabelian anticommutative algebra live in
`PaperLib.Algebra.NonAssociative.FreeAnticommutative.Metabelian`.

## Main declarations

- `PaperLib.NonAssocIdeal`, `PaperLib.NonAssocIdeal.span`, `PaperLib.NonAssocIdeal.ker`,
  `PaperLib.NonAssocIdeal.comap`, `PaperLib.NonAssocIdeal.mul`,
  `PaperLib.NonAssocIdeal.Quotient.mk`, `PaperLib.NonAssocIdeal.Quotient.lift`,
  `PaperLib.NonAssocIdeal.Quotient.factor`, `PaperLib.NonAssocIdeal.Quotient.mapEnd`,
  `PaperLib.NonAssocIdeal.Quotient.mapAut`
- `PaperLib.NonAssocAlg.powSubmodule`, `PaperLib.NonAssocAlg.powIdeal`,
  `PaperLib.NonUnitalAlgHom.map_mem_powIdeal`, `PaperLib.NonAssocAlg.modPowEnd`,
  `PaperLib.NonAssocAlg.modPowAut`, `PaperLib.NonAssocAlg.mem_powIdeal_iff_of_gradedProj`
- `PaperLib.FreeNonUnitalNonAssocAlgebra.anticommIdeal`,
  `PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj`, `PaperLib.FreeAnticommAlgebra`,
  `PaperLib.FreeAnticommAlgebra.of`, `PaperLib.FreeAnticommAlgebra.word`,
  `PaperLib.FreeAnticommAlgebra.mk`, `PaperLib.FreeAnticommAlgebra.lift`,
  `PaperLib.FreeAnticommAlgebra.homogeneousProj`,
  `PaperLib.FreeAnticommAlgebra.homogeneousSubmodule`,
  `PaperLib.FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero`

## References

* Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev, *Chein Automorphisms of Free Metabelian
  Anticommutative Algebras*, arXiv:2512.11688 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped MonoidAlgebra NonUnitalAlgEquiv

/-! ### 1. Scalar-Invariant Two-Sided Ideals and Quotients (`NonAssocIdeal`) -/

/-- A scalar-invariant two-sided ideal of a non-unital non-associative `R`-algebra `A`, unified
onto `_root_.NonAssocAlgebra.Ideal R A`. -/
abbrev NonAssocIdeal (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    Type _ :=
  _root_.NonAssocAlgebra.Ideal R A

namespace NonAssocIdeal

section Basic
variable {R A B C : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]
  [NonUnitalNonAssocRing C] [Module R C]

/-- Reinterpret a `NonAssocIdeal R A` as its underlying `Submodule R A`. -/
abbrev toSubmodule (I : NonAssocIdeal R A) : Submodule R A :=
  _root_.NonAssocAlgebra.Ideal.toSubmodule I

/-- Non-instance compatibility alias for `NonAssocAlgebra.Ideal.instCoeSubmodule`. -/
abbrev instCoeSubmodule : CoeOut (NonAssocIdeal R A) (Submodule R A) :=
  _root_.NonAssocAlgebra.Ideal.instCoeSubmodule

/-- Two ideals are equal if and only if they have the same elements. -/
theorem ext {I J : NonAssocIdeal R A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

/-- Two ideals are equal if and only if they have the same elements. -/
theorem ext_iff {I J : NonAssocIdeal R A} : I = J ↔ ∀ x, x ∈ I ↔ x ∈ J :=
  _root_.NonAssocAlgebra.Ideal.ext_iff

/-- Membership in `I.toSubmodule` agrees with membership in `I`. -/
theorem mem_toSubmodule (I : NonAssocIdeal R A) {x : A} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Underlying set of `I.toSubmodule` agrees with `I`. -/
theorem coe_toSubmodule (I : NonAssocIdeal R A) : (I.toSubmodule : Set A) = I := rfl

/-- `NonAssocIdeal.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (NonAssocIdeal.toSubmodule : NonAssocIdeal R A → Submodule R A) :=
  _root_.NonAssocAlgebra.Ideal.toSubmodule_injective

/-- Two ideals are equal iff their underlying `Submodule`s are equal. -/
theorem toSubmodule_inj {I J : NonAssocIdeal R A} : I.toSubmodule = J.toSubmodule ↔ I = J :=
  _root_.NonAssocAlgebra.Ideal.toSubmodule_inj

/-- Inclusion on ideals agrees with inclusion on their underlying `Submodule`s. -/
theorem toSubmodule_le_toSubmodule {I J : NonAssocIdeal R A} :
    I.toSubmodule ≤ J.toSubmodule ↔ I ≤ J := Iff.rfl

/-- Construct a `NonAssocIdeal R A` from an `R`-submodule closed under left and right
multiplication by arbitrary elements of `A`. -/
@[expose] def mk (p : Submodule R A) (hl : ∀ (a : A) {x : A}, x ∈ p → a * x ∈ p)
    (hr : ∀ {x : A} (b : A), x ∈ p → x * b ∈ p) : NonAssocIdeal R A :=
  _root_.NonAssocAlgebra.Ideal.ofMulMem p (fun a _ hx ↦ hl a hx) (fun _ hx b ↦ hr b hx)

@[simp, grind =]
theorem mem_mk (p : Submodule R A) (hl hr) {x : A} : x ∈ mk p hl hr ↔ x ∈ p := Iff.rfl

/-- Left multiplication of an element in `I` by any `a : A` remains in `I`. -/
theorem mul_mem_left (I : NonAssocIdeal R A) (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I :=
  _root_.NonAssocAlgebra.Ideal.mul_mem_left I a hx

/-- Right multiplication of an element in `I` by any `b : A` remains in `I`. -/
theorem mul_mem_right (I : NonAssocIdeal R A) {x : A} (b : A) (hx : x ∈ I) : x * b ∈ I :=
  _root_.NonAssocAlgebra.Ideal.mul_mem_right I hx b

/-- Underlying submodule of `⊤`. -/
theorem toSubmodule_top : (⊤ : NonAssocIdeal R A).toSubmodule = ⊤ := rfl

/-- Underlying submodule of `⊥`. -/
theorem toSubmodule_bot : (⊥ : NonAssocIdeal R A).toSubmodule = ⊥ := rfl

/-- Underlying submodule of `I ⊓ J`. -/
theorem toSubmodule_inf (I J : NonAssocIdeal R A) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

/-- Underlying submodule of `I ⊔ J`. -/
theorem toSubmodule_sup (I J : NonAssocIdeal R A) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

/-- Underlying submodule of `sInf S`. -/
theorem toSubmodule_sInf (S : Set (NonAssocIdeal R A)) :
    (sInf S).toSubmodule = ⨅ I ∈ S, I.toSubmodule := rfl

/-- Underlying submodule of `sSup S`. -/
theorem toSubmodule_sSup (S : Set (NonAssocIdeal R A)) :
    (sSup S).toSubmodule = ⨆ I ∈ S, I.toSubmodule := rfl

/-- Every `x : A` belongs to `⊤`. -/
theorem mem_top {x : A} : x ∈ (⊤ : NonAssocIdeal R A) := trivial

/-- Membership in `⊥` is equality with `0`. -/
theorem mem_bot {x : A} : x ∈ (⊥ : NonAssocIdeal R A) ↔ x = 0 := Submodule.mem_bot R

/-- Membership in `I ⊓ J` is membership in both `I` and `J`. -/
theorem mem_inf {I J : NonAssocIdeal R A} {x : A} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Membership in `sInf S` is membership in every `I ∈ S`. -/
theorem mem_sInf {S : Set (NonAssocIdeal R A)} {x : A} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := _root_.NonAssocAlgebra.Ideal.mem_sInf

/-- Underlying submodule of `⨆ i, f i`. -/
theorem toSubmodule_iSup {ι : Sort*} (f : ι → NonAssocIdeal R A) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule :=
  _root_.NonAssocAlgebra.Ideal.toSubmodule_iSup f

/-- Underlying submodule of `⨅ i, f i`. -/
theorem toSubmodule_iInf {ι : Sort*} (f : ι → NonAssocIdeal R A) :
    (⨅ i, f i).toSubmodule = ⨅ i, (f i).toSubmodule :=
  _root_.NonAssocAlgebra.Ideal.toSubmodule_iInf f

variable (R) in
/-- The smallest `NonAssocIdeal R A` containing a subset `s : Set A`. -/
abbrev span (s : Set A) : NonAssocIdeal R A := _root_.NonAssocAlgebra.Ideal.span R s

/-- Unfolding characterization of `NonAssocIdeal.span`. -/
theorem span_def (s : Set A) : span R s = sInf {I : NonAssocIdeal R A | s ⊆ I} := rfl

/-- Membership in `NonAssocIdeal.span R s` holds iff the element lies in every ideal containing
`s`. -/
theorem mem_span_iff {s : Set A} {x : A} :
    x ∈ span R s ↔ ∀ I : NonAssocIdeal R A, s ⊆ I → x ∈ I := mem_sInf

/-- Every generating set `s` is contained in `NonAssocIdeal.span R s`. -/
theorem subset_span {s : Set A} : s ⊆ span R s := _root_.NonAssocAlgebra.Ideal.subset_span

/-- Galois property `span R s ≤ I ↔ s ⊆ I`. -/
theorem span_le {s : Set A} {I : NonAssocIdeal R A} : span R s ≤ I ↔ s ⊆ I :=
  _root_.NonAssocAlgebra.Ideal.span_le

/-- Monotonicity of `NonAssocIdeal.span`. -/
theorem span_mono {s t : Set A} (h : s ⊆ t) : span R s ≤ span R t :=
  span_le.mpr (h.trans subset_span)

@[simp, grind =]
theorem span_empty : span R (∅ : Set A) = ⊥ := le_bot_iff.mp (span_le.mpr (Set.empty_subset _))

/-- Elimination principle for `x ∈ NonAssocIdeal.span R s` by closure under `0`, `+`, scalar
multiplication, and left/right multiplication in `A`. -/
@[elab_as_elim]
theorem span_induction {s : Set A} {p : ∀ x, x ∈ span R s → Prop}
    (mem : ∀ (x) (hx : x ∈ s), p x (subset_span hx))
    (zero : p 0 (zero_mem (span R s)))
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) (SMulMemClass.smul_mem r hx))
    (mul_left : ∀ (a : A) x hx, p x hx → p (a * x) ((span R s).mul_mem_left a hx))
    (mul_right : ∀ x (b : A) hx, p x hx → p (x * b) (NonAssocIdeal.mul_mem_right (span R s) b hx))
    {x : A} (hx : x ∈ span R s) : p x hx :=
  _root_.NonAssocAlgebra.Ideal.span_induction mem zero add smul mul_left mul_right hx

/-- Pullback of a `NonAssocIdeal R B` along a non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B`.
-/
abbrev comap (f : A →ₙₐ[R] B) (J : NonAssocIdeal R B) : NonAssocIdeal R A :=
  _root_.NonAssocAlgebra.Ideal.comap f J

/-- Unfolding characterization of `NonAssocIdeal.comap`. -/
theorem comap_def (f : A →ₙₐ[R] B) (J : NonAssocIdeal R B) :
    comap f J = mk (J.toSubmodule.comap (f : A →ₗ[R] B))
      (fun a {_} hx ↦ by change f (a * _) ∈ J; rw [map_mul]; exact J.mul_mem_left (f a) hx)
      (fun {_} b hx ↦ by change f (_ * b) ∈ J; rw [map_mul]; exact J.mul_mem_right (f b) hx) :=
  rfl

/-- Membership in `comap f J` is membership of `f x` in `J`. -/
theorem mem_comap {f : A →ₙₐ[R] B} {J : NonAssocIdeal R B} {x : A} :
    x ∈ comap f J ↔ f x ∈ J := Iff.rfl

@[simp, grind =] theorem comap_id (I : NonAssocIdeal R A) :
    comap (_root_.NonUnitalAlgHom.id R A) I = I := by ext; rfl

/-- Functoriality of `comap` under homomorphism composition. -/
theorem comap_comp (g : B →ₙₐ[R] C) (f : A →ₙₐ[R] B) (K : NonAssocIdeal R C) :
    comap (g.comp f) K = comap f (comap g K) := by ext; rfl

/-- `NonAssocIdeal.comap` is monotone. -/
theorem comap_mono (f : A →ₙₐ[R] B) {J₁ J₂ : NonAssocIdeal R B} (h : J₁ ≤ J₂) :
    comap f J₁ ≤ comap f J₂ := fun _ hx ↦ mem_comap.mpr (h (mem_comap.mp hx))

/-- Kernel of `f : A →ₙₐ[R] B` as a `NonAssocIdeal R A`. -/
abbrev ker (f : A →ₙₐ[R] B) : NonAssocIdeal R A := _root_.NonAssocAlgebra.Ideal.ker f

/-- Unfolding characterization of `NonAssocIdeal.ker`. -/
theorem ker_def (f : A →ₙₐ[R] B) : ker f = comap f ⊥ := rfl

/-- Membership in `ker f` is `f x = 0`. -/
theorem mem_ker {f : A →ₙₐ[R] B} {x : A} : x ∈ ker f ↔ f x = 0 :=
  _root_.NonAssocAlgebra.Ideal.mem_ker

/-- The two-sided ideal generated by all products `x * y` with `x ∈ I` and `y ∈ J`. -/
@[expose] def mul (I J : NonAssocIdeal R A) : NonAssocIdeal R A :=
  span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y}

/-- Unfolding characterization of `NonAssocIdeal.mul`. -/
theorem mul_def (I J : NonAssocIdeal R A) :
    mul I J = span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y} := rfl

/-- Every product `x * y` with `x ∈ I` and `y ∈ J` lies in `NonAssocIdeal.mul I J`. -/
theorem mul_mem_mul {I J : NonAssocIdeal R A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ mul I J := subset_span ⟨x, hx, y, hy, rfl⟩

/-- `NonAssocAlg.mulSubmodule R I.toSubmodule J.toSubmodule` is contained in `(mul I J).toSubmodule`
and both are contained in `I ⊓ J`. -/
theorem mulSubmodule_le_mul (I J : NonAssocIdeal R A) :
    _root_.NonAssocAlg.mulSubmodule R I.toSubmodule J.toSubmodule ≤ (mul I J).toSubmodule :=
  _root_.NonAssocAlg.mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ mul_mem_mul (I := I) (J := J) hx hy

/-- The product ideal `mul I J` is contained in `I ⊓ J`. -/
theorem mul_le_inf (I J : NonAssocIdeal R A) : mul I J ≤ I ⊓ J := by
  rw [mul_def, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mem_inf.mpr ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩

end Basic

section Quotient
variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]

namespace Quotient

/-- Ring congruence on `A` induced by `I : NonAssocIdeal R A` whose underlying additive congruence
agrees definitionally with `Submodule.quotientRel I.toSubmodule`. -/
@[expose] protected def ringCon (I : NonAssocIdeal R A) : RingCon A where
  __ := QuotientAddGroup.con I.toSubmodule.toAddSubgroup
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ := by
    change (QuotientAddGroup.leftRel I.toSubmodule.toAddSubgroup) _ _ at h₁ h₂ ⊢
    rw [QuotientAddGroup.leftRel_apply] at h₁ h₂ ⊢
    have h₁' : a₁ - b₁ ∈ I := by
      have := neg_mem h₁; rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at this
    have h₂' : a₂ - b₂ ∈ I := by
      have := neg_mem h₂; rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at this
    have hdiff : b₁ * b₂ - a₁ * a₂ ∈ I := by
      have heq : b₁ * b₂ - a₁ * a₂ = -(a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂) := by
        rw [mul_sub, sub_mul]; abel
      rw [heq]; exact neg_mem (add_mem (I.mul_mem_left a₁ h₂') (I.mul_mem_right b₂ h₁'))
    change -(a₁ * a₂) + b₁ * b₂ ∈ I; rwa [sub_eq_add_neg, add_comm] at hdiff

/-- Canonical quotient homomorphism `mk I : A →ₙₐ[R] A ⧸ I`. -/
abbrev mk (I : NonAssocIdeal R A) : A →ₙₐ[R] A ⧸ I := _root_.NonAssocAlgebra.Ideal.mkQ I

/-- Evaluation of `mk I a` as the submodule quotient projection `Submodule.Quotient.mk a`. -/
theorem mk_def (I : NonAssocIdeal R A) (a : A) :
    mk I a = (Submodule.Quotient.mk a : A ⧸ I.toSubmodule) := rfl

@[simp] theorem submoduleQuotientMk_eq_mk (I : NonAssocIdeal R A) (a : A) :
    (Submodule.Quotient.mk a : A ⧸ I.toSubmodule) = mk I a := rfl

/-- `NonAssocIdeal.Quotient.mk I` is surjective. -/
theorem mk_surjective (I : NonAssocIdeal R A) : Function.Surjective (mk I) :=
  _root_.NonAssocAlgebra.Ideal.mkQ_surjective I

/-- Elimination principle along `NonAssocIdeal.Quotient.mk I`. -/
@[elab_as_elim]
protected theorem induction_on {I : NonAssocIdeal R A} {p : A ⧸ I → Prop} (x : A ⧸ I)
    (h : ∀ a : A, p (mk I a)) : p x := Submodule.Quotient.induction_on I.toSubmodule x h

/-- `mk I a = 0` in `A ⧸ I` iff `a ∈ I`. -/
theorem mk_eq_zero_iff {I : NonAssocIdeal R A} {a : A} : mk I a = 0 ↔ a ∈ I :=
  _root_.NonAssocAlgebra.Ideal.mkQ_eq_zero_iff

/-- `mk I a = mk I b` in `A ⧸ I` iff `a - b ∈ I`. -/
theorem mk_eq_mk_iff {I : NonAssocIdeal R A} {a b : A} : mk I a = mk I b ↔ a - b ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The kernel of `NonAssocIdeal.Quotient.mk I` is `I`. -/
theorem ker_mk (I : NonAssocIdeal R A) : NonAssocIdeal.ker (mk I) = I :=
  _root_.NonAssocAlgebra.Ideal.ker_mkQ I

/-- Two non-unital algebra homomorphisms out of `A ⧸ I` are equal when they agree on `mk I`. -/
@[ext 1100]
theorem nonUnitalAlgHom_ext {I : NonAssocIdeal R A} {f g : (A ⧸ I) →ₙₐ[R] B}
    (h : ∀ a : A, f (mk I a) = g (mk I a)) : f = g :=
  _root_.NonUnitalAlgHom.ext fun x ↦ Quotient.induction_on x h

/-- Universal descent of `f : A →ₙₐ[R] B` vanishing on `I` to `(A ⧸ I) →ₙₐ[R] B`. -/
@[expose] def lift (I : NonAssocIdeal R A) (f : A →ₙₐ[R] B) (hf : ∀ x ∈ I, f x = 0) :
    (A ⧸ I) →ₙₐ[R] B :=
  _root_.NonAssocAlgebra.Ideal.liftQ I f fun _ hx ↦
    _root_.NonAssocAlgebra.Ideal.mem_ker.mpr (hf _ hx)

@[simp, grind =]
theorem lift_mk (I : NonAssocIdeal R A) (f : A →ₙₐ[R] B) (hf : ∀ x ∈ I, f x = 0) (a : A) :
    lift I f hf (mk I a) = f a := rfl

@[simp, grind =]
theorem lift_comp_mk (I : NonAssocIdeal R A) (f : A →ₙₐ[R] B) (hf : ∀ x ∈ I, f x = 0) :
    (lift I f hf).comp (mk I) = f := _root_.NonUnitalAlgHom.ext fun _ ↦ rfl

/-- Canonical quotient homomorphism `(A ⧸ I) →ₙₐ[R] (A ⧸ J)` induced by an inclusion `I ≤ J`. -/
@[expose] def factor {I J : NonAssocIdeal R A} (h : I ≤ J) : (A ⧸ I) →ₙₐ[R] (A ⧸ J) :=
  lift I (mk J) fun _ hx ↦ mk_eq_zero_iff.mpr (h hx)

@[simp, grind =] theorem factor_mk {I J : NonAssocIdeal R A} (h : I ≤ J) (a : A) :
    factor h (mk I a) = mk J a := rfl

@[simp] theorem factor_comp_mk {I J : NonAssocIdeal R A} (h : I ≤ J) :
    (factor h).comp (mk I) = mk J := rfl

@[simp] theorem factor_refl (I : NonAssocIdeal R A) :
    factor (le_refl I) = _root_.NonUnitalAlgHom.id R (A ⧸ I) := by ext; rfl

@[simp] theorem factor_comp {I J K : NonAssocIdeal R A} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    (factor h₂).comp (factor h₁) = factor (h₁.trans h₂) := by ext; rfl

/-- `NonAssocIdeal.Quotient.factor h` is surjective. -/
theorem factor_surjective {I J : NonAssocIdeal R A} (h : I ≤ J) :
    Function.Surjective (factor h) := by
  intro y; obtain ⟨a, rfl⟩ := mk_surjective J y; exact ⟨mk I a, rfl⟩

/-- Descend an endomorphism `φ : A →ₙₐ[R] A` leaving `I` invariant (`∀ x ∈ I, φ x ∈ I`) to an
endomorphism `(A ⧸ I) →ₙₐ[R] (A ⧸ I)`. -/
@[expose] def mapEnd (I : NonAssocIdeal R A) (φ : A →ₙₐ[R] A) (hφ : ∀ x ∈ I, φ x ∈ I) :
    (A ⧸ I) →ₙₐ[R] (A ⧸ I) :=
  lift I ((mk I).comp φ) fun x hx ↦ mk_eq_zero_iff.mpr (hφ x hx)

@[simp, grind =]
theorem mapEnd_mk (I : NonAssocIdeal R A) (φ : A →ₙₐ[R] A) (hφ : ∀ x ∈ I, φ x ∈ I) (a : A) :
    mapEnd I φ hφ (mk I a) = mk I (φ a) := rfl

@[simp] theorem mapEnd_id (I : NonAssocIdeal R A) :
    mapEnd I (_root_.NonUnitalAlgHom.id R A) (fun _ hx ↦ hx) =
      _root_.NonUnitalAlgHom.id R (A ⧸ I) := by ext; rfl

@[simp] theorem mapEnd_comp (I : NonAssocIdeal R A) (ψ φ : A →ₙₐ[R] A)
    (hψ : ∀ x ∈ I, ψ x ∈ I) (hφ : ∀ x ∈ I, φ x ∈ I) :
    mapEnd I (ψ.comp φ) (fun x hx ↦ hψ (φ x) (hφ x hx)) =
      (mapEnd I ψ hψ).comp (mapEnd I φ hφ) := by ext; rfl

/-- Descend an automorphism `φ : A ≃ₙₐ[R] A` leaving `I` invariant in both directions to an
automorphism `(A ⧸ I) ≃ₙₐ[R] (A ⧸ I)`. -/
@[expose] def mapAut (I : NonAssocIdeal R A) (φ : A ≃ₙₐ[R] A)
    (hφ : ∀ x ∈ I, φ x ∈ I) (hφ' : ∀ x ∈ I, φ.symm x ∈ I) : (A ⧸ I) ≃ₙₐ[R] (A ⧸ I) where
  toFun := mapEnd I φ.toNonUnitalAlgHom (fun x hx ↦ hφ x hx)
  invFun := mapEnd I φ.symm.toNonUnitalAlgHom (fun x hx ↦ hφ' x hx)
  left_inv x := Quotient.induction_on x fun a ↦ by
    change mk I (φ.symm (φ a)) = mk I a; rw [φ.symm_apply_apply]
  right_inv x := Quotient.induction_on x fun a ↦ by
    change mk I (φ (φ.symm a)) = mk I a; rw [φ.apply_symm_apply]
  map_mul' := map_mul _; map_add' := map_add _; map_smul' := map_smul _

@[simp, grind =] theorem mapAut_mk (I : NonAssocIdeal R A) (φ : A ≃ₙₐ[R] A)
    (hφ : ∀ x ∈ I, φ x ∈ I) (hφ' : ∀ x ∈ I, φ.symm x ∈ I) (a : A) :
    mapAut I φ hφ hφ' (mk I a) = mk I (φ a) := rfl

@[simp] theorem mapAut_refl (I : NonAssocIdeal R A) :
    mapAut I (NonUnitalAlgEquiv.refl R A) (fun _ hx ↦ hx) (fun _ hx ↦ hx) =
      NonUnitalAlgEquiv.refl R (A ⧸ I) := by ext x; refine Quotient.induction_on x fun _ ↦ rfl

@[simp] theorem mapAut_trans (I : NonAssocIdeal R A) (φ ψ : A ≃ₙₐ[R] A)
    (hφ : ∀ x ∈ I, φ x ∈ I) (hφ' : ∀ x ∈ I, φ.symm x ∈ I)
    (hψ : ∀ x ∈ I, ψ x ∈ I) (hψ' : ∀ x ∈ I, ψ.symm x ∈ I) :
    mapAut I (φ.trans ψ) (fun x hx ↦ hψ (φ x) (hφ x hx))
        (fun x hx ↦ hφ' (ψ.symm x) (hψ' x hx)) =
      (mapAut I φ hφ hφ').trans (mapAut I ψ hψ hψ') := by
  ext x; refine Quotient.induction_on x fun _ ↦ rfl

@[simp] theorem mapAut_symm (I : NonAssocIdeal R A) (φ : A ≃ₙₐ[R] A)
    (hφ : ∀ x ∈ I, φ x ∈ I) (hφ' : ∀ x ∈ I, φ.symm x ∈ I) :
    (mapAut I φ hφ hφ').symm = mapAut I φ.symm hφ' hφ := by
  ext x; refine Quotient.induction_on x fun _ ↦ rfl

end Quotient
end Quotient

end NonAssocIdeal

/-! ### 2. Total-Degree Power Filtration (`powSubmodule`, `powIdeal`) -/

namespace NonAssocAlg

section PowerFiltration
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The `m`-th total-degree power submodule $A^m$ of a non-unital non-associative `R`-algebra `A`:
`powSubmodule R A 0 = ⊤`, `powSubmodule R A 1 = ⊤`, and for `m ≥ 2`, the supremum over all
positive decompositions `i + j = m` (`i, j ≥ 1`) of `_root_.NonAssocAlg.mulSubmodule R
(powSubmodule R A i) (powSubmodule R A j)`. -/
@[expose] def powSubmodule : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | m + 2 =>
      ⨆ p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = m + 2},
        have _hlt1 : p.val.1 < m + 2 := by
            have := p.property.1; have := p.property.2.1; have := p.property.2.2; omega
        have _hlt2 : p.val.2 < m + 2 := by
            have := p.property.1; have := p.property.2.1; have := p.property.2.2; omega
        _root_.NonAssocAlg.mulSubmodule R (powSubmodule p.val.1) (powSubmodule p.val.2)
termination_by m => m

@[simp, grind =] theorem powSubmodule_zero : powSubmodule R A 0 = ⊤ := by rw [powSubmodule]

@[simp, grind =] theorem powSubmodule_one : powSubmodule R A 1 = ⊤ := by rw [powSubmodule]

/-- Unfolding formula for `powSubmodule R A m` when `2 ≤ m`. -/
theorem powSubmodule_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    powSubmodule R A m =
      ⨆ p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = m},
        _root_.NonAssocAlg.mulSubmodule R (powSubmodule R A p.val.1)
            (powSubmodule R A p.val.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩; conv_lhs => rw [powSubmodule]

/-- The square submodule `powSubmodule R A 2` equals `_root_.NonAssocAlg.mulSubmodule R ⊤ ⊤`. -/
@[simp, grind =] theorem powSubmodule_two :
    powSubmodule R A 2 = _root_.NonAssocAlg.mulSubmodule R ⊤ ⊤ := by
  rw [powSubmodule_of_two_le R A (le_refl 2)]
  refine le_antisymm (iSup_le fun ⟨⟨i, j⟩, hi, hj, hij⟩ ↦ ?_)
    (le_iSup_of_le ⟨(1, 1), le_refl 1, le_refl 1, rfl⟩ (by rw [powSubmodule_one]))
  obtain rfl : i = 1 := by omega
  obtain rfl : j = 1 := by omega
  rw [powSubmodule_one]

variable {R A}

/-- Products of elements from `powSubmodule R A i` and `powSubmodule R A j` (`i, j ≥ 1`) lie in
`powSubmodule R A (i + j)`. -/
theorem mul_mem_powSubmodule {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ powSubmodule R A i) (hy : y ∈ powSubmodule R A j) :
    x * y ∈ powSubmodule R A (i + j) := by
  rw [powSubmodule_of_two_le R A (by omega)]
  exact Submodule.mem_iSup_of_mem ⟨(i, j), hi, hj, rfl⟩
    (_root_.NonAssocAlg.mul_mem_mulSubmodule hx hy)

/-- Submultiplicativity of `powSubmodule` at the submodule level (`i, j ≥ 1`). -/
theorem mulSubmodule_powSubmodule_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    _root_.NonAssocAlg.mulSubmodule R (powSubmodule R A i) (powSubmodule R A j) ≤
      powSubmodule R A (i + j) :=
  _root_.NonAssocAlg.mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ mul_mem_powSubmodule hi hj hx hy

variable (R A)

/-- Consecutive inclusion `powSubmodule R A (m + 1) ≤ powSubmodule R A m`. -/
theorem powSubmodule_succ_le (m : ℕ) : powSubmodule R A (m + 1) ≤ powSubmodule R A m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k; · simp
    · rw [powSubmodule_one]; exact le_top
    · rw [powSubmodule_of_two_le R A (by omega)]
      refine iSup_le fun ⟨⟨i, j⟩, hi, hj, hij⟩ ↦ ?_
      dsimp only at hi hj hij ⊢
      rcases (by omega : 2 ≤ i ∨ 2 ≤ j) with hi2 | hj2
      · have hle : powSubmodule R A i ≤ powSubmodule R A (i - 1) := by
          have hstep := ih (i - 1) (by omega); rwa [Nat.sub_add_cancel hi] at hstep
        have hmul := (_root_.NonAssocAlg.mulSubmodule_mono hle le_rfl).trans
          (mulSubmodule_powSubmodule_le (A := A) (by omega : 1 ≤ i - 1) hj)
        rwa [show (i - 1) + j = k + 2 by omega] at hmul
      · have hle : powSubmodule R A j ≤ powSubmodule R A (j - 1) := by
          have hstep := ih (j - 1) (by omega); rwa [Nat.sub_add_cancel hj] at hstep
        have hmul := (_root_.NonAssocAlg.mulSubmodule_mono le_rfl hle).trans
          (mulSubmodule_powSubmodule_le (A := A) hi (by omega : 1 ≤ j - 1))
        rwa [show i + (j - 1) = k + 2 by omega] at hmul

/-- The total-degree power filtration `powSubmodule R A` is antitone (`m ≤ n → A^n ≤ A^m`). -/
theorem powSubmodule_antitone : Antitone (powSubmodule R A) :=
  antitone_nat_of_succ_le (powSubmodule_succ_le R A)

/-- Left ambient multiplication leaves `powSubmodule R A m` invariant. -/
theorem mul_mem_left_powSubmodule (m : ℕ) (a : A) {x : A} (hx : x ∈ powSubmodule R A m) :
    a * x ∈ powSubmodule R A m := by
  rcases m with _ | m; · simp
  exact powSubmodule_antitone R A (by omega : m + 1 ≤ 1 + (m + 1))
    (mul_mem_powSubmodule (le_refl 1) (Nat.succ_pos m) (by simp) hx)

/-- Right ambient multiplication leaves `powSubmodule R A m` invariant. -/
theorem mul_mem_right_powSubmodule (m : ℕ) {x : A} (b : A) (hx : x ∈ powSubmodule R A m) :
    x * b ∈ powSubmodule R A m := by
  rcases m with _ | m; · simp
  exact powSubmodule_antitone R A (by omega : m + 1 ≤ (m + 1) + 1)
    (mul_mem_powSubmodule (Nat.succ_pos m) (le_refl 1) hx (by simp))

/-- The `m`-th total-degree power ideal `powIdeal R A m : NonAssocIdeal R A` with underlying
submodule `powSubmodule R A m`. -/
@[expose] def powIdeal (m : ℕ) : NonAssocIdeal R A :=
  NonAssocIdeal.mk (powSubmodule R A m)
    (fun a {_} hx ↦ mul_mem_left_powSubmodule R A m a hx)
    (fun {_} b hx ↦ mul_mem_right_powSubmodule R A m b hx)

/-- Unfolding characterization of `powIdeal`. -/
theorem powIdeal_def (m : ℕ) :
    powIdeal R A m = NonAssocIdeal.mk (powSubmodule R A m)
      (fun a {_} hx ↦ mul_mem_left_powSubmodule R A m a hx)
      (fun {_} b hx ↦ mul_mem_right_powSubmodule R A m b hx) := rfl

@[simp, grind =]
theorem toSubmodule_powIdeal (m : ℕ) : (powIdeal R A m).toSubmodule = powSubmodule R A m := rfl

@[simp, grind =]
theorem mem_powIdeal_iff {m : ℕ} {x : A} : x ∈ powIdeal R A m ↔ x ∈ powSubmodule R A m := Iff.rfl

@[simp, grind =] theorem powIdeal_zero : powIdeal R A 0 = ⊤ :=
  NonAssocIdeal.toSubmodule_injective (powSubmodule_zero R A)

@[simp, grind =] theorem powIdeal_one : powIdeal R A 1 = ⊤ :=
  NonAssocIdeal.toSubmodule_injective (powSubmodule_one R A)

/-- The filtration `powIdeal R A` is antitone. -/
theorem powIdeal_antitone : Antitone (powIdeal R A) :=
  fun _ _ hmn ↦ NonAssocIdeal.toSubmodule_le_toSubmodule.mp (powSubmodule_antitone R A hmn)

variable {R A} in
/-- Products of elements from `powIdeal R A i` and `powIdeal R A j` (`i, j ≥ 1`) lie in
`powIdeal R A (i + j)`. -/
theorem mul_mem_powIdeal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ powIdeal R A i) (hy : y ∈ powIdeal R A j) :
    x * y ∈ powIdeal R A (i + j) := mul_mem_powSubmodule hi hj hx hy

variable {R A} in
/-- Exact power-ideal characterization for any $\mathbb{N}$-graded algebra equipped with degree
projections `proj : ℕ → A →ₗ[R] A` satisfying `proj 0 = 0`, convolution on products, finite sum
decomposition, and `proj d a ∈ powIdeal R A d` for `1 ≤ d`. -/
theorem mem_powIdeal_iff_of_gradedProj (proj : ℕ → A →ₗ[R] A) (h0 : proj 0 = 0)
    (hmul : ∀ d (a b : A), proj d (a * b) = ∑ i ∈ Finset.range (d + 1), proj i a * proj (d - i) b)
    (hsum : ∀ a : A, ∃ N : ℕ, a = ∑ d ∈ Finset.range N, proj d a)
    (hpow : ∀ {d : ℕ}, 1 ≤ d → ∀ a : A, proj d a ∈ powIdeal R A d)
    {m : ℕ} (hm : 1 ≤ m) (a : A) :
    a ∈ powIdeal R A m ↔ ∀ d < m, proj d a = 0 := by
  refine ⟨fun ha ↦ ?_, fun hvan ↦ ?_⟩
  · have hvanish : ∀ (k : ℕ), 1 ≤ k → ∀ x ∈ powSubmodule R A k,
        ∀ d < k, proj d x = 0 := by
      intro k hk; induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases Nat.eq_or_lt_of_le hk with rfl | hk2
        · intro x _ d hd; obtain rfl : d = 0 := by omega
          rw [h0, LinearMap.zero_apply]
        · intro x hx d hd; rw [powSubmodule_of_two_le R A hk2] at hx
          refine Submodule.iSup_induction
            (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = k} ↦
              _root_.NonAssocAlg.mulSubmodule R (powSubmodule R A p.val.1)
                  (powSubmodule R A p.val.2))
            (motive := fun y ↦ proj d y = 0) hx ?_ (map_zero _)
            (fun _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
          rintro ⟨⟨i, j⟩, hi, hj, hij⟩ z hz
          refine Submodule.span_induction (p := fun w _ ↦ proj d w = 0) ?_ (map_zero _)
            (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
            (fun r _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hz
          rintro _ ⟨u, hu, v, hv, rfl⟩; rw [hmul]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          by_cases hsi : s < i
          · rw [ih i (by omega) hi u hu s hsi, zero_mul]
          · rw [ih j (by omega) hj v hv (d - s)
              (by have := Finset.mem_range.mp hs; omega), mul_zero]
    exact hvanish m hm a ha
  · obtain ⟨N, hN⟩ := hsum a; rw [hN]
    refine sum_mem fun d _ ↦ ?_
    by_cases hdm : d < m
    · rw [hvan d hdm]; exact zero_mem _
    · have hle : m ≤ d := Nat.le_of_not_lt hdm
      exact powIdeal_antitone R A hle (hpow (hm.trans hle) a)

end PowerFiltration
end NonAssocAlg

namespace NonUnitalAlgHom
section PowIdealFunctoriality
variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]

/-- Every non-unital `R`-algebra homomorphism maps `powSubmodule R A m` into `powSubmodule R B m`.
-/
theorem map_mem_powSubmodule (f : A →ₙₐ[R] B) {m : ℕ} {x : A}
    (hx : x ∈ NonAssocAlg.powSubmodule R A m) : f x ∈ NonAssocAlg.powSubmodule R B m := by
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases m with _ | _ | k; · simp
    · simp
    · rw [NonAssocAlg.powSubmodule_of_two_le R A (by omega)] at hx
      refine Submodule.iSup_induction
        (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = k + 2} ↦
          _root_.NonAssocAlg.mulSubmodule R (NonAssocAlg.powSubmodule R A p.val.1)
            (NonAssocAlg.powSubmodule R A p.val.2))
        (motive := fun y ↦ f y ∈ NonAssocAlg.powSubmodule R B (k + 2)) hx ?_
        (by rw [map_zero]; exact zero_mem _) (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      rintro ⟨⟨i, j⟩, hi, hj, hij⟩ z hz
      refine Submodule.span_induction (p := fun w _ ↦ f w ∈ NonAssocAlg.powSubmodule R B (k + 2))
        ?_ (by rw [map_zero]; exact zero_mem _)
        (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun r _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
      rintro _ ⟨u, hu, v, hv, rfl⟩; rw [map_mul, ← hij]
      exact NonAssocAlg.mul_mem_powSubmodule hi hj (ih i (by omega) hu) (ih j (by omega) hv)

/-- Every non-unital `R`-algebra homomorphism maps `powIdeal R A m` into `powIdeal R B m`. -/
theorem map_mem_powIdeal (f : A →ₙₐ[R] B) {m : ℕ} {x : A}
    (hx : x ∈ NonAssocAlg.powIdeal R A m) : f x ∈ NonAssocAlg.powIdeal R B m :=
  map_mem_powSubmodule f hx

end PowIdealFunctoriality
end NonUnitalAlgHom

namespace NonAssocAlg
section ModPowDescent
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Canonical descent of an endomorphism `φ : A →ₙₐ[R] A` to the quotient modulo `powIdeal R A m`.
-/
@[expose] def modPowEnd (m : ℕ) (φ : A →ₙₐ[R] A) :
    (A ⧸ powIdeal R A m) →ₙₐ[R] (A ⧸ powIdeal R A m) :=
  NonAssocIdeal.Quotient.mapEnd (powIdeal R A m) φ fun _ hx ↦
    NonUnitalAlgHom.map_mem_powIdeal φ hx

@[simp, grind =] theorem modPowEnd_mk (m : ℕ) (φ : A →ₙₐ[R] A) (a : A) :
    modPowEnd m φ (NonAssocIdeal.Quotient.mk (powIdeal R A m) a) =
      NonAssocIdeal.Quotient.mk (powIdeal R A m) (φ a) := rfl

@[simp, grind =] theorem modPowEnd_id (m : ℕ) :
    modPowEnd m (_root_.NonUnitalAlgHom.id R A) =
      _root_.NonUnitalAlgHom.id R (A ⧸ powIdeal R A m) :=
  NonAssocIdeal.Quotient.mapEnd_id (powIdeal R A m)

@[simp, grind =] theorem modPowEnd_comp (m : ℕ) (ψ φ : A →ₙₐ[R] A) :
    modPowEnd m (ψ.comp φ) = (modPowEnd m ψ).comp (modPowEnd m φ) :=
  NonAssocIdeal.Quotient.mapEnd_comp (powIdeal R A m) ψ φ _ _

/-- Canonical descent of an automorphism `φ : A ≃ₙₐ[R] A` to an automorphism of
`A ⧸ powIdeal R A m`. -/
@[expose] def modPowAut (m : ℕ) (φ : A ≃ₙₐ[R] A) :
    (A ⧸ powIdeal R A m) ≃ₙₐ[R] (A ⧸ powIdeal R A m) :=
  NonAssocIdeal.Quotient.mapAut (powIdeal R A m) φ
    (fun _ hx ↦ NonUnitalAlgHom.map_mem_powIdeal φ.toNonUnitalAlgHom hx)
    (fun _ hx ↦ NonUnitalAlgHom.map_mem_powIdeal φ.symm.toNonUnitalAlgHom hx)

@[simp, grind =] theorem modPowAut_mk (m : ℕ) (φ : A ≃ₙₐ[R] A) (a : A) :
    modPowAut m φ (NonAssocIdeal.Quotient.mk (powIdeal R A m) a) =
      NonAssocIdeal.Quotient.mk (powIdeal R A m) (φ a) := rfl

@[simp, grind =] theorem modPowAut_refl (m : ℕ) :
    modPowAut m (NonUnitalAlgEquiv.refl R A) = NonUnitalAlgEquiv.refl R (A ⧸ powIdeal R A m) :=
  NonAssocIdeal.Quotient.mapAut_refl (powIdeal R A m)

@[simp, grind =] theorem modPowAut_trans (m : ℕ) (φ ψ : A ≃ₙₐ[R] A) :
    modPowAut m (φ.trans ψ) = (modPowAut m φ).trans (modPowAut m ψ) :=
  NonAssocIdeal.Quotient.mapAut_trans (powIdeal R A m) φ ψ _ _ _ _

@[simp, grind =] theorem modPowAut_symm (m : ℕ) (φ : A ≃ₙₐ[R] A) :
    (modPowAut m φ).symm = modPowAut m φ.symm :=
  NonAssocIdeal.Quotient.mapAut_symm (powIdeal R A m) φ _ _

end ModPowDescent
end NonAssocAlg

/-! ### 3. Free Anticommutative Algebra (`FreeAnticommAlgebra`) and Its $\mathbb{N}$-Grading -/

namespace FreeNonUnitalNonAssocAlgebra
section AnticommAndGrading

variable (R X : Type*) [CommRing R]

/-- The anticommutative relation ideal in `FreeNonUnitalNonAssocAlgebra R X`, generated as a
two-sided `R`-ideal by all squares `f * f`. -/
@[expose] noncomputable def anticommIdeal :
    NonAssocIdeal R (_root_.FreeNonUnitalNonAssocAlgebra R X) :=
  NonAssocIdeal.span R (Set.range fun f : _root_.FreeNonUnitalNonAssocAlgebra R X ↦ f * f)

theorem anticommIdeal_def :
    anticommIdeal R X =
      NonAssocIdeal.span R
        (Set.range fun f : _root_.FreeNonUnitalNonAssocAlgebra R X ↦ f * f) := rfl

/-- **Characteristic-free homogeneous spanning identity**: `anticommIdeal R X` coincides over any
commutative ring `R` with the two-sided `R`-ideal generated by diagonal word squares
`single w 1 * single w 1` and symmetrized word products
`single u 1 * single v 1 + single v 1 * single u 1`. -/
theorem anticommIdeal_eq_span_homogeneous :
    anticommIdeal R X =
      NonAssocIdeal.span R
        ({MonoidAlgebra.single w (1 : R) * MonoidAlgebra.single w 1 | w : FreeMagma X} ∪
          {MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single v 1 +
            MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1 |
            (u : FreeMagma X) (v : FreeMagma X)}) := by
  let S : Set (_root_.FreeNonUnitalNonAssocAlgebra R X) :=
    {MonoidAlgebra.single w (1 : R) * MonoidAlgebra.single w 1 | w : FreeMagma X} ∪
      {MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single v 1 +
        MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1 | (u : FreeMagma X) (v : FreeMagma X)}
  refine le_antisymm ?_ ?_
  · rw [anticommIdeal_def, NonAssocIdeal.span_le]; rintro _ ⟨f, rfl⟩
    have hpol : ∀ g h : _root_.FreeNonUnitalNonAssocAlgebra R X,
        g * h + h * g ∈ NonAssocIdeal.span R S := by
      intro g h
      refine MonoidAlgebra.induction_linear g (by simp)
        (fun g₁ g₂ hg₁ hg₂ ↦ by
          rw [show (g₁ + g₂) * h + h * (g₁ + g₂) = (g₁ * h + h * g₁) + (g₂ * h + h * g₂) by
            rw [add_mul, mul_add]; abel]
          exact add_mem hg₁ hg₂) fun u c ↦ ?_
      refine MonoidAlgebra.induction_linear h (by simp)
        (fun h₁ h₂ hh₁ hh₂ ↦ by
          rw [show MonoidAlgebra.single u c * (h₁ + h₂) + (h₁ + h₂) * MonoidAlgebra.single u c =
              (MonoidAlgebra.single u c * h₁ + h₁ * MonoidAlgebra.single u c) +
                (MonoidAlgebra.single u c * h₂ + h₂ * MonoidAlgebra.single u c) by
            rw [mul_add, add_mul]; abel]
          exact add_mem hh₁ hh₂) fun v d ↦ ?_
      rw [show MonoidAlgebra.single u c * MonoidAlgebra.single v d +
            MonoidAlgebra.single v d * MonoidAlgebra.single u c =
          (c * d) • (MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single v 1 +
            MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1) by
        simp only [MonoidAlgebra.single_mul_single, smul_add, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one, mul_comm d c]]
      exact SMulMemClass.smul_mem (c * d) (NonAssocIdeal.subset_span (Or.inr ⟨u, v, rfl⟩))
    refine @MonoidAlgebra.induction_linear R (FreeMagma X) _
      (fun p ↦ p * p ∈ NonAssocIdeal.span R S) f (by simp)
      (fun g h hg hh ↦ ?_) (fun w c ↦ ?_)
    · rw [show (g + h) * (g + h) = g * g + h * h + (g * h + h * g) by
        rw [add_mul, mul_add, mul_add]; abel]
      exact add_mem (add_mem hg hh) (hpol g h)
    · rw [show MonoidAlgebra.single w c * MonoidAlgebra.single w c =
          (c * c) • (MonoidAlgebra.single w (1 : R) * MonoidAlgebra.single w 1) by
        simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]]
      exact SMulMemClass.smul_mem (c * c) (NonAssocIdeal.subset_span (Or.inl ⟨w, rfl⟩))
  · rw [NonAssocIdeal.span_le]; rintro _ (⟨w, rfl⟩ | ⟨u, v, rfl⟩)
    · exact NonAssocIdeal.subset_span ⟨MonoidAlgebra.single w 1, rfl⟩
    · have hsum : (MonoidAlgebra.single u (1 : R) + MonoidAlgebra.single v 1) *
            (MonoidAlgebra.single u 1 + MonoidAlgebra.single v 1) ∈ anticommIdeal R X :=
        NonAssocIdeal.subset_span ⟨MonoidAlgebra.single u 1 + MonoidAlgebra.single v 1, rfl⟩
      have hu : MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single u 1 ∈ anticommIdeal R X :=
        NonAssocIdeal.subset_span ⟨MonoidAlgebra.single u 1, rfl⟩
      have hv : MonoidAlgebra.single v (1 : R) * MonoidAlgebra.single v 1 ∈ anticommIdeal R X :=
        NonAssocIdeal.subset_span ⟨MonoidAlgebra.single v 1, rfl⟩
      rw [show MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single v 1 +
            MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1 =
          (MonoidAlgebra.single u (1 : R) + MonoidAlgebra.single v 1) *
              (MonoidAlgebra.single u 1 + MonoidAlgebra.single v 1) -
            MonoidAlgebra.single u 1 * MonoidAlgebra.single u 1 -
            MonoidAlgebra.single v 1 * MonoidAlgebra.single v 1 by
        rw [add_mul, mul_add, mul_add]; abel]
      exact sub_mem (sub_mem hsum hu) hv

/-- Homogeneous degree-`d` projection on `FreeNonUnitalNonAssocAlgebra R X`, filtering coefficients
to words `w : FreeMagma X` with `w.degree = d`. -/
@[expose] noncomputable def homogeneousProj (d : ℕ) :
    _root_.FreeNonUnitalNonAssocAlgebra R X →ₗ[R] _root_.FreeNonUnitalNonAssocAlgebra R X where
  toFun p := MonoidAlgebra.ofCoeff (p.coeff.filter fun w ↦ w.degree = d)
  map_add' _ _ := MonoidAlgebra.coeff_inj.mp Finsupp.filter_add
  map_smul' _ _ := MonoidAlgebra.coeff_inj.mp Finsupp.filter_smul

theorem homogeneousProj_def (d : ℕ) (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    homogeneousProj R X d p = MonoidAlgebra.ofCoeff (p.coeff.filter fun w ↦ w.degree = d) := rfl

variable {R X}

@[simp, grind =]
theorem coeff_homogeneousProj (d : ℕ) (p : _root_.FreeNonUnitalNonAssocAlgebra R X)
    (w : FreeMagma X) :
    (homogeneousProj R X d p).coeff w = if w.degree = d then p.coeff w else 0 :=
  Finsupp.filter_apply (fun u : FreeMagma X ↦ u.degree = d) p.coeff w

@[simp]
theorem homogeneousProj_single (d : ℕ) (w : FreeMagma X) (c : R) :
    homogeneousProj R X d (MonoidAlgebra.single w c) =
      if w.degree = d then MonoidAlgebra.single w c else 0 := by
  refine MonoidAlgebra.coeff_inj.mp ?_
  change (MonoidAlgebra.single w c).coeff.filter (fun u : FreeMagma X ↦ u.degree = d) = _
  rw [MonoidAlgebra.coeff_single]
  split_ifs with hw
  · exact Finsupp.filter_single_of_pos (fun u : FreeMagma X ↦ u.degree = d) hw
  · rw [Finsupp.filter_single_of_neg (fun u : FreeMagma X ↦ u.degree = d) hw,
      MonoidAlgebra.coeff_zero]

theorem homogeneousProj_single_of_eq {d : ℕ} {w : FreeMagma X} (hw : w.degree = d) (c : R) :
    homogeneousProj R X d (MonoidAlgebra.single w c) = MonoidAlgebra.single w c := by
  rw [homogeneousProj_single]; split_ifs; · rfl

theorem homogeneousProj_single_of_ne {d : ℕ} {w : FreeMagma X} (hw : w.degree ≠ d) (c : R) :
    homogeneousProj R X d (MonoidAlgebra.single w c) = 0 := by
  rw [homogeneousProj_single]; split_ifs with h; · exact absurd h hw
  · rfl

/-- Degree-`0` projection vanishes identically on `FreeNonUnitalNonAssocAlgebra R X` because every
word in `FreeMagma X` has positive degree. -/
@[simp, grind =]
theorem homogeneousProj_zero_deg : homogeneousProj R X 0 = 0 := by
  apply LinearMap.ext; intro p; refine MonoidAlgebra.coeff_inj.mp ?_; ext w
  rw [coeff_homogeneousProj, LinearMap.zero_apply, MonoidAlgebra.coeff_zero]
  split_ifs with h; · exact absurd h (Nat.ne_of_gt w.degree_pos)
  · rfl

/-- Idempotence of `homogeneousProj R X d`. -/
@[simp, grind =]
theorem homogeneousProj_idem (d : ℕ) (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    homogeneousProj R X d (homogeneousProj R X d p) = homogeneousProj R X d p := by
  refine MonoidAlgebra.coeff_inj.mp ?_; ext w; simp only [coeff_homogeneousProj]; split_ifs <;> rfl

/-- Orthogonality of distinct homogeneous projections on `FreeNonUnitalNonAssocAlgebra R X`. -/
theorem homogeneousProj_orthog {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    homogeneousProj R X d₁ (homogeneousProj R X d₂ p) = 0 := by
  refine MonoidAlgebra.coeff_inj.mp ?_; ext w
  simp only [coeff_homogeneousProj, MonoidAlgebra.coeff_zero]
  split_ifs with h1 h2; · exact absurd (h1.symm.trans h2) hne
  all_goals rfl

/-- Convolution compatibility of `homogeneousProj`: the degree-`d` part of `p * q` is the sum over
`i ∈ Finset.range (d + 1)` of `proj i p * proj (d - i) q`. -/
theorem homogeneousProj_mul (d : ℕ) (p q : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    homogeneousProj R X d (p * q) =
      ∑ i ∈ Finset.range (d + 1), homogeneousProj R X i p * homogeneousProj R X (d - i) q := by
  refine MonoidAlgebra.induction_linear p (by simp)
    (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [add_mul, map_add, hp₁, hp₂, ← Finset.sum_add_distrib])
    fun u c ↦ ?_
  refine MonoidAlgebra.induction_linear q (by simp)
    (fun q₁ q₂ hq₁ hq₂ ↦ by simp only [mul_add, map_add, hq₁, hq₂, ← Finset.sum_add_distrib])
    fun v e ↦ ?_
  rw [MonoidAlgebra.single_mul_single, homogeneousProj_single]
  split_ifs with hdeg
  · have hu_le : u.degree < d + 1 := by rw [← hdeg, FreeMagma.degree_mul]; omega
    rw [Finset.sum_eq_single u.degree]
    · have hv_eq : v.degree = d - u.degree := by rw [← hdeg, FreeMagma.degree_mul]; omega
      rw [homogeneousProj_single_of_eq rfl, homogeneousProj_single_of_eq hv_eq,
        MonoidAlgebra.single_mul_single]
    · intro i _ hne; rw [homogeneousProj_single_of_ne hne.symm, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hu_le) hnot
  · symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases hui : u.degree = i
    · subst hui
      have hvi : v.degree ≠ d - u.degree := fun hv ↦ hdeg <| by
        rw [FreeMagma.degree_mul, hv,
          Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [homogeneousProj_single_of_ne hvi, mul_zero]
    · rw [homogeneousProj_single_of_ne hui, zero_mul]

/-- Finite homogeneous sum decomposition in `FreeNonUnitalNonAssocAlgebra R X`: every `p` equals
`∑ d ∈ Finset.range (p.degree + 1), homogeneousProj R X d p`. -/
theorem sum_homogeneousProj_eq (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    (∑ d ∈ Finset.range (p.degree + 1), homogeneousProj R X d p) = p := by
  refine MonoidAlgebra.coeff_inj.mp ?_; ext w
  rw [MonoidAlgebra.coeff_sum]
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → FreeMagma X →₀ R),
      (∑ i ∈ s, g i) w = ∑ i ∈ s, g i w := fun s g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, add_apply, Finset.sum_cons, ih]
  rw [hsum]
  by_cases hw : p.coeff w = 0
  · simp [coeff_homogeneousProj, hw]
  · have hw_le : w.degree < p.degree + 1 :=
      Nat.lt_succ_of_le
        (Finset.le_sup (f := FreeMagma.degree)
          (_root_.FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hw))
    rw [Finset.sum_eq_single w.degree]
    · simp [coeff_homogeneousProj]
    · intro d _ hne; rw [coeff_homogeneousProj]; split_ifs with h; · exact absurd h hne.symm
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr hw_le) hnot

/-- `homogeneousProj R X d` leaves `anticommIdeal R X` invariant: every homogeneous component of an
element of `anticommIdeal R X` lies in `anticommIdeal R X`. -/
theorem homogeneousProj_mem_anticommIdeal (d : ℕ) {p : _root_.FreeNonUnitalNonAssocAlgebra R X}
    (hp : p ∈ anticommIdeal R X) :
    homogeneousProj R X d p ∈ anticommIdeal R X := by
  let S : Set (_root_.FreeNonUnitalNonAssocAlgebra R X) :=
    {MonoidAlgebra.single w (1 : R) * MonoidAlgebra.single w 1 | w : FreeMagma X} ∪
      {MonoidAlgebra.single u (1 : R) * MonoidAlgebra.single v 1 +
        MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1 | (u : FreeMagma X) (v : FreeMagma X)}
  rw [anticommIdeal_eq_span_homogeneous] at hp
  have hspan : ∀ q ∈ NonAssocIdeal.span R S,
      ∀ k : ℕ, homogeneousProj R X k q ∈ anticommIdeal R X := by
    intro q hq
    refine NonAssocIdeal.span_induction (s := S)
      (p := fun q _ ↦ ∀ k : ℕ, homogeneousProj R X k q ∈ anticommIdeal R X)
      ?_ (fun _ ↦ by simp) (fun _ _ _ _ hx hy k ↦ by rw [map_add]; exact add_mem (hx k) (hy k))
      (fun r _ _ hx k ↦ by rw [map_smul]; exact SMulMemClass.smul_mem r (hx k))
      (fun a _ _ hx k ↦ ?_) (fun _ b _ hx k ↦ ?_) hq
    · rintro _ (⟨w, rfl⟩ | ⟨u, v, rfl⟩) k
      · rw [MonoidAlgebra.single_mul_single, one_mul, homogeneousProj_single]
        split_ifs
        · rw [← one_mul (1 : R), ← MonoidAlgebra.single_mul_single]
          exact NonAssocIdeal.subset_span ⟨MonoidAlgebra.single w 1, rfl⟩
        · exact zero_mem _
      · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, map_add,
          homogeneousProj_single, homogeneousProj_single,
          show (v * u).degree = (u * v).degree by
            rw [FreeMagma.degree_mul, FreeMagma.degree_mul, add_comm]]
        split_ifs
        · rw [← one_mul (1 : R), ← MonoidAlgebra.single_mul_single,
            ← MonoidAlgebra.single_mul_single, anticommIdeal_eq_span_homogeneous]
          exact NonAssocIdeal.subset_span (Or.inr ⟨u, v, rfl⟩)
        · rw [add_zero]; exact zero_mem _
    · rw [homogeneousProj_mul]
      exact sum_mem fun i _ ↦ (anticommIdeal R X).mul_mem_left _ (hx (k - i))
    · rw [homogeneousProj_mul]
      exact sum_mem fun i _ ↦ (anticommIdeal R X).mul_mem_right _ (hx i)
  exact hspan p hp d

end AnticommAndGrading
end FreeNonUnitalNonAssocAlgebra

/-- The **free anticommutative algebra** `FreeAnticommAlgebra R X` on generators `X` over a
commutative ring `R`, realized as the quotient of `FreeNonUnitalNonAssocAlgebra R X` by the
two-sided ideal `FreeNonUnitalNonAssocAlgebra.anticommIdeal R X` generated by all squares `f * f`.
-/
abbrev FreeAnticommAlgebra (R X : Type*) [CommRing R] : Type _ :=
  _root_.FreeNonUnitalNonAssocAlgebra R X ⧸ FreeNonUnitalNonAssocAlgebra.anticommIdeal R X

namespace FreeAnticommAlgebra

section UniversalAndWords
variable (R : Type*) [CommRing R] {X : Type*}

/-- Canonical quotient homomorphism from `FreeNonUnitalNonAssocAlgebra R X` onto
`FreeAnticommAlgebra R X`. -/
@[expose] noncomputable def mk :
    _root_.FreeNonUnitalNonAssocAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X :=
  NonAssocIdeal.Quotient.mk (FreeNonUnitalNonAssocAlgebra.anticommIdeal R X)

theorem mk_def :
    (mk R : _root_.FreeNonUnitalNonAssocAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X) =
      NonAssocIdeal.Quotient.mk (FreeNonUnitalNonAssocAlgebra.anticommIdeal R X) := rfl

/-- `FreeAnticommAlgebra.mk R` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R (X := X)) :=
  NonAssocIdeal.Quotient.mk_surjective _

/-- Canonical generator embedding `X → FreeAnticommAlgebra R X`. -/
@[expose] noncomputable def of (x : X) : FreeAnticommAlgebra R X :=
  mk R (_root_.FreeNonUnitalNonAssocAlgebra.of R x)

theorem of_def (x : X) : of R x = mk R (_root_.FreeNonUnitalNonAssocAlgebra.of R x) := rfl

/-- Evaluation of a formal non-associative word `w : FreeMagma X` in `FreeAnticommAlgebra R X`. -/
@[expose] noncomputable def word (w : FreeMagma X) : FreeAnticommAlgebra R X :=
  mk R (MonoidAlgebra.single w 1)

theorem word_def (w : FreeMagma X) : word R w = mk R (MonoidAlgebra.single w 1) := rfl

@[simp, grind =] theorem word_of (x : X) : word R (FreeMagma.of x) = of R x := rfl

@[simp, grind =] theorem word_mul (u v : FreeMagma X) :
    word R (u * v) = word R u * word R v := by
  rw [word_def, word_def, word_def, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

variable (X) in
/-- Multiplication on `FreeAnticommAlgebra R X` is anticommutative (`a * a = 0`). -/
theorem isAnticommutativeMul :
    _root_.NonAssocAlg.IsAnticommutativeMul (FreeAnticommAlgebra R X) := by
  intro a; obtain ⟨f, rfl⟩ := mk_surjective R a
  change mk R f * mk R f = 0
  rw [← map_mul, mk_def, NonAssocIdeal.Quotient.mk_eq_zero_iff]
  exact NonAssocIdeal.subset_span ⟨f, rfl⟩

@[simp, grind =]
theorem mul_self (a : FreeAnticommAlgebra R X) : a * a = 0 := isAnticommutativeMul R X a

theorem mul_add_swap (a b : FreeAnticommAlgebra R X) : a * b + b * a = 0 :=
  (isAnticommutativeMul R X).mul_add_swap a b

theorem mul_swap (a b : FreeAnticommAlgebra R X) : a * b = -(b * a) :=
  (isAnticommutativeMul R X).mul_swap a b

section Lift
variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Universal equivalence lifting any map `X → A` into an anticommutative `R`-algebra `A` to a
unique non-unital `R`-algebra homomorphism `FreeAnticommAlgebra R X →ₙₐ[R] A`. -/
@[expose] noncomputable def lift (hA : _root_.NonAssocAlg.IsAnticommutativeMul A) :
    (X → A) ≃ (FreeAnticommAlgebra R X →ₙₐ[R] A) where
  toFun f :=
    NonAssocIdeal.Quotient.lift (FreeNonUnitalNonAssocAlgebra.anticommIdeal R X)
      (_root_.FreeNonUnitalNonAssocAlgebra.lift R f)
      (by
        intro p hp; rw [← NonAssocIdeal.mem_ker]; revert p hp
        change FreeNonUnitalNonAssocAlgebra.anticommIdeal R X ≤
          NonAssocIdeal.ker (_root_.FreeNonUnitalNonAssocAlgebra.lift R f)
        rw [FreeNonUnitalNonAssocAlgebra.anticommIdeal_def, NonAssocIdeal.span_le]
        rintro _ ⟨g, rfl⟩
        change _root_.FreeNonUnitalNonAssocAlgebra.lift R f (g * g) = 0
        rw [map_mul]; exact hA _)
  invFun F := F ∘ of R
  left_inv f := funext fun x ↦ _root_.FreeNonUnitalNonAssocAlgebra.lift_of_apply R f x
  right_inv F := by
    apply NonAssocIdeal.Quotient.nonUnitalAlgHom_ext; intro p
    have hcomp : _root_.FreeNonUnitalNonAssocAlgebra.lift R (F ∘ of R) = F.comp (mk R) :=
      _root_.FreeNonUnitalNonAssocAlgebra.hom_ext R fun x ↦
        _root_.FreeNonUnitalNonAssocAlgebra.lift_of_apply R _ x
    exact DFunLike.congr_fun hcomp p

@[simp, grind =]
theorem lift_mk_apply (hA : _root_.NonAssocAlg.IsAnticommutativeMul A) (f : X → A)
    (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    lift R hA f (mk R p) = _root_.FreeNonUnitalNonAssocAlgebra.lift R f p := rfl

@[simp, grind =]
theorem lift_of_apply (hA : _root_.NonAssocAlg.IsAnticommutativeMul A) (f : X → A) (x : X) :
    lift R hA f (of R x) = f x := _root_.FreeNonUnitalNonAssocAlgebra.lift_of_apply R f x

@[simp, grind =]
theorem lift_word_apply (hA : _root_.NonAssocAlg.IsAnticommutativeMul A) (f : X → A)
    (w : FreeMagma X) :
    lift R hA f (word R w) = FreeMagma.lift f w := by
  induction w with
  | ih1 _ => simp
  | ih2 _ _ ihu ihv => rw [word_mul, map_mul, ihu, ihv, map_mul]

@[simp, grind =]
theorem lift_symm_apply (hA : _root_.NonAssocAlg.IsAnticommutativeMul A)
    (F : FreeAnticommAlgebra R X →ₙₐ[R] A) : (lift R hA).symm F = F ∘ of R := rfl

variable {R} in
/-- Two non-unital `R`-algebra homomorphisms out of `FreeAnticommAlgebra R X` are equal when they
agree on generators `of R x`. -/
@[ext 1100]
theorem hom_ext {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {F₁ F₂ : FreeAnticommAlgebra R X →ₙₐ[R] B}
    (h : ∀ x : X, F₁ (of R x) = F₂ (of R x)) : F₁ = F₂ := by
  apply NonAssocIdeal.Quotient.nonUnitalAlgHom_ext; intro p
  change F₁ (mk R p) = F₂ (mk R p)
  have hword : ∀ w : FreeMagma X, F₁ (word R w) = F₂ (word R w) := by
    intro w; induction w with
    | ih1 x => exact h x
    | ih2 _ _ ihu ihv => rw [word_mul, map_mul, map_mul, ihu, ihv]
  refine @MonoidAlgebra.induction_linear R (FreeMagma X) _
    (fun q ↦ F₁ (mk R q) = F₂ (mk R q)) p (by rw [map_zero, map_zero, map_zero])
    (fun _ _ hq₁ hq₂ ↦ by rw [map_add, map_add, map_add, hq₁, hq₂]) fun w c ↦ ?_
  have hsc : mk R (MonoidAlgebra.single w c) = c • word R w := by
    rw [word_def, ← map_smul]; congr 1; simp
  rw [hsc, map_smul, map_smul, hword w]

end Lift

variable (X) in
/-- `FreeAnticommAlgebra R X` is generated as a non-unital `R`-algebra by `Set.range (of R)`. -/
theorem adjoin_of_eq_top :
    NonUnitalAlgebra.adjoin R (Set.range (of R : X → FreeAnticommAlgebra R X)) = ⊤ := by
  have hword : ∀ w : FreeMagma X,
      word R w ∈ NonUnitalAlgebra.adjoin R (Set.range (of R : X → FreeAnticommAlgebra R X)) := by
    intro w; induction w with
    | ih1 x => rw [word_of]; exact NonUnitalAlgebra.subset_adjoin R ⟨x, rfl⟩
    | ih2 _ _ ihu ihv => rw [word_mul]; exact mul_mem ihu ihv
  rw [eq_top_iff]; intro a _; obtain ⟨p, rfl⟩ := mk_surjective R a
  refine @MonoidAlgebra.induction_linear R (FreeMagma X) _
    (fun q ↦ mk R q ∈ NonUnitalAlgebra.adjoin R (Set.range (of R))) p
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ hq₁ hq₂ ↦ by rw [map_add]; exact add_mem hq₁ hq₂) fun w c ↦ ?_
  have hsc : mk R (MonoidAlgebra.single w c) = c • word R w := by
    rw [word_def, ← map_smul]; congr 1; simp
  rw [hsc]; exact SMulMemClass.smul_mem c (hword w)

variable (X) in
/-- `FreeAnticommAlgebra R X` is spanned as an `R`-module by `Set.range (word R)`. -/
theorem span_word_eq_top :
    Submodule.span R (Set.range (word R : FreeMagma X → FreeAnticommAlgebra R X)) = ⊤ := by
  rw [eq_top_iff]; intro a _; obtain ⟨p, rfl⟩ := mk_surjective R a
  refine @MonoidAlgebra.induction_linear R (FreeMagma X) _
    (fun q ↦ mk R q ∈ Submodule.span R (Set.range (word R))) p
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ hq₁ hq₂ ↦ by rw [map_add]; exact add_mem hq₁ hq₂) fun w c ↦ ?_
  have hsc : mk R (MonoidAlgebra.single w c) = c • word R w := by
    rw [word_def, ← map_smul]; congr 1; simp
  rw [hsc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨w, rfl⟩)

end UniversalAndWords

section Grading
variable (R X : Type*) [CommRing R]

/-- Homogeneous degree-`d` `R`-linear projection on `FreeAnticommAlgebra R X`, descended from
`FreeNonUnitalNonAssocAlgebra.homogeneousProj R X d` via `homogeneousProj_mem_anticommIdeal`. -/
@[expose] noncomputable def homogeneousProj (d : ℕ) :
    FreeAnticommAlgebra R X →ₗ[R] FreeAnticommAlgebra R X :=
  (FreeNonUnitalNonAssocAlgebra.anticommIdeal R X).toSubmodule.mapQ
    (FreeNonUnitalNonAssocAlgebra.anticommIdeal R X).toSubmodule
    (FreeNonUnitalNonAssocAlgebra.homogeneousProj R X d)
    fun _ hp ↦ FreeNonUnitalNonAssocAlgebra.homogeneousProj_mem_anticommIdeal d hp

/-- Homogeneous degree-`d` submodule of `FreeAnticommAlgebra R X`, defined as the range of
`homogeneousProj R X d`. -/
@[expose] noncomputable def homogeneousSubmodule (d : ℕ) : Submodule R (FreeAnticommAlgebra R X) :=
  LinearMap.range (homogeneousProj R X d)

theorem homogeneousSubmodule_def (d : ℕ) :
    homogeneousSubmodule R X d = LinearMap.range (homogeneousProj R X d) := rfl

@[simp, grind =]
theorem homogeneousProj_mk (d : ℕ) (p : _root_.FreeNonUnitalNonAssocAlgebra R X) :
    homogeneousProj R X d (mk R p) =
      mk R (FreeNonUnitalNonAssocAlgebra.homogeneousProj R X d p) := rfl

/-- Degree-`0` homogeneous projection vanishes on `FreeAnticommAlgebra R X`. -/
@[simp, grind =] theorem homogeneousProj_zero : homogeneousProj R X 0 = 0 := by
  ext a; obtain ⟨p, rfl⟩ := mk_surjective R a
  change homogeneousProj R X 0 (mk R p) = 0
  rw [homogeneousProj_mk, FreeNonUnitalNonAssocAlgebra.homogeneousProj_zero_deg,
    LinearMap.zero_apply, map_zero]

@[simp, grind =] theorem homogeneousSubmodule_zero : homogeneousSubmodule R X 0 = ⊥ := by
  rw [homogeneousSubmodule_def, homogeneousProj_zero, LinearMap.range_zero]

variable {R X}

/-- Idempotence of `homogeneousProj R X d` on `FreeAnticommAlgebra R X`. -/
@[simp, grind =]
theorem homogeneousProj_idem (d : ℕ) (a : FreeAnticommAlgebra R X) :
    homogeneousProj R X d (homogeneousProj R X d a) = homogeneousProj R X d a := by
  obtain ⟨p, rfl⟩ := mk_surjective R a
  rw [homogeneousProj_mk, homogeneousProj_mk, FreeNonUnitalNonAssocAlgebra.homogeneousProj_idem]

/-- Orthogonality of distinct homogeneous projections on `FreeAnticommAlgebra R X`. -/
theorem homogeneousProj_orthog {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) (a : FreeAnticommAlgebra R X) :
    homogeneousProj R X d₁ (homogeneousProj R X d₂ a) = 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective R a
  rw [homogeneousProj_mk, homogeneousProj_mk,
    FreeNonUnitalNonAssocAlgebra.homogeneousProj_orthog hne, map_zero]

/-- An element belongs to `homogeneousSubmodule R X d` iff it is fixed by `homogeneousProj R X d`.
-/
@[simp, grind =]
theorem mem_homogeneousSubmodule_iff {d : ℕ} {a : FreeAnticommAlgebra R X} :
    a ∈ homogeneousSubmodule R X d ↔ homogeneousProj R X d a = a :=
  ⟨by rintro ⟨b, rfl⟩; exact homogeneousProj_idem d b, fun h ↦ ⟨a, h⟩⟩

/-- The degree-`d` projection of any element lies in `homogeneousSubmodule R X d`. -/
theorem homogeneousProj_mem_homogeneousSubmodule (d : ℕ) (a : FreeAnticommAlgebra R X) :
    homogeneousProj R X d a ∈ homogeneousSubmodule R X d := ⟨a, rfl⟩

/-- Generators `of R x` are homogeneous of degree `1`. -/
@[simp, grind =]
theorem homogeneousProj_of_self (x : X) : homogeneousProj R X 1 (of R x) = of R x := by
  rw [of_def, homogeneousProj_mk]
  change mk R (FreeNonUnitalNonAssocAlgebra.homogeneousProj R X 1
    (MonoidAlgebra.single (FreeMagma.of x) 1)) = of R x
  rw [FreeNonUnitalNonAssocAlgebra.homogeneousProj_single_of_eq (FreeMagma.degree_of x)]; rfl

/-- Degree-`d` projection of `of R x` vanishes for `d ≠ 1`. -/
theorem homogeneousProj_of_ne {d : ℕ} (hd : d ≠ 1) (x : X) :
    homogeneousProj R X d (of R x) = 0 := by
  rw [of_def, homogeneousProj_mk]
  change mk R (FreeNonUnitalNonAssocAlgebra.homogeneousProj R X d
    (MonoidAlgebra.single (FreeMagma.of x) 1)) = 0
  rw [FreeNonUnitalNonAssocAlgebra.homogeneousProj_single_of_ne
    (by rw [FreeMagma.degree_of]; exact hd.symm), map_zero]

/-- Every word `word R w` is fixed by `homogeneousProj R X w.degree`. -/
@[simp, grind =]
theorem homogeneousProj_word_self (w : FreeMagma X) :
    homogeneousProj R X w.degree (word R w) = word R w := by
  rw [word_def, homogeneousProj_mk,
    FreeNonUnitalNonAssocAlgebra.homogeneousProj_single_of_eq rfl]

/-- Degree-`d` projection of `word R w` vanishes for `d ≠ w.degree`. -/
theorem homogeneousProj_word_ne {d : ℕ} {w : FreeMagma X} (hd : d ≠ w.degree) :
    homogeneousProj R X d (word R w) = 0 := by
  rw [word_def, homogeneousProj_mk,
    FreeNonUnitalNonAssocAlgebra.homogeneousProj_single_of_ne hd.symm, map_zero]

/-- Convolution formula for `homogeneousProj` on `FreeAnticommAlgebra R X`. -/
theorem homogeneousProj_mul (d : ℕ) (a b : FreeAnticommAlgebra R X) :
    homogeneousProj R X d (a * b) =
      ∑ i ∈ Finset.range (d + 1), homogeneousProj R X i a * homogeneousProj R X (d - i) b := by
  obtain ⟨p, rfl⟩ := mk_surjective R a; obtain ⟨q, rfl⟩ := mk_surjective R b
  rw [← map_mul, homogeneousProj_mk, FreeNonUnitalNonAssocAlgebra.homogeneousProj_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, homogeneousProj_mk, homogeneousProj_mk]

/-- Multiplication maps `homogeneousSubmodule R X i` and `homogeneousSubmodule R X j` into
`homogeneousSubmodule R X (i + j)`. -/
theorem mul_mem_homogeneousSubmodule {i j : ℕ} {x y : FreeAnticommAlgebra R X}
    (hx : x ∈ homogeneousSubmodule R X i) (hy : y ∈ homogeneousSubmodule R X j) :
    x * y ∈ homogeneousSubmodule R X (i + j) := by
  rw [mem_homogeneousSubmodule_iff] at hx hy ⊢
  rw [homogeneousProj_mul (i + j) x y, Finset.sum_eq_single i]
  · rw [Nat.add_sub_cancel_left, hx, hy]
  · intro _ _ hki; rw [← hx, homogeneousProj_orthog hki, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Finite sum decomposition in `FreeAnticommAlgebra R X`: every element is a finite sum of its
homogeneous projections. -/
theorem exists_sum_homogeneousProj (a : FreeAnticommAlgebra R X) :
    ∃ N : ℕ, a = ∑ d ∈ Finset.range N, homogeneousProj R X d a := by
  obtain ⟨p, rfl⟩ := mk_surjective R a; refine ⟨p.degree + 1, ?_⟩
  conv_lhs => rw [← FreeNonUnitalNonAssocAlgebra.sum_homogeneousProj_eq p]
  rw [map_sum]; exact Finset.sum_congr rfl fun d _ ↦ (homogeneousProj_mk R X d p).symm

/-- Every word `word R w` belongs to `powIdeal R (FreeAnticommAlgebra R X) w.degree`. -/
theorem word_mem_powIdeal (w : FreeMagma X) :
    word R w ∈ NonAssocAlg.powIdeal R (FreeAnticommAlgebra R X) w.degree := by
  induction w with
  | ih1 _ => simp
  | ih2 u v ihu ihv =>
      rw [word_mul, FreeMagma.degree_mul]
      exact NonAssocAlg.mul_mem_powIdeal u.degree_pos v.degree_pos ihu ihv

/-- Every homogeneous element of degree `d ≥ 1` in `FreeAnticommAlgebra R X` lies in
`powIdeal R (FreeAnticommAlgebra R X) d`. -/
theorem homogeneousProj_mem_powIdeal {d : ℕ} (hd : 1 ≤ d) (a : FreeAnticommAlgebra R X) :
    homogeneousProj R X d a ∈ NonAssocAlg.powIdeal R (FreeAnticommAlgebra R X) d := by
  obtain ⟨p, rfl⟩ := mk_surjective R a; rw [homogeneousProj_mk]
  refine @MonoidAlgebra.induction_linear R (FreeMagma X) _
    (fun q ↦ mk R (FreeNonUnitalNonAssocAlgebra.homogeneousProj R X d q) ∈
      NonAssocAlg.powIdeal R (FreeAnticommAlgebra R X) d) p (by simp)
    (fun _ _ hq₁ hq₂ ↦ by rw [map_add, map_add]; exact add_mem hq₁ hq₂) fun w c ↦ ?_
  rw [FreeNonUnitalNonAssocAlgebra.homogeneousProj_single]
  split_ifs with hdeg
  · subst hdeg
    have hsc : mk R (MonoidAlgebra.single w c) = c • word R w := by
      rw [word_def, ← map_smul]; congr 1; simp
    rw [hsc]; exact SMulMemClass.smul_mem c (word_mem_powIdeal w)
  · rw [map_zero]; exact zero_mem _

/-- **Exact power-ideal characterization on `FreeAnticommAlgebra R X`**: for `1 ≤ m`, an element
`a` belongs to `powIdeal R (FreeAnticommAlgebra R X) m` if and only if
`homogeneousProj R X d a = 0` for all `d < m`. -/
theorem mem_powIdeal_iff_homogeneousProj_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (a : FreeAnticommAlgebra R X) :
    a ∈ NonAssocAlg.powIdeal R (FreeAnticommAlgebra R X) m ↔
      ∀ d < m, homogeneousProj R X d a = 0 :=
  NonAssocAlg.mem_powIdeal_iff_of_gradedProj (homogeneousProj R X) (homogeneousProj_zero R X)
    homogeneousProj_mul exists_sum_homogeneousProj homogeneousProj_mem_powIdeal hm a

end Grading

end FreeAnticommAlgebra

end PaperLib

end
