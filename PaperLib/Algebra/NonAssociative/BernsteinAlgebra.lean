/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Module.Submodule.Ker

import Mathlib.Tactic.Ring

/-!
# Bernstein Algebras, Normal Bernstein Algebras, 4-Algebras, and Baric Morphisms

This module develops the foundations of Bernstein algebras, normal Bernstein algebras, commutative
4-algebras, bar-ideals, and baric algebra morphisms, isomorphisms, and automorphisms over a field
$K$, building on `PaperLib.Algebra.NonAssociative.BaricAlgebra` and `NonUnitalAlgEquiv`. All
results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `NonAssocRing.IsFourAlgebra`: compatibility alias for `FourAlgebra.IsFourAlgebra` on
  commutative non-associative rings (`(x^2)^2 = 0` for all $x$).
* `NonAssocRing.IsBernsteinWeight`: predicate asserting that a nonzero weight homomorphism
  $\omega : A \toₙₐ[K] K$ satisfies $(a^2)^2 = \omega(a)^2 a^2$ for all $a \in A$.
* `NonAssocRing.IsNormalBernsteinWeight`: predicate asserting that a nonzero weight homomorphism
  $\omega : A \toₙₐ[K] K$ satisfies $a^2 b = \omega(a) (ab)$ for all $a, b \in A$.
* `NonAssocRing.baricKer`: the bar-ideal $\ker(\omega)$ as a `NonUnitalSubalgebra K A`, equipped
  with its commutative non-associative ring instance.
* `NonAssocRing.BaricHom`, `NonAssocRing.BaricEquiv`, `NonAssocRing.BaricAut`: bundled
  weight-preserving morphisms, isomorphisms, and the automorphism group of a baric algebra.

## Main results

* `NonAssocRing.IsBernsteinWeight.exists_weight_one`,
  `NonAssocRing.IsBernsteinWeight.exists_idempotent_weight_one`: existence of weight-$1$ elements
  and weight-$1$ idempotents in every Bernstein algebra.
* `NonAssocRing.IsNormalBernsteinWeight.isBernsteinWeight`: every normal Bernstein algebra is a
  Bernstein algebra with the same weight homomorphism.
* `NonAssocRing.IsBernsteinWeight.eq_of_isBernsteinWeight`: uniqueness of the Bernstein weight
  homomorphism over an arbitrary field $K$ (including characteristic $2$).
* `NonAssocRing.IsBernsteinWeight.baricKer_isFourAlgebra`: the bar-ideal of a Bernstein algebra is
  a commutative 4-algebra.
* `NonAssocRing.IsBernsteinWeight.baricEquivOfNonUnitalAlgEquiv`: every non-unital algebra
  isomorphism between Bernstein algebras automatically preserves weights.
* `NonAssocRing.isNormalBernsteinWeight_id`, `NonAssocRing.isBernsteinWeight_id`: non-vacuity
  witnesses on the ground field $K$.

## References

* Yu. I. Lyubich, *Two-level Bernstein populations*, Math. USSR Sb. **24** (1974), 593–615.
* P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
  Soc. (2) **9** (1975), 613–623, `doi:10.1112/jlms/s2-9.4.613`.
* Yu. I. Lyubich, *Algebraic methods in evolutionary genetics*, Biom. J. **20** (1978), 511–529.
* A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer-Verlag,
  Berlin, 1980, Lemma 9.3 and Theorem 9.16, `doi:10.1007/978-3-642-51038-0`.
* Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics 22,
  Springer-Verlag, Berlin, 1992, `doi:10.1007/978-3-642-76211-6`.
* H. Guzzo Jr. and A. Behn, *Solvability of a commutative algebra which satisfies $(x^2)^2 = 0$*,
  Comm. Algebra **42** (2014), 417–422.
* G. Militaru, *On the structure and classification of Bernstein algebras*, arXiv:2203.13627
  (2022) (source licensed under CC BY 4.0).

## Tags

Bernstein algebra, normal Bernstein algebra, baric algebra, 4-algebra, non-associative algebra
-/

public section

open scoped NonUnitalAlgEquiv

namespace NonAssocRing

/-! ### Commutative 4-algebras -/

/-- A commutative non-associative ring `A` is a *4-algebra* if `(x * x) * (x * x) = 0` for
every `x : A`. Compatibility alias for `FourAlgebra.IsFourAlgebra`. -/
abbrev IsFourAlgebra (A : Type*) [NonUnitalNonAssocCommRing A] : Prop :=
  FourAlgebra.IsFourAlgebra A

/-- Characterization of a 4-algebra by the fourth-power vanishing identity. -/
theorem isFourAlgebra_iff (A : Type*) [NonUnitalNonAssocCommRing A] :
    IsFourAlgebra A ↔ ∀ x : A, (x * x) * (x * x) = 0 :=
  ⟨fun h ↦ h.sq_sq_zero, fun h ↦ ⟨mul_comm, h⟩⟩

/-- Every element of a 4-algebra satisfies `(x * x) * (x * x) = 0`. -/
theorem IsFourAlgebra.sq_sq {A : Type*} [NonUnitalNonAssocCommRing A]
    (h : IsFourAlgebra A) (x : A) : (x * x) * (x * x) = 0 :=
  h.sq_sq_zero x

/-! ### Bernstein algebras and normal Bernstein algebras -/

section Bernstein

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]

/-- A homomorphism `ω : A →ₙₐ[K] K` makes the commutative non-associative `K`-algebra `A` a
*Bernstein algebra* if `ω ≠ 0` and `(a * a) * (a * a) = (ω a ^ 2) • (a * a)` for all `a : A`. -/
def IsBernsteinWeight (ω : A →ₙₐ[K] K) : Prop :=
  ω ≠ 0 ∧ ∀ a : A, (a * a) * (a * a) = (ω a ^ 2) • (a * a)

/-- Characterization of a Bernstein weight homomorphism. -/
theorem isBernsteinWeight_iff (ω : A →ₙₐ[K] K) :
    IsBernsteinWeight ω ↔ ω ≠ 0 ∧ ∀ a : A, (a * a) * (a * a) = (ω a ^ 2) • (a * a) :=
  Iff.rfl

/-- A Bernstein weight homomorphism is nonzero. -/
theorem IsBernsteinWeight.ne_zero {ω : A →ₙₐ[K] K} (hω : IsBernsteinWeight ω) : ω ≠ 0 :=
  hω.1

/-- The defining Bernstein identity `(a * a) * (a * a) = (ω a ^ 2) • (a * a)`. -/
theorem IsBernsteinWeight.sq_sq {ω : A →ₙₐ[K] K} (hω : IsBernsteinWeight ω) (a : A) :
    (a * a) * (a * a) = (ω a ^ 2) • (a * a) :=
  hω.2 a

/-- Every Bernstein algebra is baric. -/
theorem IsBernsteinWeight.isBaric {ω : A →ₙₐ[K] K} (hω : IsBernsteinWeight ω) :
    IsBaric K A :=
  (isBaric_iff K A).mpr ⟨ω, hω.ne_zero⟩

/-- Every Bernstein algebra contains an element of weight `1`. -/
theorem IsBernsteinWeight.exists_weight_one {ω : A →ₙₐ[K] K} (hω : IsBernsteinWeight ω) :
    ∃ x : A, ω x = 1 := by
  have hex : ∃ a : A, ω a ≠ 0 := by
    by_contra h
    push Not at h
    exact hω.ne_zero (DFunLike.ext _ _ h)
  obtain ⟨a, ha⟩ := hex
  refine ⟨(ω a)⁻¹ • a, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha]

/-- Every Bernstein algebra admits a nonzero idempotent of weight `1`. -/
theorem IsBernsteinWeight.exists_idempotent_weight_one {ω : A →ₙₐ[K] K}
    (hω : IsBernsteinWeight ω) : ∃ e : A, e * e = e ∧ ω e = 1 := by
  obtain ⟨x, hx⟩ := hω.exists_weight_one
  refine ⟨x * x, ?_, ?_⟩
  · rw [hω.sq_sq x, hx, one_pow, one_smul]
  · rw [map_mul, hx, mul_one]

/-- A homomorphism `ω : A →ₙₐ[K] K` makes the commutative non-associative `K`-algebra `A` a
*normal Bernstein algebra* if `ω ≠ 0` and `(a * a) * b = ω a • (a * b)` for all `a, b : A`. -/
def IsNormalBernsteinWeight (ω : A →ₙₐ[K] K) : Prop :=
  ω ≠ 0 ∧ ∀ a b : A, (a * a) * b = ω a • (a * b)

/-- Characterization of a normal Bernstein weight homomorphism. -/
theorem isNormalBernsteinWeight_iff (ω : A →ₙₐ[K] K) :
    IsNormalBernsteinWeight ω ↔ ω ≠ 0 ∧ ∀ a b : A, (a * a) * b = ω a • (a * b) :=
  Iff.rfl

/-- A normal Bernstein weight homomorphism is nonzero. -/
theorem IsNormalBernsteinWeight.ne_zero {ω : A →ₙₐ[K] K} (hω : IsNormalBernsteinWeight ω) :
    ω ≠ 0 :=
  hω.1

/-- The defining normal Bernstein identity `(a * a) * b = ω a • (a * b)`. -/
theorem IsNormalBernsteinWeight.sq_mul {ω : A →ₙₐ[K] K} (hω : IsNormalBernsteinWeight ω)
    (a b : A) : (a * a) * b = ω a • (a * b) :=
  hω.2 a b

/-- Every normal Bernstein algebra is a Bernstein algebra with the same weight homomorphism. -/
theorem IsNormalBernsteinWeight.isBernsteinWeight {ω : A →ₙₐ[K] K}
    (hω : IsNormalBernsteinWeight ω) : IsBernsteinWeight ω := by
  refine ⟨hω.ne_zero, fun a ↦ ?_⟩
  calc
    (a * a) * (a * a) = ω a • (a * (a * a)) := hω.sq_mul a (a * a)
    _ = ω a • ((a * a) * a) := by rw [mul_comm a (a * a)]
    _ = ω a • (ω a • (a * a)) := by rw [hω.sq_mul a a]
    _ = (ω a * ω a) • (a * a) := smul_smul (ω a) (ω a) (a * a)
    _ = (ω a ^ 2) • (a * a) := by rw [sq]

private lemma sq_sq_weight_eq {ω₁ ω₂ : A →ₙₐ[K] K}
    (h₁ : IsBernsteinWeight ω₁) (a : A) :
    ω₂ a ^ 2 * ω₂ a ^ 2 = ω₁ a ^ 2 * ω₂ a ^ 2 := by
  have h := congrArg ω₂ (h₁.sq_sq a)
  simp only [map_mul, map_smul, smul_eq_mul] at h
  simpa only [sq] using h

private lemma sq_weight_eq_of_isBernsteinWeight {ω₁ ω₂ : A →ₙₐ[K] K}
    (h₁ : IsBernsteinWeight ω₁) (h₂ : IsBernsteinWeight ω₂) (a : A) :
    ω₁ a ^ 2 = ω₂ a ^ 2 := by
  have e₁ : ω₂ a ^ 2 * ω₂ a ^ 2 = ω₁ a ^ 2 * ω₂ a ^ 2 := sq_sq_weight_eq h₁ a
  have e₂ : ω₁ a ^ 2 * ω₁ a ^ 2 = ω₂ a ^ 2 * ω₁ a ^ 2 := sq_sq_weight_eq h₂ a
  have hdiff : (ω₁ a ^ 2 - ω₂ a ^ 2) ^ 2 = 0 := by
    calc
      (ω₁ a ^ 2 - ω₂ a ^ 2) ^ 2
          = ω₁ a ^ 2 * ω₁ a ^ 2 - 2 * (ω₁ a ^ 2 * ω₂ a ^ 2) + ω₂ a ^ 2 * ω₂ a ^ 2 := by ring
      _ = ω₂ a ^ 2 * ω₁ a ^ 2 - 2 * (ω₁ a ^ 2 * ω₂ a ^ 2) + ω₁ a ^ 2 * ω₂ a ^ 2 := by
          rw [e₁, e₂]
      _ = 0 := by ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)

/-- Uniqueness of the weight homomorphism of a Bernstein algebra over any field `K`. -/
theorem IsBernsteinWeight.eq_of_isBernsteinWeight {ω₁ ω₂ : A →ₙₐ[K] K}
    (h₁ : IsBernsteinWeight ω₁) (h₂ : IsBernsteinWeight ω₂) : ω₁ = ω₂ := by
  -- Step 1: Equalize squared weights at every element.
  have hsq : ∀ a : A, ω₁ a ^ 2 = ω₂ a ^ 2 := sq_weight_eq_of_isBernsteinWeight h₁ h₂
  -- Step 2: In characteristic 2, squared equality directly forces weight equality.
  by_cases h2 : (2 : K) = 0
  · ext a
    have hdiff : (ω₁ a - ω₂ a) ^ 2 = 0 := by
      calc
        (ω₁ a - ω₂ a) ^ 2 = ω₁ a ^ 2 - 2 * (ω₁ a * ω₂ a) + ω₂ a ^ 2 := by ring
        _ = ω₁ a ^ 2 - 0 * (ω₁ a * ω₂ a) + ω₁ a ^ 2 := by rw [h2, hsq a]
        _ = 2 * ω₁ a ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  -- Step 3: In characteristic ≠ 2, any discrepancy forces `ω₁ = -ω₂`, contradicting weight 1.
  · have hpm : ∀ a : A, ω₁ a = ω₂ a ∨ ω₁ a = -ω₂ a :=
      fun a ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (hsq a)
    ext a
    by_contra hne
    have ha_neg : ω₁ a = -ω₂ a := (hpm a).resolve_left hne
    have ha_nz : ω₁ a ≠ 0 := by
      intro h0
      have h20 : ω₂ a = 0 := by
        rw [h0] at ha_neg
        exact neg_eq_zero.mp ha_neg.symm
      exact hne (h0.trans h20.symm)
    have hall_neg : ∀ b : A, ω₁ b = -ω₂ b := by
      intro b
      by_contra hb
      have hb_eq : ω₁ b = ω₂ b := (hpm b).resolve_right hb
      have hb_nz : ω₁ b ≠ 0 := by
        intro h0
        apply hb
        rw [h0, hb_eq.symm.trans h0, neg_zero]
      have hab := hsq (a + b)
      rw [map_add, map_add] at hab
      have h4 : (2 : K) * (2 : K) * ω₁ a * ω₁ b = 0 := by
        have h2a : ω₂ a = -ω₁ a := by rw [ha_neg, neg_neg]
        rw [h2a, ← hb_eq] at hab
        calc
          (2 : K) * (2 : K) * ω₁ a * ω₁ b
              = (ω₁ a + ω₁ b) ^ 2 - (-ω₁ a + ω₁ b) ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hab
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) ha_nz) hb_nz h4
    obtain ⟨x, hx⟩ := h₁.exists_weight_one
    have hx2 : ω₂ x = -1 := by
      have hxneg := hall_neg x
      rw [hx] at hxneg
      exact neg_eq_iff_eq_neg.mp hxneg.symm
    have h1eq : (1 : K) = -1 := by
      calc
        (1 : K) = ω₁ x * ω₁ x := by rw [hx, mul_one]
        _ = ω₁ (x * x) := (map_mul ω₁ x x).symm
        _ = -ω₂ (x * x) := hall_neg (x * x)
        _ = -(ω₂ x * ω₂ x) := by rw [map_mul]
        _ = -((-1 : K) * (-1 : K)) := by rw [hx2]
        _ = -1 := by ring
    apply h2
    calc
      (2 : K) = 1 + 1 := by ring
      _ = 1 + (-1) := by conv_rhs => rw [← h1eq]
      _ = 0 := add_neg_cancel 1

end Bernstein

/-! ### The bar-ideal of a baric algebra -/

section BaricKer

variable {K A : Type*} [Field K]

/-- The bar-ideal (kernel of a weight homomorphism `ω : A →ₙₐ[K] K`), realized as a
`NonUnitalSubalgebra K A`. -/
def baricKer [NonUnitalNonAssocRing A] [Module K A] (ω : A →ₙₐ[K] K) :
    NonUnitalSubalgebra K A where
  carrier := {x : A | ω x = 0}
  mul_mem' {a b} ha _ := by
    change ω (a * b) = 0
    rw [map_mul, ha, zero_mul]
  add_mem' {a b} ha hb := by
    change ω (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero ω
  smul_mem' c {a} ha := by
    change ω (c • a) = 0
    rw [map_smul, ha, smul_zero]

/-- Membership in the bar-ideal `baricKer ω` is equivalent to vanishing under `ω`. -/
@[simp, grind =]
theorem mem_baricKer [NonUnitalNonAssocRing A] [Module K A] {ω : A →ₙₐ[K] K} {x : A} :
    x ∈ baricKer ω ↔ ω x = 0 :=
  Iff.rfl

/-- Underlying set of the bar-ideal `baricKer ω`. -/
theorem coe_baricKer [NonUnitalNonAssocRing A] [Module K A] (ω : A →ₙₐ[K] K) :
    (baricKer ω : Set A) = {x : A | ω x = 0} := by
  ext x
  exact mem_baricKer

/-- The bar-ideal `baricKer ω` is closed under right multiplication by arbitrary elements of `A`. -/
theorem baricKer_mul_mem_left [NonUnitalNonAssocRing A] [Module K A] {ω : A →ₙₐ[K] K}
    {x y : A} (hx : x ∈ baricKer ω) : x * y ∈ baricKer ω := by
  rw [mem_baricKer, map_mul, mem_baricKer.mp hx, zero_mul]

/-- The bar-ideal `baricKer ω` is closed under left multiplication by arbitrary elements of `A`. -/
theorem baricKer_mul_mem_right [NonUnitalNonAssocRing A] [Module K A] {ω : A →ₙₐ[K] K}
    {x y : A} (hy : y ∈ baricKer ω) : x * y ∈ baricKer ω := by
  rw [mem_baricKer, map_mul, mem_baricKer.mp hy, mul_zero]

/-- As a `K`-submodule, `baricKer ω` coincides with `LinearMap.ker (ω : A →ₗ[K] K)`. -/
theorem baricKer_toSubmodule [NonUnitalNonAssocRing A] [Module K A] (ω : A →ₙₐ[K] K) :
    (baricKer ω).toSubmodule = LinearMap.ker (ω : A →ₗ[K] K) := by
  ext x
  exact mem_baricKer

/-- The bar-ideal of a commutative non-associative algebra inherits a `NonUnitalNonAssocCommRing`
structure. -/
instance baricKer.instNonUnitalNonAssocCommRing [NonUnitalNonAssocCommRing A] [Module K A]
    (ω : A →ₙₐ[K] K) : NonUnitalNonAssocCommRing (baricKer ω) where
  __ := (baricKer ω).toNonUnitalNonAssocRing
  mul_comm x y := Subtype.ext (mul_comm (x : A) (y : A))

/-- The bar-ideal of a Bernstein algebra is a commutative 4-algebra. -/
theorem IsBernsteinWeight.baricKer_isFourAlgebra [NonUnitalNonAssocCommRing A] [Module K A]
    {ω : A →ₙₐ[K] K} (hω : IsBernsteinWeight ω) : IsFourAlgebra (baricKer ω) where
  mul_comm x y := mul_comm x y
  sq_sq_zero x := by
    apply Subtype.ext
    change ((x : A) * (x : A)) * ((x : A) * (x : A)) = 0
    rw [hω.sq_sq (x : A), mem_baricKer.mp x.property, sq, zero_mul, zero_smul]

end BaricKer

/-! ### Baric algebra morphisms, isomorphisms, and automorphisms -/

section BaricHom

/-- A morphism of baric `K`-algebras from `(A, ωA)` to `(B, ωB)` is a non-unital `K`-algebra
homomorphism preserving the weight homomorphism. -/
structure BaricHom {K A B : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (ωA : A →ₙₐ[K] K) (ωB : B →ₙₐ[K] K)
    extends A →ₙₐ[K] B where
  /-- A baric algebra morphism preserves the weight homomorphism. -/
  map_weight' : ∀ a : A, ωB (toFun a) = ωA a

/-- Reinterpret a baric algebra morphism as a `NonUnitalAlgHom`. -/
add_decl_doc BaricHom.toNonUnitalAlgHom

namespace BaricHom

variable {K A B C : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]
  [NonUnitalNonAssocRing C] [Module K C]
  {ωA : A →ₙₐ[K] K} {ωB : B →ₙₐ[K] K} {ωC : C →ₙₐ[K] K}

/-- `BaricHom` inherits `FunLike`. -/
instance instFunLike : FunLike (BaricHom ωA ωB) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `BaricHom` satisfies `NonUnitalAlgHomClass`. -/
instance instNonUnitalAlgHomClass : NonUnitalAlgHomClass (BaricHom ωA ωB) K A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  map_mul f := f.map_mul'
  map_smulₛₗ f := f.map_smul'

/-- Two baric algebra morphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : BaricHom ωA ωB} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toNonUnitalAlgHom` agrees with coercing `f`. -/
@[simp, grind =]
theorem coe_toNonUnitalAlgHom (f : BaricHom ωA ωB) : ⇑f.toNonUnitalAlgHom = f :=
  rfl

/-- A baric algebra morphism preserves weights. -/
@[simp, grind =]
theorem map_weight (f : BaricHom ωA ωB) (a : A) : ωB (f a) = ωA a :=
  f.map_weight' a

/-- A baric algebra morphism preserves addition. -/
protected theorem map_add (f : BaricHom ωA ωB) (x y : A) : f (x + y) = f x + f y :=
  _root_.map_add f x y

/-- A baric algebra morphism preserves multiplication. -/
protected theorem map_mul (f : BaricHom ωA ωB) (x y : A) : f (x * y) = f x * f y :=
  _root_.map_mul f x y

/-- A baric algebra morphism preserves scalar multiplication. -/
protected theorem map_smul (f : BaricHom ωA ωB) (c : K) (x : A) : f (c • x) = c • f x :=
  _root_.map_smul f c x

/-- A baric algebra morphism maps zero to zero. -/
protected theorem map_zero (f : BaricHom ωA ωB) : f 0 = 0 :=
  _root_.map_zero f

/-- A baric algebra morphism sends the bar-ideal of `(A, ωA)` into the bar-ideal of `(B, ωB)`. -/
theorem map_mem_baricKer (f : BaricHom ωA ωB) {a : A} (ha : a ∈ baricKer ωA) :
    f a ∈ baricKer ωB := by
  rw [mem_baricKer, f.map_weight, mem_baricKer.mp ha]

/-- The identity morphism on a baric algebra `(A, ωA)`. -/
protected def id (ωA : A →ₙₐ[K] K) : BaricHom ωA ωA where
  toNonUnitalAlgHom := NonUnitalAlgHom.id K A
  map_weight' _ := rfl

/-- Evaluating the identity baric morphism at `a` returns `a`. -/
@[simp, grind =]
theorem id_apply (ωA : A →ₙₐ[K] K) (a : A) : BaricHom.id ωA a = a := by
  rfl

/-- Composition of baric algebra morphisms. -/
def comp (g : BaricHom ωB ωC) (f : BaricHom ωA ωB) : BaricHom ωA ωC where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_weight' a := by
    change ωC (g (f a)) = ωA a
    rw [g.map_weight, f.map_weight]

/-- Pointwise evaluation of a composite of baric algebra morphisms. -/
@[simp, grind =]
theorem comp_apply (g : BaricHom ωB ωC) (f : BaricHom ωA ωB) (a : A) :
    g.comp f a = g (f a) := by
  rfl

/-- Left identity law for composition of baric algebra morphisms. -/
@[simp, grind =]
theorem id_comp (f : BaricHom ωA ωB) : (BaricHom.id ωB).comp f = f := by
  ext a
  simp

/-- Right identity law for composition of baric algebra morphisms. -/
@[simp, grind =]
theorem comp_id (f : BaricHom ωA ωB) : f.comp (BaricHom.id ωA) = f := by
  ext a
  simp

/-- Associativity of composition of baric algebra morphisms. -/
theorem comp_assoc {D : Type*} [NonUnitalNonAssocRing D] [Module K D] {ωD : D →ₙₐ[K] K}
    (h : BaricHom ωC ωD) (g : BaricHom ωB ωC) (f : BaricHom ωA ωB) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext a
  simp

end BaricHom

end BaricHom

section BaricEquiv

/-- An isomorphism of baric `K`-algebras from `(A, ωA)` to `(B, ωB)` is a non-unital `K`-algebra
equivalence preserving the weight homomorphism. -/
structure BaricEquiv {K A B : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (ωA : A →ₙₐ[K] K) (ωB : B →ₙₐ[K] K)
    extends A ≃ₙₐ[K] B where
  /-- A baric algebra isomorphism preserves the weight homomorphism. -/
  map_weight' : ∀ a : A, ωB (toFun a) = ωA a

/-- Reinterpret a baric algebra isomorphism as a `NonUnitalAlgEquiv`. -/
add_decl_doc BaricEquiv.toNonUnitalAlgEquiv

namespace BaricEquiv

variable {K A B C : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]
  [NonUnitalNonAssocRing C] [Module K C]
  {ωA : A →ₙₐ[K] K} {ωB : B →ₙₐ[K] K} {ωC : C →ₙₐ[K] K}

/-- `BaricEquiv` inherits `EquivLike` (and hence `FunLike`). -/
instance instEquivLike : EquivLike (BaricEquiv ωA ωB) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ h₂ := by
    rcases f with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩, _⟩
    rcases g with ⟨⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩, _⟩
    congr

/-- `BaricEquiv` satisfies `NonUnitalAlgEquivClass`. -/
instance instNonUnitalAlgEquivClass : AlgEquivClass (BaricEquiv ωA ωB) K A B where
  map_mul f := f.map_mul'
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Two baric algebra isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : BaricEquiv ωA ωB} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercing `e.toNonUnitalAlgEquiv` agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toNonUnitalAlgEquiv (e : BaricEquiv ωA ωB) : ⇑e.toNonUnitalAlgEquiv = e :=
  rfl

/-- A baric algebra isomorphism preserves weights. -/
@[simp, grind =]
theorem map_weight (e : BaricEquiv ωA ωB) (a : A) : ωB (e a) = ωA a :=
  e.map_weight' a

/-- A baric algebra isomorphism preserves addition. -/
protected theorem map_add (e : BaricEquiv ωA ωB) (x y : A) : e (x + y) = e x + e y :=
  _root_.map_add e x y

/-- A baric algebra isomorphism preserves multiplication. -/
protected theorem map_mul (e : BaricEquiv ωA ωB) (x y : A) : e (x * y) = e x * e y :=
  _root_.map_mul e x y

/-- A baric algebra isomorphism preserves scalar multiplication. -/
protected theorem map_smul (e : BaricEquiv ωA ωB) (c : K) (x : A) : e (c • x) = c • e x :=
  _root_.map_smul e c x

/-- A baric algebra isomorphism maps zero to zero. -/
protected theorem map_zero (e : BaricEquiv ωA ωB) : e 0 = 0 :=
  _root_.map_zero e

/-- The identity baric algebra isomorphism on `(A, ωA)`. -/
@[refl]
protected def refl (ωA : A →ₙₐ[K] K) : BaricEquiv ωA ωA where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl K A
  map_weight' _ := rfl

/-- `BaricEquiv ωA ωA` is inhabited by `BaricEquiv.refl ωA`. -/
instance instInhabited : Inhabited (BaricEquiv ωA ωA) :=
  ⟨BaricEquiv.refl ωA⟩

/-- Evaluating the identity baric isomorphism at `a` returns `a`. -/
@[simp, grind =]
theorem refl_apply (ωA : A →ₙₐ[K] K) (a : A) : BaricEquiv.refl ωA a = a := by
  rfl

/-- The inverse of a baric algebra isomorphism. -/
@[symm]
def symm (e : BaricEquiv ωA ωB) : BaricEquiv ωB ωA where
  toNonUnitalAlgEquiv := e.toNonUnitalAlgEquiv.symm
  map_weight' b := by
    change ωA (e.toNonUnitalAlgEquiv.symm b) = ωB b
    rw [← e.map_weight (e.toNonUnitalAlgEquiv.symm b),
      ← coe_toNonUnitalAlgEquiv, NonUnitalAlgEquiv.apply_symm_apply]

/-- Composition (in diagrammatic order) of baric algebra isomorphisms. -/
@[trans]
def trans (e₁ : BaricEquiv ωA ωB) (e₂ : BaricEquiv ωB ωC) : BaricEquiv ωA ωC where
  toNonUnitalAlgEquiv := e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv
  map_weight' a := by
    change ωC (e₂ (e₁ a)) = ωA a
    rw [e₂.map_weight, e₁.map_weight]

/-- Forget invertibility to obtain a `BaricHom` from a `BaricEquiv`. -/
def toBaricHom (e : BaricEquiv ωA ωB) : BaricHom ωA ωB where
  toNonUnitalAlgHom := e.toNonUnitalAlgEquiv.toNonUnitalAlgHom
  map_weight' := e.map_weight'

/-- Definitional unfolding of `BaricEquiv.toBaricHom`. -/
theorem toBaricHom_def (e : BaricEquiv ωA ωB) :
    e.toBaricHom =
      { toNonUnitalAlgHom := e.toNonUnitalAlgEquiv.toNonUnitalAlgHom
        map_weight' := e.map_weight' } := by
  rfl

/-- Pointwise evaluation of `e.toBaricHom` agrees with `e`. -/
@[simp, grind =]
theorem toBaricHom_apply (e : BaricEquiv ωA ωB) (a : A) : e.toBaricHom a = e a := by
  rfl

/-- Applying `e.symm` after `e` returns `a`. -/
@[simp, grind =]
theorem symm_apply_apply (e : BaricEquiv ωA ωB) (a : A) : e.symm (e a) = a :=
  e.toNonUnitalAlgEquiv.symm_apply_apply a

/-- Applying `e` after `e.symm` returns `b`. -/
@[simp, grind =]
theorem apply_symm_apply (e : BaricEquiv ωA ωB) (b : B) : e (e.symm b) = b :=
  e.toNonUnitalAlgEquiv.apply_symm_apply b

/-- Evaluating `e₁.trans e₂` at `a` gives `e₂ (e₁ a)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : BaricEquiv ωA ωB) (e₂ : BaricEquiv ωB ωC) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := by
  rfl

/-- Taking the inverse twice recovers `e`. -/
@[simp, grind =]
theorem symm_symm (e : BaricEquiv ωA ωB) : e.symm.symm = e := by
  ext a
  rfl

/-- The inverse of `BaricEquiv.refl ωA` is itself. -/
@[simp, grind =]
theorem refl_symm (ωA : A →ₙₐ[K] K) : (BaricEquiv.refl ωA).symm = BaricEquiv.refl ωA := by
  ext a
  rfl

end BaricEquiv

/-- The automorphism group of a baric algebra `(A, ωA)`. -/
abbrev BaricAut {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (ωA : A →ₙₐ[K] K) :=
  BaricEquiv ωA ωA

/-- The baric automorphisms of `(A, ωA)` form a group under function composition. -/
instance instGroupBaricAut {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (ωA : A →ₙₐ[K] K) : Group (BaricAut ωA) where
  one := BaricEquiv.refl ωA
  mul g f := f.trans g
  inv f := f.symm
  mul_assoc a b c := BaricEquiv.ext fun x ↦ by
    change (c.trans (b.trans a)) x = ((c.trans b).trans a) x
    simp
  one_mul f := BaricEquiv.ext fun x ↦ by
    change (f.trans (BaricEquiv.refl ωA)) x = f x
    simp
  mul_one f := BaricEquiv.ext fun x ↦ by
    change ((BaricEquiv.refl ωA).trans f) x = f x
    simp
  inv_mul_cancel f := BaricEquiv.ext fun x ↦ by
    change (f.trans f.symm) x = (BaricEquiv.refl ωA) x
    simp

namespace BaricAut

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] {ωA : A →ₙₐ[K] K}

/-- The identity element of `BaricAut ωA` is `BaricEquiv.refl ωA`. -/
theorem one_def : (1 : BaricAut ωA) = BaricEquiv.refl ωA :=
  rfl

/-- Multiplication in `BaricAut ωA` is reverse diagrammatic composition. -/
theorem mul_def (g f : BaricAut ωA) : g * f = f.trans g :=
  rfl

/-- Inversion in `BaricAut ωA` is `BaricEquiv.symm`. -/
theorem inv_def (f : BaricAut ωA) : f⁻¹ = f.symm :=
  rfl

/-- Evaluating the identity automorphism at `a` returns `a`. -/
@[simp, grind =]
theorem one_apply (a : A) : (1 : BaricAut ωA) a = a := by
  rw [one_def, BaricEquiv.refl_apply]

/-- Evaluating a product of baric automorphisms at `a` gives `(g * f) a = g (f a)`. -/
@[simp, grind =]
theorem mul_apply (g f : BaricAut ωA) (a : A) : (g * f) a = g (f a) := by
  rw [mul_def, BaricEquiv.trans_apply]

/-- Evaluating the inverse of a baric automorphism at `a` gives `f.symm a`. -/
@[simp, grind =]
theorem inv_apply (f : BaricAut ωA) (a : A) : f⁻¹ a = f.symm a := by
  rw [inv_def]

end BaricAut

/-- Any non-unital algebra isomorphism between Bernstein algebras automatically preserves their
unique Bernstein weight homomorphisms, yielding a `BaricEquiv`. -/
def IsBernsteinWeight.baricEquivOfNonUnitalAlgEquiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A]
    [NonUnitalNonAssocCommRing B] [Module K B]
    {ωA : A →ₙₐ[K] K} {ωB : B →ₙₐ[K] K}
    (hA : IsBernsteinWeight ωA) (hB : IsBernsteinWeight ωB) (e : A ≃ₙₐ[K] B) :
    BaricEquiv ωA ωB where
  toNonUnitalAlgEquiv := e
  map_weight' a := by
    have hcomp : IsBernsteinWeight (ωB.comp e.toNonUnitalAlgHom) := by
      refine ⟨?_, fun x ↦ ?_⟩
      · intro h0
        apply hB.ne_zero
        ext b
        have hb := DFunLike.congr_fun h0 (e.symm b)
        simpa only [NonUnitalAlgHom.comp_apply, NonUnitalAlgEquiv.toNonUnitalAlgHom_apply,
          NonUnitalAlgEquiv.apply_symm_apply, NonUnitalAlgHom.zero_apply] using hb
      · apply e.injective
        change e ((x * x) * (x * x)) = e (((ωB (e x)) ^ 2) • (x * x))
        simp only [map_mul, map_smul, hB.sq_sq]
    have heq : ωB.comp e.toNonUnitalAlgHom = ωA := hcomp.eq_of_isBernsteinWeight hA
    exact DFunLike.congr_fun heq a

/-- Pointwise evaluation of `IsBernsteinWeight.baricEquivOfNonUnitalAlgEquiv` agrees with `e`. -/
@[simp, grind =]
theorem IsBernsteinWeight.baricEquivOfNonUnitalAlgEquiv_apply {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A]
    [NonUnitalNonAssocCommRing B] [Module K B]
    {ωA : A →ₙₐ[K] K} {ωB : B →ₙₐ[K] K}
    (hA : IsBernsteinWeight ωA) (hB : IsBernsteinWeight ωB) (e : A ≃ₙₐ[K] B) (a : A) :
    hA.baricEquivOfNonUnitalAlgEquiv hB e a = e a := by
  rfl

end BaricEquiv

/-! ### Non-vacuity witnesses on the ground field -/

section GroundField

/-- The ground field `K`, equipped with the identity weight homomorphism, is a normal Bernstein
algebra. -/
theorem isNormalBernsteinWeight_id (K : Type*) [Field K] :
    IsNormalBernsteinWeight (NonUnitalAlgHom.id K K) := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · intro h0
    have h1 := DFunLike.congr_fun h0 (1 : K)
    exact one_ne_zero h1
  · simp [mul_assoc]

/-- The ground field `K`, equipped with the identity weight homomorphism, is a Bernstein
algebra. -/
theorem isBernsteinWeight_id (K : Type*) [Field K] :
    IsBernsteinWeight (NonUnitalAlgHom.id K K) :=
  (isNormalBernsteinWeight_id K).isBernsteinWeight

end GroundField

end NonAssocRing
