module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

/-!
# Multiplicative Retracts, Costa–Samuel Descent, and Converse Gauss Equivalences

A homomorphism $f : M \to N$ of multiplicative monoids (or monoids with zero, semirings, or
algebras) is a *retract inclusion* when there exists a homomorphism $g : N \to M$ satisfying
$g(f(x)) = x$ for every $x \in M$ (`Function.LeftInverse g f`). Every augmented $R$-algebra
$\pi : A \to_R R$ canonically retracts $\mathrm{algebraMap}\;R\;A$ via `π.commutes`.

Following Samuel and Costa, divisibility-theoretic properties descend cleanly along retracts even
though neither irreducibility nor primality ascends along the section. This module develops retract
reflection and descent across monoids with zero, semirings, and augmented algebras, proves
unconditional converse Gauss equivalences for univariate and multivariate polynomial rings together
with augmentation descent for monoid algebras, and constructs explicit polynomial and
quadratic-order separation witnesses.

## Main declarations

- **Retract divisibility reflection**: `PaperLib.Function.LeftInverse.map_eq_zero_iff`,
  `PaperLib.Function.LeftInverse.nontrivial_iff`, `PaperLib.Function.LeftInverse.isUnit_iff`,
  `PaperLib.Function.LeftInverse.dvd_iff`, `PaperLib.Function.LeftInverse.associated_iff`,
  `PaperLib.Function.LeftInverse.dvdNotUnit`, `PaperLib.Function.LeftInverse.dvdNotUnit_of_map`,
  `PaperLib.Function.LeftInverse.dvdNotUnit_iff`,
  `PaperLib.Function.LeftInverse.isRelPrime_of_map`,
  `PaperLib.Function.LeftInverse.squarefree_of_map`,
  `PaperLib.Function.LeftInverse.irreducible_of_map`, `PaperLib.Function.LeftInverse.prime_of_map`,
  plus `PaperLib.RingHom.*_of_retract` and `PaperLib.AlgHom` bridges
  (`PaperLib.AlgHom.leftInverse_algebraMap`, `PaperLib.AlgHom.algebraMap_eq_zero_iff`,
  `PaperLib.AlgHom.nontrivial_iff_of_retract`, `PaperLib.AlgHom.dvdNotUnit_algebraMap_iff`).
- **Costa–Samuel retract descent**: `PaperLib.Function.LeftInverse.noZeroDivisors`,
  `PaperLib.Function.LeftInverse.isCancelMulZero`, `PaperLib.Function.LeftInverse.wfDvdMonoid`,
  `PaperLib.Function.LeftInverse.isPrimal`, `PaperLib.Function.LeftInverse.decompositionMonoid`,
  `PaperLib.Function.LeftInverse.dvd_and_dvd_iff_dvd_map`,
  `PaperLib.Function.LeftInverse.gcdMonoid`, `PaperLib.Function.LeftInverse.isGCDMonoid`,
  `PaperLib.Function.LeftInverse.uniqueFactorizationMonoid`,
  `PaperLib.Function.LeftInverse.isDomain`, `PaperLib.RingHom.*_of_retract`, and
  `PaperLib.AlgHom.*_of_retract`.
- **Converse Gauss & monoid-algebra descent**: `PaperLib.Polynomial.wfDvdMonoid_iff`,
  `PaperLib.Polynomial.uniqueFactorizationMonoid_iff`,
  `PaperLib.MvPolynomial.constantCoeffAlgHom`,
  `PaperLib.MvPolynomial.uniqueFactorizationMonoid_iff`,
  `PaperLib.MonoidAlgebra.augmentationAlgHom`, `PaperLib.AddMonoidAlgebra.augmentationAlgHom`, and
  retract descent for `NoZeroDivisors`, `IsCancelMulZero`, `WfDvdMonoid`, `DecompositionMonoid`,
  `IsGCDMonoid`, and `UniqueFactorizationMonoid`.
- **Sharpness & separation witnesses**: `PaperLib.Polynomial.retractSectionPoly`,
  `PaperLib.Polynomial.retractProjPoly`,
  `PaperLib.Polynomial.not_irreducible_retractSectionPoly_X_add_one`,
  `PaperLib.Polynomial.not_prime_retractSectionPoly_X_add_one`,
  `PaperLib.Polynomial.uniqueFactorizationMonoid_int`,
  `PaperLib.Polynomial.wfDvdMonoid_quadraticAlgebra_sqrtNegFive`,
  `PaperLib.Polynomial.not_decompositionMonoid_quadraticAlgebra_sqrtNegFive`,
  `PaperLib.Polynomial.not_isGCDMonoid_quadraticAlgebra_sqrtNegFive`, and
  `PaperLib.Polynomial.not_uniqueFactorizationMonoid_quadraticAlgebra_sqrtNegFive`.

## References

* Magdalena Jankowska, Lukasz Matysiak, *A polynomial composites and monoid domains as algebraic
  structures and their applications*, arXiv:2105.15145 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/-! ### 1. Monoid, monoid-with-zero, ring, and algebra retracts: divisibility reflection -/

namespace Function.LeftInverse

section MonoidHom
variable {M N : Type*} [Monoid M] [Monoid N] {f : M →* N} {g : N →* M}

/-- Along a monoid retract $g \circ f = \mathrm{id}_M$, $f(x)$ is a unit iff $x$ is a unit. -/
theorem isUnit_iff (h : Function.LeftInverse g f) {x : M} : IsUnit (f x) ↔ IsUnit x :=
  isUnit_map_of_leftInverse g h

/-- Along a monoid retract $g \circ f = \mathrm{id}_M$, $f(x) \mid f(y) \iff x \mid y$. -/
theorem dvd_iff (h : Function.LeftInverse g f) {x y : M} : f x ∣ f y ↔ x ∣ y :=
  ⟨fun hdvd ↦ by simpa only [h x, h y] using map_dvd g hdvd, map_dvd f⟩

/-- Along a monoid retract $g \circ f = \mathrm{id}_M$, `Associated` reflects and pushes forward. -/
theorem associated_iff (h : Function.LeftInverse g f) {x y : M} :
    Associated (f x) (f y) ↔ Associated x y :=
  ⟨fun hassoc ↦ by simpa only [h x, h y] using hassoc.map g, Associated.map f⟩

/-- Along a monoid retract $g \circ f = \mathrm{id}_M$, `Squarefree` reflects from $f(x)$ to $x$. -/
theorem squarefree_of_map (h : Function.LeftInverse g f) {x : M} (hsq : Squarefree (f x)) :
    Squarefree x :=
  fun d hd ↦ (isUnit_iff h).mp <| hsq (f d) <| by rw [← map_mul]; exact map_dvd f hd

/-- Along a monoid retract $g \circ f = \mathrm{id}_M$, `Irreducible` reflects from $f(x)$. -/
theorem irreducible_of_map (h : Function.LeftInverse g f) {x : M} (hirr : Irreducible (f x)) :
    Irreducible x := by
  have : IsLocalHom f := isLocalHom_of_leftInverse g h
  exact hirr.of_map

end MonoidHom

section CommMonoidHom
variable {M N : Type*} [CommMonoid M] [CommMonoid N] {f : M →* N} {g : N →* M}

/-- Along a commutative monoid retract $g \circ f = \mathrm{id}_M$, `IsRelPrime` reflects. -/
theorem isRelPrime_of_map (h : Function.LeftInverse g f) {x y : M}
    (hrel : IsRelPrime (f x) (f y)) : IsRelPrime x y :=
  fun _ hdx hdy ↦ (isUnit_map_of_leftInverse g h).mp (hrel (map_dvd f hdx) (map_dvd f hdy))

end CommMonoidHom

section MonoidWithZeroHom
variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] {f : M →*₀ N} {g : N →*₀ M}

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, $f(x) = 0 \iff x = 0$. -/
theorem map_eq_zero_iff (h : Function.LeftInverse g f) {x : M} : f x = 0 ↔ x = 0 := by
  rw [← map_zero f, h.injective.eq_iff]

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, $N$ is nontrivial ($1_N \ne 0_N$)
if and only if $M$ is nontrivial ($1_M \ne 0_M$). -/
theorem nontrivial_iff (h : Function.LeftInverse g f) : Nontrivial N ↔ Nontrivial M :=
  ⟨fun hN ↦ ⟨⟨1, 0, fun h10 ↦ one_ne_zero (by rw [← map_one f, h10, map_zero])⟩⟩,
    fun hM ↦ h.injective.nontrivial⟩

end MonoidWithZeroHom

section MonoidWithZeroHomDivisibility
variable {M N : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N] {f : M →*₀ N} {g : N →*₀ M}

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, $f(x)$ is a unit iff $x$ is. -/
theorem isUnit_iff₀ (h : Function.LeftInverse g f) {x : M} : IsUnit (f x) ↔ IsUnit x :=
  isUnit_map_of_leftInverse g h

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, $f(x) \mid f(y) \iff x \mid y$. -/
theorem dvd_iff₀ (h : Function.LeftInverse g f) {x y : M} : f x ∣ f y ↔ x ∣ y :=
  ⟨fun hdvd ↦ by simpa only [h x, h y] using map_dvd g hdvd, map_dvd f⟩

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, `Associated` reflects. -/
theorem associated_iff₀ (h : Function.LeftInverse g f) {x y : M} :
    Associated (f x) (f y) ↔ Associated x y :=
  ⟨fun hassoc ↦ by simpa only [h x, h y] using hassoc.map g, Associated.map f⟩

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, strict nonunit divisibility
`DvdNotUnit x y` pushes forward to `DvdNotUnit (f x) (f y)`. -/
theorem dvdNotUnit (h : Function.LeftInverse g f) {x y : M} (hd : DvdNotUnit x y) :
    DvdNotUnit (f x) (f y) := by
  obtain ⟨hx0, c, hcu, rfl⟩ := hd
  exact ⟨mt (map_eq_zero_iff h).mp hx0, f c, mt (isUnit_iff₀ h).mp hcu, map_mul f x c⟩

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$ into a cancellative target $N$,
`DvdNotUnit (f x) (f y)` reflects to `DvdNotUnit x y`. -/
theorem dvdNotUnit_of_map [IsCancelMulZero N] (h : Function.LeftInverse g f) {x y : M}
    (hd : DvdNotUnit (f x) (f y)) : DvdNotUnit x y := by
  obtain ⟨hfx0, w, hwu, hfy⟩ := hd
  have hy : y = x * g w := by simpa only [h x, h y, map_mul] using congrArg g hfy
  have hw : f (g w) = w := mul_left_cancel₀ hfx0 (by rw [← map_mul, ← hy, hfy])
  exact ⟨mt (map_eq_zero_iff h).mpr hfx0, g w, fun hu ↦ hwu (hw ▸ hu.map f), hy⟩

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$ into a cancellative target $N$,
`DvdNotUnit (f x) (f y) ↔ DvdNotUnit x y`. -/
theorem dvdNotUnit_iff [IsCancelMulZero N] (h : Function.LeftInverse g f) {x y : M} :
    DvdNotUnit (f x) (f y) ↔ DvdNotUnit x y :=
  ⟨dvdNotUnit_of_map h, dvdNotUnit h⟩

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, `IsRelPrime` reflects. -/
theorem isRelPrime_of_map₀ (h : Function.LeftInverse g f) {x y : M}
    (hrel : IsRelPrime (f x) (f y)) : IsRelPrime x y :=
  fun _ hdx hdy ↦ (isUnit_iff₀ h).mp (hrel (map_dvd f hdx) (map_dvd f hdy))

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, `Squarefree` reflects. -/
theorem squarefree_of_map₀ (h : Function.LeftInverse g f) {x : M} (hsq : Squarefree (f x)) :
    Squarefree x :=
  fun d hd ↦ (isUnit_iff₀ h).mp <| hsq (f d) <| by rw [← map_mul]; exact map_dvd f hd

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, `Irreducible` reflects. -/
theorem irreducible_of_map₀ (h : Function.LeftInverse g f) {x : M} (hirr : Irreducible (f x)) :
    Irreducible x := by
  have : IsLocalHom f := isLocalHom_of_leftInverse g h
  exact hirr.of_map

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, `Prime` reflects. -/
theorem prime_of_map (h : Function.LeftInverse g f) {x : M} (hp : Prime (f x)) : Prime x :=
  comap_prime f g h hp

end MonoidWithZeroHomDivisibility

/-! ### 2. Costa–Samuel retract descent theorem -/

section MonoidWithZeroCancelDescent
variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] {f : M →*₀ N} {g : N →*₀ M}

/-- `NoZeroDivisors` descends from $N$ to any monoid-with-zero retract $M$. -/
theorem noZeroDivisors [NoZeroDivisors N] (h : Function.LeftInverse g f) : NoZeroDivisors M where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hfab : f a * f b = 0 := by rw [← map_mul, hab, map_zero]
    exact (eq_zero_or_eq_zero_of_mul_eq_zero hfab).imp
      (map_eq_zero_iff h).mp (map_eq_zero_iff h).mp

/-- `IsCancelMulZero` descends from $N$ to any monoid-with-zero retract $M$. -/
theorem isCancelMulZero [IsCancelMulZero N] (h : Function.LeftInverse g f) : IsCancelMulZero M :=
  h.injective.isCancelMulZero f (map_zero f) (map_mul f)

end MonoidWithZeroCancelDescent

section MonoidWithZeroDescent
variable {M N : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N] {f : M →*₀ N} {g : N →*₀ M}

/-- `WfDvdMonoid` descends from $N$ to any commutative monoid-with-zero retract $M$. -/
theorem wfDvdMonoid [WfDvdMonoid N] (h : Function.LeftInverse g f) : WfDvdMonoid M :=
  RelHomClass.wellFounded (⟨f, fun {_ _} ↦ dvdNotUnit h⟩ : DvdNotUnit →r DvdNotUnit)
    wellFounded_dvdNotUnit

/-- Primality in Cohn's sense (`IsPrimal`) reflects along any monoid-with-zero retract. -/
theorem isPrimal (h : Function.LeftInverse g f) {a : M} (ha : IsPrimal (f a)) : IsPrimal a := by
  intro b c hbc
  obtain ⟨u, v, huv, hvc, hfa⟩ := ha (by rw [← map_mul f b c]; exact map_dvd f hbc)
  exact ⟨g u, g v, by simpa only [h b] using map_dvd g huv,
    by simpa only [h c] using map_dvd g hvc,
    by simpa only [h a, map_mul] using congrArg g hfa⟩

/-- `DecompositionMonoid` descends from $N$ to any commutative monoid-with-zero retract $M$. -/
theorem decompositionMonoid [DecompositionMonoid N] (h : Function.LeftInverse g f) :
    DecompositionMonoid M where
  primal a := isPrimal h (DecompositionMonoid.primal (f a))

/-- Along a monoid-with-zero retract $g \circ f = \mathrm{id}_M$, if $d \in N$ is a greatest common
divisor of $f(a)$ and $f(b)$ in $N$, then $g(d)$ is a greatest common divisor of $a$ and $b$. -/
theorem dvd_and_dvd_iff_dvd_map (h : Function.LeftInverse g f) {a b : M} {d : N}
    (hd : ∀ w : N, w ∣ f a ∧ w ∣ f b ↔ w ∣ d) (e : M) :
    e ∣ a ∧ e ∣ b ↔ e ∣ g d :=
  ⟨fun ⟨hea, heb⟩ ↦
      by simpa only [h e] using map_dvd g ((hd (f e)).mp ⟨map_dvd f hea, map_dvd f heb⟩),
    fun hed ↦ ⟨hed.trans (by simpa only [h a] using map_dvd g ((hd d).mpr dvd_rfl).1),
      hed.trans (by simpa only [h b] using map_dvd g ((hd d).mpr dvd_rfl).2)⟩⟩

/-- A `GCDMonoid` structure on $N$ induces a `GCDMonoid` structure on any monoid-with-zero retract
$M$ via $\gcd_M(a, b) = g(\gcd_N(f(a), f(b)))$. -/
@[instance_reducible]
noncomputable def gcdMonoid [GCDMonoid N] (h : Function.LeftInverse g f) : GCDMonoid M := by
  let := isCancelMulZero h
  classical
  exact gcdMonoidOfGCD (fun a b ↦ g (gcd (f a) (f b)))
    (fun a b ↦ by simpa only [h a] using map_dvd g (gcd_dvd_left (f a) (f b)))
    (fun a b ↦ by simpa only [h b] using map_dvd g (gcd_dvd_right (f a) (f b)))
    (fun {d b c} hdc hdb ↦ by
      simpa only [h d] using map_dvd g (dvd_gcd (map_dvd f hdc) (map_dvd f hdb)))

/-- Definitional formula for the `gcd` operation of `PaperLib.Function.LeftInverse.gcdMonoid`. -/
theorem gcdMonoid_def [GCDMonoid N] (h : Function.LeftInverse g f) :
    (gcdMonoid h).gcd = fun a b ↦ g (gcd (f a) (f b)) := by rfl

/-- Evaluation of `(gcdMonoid h).gcd` on two elements of the retract $M$. -/
@[simp]
theorem gcdMonoid_gcd [GCDMonoid N] (h : Function.LeftInverse g f) (a b : M) :
    (gcdMonoid h).gcd a b = g (gcd (f a) (f b)) := by rfl

/-- Explicit formula for `gcd` under the `GCDMonoid` structure `gcdMonoid h`. -/
theorem gcdMonoid_gcd_eq [GCDMonoid N] (h : Function.LeftInverse g f) (a b : M) :
    @gcd M _ (gcdMonoid h) a b = g (gcd (f a) (f b)) := by rfl

/-- `IsGCDMonoid` descends from $N$ to any commutative monoid-with-zero retract $M$. -/
theorem isGCDMonoid [IsGCDMonoid N] (h : Function.LeftInverse g f) : IsGCDMonoid M := by
  obtain ⟨hN⟩ := ‹IsGCDMonoid N›
  exact ⟨gcdMonoid h⟩

/-- **Costa–Samuel Retract Descent Theorem**: if $N$ is a unique factorization monoid and
$g \circ f = \mathrm{id}_M$ is a monoid-with-zero retract, then $M$ is a unique factorization
monoid. -/
theorem uniqueFactorizationMonoid [UniqueFactorizationMonoid N] (h : Function.LeftInverse g f) :
    UniqueFactorizationMonoid M := by
  have := isCancelMulZero h
  have := wfDvdMonoid h
  have := decompositionMonoid h
  exact ufm_of_decomposition_of_wfDvdMonoid

end MonoidWithZeroDescent

section SemiringDescent
variable {R A : Type*} [Semiring R] [Semiring A] {i : R →+* A} {π : A →+* R}

/-- `IsDomain` descends along any semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem isDomain [IsDomain A] (h : Function.LeftInverse π i) : IsDomain R :=
  h.injective.isDomain i

end SemiringDescent

end Function.LeftInverse

/-! ### 3. Ring-homomorphism and augmented-algebra retract bridges -/

namespace RingHom

section SemiringRetract
variable {R A : Type*} [Semiring R] [Semiring A] {i : R →+* A} {π : A →+* R}

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, $i(x) = 0 \iff x = 0$. -/
theorem map_eq_zero_iff_of_retract (h : Function.LeftInverse π i) {x : R} : i x = 0 ↔ x = 0 :=
  Function.LeftInverse.map_eq_zero_iff (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, $A$ is nontrivial iff $R$ is. -/
theorem nontrivial_iff_of_retract (h : Function.LeftInverse π i) : Nontrivial A ↔ Nontrivial R :=
  Function.LeftInverse.nontrivial_iff (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, $i(x)$ is a unit iff $x$ is. -/
theorem isUnit_iff_of_retract (h : Function.LeftInverse π i) {x : R} : IsUnit (i x) ↔ IsUnit x :=
  Function.LeftInverse.isUnit_iff (f := i.toMonoidHom) (g := π.toMonoidHom) h

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, $i(x) \mid i(y) \iff x \mid y$. -/
theorem dvd_iff_of_retract (h : Function.LeftInverse π i) {x y : R} : i x ∣ i y ↔ x ∣ y :=
  Function.LeftInverse.dvd_iff (f := i.toMonoidHom) (g := π.toMonoidHom) h

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, `Associated` reflects along $i$. -/
theorem associated_iff_of_retract (h : Function.LeftInverse π i) {x y : R} :
    Associated (i x) (i y) ↔ Associated x y :=
  Function.LeftInverse.associated_iff (f := i.toMonoidHom) (g := π.toMonoidHom) h

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, squarefreeness reflects from $i(x)$. -/
theorem squarefree_of_retract (h : Function.LeftInverse π i) {x : R} (hsq : Squarefree (i x)) :
    Squarefree x :=
  Function.LeftInverse.squarefree_of_map (f := i.toMonoidHom) (g := π.toMonoidHom) h hsq

/-- Along a semiring retract $\pi \circ i = \mathrm{id}_R$, irreducibility reflects from $i(x)$. -/
theorem irreducible_of_retract (h : Function.LeftInverse π i) {x : R} (hirr : Irreducible (i x)) :
    Irreducible x :=
  Function.LeftInverse.irreducible_of_map (f := i.toMonoidHom) (g := π.toMonoidHom) h hirr

/-- `NoZeroDivisors` descends along any semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem noZeroDivisors_of_retract [NoZeroDivisors A] (h : Function.LeftInverse π i) :
    NoZeroDivisors R :=
  Function.LeftInverse.noZeroDivisors (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- `IsCancelMulZero` descends along any semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem isCancelMulZero_of_retract [IsCancelMulZero A] (h : Function.LeftInverse π i) :
    IsCancelMulZero R :=
  Function.LeftInverse.isCancelMulZero (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- `IsDomain` descends from $A$ to $R$ along any semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem isDomain_of_retract [IsDomain A] (h : Function.LeftInverse π i) : IsDomain R :=
  Function.LeftInverse.isDomain h

end SemiringRetract

section CommSemiringRetract
variable {R A : Type*} [CommSemiring R] [CommSemiring A] {i : R →+* A} {π : A →+* R}

/-- Along a commutative semiring retract $\pi \circ i = \mathrm{id}_R$, `DvdNotUnit` pushes. -/
theorem dvdNotUnit_of_retract (h : Function.LeftInverse π i) {x y : R} (hd : DvdNotUnit x y) :
    DvdNotUnit (i x) (i y) :=
  Function.LeftInverse.dvdNotUnit (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h hd

/-- Along a commutative semiring retract $\pi \circ i = \mathrm{id}_R$ into a cancellative target
$A$, `DvdNotUnit (i x) (i y) ↔ DvdNotUnit x y`. -/
theorem dvdNotUnit_iff_of_retract [IsCancelMulZero A] (h : Function.LeftInverse π i) {x y : R} :
    DvdNotUnit (i x) (i y) ↔ DvdNotUnit x y :=
  Function.LeftInverse.dvdNotUnit_iff (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- Along a commutative semiring retract $\pi \circ i = \mathrm{id}_R$, `IsRelPrime` reflects. -/
theorem isRelPrime_of_retract (h : Function.LeftInverse π i) {x y : R}
    (hrel : IsRelPrime (i x) (i y)) : IsRelPrime x y :=
  Function.LeftInverse.isRelPrime_of_map₀
    (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h hrel

/-- Along a commutative semiring retract $\pi \circ i = \mathrm{id}_R$, `Prime` reflects. -/
theorem prime_of_retract (h : Function.LeftInverse π i) {x : R} (hp : Prime (i x)) : Prime x :=
  Function.LeftInverse.prime_of_map (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h hp

/-- `WfDvdMonoid` descends along any commutative semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem wfDvdMonoid_of_retract [WfDvdMonoid A] (h : Function.LeftInverse π i) : WfDvdMonoid R :=
  Function.LeftInverse.wfDvdMonoid (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- `IsPrimal` reflects along any commutative semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem isPrimal_of_retract (h : Function.LeftInverse π i) {a : R} (ha : IsPrimal (i a)) :
    IsPrimal a :=
  Function.LeftInverse.isPrimal (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h ha

/-- `DecompositionMonoid` descends along any commutative semiring retract. -/
theorem decompositionMonoid_of_retract [DecompositionMonoid A] (h : Function.LeftInverse π i) :
    DecompositionMonoid R :=
  Function.LeftInverse.decompositionMonoid
    (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- `IsGCDMonoid` descends along any commutative semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem isGCDMonoid_of_retract [IsGCDMonoid A] (h : Function.LeftInverse π i) : IsGCDMonoid R :=
  Function.LeftInverse.isGCDMonoid (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

/-- **Costa–Samuel Ring Retract Descent**: `UniqueFactorizationMonoid` descends along any
commutative semiring retract $\pi \circ i = \mathrm{id}_R$. -/
theorem uniqueFactorizationMonoid_of_retract [UniqueFactorizationMonoid A]
    (h : Function.LeftInverse π i) : UniqueFactorizationMonoid R :=
  Function.LeftInverse.uniqueFactorizationMonoid
    (f := i.toMonoidWithZeroHom) (g := π.toMonoidWithZeroHom) h

end CommSemiringRetract

end RingHom

namespace AlgHom

section SemiringAugmentation
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Every $R$-algebra homomorphism $\pi : A \to_R R$ retracts $\mathrm{algebraMap}\;R\;A$. -/
theorem leftInverse_algebraMap (π : A →ₐ[R] R) : Function.LeftInverse π (algebraMap R A) :=
  fun r ↦ π.commutes r

/-- In an augmented $R$-algebra $\pi : A \to_R R$, $\mathrm{algebraMap}\;R\;A(x) = 0 \iff x = 0$. -/
theorem algebraMap_eq_zero_iff (π : A →ₐ[R] R) {x : R} : algebraMap R A x = 0 ↔ x = 0 :=
  RingHom.map_eq_zero_iff_of_retract (leftInverse_algebraMap π)

/-- In an augmented $R$-algebra $\pi : A \to_R R$, $A$ is nontrivial iff $R$ is nontrivial. -/
theorem nontrivial_iff_of_retract (π : A →ₐ[R] R) : Nontrivial A ↔ Nontrivial R :=
  RingHom.nontrivial_iff_of_retract (leftInverse_algebraMap π)

/-- In an augmented $R$-algebra $\pi : A \to_R R$, `IsUnit (algebraMap R A x) ↔ IsUnit x`. -/
theorem isUnit_algebraMap_iff (π : A →ₐ[R] R) {x : R} : IsUnit (algebraMap R A x) ↔ IsUnit x :=
  RingHom.isUnit_iff_of_retract (leftInverse_algebraMap π)

/-- In an augmented $R$-algebra $\pi : A \to_R R$, `algebraMap R A x ∣ algebraMap R A y ↔ x ∣ y`. -/
theorem algebraMap_dvd_iff (π : A →ₐ[R] R) {x y : R} :
    algebraMap R A x ∣ algebraMap R A y ↔ x ∣ y :=
  RingHom.dvd_iff_of_retract (leftInverse_algebraMap π)

/-- In an augmented $R$-algebra $\pi : A \to_R R$, `Associated` reflects along `algebraMap R A`. -/
theorem associated_algebraMap_iff (π : A →ₐ[R] R) {x y : R} :
    Associated (algebraMap R A x) (algebraMap R A y) ↔ Associated x y :=
  RingHom.associated_iff_of_retract (leftInverse_algebraMap π)

/-- In an augmented $R$-algebra $\pi : A \to_R R$, `Squarefree` reflects along `algebraMap R A`. -/
theorem squarefree_of_algebraMap (π : A →ₐ[R] R) {x : R} (hsq : Squarefree (algebraMap R A x)) :
    Squarefree x :=
  RingHom.squarefree_of_retract (leftInverse_algebraMap π) hsq

/-- In an augmented $R$-algebra $\pi : A \to_R R$, `Irreducible` reflects along `algebraMap R A`. -/
theorem irreducible_of_algebraMap (π : A →ₐ[R] R) {x : R} (hirr : Irreducible (algebraMap R A x)) :
    Irreducible x :=
  RingHom.irreducible_of_retract (leftInverse_algebraMap π) hirr

/-- `NoZeroDivisors` descends from an augmented $R$-algebra $A$ to $R$ along $\pi : A \to_R R$. -/
theorem noZeroDivisors_of_retract (π : A →ₐ[R] R) [NoZeroDivisors A] : NoZeroDivisors R :=
  RingHom.noZeroDivisors_of_retract (leftInverse_algebraMap π)

/-- `IsCancelMulZero` descends from an augmented $R$-algebra $A$ to $R$ along $\pi : A \to_R R$. -/
theorem isCancelMulZero_of_retract (π : A →ₐ[R] R) [IsCancelMulZero A] : IsCancelMulZero R :=
  RingHom.isCancelMulZero_of_retract (leftInverse_algebraMap π)

/-- `IsDomain` descends from an augmented $R$-algebra $A$ to $R$ along $\pi : A \to_R R$. -/
theorem isDomain_of_retract (π : A →ₐ[R] R) [IsDomain A] : IsDomain R :=
  RingHom.isDomain_of_retract (leftInverse_algebraMap π)

end SemiringAugmentation

section CommSemiringAugmentation
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- In a commutative augmented $R$-algebra $\pi : A \to_R R$, `DvdNotUnit` pushes forward. -/
theorem dvdNotUnit_algebraMap (π : A →ₐ[R] R) {x y : R} (hd : DvdNotUnit x y) :
    DvdNotUnit (algebraMap R A x) (algebraMap R A y) :=
  RingHom.dvdNotUnit_of_retract (leftInverse_algebraMap π) hd

/-- In a commutative augmented $R$-algebra $\pi : A \to_R R$ with cancellative $A$,
`DvdNotUnit (algebraMap R A x) (algebraMap R A y) ↔ DvdNotUnit x y`. -/
theorem dvdNotUnit_algebraMap_iff (π : A →ₐ[R] R) [IsCancelMulZero A] {x y : R} :
    DvdNotUnit (algebraMap R A x) (algebraMap R A y) ↔ DvdNotUnit x y :=
  RingHom.dvdNotUnit_iff_of_retract (leftInverse_algebraMap π)

/-- In a commutative augmented $R$-algebra $\pi : A \to_R R$, `IsRelPrime` reflects. -/
theorem isRelPrime_of_algebraMap (π : A →ₐ[R] R) {x y : R}
    (hrel : IsRelPrime (algebraMap R A x) (algebraMap R A y)) : IsRelPrime x y :=
  RingHom.isRelPrime_of_retract (leftInverse_algebraMap π) hrel

/-- In a commutative augmented $R$-algebra $\pi : A \to_R R$, `Prime` reflects. -/
theorem prime_of_algebraMap (π : A →ₐ[R] R) {x : R} (hp : Prime (algebraMap R A x)) : Prime x :=
  RingHom.prime_of_retract (leftInverse_algebraMap π) hp

/-- `WfDvdMonoid` descends from a commutative augmented $R$-algebra $A$ to $R$. -/
theorem wfDvdMonoid_of_retract (π : A →ₐ[R] R) [WfDvdMonoid A] : WfDvdMonoid R :=
  RingHom.wfDvdMonoid_of_retract (leftInverse_algebraMap π)

/-- `IsPrimal` reflects along $\mathrm{algebraMap}\;R\;A$ in a commutative augmented $R$-algebra. -/
theorem isPrimal_of_retract (π : A →ₐ[R] R) {a : R} (ha : IsPrimal (algebraMap R A a)) :
    IsPrimal a :=
  RingHom.isPrimal_of_retract (leftInverse_algebraMap π) ha

/-- `DecompositionMonoid` descends from a commutative augmented $R$-algebra $A$ to $R$. -/
theorem decompositionMonoid_of_retract (π : A →ₐ[R] R) [DecompositionMonoid A] :
    DecompositionMonoid R :=
  RingHom.decompositionMonoid_of_retract (leftInverse_algebraMap π)

/-- `IsGCDMonoid` descends from a commutative augmented $R$-algebra $A$ to $R$. -/
theorem isGCDMonoid_of_retract (π : A →ₐ[R] R) [IsGCDMonoid A] : IsGCDMonoid R :=
  RingHom.isGCDMonoid_of_retract (leftInverse_algebraMap π)

/-- **Augmented-Algebra UFD Descent**: if a commutative $R$-algebra $A$ admitting $\pi : A \to_R R$
is a unique factorization monoid, then $R$ is a unique factorization monoid. -/
theorem uniqueFactorizationMonoid_of_retract (π : A →ₐ[R] R) [UniqueFactorizationMonoid A] :
    UniqueFactorizationMonoid R :=
  RingHom.uniqueFactorizationMonoid_of_retract (leftInverse_algebraMap π)

end CommSemiringAugmentation

end AlgHom

/-! ### 4. Converse Gauss equivalences & monoid-algebra augmentation descent -/

namespace Polynomial

open _root_.Polynomial

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- If $R[X]$ has no nonzero zero divisors, then neither does $R$. -/
theorem noZeroDivisors_of_polynomial [NoZeroDivisors R[X]] : NoZeroDivisors R :=
  AlgHom.noZeroDivisors_of_retract (Polynomial.aeval (0 : R))

/-- If $R[X]$ is multiplicatively cancellative away from zero, then so is $R$. -/
theorem isCancelMulZero_of_polynomial [IsCancelMulZero R[X]] : IsCancelMulZero R :=
  AlgHom.isCancelMulZero_of_retract (Polynomial.aeval (0 : R))

/-- If $R[X]$ satisfies `WfDvdMonoid`, then so does $R$. -/
theorem wfDvdMonoid_of_polynomial [WfDvdMonoid R[X]] : WfDvdMonoid R :=
  AlgHom.wfDvdMonoid_of_retract (Polynomial.aeval (0 : R))

/-- Over a commutative semiring $R$ with no nonzero zero divisors, $R[X]$ satisfies `WfDvdMonoid`
if and only if $R$ satisfies `WfDvdMonoid`. -/
theorem wfDvdMonoid_iff [NoZeroDivisors R] : WfDvdMonoid R[X] ↔ WfDvdMonoid R :=
  ⟨fun _ ↦ wfDvdMonoid_of_polynomial, fun _ ↦ inferInstance⟩

/-- If $R[X]$ is a decomposition monoid, then so is $R$. -/
theorem decompositionMonoid_of_polynomial [DecompositionMonoid R[X]] : DecompositionMonoid R :=
  AlgHom.decompositionMonoid_of_retract (Polynomial.aeval (0 : R))

/-- If $R[X]$ satisfies `IsGCDMonoid`, then so does $R$. -/
theorem isGCDMonoid_of_polynomial [IsGCDMonoid R[X]] : IsGCDMonoid R :=
  AlgHom.isGCDMonoid_of_retract (Polynomial.aeval (0 : R))

/-- **Converse of Gauss's Lemma (Semiring Descent)**: if $R[X]$ is a unique factorization monoid,
then its coefficient semiring $R$ is a unique factorization monoid. -/
theorem uniqueFactorizationMonoid_of_polynomial [UniqueFactorizationMonoid R[X]] :
    UniqueFactorizationMonoid R :=
  AlgHom.uniqueFactorizationMonoid_of_retract (Polynomial.aeval (0 : R))

end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

/-- **Unconditional Converse Gauss Equivalence (Univariate Polynomials)**: for any commutative ring
$R$, $R[X]$ is a unique factorization monoid if and only if $R$ is a unique factorization monoid. -/
theorem uniqueFactorizationMonoid_iff :
    UniqueFactorizationMonoid R[X] ↔ UniqueFactorizationMonoid R :=
  ⟨fun _ ↦ uniqueFactorizationMonoid_of_polynomial, fun _ ↦ inferInstance⟩

end CommRing

end Polynomial

namespace MvPolynomial

open _root_.MvPolynomial

section Augmentation
variable (σ R : Type*) [CommSemiring R]

/-- Constant-coefficient evaluation on `MvPolynomial σ R` bundled as the canonical $R$-algebra
augmentation `MvPolynomial σ R →ₐ[R] R` sending every variable $X_i$ to $0$. -/
@[expose] noncomputable def constantCoeffAlgHom : MvPolynomial σ R →ₐ[R] R :=
  MvPolynomial.aeval (0 : σ → R)

/-- Definitional unfolding of `PaperLib.MvPolynomial.constantCoeffAlgHom`. -/
theorem constantCoeffAlgHom_def : constantCoeffAlgHom σ R = MvPolynomial.aeval (0 : σ → R) := by
  rfl

variable {σ R}

/-- Applying `PaperLib.MvPolynomial.constantCoeffAlgHom` extracts the constant coefficient. -/
@[simp, grind =]
theorem constantCoeffAlgHom_apply (p : MvPolynomial σ R) :
    constantCoeffAlgHom σ R p = constantCoeff p := by simp [constantCoeffAlgHom_def]

/-- Coercing `PaperLib.MvPolynomial.constantCoeffAlgHom` to a ring homomorphism yields
`constantCoeff`. -/
@[simp, grind =]
theorem coe_constantCoeffAlgHom :
    (constantCoeffAlgHom σ R : MvPolynomial σ R →+* R) = constantCoeff :=
  RingHom.ext fun p ↦ constantCoeffAlgHom_apply p

end Augmentation

section CommSemiringDescent
variable {σ R : Type*} [CommSemiring R]

/-- If `MvPolynomial σ R` has no nonzero zero divisors, then neither does $R$. -/
theorem noZeroDivisors_of_mvPolynomial (σ : Type*) [NoZeroDivisors (MvPolynomial σ R)] :
    NoZeroDivisors R :=
  AlgHom.noZeroDivisors_of_retract (constantCoeffAlgHom σ R)

/-- If `MvPolynomial σ R` satisfies `IsCancelMulZero`, then so does $R$. -/
theorem isCancelMulZero_of_mvPolynomial (σ : Type*) [IsCancelMulZero (MvPolynomial σ R)] :
    IsCancelMulZero R :=
  AlgHom.isCancelMulZero_of_retract (constantCoeffAlgHom σ R)

/-- If `MvPolynomial σ R` satisfies `WfDvdMonoid`, then so does $R$. -/
theorem wfDvdMonoid_of_mvPolynomial (σ : Type*) [WfDvdMonoid (MvPolynomial σ R)] : WfDvdMonoid R :=
  AlgHom.wfDvdMonoid_of_retract (constantCoeffAlgHom σ R)

/-- If `MvPolynomial σ R` is a decomposition monoid, then so is $R$. -/
theorem decompositionMonoid_of_mvPolynomial (σ : Type*)
    [DecompositionMonoid (MvPolynomial σ R)] : DecompositionMonoid R :=
  AlgHom.decompositionMonoid_of_retract (constantCoeffAlgHom σ R)

/-- If `MvPolynomial σ R` satisfies `IsGCDMonoid`, then so does $R$. -/
theorem isGCDMonoid_of_mvPolynomial (σ : Type*) [IsGCDMonoid (MvPolynomial σ R)] : IsGCDMonoid R :=
  AlgHom.isGCDMonoid_of_retract (constantCoeffAlgHom σ R)

/-- If `MvPolynomial σ R` is a unique factorization monoid, then so is $R$. -/
theorem uniqueFactorizationMonoid_of_mvPolynomial (σ : Type*)
    [UniqueFactorizationMonoid (MvPolynomial σ R)] : UniqueFactorizationMonoid R :=
  AlgHom.uniqueFactorizationMonoid_of_retract (constantCoeffAlgHom σ R)

end CommSemiringDescent

section CommRingEquiv
variable {σ R : Type*} [CommRing R]

/-- **Unconditional Converse Gauss Equivalence (Multivariate Polynomials)**: for any commutative
ring $R$ and indexing type $\sigma$, `MvPolynomial σ R` is a unique factorization monoid iff $R$
is a unique factorization monoid. -/
theorem uniqueFactorizationMonoid_iff :
    UniqueFactorizationMonoid (MvPolynomial σ R) ↔ UniqueFactorizationMonoid R :=
  ⟨fun _ ↦ uniqueFactorizationMonoid_of_mvPolynomial σ, fun _ ↦ inferInstance⟩

end CommRingEquiv

end MvPolynomial

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section Augmentation
variable (R G : Type*) [CommSemiring R] [Monoid G]

/-- The canonical coefficient-sum augmentation $R[G] \to_R R$ on a monoid algebra, obtained by
lifting the trivial monoid homomorphism $G \to 1 \in R$ as an $R$-algebra homomorphism. -/
@[expose] noncomputable def augmentationAlgHom : MonoidAlgebra R G →ₐ[R] R :=
  lift R R G 1

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.augmentationAlgHom`. -/
theorem augmentationAlgHom_def : augmentationAlgHom R G = lift R R G 1 := by rfl

variable {R G}

/-- `PaperLib.MonoidAlgebra.augmentationAlgHom` sends every basis monomial `single g r` to `r`. -/
@[simp, grind =]
theorem augmentationAlgHom_single (g : G) (r : R) :
    augmentationAlgHom R G (single g r) = r := by simp [augmentationAlgHom_def]

/-- `PaperLib.MonoidAlgebra.augmentationAlgHom` sends every group-like `of R G g` to `1`. -/
@[grind =]
theorem augmentationAlgHom_of (g : G) :
    augmentationAlgHom R G (of R G g) = 1 := by simp [augmentationAlgHom_def]

end Augmentation

section Descent
variable {R G : Type*} [CommSemiring R]

/-- `NoZeroDivisors` descends from `MonoidAlgebra R G` to $R$ for any monoid $G$. -/
theorem noZeroDivisors_of_monoidAlgebra (G : Type*) [Monoid G]
    [NoZeroDivisors (MonoidAlgebra R G)] : NoZeroDivisors R :=
  AlgHom.noZeroDivisors_of_retract (augmentationAlgHom R G)

/-- `IsCancelMulZero` descends from `MonoidAlgebra R G` to $R$ for any monoid $G$. -/
theorem isCancelMulZero_of_monoidAlgebra (G : Type*) [Monoid G]
    [IsCancelMulZero (MonoidAlgebra R G)] : IsCancelMulZero R :=
  AlgHom.isCancelMulZero_of_retract (augmentationAlgHom R G)

/-- `WfDvdMonoid` descends from a commutative monoid algebra `MonoidAlgebra R G` to $R$. -/
theorem wfDvdMonoid_of_monoidAlgebra (G : Type*) [CommMonoid G]
    [WfDvdMonoid (MonoidAlgebra R G)] : WfDvdMonoid R :=
  AlgHom.wfDvdMonoid_of_retract (augmentationAlgHom R G)

/-- `DecompositionMonoid` descends from a commutative monoid algebra `MonoidAlgebra R G` to $R$. -/
theorem decompositionMonoid_of_monoidAlgebra (G : Type*) [CommMonoid G]
    [DecompositionMonoid (MonoidAlgebra R G)] : DecompositionMonoid R :=
  AlgHom.decompositionMonoid_of_retract (augmentationAlgHom R G)

/-- `IsGCDMonoid` descends from a commutative monoid algebra `MonoidAlgebra R G` to $R$. -/
theorem isGCDMonoid_of_monoidAlgebra (G : Type*) [CommMonoid G]
    [IsGCDMonoid (MonoidAlgebra R G)] : IsGCDMonoid R :=
  AlgHom.isGCDMonoid_of_retract (augmentationAlgHom R G)

/-- `UniqueFactorizationMonoid` descends from `MonoidAlgebra R G` to $R$ for commutative $G$. -/
theorem uniqueFactorizationMonoid_of_monoidAlgebra (G : Type*) [CommMonoid G]
    [UniqueFactorizationMonoid (MonoidAlgebra R G)] : UniqueFactorizationMonoid R :=
  AlgHom.uniqueFactorizationMonoid_of_retract (augmentationAlgHom R G)

/-- `IsDomain` descends from `MonoidAlgebra R G` to $R$ for any monoid $G$. -/
theorem isDomain_of_monoidAlgebra (G : Type*) [Monoid G] [IsDomain (MonoidAlgebra R G)] :
    IsDomain R :=
  AlgHom.isDomain_of_retract (augmentationAlgHom R G)

end Descent

end MonoidAlgebra

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

section Augmentation
variable (R G : Type*) [CommSemiring R] [AddMonoid G]

/-- The canonical coefficient-sum augmentation $R[G] \to_R R$ on an additive monoid algebra,
sending every basis element $\mathrm{single}\;g\;r$ to $r$. -/
@[expose] noncomputable def augmentationAlgHom : AddMonoidAlgebra R G →ₐ[R] R :=
  lift R R G 1

/-- Definitional unfolding of `PaperLib.AddMonoidAlgebra.augmentationAlgHom`. -/
theorem augmentationAlgHom_def : augmentationAlgHom R G = lift R R G 1 := by rfl

variable {R G}

/-- `PaperLib.AddMonoidAlgebra.augmentationAlgHom` sends every basis monomial `single g r` to
`r`. -/
@[simp, grind =]
theorem augmentationAlgHom_single (g : G) (r : R) :
    augmentationAlgHom R G (single g r) = r := by simp [augmentationAlgHom_def]

/-- `PaperLib.AddMonoidAlgebra.augmentationAlgHom` sends every monomial `of R G g` to `1`. -/
@[grind =]
theorem augmentationAlgHom_of (g : Multiplicative G) :
    augmentationAlgHom R G (of R G g) = 1 := by simp [augmentationAlgHom_def]

/-- `PaperLib.AddMonoidAlgebra.augmentationAlgHom` sends every monomial `of' R G g` to `1`. -/
@[grind =]
theorem augmentationAlgHom_of' (g : G) :
    augmentationAlgHom R G (of' R G g) = 1 := by rw [of'_eq_of, augmentationAlgHom_of]

end Augmentation

section Descent
variable {R G : Type*} [CommSemiring R]

/-- `NoZeroDivisors` descends from `AddMonoidAlgebra R G` to $R$ for any additive monoid $G$. -/
theorem noZeroDivisors_of_addMonoidAlgebra (G : Type*) [AddMonoid G]
    [NoZeroDivisors (AddMonoidAlgebra R G)] : NoZeroDivisors R :=
  AlgHom.noZeroDivisors_of_retract (augmentationAlgHom R G)

/-- `IsCancelMulZero` descends from `AddMonoidAlgebra R G` to $R$ for any additive monoid $G$. -/
theorem isCancelMulZero_of_addMonoidAlgebra (G : Type*) [AddMonoid G]
    [IsCancelMulZero (AddMonoidAlgebra R G)] : IsCancelMulZero R :=
  AlgHom.isCancelMulZero_of_retract (augmentationAlgHom R G)

/-- `WfDvdMonoid` descends from `AddMonoidAlgebra R G` to $R$ for commutative $G$. -/
theorem wfDvdMonoid_of_addMonoidAlgebra (G : Type*) [AddCommMonoid G]
    [WfDvdMonoid (AddMonoidAlgebra R G)] : WfDvdMonoid R :=
  AlgHom.wfDvdMonoid_of_retract (augmentationAlgHom R G)

/-- `DecompositionMonoid` descends from `AddMonoidAlgebra R G` to $R$ for commutative $G$. -/
theorem decompositionMonoid_of_addMonoidAlgebra (G : Type*) [AddCommMonoid G]
    [DecompositionMonoid (AddMonoidAlgebra R G)] : DecompositionMonoid R :=
  AlgHom.decompositionMonoid_of_retract (augmentationAlgHom R G)

/-- `IsGCDMonoid` descends from `AddMonoidAlgebra R G` to $R$ for commutative $G$. -/
theorem isGCDMonoid_of_addMonoidAlgebra (G : Type*) [AddCommMonoid G]
    [IsGCDMonoid (AddMonoidAlgebra R G)] : IsGCDMonoid R :=
  AlgHom.isGCDMonoid_of_retract (augmentationAlgHom R G)

/-- `UniqueFactorizationMonoid` descends from `AddMonoidAlgebra R G` to $R$ for commutative $G$. -/
theorem uniqueFactorizationMonoid_of_addMonoidAlgebra (G : Type*) [AddCommMonoid G]
    [UniqueFactorizationMonoid (AddMonoidAlgebra R G)] : UniqueFactorizationMonoid R :=
  AlgHom.uniqueFactorizationMonoid_of_retract (augmentationAlgHom R G)

/-- `IsDomain` descends from `AddMonoidAlgebra R G` to $R$ for any additive monoid $G$. -/
theorem isDomain_of_addMonoidAlgebra (G : Type*) [AddMonoid G]
    [IsDomain (AddMonoidAlgebra R G)] : IsDomain R :=
  AlgHom.isDomain_of_retract (augmentationAlgHom R G)

end Descent

end AddMonoidAlgebra

/-! ### 5. Sharpness and `[Nontrivial]` separation witnesses -/

namespace Polynomial

open _root_.Polynomial

section RetractNonprimeWitness

/-- Explicit $\mathbb{Q}$-algebra section $\mathbb{Q}[X] \to_{\mathbb{Q}} \mathbb{Q}[X_0, X_1]$
sending $X \mapsto X_0 + X_1 + X_0 X_1$. -/
@[expose] noncomputable def retractSectionPoly : ℚ[X] →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Definitional unfolding of `PaperLib.Polynomial.retractSectionPoly`. -/
theorem retractSectionPoly_def :
    retractSectionPoly =
      Polynomial.aeval
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) := by rfl

/-- `retractSectionPoly` sends `Polynomial.X` to $X_0 + X_1 + X_0 X_1$. -/
@[simp, grind =]
theorem retractSectionPoly_X :
    retractSectionPoly Polynomial.X =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [retractSectionPoly_def]

/-- `retractSectionPoly` maps constant polynomials `Polynomial.C q` to `MvPolynomial.C q`. -/
@[simp, grind =]
theorem retractSectionPoly_C (q : ℚ) :
    retractSectionPoly (Polynomial.C q) = MvPolynomial.C q := by
  simp [retractSectionPoly_def, MvPolynomial.algebraMap_eq]

/-- Explicit $\mathbb{Q}$-algebra retraction $\mathbb{Q}[X_0, X_1] \to_{\mathbb{Q}} \mathbb{Q}[X]$
sending $X_0 \mapsto X$ and $X_1 \mapsto 0$. -/
@[expose] noncomputable def retractProjPoly : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval ![Polynomial.X, 0]

/-- Definitional unfolding of `PaperLib.Polynomial.retractProjPoly`. -/
theorem retractProjPoly_def : retractProjPoly = MvPolynomial.aeval ![Polynomial.X, 0] := by rfl

/-- `retractProjPoly` sends the first indeterminate `MvPolynomial.X 0` to `Polynomial.X`. -/
@[simp, grind =]
theorem retractProjPoly_X_zero : retractProjPoly (MvPolynomial.X 0) = Polynomial.X := by
  simp [retractProjPoly_def]

/-- `retractProjPoly` sends the second indeterminate `MvPolynomial.X 1` to `0`. -/
@[simp, grind =]
theorem retractProjPoly_X_one : retractProjPoly (MvPolynomial.X 1) = 0 := by
  simp [retractProjPoly_def]

/-- `retractProjPoly` maps constant polynomials `MvPolynomial.C q` to `Polynomial.C q`. -/
@[grind =]
theorem retractProjPoly_C (q : ℚ) : retractProjPoly (MvPolynomial.C q) = Polynomial.C q := by
  simp [retractProjPoly_def]

/-- `retractProjPoly` is a left inverse to `retractSectionPoly`, exhibiting $\mathbb{Q}[X]$ as a
$\mathbb{Q}$-algebra retract of $\mathbb{Q}[X_0, X_1]$. -/
theorem leftInverse_retractProjPoly_retractSectionPoly :
    Function.LeftInverse retractProjPoly retractSectionPoly := by
  intro p
  have hcomp : retractProjPoly.comp retractSectionPoly = AlgHom.id ℚ ℚ[X] := by ext; simp
  exact DFunLike.congr_fun hcomp p

/-- The linear polynomial $X + 1 \in \mathbb{Q}[X]$ is prime. -/
theorem prime_X_add_one_rat : Prime (Polynomial.X + 1 : ℚ[X]) := by
  simpa only [sub_neg_eq_add, map_one, map_neg] using Polynomial.prime_X_sub_C (-1 : ℚ)

/-- The linear polynomial $X + 1 \in \mathbb{Q}[X]$ is irreducible. -/
theorem irreducible_X_add_one_rat : Irreducible (Polynomial.X + 1 : ℚ[X]) :=
  prime_X_add_one_rat.irreducible

/-- Under `retractSectionPoly`, $X + 1$ splits as $(X_0 + 1)(X_1 + 1)$ in $\mathbb{Q}[X_0, X_1]$. -/
theorem retractSectionPoly_X_add_one :
    retractSectionPoly (Polynomial.X + 1) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := by
  rw [map_add, map_one, retractSectionPoly_X]
  ring

/-- The factor $X_0 + 1$ is not a unit in $\mathbb{Q}[X_0, X_1]$. -/
theorem not_isUnit_X_zero_add_one_rat :
    ¬ IsUnit (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℚ) := by
  intro hu
  have hu' : IsUnit (retractProjPoly (MvPolynomial.X 0 + 1)) := hu.map retractProjPoly
  rw [map_add, map_one, retractProjPoly_X_zero] at hu'
  exact irreducible_X_add_one_rat.not_isUnit hu'

/-- The factor $X_1 + 1$ is not a unit in $\mathbb{Q}[X_0, X_1]$. -/
theorem not_isUnit_X_one_add_one_rat :
    ¬ IsUnit (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℚ) := by
  intro hu
  let swap : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
  have hu' : IsUnit (swap (MvPolynomial.X 1 + 1)) := hu.map swap
  have hswap : swap (MvPolynomial.X 1 + 1) = MvPolynomial.X 0 + 1 := by simp [swap]
  exact not_isUnit_X_zero_add_one_rat (hswap ▸ hu')

/-- Sharpness witness for `PaperLib.Function.LeftInverse.irreducible_of_map`: `retractSectionPoly`
maps the irreducible element $X + 1 \in \mathbb{Q}[X]$ to a reducible element of
$\mathbb{Q}[X_0, X_1]$. -/
theorem not_irreducible_retractSectionPoly_X_add_one :
    ¬ Irreducible (retractSectionPoly (Polynomial.X + 1)) := by
  rw [retractSectionPoly_X_add_one]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu0 | hu1
  · exact not_isUnit_X_zero_add_one_rat hu0
  · exact not_isUnit_X_one_add_one_rat hu1

/-- Sharpness witness for `PaperLib.Function.LeftInverse.prime_of_map`: `retractSectionPoly` maps
the prime element $X + 1 \in \mathbb{Q}[X]$ to a non-prime element of $\mathbb{Q}[X_0, X_1]$. -/
theorem not_prime_retractSectionPoly_X_add_one : ¬ Prime (retractSectionPoly (Polynomial.X + 1)) :=
  fun hp ↦ not_irreducible_retractSectionPoly_X_add_one hp.irreducible

end RetractNonprimeWitness

section PolynomialSeparationWitnesses

/-- Positive `[Nontrivial]` polynomial witness: $\mathbb{Z}[X]$ is a nontrivial integral domain
with unique factorization. -/
theorem uniqueFactorizationMonoid_int :
    Nontrivial ℤ[X] ∧ IsDomain ℤ[X] ∧ UniqueFactorizationMonoid ℤ[X] :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Over $\mathbb{Z}[\sqrt{-5}] = \mathrm{QuadraticAlgebra}\;\mathbb{Z}\;(-5)\;0$, the polynomial
ring $\mathbb{Z}[\sqrt{-5}][X]$ is a nontrivial integral domain satisfying `WfDvdMonoid`. -/
theorem wfDvdMonoid_quadraticAlgebra_sqrtNegFive :
    Nontrivial (QuadraticAlgebra ℤ (-5) 0)[X] ∧
      IsDomain (QuadraticAlgebra ℤ (-5) 0)[X] ∧
      WfDvdMonoid (QuadraticAlgebra ℤ (-5) 0)[X] := by
  have : IsNoetherianRing (QuadraticAlgebra ℤ (-5) 0) :=
    IsNoetherianRing.of_finite ℤ (QuadraticAlgebra ℤ (-5) 0)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` polynomial witness for `DecompositionMonoid`: the polynomial domain
$\mathbb{Z}[\sqrt{-5}][X]$ is not a pre-Schreier decomposition monoid. -/
theorem not_decompositionMonoid_quadraticAlgebra_sqrtNegFive :
    ¬ DecompositionMonoid (QuadraticAlgebra ℤ (-5) 0)[X] := by
  intro h
  have : DecompositionMonoid (QuadraticAlgebra ℤ (-5) 0) :=
    decompositionMonoid_of_polynomial
  exact TauCeti.NumberField.SqrtNegFive.not_prime_two
    TauCeti.NumberField.SqrtNegFive.irreducible_two.prime

/-- Negative `[Nontrivial]` polynomial witness for `IsGCDMonoid`: the polynomial domain
$\mathbb{Z}[\sqrt{-5}][X]$ does not admit all greatest common divisors. -/
theorem not_isGCDMonoid_quadraticAlgebra_sqrtNegFive :
    ¬ IsGCDMonoid (QuadraticAlgebra ℤ (-5) 0)[X] :=
  fun _ ↦ not_decompositionMonoid_quadraticAlgebra_sqrtNegFive inferInstance

/-- Negative `[Nontrivial]` polynomial witness: although $\mathbb{Z}[\sqrt{-5}][X]$ is a
nontrivial Noetherian integral domain (`WfDvdMonoid`), it is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_quadraticAlgebra_sqrtNegFive :
    ¬ UniqueFactorizationMonoid (QuadraticAlgebra ℤ (-5) 0)[X] := by
  rw [uniqueFactorizationMonoid_iff]
  exact TauCeti.NumberField.SqrtNegFive.not_uniqueFactorizationMonoid

end PolynomialSeparationWitnesses

end Polynomial

end PaperLib

end
