module

public import PaperLib.RingTheory.PowerSeries.SkewPowerSeries.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Compatible Endomorphisms and Classical Specializations of Skew Generalized Power Series

Building on the general `PaperLib.SkewPowerSeries R S ω` theory from
`PaperLib.RingTheory.PowerSeries.SkewPowerSeries.Basic`, this module develops two complementary
layers:

* **Compatible ring endomorphisms and monoid actions** (`PaperLib.RingHom.IsCompatible`,
  `PaperLib.Ring.IsCompatibleAction`): zero-product preservation `a * b = 0 ↔ a * φ b = 0`, closure
  under identities, composition, iterates, and automorphism inverses/integer powers
  (`PaperLib.RingEquiv.zpowersEndHom`), injectivity, left zero-product symmetry
  (`φ a * b = 0 ↔ a * b = 0`), interior factor replacement (`x * φ y * z = 0 ↔ x * y * z = 0`),
  idempotent rigidity (`φ e = e`), stability of nilpotent Jacobson radicals
  (`φ j ∈ Ring.jacobson R`), and concrete witnesses separating compatible from non-compatible ring
  automorphisms (complex conjugation on `ℂ` versus coordinate swap on `ℚ × ℚ`).
* **Classical series specializations and canonical bridges**:
  - injective coefficient-preserving embedding `PaperLib.SkewPowerSeries.ofSkewMonoidAlgebra` from
    `SkewMonoidAlgebra R S` into
    `PaperLib.SkewPowerSeries R S (PaperLib.MulSemiringAction.toEndHom S R)`;
  - canonical ring isomorphism `PaperLib.SkewPowerSeries.untwistedEquivHahnSeries` between untwisted
    `PaperLib.SkewPowerSeries R (Multiplicative Γ) 1` and `HahnSeries Γ R` over any ordered
    cancellative commutative additive monoid `Γ`, specializing to `LaurentSeries R` (`Γ = ℤ`) and
    `PowerSeries R` (`Γ = ℕ`);
  - skew Malcev–Neumann series `PaperLib.MalcevNeumannSeries R S ω` (well-founded supports over a
    strictly totally ordered monoid) and its canonical ring isomorphism
    `PaperLib.MalcevNeumannSeries.equivSkewPowerSeries` onto `PaperLib.SkewPowerSeries R S ω`;
  - skew Laurent series `PaperLib.SkewLaurentSeries R α` over `Multiplicative ℤ` twisted by
    `PaperLib.RingEquiv.zpowersEndHom α`, with invertible indeterminate
    `PaperLib.SkewLaurentSeries.X`, inverse `PaperLib.SkewLaurentSeries.XInv`, skew commutation
    `X * C r = C (α r) * X`, and untwisted isomorphism
    `PaperLib.SkewLaurentSeries.reflEquivHahnSeries` onto `HahnSeries ℤ R`.

## Main definitions

* `PaperLib.RingHom.IsCompatible`, `PaperLib.Ring.IsCompatibleAction`: compatible ring
  endomorphisms and compatible monoid actions on semirings and rings.
* `PaperLib.RingEquiv.zpowersEndHom`, `PaperLib.MulSemiringAction.toEndHom`: `ℤ`-power twisting
  homomorphisms from ring automorphisms and endomorphism homomorphisms from `MulSemiringAction`.
* `PaperLib.SkewPowerSeries.ofSkewMonoidAlgebra`,
  `PaperLib.SkewPowerSeries.untwistedEquivHahnSeries`,
  `PaperLib.SkewPowerSeries.untwistedIntEquivLaurentSeries`,
  `PaperLib.SkewPowerSeries.untwistedNatEquivPowerSeries`,
  `PaperLib.SkewPowerSeries.congrTwist`: canonical skew monoid embedding, Hahn/Laurent/power
  series ring isomorphisms, and twisting congruence.
* `PaperLib.MalcevNeumannSeries`, `PaperLib.MalcevNeumannSeries.support`,
  `PaperLib.MalcevNeumannSeries.toSkewPowerSeries`,
  `PaperLib.MalcevNeumannSeries.ofSkewPowerSeries`,
  `PaperLib.MalcevNeumannSeries.equivSkewPowerSeries`, `PaperLib.MalcevNeumannSeries.C`,
  `PaperLib.MalcevNeumannSeries.monomialOne`: skew Malcev–Neumann series semiring/ring and
  canonical isomorphism with `PaperLib.SkewPowerSeries`.
* `PaperLib.SkewLaurentSeries`, `PaperLib.SkewLaurentSeries.X`, `PaperLib.SkewLaurentSeries.XInv`,
  `PaperLib.SkewLaurentSeries.XUnit`, `PaperLib.SkewLaurentSeries.reflEquivHahnSeries`,
  `PaperLib.SkewLaurentSeries.reflEquivLaurentSeries`: skew Laurent series ring, invertible
  indeterminate, and untwisted collapse to Hahn and Laurent series.

## Main results

* `PaperLib.RingHom.IsCompatible.injective`,
  `PaperLib.RingHom.IsCompatible.mul_eq_zero_left_iff`,
  `PaperLib.RingHom.IsCompatible.mul_apply_mul_eq_zero_iff`,
  `PaperLib.RingHom.IsCompatible.apply_of_isIdempotentElem`,
  `PaperLib.RingHom.IsCompatible.map_mem_jacobson_of_isNilpotent`: injectivity, zero-product
  symmetry, interior factor replacement, idempotent rigidity, and nilpotent Jacobson radical
  stability.
* `PaperLib.RingEquiv.isCompatible_symm`, `PaperLib.RingEquiv.isCompatible_zpow`,
  `PaperLib.RingEquiv.isCompatibleAction_zpowersEndHom`,
  `PaperLib.RingHom.isCompatible_conj_complex`, `PaperLib.RingHom.conj_complex_ne_id`,
  `PaperLib.RingEquiv.not_isCompatible_prodComm_rat`: automorphism compatibility closure and
  concrete separation witnesses over `ℂ` and `ℚ × ℚ`.
* `PaperLib.SkewPowerSeries.ofSkewMonoidAlgebra_injective`: injectivity of the skew monoid
  algebra embedding.
* `PaperLib.SkewLaurentSeries.X_mul_XInv`, `PaperLib.SkewLaurentSeries.XInv_mul_X`,
  `PaperLib.SkewLaurentSeries.isUnit_X`, `PaperLib.SkewLaurentSeries.XUnit_zpow_val`,
  `PaperLib.SkewLaurentSeries.X_mul_C`, `PaperLib.SkewLaurentSeries.XUnit_zpow_mul_C`,
  `PaperLib.SkewLaurentSeries.C_mul_XUnit_zpow`: unit powers and skew commutation identities in
  skew Laurent series.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 1995.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics **30**, American Mathematical Society, 2001. DOI `10.1090/gsm/030`.
* B. H. Neumann, *On Ordered Division Rings*, Transactions of the American Mathematical Society
  (1949). DOI `10.1090/s0002-9947-1949-0032593-5`.
* R. Mazurek and M. Ziembowski, *On Von Neumann Regular Rings of Skew Generalized Power Series*,
  Communications in Algebra (2008). DOI `10.1080/00927870801941150`.
* P. Ribenboim, *Noetherian rings of generalized power series*, Journal of Pure and Applied
  Algebra (1992). DOI `10.1016/0022-4049(92)90056-l`.
* P. Schneider and O. Venjakob, *On the codimension of modules over skew power series rings with
  applications to Iwasawa algebras*, Journal of Pure and Applied Algebra (2005).
  DOI `10.1016/j.jpaa.2005.05.007`.
* Peter Danchev, M. Zahiri, S. Zahiri, *Skew Generalized Power Series Rings With the McCoy
  Property*, arXiv:2504.19241 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Compatible ring endomorphisms and monoid actions -/

namespace RingHom

section Semiring

variable {R : Type*} [Semiring R]

/-- A unital semiring/ring endomorphism `φ : R →+* R` is *compatible* if `a * b = 0 ↔ a * φ b = 0`
for all `a, b : R`. -/
@[expose]
def IsCompatible (φ : R →+* R) : Prop := ∀ ⦃a b : R⦄, a * b = 0 ↔ a * φ b = 0

/-- Unfolded definition of `PaperLib.RingHom.IsCompatible`. -/
theorem isCompatible_def {φ : R →+* R} :
    IsCompatible φ ↔ ∀ ⦃a b : R⦄, a * b = 0 ↔ a * φ b = 0 := Iff.rfl

@[grind =] theorem isCompatible_iff {φ : R →+* R} :
    IsCompatible φ ↔ ∀ a b : R, a * b = 0 ↔ a * φ b = 0 := Iff.rfl

variable (R) in
/-- The identity endomorphism `RingHom.id R` is compatible. -/
theorem isCompatible_id : IsCompatible (_root_.RingHom.id R) := fun _ _ ↦ Iff.rfl

variable (R) in
/-- The multiplicative unit `1 : R →+* R` of the endomorphism monoid is compatible. -/
theorem isCompatible_one : IsCompatible (1 : R →+* R) := isCompatible_id R

/-- Compatibility is closed under composition of endomorphisms. -/
theorem IsCompatible.comp {φ ψ : R →+* R} (hφ : IsCompatible φ) (hψ : IsCompatible ψ) :
    IsCompatible (φ.comp ψ) :=
  fun a b ↦ (@hψ a b).trans (@hφ a (ψ b))

/-- Compatibility is closed under multiplication in `R →+* R`. -/
theorem IsCompatible.mul {φ ψ : R →+* R} (hφ : IsCompatible φ) (hψ : IsCompatible ψ) :
    IsCompatible (φ * ψ) := hφ.comp hψ

/-- Every natural-number power `φ ^ n` of a compatible endomorphism is compatible. -/
theorem IsCompatible.pow {φ : R →+* R} (hφ : IsCompatible φ) : ∀ n : ℕ, IsCompatible (φ ^ n)
  | 0 => isCompatible_one R
  | n + 1 => by rw [pow_succ]; exact (hφ.pow n).mul hφ

/-- Right zero-product replacement under a compatible endomorphism. -/
theorem IsCompatible.mul_apply_eq_zero_iff {φ : R →+* R} (hφ : IsCompatible φ) {a b : R} :
    a * φ b = 0 ↔ a * b = 0 := (@hφ a b).symm

/-- A compatible endomorphism has trivial zero-kernel: `φ x = 0 ↔ x = 0`. -/
theorem IsCompatible.map_eq_zero_iff {φ : R →+* R} (hφ : IsCompatible φ) {x : R} :
    φ x = 0 ↔ x = 0 := by
  simpa only [one_mul] using (@hφ 1 x).symm

/-- Left zero-product symmetry for a compatible endomorphism: `φ a * b = 0 ↔ a * b = 0`. -/
theorem IsCompatible.mul_eq_zero_left_iff {φ : R →+* R} (hφ : IsCompatible φ) {a b : R} :
    φ a * b = 0 ↔ a * b = 0 :=
  (@hφ (φ a) b).trans (by rw [← map_mul, hφ.map_eq_zero_iff])

/-- Interior factor replacement for a compatible endomorphism: `x * φ y * z = 0 ↔ x * y * z = 0`. -/
theorem IsCompatible.mul_apply_mul_eq_zero_iff {φ : R →+* R} (hφ : IsCompatible φ) {x y z : R} :
    x * φ y * z = 0 ↔ x * y * z = 0 :=
  calc
    x * φ y * z = 0 ↔ x * φ y * φ z = 0 := @hφ (x * φ y) z
    _ ↔ x * φ (y * z) = 0 := by rw [mul_assoc, ← map_mul]
    _ ↔ x * (y * z) = 0 := (@hφ x (y * z)).symm
    _ ↔ x * y * z = 0 := by rw [mul_assoc]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Every compatible ring endomorphism of a unital ring `R` is injective. -/
theorem IsCompatible.injective {φ : R →+* R} (hφ : IsCompatible φ) : Function.Injective φ :=
  fun x y hxy ↦ sub_eq_zero.1 (hφ.map_eq_zero_iff.1 (by rw [map_sub, hxy, sub_self]))

/-- Over a ring without nonzero zero divisors, a ring endomorphism is compatible if and only if it
is injective. -/
theorem isCompatible_iff_injective_of_noZeroDivisors [NoZeroDivisors R] {φ : R →+* R} :
    IsCompatible φ ↔ Function.Injective φ :=
  ⟨IsCompatible.injective, fun hinj a b ↦ by simp [mul_eq_zero, _root_.map_eq_zero_iff φ hinj]⟩

/-- **Idempotent rigidity**: every compatible ring endomorphism fixes every idempotent `e^2 = e`. -/
theorem IsCompatible.apply_of_isIdempotentElem {φ : R →+* R} (hφ : IsCompatible φ) {e : R}
    (he : IsIdempotentElem e) : φ e = e := by
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h1' : (1 - e) * φ e = 0 := (@hφ (1 - e) e).1 h1
  have h2' : e * φ (1 - e) = 0 := (@hφ e (1 - e)).1 h2
  rw [sub_mul, one_mul, sub_eq_zero] at h1'
  rw [map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at h2'
  exact h1'.trans h2'.symm

private lemma pow_mul_apply_mul_eq_zero_iff {φ : R →+* R} (hφ : IsCompatible φ) (y j : R) :
    ∀ (k : ℕ) (z : R), (y * j) ^ k * z = 0 ↔ (y * φ j) ^ k * z = 0
  | 0, z => by simp
  | k + 1, z =>
    calc
      (y * j) ^ (k + 1) * z = 0 ↔ (y * j) ^ k * (y * j * z) = 0 := by rw [pow_succ, mul_assoc]
      _ ↔ (y * φ j) ^ k * (y * j * z) = 0 := pow_mul_apply_mul_eq_zero_iff hφ y j k (y * j * z)
      _ ↔ ((y * φ j) ^ k * y) * j * z = 0 := by simp only [mul_assoc]
      _ ↔ ((y * φ j) ^ k * y) * φ j * z = 0 := hφ.mul_apply_mul_eq_zero_iff.symm
      _ ↔ (y * φ j) ^ (k + 1) * z = 0 := by rw [pow_succ]; simp only [mul_assoc]

/-- **Nilpotent Jacobson radical stability**: if `Ring.jacobson R` is nilpotent, then every
compatible ring endomorphism `φ : R →+* R` maps `Ring.jacobson R` into `Ring.jacobson R`. -/
theorem IsCompatible.map_mem_jacobson_of_isNilpotent {φ : R →+* R} (hφ : IsCompatible φ)
    (hJ : IsNilpotent (_root_.Ring.jacobson R)) {j : R} (hj : j ∈ _root_.Ring.jacobson R) :
    φ j ∈ _root_.Ring.jacobson R := by
  obtain ⟨N, hN⟩ := hJ
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨N, ?_⟩
  have hyj : (y * j) ^ N = 0 := by
    rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hN]
    exact Ideal.pow_mem_pow (Ideal.mul_mem_left (_root_.Ring.jacobson R) y hj) N
  have h0 : (y * j) ^ N * 1 = 0 := by rw [mul_one, hyj]
  simpa only [mul_one] using (pow_mul_apply_mul_eq_zero_iff hφ y j N 1).1 h0

end Ring

end RingHom

namespace Ring

/-- A monoid action `ω : S →* (R →+* R)` by ring endomorphisms makes `R` an *(S, ω)-compatible*
semiring/ring if `ω s` is compatible for every `s : S`. -/
@[expose]
def IsCompatibleAction {R S : Type*} [Semiring R] [Monoid S] (ω : S →* (R →+* R)) : Prop :=
  ∀ s : S, RingHom.IsCompatible (ω s)

/-- Unfolded definition of `PaperLib.Ring.IsCompatibleAction`. -/
theorem isCompatibleAction_def {R S : Type*} [Semiring R] [Monoid S] {ω : S →* (R →+* R)} :
    IsCompatibleAction ω ↔ ∀ s : S, RingHom.IsCompatible (ω s) := Iff.rfl

@[grind =] theorem isCompatibleAction_iff {R S : Type*} [Semiring R] [Monoid S]
    {ω : S →* (R →+* R)} :
    IsCompatibleAction ω ↔ ∀ (s : S) (a b : R), a * b = 0 ↔ a * ω s b = 0 := by
  simp [isCompatibleAction_def, RingHom.isCompatible_iff]

/-- The trivial monoid action `1 : S →* (R →+* R)` is compatible on every semiring `R`. -/
theorem isCompatibleAction_one (R S : Type*) [Semiring R] [Monoid S] :
    IsCompatibleAction (1 : S →* (R →+* R)) :=
  fun _ ↦ RingHom.isCompatible_one R

/-- Extracting compatibility of `ω s` from `PaperLib.Ring.IsCompatibleAction ω`. -/
theorem IsCompatibleAction.isCompatible {R S : Type*} [Semiring R] [Monoid S]
    {ω : S →* (R →+* R)} (hω : IsCompatibleAction ω) (s : S) : RingHom.IsCompatible (ω s) := hω s

/-- Under a compatible monoid action `ω`, nilpotent Jacobson radicals are stable under `ω s`. -/
theorem IsCompatibleAction.map_mem_jacobson_of_isNilpotent {R S : Type*} [Ring R] [Monoid S]
    {ω : S →* (R →+* R)} (hω : IsCompatibleAction ω) (hJ : IsNilpotent (_root_.Ring.jacobson R))
    (s : S) {j : R} (hj : j ∈ _root_.Ring.jacobson R) : ω s j ∈ _root_.Ring.jacobson R :=
  (hω s).map_mem_jacobson_of_isNilpotent hJ hj

end Ring

/-! ### Automorphism `ℤ`-power actions and concrete compatibility witnesses -/

namespace RingEquiv

section Semiring

variable {R : Type*} [Semiring R]

/-- The monoid homomorphism `Multiplicative ℤ →* (R →+* R)` induced by iterating a semiring
automorphism `α : R ≃+* R` along integer powers `n ↦ (α ^ n).toRingHom`. -/
@[expose]
def zpowersEndHom (α : R ≃+* R) : Multiplicative ℤ →* (R →+* R) where
  toFun x := (α ^ Multiplicative.toAdd x : R ≃+* R).toRingHom
  map_one' := by ext r; simp
  map_mul' x y := by
    ext r
    rw [toAdd_mul, zpow_add]
    rfl

/-- Unfolded definition of `PaperLib.RingEquiv.zpowersEndHom`. -/
theorem zpowersEndHom_def (α : R ≃+* R) (x : Multiplicative ℤ) :
    zpowersEndHom α x = (α ^ Multiplicative.toAdd x : R ≃+* R).toRingHom := rfl

@[simp, grind =] theorem zpowersEndHom_ofAdd (α : R ≃+* R) (n : ℤ) :
    zpowersEndHom α (Multiplicative.ofAdd n) = (α ^ n : R ≃+* R).toRingHom := rfl

/-- Evaluation of `PaperLib.RingEquiv.zpowersEndHom α` at `1 : Multiplicative ℤ`. -/
theorem zpowersEndHom_one (α : R ≃+* R) : zpowersEndHom α 1 = 1 := map_one _

/-- Evaluation of `PaperLib.RingEquiv.zpowersEndHom α` at `Multiplicative.ofAdd 1`. -/
theorem zpowersEndHom_ofAdd_one (α : R ≃+* R) :
    zpowersEndHom α (Multiplicative.ofAdd 1) = α.toRingHom := by
  simp

/-- Evaluation of `PaperLib.RingEquiv.zpowersEndHom α` at `Multiplicative.ofAdd (-1)`. -/
theorem zpowersEndHom_ofAdd_neg_one (α : R ≃+* R) :
    zpowersEndHom α (Multiplicative.ofAdd (-1)) = α.symm.toRingHom := by
  rw [zpowersEndHom_ofAdd, zpow_neg_one]; rfl

variable (R) in
@[simp, grind =] theorem zpowersEndHom_refl :
    zpowersEndHom (_root_.RingEquiv.refl R) = 1 := by
  refine MonoidHom.ext fun x ↦ _root_.RingHom.ext fun r ↦ ?_
  change ((1 : R ≃+* R) ^ Multiplicative.toAdd x) r = r
  rw [one_zpow, RingAut.one_apply]

/-- The inverse `α.symm` of a compatible ring automorphism `α : R ≃+* R` is compatible. -/
theorem isCompatible_symm {α : R ≃+* R} (hα : RingHom.IsCompatible (α : R →+* R)) :
    RingHom.IsCompatible (α.symm : R →+* R) := fun a b ↦
  calc
    a * b = 0 ↔ a * α (α.symm b) = 0 := by rw [α.apply_symm_apply]
    _ ↔ a * α.symm b = 0 := (@hα a (α.symm b)).symm

private lemma toRingHom_pow (β : R ≃+* R) :
    ∀ k : ℕ, ((β ^ k : R ≃+* R) : R →+* R) = (β : R →+* R) ^ k
  | 0 => by ext r; simp
  | k + 1 => by
    ext r
    rw [pow_succ, pow_succ, ← toRingHom_pow β k]
    rfl

/-- Every integer power `α ^ n` (`n : ℤ`) of a compatible ring automorphism `α` is compatible. -/
theorem isCompatible_zpow {α : R ≃+* R} (hα : RingHom.IsCompatible (α : R →+* R)) :
    ∀ n : ℤ, RingHom.IsCompatible ((α ^ n : R ≃+* R) : R →+* R)
  | Int.ofNat k => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, toRingHom_pow]
    exact hα.pow k
  | Int.negSucc k => by
    have hinv : (α ^ Int.negSucc k : R ≃+* R) = (α.symm : R ≃+* R) ^ (k + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [hinv, toRingHom_pow]
    exact (isCompatible_symm hα).pow (k + 1)

/-- For any compatible ring automorphism `α : R ≃+* R`, `PaperLib.RingEquiv.zpowersEndHom α`
defines a compatible `Multiplicative ℤ`-action on `R`. -/
theorem isCompatibleAction_zpowersEndHom {α : R ≃+* R} (hα : RingHom.IsCompatible (α : R →+* R)) :
    Ring.IsCompatibleAction (zpowersEndHom α) :=
  fun x ↦ isCompatible_zpow hα (Multiplicative.toAdd x)

end Semiring

end RingEquiv

namespace RingHom

/-- Complex conjugation `starRingEnd ℂ : ℂ →+* ℂ` is a compatible ring endomorphism. -/
theorem isCompatible_conj_complex : IsCompatible (starRingEnd ℂ) :=
  isCompatible_iff_injective_of_noZeroDivisors.2 (_root_.RingHom.injective (starRingEnd ℂ))

/-- Complex conjugation `starRingEnd ℂ` is a nontrivial (non-identity) compatible endomorphism. -/
theorem conj_complex_ne_id : starRingEnd ℂ ≠ _root_.RingHom.id ℂ := by
  intro h
  have hI : (starRingEnd ℂ) Complex.I = (_root_.RingHom.id ℂ) Complex.I :=
    DFunLike.congr_fun h Complex.I
  have him := congrArg Complex.im hI
  simp at him
  linarith

end RingHom

namespace RingEquiv

/-- Coordinate swap `RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ` is a ring automorphism that is *not*
compatible, witnessed at `a = (1, 0)` and `b = (0, 1)`. -/
theorem not_isCompatible_prodComm_rat :
    ¬ RingHom.IsCompatible ((_root_.RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ) := by
  intro hcompat
  have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by ext <;> simp
  have hswap := (@hcompat ((1 : ℚ), (0 : ℚ)) ((0 : ℚ), (1 : ℚ))).1 hmul
  have hfst : (1 : ℚ) = 0 := by simpa using congrArg Prod.fst hswap
  exact one_ne_zero hfst

end RingEquiv

/-! ### Embedding of skew monoid algebras and untwisted Hahn/Laurent/power series bridges -/

namespace MulSemiringAction

/-- Bundled monoid homomorphism `S →* (R →+* R)` associated to `[MulSemiringAction S R]`. -/
@[expose]
def toEndHom (S R : Type*) [Monoid S] [Semiring R] [MulSemiringAction S R] : S →* (R →+* R) where
  toFun := _root_.MulSemiringAction.toRingHom S R
  map_one' := _root_.RingHom.ext (one_smul S)
  map_mul' s t := _root_.RingHom.ext (mul_smul s t)

/-- Unfolded evaluation of `PaperLib.MulSemiringAction.toEndHom`. -/
@[simp, grind =] theorem toEndHom_apply {S R : Type*} [Monoid S] [Semiring R]
    [MulSemiringAction S R] (s : S) (r : R) : toEndHom S R s r = s • r := rfl

end MulSemiringAction

namespace SkewPowerSeries

section SkewMonoidAlgebraBridge

variable {R S : Type*} [Semiring R] [Monoid S] [PartialOrder S]
  [MulLeftStrictMono S] [MulRightStrictMono S] [MulSemiringAction S R]

/-- The canonical semiring/ring homomorphism embedding the skew monoid algebra
`SkewMonoidAlgebra R S` into `SkewPowerSeries R S (PaperLib.MulSemiringAction.toEndHom S R)`. -/
@[expose]
noncomputable def ofSkewMonoidAlgebra :
    SkewMonoidAlgebra R S →+* SkewPowerSeries R S (MulSemiringAction.toEndHom S R) where
  toFun f :=
    { coeff s := f.coeff s
      isPWO_support' :=
        f.coeff.support.finite_toSet.isPWO.mono fun _ hs ↦ Finsupp.mem_support_iff.2 hs }
  map_zero' := by ext; simp
  map_one' := by
    ext s
    classical
    by_cases hs : s = 1
    · subst hs; simp
    · simp [hs]
  map_add' _ _ := by ext s; simp
  map_mul' f g := by
    let φ : SkewMonoidAlgebra R S →+ SkewPowerSeries R S (MulSemiringAction.toEndHom S R) :=
      { toFun h :=
          { coeff s := h.coeff s
            isPWO_support' :=
              h.coeff.support.finite_toSet.isPWO.mono fun _ hs ↦ Finsupp.mem_support_iff.2 hs }
        map_zero' := by ext; simp
        map_add' _ _ := by ext s; simp }
    have hsingle (a : S) (r : R) :
        φ (SkewMonoidAlgebra.single a r) = single a r := by
      ext t
      change (SkewMonoidAlgebra.single a r).coeff t = _
      classical
      by_cases hta : t = a
      · subst hta; simp
      · simp [hta]
    change φ (f * g) = φ f * φ g
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
    | single a r =>
      induction g using SkewMonoidAlgebra.induction_on with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
      | single b r' =>
        rw [SkewMonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle, single_mul_single]
        rfl

@[simp, grind =] theorem coeff_ofSkewMonoidAlgebra (f : SkewMonoidAlgebra R S) (s : S) :
    (ofSkewMonoidAlgebra f).coeff s = f.coeff s := rfl

@[simp, grind =] theorem ofSkewMonoidAlgebra_single (s : S) (r : R) :
    ofSkewMonoidAlgebra (SkewMonoidAlgebra.single s r) =
      (single s r : SkewPowerSeries R S (MulSemiringAction.toEndHom S R)) := by
  ext t
  classical
  by_cases hts : t = s
  · subst hts; simp
  · simp [hts]

/-- The canonical homomorphism `PaperLib.SkewPowerSeries.ofSkewMonoidAlgebra` is injective. -/
theorem ofSkewMonoidAlgebra_injective :
    Function.Injective
      (ofSkewMonoidAlgebra :
        SkewMonoidAlgebra R S →+* SkewPowerSeries R S (MulSemiringAction.toEndHom S R)) := by
  intro f g hfg
  ext s
  rw [← coeff_ofSkewMonoidAlgebra f s, hfg, coeff_ofSkewMonoidAlgebra]

end SkewMonoidAlgebraBridge

section HahnBridge

variable {R Γ : Type*} [Semiring R] [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- Canonical ring isomorphism between the untwisted skew generalized power series ring
`SkewPowerSeries R (Multiplicative Γ) 1` and `HahnSeries Γ R` over any ordered cancellative
commutative additive monoid `Γ`. -/
@[expose]
noncomputable def untwistedEquivHahnSeries :
    SkewPowerSeries R (Multiplicative Γ) 1 ≃+* HahnSeries Γ R where
  toFun f :=
    { coeff g := f.coeff (Multiplicative.ofAdd g)
      isPWO_support' := by
        refine (f.isPWO_support.image_of_monotone fun _ _ hle ↦ hle).mono ?_
        intro g hg
        exact ⟨Multiplicative.ofAdd g, hg, rfl⟩ }
  invFun h :=
    { coeff s := h.coeff (Multiplicative.toAdd s)
      isPWO_support' := by
        refine (h.isPWO_support.image_of_monotone fun _ _ hle ↦ hle).mono ?_
        intro s hs
        exact ⟨Multiplicative.toAdd s, hs, rfl⟩ }
  left_inv f := by ext s; rfl
  right_inv h := by ext g; rfl
  map_add' f g := by ext γ; rfl
  map_mul' f g := by
    ext γ
    simp only [HahnSeries.coeff_mul, coeff_mul, MonoidHom.one_apply, _root_.RingHom.coe_one, id_eq]
    refine _root_.Finset.sum_nbij'
      (fun uv ↦ (Multiplicative.toAdd uv.1, Multiplicative.toAdd uv.2))
      (fun ab ↦ (Multiplicative.ofAdd ab.1, Multiplicative.ofAdd ab.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      rw [mem_mulAntidiagonal] at huv
      rw [_root_.Finset.mem_antidiagonal]
      exact ⟨huv.1, huv.2.1, by rw [← toAdd_mul, huv.2.2, toAdd_ofAdd]⟩
    · rintro ⟨a, b⟩ hab
      rw [_root_.Finset.mem_antidiagonal] at hab
      rw [mem_mulAntidiagonal]
      exact ⟨hab.1, hab.2.1, by rw [← ofAdd_add, hab.2.2]⟩
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl

@[simp, grind =] theorem untwistedEquivHahnSeries_apply_coeff
    (f : SkewPowerSeries R (Multiplicative Γ) 1) (g : Γ) :
    (untwistedEquivHahnSeries f).coeff g = f.coeff (Multiplicative.ofAdd g) := rfl

@[simp, grind =] theorem untwistedEquivHahnSeries_symm_apply_coeff
    (h : HahnSeries Γ R) (s : Multiplicative Γ) :
    (untwistedEquivHahnSeries.symm h).coeff s = h.coeff (Multiplicative.toAdd s) := rfl

@[simp, grind =] theorem untwistedEquivHahnSeries_single (g : Γ) (r : R) :
    untwistedEquivHahnSeries
        (single (Multiplicative.ofAdd g) r : SkewPowerSeries R (Multiplicative Γ) 1) =
      HahnSeries.single g r := by
  ext γ
  classical
  by_cases hγ : γ = g
  · subst hγ; simp
  · have hmul : Multiplicative.ofAdd γ ≠ Multiplicative.ofAdd g :=
      fun h ↦ hγ (Multiplicative.ofAdd.injective h)
    simp [hγ, hmul]

@[simp, grind =] theorem untwistedEquivHahnSeries_C (r : R) :
    untwistedEquivHahnSeries (C r : SkewPowerSeries R (Multiplicative Γ) 1) =
      HahnSeries.C r := by
  rw [C_apply, ← ofAdd_zero, untwistedEquivHahnSeries_single]
  rfl

end HahnBridge

section LaurentAndPowerSeriesBridges

variable {R : Type*} [Semiring R]

/-- Canonical ring isomorphism between untwisted `SkewPowerSeries R (Multiplicative ℤ) 1` and
`LaurentSeries R`. -/
@[expose]
noncomputable def untwistedIntEquivLaurentSeries :
    SkewPowerSeries R (Multiplicative ℤ) 1 ≃+* LaurentSeries R :=
  untwistedEquivHahnSeries

@[simp, grind =] theorem untwistedIntEquivLaurentSeries_apply_coeff
    (f : SkewPowerSeries R (Multiplicative ℤ) 1) (n : ℤ) :
    (untwistedIntEquivLaurentSeries f).coeff n = f.coeff (Multiplicative.ofAdd n) := rfl

@[simp, grind =] theorem untwistedIntEquivLaurentSeries_symm_apply_coeff
    (h : LaurentSeries R) (s : Multiplicative ℤ) :
    (untwistedIntEquivLaurentSeries.symm h).coeff s = h.coeff (Multiplicative.toAdd s) := rfl

/-- Canonical ring isomorphism between untwisted `SkewPowerSeries R (Multiplicative ℕ) 1` and
`PowerSeries R`. -/
@[expose]
noncomputable def untwistedNatEquivPowerSeries :
    SkewPowerSeries R (Multiplicative ℕ) 1 ≃+* PowerSeries R :=
  untwistedEquivHahnSeries.trans HahnSeries.toPowerSeries

@[simp, grind =] theorem coeff_untwistedNatEquivPowerSeries
    (f : SkewPowerSeries R (Multiplicative ℕ) 1) (n : ℕ) :
    PowerSeries.coeff n (untwistedNatEquivPowerSeries f) = f.coeff (Multiplicative.ofAdd n) := by
  simp [untwistedNatEquivPowerSeries]

@[simp, grind =] theorem untwistedNatEquivPowerSeries_symm_apply_coeff
    (p : PowerSeries R) (s : Multiplicative ℕ) :
    (untwistedNatEquivPowerSeries.symm p).coeff s =
      PowerSeries.coeff (Multiplicative.toAdd s) p := rfl

end LaurentAndPowerSeriesBridges

/-- Canonical ring isomorphism `SkewPowerSeries R S ω₁ ≃+* SkewPowerSeries R S ω₂` induced by an
equality `ω₁ = ω₂` of twisting homomorphisms. -/
@[expose]
noncomputable def congrTwist {R S : Type*} [Semiring R] [Monoid S] [PartialOrder S]
    [MulLeftStrictMono S] [MulRightStrictMono S] {ω₁ ω₂ : S →* (R →+* R)} (hω : ω₁ = ω₂) :
    SkewPowerSeries R S ω₁ ≃+* SkewPowerSeries R S ω₂ where
  toFun f := ⟨f.coeff, f.isPWO_support'⟩
  invFun g := ⟨g.coeff, g.isPWO_support'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by subst hω; rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem congrTwist_apply_coeff {R S : Type*} [Semiring R] [Monoid S]
    [PartialOrder S] [MulLeftStrictMono S] [MulRightStrictMono S] {ω₁ ω₂ : S →* (R →+* R)}
    (hω : ω₁ = ω₂) (f : SkewPowerSeries R S ω₁) (s : S) :
    (congrTwist hω f).coeff s = f.coeff s := rfl

@[simp, grind =] theorem congrTwist_symm_apply_coeff {R S : Type*} [Semiring R] [Monoid S]
    [PartialOrder S] [MulLeftStrictMono S] [MulRightStrictMono S] {ω₁ ω₂ : S →* (R →+* R)}
    (hω : ω₁ = ω₂) (g : SkewPowerSeries R S ω₂) (s : S) :
    ((congrTwist hω).symm g).coeff s = g.coeff s := rfl

end SkewPowerSeries

/-! ### Skew Malcev–Neumann series over strictly totally ordered monoids -/

/-- A *skew Malcev–Neumann series* `f ∈ R((S, ω, ≤))` over a semiring `R`, linearly ordered monoid
`S`, and twisting monoid homomorphism `ω : S →* (R →+* R)` is a coefficient map `S → R` whose
support is well-ordered (`Set.IsWF`) in `(S, ≤)`. -/
@[ext]
structure MalcevNeumannSeries (R S : Type*) [Semiring R] [Monoid S] [LinearOrder S]
    (ω : S →* (R →+* R)) where
  /-- The coefficient function `S → R` of a skew Malcev–Neumann series. -/
  coeff : S → R
  /-- The support `Function.support coeff` is well-founded (`Set.IsWF`) in `(S, ≤)`. -/
  isWF_support' : (Function.support coeff).IsWF

namespace MalcevNeumannSeries

section AdditiveSemiring

variable {R S : Type*} [Semiring R] [Monoid S] [LinearOrder S] {ω : S →* (R →+* R)}

/-- Two skew Malcev–Neumann series are equal when their coefficient functions agree. -/
theorem coeff_injective : Function.Injective (coeff : MalcevNeumannSeries R S ω → S → R) :=
  fun _ _ ↦ MalcevNeumannSeries.ext

@[simp, grind =] theorem coeff_inj {f g : MalcevNeumannSeries R S ω} :
    f.coeff = g.coeff ↔ f = g := coeff_injective.eq_iff

/-- The support `{s : S | f.coeff s ≠ 0}` of a skew Malcev–Neumann series `f`. -/
@[expose]
def support (f : MalcevNeumannSeries R S ω) : _root_.Set S := Function.support f.coeff

/-- Unfolded definition of `PaperLib.MalcevNeumannSeries.support`. -/
theorem support_def (f : MalcevNeumannSeries R S ω) : f.support = Function.support f.coeff := rfl

@[simp, grind =] theorem mem_support {f : MalcevNeumannSeries R S ω} {s : S} :
    s ∈ f.support ↔ f.coeff s ≠ 0 := Iff.rfl

/-- The support of any `f : MalcevNeumannSeries R S ω` is well-founded. -/
@[simp] theorem isWF_support (f : MalcevNeumannSeries R S ω) : f.support.IsWF := f.isWF_support'

/-- Since `S` is linearly ordered, the support of `f : MalcevNeumannSeries R S ω` is partially
well-ordered. -/
@[simp] theorem isPWO_support (f : MalcevNeumannSeries R S ω) : f.support.IsPWO :=
  f.isWF_support.isPWO

/-- Underlying coercion from `MalcevNeumannSeries R S ω` to `SkewPowerSeries R S ω` using
`Set.isPWO_iff_isWF` over a linear order. -/
@[expose]
def toSkewPowerSeries (f : MalcevNeumannSeries R S ω) : SkewPowerSeries R S ω :=
  ⟨f.coeff, f.isWF_support'.isPWO⟩

/-- Underlying inverse from `SkewPowerSeries R S ω` to `MalcevNeumannSeries R S ω`. -/
@[expose]
def ofSkewPowerSeries (g : SkewPowerSeries R S ω) : MalcevNeumannSeries R S ω :=
  ⟨g.coeff, g.isPWO_support'.isWF⟩

@[simp, grind =] theorem toSkewPowerSeries_coeff (f : MalcevNeumannSeries R S ω) (s : S) :
    (toSkewPowerSeries f).coeff s = f.coeff s := rfl

@[simp, grind =] theorem ofSkewPowerSeries_coeff (g : SkewPowerSeries R S ω) (s : S) :
    (ofSkewPowerSeries g).coeff s = g.coeff s := rfl

/-- `PaperLib.MalcevNeumannSeries.toSkewPowerSeries` is injective. -/
theorem toSkewPowerSeries_injective :
    Function.Injective (toSkewPowerSeries : MalcevNeumannSeries R S ω → SkewPowerSeries R S ω) :=
  fun _ _ h ↦ MalcevNeumannSeries.ext (congrArg SkewPowerSeries.coeff h)

/-- Zero element of `MalcevNeumannSeries R S ω`. -/
instance instZero : Zero (MalcevNeumannSeries R S ω) where
  zero := ofSkewPowerSeries 0

/-- Default inhabitant `0` of `MalcevNeumannSeries R S ω`. -/
instance instInhabited : Inhabited (MalcevNeumannSeries R S ω) := ⟨0⟩

/-- Subsingleton structure when `R` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (MalcevNeumannSeries R S ω) :=
  toSkewPowerSeries_injective.subsingleton

/-- Pointwise addition on `MalcevNeumannSeries R S ω`. -/
instance instAdd : Add (MalcevNeumannSeries R S ω) where
  add f g := ofSkewPowerSeries (f.toSkewPowerSeries + g.toSkewPowerSeries)

/-- Pointwise `ℕ`-scalar multiplication on `MalcevNeumannSeries R S ω`. -/
instance instSMulNat : SMul ℕ (MalcevNeumannSeries R S ω) where
  smul n f := ofSkewPowerSeries (n • f.toSkewPowerSeries)

/-- Monomial series `single s r` in `MalcevNeumannSeries R S ω`. -/
@[expose]
noncomputable def single (s : S) (r : R) : MalcevNeumannSeries R S ω :=
  ofSkewPowerSeries (SkewPowerSeries.single s r)

/-- Multiplicative identity `1 = single 1 1` in `MalcevNeumannSeries R S ω`. -/
noncomputable instance instOne : One (MalcevNeumannSeries R S ω) where
  one := ofSkewPowerSeries 1

/-- Canonical `ℕ`-cast on `MalcevNeumannSeries R S ω`. -/
noncomputable instance instNatCast : NatCast (MalcevNeumannSeries R S ω) where
  natCast n := ofSkewPowerSeries n

@[simp, grind =] theorem coeff_zero (s : S) : (0 : MalcevNeumannSeries R S ω).coeff s = 0 := rfl

@[simp, grind =] theorem coeff_add (f g : MalcevNeumannSeries R S ω) (s : S) :
    (f + g).coeff s = f.coeff s + g.coeff s := rfl

@[simp, grind =] theorem coeff_nsmul (n : ℕ) (f : MalcevNeumannSeries R S ω) (s : S) :
    (n • f).coeff s = n • f.coeff s := rfl

@[simp, grind =] theorem coeff_single_same (s : S) (r : R) :
    (single s r : MalcevNeumannSeries R S ω).coeff s = r :=
  SkewPowerSeries.coeff_single_same (ω := ω) s r

@[simp, grind =] theorem coeff_single_of_ne {s t : S} (h : t ≠ s) (r : R) :
    (single s r : MalcevNeumannSeries R S ω).coeff t = 0 :=
  SkewPowerSeries.coeff_single_of_ne (ω := ω) h r

/-- Pointwise commutative additive monoid structure on `MalcevNeumannSeries R S ω`. -/
instance instAddCommMonoid : AddCommMonoid (MalcevNeumannSeries R S ω) :=
  toSkewPowerSeries_injective.addCommMonoid _ (rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end AdditiveSemiring

section AdditiveRing

variable {R S : Type*} [Ring R] [Monoid S] [LinearOrder S] {ω : S →* (R →+* R)}

/-- Pointwise negation on `MalcevNeumannSeries R S ω` when `R` is a ring. -/
instance instNeg : Neg (MalcevNeumannSeries R S ω) where
  neg f := ofSkewPowerSeries (-f.toSkewPowerSeries)

/-- Pointwise subtraction on `MalcevNeumannSeries R S ω` when `R` is a ring. -/
instance instSub : Sub (MalcevNeumannSeries R S ω) where
  sub f g := ofSkewPowerSeries (f.toSkewPowerSeries - g.toSkewPowerSeries)

/-- Pointwise `ℤ`-scalar multiplication on `MalcevNeumannSeries R S ω` when `R` is a ring. -/
instance instSMulInt : SMul ℤ (MalcevNeumannSeries R S ω) where
  smul z f := ofSkewPowerSeries (z • f.toSkewPowerSeries)

/-- Canonical `ℤ`-cast on `MalcevNeumannSeries R S ω` when `R` is a ring. -/
noncomputable instance instIntCast : IntCast (MalcevNeumannSeries R S ω) where
  intCast z := ofSkewPowerSeries z

@[simp, grind =] theorem coeff_neg (f : MalcevNeumannSeries R S ω) (s : S) :
    (-f).coeff s = -f.coeff s := rfl

@[simp, grind =] theorem coeff_sub (f g : MalcevNeumannSeries R S ω) (s : S) :
    (f - g).coeff s = f.coeff s - g.coeff s := rfl

@[simp, grind =] theorem coeff_zsmul (z : ℤ) (f : MalcevNeumannSeries R S ω) (s : S) :
    (z • f).coeff s = z • f.coeff s := rfl

/-- Pointwise commutative additive group structure on `MalcevNeumannSeries R S ω` when `R` is a
ring. -/
instance instAddCommGroup : AddCommGroup (MalcevNeumannSeries R S ω) :=
  toSkewPowerSeries_injective.addCommGroup _ (rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end AdditiveRing

section ConvolutionSemiring

variable {R S : Type*} [Semiring R] [Monoid S] [LinearOrder S]
  [MulLeftStrictMono S] [MulRightStrictMono S] {ω : S →* (R →+* R)}

/-- Twisted convolution multiplication on `MalcevNeumannSeries R S ω`. -/
noncomputable instance instMul : Mul (MalcevNeumannSeries R S ω) where
  mul f g := ofSkewPowerSeries (f.toSkewPowerSeries * g.toSkewPowerSeries)

/-- Natural-number power operation on `MalcevNeumannSeries R S ω`. -/
noncomputable instance instPowNat : Pow (MalcevNeumannSeries R S ω) ℕ where
  pow f n := ofSkewPowerSeries (f.toSkewPowerSeries ^ n)

/-- Associative unital semiring structure on `MalcevNeumannSeries R S ω` over a strictly totally
ordered monoid `S`. -/
noncomputable instance instSemiring : Semiring (MalcevNeumannSeries R S ω) :=
  toSkewPowerSeries_injective.semiring _ (rfl) (rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl

/-- Canonical ring isomorphism between `MalcevNeumannSeries R S ω` and `SkewPowerSeries R S ω` over
any strictly totally ordered monoid `S`. -/
@[expose]
noncomputable def equivSkewPowerSeries :
    MalcevNeumannSeries R S ω ≃+* SkewPowerSeries R S ω where
  toFun := toSkewPowerSeries
  invFun := ofSkewPowerSeries
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem equivSkewPowerSeries_apply_coeff
    (f : MalcevNeumannSeries R S ω) (s : S) :
    (equivSkewPowerSeries f).coeff s = f.coeff s := rfl

@[simp, grind =] theorem equivSkewPowerSeries_symm_apply_coeff
    (g : SkewPowerSeries R S ω) (s : S) :
    (equivSkewPowerSeries.symm g).coeff s = g.coeff s := rfl

/-- Canonical constant-series homomorphism `C : R →+* MalcevNeumannSeries R S ω`. -/
@[expose]
noncomputable def C : R →+* MalcevNeumannSeries R S ω :=
  equivSkewPowerSeries.symm.toRingHom.comp SkewPowerSeries.C

/-- Canonical monoid homomorphism `monomialOne : S →* MalcevNeumannSeries R S ω`. -/
@[expose]
noncomputable def monomialOne : S →* MalcevNeumannSeries R S ω :=
  equivSkewPowerSeries.symm.toMonoidHom.comp SkewPowerSeries.monomialOne

@[simp, grind =] theorem equivSkewPowerSeries_C (r : R) :
    equivSkewPowerSeries (C r : MalcevNeumannSeries R S ω) = SkewPowerSeries.C r := by
  ext s; rfl

@[simp, grind =] theorem equivSkewPowerSeries_monomialOne (s : S) :
    equivSkewPowerSeries (monomialOne s : MalcevNeumannSeries R S ω) =
      SkewPowerSeries.monomialOne s := by
  ext t; rfl

/-- Skew commutation law `monomialOne s * C r = C (ω s r) * monomialOne s` in
`MalcevNeumannSeries R S ω`. -/
theorem monomialOne_mul_C (s : S) (r : R) :
    (monomialOne s : MalcevNeumannSeries R S ω) * C r = C (ω s r) * monomialOne s :=
  equivSkewPowerSeries.injective (by simp [SkewPowerSeries.monomialOne_mul_C])

end ConvolutionSemiring

section ConvolutionRing

variable {R S : Type*} [Ring R] [Monoid S] [LinearOrder S]
  [MulLeftStrictMono S] [MulRightStrictMono S] {ω : S →* (R →+* R)}

/-- Associative unital ring structure on `MalcevNeumannSeries R S ω` when `R` is a ring. -/
noncomputable instance instRing : Ring (MalcevNeumannSeries R S ω) :=
  toSkewPowerSeries_injective.ring _ (rfl) (rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

end ConvolutionRing

end MalcevNeumannSeries

/-! ### Skew Laurent series over `Multiplicative ℤ` -/

/-- The *skew Laurent series* semiring/ring `R[[x, x⁻¹; α]]` attached to a semiring/ring
automorphism `α : R ≃+* R`, realized as
`PaperLib.SkewPowerSeries R (Multiplicative ℤ) (PaperLib.RingEquiv.zpowersEndHom α)`. -/
abbrev SkewLaurentSeries (R : Type*) [Semiring R] (α : R ≃+* R) : Type _ :=
  SkewPowerSeries R (Multiplicative ℤ) (RingEquiv.zpowersEndHom α)

namespace SkewLaurentSeries

section Semiring

variable {R : Type*} [Semiring R] {α : R ≃+* R}

/-- The canonical indeterminate `X = monomialOne (Multiplicative.ofAdd 1)` of
`SkewLaurentSeries R α`. -/
@[expose]
noncomputable def X : SkewLaurentSeries R α :=
  SkewPowerSeries.monomialOne (Multiplicative.ofAdd 1)

/-- Unfolded definition of `PaperLib.SkewLaurentSeries.X`. -/
theorem X_def :
    (X : SkewLaurentSeries R α) = SkewPowerSeries.monomialOne (Multiplicative.ofAdd 1) := rfl

/-- The explicit inverse `XInv = monomialOne (Multiplicative.ofAdd (-1))` of `X` in
`SkewLaurentSeries R α`. -/
@[expose]
noncomputable def XInv : SkewLaurentSeries R α :=
  SkewPowerSeries.monomialOne (Multiplicative.ofAdd (-1))

/-- Unfolded definition of `PaperLib.SkewLaurentSeries.XInv`. -/
theorem XInv_def :
    (XInv : SkewLaurentSeries R α) = SkewPowerSeries.monomialOne (Multiplicative.ofAdd (-1)) := rfl

@[simp, grind =] theorem X_mul_XInv : (X : SkewLaurentSeries R α) * XInv = 1 := by
  rw [X_def, XInv_def, ← map_mul, ← ofAdd_add]
  simp

@[simp, grind =] theorem XInv_mul_X : (XInv : SkewLaurentSeries R α) * X = 1 := by
  rw [X_def, XInv_def, ← map_mul, ← ofAdd_add]
  simp

/-- The indeterminate `X` as a bundled unit of `SkewLaurentSeries R α`. -/
@[expose]
noncomputable def XUnit : (SkewLaurentSeries R α)ˣ where
  val := X
  inv := XInv
  val_inv := X_mul_XInv
  inv_val := XInv_mul_X

/-- The indeterminate `X` is a two-sided unit in `SkewLaurentSeries R α`. -/
theorem isUnit_X : IsUnit (X : SkewLaurentSeries R α) := XUnit.isUnit

/-- For every integer `n : ℤ`, `(XUnit ^ n).val = monomialOne (Multiplicative.ofAdd n)`. -/
@[simp, grind =] theorem XUnit_zpow_val (n : ℤ) :
    ((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val =
      SkewPowerSeries.monomialOne (Multiplicative.ofAdd n) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ, ofAdd_add, map_mul]
      rfl
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    induction k with
    | zero =>
      change XInv ^ 1 = SkewPowerSeries.monomialOne (Multiplicative.ofAdd (-1))
      rw [pow_one, XInv_def]
    | succ k ih =>
      change XInv ^ (k + 1 + 1) =
        SkewPowerSeries.monomialOne (Multiplicative.ofAdd (-(↑k + 1 + 1 : ℤ)))
      rw [pow_succ _ (k + 1)]
      have hih : XInv ^ (k + 1) =
          SkewPowerSeries.monomialOne (Multiplicative.ofAdd (Int.negSucc k)) := ih
      rw [hih, XInv_def, ← map_mul, ← ofAdd_add]
      congr 2

/-- Generator skew commutation identity `X * C r = C (α r) * X` in `SkewLaurentSeries R α`. -/
theorem X_mul_C (r : R) :
    (X : SkewLaurentSeries R α) * SkewPowerSeries.C r = SkewPowerSeries.C (α r) * X := by
  rw [X_def, SkewPowerSeries.monomialOne_mul_C, RingEquiv.zpowersEndHom_ofAdd, zpow_one]
  rfl

/-- Iterated skew commutation identity `(XUnit ^ n) * C r = C ((α ^ n) r) * (XUnit ^ n)`. -/
theorem XUnit_zpow_mul_C (n : ℤ) (r : R) :
    ((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val * SkewPowerSeries.C r =
      SkewPowerSeries.C ((α ^ n) r) * ((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val := by
  rw [XUnit_zpow_val, SkewPowerSeries.monomialOne_mul_C, RingEquiv.zpowersEndHom_ofAdd]
  rfl

/-- Monomial factorization `C r * (XUnit ^ n) = single (Multiplicative.ofAdd n) r`. -/
theorem C_mul_XUnit_zpow (r : R) (n : ℤ) :
    SkewPowerSeries.C r * ((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val =
      SkewPowerSeries.single (Multiplicative.ofAdd n) r := by
  rw [XUnit_zpow_val, SkewPowerSeries.C_mul_monomialOne]

variable (R) in
/-- Canonical ring isomorphism between the untwisted skew Laurent series ring
`SkewLaurentSeries R (RingEquiv.refl R)` and `HahnSeries ℤ R`. -/
@[expose]
noncomputable def reflEquivHahnSeries :
    SkewLaurentSeries R (_root_.RingEquiv.refl R) ≃+* HahnSeries ℤ R :=
  (SkewPowerSeries.congrTwist (RingEquiv.zpowersEndHom_refl R)).trans
    SkewPowerSeries.untwistedEquivHahnSeries

@[simp, grind =] theorem reflEquivHahnSeries_apply_coeff
    (f : SkewLaurentSeries R (_root_.RingEquiv.refl R)) (n : ℤ) :
    (reflEquivHahnSeries R f).coeff n = f.coeff (Multiplicative.ofAdd n) := rfl

@[simp, grind =] theorem reflEquivHahnSeries_symm_apply_coeff
    (h : HahnSeries ℤ R) (s : Multiplicative ℤ) :
    ((reflEquivHahnSeries R).symm h).coeff s = h.coeff (Multiplicative.toAdd s) := rfl

@[simp, grind =] theorem reflEquivHahnSeries_C (r : R) :
    reflEquivHahnSeries R (SkewPowerSeries.C r) = HahnSeries.C r := by
  ext n
  classical
  by_cases hn : n = 0
  · subst hn; simp
  · have hmul : Multiplicative.ofAdd n ≠ 1 := fun h ↦ hn (ofAdd_eq_one.1 h)
    simp [hn, hmul]

@[simp, grind =] theorem reflEquivHahnSeries_X :
    reflEquivHahnSeries R (X : SkewLaurentSeries R (_root_.RingEquiv.refl R)) =
      HahnSeries.single 1 1 := by
  ext n
  classical
  by_cases hn : n = 1
  · subst hn; simp [X_def]
  · have hmul : Multiplicative.ofAdd n ≠ Multiplicative.ofAdd 1 :=
      fun h ↦ hn (Multiplicative.ofAdd.injective h)
    simp [X_def, hn, hmul]

variable (R) in
/-- Canonical ring isomorphism between `SkewLaurentSeries R (RingEquiv.refl R)` and
`LaurentSeries R`. -/
@[expose]
noncomputable def reflEquivLaurentSeries :
    SkewLaurentSeries R (_root_.RingEquiv.refl R) ≃+* LaurentSeries R :=
  reflEquivHahnSeries R

end Semiring

end SkewLaurentSeries

end PaperLib
