/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Bivariate Laurent Polynomials, Signed Monomials, and Specializations

This module develops bivariate Laurent polynomials `BivariateLaurent S := S[T;T⁻¹][T;T⁻¹]` over a
commutative semiring `S`, realized canonically as iterated univariate Laurent polynomials over `S`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LaurentPolynomial.BivariateLaurent`, `PaperLib.LaurentPolynomial.varX`,
  `PaperLib.LaurentPolynomial.varY`, `PaperLib.LaurentPolynomial.monomial`,
  `PaperLib.LaurentPolynomial.varXUnit`, `PaperLib.LaurentPolynomial.varYUnit`,
  `PaperLib.LaurentPolynomial.monomialUnit`: canonical bivariate Laurent polynomial ring,
  coordinate generators `x` and `y`, monomials `x ^ l * y ^ m`, and unit embeddings.
* `PaperLib.LaurentPolynomial.IsSignedMonomial`,
  `PaperLib.LaurentPolynomial.AssociatedSignedMonomial`: signed monomials `± x ^ l * y ^ m` and
  signed-monomial equivalence `p ≐ q`.
* `PaperLib.LaurentPolynomial.evalTwo`, `PaperLib.LaurentPolynomial.evalTwoAlgHom`,
  `PaperLib.LaurentPolynomial.evalOneOne`, `PaperLib.LaurentPolynomial.swapXY`,
  `PaperLib.LaurentPolynomial.diagProduct`, `PaperLib.LaurentPolynomial.substXOne`: universal
  evaluation at target units and canonical specializations `(1, 1)`, `(y, x)`, `(t, t)`, and
  `(1, t)`.

## Main results

* `PaperLib.LaurentPolynomial.monomial_inj`, `PaperLib.LaurentPolynomial.bivariate_induction_on`,
  `PaperLib.LaurentPolynomial.AssociatedSignedMonomial.equivalence`: monomial arithmetic,
  injectivity, additive induction, and signed-monomial equivalence bridges.
* `PaperLib.LaurentPolynomial.uniqueFactorizationMonoid_laurentPolynomial`,
  `PaperLib.LaurentPolynomial.uniqueFactorizationMonoid_bivariateLaurent`,
  `PaperLib.LaurentPolynomial.isUnit_bivariateLaurent_iff`,
  `PaperLib.LaurentPolynomial.isUnit_bivariateLaurent_int_iff`,
  `PaperLib.LaurentPolynomial.associatedSignedMonomial_iff_associated`: unique factorization and
  unit classification over integral domains and `ℤ`.
* `PaperLib.LaurentPolynomial.bivariate_ringHom_ext`, `PaperLib.LaurentPolynomial.evalTwo_unique`,
  `PaperLib.LaurentPolynomial.hom_evalTwo`, `PaperLib.LaurentPolynomial.bivariate_algHom_ext`,
  `PaperLib.LaurentPolynomial.diagProduct_swapXY`,
  `PaperLib.LaurentPolynomial.substXOne_surjective`: universal property, swap symmetry, and
  surjectivity of coordinate specialization.
* `PaperLib.LaurentPolynomial.not_isUnit_one_add_varX_mul_varY`,
  `PaperLib.LaurentPolynomial.not_isUnit_one_add_varX_mul_varY_int`: nontrivial unit and
  signed-monomial witnesses over integral domains and `ℤ`.

## References

* Serge Lang, *Algebra*, Revised 3rd ed., Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  DOI `10.1007/978-1-4612-5350-1`.
* David A. Cox, John Little, and Donal O'Shea, *Ideals, Varieties, and Algorithms*, Springer,
  1997, DOI `10.1007/978-1-4757-2693-0`.
* Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky, *Discriminants, Resultants,
  and Multidimensional Determinants*, Birkhäuser, 1994, DOI `10.1007/978-0-8176-4771-1`.
* J. J. Duistermaat and Wilberd van der Kallen, *Constant terms in powers of a Laurent
  polynomial*, Indagationes Mathematicae, 1998, DOI `10.1016/s0019-3577(98)80020-7`.
-/

public section

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

section Carrier

/-- The ring of bivariate Laurent polynomials `S[x, x⁻¹, y, y⁻¹]` over a commutative semiring `S`,
realized canonically as iterated univariate Laurent polynomials `S[T;T⁻¹][T;T⁻¹]`. -/
abbrev BivariateLaurent (S : Type*) [CommSemiring S] :=
  _root_.LaurentPolynomial (_root_.LaurentPolynomial S)

/-- The first indeterminate `x = C (T 1)` in `BivariateLaurent S`. -/
noncomputable def varX (S : Type*) [CommSemiring S] : BivariateLaurent S :=
  C (T 1)

/-- The second indeterminate `y = T 1` in `BivariateLaurent S`. -/
noncomputable def varY (S : Type*) [CommSemiring S] : BivariateLaurent S :=
  T 1

/-- The bivariate Laurent monomial `x ^ l * y ^ m` in `BivariateLaurent S`. -/
noncomputable def monomial (S : Type*) [CommSemiring S] (l m : ℤ) : BivariateLaurent S :=
  C (T l) * T m

/-- Unfolding equation for `PaperLib.LaurentPolynomial.varX`. -/
theorem varX_def (S : Type*) [CommSemiring S] : varX S = C (T 1) := by rfl

/-- Unfolding equation for `PaperLib.LaurentPolynomial.varY`. -/
theorem varY_def (S : Type*) [CommSemiring S] : varY S = T 1 := by rfl

/-- Unfolding equation for `PaperLib.LaurentPolynomial.monomial`. -/
theorem monomial_def (S : Type*) [CommSemiring S] (l m : ℤ) :
    monomial S l m = C (T l) * T m := by rfl

/-- The first indeterminate `x` as a unit of `BivariateLaurent S`. -/
noncomputable def varXUnit (S : Type*) [CommSemiring S] : (BivariateLaurent S)ˣ :=
  Units.map (C : _root_.LaurentPolynomial S →+* BivariateLaurent S).toMonoidHom
    (unitOfInvertible (T 1))

/-- The second indeterminate `y` as a unit of `BivariateLaurent S`. -/
noncomputable def varYUnit (S : Type*) [CommSemiring S] : (BivariateLaurent S)ˣ :=
  unitOfInvertible (T 1)

/-- The bivariate Laurent monomial `x ^ l * y ^ m` as a unit of `BivariateLaurent S`. -/
noncomputable def monomialUnit (S : Type*) [CommSemiring S] (l m : ℤ) : (BivariateLaurent S)ˣ :=
  varXUnit S ^ l * varYUnit S ^ m

/-- Unfolding equation for `PaperLib.LaurentPolynomial.varXUnit`. -/
theorem varXUnit_def (S : Type*) [CommSemiring S] :
    varXUnit S = Units.map (C : _root_.LaurentPolynomial S →+* BivariateLaurent S).toMonoidHom
      (unitOfInvertible (T 1)) := by rfl

/-- Unfolding equation for `PaperLib.LaurentPolynomial.varYUnit`. -/
theorem varYUnit_def (S : Type*) [CommSemiring S] :
    varYUnit S = unitOfInvertible (T 1) := by rfl

/-- Unfolding equation for `PaperLib.LaurentPolynomial.monomialUnit`. -/
theorem monomialUnit_def (S : Type*) [CommSemiring S] (l m : ℤ) :
    monomialUnit S l m = varXUnit S ^ l * varYUnit S ^ m := by rfl

private lemma unitOfInvertible_T_one_inv_val {R : Type*} [Semiring R] :
    (((unitOfInvertible (T (R := R) 1))⁻¹ : (_root_.LaurentPolynomial R)ˣ) :
      _root_.LaurentPolynomial R) = T (-1) := by
  have h : (T (R := R) 1) * T (-1) = 1 := by rw [← T_add]; simp
  have h' : (T (R := R) (-1)) * T 1 = 1 := by rw [← T_add]; simp
  have hinv : ((unitOfInvertible (T (R := R) 1))⁻¹ : (_root_.LaurentPolynomial R)ˣ) =
      ⟨T (-1), T 1, h', h⟩ :=
    inv_eq_of_mul_eq_one_right (Units.ext h)
  exact congrArg Units.val hinv

private lemma unitOfInvertible_T_one_zpow_val {R : Type*} [Semiring R] (n : ℤ) :
    ((unitOfInvertible (T (R := R) 1) ^ n : (_root_.LaurentPolynomial R)ˣ) :
      _root_.LaurentPolynomial R) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_unitOfInvertible, ← T_add]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih,
      unitOfInvertible_T_one_inv_val, ← T_add]

variable {S : Type*} [CommSemiring S]

@[simp, grind =]
theorem monomial_zero_zero : monomial S 0 0 = 1 := by simp [monomial_def]

@[simp, grind =]
theorem monomial_one_zero : monomial S 1 0 = varX S := by simp [monomial_def, varX_def]

@[simp, grind =]
theorem monomial_zero_one : monomial S 0 1 = varY S := by simp [monomial_def, varY_def]

@[simp, grind =]
theorem monomial_mul_monomial (l₁ m₁ l₂ m₂ : ℤ) :
    monomial S l₁ m₁ * monomial S l₂ m₂ = monomial S (l₁ + l₂) (m₁ + m₂) := by
  simp only [monomial_def, T_add, map_mul]
  ring

@[simp, grind =]
theorem monomial_pow (l m : ℤ) (n : ℕ) : monomial S l m ^ n = monomial S (n * l) (n * m) := by
  simp [monomial_def, mul_pow, ← map_pow]

@[simp, grind =]
theorem varX_pow (n : ℕ) : varX S ^ n = monomial S n 0 := by
  simp [varX_def, monomial_def, ← map_pow]

@[simp, grind =]
theorem varY_pow (n : ℕ) : varY S ^ n = monomial S 0 n := by simp [varY_def, monomial_def]

/-- Product of the two coordinate indeterminates `x * y = monomial S 1 1`. -/
theorem varX_mul_varY : varX S * varY S = monomial S 1 1 := by rfl

/-- Commuted product of the two coordinate indeterminates `y * x = monomial S 1 1`. -/
theorem varY_mul_varX : varY S * varX S = monomial S 1 1 := by
  rw [mul_comm, varX_mul_varY]

@[simp, grind =]
theorem varXUnit_val : ((varXUnit S : (BivariateLaurent S)ˣ) : BivariateLaurent S) = varX S := by
  simp [varXUnit, varX_def]

@[simp, grind =]
theorem varXUnit_inv_val :
    (((varXUnit S)⁻¹ : (BivariateLaurent S)ˣ) : BivariateLaurent S) = monomial S (-1) 0 := by
  rw [varXUnit_def, ← map_inv, Units.coe_map]
  change C (((unitOfInvertible (T (R := S) 1))⁻¹ : (_root_.LaurentPolynomial S)ˣ) :
    _root_.LaurentPolynomial S) = monomial S (-1) 0
  rw [unitOfInvertible_T_one_inv_val, monomial_def, T_zero, mul_one]

@[simp, grind =]
theorem varXUnit_zpow_val (l : ℤ) :
    ((varXUnit S ^ l : (BivariateLaurent S)ˣ) : BivariateLaurent S) = monomial S l 0 := by
  rw [varXUnit_def, ← map_zpow, Units.coe_map]
  change C ((unitOfInvertible (T (R := S) 1) ^ l : (_root_.LaurentPolynomial S)ˣ) :
    _root_.LaurentPolynomial S) = monomial S l 0
  rw [unitOfInvertible_T_one_zpow_val, monomial_def, T_zero, mul_one]

@[simp, grind =]
theorem varYUnit_val : ((varYUnit S : (BivariateLaurent S)ˣ) : BivariateLaurent S) = varY S := by
  simp [varYUnit, varY_def]

@[simp, grind =]
theorem varYUnit_inv_val :
    (((varYUnit S)⁻¹ : (BivariateLaurent S)ˣ) : BivariateLaurent S) = monomial S 0 (-1) := by
  rw [varYUnit_def, unitOfInvertible_T_one_inv_val, monomial_def, T_zero, map_one, one_mul]

@[simp, grind =]
theorem varYUnit_zpow_val (m : ℤ) :
    ((varYUnit S ^ m : (BivariateLaurent S)ˣ) : BivariateLaurent S) = monomial S 0 m := by
  rw [varYUnit_def, unitOfInvertible_T_one_zpow_val, monomial_def, T_zero, map_one, one_mul]

@[simp, grind =]
theorem monomialUnit_val (l m : ℤ) :
    ((monomialUnit S l m : (BivariateLaurent S)ˣ) : BivariateLaurent S) = monomial S l m := by
  simp [monomialUnit, monomial_def]

@[simp, grind =]
theorem monomialUnit_inv (l m : ℤ) : (monomialUnit S l m)⁻¹ = monomialUnit S (-l) (-m) :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp))

@[simp, grind =]
theorem monomialUnit_mul (l₁ m₁ l₂ m₂ : ℤ) :
    monomialUnit S l₁ m₁ * monomialUnit S l₂ m₂ = monomialUnit S (l₁ + l₂) (m₁ + m₂) :=
  Units.ext (by simp)

@[simp, grind =]
theorem monomialUnit_zpow (l m k : ℤ) :
    monomialUnit S l m ^ k = monomialUnit S (k * l) (k * m) := by
  induction k using Int.induction_on with
  | zero => exact Units.ext (by simp)
  | succ n ih =>
    rw [zpow_add_one, ih, monomialUnit_mul]
    exact congrArg₂ (monomialUnit S) (by ring) (by ring)
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, monomialUnit_inv, monomialUnit_mul]
    exact congrArg₂ (monomialUnit S) (by ring) (by ring)

variable (S) in
/-- The first coordinate generator `varX S` is a unit in `BivariateLaurent S`. -/
@[simp] theorem isUnit_varX : IsUnit (varX S) := ⟨varXUnit S, varXUnit_val⟩

variable (S) in
/-- The second coordinate generator `varY S` is a unit in `BivariateLaurent S`. -/
@[simp] theorem isUnit_varY : IsUnit (varY S) := ⟨varYUnit S, varYUnit_val⟩

variable (S) in
/-- Every bivariate Laurent monomial `monomial S l m` is a unit in `BivariateLaurent S`. -/
@[simp] theorem isUnit_monomial (l m : ℤ) : IsUnit (monomial S l m) :=
  ⟨monomialUnit S l m, monomialUnit_val l m⟩

@[simp, grind =]
theorem coeff_varX (k : ℤ) :
    (varX S).coeff k = if k = 0 then (T 1 : _root_.LaurentPolynomial S) else 0 := by
  simp [varX_def]

@[simp, grind =]
theorem coeff_varY (k : ℤ) :
    (varY S).coeff k = if 1 = k then (1 : _root_.LaurentPolynomial S) else 0 := by
  rw [varY_def, T_apply]
  exact if_congr eq_comm rfl rfl

@[simp, grind =]
theorem coeff_monomial (l m k : ℤ) :
    (monomial S l m).coeff k =
      if m = k then (T l : _root_.LaurentPolynomial S) else 0 := by
  rw [monomial_def, coeff_C_mul_T]

/-- Coefficient formula for a scaled bivariate monomial `C (C s) * monomial S l m`. -/
theorem coeff_coeff_C_C_mul_monomial (s : S) (l m j k : ℤ) :
    ((C (C s) * monomial S l m).coeff k).coeff j = if m = k ∧ l = j then s else 0 := by
  rw [monomial_def, ← mul_assoc, ← map_mul, coeff_C_mul_T]
  by_cases hmk : m = k
  · simp only [hmk, ↓reduceIte, true_and, coeff_C_mul_T]
  · simp [hmk]

/-- Coefficient formula for a bivariate monomial `monomial S l m`. -/
theorem coeff_coeff_monomial (l m j k : ℤ) :
    ((monomial S l m).coeff k).coeff j = if m = k ∧ l = j then (1 : S) else 0 := by
  simpa using coeff_coeff_C_C_mul_monomial (1 : S) l m j k

/-- Extensionality for bivariate Laurent polynomials by `(l, m)`-coefficients. -/
theorem bivariate_ext {p q : BivariateLaurent S}
    (h : ∀ l m : ℤ, (p.coeff m).coeff l = (q.coeff m).coeff l) : p = q := by
  ext m l
  exact h l m

/-- Monomial injectivity over any nontrivial commutative semiring. -/
theorem monomial_inj [Nontrivial S] {l₁ m₁ l₂ m₂ : ℤ} :
    monomial S l₁ m₁ = monomial S l₂ m₂ ↔ l₁ = l₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hc := congr_arg (fun p : BivariateLaurent S ↦ (p.coeff m₁).coeff l₁) h
  simp only [coeff_coeff_monomial, and_self, ↓reduceIte] at hc
  by_contra hne
  have h0 : (if m₂ = m₁ ∧ l₂ = l₁ then (1 : S) else 0) = 0 :=
    ite_eq_right_iff.mpr fun hm ↦ absurd ⟨hm.2.symm, hm.1.symm⟩ hne
  exact one_ne_zero (hc.trans h0)

/-- Over a nontrivial commutative semiring, `varX S ≠ varY S`. -/
theorem varX_ne_varY [Nontrivial S] : varX S ≠ varY S := by
  intro h
  rw [← monomial_one_zero, ← monomial_zero_one, monomial_inj] at h
  omega

/-- Every bivariate Laurent polynomial is generated additively by elements of the form
`C (C s) * monomial S l m`. -/
@[elab_as_elim]
protected theorem bivariate_induction_on {motive : BivariateLaurent S → Prop}
    (p : BivariateLaurent S)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (C_C_mul_monomial : ∀ (l m : ℤ) (s : S), motive (C (C s) * monomial S l m)) :
    motive p := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add p q hp hq
  | C_mul_T m a =>
    induction a using _root_.LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, add_mul]; exact add _ _ ha hb
    | C_mul_T l s => rw [map_mul, mul_assoc]; exact C_C_mul_monomial l m s

end Carrier

section SignedMonomial

variable {S : Type*} [CommRing S]

/-- A bivariate Laurent polynomial `u : BivariateLaurent S` is a signed monomial if
`u = C (C (ε : S)) * monomial S l m` for some `ε ∈ {1, -1}` and exponents `l, m : ℤ`. -/
def IsSignedMonomial (u : BivariateLaurent S) : Prop :=
  ∃ (ε : ℤ) (l m : ℤ), (ε = 1 ∨ ε = -1) ∧ u = C (C (ε : S)) * monomial S l m

/-- Unfolding equation for `PaperLib.LaurentPolynomial.IsSignedMonomial`. -/
theorem isSignedMonomial_def :
    IsSignedMonomial (S := S) = fun u ↦
      ∃ (ε : ℤ) (l m : ℤ), (ε = 1 ∨ ε = -1) ∧ u = C (C (ε : S)) * monomial S l m := by
  rfl

/-- Definitional characterization of `PaperLib.LaurentPolynomial.IsSignedMonomial`. -/
theorem isSignedMonomial_iff {u : BivariateLaurent S} :
    IsSignedMonomial u ↔
      ∃ (ε : ℤ) (l m : ℤ), (ε = 1 ∨ ε = -1) ∧ u = C (C (ε : S)) * monomial S l m := by
  rfl

/-- Equivalent characterization of `IsSignedMonomial` as `monomial S l m` or `-monomial S l m`. -/
theorem isSignedMonomial_iff_eq_or_neg {u : BivariateLaurent S} :
    IsSignedMonomial u ↔ ∃ l m : ℤ, u = monomial S l m ∨ u = -monomial S l m := by
  constructor
  · rintro ⟨ε, l, m, rfl | rfl, rfl⟩
    · exact ⟨l, m, .inl (by simp)⟩
    · exact ⟨l, m, .inr (by simp)⟩
  · rintro ⟨l, m, rfl | rfl⟩
    · exact ⟨1, l, m, .inl rfl, by simp⟩
    · exact ⟨-1, l, m, .inr rfl, by simp⟩

theorem isSignedMonomial_one : IsSignedMonomial (1 : BivariateLaurent S) :=
  ⟨1, 0, 0, .inl rfl, by simp⟩

theorem isSignedMonomial_monomial (l m : ℤ) : IsSignedMonomial (monomial S l m) :=
  ⟨1, l, m, .inl rfl, by simp⟩

theorem isSignedMonomial_neg_monomial (l m : ℤ) : IsSignedMonomial (-monomial S l m) :=
  ⟨-1, l, m, .inr rfl, by simp⟩

theorem isSignedMonomial_varX : IsSignedMonomial (varX S) := ⟨1, 1, 0, .inl rfl, by simp⟩

theorem isSignedMonomial_varY : IsSignedMonomial (varY S) := ⟨1, 0, 1, .inl rfl, by simp⟩

theorem IsSignedMonomial.neg {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    IsSignedMonomial (-u) := by
  rcases hu with ⟨ε, l, m, hε, rfl⟩
  exact ⟨-ε, l, m, by rcases hε with rfl | rfl <;> simp, by simp⟩

theorem isSignedMonomial_neg_iff {u : BivariateLaurent S} :
    IsSignedMonomial (-u) ↔ IsSignedMonomial u :=
  ⟨fun h ↦ neg_neg u ▸ h.neg, IsSignedMonomial.neg⟩

private lemma sign_mul_sign {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ε₁ * ε₂ = 1 ∨ ε₁ * ε₂ = -1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

theorem IsSignedMonomial.mul {u v : BivariateLaurent S}
    (hu : IsSignedMonomial u) (hv : IsSignedMonomial v) : IsSignedMonomial (u * v) := by
  rcases hu with ⟨ε₁, l₁, m₁, hε₁, rfl⟩
  rcases hv with ⟨ε₂, l₂, m₂, hε₂, rfl⟩
  refine ⟨ε₁ * ε₂, l₁ + l₂, m₁ + m₂, sign_mul_sign hε₁ hε₂, ?_⟩
  rw [← monomial_mul_monomial]; push_cast; simp only [map_mul]; ring

theorem IsSignedMonomial.pow {u : BivariateLaurent S} (hu : IsSignedMonomial u) (n : ℕ) :
    IsSignedMonomial (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isSignedMonomial_one
  | succ k ih => exact pow_succ u k ▸ ih.mul hu

theorem IsSignedMonomial.isUnit {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    IsUnit u := by
  rcases hu with ⟨ε, l, m, rfl | rfl, rfl⟩ <;> simp

theorem IsSignedMonomial.exists_inv {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    ∃ v, IsSignedMonomial v ∧ u * v = 1 := by
  rcases hu with ⟨ε, l, m, hε, rfl⟩
  refine ⟨C (C (ε : S)) * monomial S (-l) (-m), ⟨ε, -l, -m, hε, rfl⟩, ?_⟩
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc (C (C (ε : S)) * monomial S l m) * (C (C (ε : S)) * monomial S (-l) (-m))
      = C (C ((ε * ε : ℤ) : S)) * (monomial S l m * monomial S (-l) (-m)) := by
        push_cast; simp only [map_mul]; ring
    _ = 1 := by simp [hεsq]

theorem IsSignedMonomial.ne_zero [Nontrivial S] {u : BivariateLaurent S}
    (hu : IsSignedMonomial u) : u ≠ 0 :=
  hu.isUnit.ne_zero

/-- Two bivariate Laurent polynomials `p, q : BivariateLaurent S` are signed-monomial equivalent
(`p ≐ q`) if `p = u * q` for some signed monomial `u`. -/
def AssociatedSignedMonomial (p q : BivariateLaurent S) : Prop :=
  ∃ u, IsSignedMonomial u ∧ p = u * q

/-- Unfolding equation for `PaperLib.LaurentPolynomial.AssociatedSignedMonomial`. -/
theorem associatedSignedMonomial_def :
    AssociatedSignedMonomial (S := S) = fun p q ↦ ∃ u, IsSignedMonomial u ∧ p = u * q := by rfl

/-- Definitional characterization of `PaperLib.LaurentPolynomial.AssociatedSignedMonomial`. -/
theorem associatedSignedMonomial_iff {p q : BivariateLaurent S} :
    AssociatedSignedMonomial p q ↔ ∃ u, IsSignedMonomial u ∧ p = u * q := by rfl

@[refl]
theorem AssociatedSignedMonomial.refl (p : BivariateLaurent S) : AssociatedSignedMonomial p p :=
  ⟨1, isSignedMonomial_one, (one_mul p).symm⟩

theorem AssociatedSignedMonomial.rfl {p : BivariateLaurent S} : AssociatedSignedMonomial p p :=
  AssociatedSignedMonomial.refl p

@[symm]
theorem AssociatedSignedMonomial.symm {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : AssociatedSignedMonomial q p := by
  rcases h with ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hu.exists_inv
  exact ⟨v, hv, by rw [← mul_assoc, mul_comm v u, huv, one_mul]⟩

@[trans]
theorem AssociatedSignedMonomial.trans {p q r : BivariateLaurent S}
    (hpq : AssociatedSignedMonomial p q) (hqr : AssociatedSignedMonomial q r) :
    AssociatedSignedMonomial p r := by
  rcases hpq with ⟨u, hu, rfl⟩
  rcases hqr with ⟨v, hv, rfl⟩
  exact ⟨u * v, hu.mul hv, (mul_assoc u v r).symm⟩

variable (S) in
/-- `AssociatedSignedMonomial` is an equivalence relation on `BivariateLaurent S`. -/
theorem AssociatedSignedMonomial.equivalence :
    Equivalence (AssociatedSignedMonomial (S := S)) :=
  ⟨AssociatedSignedMonomial.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Multiplicative congruence for `AssociatedSignedMonomial`. -/
theorem AssociatedSignedMonomial.mul {p₁ p₂ q₁ q₂ : BivariateLaurent S}
    (hp : AssociatedSignedMonomial p₁ q₁) (hq : AssociatedSignedMonomial p₂ q₂) :
    AssociatedSignedMonomial (p₁ * p₂) (q₁ * q₂) := by
  rcases hp with ⟨u, hu, rfl⟩
  rcases hq with ⟨v, hv, rfl⟩
  exact ⟨u * v, hu.mul hv, by ring⟩

/-- Compatibility of `AssociatedSignedMonomial` with negation. -/
theorem AssociatedSignedMonomial.neg {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : AssociatedSignedMonomial (-p) (-q) := by
  rcases h with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by ring⟩

theorem AssociatedSignedMonomial.neg_left {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : AssociatedSignedMonomial (-p) q := by
  rcases h with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg, by ring⟩

theorem AssociatedSignedMonomial.neg_right {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : AssociatedSignedMonomial p (-q) :=
  (h.symm.neg_left).symm

theorem AssociatedSignedMonomial.dvd {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : p ∣ q := by
  obtain ⟨u, _, rfl⟩ := h.symm
  exact ⟨u, by ring⟩

theorem AssociatedSignedMonomial.associated {p q : BivariateLaurent S}
    (h : AssociatedSignedMonomial p q) : Associated p q := by
  rcases h with ⟨u, hu, rfl⟩
  exact associated_unit_mul_left q u hu.isUnit

end SignedMonomial

section DomainUFDUnits

/-- `_root_.LaurentPolynomial S` is a unique factorization monoid whenever `S` is a unique
factorization monoid, via localization of `S[X]` away from `X`. -/
theorem uniqueFactorizationMonoid_laurentPolynomial {S : Type*} [CommRing S]
    [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid (_root_.LaurentPolynomial S) :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial S))
    (_root_.LaurentPolynomial S)

/-- `BivariateLaurent S` is a unique factorization monoid whenever `S` is a unique
factorization monoid. -/
theorem uniqueFactorizationMonoid_bivariateLaurent {S : Type*} [CommRing S]
    [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid (BivariateLaurent S) := by
  have := uniqueFactorizationMonoid_laurentPolynomial (S := S)
  exact uniqueFactorizationMonoid_laurentPolynomial (S := _root_.LaurentPolynomial S)

/-- Over an integral domain `S`, the units of `BivariateLaurent S` are precisely the
elements `C (C u.1 * T l) * T m` with `u : Sˣ` and `l, m : ℤ`. -/
theorem isUnit_bivariateLaurent_iff {S : Type*} [CommRing S] [IsDomain S]
    {f : BivariateLaurent S} :
    IsUnit f ↔
      ∃ (u : Sˣ) (l m : ℤ), f = C (C u.val * T l) * T m := by
  rw [_root_.LaurentPolynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, m, rfl⟩
    rw [_root_.LaurentPolynomial.isUnit_iff] at hr
    rcases hr with ⟨s, hs, l, rfl⟩
    exact ⟨hs.unit, l, m, rfl⟩
  · rintro ⟨u, l, m, rfl⟩
    exact ⟨C u.val * T l, (u.isUnit.map C).mul (isUnit_T l), m, rfl⟩

/-- Over `ℤ`, the units of `BivariateLaurent ℤ` are precisely the signed monomials. -/
theorem isUnit_bivariateLaurent_int_iff {f : BivariateLaurent ℤ} :
    IsUnit f ↔ IsSignedMonomial f := by
  rw [isUnit_bivariateLaurent_iff]
  constructor
  · rintro ⟨u, l, m, rfl⟩
    exact ⟨u.val, l, m, Int.isUnit_iff.mp u.isUnit, by simp [monomial_def, mul_assoc]⟩
  · rintro ⟨ε, l, m, hε, rfl⟩
    exact ⟨(Int.isUnit_iff.mpr hε).unit, l, m, by simp [monomial_def, mul_assoc]⟩

/-- Over `ℤ`, `AssociatedSignedMonomial` coincides with `Associated`. -/
theorem associatedSignedMonomial_iff_associated {p q : BivariateLaurent ℤ} :
    AssociatedSignedMonomial p q ↔ Associated p q := by
  refine ⟨AssociatedSignedMonomial.associated, ?_⟩
  rintro ⟨u, hu⟩
  refine ⟨(u⁻¹ : (BivariateLaurent ℤ)ˣ), isUnit_bivariateLaurent_int_iff.mp (u⁻¹).isUnit, ?_⟩
  have h1 : q * (↑u⁻¹ : BivariateLaurent ℤ) = p := by rw [← hu]; simp
  rw [← h1, mul_comm]

end DomainUFDUnits

section Homomorphisms

/-- Universal evaluation homomorphism `BivariateLaurent S →+* R` sending `C (C s) ↦ f s`,
`varX S ↦ u`, and `varY S ↦ v` for a ring homomorphism `f : S →+* R` and units `u, v : Rˣ`. -/
noncomputable def evalTwo {S R : Type*} [CommSemiring S] [CommSemiring R]
    (f : S →+* R) (u v : Rˣ) : BivariateLaurent S →+* R :=
  _root_.LaurentPolynomial.eval₂ (_root_.LaurentPolynomial.eval₂ f u) v

/-- Unfolding equation for `PaperLib.LaurentPolynomial.evalTwo`. -/
theorem evalTwo_def {S R : Type*} [CommSemiring S] [CommSemiring R]
    (f : S →+* R) (u v : Rˣ) :
    evalTwo f u v = _root_.LaurentPolynomial.eval₂ (_root_.LaurentPolynomial.eval₂ f u) v := by rfl

section EvalTwoAPI

variable {S R : Type*} [CommSemiring S] [CommSemiring R] (f : S →+* R) (u v : Rˣ)

theorem evalTwo_C (q : _root_.LaurentPolynomial S) :
    evalTwo f u v (C q) = _root_.LaurentPolynomial.eval₂ f u q := by simp [evalTwo_def]

theorem evalTwo_T (m : ℤ) :
    evalTwo f u v (T m) = (v ^ m).val := by simp [evalTwo_def]

@[simp, grind =]
theorem evalTwo_C_C (s : S) : evalTwo f u v (C (C s)) = f s := by simp [evalTwo_def]

@[simp, grind =]
theorem evalTwo_varX : evalTwo f u v (varX S) = u := by simp [evalTwo_def, varX_def]

@[simp, grind =]
theorem evalTwo_varY : evalTwo f u v (varY S) = v := by simp [evalTwo_def, varY_def]

@[simp, grind =]
theorem evalTwo_monomial (l m : ℤ) :
    evalTwo f u v (monomial S l m) = (u ^ l).val * (v ^ m).val := by
  simp [evalTwo_def, monomial_def]

/-- Two ring homomorphisms out of `BivariateLaurent S` agreeing on `C (C s)`, `varX S`, and
`varY S` are equal. -/
theorem bivariate_ringHom_ext {φ ψ : BivariateLaurent S →+* R}
    (hC : ∀ s : S, φ (C (C s)) = ψ (C (C s)))
    (hX : φ (varX S) = ψ (varX S)) (hY : φ (varY S) = ψ (varY S)) : φ = ψ := by
  refine RingHom.ext fun p ↦ ?_
  have hXu : Units.map (φ : BivariateLaurent S →* R) (varXUnit S) =
      Units.map (ψ : BivariateLaurent S →* R) (varXUnit S) := Units.ext (by simpa using hX)
  have hYu : Units.map (φ : BivariateLaurent S →* R) (varYUnit S) =
      Units.map (ψ : BivariateLaurent S →* R) (varYUnit S) := Units.ext (by simpa using hY)
  induction p using PaperLib.LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_C_mul_monomial l m s =>
    have hmon : φ (monomial S l m) = ψ (monomial S l m) := by
      rw [← monomialUnit_val l m, monomialUnit]
      change ((Units.map (φ : BivariateLaurent S →* R)
          (varXUnit S ^ l * varYUnit S ^ m) : Rˣ) : R) =
        ((Units.map (ψ : BivariateLaurent S →* R)
          (varXUnit S ^ l * varYUnit S ^ m) : Rˣ) : R)
      simp only [map_mul, map_zpow, hXu, hYu]
    simp only [map_mul, hC s, hmon]

/-- Uniqueness of `evalTwo`: any ring homomorphism `BivariateLaurent S →+* R` agreeing with `f`,
`u`, `v` on constants and `varX`, `varY` equals `evalTwo f u v`. -/
theorem evalTwo_unique (φ : BivariateLaurent S →+* R)
    (hC : ∀ s : S, φ (C (C s)) = f s) (hX : φ (varX S) = u) (hY : φ (varY S) = v) :
    φ = evalTwo f u v :=
  bivariate_ringHom_ext (fun s ↦ (hC s).trans (evalTwo_C_C f u v s).symm)
    (hX.trans (evalTwo_varX f u v).symm) (hY.trans (evalTwo_varY f u v).symm)

/-- Naturality of `evalTwo` under postcomposition with a ring homomorphism `g : R →+* U`. -/
theorem hom_evalTwo {U : Type*} [CommSemiring U] (g : R →+* U) (p : BivariateLaurent S) :
    g (evalTwo f u v p) =
      evalTwo (g.comp f) (Units.map (g : R →* U) u) (Units.map (g : R →* U) v) p :=
  DFunLike.congr_fun
    (evalTwo_unique _ _ _ (g.comp (evalTwo f u v)) (fun s ↦ by simp) (by simp) (by simp)) p

end EvalTwoAPI

section EvalTwoAlgHom

variable {S R : Type*} [CommSemiring S] [CommSemiring R] [Algebra S R] (u v : Rˣ)

/-- Universal `S`-algebra homomorphism `BivariateLaurent S →ₐ[S] R` sending `varX S ↦ u` and
`varY S ↦ v`. -/
noncomputable def evalTwoAlgHom : BivariateLaurent S →ₐ[S] R where
  toRingHom := evalTwo (algebraMap S R) u v
  commutes' s := by change evalTwo (algebraMap S R) u v (C (C s)) = algebraMap S R s; simp

/-- Unfolding equation for `PaperLib.LaurentPolynomial.evalTwoAlgHom`. -/
theorem evalTwoAlgHom_def :
    (evalTwoAlgHom (S := S) u v : BivariateLaurent S →+* R) = evalTwo (algebraMap S R) u v := by
  rfl

@[simp]
theorem coe_evalTwoAlgHom :
    (evalTwoAlgHom (S := S) u v : BivariateLaurent S →+* R) = evalTwo (algebraMap S R) u v := by
  rfl

@[simp, grind =]
theorem evalTwoAlgHom_apply (p : BivariateLaurent S) :
    evalTwoAlgHom u v p = evalTwo (algebraMap S R) u v p := by rfl

/-- Two `S`-algebra homomorphisms out of `BivariateLaurent S` agreeing on `varX S` and `varY S`
are equal. -/
theorem bivariate_algHom_ext {φ ψ : BivariateLaurent S →ₐ[S] R}
    (hX : φ (varX S) = ψ (varX S)) (hY : φ (varY S) = ψ (varY S)) : φ = ψ :=
  AlgHom.toRingHom_injective <| bivariate_ringHom_ext
    (fun s ↦ by
      have hs : (C (C s) : BivariateLaurent S) = algebraMap S (BivariateLaurent S) s := rfl
      rw [RingHom.coe_coe, RingHom.coe_coe, hs, φ.commutes, ψ.commutes])
    hX hY

end EvalTwoAlgHom

section Specializations

variable {S : Type*} [CommSemiring S]

/-- Evaluation at `(x, y) = (1, 1)` on `BivariateLaurent S`. -/
noncomputable def evalOneOne : BivariateLaurent S →+* S := evalTwo (RingHom.id S) 1 1

/-- Unfolding equation for `PaperLib.LaurentPolynomial.evalOneOne`. -/
theorem evalOneOne_def : evalOneOne (S := S) = evalTwo (RingHom.id S) 1 1 := by rfl

@[simp, grind =] theorem evalOneOne_C_C (s : S) : evalOneOne (C (C s)) = s := by
  simp [evalOneOne_def]

@[simp, grind =] theorem evalOneOne_varX : evalOneOne (varX S) = 1 := by simp [evalOneOne_def]

@[simp, grind =] theorem evalOneOne_varY : evalOneOne (varY S) = 1 := by simp [evalOneOne_def]

@[simp, grind =] theorem evalOneOne_monomial (l m : ℤ) : evalOneOne (monomial S l m) = 1 := by
  simp [evalOneOne_def]

variable (S) in
/-- Composing the variable swap `x ↔ y` with itself yields the identity `S`-algebra map. -/
theorem swapXY_comp_self :
    (evalTwoAlgHom (S := S) (varYUnit S) (varXUnit S)).comp
      (evalTwoAlgHom (S := S) (varYUnit S) (varXUnit S)) =
    AlgHom.id S (BivariateLaurent S) := by
  apply bivariate_algHom_ext <;> simp

/-- The `S`-algebra involution swapping the two variables `x ↔ y` on `BivariateLaurent S`. -/
noncomputable def swapXY : BivariateLaurent S ≃ₐ[S] BivariateLaurent S :=
  AlgEquiv.ofAlgHom
    (evalTwoAlgHom (varYUnit S) (varXUnit S))
    (evalTwoAlgHom (varYUnit S) (varXUnit S))
    (swapXY_comp_self S) (swapXY_comp_self S)

/-- Unfolding equation for `PaperLib.LaurentPolynomial.swapXY`. -/
theorem swapXY_def :
    (swapXY (S := S)).toAlgHom = evalTwoAlgHom (varYUnit S) (varXUnit S) := by rfl

@[simp] theorem swapXY_symm : (swapXY (S := S)).symm = swapXY := by rfl

@[simp, grind =]
theorem swapXY_C_C (s : S) : swapXY (C (C s)) = C (C s) := by
  change evalTwoAlgHom (varYUnit S) (varXUnit S) (C (C s)) = C (C s); simp

@[simp, grind =]
theorem swapXY_varX : swapXY (varX S) = varY S := by
  change evalTwoAlgHom (varYUnit S) (varXUnit S) (varX S) = varY S; simp

@[simp, grind =]
theorem swapXY_varY : swapXY (varY S) = varX S := by
  change evalTwoAlgHom (varYUnit S) (varXUnit S) (varY S) = varX S; simp

@[simp, grind =]
theorem swapXY_monomial (l m : ℤ) : swapXY (monomial S l m) = monomial S m l := by
  change evalTwoAlgHom (varYUnit S) (varXUnit S) (monomial S l m) = monomial S m l
  rw [evalTwoAlgHom_apply, evalTwo_monomial, varYUnit_zpow_val, varXUnit_zpow_val,
    monomial_mul_monomial, zero_add, add_zero]

@[simp]
theorem swapXY_swapXY (p : BivariateLaurent S) : swapXY (swapXY p) = p :=
  DFunLike.congr_fun (swapXY_comp_self S) p

/-- `swapXY` is an involution on `BivariateLaurent S`. -/
theorem involutive_swapXY : Function.Involutive (swapXY (S := S)) := swapXY_swapXY

/-- `swapXY` is bijective on `BivariateLaurent S`. -/
theorem swapXY_bijective : Function.Bijective (swapXY (S := S)) := swapXY.bijective

/-- Swapping `x ↔ y` transposes the bivariate coefficient grid. -/
theorem coeff_coeff_swapXY (p : BivariateLaurent S) (l m : ℤ) :
    ((swapXY p).coeff m).coeff l = (p.coeff l).coeff m := by
  induction p using PaperLib.LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial a b s =>
    simp only [map_mul, swapXY_C_C, swapXY_monomial, coeff_coeff_C_C_mul_monomial]
    simp [and_comm]

@[simp, grind =]
theorem evalTwo_swapXY {R : Type*} [CommSemiring R] (f : S →+* R) (u v : Rˣ)
    (p : BivariateLaurent S) : evalTwo f u v (swapXY p) = evalTwo f v u p := by
  induction p using PaperLib.LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial l m s => simp [mul_comm]

/-- Diagonal specialization `BivariateLaurent S →+* _root_.LaurentPolynomial S` sending `x ↦ T 1`
and `y ↦ T 1`. -/
noncomputable def diagProduct : BivariateLaurent S →+* _root_.LaurentPolynomial S :=
  evalTwo C (unitOfInvertible (T 1)) (unitOfInvertible (T 1))

/-- Unfolding equation for `PaperLib.LaurentPolynomial.diagProduct`. -/
theorem diagProduct_def :
    diagProduct (S := S) = evalTwo C (unitOfInvertible (T 1)) (unitOfInvertible (T 1)) := by rfl

/-- `diagProduct` sends doubly constant polynomials `C (C s)` to `C s`. -/
theorem diagProduct_C_C (s : S) : diagProduct (C (C s)) = C s := by
  simp [diagProduct_def]

@[simp, grind =] theorem diagProduct_varX : diagProduct (varX S) = T 1 := by
  simp [diagProduct_def]

@[simp, grind =] theorem diagProduct_varY : diagProduct (varY S) = T 1 := by
  simp [diagProduct_def]

@[simp, grind =]
theorem diagProduct_monomial (l m : ℤ) :
    diagProduct (monomial S l m) = T (l + m) := by
  simp only [diagProduct_def, evalTwo_monomial, unitOfInvertible_T_one_zpow_val, ← T_add]

@[simp, grind =]
theorem diagProduct_C (q : _root_.LaurentPolynomial S) : diagProduct (C q) = q := by
  induction q using _root_.LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T l s =>
    have hT : diagProduct (C (T l) : BivariateLaurent S) = T l := by
      simpa [monomial_def] using diagProduct_monomial (S := S) l 0
    rw [map_mul, map_mul, diagProduct_C_C, hT]

@[simp]
theorem diagProduct_T (m : ℤ) : diagProduct (T m : BivariateLaurent S) = T m := by
  simp [diagProduct_def, evalTwo_T, unitOfInvertible_T_one_zpow_val]

/-- Symmetry invariance of `diagProduct` under `swapXY`. -/
@[simp]
theorem diagProduct_swapXY (p : BivariateLaurent S) : diagProduct (swapXY p) = diagProduct p := by
  simp [diagProduct_def]

/-- Specialization `BivariateLaurent S →+* _root_.LaurentPolynomial S` setting `x ↦ 1` and
`y ↦ T 1`. -/
noncomputable def substXOne : BivariateLaurent S →+* _root_.LaurentPolynomial S :=
  evalTwo C 1 (unitOfInvertible (T 1))

/-- Unfolding equation for `PaperLib.LaurentPolynomial.substXOne`. -/
theorem substXOne_def : substXOne (S := S) = evalTwo C 1 (unitOfInvertible (T 1)) := by rfl

@[simp, grind =] theorem substXOne_C_C (s : S) : substXOne (C (C s)) = C s := by
  simp [substXOne_def]

@[simp, grind =] theorem substXOne_varX : substXOne (varX S) = 1 := by simp [substXOne_def]

@[simp, grind =] theorem substXOne_varY : substXOne (varY S) = T 1 := by
  simp [substXOne_def]

@[simp, grind =]
theorem substXOne_monomial (l m : ℤ) :
    substXOne (monomial S l m) = T m := by
  simp [substXOne_def, unitOfInvertible_T_one_zpow_val]

@[simp]
theorem substXOne_T (m : ℤ) : substXOne (T m : BivariateLaurent S) = T m := by
  simp [substXOne_def, evalTwo_T, unitOfInvertible_T_one_zpow_val]

/-- Action of `substXOne` on univariate Laurent polynomials in the first variable `x`. -/
theorem substXOne_C (q : _root_.LaurentPolynomial S) :
    substXOne (C q) = C (_root_.LaurentPolynomial.eval₂ (RingHom.id S) 1 q) := by
  rw [substXOne_def, evalTwo_C]
  induction q using _root_.LaurentPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | C_mul_T l s => simp

/-- Surjectivity of `substXOne : BivariateLaurent S →+* _root_.LaurentPolynomial S`. -/
theorem substXOne_surjective : Function.Surjective (substXOne (S := S)) := by
  intro q
  induction q using _root_.LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨pa, rfl⟩ := ha
    obtain ⟨pb, rfl⟩ := hb
    exact ⟨pa + pb, map_add substXOne pa pb⟩
  | C_mul_T m s => exact ⟨C (C s) * T m, by simp⟩

end Specializations

section RingSpecializations

variable {S : Type*} [CommRing S]

/-- Evaluating a signed monomial at `(1, 1)` produces `1` or `-1`. -/
theorem evalOneOne_isSignedMonomial {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    evalOneOne u = 1 ∨ evalOneOne u = -1 := by
  rcases hu with ⟨ε, l, m, rfl | rfl, rfl⟩ <;> simp

/-- `diagProduct` maps every signed monomial to a unit. -/
theorem diagProduct_isSignedMonomial {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    IsUnit (diagProduct u) := hu.isUnit.map diagProduct

/-- `substXOne` maps every signed monomial to a unit. -/
theorem substXOne_isSignedMonomial {u : BivariateLaurent S} (hu : IsSignedMonomial u) :
    IsUnit (substXOne u) := hu.isUnit.map substXOne

theorem isSignedMonomial_swapXY_iff {u : BivariateLaurent S} :
    IsSignedMonomial (swapXY u) ↔ IsSignedMonomial u := by
  constructor
  · rintro ⟨ε, l, m, hε, hu⟩
    have h' := congr_arg (swapXY (S := S)) hu
    rw [swapXY_swapXY, map_mul, swapXY_C_C, swapXY_monomial] at h'
    exact ⟨ε, m, l, hε, h'⟩
  · rintro ⟨ε, l, m, hε, rfl⟩
    exact ⟨ε, m, l, hε, by simp⟩

theorem associatedSignedMonomial_swapXY_iff {p q : BivariateLaurent S} :
    AssociatedSignedMonomial (swapXY p) (swapXY q) ↔ AssociatedSignedMonomial p q := by
  constructor
  · rintro ⟨u, hu, hpq⟩
    refine ⟨swapXY u, isSignedMonomial_swapXY_iff.mpr hu, ?_⟩
    simpa [map_mul] using congr_arg (swapXY (S := S)) hpq
  · rintro ⟨u, hu, rfl⟩
    exact ⟨swapXY u, isSignedMonomial_swapXY_iff.mpr hu, by simp⟩

end RingSpecializations

end Homomorphisms

section Witnesses

private lemma one_add_varX_mul_varY_ne_C_C_mul_monomial (S : Type*) [CommRing S] [Nontrivial S]
    (c : S) (l m : ℤ) : 1 + varX S * varY S ≠ C (C c) * monomial S l m := by
  intro h
  have h00 := congr_arg (fun p : BivariateLaurent S ↦ (p.coeff 0).coeff 0) h
  have h11 := congr_arg (fun p : BivariateLaurent S ↦ (p.coeff 1).coeff 1) h
  rw [coeff_coeff_C_C_mul_monomial] at h00 h11
  have h00_l : ((1 + varX S * varY S).coeff 0).coeff 0 = (1 : S) := by
    rw [← monomial_zero_zero, varX_mul_varY]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_coeff_monomial,
      and_self, ↓reduceIte, one_ne_zero, add_zero]
  have h11_l : ((1 + varX S * varY S).coeff 1).coeff 1 = (1 : S) := by
    rw [← monomial_zero_zero, varX_mul_varY]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_coeff_monomial,
      zero_ne_one, and_self, ↓reduceIte, zero_add]
  rw [h00_l] at h00
  rw [h11_l] at h11
  by_cases hm0 : m = 0 ∧ l = 0
  · simp [hm0.1] at h11
  · simp [hm0] at h00

/-- Positive non-vacuity witness for `IsSignedMonomial` over any commutative ring. -/
theorem exists_isSignedMonomial (S : Type*) [CommRing S] :
    ∃ u : BivariateLaurent S, IsSignedMonomial u := ⟨varX S, isSignedMonomial_varX⟩

/-- Negative witness: `1 + varX S * varY S` is not a signed monomial over any nontrivial
commutative ring `S`. -/
theorem not_isSignedMonomial_one_add_varX_mul_varY (S : Type*) [CommRing S] [Nontrivial S] :
    ¬ IsSignedMonomial (1 + varX S * varY S) := by
  rintro ⟨ε, l, m, _, h⟩
  exact one_add_varX_mul_varY_ne_C_C_mul_monomial S (ε : S) l m h

/-- Non-tautology witness for `IsSignedMonomial` over any nontrivial commutative ring. -/
theorem exists_not_isSignedMonomial (S : Type*) [CommRing S] [Nontrivial S] :
    ∃ p : BivariateLaurent S, ¬ IsSignedMonomial p :=
  ⟨1 + varX S * varY S, not_isSignedMonomial_one_add_varX_mul_varY S⟩

/-- Positive witness for `AssociatedSignedMonomial`: `varX S ≐ 1`. -/
theorem associatedSignedMonomial_varX_one (S : Type*) [CommRing S] :
    AssociatedSignedMonomial (varX S) 1 := ⟨varX S, isSignedMonomial_varX, (mul_one _).symm⟩

/-- Negative witness for `AssociatedSignedMonomial` over any nontrivial commutative ring:
`¬ AssociatedSignedMonomial 0 1`. -/
theorem not_associatedSignedMonomial_zero_one (S : Type*) [CommRing S] [Nontrivial S] :
    ¬ AssociatedSignedMonomial (0 : BivariateLaurent S) 1 := by
  rintro ⟨u, hu, h⟩
  rw [mul_one] at h
  exact hu.ne_zero h.symm

/-- Positive unit witness: `-(varX S * varY S)` is a unit over any commutative ring. -/
theorem isUnit_neg_varX_mul_varY (S : Type*) [CommRing S] : IsUnit (-(varX S * varY S)) :=
  ((isUnit_varX S).mul (isUnit_varY S)).neg

/-- Negative unit witness: `1 + varX S * varY S` is not a unit over any integral domain `S`. -/
theorem not_isUnit_one_add_varX_mul_varY (S : Type*) [CommRing S] [IsDomain S] :
    ¬ IsUnit (1 + varX S * varY S) := by
  intro hu
  obtain ⟨c, l, m, h⟩ := isUnit_bivariateLaurent_iff.mp hu
  exact one_add_varX_mul_varY_ne_C_C_mul_monomial S c.val l m
    (by simpa [monomial_def, map_mul, mul_assoc] using h)

/-- Negative unit witness over `ℤ`: `1 + varX ℤ * varY ℤ` is not a unit in `BivariateLaurent ℤ`. -/
theorem not_isUnit_one_add_varX_mul_varY_int :
    ¬ IsUnit (1 + varX ℤ * varY ℤ : BivariateLaurent ℤ) := by
  intro hu
  have h1 : IsUnit (evalOneOne (1 + varX ℤ * varY ℤ)) := hu.map evalOneOne
  have hev : evalOneOne (1 + varX ℤ * varY ℤ) = (2 : ℤ) := by
    simp only [map_add, map_one, map_mul, evalOneOne_varX, evalOneOne_varY]; norm_num
  rw [hev] at h1
  exact absurd (Int.isUnit_iff.mp h1) (by omega)

end Witnesses

end PaperLib.LaurentPolynomial

end
