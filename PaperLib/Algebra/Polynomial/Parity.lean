module

public import Mathlib.Algebra.Polynomial.AlgebraMap

import TauCeti.Algebra.Polynomial.CompNegX
import TauCeti.Algebra.Polynomial.EvenComp
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Parity of Univariate Polynomials and Alternating Geometric Sum Polynomials

This module develops the coefficient-support theory of even and odd univariate polynomials
(`Polynomial.IsEven` and `Polynomial.IsOdd`) over arbitrary semirings, rings, and commutative rings,
avoiding characteristic-`2` degeneracy by defining parity via vanishing of odd-degree or even-degree
coefficients rather than sign-involution fixed points alone, bridges even polynomials to
`TauCeti.Algebra.Polynomial.EvenComp` (`Polynomial.IsEven.exists_eq_comp_X_sq`), and develops the
alternating geometric sum polynomials `Polynomial.altGeomPoly`
(`Φₙ(X) = ∑ j ∈ range n, (-X) ^ j ∈ ℤ[X]`).

## Main declarations

* `Polynomial.IsEven`, `Polynomial.IsOdd`, `Polynomial.isEven_iff`, `Polynomial.isOdd_iff`,
  `Polynomial.isEven_and_isOdd_iff`: degree-parity support predicates on `R[X]` over any semiring
  `R` and disjointness `p.IsEven ∧ p.IsOdd ↔ p = 0`.
* `Polynomial.evenPart`, `Polynomial.oddPart`, `Polynomial.evenPartLinearMap`,
  `Polynomial.oddPartLinearMap`, `Polynomial.evenPart_add_oddPart`, `Polynomial.isEven_evenPart`,
  `Polynomial.isOdd_oddPart`, `Polynomial.eq_evenPart_of_isEven_of_isOdd_add_eq`,
  `Polynomial.eq_oddPart_of_isEven_of_isOdd_add_eq`, `Polynomial.isEven_eq_of_add_eq`,
  `Polynomial.isOdd_eq_of_add_eq`: `R`-linear parity projections and existence and uniqueness of
  the even-plus-odd decomposition `p = p.evenPart + p.oddPart` over any semiring `R`.
* `Polynomial.IsEven.add`, `Polynomial.IsOdd.add`, `Polynomial.IsEven.neg`, `Polynomial.IsOdd.neg`,
  `Polynomial.IsEven.sub`, `Polynomial.IsOdd.sub`, `Polynomial.IsEven.smul`,
  `Polynomial.IsOdd.smul`, `Polynomial.IsEven.mul`, `Polynomial.IsOdd.mul`,
  `Polynomial.IsEven.mul_isOdd`, `Polynomial.IsOdd.mul_isEven`, `Polynomial.IsEven.pow`,
  `Polynomial.IsOdd.pow_of_even`, `Polynomial.IsOdd.pow_of_odd`, `Polynomial.IsEven.comp_left`,
  `Polynomial.IsEven.comp_isOdd`, `Polynomial.IsOdd.comp_isOdd`: additive, scalar, multiplicative,
  power, and composition parity closure rules.
* `Polynomial.compNegXAlgEquiv`, `Polynomial.comp_neg_X_coeff`, `Polynomial.IsEven.comp_neg_X`,
  `Polynomial.IsOdd.comp_neg_X`, `Polynomial.isEven_iff_comp_neg_X`,
  `Polynomial.isOdd_iff_comp_neg_X`, `Polynomial.IsEven.exists_eq_comp_X_sq`,
  `Polynomial.isEven_iff_exists_eq_comp_X_sq`, `Polynomial.IsOdd.exists_eq_X_mul_comp_X_sq`,
  `Polynomial.IsEven.aeval_neg`, `Polynomial.IsOdd.aeval_neg`, `Polynomial.IsEven.eval_neg`,
  `Polynomial.IsOdd.eval_neg`: sign involution `X ↦ -X` over rings and commutative rings,
  `X ^ 2`-composition characterization in arbitrary characteristic (extending
  `TauCeti.Algebra.Polynomial.EvenComp`), evaluation at `-a` in possibly noncommutative
  `R`-algebras, and the `ℕ`-torsion-free biconditional characterization under `NoZeroSMulDivisors`.
* `Polynomial.isEven_X_sq_add_one`, `Polynomial.not_isOdd_X_sq_add_one`,
  `Polynomial.isOdd_X_cube_sub_X`, `Polynomial.not_isEven_X_cube_sub_X`,
  `Polynomial.not_isEven_X_add_one`, `Polynomial.not_isOdd_X_add_one`: concrete non-degeneracy
  witnesses in `ℤ[X]`.
* `Polynomial.altGeomPoly`, `Polynomial.altGeomPoly_eq_sum`, `Polynomial.coeff_altGeomPoly`,
  `Polynomial.X_add_one_mul_altGeomPoly`, `Polynomial.X_add_one_mul_altGeomPoly_of_odd`,
  `Polynomial.eval_altGeomPoly`, `Polynomial.monic_altGeomPoly_of_odd`,
  `Polynomial.altGeomPoly_eq_zero`, `Polynomial.natDegree_altGeomPoly`,
  `Polynomial.degree_altGeomPoly`: alternating geometric sum polynomials in `ℤ[X]`, coefficient and
  telescoping identities, evaluations, monicity for odd `n`, and degree formulas.
-/

@[expose] public section

namespace Polynomial

section SemiringParity

variable {R : Type*} [Semiring R]

/-- A polynomial `p : R[X]` over a semiring `R` is even if all of its odd-degree coefficients
vanish. -/
def IsEven (p : R[X]) : Prop :=
  ∀ k : ℕ, Odd k → p.coeff k = 0

/-- A polynomial `p : R[X]` over a semiring `R` is odd if all of its even-degree coefficients
vanish. -/
def IsOdd (p : R[X]) : Prop :=
  ∀ k : ℕ, Even k → p.coeff k = 0

/-- Characterization of `Polynomial.IsEven`: `p` is even if and only if every odd-degree
coefficient of `p` vanishes. -/
@[simp, grind =]
theorem isEven_iff {p : R[X]} : p.IsEven ↔ ∀ k : ℕ, Odd k → p.coeff k = 0 := Iff.rfl

/-- Characterization of `Polynomial.IsOdd`: `p` is odd if and only if every even-degree
coefficient of `p` vanishes. -/
@[simp, grind =]
theorem isOdd_iff {p : R[X]} : p.IsOdd ↔ ∀ k : ℕ, Even k → p.coeff k = 0 := Iff.rfl

/-- The constant coefficient of an odd polynomial over any semiring vanishes. -/
theorem IsOdd.coeff_zero_eq_zero {p : R[X]} (hp : p.IsOdd) : p.coeff 0 = 0 :=
  hp 0 Even.zero

/-- Evaluating an odd polynomial at `0` over any semiring yields `0`. -/
theorem IsOdd.eval_zero {p : R[X]} (hp : p.IsOdd) : p.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, hp.coeff_zero_eq_zero]

/-- The zero polynomial `0 : R[X]` over any semiring `R` is even. -/
theorem IsEven.zero : (0 : R[X]).IsEven := fun k _ ↦ coeff_zero k

/-- The zero polynomial `0 : R[X]` over any semiring `R` is odd. -/
theorem IsOdd.zero : (0 : R[X]).IsOdd := fun k _ ↦ coeff_zero k

/-- Over any semiring `R`, a polynomial `p : R[X]` that is both even and odd is zero. -/
theorem eq_zero_of_isEven_of_isOdd {p : R[X]} (he : p.IsEven) (ho : p.IsOdd) : p = 0 := by
  ext k; rw [coeff_zero]; exact (Nat.even_or_odd k).elim (ho k) (he k)

/-- Over any semiring `R`, a polynomial `p : R[X]` is both even and odd if and only if `p = 0`. -/
theorem isEven_and_isOdd_iff {p : R[X]} : p.IsEven ∧ p.IsOdd ↔ p = 0 :=
  ⟨fun ⟨he, ho⟩ ↦ eq_zero_of_isEven_of_isOdd he ho, fun hp ↦ hp ▸ ⟨IsEven.zero, IsOdd.zero⟩⟩

/-- Every constant polynomial `C r : R[X]` over a semiring `R` is even. -/
theorem isEven_C (r : R) : (C r).IsEven := fun k hk ↦ by
  rw [coeff_C, ite_eq_right]; rintro rfl; exact absurd hk (by simp)

/-- The unit polynomial `1 : R[X]` over any semiring `R` is even. -/
theorem isEven_one : (1 : R[X]).IsEven := by rw [← C_1]; exact isEven_C 1

/-- The indeterminate `X : R[X]` over any semiring `R` is odd. -/
theorem isOdd_X : (X : R[X]).IsOdd := fun k hk ↦ by
  rw [coeff_X, ite_eq_right]; rintro rfl; exact absurd hk (by simp)

/-- Non-tautology witness: over any nontrivial semiring `R`, `X : R[X]` is not even. -/
theorem not_isEven_X [Nontrivial R] : ¬ (X : R[X]).IsEven := fun h ↦ by
  have h1 := h 1 odd_one
  rw [coeff_X_one] at h1
  exact one_ne_zero h1

/-- Non-tautology witness: over any nontrivial semiring `R`, `1 : R[X]` is not odd. -/
theorem not_isOdd_one [Nontrivial R] : ¬ (1 : R[X]).IsOdd := fun h ↦ by
  have h0 := h.coeff_zero_eq_zero
  rw [AddMonoidAlgebra.coeff_one_zero] at h0
  exact one_ne_zero h0

/-- Over any nontrivial semiring `R`, there exists a nonzero even polynomial. -/
theorem exists_isEven_of_nontrivial [Nontrivial R] : ∃ p : R[X], p ≠ 0 ∧ p.IsEven :=
  ⟨1, one_ne_zero, isEven_one⟩

/-- Over any nontrivial semiring `R`, there exists a polynomial that is not even. -/
theorem exists_not_isEven_of_nontrivial [Nontrivial R] : ∃ p : R[X], ¬ p.IsEven :=
  ⟨X, not_isEven_X⟩

/-- Over any nontrivial semiring `R`, there exists a nonzero odd polynomial. -/
theorem exists_isOdd_of_nontrivial [Nontrivial R] : ∃ p : R[X], p ≠ 0 ∧ p.IsOdd :=
  ⟨X, X_ne_zero, isOdd_X⟩

/-- Over any nontrivial semiring `R`, there exists a polynomial that is not odd. -/
theorem exists_not_isOdd_of_nontrivial [Nontrivial R] : ∃ p : R[X], ¬ p.IsOdd :=
  ⟨1, not_isOdd_one⟩

/-- Over any semiring `R`, a monomial `monomial n r : R[X]` of even degree `n` is even. -/
theorem isEven_monomial_of_even {n : ℕ} (hn : Even n) (r : R) : (monomial n r).IsEven :=
  fun k hk ↦ by
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    rintro rfl; exact absurd hk (Nat.not_odd_iff_even.mpr hn)

/-- Over any semiring `R`, a monomial `monomial n r : R[X]` of odd degree `n` is odd. -/
theorem isOdd_monomial_of_odd {n : ℕ} (hn : Odd n) (r : R) : (monomial n r).IsOdd :=
  fun k hk ↦ by
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    rintro rfl; exact absurd hk (Nat.not_even_iff_odd.mpr hn)

/-- Over any semiring `R`, an even power `X ^ n : R[X]` is an even polynomial. -/
theorem isEven_X_pow_of_even {n : ℕ} (hn : Even n) : ((X : R[X]) ^ n).IsEven := by
  rw [← monomial_one_right_eq_X_pow]; exact isEven_monomial_of_even hn 1

/-- Over any semiring `R`, an odd power `X ^ n : R[X]` is an odd polynomial. -/
theorem isOdd_X_pow_of_odd {n : ℕ} (hn : Odd n) : ((X : R[X]) ^ n).IsOdd := by
  rw [← monomial_one_right_eq_X_pow]; exact isOdd_monomial_of_odd hn 1

/-- The sum of two even polynomials over any semiring is even. -/
theorem IsEven.add {p q : R[X]} (hp : p.IsEven) (hq : q.IsEven) : (p + q).IsEven := fun k hk ↦ by
  rw [coeff_add, hp k hk, hq k hk, add_zero]

/-- The sum of two odd polynomials over any semiring is odd. -/
theorem IsOdd.add {p q : R[X]} (hp : p.IsOdd) (hq : q.IsOdd) : (p + q).IsOdd := fun k hk ↦ by
  rw [coeff_add, hp k hk, hq k hk, add_zero]

/-- Even polynomials over a semiring are closed under any zero-preserving scalar action. -/
theorem IsEven.smul {M : Type*} [SMulZeroClass M R] {p : R[X]} (hp : p.IsEven) (c : M) :
    (c • p).IsEven := fun k hk ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hp k hk, smul_zero]

/-- Odd polynomials over a semiring are closed under any zero-preserving scalar action. -/
theorem IsOdd.smul {M : Type*} [SMulZeroClass M R] {p : R[X]} (hp : p.IsOdd) (c : M) :
    (c • p).IsOdd := fun k hk ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hp k hk, smul_zero]

/-- Any finite sum of even polynomials over a semiring is even. -/
theorem IsEven.sum {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).IsEven) : (∑ i ∈ s, f i).IsEven := fun k hk ↦ by
  rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

/-- Any finite sum of odd polynomials over a semiring is odd. -/
theorem IsOdd.sum {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).IsOdd) : (∑ i ∈ s, f i).IsOdd := fun k hk ↦ by
  rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

/-- Coefficientwise application of a semiring homomorphism preserves even polynomials. -/
theorem IsEven.map {S : Type*} [Semiring S] (f : R →+* S) {p : R[X]} (hp : p.IsEven) :
    (p.map f).IsEven := fun k hk ↦ by rw [coeff_map, hp k hk, map_zero]

/-- Coefficientwise application of a semiring homomorphism preserves odd polynomials. -/
theorem IsOdd.map {S : Type*} [Semiring S] (f : R →+* S) {p : R[X]} (hp : p.IsOdd) :
    (p.map f).IsOdd := fun k hk ↦ by rw [coeff_map, hp k hk, map_zero]

private lemma coeff_mul_eq_zero_of_or {p q : R[X]} {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → p.coeff i = 0 ∨ q.coeff j = 0) : (p * q).coeff k = 0 := by
  rw [coeff_mul]
  exact Finset.sum_eq_zero fun ij hij ↦ (h ij.1 ij.2 (Finset.mem_antidiagonal.mp hij)).elim
    (fun hi ↦ by rw [hi, zero_mul]) (fun hj ↦ by rw [hj, mul_zero])

/-- The product of two even polynomials over any semiring is even. -/
theorem IsEven.mul {p q : R[X]} (hp : p.IsEven) (hq : q.IsEven) : (p * q).IsEven := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inr (hq j (Nat.not_even_iff_odd.mp fun hj ↦
      Nat.not_even_iff_odd.mpr (hij ▸ hk) (hi.add hj))))
    (fun hi ↦ Or.inl (hp i hi))

/-- The product of two odd polynomials over any semiring is even. -/
theorem IsOdd.mul {p q : R[X]} (hp : p.IsOdd) (hq : q.IsOdd) : (p * q).IsEven := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inl (hp i hi))
    (fun hi ↦ Or.inr (hq j (Nat.not_odd_iff_even.mp fun hj ↦
      Nat.not_even_iff_odd.mpr (hij ▸ hk) (hi.add_odd hj))))

/-- The product of an even polynomial and an odd polynomial over any semiring is odd. -/
theorem IsEven.mul_isOdd {p q : R[X]} (hp : p.IsEven) (hq : q.IsOdd) : (p * q).IsOdd := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inr (hq j ((Nat.even_add.mp (hij ▸ hk)).mp hi)))
    (fun hi ↦ Or.inl (hp i hi))

/-- The product of an odd polynomial and an even polynomial over any semiring is odd. -/
theorem IsOdd.mul_isEven {p q : R[X]} (hp : p.IsOdd) (hq : q.IsEven) : (p * q).IsOdd := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inl (hp i hi))
    (fun hi ↦ Or.inr (hq j (Nat.not_even_iff_odd.mp fun hj ↦
      Nat.not_even_iff_odd.mpr hi ((Nat.even_add.mp (hij ▸ hk)).mpr hj))))

/-- Multiplying an even polynomial on the right by `X` over any semiring yields an odd
polynomial. -/
theorem IsEven.mul_X {p : R[X]} (hp : p.IsEven) : (p * X).IsOdd := hp.mul_isOdd isOdd_X

/-- Multiplying an even polynomial on the left by `X` over any semiring yields an odd
polynomial. -/
theorem IsEven.X_mul {p : R[X]} (hp : p.IsEven) : (X * p).IsOdd := isOdd_X.mul_isEven hp

/-- Multiplying an odd polynomial on the right by `X` over any semiring yields an even
polynomial. -/
theorem IsOdd.mul_X {p : R[X]} (hp : p.IsOdd) : (p * X).IsEven := hp.mul isOdd_X

/-- Multiplying an odd polynomial on the left by `X` over any semiring yields an even
polynomial. -/
theorem IsOdd.X_mul {p : R[X]} (hp : p.IsOdd) : (X * p).IsEven := isOdd_X.mul hp

/-- Every natural power `p ^ n` of an even polynomial `p : R[X]` over a semiring `R` is even. -/
theorem IsEven.pow {p : R[X]} (hp : p.IsEven) (n : ℕ) : (p ^ n).IsEven := by
  induction n with
  | zero => exact pow_zero p ▸ isEven_one
  | succ m ih => exact pow_succ p m ▸ ih.mul hp

/-- An even power `p ^ n` of an odd polynomial `p : R[X]` over a semiring `R` is even. -/
theorem IsOdd.pow_of_even {p : R[X]} (hp : p.IsOdd) {n : ℕ} (hn : Even n) : (p ^ n).IsEven := by
  rcases hn with ⟨m, rfl⟩; rw [← two_mul, pow_mul, sq]; exact (hp.mul hp).pow m

/-- An odd power `p ^ n` of an odd polynomial `p : R[X]` over a semiring `R` is odd. -/
theorem IsOdd.pow_of_odd {p : R[X]} (hp : p.IsOdd) {n : ℕ} (hn : Odd n) : (p ^ n).IsOdd := by
  rcases hn with ⟨m, rfl⟩
  rw [pow_add, pow_one]
  exact (hp.pow_of_even (even_two_mul m)).mul_isOdd hp

end SemiringParity

section EvenOddParts

variable {R : Type*} [Semiring R]

/-- For `p : R[X]` over a semiring `R`, `Polynomial.evenPart p` is the finitely supported sum of
its even-degree terms. -/
noncomputable def evenPart (p : R[X]) : R[X] :=
  p.sum fun k r ↦ if Even k then monomial k r else 0

/-- Definitional expansion of `Polynomial.evenPart`. -/
theorem evenPart_def (p : R[X]) :
    p.evenPart = p.sum fun k r ↦ if Even k then monomial k r else 0 := rfl

/-- For `p : R[X]` over a semiring `R`, `Polynomial.oddPart p` is the finitely supported sum of
its odd-degree terms. -/
noncomputable def oddPart (p : R[X]) : R[X] :=
  p.sum fun k r ↦ if Odd k then monomial k r else 0

/-- Definitional expansion of `Polynomial.oddPart`. -/
theorem oddPart_def (p : R[X]) :
    p.oddPart = p.sum fun k r ↦ if Odd k then monomial k r else 0 := rfl

private lemma coeff_sum_ite_monomial (P : ℕ → Prop) [DecidablePred P] (p : R[X]) (k : ℕ) :
    (p.sum fun n r ↦ if P n then monomial n r else 0).coeff k =
      if P k then p.coeff k else 0 := by
  rw [coeff_sum, Polynomial.sum]
  by_cases hmem : k ∈ p.support
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by split_ifs <;> simp [coeff_monomial, hb])
      (fun hk ↦ absurd hmem hk)]
    split_ifs <;> simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      have hbk : b ≠ k := fun h ↦ hmem (h ▸ hb)
      split_ifs <;> simp [coeff_monomial, hbk]]
    simp [notMem_support_iff.mp hmem]

/-- The `k`-th coefficient of `p.evenPart` equals `p.coeff k` if `Even k` and `0` otherwise. -/
@[simp, grind =] theorem coeff_evenPart (p : R[X]) (k : ℕ) :
    p.evenPart.coeff k = if Even k then p.coeff k else 0 :=
  coeff_sum_ite_monomial Even p k

/-- The `k`-th coefficient of `p.oddPart` equals `p.coeff k` if `Odd k` and `0` otherwise. -/
@[simp, grind =] theorem coeff_oddPart (p : R[X]) (k : ℕ) :
    p.oddPart.coeff k = if Odd k then p.coeff k else 0 :=
  coeff_sum_ite_monomial Odd p k

/-- For even `k : ℕ`, `(p.evenPart).coeff k = p.coeff k`. -/
theorem coeff_evenPart_of_even (p : R[X]) {k : ℕ} (hk : Even k) :
    p.evenPart.coeff k = p.coeff k := by simp [hk]

/-- For odd `k : ℕ`, `(p.evenPart).coeff k = 0`. -/
theorem coeff_evenPart_of_odd (p : R[X]) {k : ℕ} (hk : Odd k) :
    p.evenPart.coeff k = 0 := by simp [Nat.not_even_iff_odd.mpr hk]

/-- For odd `k : ℕ`, `(p.oddPart).coeff k = p.coeff k`. -/
theorem coeff_oddPart_of_odd (p : R[X]) {k : ℕ} (hk : Odd k) :
    p.oddPart.coeff k = p.coeff k := by simp [hk]

/-- For even `k : ℕ`, `(p.oddPart).coeff k = 0`. -/
theorem coeff_oddPart_of_even (p : R[X]) {k : ℕ} (hk : Even k) :
    p.oddPart.coeff k = 0 := by simp [Nat.not_odd_iff_even.mpr hk]

/-- Every polynomial `p : R[X]` over a semiring `R` decomposes as `p.evenPart + p.oddPart = p`. -/
theorem evenPart_add_oddPart (p : R[X]) : p.evenPart + p.oddPart = p := by
  ext k; rw [coeff_add]
  rcases Nat.even_or_odd k with hk | hk
  · rw [coeff_evenPart_of_even p hk, coeff_oddPart_of_even p hk, add_zero]
  · rw [coeff_evenPart_of_odd p hk, coeff_oddPart_of_odd p hk, zero_add]

/-- The even part `p.evenPart` of any polynomial `p : R[X]` over a semiring `R` is even. -/
theorem isEven_evenPart (p : R[X]) : p.evenPart.IsEven := fun _ hk ↦ coeff_evenPart_of_odd p hk

/-- The odd part `p.oddPart` of any polynomial `p : R[X]` over a semiring `R` is odd. -/
theorem isOdd_oddPart (p : R[X]) : p.oddPart.IsOdd := fun _ hk ↦ coeff_oddPart_of_even p hk

/-- Over any semiring `R`, `(p + q).evenPart = p.evenPart + q.evenPart`. -/
@[simp] theorem evenPart_add (p q : R[X]) : (p + q).evenPart = p.evenPart + q.evenPart := by
  ext k; simp [coeff_evenPart]; split_ifs <;> simp

/-- Over any semiring `R`, `(p + q).oddPart = p.oddPart + q.oddPart`. -/
@[simp] theorem oddPart_add (p q : R[X]) : (p + q).oddPart = p.oddPart + q.oddPart := by
  ext k; simp [coeff_oddPart]; split_ifs <;> simp

/-- Over any semiring `R`, taking the even part commutes with any zero-preserving scalar action. -/
@[simp] theorem evenPart_smul {M : Type*} [SMulZeroClass M R] (c : M) (p : R[X]) :
    (c • p).evenPart = c • p.evenPart := by ext k; simp [coeff_evenPart]

/-- Over any semiring `R`, taking the odd part commutes with any zero-preserving scalar action. -/
@[simp] theorem oddPart_smul {M : Type*} [SMulZeroClass M R] (c : M) (p : R[X]) :
    (c • p).oddPart = c • p.oddPart := by ext k; simp [coeff_oddPart]

/-- Over any semiring `R`, `Polynomial.evenPartLinearMap` bundles `p ↦ p.evenPart` as an
`R`-linear endomorphism of `R[X]`. -/
noncomputable def evenPartLinearMap : R[X] →ₗ[R] R[X] where
  toFun := evenPart
  map_add' := evenPart_add
  map_smul' := evenPart_smul

/-- Definitional expansion of `Polynomial.evenPartLinearMap`. -/
theorem evenPartLinearMap_def :
    (evenPartLinearMap : R[X] →ₗ[R] R[X]) =
      { toFun := evenPart, map_add' := evenPart_add, map_smul' := evenPart_smul } := rfl

/-- Over any semiring `R`, `Polynomial.oddPartLinearMap` bundles `p ↦ p.oddPart` as an
`R`-linear endomorphism of `R[X]`. -/
noncomputable def oddPartLinearMap : R[X] →ₗ[R] R[X] where
  toFun := oddPart
  map_add' := oddPart_add
  map_smul' := oddPart_smul

/-- Definitional expansion of `Polynomial.oddPartLinearMap`. -/
theorem oddPartLinearMap_def :
    (oddPartLinearMap : R[X] →ₗ[R] R[X]) =
      { toFun := oddPart, map_add' := oddPart_add, map_smul' := oddPart_smul } := rfl

/-- Applying `Polynomial.evenPartLinearMap` to `p` returns `p.evenPart`. -/
@[simp, grind =]
theorem evenPartLinearMap_apply (p : R[X]) : evenPartLinearMap p = p.evenPart := rfl

/-- Applying `Polynomial.oddPartLinearMap` to `p` returns `p.oddPart`. -/
@[simp, grind =] theorem oddPartLinearMap_apply (p : R[X]) : oddPartLinearMap p = p.oddPart := rfl

/-- Every even polynomial `p : R[X]` over a semiring `R` equals `p.evenPart`. -/
theorem IsEven.evenPart_eq {p : R[X]} (hp : p.IsEven) : p.evenPart = p := by
  ext k
  exact (Nat.even_or_odd k).elim (coeff_evenPart_of_even p) fun hk ↦
    (coeff_evenPart_of_odd p hk).trans (hp k hk).symm

/-- Every even polynomial `p : R[X]` over a semiring `R` has `p.oddPart = 0`. -/
theorem IsEven.oddPart_eq_zero {p : R[X]} (hp : p.IsEven) : p.oddPart = 0 := by
  ext k; rw [coeff_zero]
  exact (Nat.even_or_odd k).elim (coeff_oddPart_of_even p) fun hk ↦
    (coeff_oddPart_of_odd p hk).trans (hp k hk)

/-- Over any semiring `R`, `p.IsEven ↔ p.evenPart = p`. -/
theorem isEven_iff_evenPart_eq {p : R[X]} : p.IsEven ↔ p.evenPart = p :=
  ⟨IsEven.evenPart_eq, fun h ↦ h ▸ isEven_evenPart p⟩

/-- Over any semiring `R`, `p.IsEven ↔ p.oddPart = 0`. -/
theorem isEven_iff_oddPart_eq_zero {p : R[X]} : p.IsEven ↔ p.oddPart = 0 :=
  ⟨IsEven.oddPart_eq_zero, fun h ↦
    (by simpa [h] using evenPart_add_oddPart p : p.evenPart = p) ▸ isEven_evenPart p⟩

/-- Every odd polynomial `p : R[X]` over a semiring `R` equals `p.oddPart`. -/
theorem IsOdd.oddPart_eq {p : R[X]} (hp : p.IsOdd) : p.oddPart = p := by
  ext k
  exact (Nat.even_or_odd k).elim (fun hk ↦ (coeff_oddPart_of_even p hk).trans (hp k hk).symm)
    (coeff_oddPart_of_odd p)

/-- Every odd polynomial `p : R[X]` over a semiring `R` has `p.evenPart = 0`. -/
theorem IsOdd.evenPart_eq_zero {p : R[X]} (hp : p.IsOdd) : p.evenPart = 0 := by
  ext k; rw [coeff_zero]
  exact (Nat.even_or_odd k).elim (fun hk ↦ (coeff_evenPart_of_even p hk).trans (hp k hk))
    (coeff_evenPart_of_odd p)

/-- Over any semiring `R`, `p.IsOdd ↔ p.oddPart = p`. -/
theorem isOdd_iff_oddPart_eq {p : R[X]} : p.IsOdd ↔ p.oddPart = p :=
  ⟨IsOdd.oddPart_eq, fun h ↦ h ▸ isOdd_oddPart p⟩

/-- Over any semiring `R`, `p.IsOdd ↔ p.evenPart = 0`. -/
theorem isOdd_iff_evenPart_eq_zero {p : R[X]} : p.IsOdd ↔ p.evenPart = 0 :=
  ⟨IsOdd.evenPart_eq_zero, fun h ↦
    (by simpa [h] using evenPart_add_oddPart p : p.oddPart = p) ▸ isOdd_oddPart p⟩

/-- Idempotence of the even-part projection: `p.evenPart.evenPart = p.evenPart`. -/
@[simp] theorem evenPart_evenPart (p : R[X]) : p.evenPart.evenPart = p.evenPart :=
  (isEven_evenPart p).evenPart_eq

/-- Idempotence of the odd-part projection: `p.oddPart.oddPart = p.oddPart`. -/
@[simp] theorem oddPart_oddPart (p : R[X]) : p.oddPart.oddPart = p.oddPart :=
  (isOdd_oddPart p).oddPart_eq

/-- Orthogonality of parity projections: `p.oddPart.evenPart = 0`. -/
@[simp] theorem evenPart_oddPart (p : R[X]) : p.oddPart.evenPart = 0 :=
  (isOdd_oddPart p).evenPart_eq_zero

/-- Orthogonality of parity projections: `p.evenPart.oddPart = 0`. -/
@[simp] theorem oddPart_evenPart (p : R[X]) : p.evenPart.oddPart = 0 :=
  (isEven_evenPart p).oddPart_eq_zero

/-- Over any semiring `R`, if `q : R[X]` is even, `r : R[X]` is odd, and `q + r = p`, then
`q = p.evenPart`. -/
theorem eq_evenPart_of_isEven_of_isOdd_add_eq {p q r : R[X]}
    (hq : q.IsEven) (hr : r.IsOdd) (h : q + r = p) : q = p.evenPart := by
  rw [← h, evenPart_add, hq.evenPart_eq, hr.evenPart_eq_zero, add_zero]

/-- Over any semiring `R`, if `q : R[X]` is even, `r : R[X]` is odd, and `q + r = p`, then
`r = p.oddPart`. -/
theorem eq_oddPart_of_isEven_of_isOdd_add_eq {p q r : R[X]}
    (hq : q.IsEven) (hr : r.IsOdd) (h : q + r = p) : r = p.oddPart := by
  rw [← h, oddPart_add, hq.oddPart_eq_zero, hr.oddPart_eq, zero_add]

/-- Over any semiring `R`, if `q₁, q₂ : R[X]` are even, `r₁, r₂ : R[X]` are odd, and
`q₁ + r₁ = q₂ + r₂`, then `q₁ = q₂`. -/
theorem isEven_eq_of_add_eq {q₁ q₂ r₁ r₂ : R[X]}
    (hq₁ : q₁.IsEven) (hq₂ : q₂.IsEven) (hr₁ : r₁.IsOdd) (hr₂ : r₂.IsOdd)
    (h : q₁ + r₁ = q₂ + r₂) : q₁ = q₂ :=
  (eq_evenPart_of_isEven_of_isOdd_add_eq hq₁ hr₁ h).trans
    (eq_evenPart_of_isEven_of_isOdd_add_eq hq₂ hr₂ rfl).symm

/-- Over any semiring `R`, if `q₁, q₂ : R[X]` are even, `r₁, r₂ : R[X]` are odd, and
`q₁ + r₁ = q₂ + r₂`, then `r₁ = r₂`. -/
theorem isOdd_eq_of_add_eq {q₁ q₂ r₁ r₂ : R[X]}
    (hq₁ : q₁.IsEven) (hq₂ : q₂.IsEven) (hr₁ : r₁.IsOdd) (hr₂ : r₂.IsOdd)
    (h : q₁ + r₁ = q₂ + r₂) : r₁ = r₂ :=
  (eq_oddPart_of_isEven_of_isOdd_add_eq hq₁ hr₁ h).trans
    (eq_oddPart_of_isEven_of_isOdd_add_eq hq₂ hr₂ rfl).symm

end EvenOddParts

section CompositionParity

variable {R : Type*} [Semiring R] {p q : R[X]}

variable (p) in
/-- Over any semiring `R`, for any `p : R[X]` and any even `q : R[X]`, `p.comp q` is even. -/
theorem IsEven.comp_left (hq : q.IsEven) : (p.comp q).IsEven := by
  rw [comp, eval₂_eq_sum, Polynomial.sum]
  exact IsEven.sum p.support fun k _ ↦ (isEven_C (p.coeff k)).mul (hq.pow k)

/-- Over any semiring `R`, the composition `p.comp q` of an even polynomial `p` with an odd
polynomial `q` is even. -/
theorem IsEven.comp_isOdd (hp : p.IsEven) (hq : q.IsOdd) : (p.comp q).IsEven := by
  rw [← hp.evenPart_eq, evenPart, comp, eval₂_sum, Polynomial.sum]
  refine IsEven.sum p.support fun k _ ↦ ?_
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, eval₂_monomial]
    exact (isEven_C (p.coeff k)).mul (hq.pow_of_even hk)
  · simp only [hk, ↓reduceIte, eval₂_zero]; exact IsEven.zero

/-- Over any semiring `R`, the composition `p.comp q` of an odd polynomial `p` with an odd
polynomial `q` is odd. -/
theorem IsOdd.comp_isOdd (hp : p.IsOdd) (hq : q.IsOdd) : (p.comp q).IsOdd := by
  rw [← hp.oddPart_eq, oddPart, comp, eval₂_sum, Polynomial.sum]
  refine IsOdd.sum p.support fun k _ ↦ ?_
  by_cases hk : Odd k
  · simp only [hk, ↓reduceIte, eval₂_monomial]
    exact (isEven_C (p.coeff k)).mul_isOdd (hq.pow_of_odd hk)
  · simp only [hk, ↓reduceIte, eval₂_zero]; exact IsOdd.zero

/-- Characteristic-free extension of `Polynomial.exists_eq_comp_X_sq_of_comp_neg_X_eq` from
`TauCeti.Algebra.Polynomial.EvenComp`: over any commutative semiring `R` (including characteristic
`2`), every `p : R[X]` satisfying `p.IsEven` is a polynomial in `X ^ 2`, namely
`p = (contract 2 p).comp (X ^ 2)`. -/
theorem IsEven.exists_eq_comp_X_sq {S : Type*} [CommSemiring S] {p : S[X]} (hp : p.IsEven) :
    ∃ r : S[X], p = r.comp (X ^ 2) := by
  refine ⟨contract 2 p, ?_⟩
  rw [← expand_eq_comp_X_pow]
  ext n
  rw [coeff_expand two_pos]
  split_ifs with hn
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hn]
  · exact hp n (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd]))

/-- Over any commutative semiring `R`, `p : R[X]` satisfies `p.IsEven` if and only if `p` is a
polynomial in `X ^ 2`. -/
theorem isEven_iff_exists_eq_comp_X_sq {S : Type*} [CommSemiring S] {p : S[X]} :
    p.IsEven ↔ ∃ r : S[X], p = r.comp (X ^ 2) :=
  ⟨IsEven.exists_eq_comp_X_sq,
    fun ⟨r, hr⟩ ↦ hr ▸ IsEven.comp_left r (isEven_X_pow_of_even even_two)⟩

/-- Over any commutative semiring `R`, every odd polynomial `p : R[X]` factors as
`p = X * r.comp (X ^ 2)` for some `r : R[X]`. -/
theorem IsOdd.exists_eq_X_mul_comp_X_sq {S : Type*} [CommSemiring S] {p : S[X]} (hp : p.IsOdd) :
    ∃ r : S[X], p = X * r.comp (X ^ 2) := by
  have hev : p.divX.IsEven := fun k hk ↦ by
    rw [coeff_divX]
    exact hp (k + 1) (hk.add_odd odd_one)
  obtain ⟨r, hr⟩ := hev.exists_eq_comp_X_sq
  refine ⟨r, ?_⟩
  have hdiv := X_mul_divX_add p
  rw [hp.coeff_zero_eq_zero, map_zero, add_zero, hr] at hdiv
  exact hdiv.symm

end CompositionParity

section RingParity

variable {R : Type*} [Ring R]

/-- Negation preserves even polynomials over any ring. -/
theorem IsEven.neg {p : R[X]} (hp : p.IsEven) : (-p).IsEven := fun k hk ↦ by
  rw [coeff_neg, hp k hk, neg_zero]

/-- Negation preserves odd polynomials over any ring. -/
theorem IsOdd.neg {p : R[X]} (hp : p.IsOdd) : (-p).IsOdd := fun k hk ↦ by
  rw [coeff_neg, hp k hk, neg_zero]

/-- Over any ring `R`, `-p` is even if and only if `p` is even. -/
theorem isEven_neg_iff {p : R[X]} : (-p).IsEven ↔ p.IsEven :=
  ⟨fun h ↦ neg_neg p ▸ h.neg, IsEven.neg⟩

/-- Over any ring `R`, `-p` is odd if and only if `p` is odd. -/
theorem isOdd_neg_iff {p : R[X]} : (-p).IsOdd ↔ p.IsOdd :=
  ⟨fun h ↦ neg_neg p ▸ h.neg, IsOdd.neg⟩

/-- Even polynomials over any ring are closed under subtraction. -/
theorem IsEven.sub {p q : R[X]} (hp : p.IsEven) (hq : q.IsEven) : (p - q).IsEven :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

/-- Odd polynomials over any ring are closed under subtraction. -/
theorem IsOdd.sub {p q : R[X]} (hp : p.IsOdd) (hq : q.IsOdd) : (p - q).IsOdd :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

/-- The polynomial `-X : R[X]` over any ring `R` is odd. -/
theorem isOdd_neg_X : (-X : R[X]).IsOdd := isOdd_X.neg

/-- Over any ring `R`, multiplying an even polynomial on the left by `-X` yields an odd
polynomial. -/
theorem IsEven.neg_X_mul {p : R[X]} (hp : p.IsEven) : (-X * p).IsOdd :=
  isOdd_neg_X.mul_isEven hp

/-- Over any ring `R`, multiplying an odd polynomial on the left by `-X` yields an even
polynomial. -/
theorem IsOdd.neg_X_mul {p : R[X]} (hp : p.IsOdd) : (-X * p).IsEven :=
  isOdd_neg_X.mul hp

/-- Taking the even part commutes with negation over any ring: `(-p).evenPart = -p.evenPart`. -/
@[simp] theorem evenPart_neg (p : R[X]) : (-p).evenPart = -p.evenPart := evenPartLinearMap.map_neg p

/-- Taking the odd part commutes with negation over any ring: `(-p).oddPart = -p.oddPart`. -/
@[simp] theorem oddPart_neg (p : R[X]) : (-p).oddPart = -p.oddPart := oddPartLinearMap.map_neg p

/-- Taking the even part commutes with subtraction over any ring:
`(p - q).evenPart = p.evenPart - q.evenPart`. -/
@[simp] theorem evenPart_sub (p q : R[X]) : (p - q).evenPart = p.evenPart - q.evenPart :=
  evenPartLinearMap.map_sub p q

/-- Taking the odd part commutes with subtraction over any ring:
`(p - q).oddPart = p.oddPart - q.oddPart`. -/
@[simp] theorem oddPart_sub (p q : R[X]) : (p - q).oddPart = p.oddPart - q.oddPart :=
  oddPartLinearMap.map_sub p q

/-- Evaluating an even polynomial along a semiring homomorphism into a ring at `-x` equals its
evaluation at `x`. -/
theorem IsEven.eval₂_neg {S : Type*} [Semiring S] {T : Type*} [Ring T] (f : S →+* T)
    {p : S[X]} (hp : p.IsEven) (x : T) : p.eval₂ f (-x) = p.eval₂ f x := by
  conv_lhs => rw [← hp.evenPart_eq]
  conv_rhs => rw [← hp.evenPart_eq]
  rw [evenPart, eval₂_sum, eval₂_sum, Polynomial.sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, eval₂_monomial, hk.neg_pow]
  · simp only [hk, ↓reduceIte, eval₂_zero]

/-- Evaluating an odd polynomial along a semiring homomorphism into a ring at `-x` negates its
evaluation at `x`. -/
theorem IsOdd.eval₂_neg {S : Type*} [Semiring S] {T : Type*} [Ring T] (f : S →+* T)
    {p : S[X]} (hp : p.IsOdd) (x : T) : p.eval₂ f (-x) = -p.eval₂ f x := by
  conv_lhs => rw [← hp.oddPart_eq]
  conv_rhs => rw [← hp.oddPart_eq]
  rw [oddPart, eval₂_sum, eval₂_sum, Polynomial.sum, Polynomial.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : Odd k
  · simp only [hk, ↓reduceIte, eval₂_monomial, hk.neg_pow, mul_neg]
  · simp only [hk, ↓reduceIte, eval₂_zero, neg_zero]

/-- Evaluating an even polynomial `p : R[X]` at `-x` over any ring `R` equals `p.eval x`. -/
theorem IsEven.eval_neg {p : R[X]} (hp : p.IsEven) (x : R) : p.eval (-x) = p.eval x :=
  hp.eval₂_neg (RingHom.id R) x

/-- Evaluating an odd polynomial `p : R[X]` at `-x` over any ring `R` equals `-p.eval x`. -/
theorem IsOdd.eval_neg {p : R[X]} (hp : p.IsOdd) (x : R) : p.eval (-x) = -p.eval x :=
  hp.eval₂_neg (RingHom.id R) x

/-- Over any ring `R`, if `p : R[X]` is even when `n : ℕ` is even and odd when `n` is odd, then
`p.eval (-x) = (-1) ^ n * p.eval x` for every `x : R`. -/
theorem eval_neg_eq_neg_one_pow_mul {p : R[X]} {n : ℕ}
    (he : Even n → p.IsEven) (ho : Odd n → p.IsOdd) (x : R) :
    p.eval (-x) = (-1) ^ n * p.eval x := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(he hn).eval_neg, hn.neg_one_pow, one_mul]
  · rw [(ho hn).eval_neg, hn.neg_one_pow, neg_one_mul]

/-- Over any ring `R`, `(p.comp (-X)).coeff k = (-1) ^ k * p.coeff k` for every `p : R[X]` and
`k : ℕ`. -/
@[simp] theorem comp_neg_X_coeff (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1) ^ k * p.coeff k :=
  coeff_comp_neg_X p k

/-- Over any ring `R` (including in characteristic `2`), every even polynomial `p : R[X]`
satisfies `p.comp (-X) = p`. -/
theorem IsEven.comp_neg_X {p : R[X]} (hp : p.IsEven) : p.comp (-X) = p := by
  ext k; rw [coeff_comp_neg_X]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [hp k hk, mul_zero]

/-- Over any ring `R` (including in characteristic `2`), every odd polynomial `p : R[X]`
satisfies `p.comp (-X) = -p`. -/
theorem IsOdd.comp_neg_X {p : R[X]} (hp : p.IsOdd) : p.comp (-X) = -p := by
  ext k; rw [coeff_comp_neg_X, coeff_neg]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hp k hk, mul_zero, neg_zero]
  · rw [hk.neg_one_pow, neg_one_mul]

/-- Over any ring `R`, substituting `-X` into `p : R[X]` yields
`p.comp (-X) = p.evenPart - p.oddPart`. -/
theorem comp_neg_X_eq_evenPart_sub_oddPart (p : R[X]) :
    p.comp (-X) = p.evenPart - p.oddPart := by
  conv_lhs => rw [← evenPart_add_oddPart p]
  rw [add_comp, (isEven_evenPart p).comp_neg_X, (isOdd_oddPart p).comp_neg_X, ← sub_eq_add_neg]

/-- Over any ring `R`, `(p.comp (-X)).evenPart = p.evenPart` for every `p : R[X]`. -/
@[simp] theorem evenPart_comp_neg_X (p : R[X]) : (p.comp (-X)).evenPart = p.evenPart := by
  rw [comp_neg_X_eq_evenPart_sub_oddPart, evenPart_sub, evenPart_evenPart, evenPart_oddPart,
    sub_zero]

/-- Over any ring `R`, `(p.comp (-X)).oddPart = -p.oddPart` for every `p : R[X]`. -/
@[simp] theorem oddPart_comp_neg_X (p : R[X]) : (p.comp (-X)).oddPart = -p.oddPart := by
  rw [comp_neg_X_eq_evenPart_sub_oddPart, oddPart_sub, oddPart_evenPart, oddPart_oddPart, zero_sub]

/-- Over any ring `R`, `(2 : ℕ) • p.evenPart = p + p.comp (-X)`. -/
theorem two_nsmul_evenPart (p : R[X]) : (2 : ℕ) • p.evenPart = p + p.comp (-X) := by
  calc
    (2 : ℕ) • p.evenPart = (p.evenPart + p.oddPart) + (p.evenPart - p.oddPart) := by
      rw [two_nsmul]; abel
    _ = p + p.comp (-X) := by rw [evenPart_add_oddPart, comp_neg_X_eq_evenPart_sub_oddPart]

/-- Over any ring `R`, `(2 : ℕ) • p.oddPart = p - p.comp (-X)`. -/
theorem two_nsmul_oddPart (p : R[X]) : (2 : ℕ) • p.oddPart = p - p.comp (-X) := by
  calc
    (2 : ℕ) • p.oddPart = (p.evenPart + p.oddPart) - (p.evenPart - p.oddPart) := by
      rw [two_nsmul]; abel
    _ = p - p.comp (-X) := by rw [evenPart_add_oddPart, comp_neg_X_eq_evenPart_sub_oddPart]

/-- Over any ring `R`, if `p : R[X]` is even when `n : ℕ` is even and odd when `n` is odd, then
`p.comp (-X) = (-1) ^ n * p`. -/
theorem comp_neg_X_eq_neg_one_pow_mul {p : R[X]} {n : ℕ}
    (he : Even n → p.IsEven) (ho : Odd n → p.IsOdd) :
    p.comp (-X) = (-1) ^ n * p := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(he hn).comp_neg_X, hn.neg_one_pow, one_mul]
  · rw [(ho hn).comp_neg_X, hn.neg_one_pow, neg_one_mul]

/-- Over any `ℕ`-torsion-free ring `R` (`NoZeroSMulDivisors ℕ R`), if `p.comp (-X) = p`, then
`p.IsEven`. -/
theorem isEven_of_comp_neg_X [NoZeroSMulDivisors ℕ R] {p : R[X]} (h : p.comp (-X) = p) :
    p.IsEven := by
  rw [isEven_iff]; intro k hk
  have hc : (p.comp (-X)).coeff k = p.coeff k := congr_arg (fun q ↦ q.coeff k) h
  rw [coeff_comp_neg_X, hk.neg_one_pow, neg_one_mul] at hc
  have h2 : (2 : ℕ) • p.coeff k = 0 := by rw [two_nsmul, ← neg_eq_iff_add_eq_zero.mp hc]
  exact (smul_eq_zero.mp h2).resolve_left (by decide)

/-- Over any `ℕ`-torsion-free ring `R` (`NoZeroSMulDivisors ℕ R`), `p.IsEven ↔ p.comp (-X) = p`. -/
theorem isEven_iff_comp_neg_X [NoZeroSMulDivisors ℕ R] {p : R[X]} :
    p.IsEven ↔ p.comp (-X) = p :=
  ⟨IsEven.comp_neg_X, isEven_of_comp_neg_X⟩

/-- Over any `ℕ`-torsion-free ring `R` (`NoZeroSMulDivisors ℕ R`), if `p.comp (-X) = -p`, then
`p.IsOdd`. -/
theorem isOdd_of_comp_neg_X [NoZeroSMulDivisors ℕ R] {p : R[X]} (h : p.comp (-X) = -p) :
    p.IsOdd := by
  rw [isOdd_iff]; intro k hk
  have hc : (p.comp (-X)).coeff k = (-p).coeff k := congr_arg (fun q ↦ q.coeff k) h
  rw [coeff_comp_neg_X, hk.neg_one_pow, one_mul, coeff_neg] at hc
  have h2 : (2 : ℕ) • p.coeff k = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp hc
  exact (smul_eq_zero.mp h2).resolve_left (by decide)

/-- Over any `ℕ`-torsion-free ring `R` (`NoZeroSMulDivisors ℕ R`), `p.IsOdd ↔ p.comp (-X) = -p`. -/
theorem isOdd_iff_comp_neg_X [NoZeroSMulDivisors ℕ R] {p : R[X]} :
    p.IsOdd ↔ p.comp (-X) = -p :=
  ⟨IsOdd.comp_neg_X, isOdd_of_comp_neg_X⟩

end RingParity

section CommSemiringAeval

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Evaluating an even polynomial `p : R[X]` via `Polynomial.aeval` at `-a` in any (possibly
noncommutative) `R`-algebra ring `A` equals `aeval a p`. -/
theorem IsEven.aeval_neg {p : R[X]} (hp : p.IsEven) (a : A) : aeval (-a) p = aeval a p :=
  hp.eval₂_neg (algebraMap R A) a

/-- Evaluating an odd polynomial `p : R[X]` via `Polynomial.aeval` at `-a` in any (possibly
noncommutative) `R`-algebra ring `A` equals `-aeval a p`. -/
theorem IsOdd.aeval_neg {p : R[X]} (hp : p.IsOdd) (a : A) : aeval (-a) p = -aeval a p :=
  hp.eval₂_neg (algebraMap R A) a

/-- Over any commutative semiring `R` and `R`-algebra ring `A`, if `p : R[X]` is even when `n : ℕ`
is even and odd when `n` is odd, then `aeval (-a) p = ((-1 : ℤ) ^ n) • aeval a p`. -/
theorem aeval_neg_eq_neg_one_pow_zsmul {p : R[X]} {n : ℕ}
    (he : Even n → p.IsEven) (ho : Odd n → p.IsOdd) (a : A) :
    aeval (-a) p = (-1 : ℤ) ^ n • aeval a p := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(he hn).aeval_neg, hn.neg_one_pow, one_smul]
  · rw [(ho hn).aeval_neg, hn.neg_one_pow, neg_one_smul]

/-- Over any commutative semiring `R` and `R`-algebra ring `A`, if `p : R[X]` is even when `n : ℕ`
is even and odd when `n` is odd, then `aeval (-a) p = (-1 : A) ^ n * aeval a p`. -/
theorem aeval_neg_eq_neg_one_pow_mul {p : R[X]} {n : ℕ}
    (he : Even n → p.IsEven) (ho : Odd n → p.IsOdd) (a : A) :
    aeval (-a) p = (-1 : A) ^ n * aeval a p := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(he hn).aeval_neg, hn.neg_one_pow, one_mul]
  · rw [(ho hn).aeval_neg, hn.neg_one_pow, neg_one_mul]

end CommSemiringAeval

section CommRingComp

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `Polynomial.compNegXAlgEquiv` is the involutive `R`-algebra
automorphism `p ↦ p.comp (-X)` of `R[X]`. -/
noncomputable def compNegXAlgEquiv : R[X] ≃ₐ[R] R[X] :=
  algEquivOfCompEqX (-X) (-X) (by simp) (by simp)

/-- Definitional expansion of `Polynomial.compNegXAlgEquiv`. -/
theorem compNegXAlgEquiv_def :
    (compNegXAlgEquiv : R[X] ≃ₐ[R] R[X]) =
      algEquivOfCompEqX (-X) (-X) (by simp) (by simp) := rfl

/-- Applying `Polynomial.compNegXAlgEquiv` to `p` computes `p.comp (-X)`. -/
@[simp, grind =] theorem compNegXAlgEquiv_apply (p : R[X]) : compNegXAlgEquiv p = p.comp (-X) := rfl

/-- `Polynomial.compNegXAlgEquiv` is its own inverse algebra automorphism. -/
@[simp, grind =] theorem compNegXAlgEquiv_symm :
    (compNegXAlgEquiv : R[X] ≃ₐ[R] R[X]).symm = compNegXAlgEquiv := rfl

/-- Over any commutative ring `R` and `R`-algebra ring `A`, if `p : R[X]` is even when `n : ℕ` is
even and odd when `n` is odd, then `aeval (-a) p = (-1 : R) ^ n • aeval a p`. -/
theorem aeval_neg_eq_neg_one_pow_smul {A : Type*} [Ring A] [Algebra R A] {p : R[X]} {n : ℕ}
    (he : Even n → p.IsEven) (ho : Odd n → p.IsOdd) (a : A) :
    aeval (-a) p = (-1 : R) ^ n • aeval a p := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [(he hn).aeval_neg, hn.neg_one_pow, one_smul]
  · rw [(ho hn).aeval_neg, hn.neg_one_pow, neg_one_smul]

end CommRingComp

section ConcreteWitnesses

/-- The integer polynomial `X ^ 2 + 1 : ℤ[X]` is even. -/
theorem isEven_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).IsEven :=
  (isEven_X_pow_of_even even_two).add isEven_one

/-- The integer polynomial `X ^ 2 + 1 : ℤ[X]` is not odd. -/
theorem not_isOdd_X_sq_add_one : ¬ (X ^ 2 + 1 : ℤ[X]).IsOdd := fun h ↦ by
  have h0 := h.coeff_zero_eq_zero; simp at h0

/-- The integer polynomial `X ^ 3 - X : ℤ[X]` is odd. -/
theorem isOdd_X_cube_sub_X : (X ^ 3 - X : ℤ[X]).IsOdd :=
  (isOdd_X_pow_of_odd ⟨1, rfl⟩).sub isOdd_X

/-- The integer polynomial `X ^ 3 - X : ℤ[X]` is not even. -/
theorem not_isEven_X_cube_sub_X : ¬ (X ^ 3 - X : ℤ[X]).IsEven := fun h ↦ by
  have h1 := h 1 odd_one; simp at h1

/-- The integer polynomial `X + 1 : ℤ[X]` is not even. -/
theorem not_isEven_X_add_one : ¬ (X + 1 : ℤ[X]).IsEven := fun h ↦ by
  have h1 := h 1 odd_one; simp [coeff_one] at h1

/-- The integer polynomial `X + 1 : ℤ[X]` is not odd. -/
theorem not_isOdd_X_add_one : ¬ (X + 1 : ℤ[X]).IsOdd := fun h ↦ by
  have h0 := h.coeff_zero_eq_zero; simp at h0

end ConcreteWitnesses

section AlternatingGeometricPolynomials

/-- The alternating geometric sum polynomial `Φₙ(X) = ∑ j ∈ range n, (-X) ^ j` in `ℤ[X]`, which
equals `(X ^ n + 1) / (X + 1)` for odd `n` and represents the Alexander polynomial of the
`2`-bridge torus knot `T(2, n)`. -/
noncomputable def altGeomPoly : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => altGeomPoly n + (-X) ^ n

/-- Base case `n = 0` of `Polynomial.altGeomPoly`: `altGeomPoly 0 = 0`. -/
@[simp, grind =] theorem altGeomPoly_zero : altGeomPoly 0 = 0 := rfl

/-- Step recurrence for `Polynomial.altGeomPoly`: `altGeomPoly (n + 1) = altGeomPoly n + (-X) ^ n`.
-/
@[simp, grind =] theorem altGeomPoly_succ (n : ℕ) :
    altGeomPoly (n + 1) = altGeomPoly n + (-X) ^ n := rfl

/-- Closed-sum characterization `altGeomPoly n = ∑ j ∈ range n, (-X) ^ j` in `ℤ[X]` for every
`n : ℕ`. -/
theorem altGeomPoly_eq_sum (n : ℕ) :
    altGeomPoly n = ∑ j ∈ Finset.range n, (-X) ^ j := by
  induction n with
  | zero => simp
  | succ k ih => rw [altGeomPoly_succ, ih, Finset.sum_range_succ]

/-- Closed form `altGeomPoly 1 = 1`. -/
theorem altGeomPoly_one : altGeomPoly 1 = 1 := by simp

/-- Closed form `altGeomPoly 2 = 1 - X`. -/
theorem altGeomPoly_two : altGeomPoly 2 = 1 - X := by simp; ring

/-- Closed form `altGeomPoly 3 = X ^ 2 - X + 1`. -/
theorem altGeomPoly_three : altGeomPoly 3 = X ^ 2 - X + 1 := by simp; ring

/-- Coefficient formula for `Polynomial.altGeomPoly`: `(altGeomPoly n).coeff k` equals `(-1) ^ k`
for `k < n` and `0` for `k ≥ n`. -/
@[simp, grind =] theorem coeff_altGeomPoly (n k : ℕ) :
    (altGeomPoly n).coeff k = if k < n then (-1) ^ k else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hpow : (-X : ℤ[X]) ^ m = C ((-1) ^ m) * X ^ m := by
      rw [← neg_one_mul, mul_pow]; simp
    rw [altGeomPoly_succ, coeff_add, ih, hpow, coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne]
    · simp
    · simp [Nat.not_lt.mpr hgt.le, Nat.not_lt.mpr hgt, hgt.ne']

/-- Telescoping identity `(X + 1) * altGeomPoly n = 1 - (-X) ^ n` in `ℤ[X]` for all `n : ℕ`. -/
theorem X_add_one_mul_altGeomPoly (n : ℕ) :
    (X + 1) * altGeomPoly n = 1 - (-X) ^ n := by
  simpa [altGeomPoly_eq_sum, sub_neg_eq_add, add_comm] using
    mul_neg_geom_sum (-X : ℤ[X]) n

/-- When `n` is odd, `(X + 1) * altGeomPoly n = X ^ n + 1` in `ℤ[X]`. -/
theorem X_add_one_mul_altGeomPoly_of_odd {n : ℕ} (hn : Odd n) :
    (X + 1) * altGeomPoly n = X ^ n + 1 := by
  rw [X_add_one_mul_altGeomPoly, hn.neg_pow, sub_neg_eq_add, add_comm]

/-- Closed-sum evaluation formula `(altGeomPoly n).eval x = ∑ j ∈ range n, (-x) ^ j` for every
`n : ℕ` and `x : ℤ`. -/
theorem eval_altGeomPoly (n : ℕ) (x : ℤ) :
    (altGeomPoly n).eval x = ∑ j ∈ Finset.range n, (-x) ^ j := by
  simp [altGeomPoly_eq_sum, eval_finsetSum]

/-- For odd `n`, evaluating `altGeomPoly n` at `1` gives `1`. -/
theorem eval_one_altGeomPoly_of_odd {n : ℕ} (hn : Odd n) :
    (altGeomPoly n).eval 1 = 1 := by
  simp [eval_altGeomPoly, Nat.not_even_iff_odd.mpr hn]

/-- For even `n`, evaluating `altGeomPoly n` at `1` gives `0`. -/
theorem eval_one_altGeomPoly_of_even {n : ℕ} (hn : Even n) :
    (altGeomPoly n).eval 1 = 0 := by
  simp [eval_altGeomPoly, hn]

/-- For `0 < n`, evaluating `altGeomPoly n` at `0` gives `1`. -/
theorem eval_zero_altGeomPoly {n : ℕ} (hn : 0 < n) :
    (altGeomPoly n).eval 0 = 1 := by
  simp [eval_altGeomPoly, hn.ne']

/-- Evaluating `altGeomPoly n` at `-1` gives `(n : ℤ)`. -/
@[simp] theorem eval_neg_one_altGeomPoly (n : ℕ) :
    (altGeomPoly n).eval (-1) = (n : ℤ) := by
  simp [eval_altGeomPoly]

/-- For odd `n`, the alternating geometric sum polynomial `altGeomPoly n` is monic. -/
theorem monic_altGeomPoly_of_odd {n : ℕ} (hn : Odd n) : (altGeomPoly n).Monic := by
  have h1 : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  refine h1.of_mul_monic_left ?_
  rw [X_add_one_mul_altGeomPoly_of_odd hn]
  simpa using monic_X_pow_add_C (1 : ℤ) hn.pos.ne'

/-- At `n = 0`, `(altGeomPoly 0).degree = ⊥`. -/
theorem degree_altGeomPoly_zero : (altGeomPoly 0).degree = ⊥ := by simp

/-- `altGeomPoly n = 0` in `ℤ[X]` if and only if `n = 0`. -/
@[simp] theorem altGeomPoly_eq_zero {n : ℕ} : altGeomPoly n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun h ↦ by simp [h]⟩
  have hc := congrArg (fun p ↦ p.coeff 0) h
  simp [Nat.pos_of_ne_zero hn] at hc

/-- For `0 < n`, `altGeomPoly n ≠ 0` in `ℤ[X]`. -/
theorem altGeomPoly_ne_zero {n : ℕ} (hn : 0 < n) : altGeomPoly n ≠ 0 :=
  altGeomPoly_eq_zero.not.mpr hn.ne'

/-- For every `0 < n`, `(altGeomPoly n).natDegree = n - 1`. -/
theorem natDegree_altGeomPoly {n : ℕ} (hn : 0 < n) : (altGeomPoly n).natDegree = n - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · simp [show ¬ k < n by omega]
  · simp [Nat.sub_lt hn Nat.one_pos]

/-- For every `0 < n`, `(altGeomPoly n).degree = ((n - 1 : ℕ) : WithBot ℕ)`. -/
theorem degree_altGeomPoly {n : ℕ} (hn : 0 < n) :
    (altGeomPoly n).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (altGeomPoly_ne_zero hn), natDegree_altGeomPoly hn]

/-- For odd `n`, `(altGeomPoly n).natDegree = n - 1`. -/
theorem natDegree_altGeomPoly_of_odd {n : ℕ} (hn : Odd n) :
    (altGeomPoly n).natDegree = n - 1 :=
  natDegree_altGeomPoly hn.pos

end AlternatingGeometricPolynomials

end Polynomial
