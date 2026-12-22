module

public import TauCeti.Algebra.Polynomial.AdditivePolynomial
public import TauCeti.FieldTheory.Finite.Frobenius

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Ore's $q$-Linearized Polynomials and Subspace Polynomials

Polynomials whose nonzero terms occur exclusively in degrees $q^i$ ($i \ge 0$) act as
$\mathbb{F}_q$-linear endomorphisms on every commutative $\mathbb{F}_q$-algebra and translate
polynomial multiplication into symbolic composition. Building on
`TauCeti.Algebra.Polynomial.AdditivePolynomial` and `TauCeti.FieldTheory.Finite.Frobenius`, this
module develops Ore's $q$-linearized lift $\mathcal{L}_q$, the submodule of $q$-linearized
polynomials, their coefficient, degree, and range dictionary, their $\mathbb{F}_q$-linear and
Frobenius operator evaluation, Ore's symbolic composition and divisibility theorem, root subspaces,
and the subspace polynomial theorem over finite fields.

## Main declarations

* `Polynomial.qLinearizedMap`, `Polynomial.IsQLinearized`, `Polynomial.qLinearizedSubmodule`:
  Ore's $R$-linear lift $\mathcal{L}_q : R[X] \to_R R[X]$, $q$-linearized polynomials, and their
  $R$-submodule in $R[X]$.
* `Polynomial.coeff_qLinearizedMap_pow`, `Polynomial.qLinearizedMap_injective`,
  `Polynomial.isQLinearized_iff_mem_range_qLinearizedMap`, `Polynomial.range_qLinearizedMap_eq`,
  `Polynomial.natDegree_qLinearizedMap`, `Polynomial.leadingCoeff_qLinearizedMap`,
  `Polynomial.monic_qLinearizedMap_iff`: coefficient, range, degree, and monicity dictionary.
* `Polynomial.IsQLinearized.evalLinearMap`, `Polynomial.aeval_qLinearizedMap_eq_frobeniusAlgHom`,
  `Polynomial.qLinearizedMap_comp`, `Polynomial.qLinearizedMap_dvd_iff`: $F$-linear evaluation,
  Frobenius operator bridge, symbolic composition, and divisibility over finite fields.
* `Polynomial.IsQLinearized.rootSubmodule`, `Submodule.subspacePolynomial`,
  `Submodule.isQLinearized_subspacePolynomial`: root subspaces and the nodal subspace polynomial
  $P_W(X) = \prod_{w \in W} (X - w)$ of a finite-dimensional $F$-subspace $W \subseteq K$.

## References

* Habibul Islam, Anna-Lena Horlemann, *Galois Hull Dimensions of Gabidulin Codes*,
  arXiv:2211.05068 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

/-! ### 1. Ore's $q$-Linearized Lift and $q$-Linearized Polynomials -/

namespace Polynomial

section Semiring
variable {R : Type*} [Semiring R]

variable (R) in
/-- Ore's $R$-linear $q$-linearized lift $\mathcal{L}_q : R[X] \to_R R[X]$ sending a polynomial
$f = \sum_i a_i X^i$ to $\sum_i a_i X^{q^i}$. -/
@[expose] noncomputable def qLinearizedMap (q : ℕ) : R[X] →ₗ[R] R[X] :=
  lsum fun i ↦ monomial (q ^ i)

variable (R) in
/-- Explicit unfolding of `Polynomial.qLinearizedMap` via `Polynomial.lsum`. -/
theorem qLinearizedMap_def (q : ℕ) : qLinearizedMap R q = lsum fun i ↦ monomial (q ^ i) := rfl

/-- Applying `Polynomial.qLinearizedMap` sums the lifted monomials `monomial (q ^ i) a` over the
support of `f`. -/
theorem qLinearizedMap_apply (q : ℕ) (f : R[X]) :
    qLinearizedMap R q f = f.sum fun i a ↦ monomial (q ^ i) a := by simp [qLinearizedMap]

/-- Ore's $q$-linearized lift sends `monomial i a` to `monomial (q ^ i) a`. -/
@[simp, grind =] theorem qLinearizedMap_monomial (q i : ℕ) (a : R) :
    qLinearizedMap R q (monomial i a) = monomial (q ^ i) a := by simp [qLinearizedMap]

/-- Ore's $q$-linearized lift sends `C a` to `C a * X`. -/
@[simp] theorem qLinearizedMap_C (q : ℕ) (a : R) : qLinearizedMap R q (C a) = C a * X := by
  rw [C_mul_X_eq_monomial, ← monomial_zero_left, qLinearizedMap_monomial, pow_zero]

/-- Ore's $q$-linearized lift sends `C a * X ^ i` to `C a * X ^ q ^ i`. -/
@[simp] theorem qLinearizedMap_C_mul_X_pow (q i : ℕ) (a : R) :
    qLinearizedMap R q (C a * X ^ i) = C a * X ^ q ^ i := by
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, qLinearizedMap_monomial]

/-- Ore's $q$-linearized lift sends `C a * X` to `C a * X ^ q`. -/
@[simp] theorem qLinearizedMap_C_mul_X (q : ℕ) (a : R) :
    qLinearizedMap R q (C a * X) = C a * X ^ q := by simpa using qLinearizedMap_C_mul_X_pow q 1 a

/-- Ore's $q$-linearized lift sends `X ^ i` to `X ^ q ^ i`. -/
@[simp] theorem qLinearizedMap_X_pow (q i : ℕ) :
    qLinearizedMap R q (X ^ i) = X ^ q ^ i := by simpa using qLinearizedMap_C_mul_X_pow q i (1 : R)

/-- Ore's $q$-linearized lift sends `X` to `X ^ q`. -/
@[simp] theorem qLinearizedMap_X (q : ℕ) :
    qLinearizedMap R q X = X ^ q := by simpa using qLinearizedMap_X_pow (R := R) q 1

/-- Ore's $q$-linearized lift sends `1` to `X`. -/
@[simp] theorem qLinearizedMap_one (q : ℕ) :
    qLinearizedMap R q 1 = X := by simpa using qLinearizedMap_C q (1 : R)

/-- Ore's $q$-linearized lift commutes with semiring homomorphisms on coefficients. -/
theorem map_qLinearizedMap {S : Type*} [Semiring S] (φ : R →+* S) (q : ℕ) (f : R[X]) :
    (qLinearizedMap R q f).map φ = qLinearizedMap S q (f.map φ) := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial i a => simp

/-- A polynomial $P \in R[X]$ is $q$-linearized if every nonzero coefficient of $P$ occurs in a
degree of the form $q^i$ ($i \ge 0$). -/
@[expose] def IsQLinearized (q : ℕ) (P : R[X]) : Prop :=
  ∀ m : ℕ, P.coeff m ≠ 0 → ∃ i : ℕ, m = q ^ i

/-- Explicit definitional unfolding of `Polynomial.IsQLinearized`. -/
theorem isQLinearized_def (q : ℕ) (P : R[X]) :
    P.IsQLinearized q = ∀ m : ℕ, P.coeff m ≠ 0 → ∃ i : ℕ, m = q ^ i := rfl

/-- Equivalence characterization of `Polynomial.IsQLinearized`. -/
@[simp, grind =] theorem isQLinearized_iff {q : ℕ} {P : R[X]} :
    P.IsQLinearized q ↔ ∀ m : ℕ, P.coeff m ≠ 0 → ∃ i : ℕ, m = q ^ i := Iff.rfl

/-- The zero polynomial is $q$-linearized for every natural number $q$. -/
theorem IsQLinearized.zero (q : ℕ) : IsQLinearized q (0 : R[X]) := by simp

/-- Sums of $q$-linearized polynomials are $q$-linearized. -/
theorem IsQLinearized.add {q : ℕ} {P Q : R[X]}
    (hP : P.IsQLinearized q) (hQ : Q.IsQLinearized q) : (P + Q).IsQLinearized q := by
  intro m hm
  rw [coeff_add] at hm
  by_cases hPm : P.coeff m = 0
  · exact hQ m (by simpa [hPm] using hm)
  · exact hP m hPm

/-- Scalar multiples of $q$-linearized polynomials are $q$-linearized. -/
theorem IsQLinearized.smul {M : Type*} [Semiring M] [Module M R]
    {q : ℕ} {P : R[X]} (hP : P.IsQLinearized q) (c : M) : (c • P).IsQLinearized q := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_smul_apply] at hm
  exact hP m (right_ne_zero_of_smul hm)

/-- Multiplying a $q$-linearized polynomial on the left by `C a` preserves `IsQLinearized`. -/
theorem IsQLinearized.C_mul {q : ℕ} {P : R[X]} (hP : P.IsQLinearized q) (a : R) :
    (C a * P).IsQLinearized q := by rw [← smul_eq_C_mul]; exact hP.smul a

/-- A monomial in degree $q^i$ is $q$-linearized. -/
theorem IsQLinearized.monomial (q i : ℕ) (a : R) :
    (Polynomial.monomial (q ^ i) a).IsQLinearized q := by
  intro m hm
  rw [coeff_monomial_apply] at hm
  split_ifs at hm with h
  · exact ⟨i, h⟩
  · exact False.elim (hm rfl)

/-- Every term `C a * X ^ q ^ i` is $q$-linearized. -/
theorem IsQLinearized.C_mul_X_pow (q i : ℕ) (a : R) : (C a * X ^ q ^ i).IsQLinearized q := by
  rw [C_mul_X_pow_eq_monomial]; exact IsQLinearized.monomial q i a

/-- Every linear monomial `C a * X` is $q$-linearized. -/
theorem IsQLinearized.C_mul_X (q : ℕ) (a : R) : (C a * X).IsQLinearized q := by
  simpa using IsQLinearized.C_mul_X_pow q 0 a

/-- Every pure power `X ^ q ^ i` is $q$-linearized. -/
theorem IsQLinearized.X_pow (q i : ℕ) : (Polynomial.X ^ q ^ i : R[X]).IsQLinearized q := by
  simpa only [map_one, one_mul] using IsQLinearized.C_mul_X_pow q i (1 : R)

/-- The indeterminate `X` is $q$-linearized for every $q$. -/
theorem IsQLinearized.X (q : ℕ) : (Polynomial.X : R[X]).IsQLinearized q := by
  simpa using IsQLinearized.C_mul_X q (1 : R)

/-- Mapping a $q$-linearized polynomial along a semiring homomorphism preserves `IsQLinearized`. -/
theorem IsQLinearized.map {S : Type*} [Semiring S] (φ : R →+* S) {q : ℕ} {P : R[X]}
    (hP : P.IsQLinearized q) : (P.map φ).IsQLinearized q := by
  intro m hm
  rw [coeff_map] at hm
  exact hP m fun h0 ↦ hm (by rw [h0, map_zero])

variable (R) in
/-- The $R$-submodule of $q$-linearized polynomials in $R[X]$. -/
@[expose] def qLinearizedSubmodule (q : ℕ) : Submodule R R[X] where
  carrier := {P : R[X] | P.IsQLinearized q}
  zero_mem' := IsQLinearized.zero q
  add_mem' hP hQ := hP.add hQ
  smul_mem' c _ hP := hP.smul c

variable (R) in
/-- Explicit unfolding of `Polynomial.qLinearizedSubmodule`. -/
theorem qLinearizedSubmodule_def (q : ℕ) : qLinearizedSubmodule R q =
      { carrier := {P : R[X] | P.IsQLinearized q}
        zero_mem' := IsQLinearized.zero q
        add_mem' := fun hP hQ ↦ hP.add hQ
        smul_mem' := fun c _ hP ↦ hP.smul c } := rfl

/-- Membership in `Polynomial.qLinearizedSubmodule` holds iff `P.IsQLinearized q`. -/
@[simp, grind =] theorem mem_qLinearizedSubmodule {q : ℕ} {P : R[X]} :
    P ∈ qLinearizedSubmodule R q ↔ P.IsQLinearized q := Iff.rfl

/-! ### 2. Coefficient Dictionary, Degree, and Range of $\mathcal{L}_q$ -/

/-- For $1 < q$, the $q^i$-th coefficient of $\mathcal{L}_q(f)$ equals the $i$-th coefficient of
$f$. -/
@[simp] theorem coeff_qLinearizedMap_pow {q : ℕ} (hq : 1 < q) (f : R[X]) (i : ℕ) :
    (qLinearizedMap R q f).coeff (q ^ i) = f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial j a =>
    rw [qLinearizedMap_monomial, coeff_monomial_apply, coeff_monomial_apply]
    simp [(Nat.pow_right_injective hq).eq_iff]

/-- The coefficient of $\mathcal{L}_q(f)$ at any degree $m$ not of the form $q^i$ vanishes. -/
theorem coeff_qLinearizedMap_of_forall_ne {q : ℕ} (f : R[X]) {m : ℕ}
    (hm : ∀ i : ℕ, m ≠ q ^ i) : (qLinearizedMap R q f).coeff m = 0 := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial j a =>
    rw [qLinearizedMap_monomial, coeff_monomial_apply, ite_eq_right (hm j)]

/-- For $1 < q$, the constant term of $\mathcal{L}_q(f)$ vanishes. -/
@[simp] theorem coeff_qLinearizedMap_zero {q : ℕ} (hq : 1 < q) (f : R[X]) :
    (qLinearizedMap R q f).coeff 0 = 0 :=
  coeff_qLinearizedMap_of_forall_ne f fun i ↦ (pow_pos (zero_lt_one.trans hq) i).ne

/-- For $1 < q$, evaluating $\mathcal{L}_q(f)$ at $0$ gives $0$. -/
@[simp] theorem eval_zero_qLinearizedMap {q : ℕ} (hq : 1 < q) (f : R[X]) :
    (qLinearizedMap R q f).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_qLinearizedMap_zero hq]

/-- For $1 < q$, the constant term of every $q$-linearized polynomial vanishes. -/
theorem IsQLinearized.coeff_zero {q : ℕ} (hq : 1 < q) {P : R[X]} (hP : P.IsQLinearized q) :
    P.coeff 0 = 0 := by
  by_contra h0
  obtain ⟨i, hi⟩ := hP 0 h0
  exact (pow_pos (zero_lt_one.trans hq) i).ne hi

/-- For $1 < q$, every $q$-linearized polynomial vanishes at $0$. -/
theorem IsQLinearized.eval_zero {q : ℕ} (hq : 1 < q) {P : R[X]} (hP : P.IsQLinearized q) :
    P.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hP.coeff_zero hq]

/-- For $1 < q$, Ore's $q$-linearized lift $\mathcal{L}_q : R[X] \to_R R[X]$ is injective. -/
theorem qLinearizedMap_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (qLinearizedMap R q) := by
  intro f g hfg
  ext i
  rw [← coeff_qLinearizedMap_pow hq f i, ← coeff_qLinearizedMap_pow hq g i, hfg]

/-- For $1 < q$, $\mathcal{L}_q(f) = 0$ if and only if $f = 0$. -/
@[simp] theorem qLinearizedMap_eq_zero_iff {q : ℕ} (hq : 1 < q) {f : R[X]} :
    qLinearizedMap R q f = 0 ↔ f = 0 :=
  ⟨fun h ↦ qLinearizedMap_injective hq (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

/-- Every polynomial in the image of $\mathcal{L}_q$ is $q$-linearized. -/
theorem isQLinearized_qLinearizedMap (q : ℕ) (f : R[X]) :
    (qLinearizedMap R q f).IsQLinearized q := by
  intro m hm
  by_contra! h
  exact hm (coeff_qLinearizedMap_of_forall_ne f h)

/-- For $1 < q$, $P \in R[X]$ is $q$-linearized iff $P$ lies in the range of $\mathcal{L}_q$. -/
theorem isQLinearized_iff_mem_range_qLinearizedMap {q : ℕ} (hq : 1 < q) {P : R[X]} :
    P.IsQLinearized q ↔ P ∈ LinearMap.range (qLinearizedMap R q) := by
  constructor
  · intro hP
    classical
    let f : R[X] := ∑ m ∈ P.support,
      monomial (if hm : ∃ i : ℕ, m = q ^ i then hm.choose else 0) (P.coeff m)
    refine ⟨f, ?_⟩
    ext m
    by_cases h : ∃ i : ℕ, m = q ^ i
    · rcases h with ⟨i, rfl⟩
      rw [coeff_qLinearizedMap_pow hq, finsetSum_coeff]
      by_cases hmem : q ^ i ∈ P.support
      · rw [Finset.sum_eq_single (q ^ i)]
        · have hex : ∃ k : ℕ, q ^ i = q ^ k := ⟨i, rfl⟩
          rw [dite_eq_left hex, coeff_monomial_apply,
            ite_eq_left (Nat.pow_right_injective hq hex.choose_spec)]
        · intro n hn hne
          have hn' := hP n (mem_support_iff.mp hn)
          rw [dite_eq_left hn', coeff_monomial_apply, ite_eq_right]
          exact fun hki ↦ hne (hn'.choose_spec.trans (congrArg (q ^ ·) hki.symm))
        · exact fun hnot ↦ False.elim (hnot hmem)
      · rw [Finset.sum_eq_zero, notMem_support_iff.mp hmem]
        intro n hn
        have hn' := hP n (mem_support_iff.mp hn)
        rw [dite_eq_left hn', coeff_monomial_apply, ite_eq_right]
        exact fun hki ↦ hmem (hn'.choose_spec.trans (congrArg (q ^ ·) hki.symm) ▸ hn)
    · push Not at h
      rw [coeff_qLinearizedMap_of_forall_ne _ h]
      exact Classical.not_not.mp fun hPm ↦ let ⟨i, hi⟩ := hP m (Ne.symm hPm); h i hi
  · rintro ⟨f, rfl⟩; exact isQLinearized_qLinearizedMap q f

/-- For $1 < q$, the range of $\mathcal{L}_q$ equals `Polynomial.qLinearizedSubmodule R q`. -/
theorem range_qLinearizedMap_eq {q : ℕ} (hq : 1 < q) :
    LinearMap.range (qLinearizedMap R q) = qLinearizedSubmodule R q := by
  ext P; exact (isQLinearized_iff_mem_range_qLinearizedMap hq).symm

/-- For $1 < q$ and every nonzero $f \in R[X]$, $\deg(\mathcal{L}_q(f)) = q^{\deg(f)}$. -/
theorem natDegree_qLinearizedMap {q : ℕ} (hq : 1 < q) {f : R[X]} (hf : f ≠ 0) :
    (qLinearizedMap R q f).natDegree = q ^ f.natDegree := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hex : ∃ i : ℕ, m = q ^ i
    · rcases hex with ⟨i, rfl⟩
      rw [coeff_qLinearizedMap_pow hq]
      exact coeff_eq_zero_of_natDegree_lt ((Nat.pow_lt_pow_iff_right hq).mp hm)
    · push Not at hex
      exact coeff_qLinearizedMap_of_forall_ne f hex
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_qLinearizedMap_pow hq]
    exact leadingCoeff_ne_zero.mpr hf

/-- For $1 < q$ and every nonzero $f \in R[X]$, the `WithBot ℕ`-valued degree of $\mathcal{L}_q(f)$
equals $(q^{\mathrm{natDegree}(f)} : \mathrm{WithBot}\, \mathbb{N})$. -/
theorem degree_qLinearizedMap {q : ℕ} (hq : 1 < q) {f : R[X]} (hf : f ≠ 0) :
    (qLinearizedMap R q f).degree = (q ^ f.natDegree : ℕ) := by
  rw [degree_eq_natDegree ((qLinearizedMap_eq_zero_iff hq).not.mpr hf),
    natDegree_qLinearizedMap hq hf]

/-- For $1 < q$ and nonzero $f \in R[X]$, $\mathcal{L}_q(f)$ and $f$ have equal leading coeff. -/
theorem leadingCoeff_qLinearizedMap {q : ℕ} (hq : 1 < q) {f : R[X]} (hf : f ≠ 0) :
    (qLinearizedMap R q f).leadingCoeff = f.leadingCoeff := by
  rw [leadingCoeff, natDegree_qLinearizedMap hq hf, coeff_qLinearizedMap_pow hq, leadingCoeff]

/-- For $1 < q$, $\mathcal{L}_q(f)$ is monic if and only if $f$ is monic. -/
@[simp] theorem monic_qLinearizedMap_iff {q : ℕ} (hq : 1 < q) {f : R[X]} :
    (qLinearizedMap R q f).Monic ↔ f.Monic := by
  cases subsingleton_or_nontrivial R
  · exact iff_of_true (monic_of_subsingleton _) (monic_of_subsingleton _)
  by_cases hf : f = 0
  · subst hf; simp [Monic.def]
  · rw [Monic.def, Monic.def, leadingCoeff_qLinearizedMap hq hf]

end Semiring

section Ring
variable {R : Type*} [Ring R]

/-- Negation preserves $q$-linearized polynomials over any ring. -/
theorem IsQLinearized.neg {q : ℕ} {P : R[X]} (hP : P.IsQLinearized q) : (-P).IsQLinearized q := by
  intro m hm
  rw [coeff_neg, neg_ne_zero] at hm
  exact hP m hm

/-- Subtraction preserves $q$-linearized polynomials over any ring. -/
theorem IsQLinearized.sub {q : ℕ} {P Q : R[X]}
    (hP : P.IsQLinearized q) (hQ : Q.IsQLinearized q) : (P - Q).IsQLinearized q := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

end Ring

section Witnesses

/-- Concrete positive witness over $\mathbb{Z}$: $X^4 + X$ is $2$-linearized. -/
theorem isQLinearized_two_X_pow_four_add_X : IsQLinearized 2 (X ^ 4 + X : ℤ[X]) := by
  have h4 : (X ^ 4 : ℤ[X]) = X ^ 2 ^ 2 := by norm_num
  rw [h4]
  exact (IsQLinearized.X_pow 2 2).add (IsQLinearized.X 2)

/-- Concrete negative witness over $\mathbb{Z}$: $X^3$ is not $2$-linearized. -/
theorem not_isQLinearized_two_X_pow_three : ¬ IsQLinearized 2 (X ^ 3 : ℤ[X]) := by
  intro h
  obtain ⟨i, hi⟩ := h 3 (by simp)
  rcases i with _ | _ | i
  · omega
  · omega
  · have hge : 2 ^ (i + 2) ≥ 4 := by
      calc 2 ^ (i + 2) = 2 ^ i * 4 := by ring
      _ ≥ 1 * 4 := Nat.mul_le_mul_right 4 (Nat.one_le_pow i 2 (by decide))
    omega

/-- Concrete negative witness over $\mathbb{Z}$: the nonzero constant $1$ is not $2$-linearized. -/
theorem not_isQLinearized_two_one : ¬ IsQLinearized 2 (1 : ℤ[X]) := by
  intro h
  obtain ⟨i, hi⟩ := h 0 (by simp)
  exact (Nat.pos_of_ne_zero (pow_ne_zero i (by decide))).ne hi

/-- Non-vacuity witness: there exists a nonzero $2$-linearized polynomial in $\mathbb{Z}[X]$. -/
theorem exists_nontrivial_isQLinearized : ∃ P : ℤ[X], P ≠ 0 ∧ IsQLinearized 2 P :=
  ⟨X ^ 4 + X, fun h ↦ by have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h; simp at this,
    isQLinearized_two_X_pow_four_add_X⟩

/-- Non-tautology witness: there exists a polynomial in $\mathbb{Z}[X]$ not $2$-linearized. -/
theorem exists_nontrivial_not_isQLinearized : ∃ P : ℤ[X], ¬ IsQLinearized 2 P :=
  ⟨X ^ 3, not_isQLinearized_two_X_pow_three⟩

end Witnesses

/-! ### 3. Ore's Symbolic Composition and Divisibility Theorem -/

section OreAlgebra
variable {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]

/-- Evaluating $\mathcal{L}_{|F|}(f)$ on a commutative $F$-algebra $A$ is additive. -/
theorem eval_qLinearizedMap_add (f : A[X]) (x y : A) :
    (qLinearizedMap A (Nat.card F) f).eval (x + y) =
      (qLinearizedMap A (Nat.card F) f).eval x + (qLinearizedMap A (Nat.card F) f).eval y := by
  let _ := Fintype.ofFinite F
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, eval_add, eval_add, eval_add, hp, hr]; ring
  | monomial i a =>
    rw [qLinearizedMap_monomial, eval_monomial, eval_monomial, eval_monomial,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A i (x + y),
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A i x,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A i y, map_add, mul_add]

/-- Evaluating $\mathcal{L}_{|F|}(f)$ on a commutative $F$-algebra $A$ is $F$-homogeneous. -/
theorem eval_qLinearizedMap_smul (f : A[X]) (c : F) (x : A) :
    (qLinearizedMap A (Nat.card F) f).eval (c • x) =
      c • (qLinearizedMap A (Nat.card F) f).eval x := by
  let _ := Fintype.ofFinite F
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, eval_add, eval_add, hp, hr, smul_add]
  | monomial i a =>
    rw [qLinearizedMap_monomial, eval_monomial, eval_monomial,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A i (c • x),
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A i x, map_smul, mul_smul_comm]

/-- Evaluation of a $|F|$-linearized polynomial $P \in A[X]$ on any commutative $F$-algebra $A$ is
additive: $P(x + y) = P(x) + P(y)$. -/
theorem IsQLinearized.eval_add {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) (x y : A) :
    P.eval (x + y) = P.eval x + P.eval y := by
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hP
  exact eval_qLinearizedMap_add f x y

/-- Evaluation of a $|F|$-linearized polynomial $P \in A[X]$ commutes with negation. -/
theorem IsQLinearized.eval_neg {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) (x : A) :
    P.eval (-x) = -P.eval x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hP.eval_add, neg_add_cancel, hP.eval_zero Finite.one_lt_card]

/-- Evaluation of a $|F|$-linearized polynomial $P \in A[X]$ preserves subtraction. -/
theorem IsQLinearized.eval_sub {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) (x y : A) :
    P.eval (x - y) = P.eval x - P.eval y := by
  rw [sub_eq_add_neg, hP.eval_add, hP.eval_neg, ← sub_eq_add_neg]

/-- Evaluation of a $|F|$-linearized polynomial $P \in A[X]$ on any commutative $F$-algebra $A$ is
$F$-homogeneous: $P(c \cdot x) = c \cdot P(x)$ for all $c \in F$ and $x \in A$. -/
theorem IsQLinearized.eval_smul {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) (c : F) (x : A) :
    P.eval (c • x) = c • P.eval x := by
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hP
  exact eval_qLinearizedMap_smul f c x

/-- Bundled $F$-linear evaluation endomorphism $x \mapsto P(x)$ on $A$ associated to a
$|F|$-linearized polynomial $P \in A[X]$. -/
@[expose] noncomputable def IsQLinearized.evalLinearMap {P : A[X]}
    (hP : P.IsQLinearized (Nat.card F)) : A →ₗ[F] A where
  toFun x := P.eval x
  map_add' := hP.eval_add
  map_smul' := hP.eval_smul

/-- Explicit unfolding of `Polynomial.IsQLinearized.evalLinearMap`. -/
theorem IsQLinearized.evalLinearMap_def {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) :
    hP.evalLinearMap =
      { toFun := fun x ↦ P.eval x, map_add' := hP.eval_add, map_smul' := hP.eval_smul } := rfl

/-- Applying `Polynomial.IsQLinearized.evalLinearMap` evaluates $P$ at $x$. -/
@[simp, grind =]
theorem IsQLinearized.evalLinearMap_apply {P : A[X]} (hP : P.IsQLinearized (Nat.card F))
    (x : A) : hP.evalLinearMap x = P.eval x := rfl

/-- Raising a $|F|$-linearized $P \in A[X]$ to the $|F|$-th power preserves `IsQLinearized`. -/
theorem IsQLinearized.pow_natCard {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) :
    (P ^ Nat.card F).IsQLinearized (Nat.card F) := by
  let _ := Fintype.ofFinite F
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hP
  have hfrob : ∀ g : A[X],
      (FiniteField.frobeniusAlgHom F A[X] (qLinearizedMap A (Nat.card F) g)).IsQLinearized
        (Nat.card F) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add]; exact hp.add hr
    | monomial i a =>
      rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        FiniteField.frobeniusAlgHom_apply, FiniteField.frobeniusAlgHom_apply, ← C_pow, ← pow_mul,
        Nat.card_eq_fintype_card, ← pow_succ', ← Nat.card_eq_fintype_card]
      exact IsQLinearized.C_mul_X_pow (Nat.card F) (i + 1) _
  have hpow : qLinearizedMap A (Nat.card F) f ^ Nat.card F =
      FiniteField.frobeniusAlgHom F A[X] (qLinearizedMap A (Nat.card F) f) := by
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
  rw [hpow]
  exact hfrob f

/-- The $F$-linear root subspace $\ker_A(P) = \{x \in A : P(x) = 0\}$ of a $|F|$-linearized
polynomial $P \in A[X]$. -/
@[expose] noncomputable def IsQLinearized.rootSubmodule {P : A[X]}
    (hP : P.IsQLinearized (Nat.card F)) : Submodule F A :=
  LinearMap.ker hP.evalLinearMap

/-- Explicit unfolding of `Polynomial.IsQLinearized.rootSubmodule`. -/
theorem IsQLinearized.rootSubmodule_def {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) :
    hP.rootSubmodule = LinearMap.ker hP.evalLinearMap := rfl

/-- Membership in `Polynomial.IsQLinearized.rootSubmodule` holds iff `P.eval x = 0`. -/
@[simp, grind =]
theorem IsQLinearized.mem_rootSubmodule {P : A[X]} (hP : P.IsQLinearized (Nat.card F)) {x : A} :
    x ∈ hP.rootSubmodule ↔ P.eval x = 0 := Iff.rfl

end OreAlgebra

section OperatorBridge
variable {F A : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]

/-- Evaluating $\mathcal{L}_{|F|}(f)$ at $x \in A$ coincides with applying the operator polynomial
$f(\Phi_{F,A}) \in \mathrm{End}_F(A)$ to $x$. -/
theorem aeval_qLinearizedMap_eq_frobeniusAlgHom (f : F[X]) (x : A) :
    aeval x (qLinearizedMap F (Fintype.card F) f) =
      (aeval (FiniteField.frobeniusAlgHom F A).toLinearMap f) x := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial i a =>
    rw [qLinearizedMap_monomial, ← smul_X_eq_monomial, ← smul_X_eq_monomial, map_smul, map_smul,
      map_pow, map_pow, aeval_X, aeval_X, LinearMap.smul_apply]
    have hpow : (((FiniteField.frobeniusAlgHom F A).toLinearMap ^ i) x) =
        ((FiniteField.frobeniusAlgHom F A ^ i) x) := by
      rw [FunLike.coe_pow_eq_iterate, AlgHom.coe_pow]
      rfl
    rw [hpow, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- `Nat.card` spelling of `Polynomial.aeval_qLinearizedMap_eq_frobeniusAlgHom`. -/
theorem aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom (f : F[X]) (x : A) :
    aeval x (qLinearizedMap F (Nat.card F) f) =
      (aeval (FiniteField.frobeniusAlgHom F A).toLinearMap f) x := by
  rw [Nat.card_eq_fintype_card, aeval_qLinearizedMap_eq_frobeniusAlgHom]

end OperatorBridge

section SymbolicComposition
private lemma frobenius_pow_qLinearizedMap {F : Type*} [Field F] [Fintype F] (i : ℕ) (g : F[X]) :
    (FiniteField.frobeniusAlgHom F F[X] ^ i) (qLinearizedMap F (Nat.card F) g) =
      qLinearizedMap F (Nat.card F) (X ^ i * g) := by
  induction g using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr, mul_add, map_add]
  | monomial j b =>
    rw [qLinearizedMap_monomial, ← monomial_one_right_eq_X_pow, monomial_mul_monomial, one_mul,
      qLinearizedMap_monomial]
    have hmon : monomial (Nat.card F ^ j) b = (algebraMap F F[X] b) * X ^ Nat.card F ^ j := by
      rw [algebraMap_eq, C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, AlgHom.commutes, map_pow,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F F[X] i X,
      algebraMap_eq, ← pow_mul, ← pow_add, add_comm i j, C_mul_X_pow_eq_monomial]

variable {F : Type*} [Field F] [Finite F]

/-- **Ore's symbolic composition identity**: over a finite field $F$ of cardinality $q = |F|$,
$\mathcal{L}_q(f) \circ \mathcal{L}_q(g) = \mathcal{L}_q(f \cdot g)$ for all $f, g \in F[X]$. -/
theorem qLinearizedMap_comp (f g : F[X]) :
    (qLinearizedMap F (Nat.card F) f).comp (qLinearizedMap F (Nat.card F) g) =
      qLinearizedMap F (Nat.card F) (f * g) := by
  let _ := Fintype.ofFinite F
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_comp, hp, hr, add_mul, map_add]
  | monomial i a =>
    rw [qLinearizedMap_monomial, monomial_comp,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F F[X] i,
      frobenius_pow_qLinearizedMap i g, ← smul_eq_C_mul, ← LinearMap.map_smul,
      smul_eq_C_mul, ← mul_assoc, C_mul_X_pow_eq_monomial]

/-- Composition of $|F|$-linearized polynomials over a finite field $F$ is $|F|$-linearized. -/
theorem IsQLinearized.comp {P Q : F[X]}
    (hP : P.IsQLinearized (Nat.card F)) (hQ : Q.IsQLinearized (Nat.card F)) :
    (P.comp Q).IsQLinearized (Nat.card F) := by
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hP
  obtain ⟨g, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hQ
  rw [qLinearizedMap_comp]
  exact isQLinearized_qLinearizedMap _ _

/-- **Ore's symbolic divisibility criterion**: over a finite field $F$ of cardinality $q = |F|$,
$\mathcal{L}_q(f) \mid \mathcal{L}_q(g)$ in $F[X]$ if and only if $f \mid g$ in $F[X]$. -/
@[simp] theorem qLinearizedMap_dvd_iff (f g : F[X]) :
    qLinearizedMap F (Nat.card F) f ∣ qLinearizedMap F (Nat.card F) g ↔ f ∣ g := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hf_dvd : ∀ h : F[X], qLinearizedMap F (Nat.card F) f ∣
      qLinearizedMap F (Nat.card F) (f * h) := by
    intro h
    rw [mul_comm, ← qLinearizedMap_comp]
    induction h using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, add_comp]; exact dvd_add hp hr
    | monomial j b =>
      rw [qLinearizedMap_monomial, monomial_comp]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (pow_pos (zero_lt_one.trans hq) j).ne') _
  constructor
  · intro hdvd
    by_cases hf : f = 0
    · subst hf
      rw [map_zero, zero_dvd_iff] at hdvd
      exact zero_dvd_iff.mpr ((qLinearizedMap_eq_zero_iff hq).mp hdvd)
    · let fm : F[X] := C f.leadingCoeff⁻¹ * f
      have hfm : fm.Monic := by
        rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf)]
      have hdiv : g = fm * (g /ₘ fm) + g %ₘ fm := by rw [add_comm, modByMonic_add_div]
      have hfm_eq : fm * (g /ₘ fm) = f * (C f.leadingCoeff⁻¹ * (g /ₘ fm)) := by ring
      let r := g %ₘ fm
      have hr_eq : qLinearizedMap F (Nat.card F) g =
          qLinearizedMap F (Nat.card F) (f * (C f.leadingCoeff⁻¹ * (g /ₘ fm))) +
            qLinearizedMap F (Nat.card F) r := by
        conv_lhs => rw [hdiv, hfm_eq, map_add]
      have hrdvd : qLinearizedMap F (Nat.card F) f ∣ qLinearizedMap F (Nat.card F) r :=
        (dvd_add_right (hf_dvd _)).mp (hr_eq ▸ hdvd)
      by_cases hr0 : r = 0
      · rw [hdiv, hfm_eq, show g %ₘ fm = 0 from hr0, add_zero]
        exact dvd_mul_right _ _
      · exfalso
        have hle := natDegree_le_of_dvd hrdvd ((qLinearizedMap_eq_zero_iff hq).not.mpr hr0)
        rw [natDegree_qLinearizedMap hq hf, natDegree_qLinearizedMap hq hr0] at hle
        have hdeg_lt : r.degree < f.degree :=
          (degree_modByMonic_lt g hfm).trans_eq
            (degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)))
        exact ((Nat.pow_lt_pow_iff_right hq).mpr (natDegree_lt_natDegree hr0 hdeg_lt)).not_ge hle
  · rintro ⟨h, rfl⟩
    exact hf_dvd h

end SymbolicComposition

end Polynomial

/-! ### 4. Root Subspaces and the Subspace Polynomial Theorem -/

namespace Submodule

section SubspacePolynomial
private lemma prod_X_sub_smul_eq {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {a : K} (ha : a ≠ 0) :
    ∏ c : F, (X - C (c • a) : K[X]) = X ^ Fintype.card F - C (a ^ (Fintype.card F - 1)) * X := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let H : K[X] := ∏ c : F, (X - C (c • a))
  let G : K[X] := X ^ q - C (a ^ (q - 1)) * X
  have hH_monic : H.Monic := monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C _
  have hdeg_lt : (C (a ^ (q - 1)) * X : K[X]).degree < (X ^ q : K[X]).degree := by
    refine (degree_C_mul_X_le _).trans_lt ?_
    rw [degree_X_pow (R := K)]
    exact_mod_cast hq
  have hG_monic : G.Monic := (monic_X_pow q).sub_of_left hdeg_lt
  have hG_deg : G.natDegree = q := natDegree_eq_of_degree_eq_some <| by
    change (X ^ q - C (a ^ (q - 1)) * X : K[X]).degree = q
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
  have hH_deg : H.natDegree = q := by
    have h := natDegree_prod_of_monic (Finset.univ : Finset F)
      (fun c : F ↦ X - C (c • a)) fun c _ ↦ monic_X_sub_C _
    simp [H, q, h]
  let emb : F ↪ K := ⟨(· • a), fun c₁ c₂ h ↦ sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right ha⟩
  have hem : ∀ c : F, emb c = c • a := fun _ ↦ rfl
  have hdvd : H ∣ G := by
    have hH_eq : H = ((Finset.univ.map emb).val.map fun x : K ↦ X - C x).prod := by
      rw [← Finset.prod_eq_multiset_prod, Finset.prod_map]; rfl
    rw [hH_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hG_monic.ne_zero,
      Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
    rw [mem_roots hG_monic.ne_zero, IsRoot.def]
    simp only [G, hem, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    rw [Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card]
    have hq1 : q - 1 + 1 = q := by omega
    have ha_pow : a ^ q = a ^ (q - 1) * a := by conv_lhs => rw [← hq1, pow_succ]
    rw [ha_pow]; ring
  exact (eq_of_monic_of_dvd_of_natDegree_le hH_monic hG_monic hdvd (by omega)).symm

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- The nodal subspace polynomial $P_W(X) = \prod_{w \in W} (X - w) \in K[X]$ of a
finite-dimensional $F$-subspace $W \subseteq K$ over a finite field $F$, defined via
`AddSubgroup.additivePolynomial` on `W.toAddSubgroup`. -/
@[expose] noncomputable def subspacePolynomial (W : Submodule F K) [Module.Finite F W] : K[X] :=
  have := Module.finite_of_finite F (M := W)
  let _ : Fintype W.toAddSubgroup := Fintype.ofFinite W
  W.toAddSubgroup.additivePolynomial

/-- Explicit unfolding of `Submodule.subspacePolynomial` via `AddSubgroup.additivePolynomial`. -/
theorem subspacePolynomial_def (W : Submodule F K) [Module.Finite F W] : W.subspacePolynomial =
      (have := Module.finite_of_finite F (M := W)
       let _ : Fintype W.toAddSubgroup := Fintype.ofFinite W
       W.toAddSubgroup.additivePolynomial) := rfl

/-- `finprod` product expansion $P_W(X) = \prod_{w \in W} (X - w)$ of
`Submodule.subspacePolynomial` (requiring no `Fintype W` binder). -/
theorem subspacePolynomial_eq_finprod (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial = ∏ᶠ w : W, (X - C (w : K)) := by
  have := Module.finite_of_finite F (M := W)
  let inst : Fintype W := Fintype.ofFinite W
  let _ : Fintype W.toAddSubgroup := inst
  rw [subspacePolynomial_def, AddSubgroup.additivePolynomial_eq_prod, finprod_eq_prod_of_fintype]
  rfl

/-- `Fintype` product expansion $P_W(X) = \prod_{w \in W} (X - w)$ of
`Submodule.subspacePolynomial`. -/
theorem subspacePolynomial_eq_prod (W : Submodule F K) [Module.Finite F W] [Fintype W] :
    W.subspacePolynomial = ∏ w : W, (X - C (w : K)) := by
  rw [subspacePolynomial_eq_finprod, finprod_eq_prod_of_fintype]

/-- The subspace polynomial $P_W$ of a finite-dimensional $F$-subspace $W \subseteq K$ is monic. -/
theorem monic_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial.Monic := by
  have := Module.finite_of_finite F (M := W); let _ : Fintype W.toAddSubgroup := Fintype.ofFinite W
  exact AddSubgroup.monic_additivePolynomial W.toAddSubgroup

/-- For a finite-dimensional $F$-subspace $W \subseteq K$, $P_W$ is separable. -/
theorem separable_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial.Separable := by
  have := Module.finite_of_finite F (M := W); let _ : Fintype W.toAddSubgroup := Fintype.ofFinite W
  exact AddSubgroup.separable_additivePolynomial W.toAddSubgroup

/-- The natural degree of the subspace polynomial $P_W$ is $|F|^{\dim_F(W)}$. -/
@[simp] theorem natDegree_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial.natDegree = Nat.card F ^ Module.finrank F W := by
  have := Module.finite_of_finite F (M := W)
  let _ := Fintype.ofFinite F
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype W.toAddSubgroup := ‹Fintype W›
  rw [subspacePolynomial_def]
  refine (AddSubgroup.natDegree_additivePolynomial W.toAddSubgroup).trans ?_
  change Fintype.card W = Nat.card F ^ Module.finrank F W
  rw [Module.card_eq_pow_finrank (K := F) (V := W), Nat.card_eq_fintype_card]

/-- The `WithBot ℕ`-valued degree of the subspace polynomial $P_W$ is $|F|^{\dim_F(W)}$. -/
@[simp] theorem degree_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial.degree = (Nat.card F ^ Module.finrank F W : ℕ) := by
  rw [degree_eq_natDegree (monic_subspacePolynomial W).ne_zero, natDegree_subspacePolynomial]

/-- In any commutative domain $L$ over $K$, the roots of $P_W$ are the image of $W$ in $L$. -/
theorem aeval_subspacePolynomial_eq_zero_iff (W : Submodule F K) [Module.Finite F W]
    {L : Type*} [CommRing L] [IsDomain L] [Algebra K L] {x : L} :
    aeval x W.subspacePolynomial = 0 ↔ ∃ w ∈ W, algebraMap K L w = x := by
  have := Module.finite_of_finite F (M := W)
  let inst : Fintype W.toAddSubgroup := Fintype.ofFinite W
  rw [subspacePolynomial_def]
  exact @AddSubgroup.aeval_additivePolynomial_eq_zero_iff K _ W.toAddSubgroup inst L _ _ _ x

/-- Over $K$, `W.subspacePolynomial.eval x = 0` holds if and only if $x \in W$. -/
@[simp, grind =]
theorem eval_subspacePolynomial_eq_zero_iff (W : Submodule F K) [Module.Finite F W] {x : K} :
    W.subspacePolynomial.eval x = 0 ↔ x ∈ W := by
  simpa [← aeval_def] using aeval_subspacePolynomial_eq_zero_iff W (L := K) (x := x)

private lemma isQLinearized_subspacePolynomial_step {W₀ U : Submodule F K}
    [Module.Finite F W₀] [Module.Finite F U] {v : K} (hW₀_le : W₀ ≤ U) (hvU : v ∈ U)
    (hv : v ∉ W₀) (hdim : Module.finrank F U = Module.finrank F W₀ + 1)
    (hPW₀ : W₀.subspacePolynomial.IsQLinearized (Nat.card F)) :
    U.subspacePolynomial.IsQLinearized (Nat.card F) := by
  classical
  let _ := Fintype.ofFinite F
  have := Module.finite_of_finite F (M := W₀)
  let _ := Fintype.ofFinite W₀
  have := Module.finite_of_finite F (M := U)
  let _ := Fintype.ofFinite U
  let e : W₀ × F ≃ U := Equiv.ofBijective
    (fun p ↦ ⟨(p.1 : K) + p.2 • v, U.add_mem (hW₀_le p.1.property) (U.smul_mem p.2 hvU)⟩)
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · rintro ⟨w₁, c₁⟩ ⟨w₂, c₂⟩ h
        have heq : (w₁ : K) + c₁ • v = (w₂ : K) + c₂ • v := congrArg Subtype.val h
        by_cases hc : c₁ = c₂
        · subst hc; exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl
        · exfalso
          have hsub : (c₁ - c₂) • v = (w₂ : K) - (w₁ : K) := by
            rw [sub_smul]; linear_combination heq
          exact hv ((W₀.smul_mem_iff (sub_ne_zero.mpr hc)).mp
            (hsub ▸ W₀.sub_mem w₂.property w₁.property))
      · rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F) (V := W₀),
          Module.card_eq_pow_finrank (K := F) (V := U), hdim, pow_succ])
  have hprod_U : U.subspacePolynomial = ∏ p : W₀ × F, (X - C ((p.1 : K) + p.2 • v)) := by
    rw [subspacePolynomial_eq_prod]; exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  have hfactor : ∀ c : F, ∏ w₀ : W₀, (X - C ((w₀ : K) + c • v)) =
      W₀.subspacePolynomial - C (c • W₀.subspacePolynomial.eval v) := by
    intro c
    have heval_sub : (W₀.subspacePolynomial.map (C : K →+* K[X])).eval (X - C (c • v)) =
        ∏ w₀ : W₀, (X - C ((w₀ : K) + c • v)) := by
      rw [subspacePolynomial_eq_prod, Polynomial.map_prod, eval_prod]
      exact Finset.prod_congr rfl fun w₀ _ ↦ by simp [C_add, sub_sub, add_comm]
    rw [← heval_sub, (hPW₀.map C).eval_sub]
    have heval_X : (W₀.subspacePolynomial.map (C : K →+* K[X])).eval X = W₀.subspacePolynomial :=
      by simp [eval_map, eval₂_C_X]
    rw [heval_X, eval_map, eval₂_at_apply, hPW₀.eval_smul]
  have ha_ne : W₀.subspacePolynomial.eval v ≠ 0 :=
    mt (eval_subspacePolynomial_eq_zero_iff W₀).mp hv
  rw [hprod_U, Fintype.prod_prod_type, Finset.prod_comm]
  simp_rw [hfactor]
  have hcomp : (∏ c : F, (X - C (c • W₀.subspacePolynomial.eval v))).comp W₀.subspacePolynomial =
      ∏ c : F, (W₀.subspacePolynomial - C (c • W₀.subspacePolynomial.eval v)) := by
    rw [prod_comp]; exact Finset.prod_congr rfl fun c _ ↦ by simp
  rw [← hcomp, prod_X_sub_smul_eq ha_ne, sub_comp, pow_comp, mul_comp, C_comp, X_comp,
    ← Nat.card_eq_fintype_card]
  exact hPW₀.pow_natCard.sub (hPW₀.C_mul (W₀.subspacePolynomial.eval v ^ (Nat.card F - 1)))

/-- **Subspace polynomial theorem**: for every finite-dimensional $F$-linear subspace
$W \subseteq K$ over a finite field $F$ of cardinality $q = |F|$, the nodal polynomial
$P_W(X) = \prod_{w \in W} (X - w) \in K[X]$ is $q$-linearized. -/
theorem isQLinearized_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    W.subspacePolynomial.IsQLinearized (Nat.card F) := by
  classical
  suffices ∀ (m : ℕ) (U : Submodule F K) [Module.Finite F U],
      Module.finrank F U = m → U.subspacePolynomial.IsQLinearized (Nat.card F) from
    this (Module.finrank F W) W rfl
  intro m
  induction m with
  | zero =>
    intro U _ hU
    obtain rfl : U = ⊥ := Submodule.finrank_eq_zero.mp hU
    have := Module.finite_of_finite F (M := (⊥ : Submodule F K))
    let _ := Fintype.ofFinite (⊥ : Submodule F K)
    rw [subspacePolynomial_eq_prod, Fintype.prod_unique,
      (Submodule.mem_bot F).mp (default : (⊥ : Submodule F K)).property, C_0, sub_zero]
    exact Polynomial.IsQLinearized.X (Nat.card F)
  | succ m ih =>
    intro U _ hU
    let b : Module.Basis (Fin (m + 1)) F U := Module.finBasisOfFinrankEq F U hU
    let W₀_U : Submodule F U := Submodule.span F (Set.range (b ∘ Fin.castSucc))
    let W₀ : Submodule F K := W₀_U.map U.subtype
    have hli_U : LinearIndependent F (b ∘ Fin.castSucc) :=
      b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective m)
    have hli : LinearIndependent F (fun i : Fin m ↦ (b (Fin.castSucc i) : K)) :=
      (LinearMap.linearIndependent_iff U.subtype (Submodule.ker_subtype U)).mpr hli_U
    have hW₀_eq : W₀ = Submodule.span F (Set.range fun i : Fin m ↦ (b (Fin.castSucc i) : K)) := by
      dsimp [W₀, W₀_U]; rw [Submodule.map_span, ← Set.range_comp]; rfl
    have _ : Module.Finite F W₀ := hW₀_eq ▸ Module.Finite.span_of_finite F (Set.finite_range _)
    have hW₀_dim : Module.finrank F W₀ = m := by
      rw [hW₀_eq, finrank_span_eq_card hli, Fintype.card_fin]
    have hu_notMem : b (Fin.last m) ∉ W₀_U := by
      have hnot := b.linearIndependent.notMem_span_image (s := Set.range (Fin.castSucc (n := m)))
        (x := Fin.last m) (by simp)
      rwa [← Set.range_comp] at hnot
    have hv_notMem : (b (Fin.last m) : K) ∉ W₀ := fun hv ↦ by
      obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp hv
      exact hu_notMem (Subtype.ext hu_eq ▸ hu)
    exact isQLinearized_subspacePolynomial_step (Submodule.map_subtype_le U W₀_U)
      (b (Fin.last m)).property hv_notMem (hU.trans (hW₀_dim ▸ rfl)) (ih W₀ hW₀_dim)

/-- Evaluation of the subspace polynomial $P_W$ on $K$ is additive. -/
theorem eval_subspacePolynomial_add (W : Submodule F K) [Module.Finite F W] (x y : K) :
    W.subspacePolynomial.eval (x + y) =
      W.subspacePolynomial.eval x + W.subspacePolynomial.eval y :=
  (isQLinearized_subspacePolynomial W).eval_add x y

/-- Evaluation of the subspace polynomial $P_W$ on $K$ commutes with $F$-scalar multiplication. -/
theorem eval_subspacePolynomial_smul (W : Submodule F K) [Module.Finite F W] (c : F) (x : K) :
    W.subspacePolynomial.eval (c • x) = c • W.subspacePolynomial.eval x :=
  (isQLinearized_subspacePolynomial W).eval_smul c x

/-- Recovering $W$ as the root subspace of its subspace polynomial $P_W$. -/
@[simp] theorem rootSubmodule_subspacePolynomial (W : Submodule F K) [Module.Finite F W] :
    (isQLinearized_subspacePolynomial W).rootSubmodule = W := by ext x; simp

end SubspacePolynomial

end Submodule
