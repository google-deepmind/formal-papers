module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Ordinary Generating Series of Polynomial Sequences

We develop the algebraic theory of ordinary generating series $\sum_{n \ge 0} P(n) X^n$ attached
to univariate polynomials $P \in R[X]$, introduce the canonical Eulerian-type numerator polynomial
`Polynomial.genSeriesNum`, construct the degree-preserving linear equivalence on
`Polynomial.degreeLT R α` over `ℚ`-algebras, and prove Stanley's characterization of polynomial
sequences (*Enumerative Combinatorics*, Vol. 1, Corollary 4.3.1) together with sharpness witnesses
for both hypotheses of the exact-degree formula.

## Main declarations

- `Polynomial.evalNatPowerSeries`: the ordinary generating power series
  $\sum_{n \ge 0} P(n) X^n \in R\llbracket X \rrbracket$ of a polynomial $P \in R[X]$.
- `Polynomial.genSeriesNum`: the canonical numerator polynomial $A_P(X) \in R[X]$ satisfying
  $(1 - X)^{\deg P + 1} \sum_{n \ge 0} P(n) X^n = A_P(X)$, $\deg A_P \le \deg P$, and
  $A_P(1) = (\deg P)! \cdot \mathrm{lc}(P)$.
- `Polynomial.one_sub_X_pow_mul_evalNatPowerSeries`,
  `Polynomial.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow`,
  `Polynomial.eval_one_genSeriesNum`, `Polynomial.eval_one_genSeriesNum_ne_zero`: structural
  identities, uniqueness, degree bounds, and evaluation at $X = 1$.
- `Polynomial.genSeriesNum_zero`, `Polynomial.genSeriesNum_C`, `Polynomial.genSeriesNum_one`,
  `Polynomial.genSeriesNum_X`, `Polynomial.genSeriesNum_X_pow_two`: explicit low-degree formulas.
- `Polynomial.degreeLTGenSeriesEquiv`,
  `Polynomial.existsUnique_evalNatPowerSeries_eq_mul_invOneSubPow`: the $R$-linear isomorphism
  $P \mapsto (1 - X)^\alpha \sum_{n \ge 0} P(n) X^n$ on `Polynomial.degreeLT R α` over any
  commutative `ℚ`-algebra $R$.
- `Polynomial.eq_genSeriesNum_and_natDegree_of_evalNatPowerSeries_eq`,
  `Polynomial.eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul`,
  `Polynomial.eval_one_degreeLTGenSeriesEquiv_ne_zero_iff`: exact degree $\deg P = \alpha - 1$ and
  numerator identification when $U(1) \neq 0$.
- `PowerSeries.exists_polynomial_eval_eq_iff`,
  `PowerSeries.exists_polynomial_eval_eq_iff_invOneSubPow`,
  `PowerSeries.exists_polynomial_eval_eq_iff_one_sub_X_pow_mul`: Stanley's rational generating
  series characterization of polynomial sequences.
- `PowerSeries.exists_eval_one_eq_zero_natDegree_ne_sub_one`,
  `PowerSeries.exists_degree_ge_not_exists_polynomial_eval_eq`: concrete sharpness witnesses over
  `ℚ` showing that neither $U(1) \neq 0$ nor $\deg U < \alpha$ can be omitted.

## References

* Bakir Farhi, *On the sum of the values of a polynomial at natural numbers which form a
  decreasing arithmetic progression*, arXiv:2110.07400 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

/-! ### Ordinary generating series of polynomial sequences -/

namespace Polynomial

section Semiring
variable {R S : Type*} [Semiring R] [Semiring S]

/-- The ordinary generating formal power series $\sum_{n \ge 0} P(n) X^n$ in
$R\llbracket X \rrbracket$ associated to a polynomial `P : R[X]`. -/
def evalNatPowerSeries (P : R[X]) : PowerSeries R :=
  PowerSeries.mk fun n : ℕ ↦ P.eval (n : R)

/-- Unfolding identity for `Polynomial.evalNatPowerSeries`. -/
theorem evalNatPowerSeries_def (P : R[X]) :
    P.evalNatPowerSeries = PowerSeries.mk fun n : ℕ ↦ P.eval (n : R) := by rfl

@[simp, grind =]
theorem coeff_evalNatPowerSeries (P : R[X]) (n : ℕ) :
    PowerSeries.coeff n P.evalNatPowerSeries = P.eval (n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_evalNatPowerSeries (P : R[X]) :
    PowerSeries.constantCoeff P.evalNatPowerSeries = P.eval 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalNatPowerSeries, Nat.cast_zero]

@[simp]
theorem evalNatPowerSeries_zero : (0 : R[X]).evalNatPowerSeries = 0 := by
  ext n; simp

@[simp]
theorem evalNatPowerSeries_C (c : R) :
    (Polynomial.C c).evalNatPowerSeries = PowerSeries.mk fun _ : ℕ ↦ c := by
  ext n; simp

@[simp]
theorem evalNatPowerSeries_one : (1 : R[X]).evalNatPowerSeries = PowerSeries.mk 1 := by
  ext n; simp

@[simp]
theorem evalNatPowerSeries_add (P Q : R[X]) :
    (P + Q).evalNatPowerSeries = P.evalNatPowerSeries + Q.evalNatPowerSeries := by
  ext n; simp [eval_add]

/-- Mapping coefficients along a semiring homomorphism commutes with `evalNatPowerSeries`. -/
theorem evalNatPowerSeries_map (φ : R →+* S) (P : R[X]) :
    (P.map φ).evalNatPowerSeries = PowerSeries.map φ P.evalNatPowerSeries := by
  ext n
  simp [eval_map, eval₂_at_natCast]

end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

@[simp]
theorem evalNatPowerSeries_smul (c : R) (P : R[X]) :
    (c • P).evalNatPowerSeries = c • P.evalNatPowerSeries := by
  ext n; simp [← C_mul']

end CommSemiring

section Ring
variable {R : Type*} [Ring R]

@[simp]
theorem evalNatPowerSeries_neg (P : R[X]) :
    (-P).evalNatPowerSeries = -P.evalNatPowerSeries := by
  ext n; simp [eval_neg]

@[simp]
theorem evalNatPowerSeries_sub (P Q : R[X]) :
    (P - Q).evalNatPowerSeries = P.evalNatPowerSeries - Q.evalNatPowerSeries := by
  ext n; simp [eval_sub]

end Ring

/-! ### Canonical numerator polynomial and finite-difference recurrence -/

section GenSeriesNum
variable {R : Type*} [CommRing R]

/-- The canonical Eulerian-type numerator polynomial $A_P(X) \in R[X]$ of the generating series
$\sum_{n \ge 0} P(n) X^n$, characterized by
$(1 - X)^{\mathrm{natDegree}(P) + 1} \sum_{n \ge 0} P(n) X^n = A_P(X)$. -/
noncomputable def genSeriesNum (P : R[X]) : R[X] :=
  PowerSeries.trunc (P.natDegree + 1)
    ((1 - PowerSeries.X) ^ (P.natDegree + 1) * P.evalNatPowerSeries)

/-- Unfolding identity for `Polynomial.genSeriesNum`. -/
theorem genSeriesNum_def (P : R[X]) :
    P.genSeriesNum = PowerSeries.trunc (P.natDegree + 1)
      ((1 - PowerSeries.X) ^ (P.natDegree + 1) * P.evalNatPowerSeries) := by rfl

private lemma one_sub_X_mul_evalNatPowerSeries (P : R[X]) :
    (1 - PowerSeries.X) * P.evalNatPowerSeries =
      PowerSeries.C (P.eval 0) +
        PowerSeries.X * (P.comp (Polynomial.X + 1) - P).evalNatPowerSeries := by
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n => simp [sub_mul, PowerSeries.coeff_succ_X_mul, eval_comp]

private lemma coeff_X_add_one_pow_sub_X_pow (i m : ℕ) :
    (((Polynomial.X + 1 : R[X]) ^ i - Polynomial.X ^ i)).coeff m =
      if m < i then (i.choose m : R) else 0 := by
  rw [coeff_sub, add_pow, ← lcoeff_apply, map_sum, coeff_X_pow]
  have hsum : (∑ j ∈ range (i + 1),
      (lcoeff R m) (Polynomial.X ^ j * (1 : R[X]) ^ (i - j) * (i.choose j : R[X]))) =
      if m ≤ i then (i.choose m : R) else 0 := by
    trans ∑ j ∈ range (i + 1), if m = j then (i.choose j : R) else 0
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [lcoeff_apply, one_pow, mul_one, ← C_eq_natCast, mul_comm, coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
    · simp [sum_ite_eq]
  rw [hsum]
  by_cases hlt : m < i
  · have hle : m ≤ i := hlt.le
    have hne : m ≠ i := hlt.ne
    simp [hlt, hle, hne]
  · by_cases heq : m = i
    · subst heq; simp
    · have hnle : ¬ m ≤ i := by omega
      simp [hlt, heq, hnle]

private lemma fwdDiff_degree_lt_and_coeff {P : R[X]} {d : ℕ}
    (hP : P.degree < ((d + 2 : ℕ) : WithBot ℕ)) :
    (P.comp (Polynomial.X + 1) - P).degree < ((d + 1 : ℕ) : WithBot ℕ) ∧
      (P.comp (Polynomial.X + 1) - P).coeff d = ((d + 1 : ℕ) : R) * P.coeff (d + 1) := by
  nontriviality R
  have hsumP : P = ∑ i ∈ range (d + 2), Polynomial.monomial i (P.coeff i) :=
    P.as_sum_range' (d + 2) (by
      by_cases h0 : P = 0
      · subst h0; simp
      · exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree h0).symm.trans_lt hP))
  have hdiff : P.comp (Polynomial.X + 1) - P =
      ∑ i ∈ range (d + 2), Polynomial.C (P.coeff i) *
        ((Polynomial.X + 1) ^ i - Polynomial.X ^ i) := by
    conv_lhs => rw [hsumP]
    rw [sum_comp, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_sub]
  have hcoeff : ∀ m : ℕ, (P.comp (Polynomial.X + 1) - P).coeff m =
      ∑ i ∈ range (d + 2), P.coeff i * (if m < i then (i.choose m : R) else 0) := by
    intro m
    rw [hdiff, ← lcoeff_apply, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [lcoeff_apply, coeff_C_mul, coeff_X_add_one_pow_sub_X_pow]
  refine ⟨(degree_lt_iff_coeff_zero _ (d + 1)).mpr fun m hm ↦ ?_, ?_⟩
  · rw [hcoeff m]
    refine sum_eq_zero fun i hi ↦ ?_
    have hni : ¬ m < i := by rw [mem_range] at hi; omega
    simp [hni]
  · rw [hcoeff d, sum_range_succ, sum_eq_zero fun i hi ↦ by
      have hni : ¬ d < i := by rw [mem_range] at hi; omega
      simp [hni]]
    simp [Nat.choose_succ_self_right, mul_comm]

private lemma exists_one_sub_X_pow_mul_evalNatPowerSeries :
    ∀ (d : ℕ) (P : R[X]), P.degree < ((d + 1 : ℕ) : WithBot ℕ) →
      ∃ U : R[X], U.degree < ((d + 1 : ℕ) : WithBot ℕ) ∧
        (1 - PowerSeries.X) ^ (d + 1) * P.evalNatPowerSeries = (U : PowerSeries R) ∧
        U.eval 1 = (d.factorial : R) * P.coeff d := by
  intro d
  induction d with
  | zero =>
    intro P hP
    have hPC : P = Polynomial.C (P.coeff 0) := by
      by_cases h0 : P = 0
      · subst h0; simp
      · exact eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp <|
          WithBot.coe_lt_coe.mp ((degree_eq_natDegree h0).symm.trans_lt hP))
    refine ⟨Polynomial.C (P.coeff 0),
      degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one),
      ?_, by simp [Nat.factorial_zero]⟩
    have hser : P.evalNatPowerSeries = PowerSeries.C (P.coeff 0) * PowerSeries.mk 1 := by
      ext n; rw [hPC]; simp
    rw [pow_one, hser, mul_left_comm, mul_comm (1 - PowerSeries.X),
      PowerSeries.mk_one_mul_one_sub_eq_one, mul_one, coe_C]
  | succ d ih =>
    intro P hP
    obtain ⟨hdegQ, hcoeffQ⟩ := fwdDiff_degree_lt_and_coeff hP
    obtain ⟨V, hVdeg, hVser, hVeval⟩ := ih (P.comp (Polynomial.X + 1) - P) hdegQ
    refine ⟨Polynomial.C (P.eval 0) * (1 - Polynomial.X) ^ (d + 1) + Polynomial.X * V,
      ?_, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (degree_mul_le _ _).trans_lt ?_
        refine (add_le_add degree_C_le (degree_pow_le _ _)).trans_lt ?_
        have h1 : (1 - Polynomial.X : R[X]).degree ≤ 1 :=
          (degree_sub_le _ _).trans
            (max_le (degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))) degree_X_le)
        calc (0 : WithBot ℕ) + (d + 1) • (1 - Polynomial.X : R[X]).degree
            ≤ 0 + (d + 1) • (1 : WithBot ℕ) := by gcongr
          _ = ((d + 1 : ℕ) : WithBot ℕ) := by rw [zero_add, nsmul_one]
          _ < ((d + 2 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
      · refine (degree_mul_le _ _).trans_lt ?_
        by_cases hV0 : V = 0
        · subst hV0; simp
        · rw [degree_eq_natDegree hV0] at hVdeg ⊢
          have hVd : V.natDegree < d + 1 := WithBot.coe_lt_coe.mp hVdeg
          have hlt : 1 + V.natDegree < d + 2 := by omega
          calc (Polynomial.X : R[X]).degree + (V.natDegree : WithBot ℕ)
              ≤ 1 + (V.natDegree : WithBot ℕ) := add_le_add degree_X_le le_rfl
            _ = ((1 + V.natDegree : ℕ) : WithBot ℕ) := by norm_cast
            _ < ((d + 2 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
    · rw [pow_succ, mul_assoc, one_sub_X_mul_evalNatPowerSeries, mul_add]
      have hcommC : (1 - PowerSeries.X) ^ (d + 1) * PowerSeries.C (P.eval 0) =
          PowerSeries.C (P.eval 0) * (1 - PowerSeries.X) ^ (d + 1) := by
        ext n; simp [PowerSeries.coeff_mul_C, mul_comm]
      have hcommX : (1 - PowerSeries.X : PowerSeries R) ^ (d + 1) *
          (PowerSeries.X * (P.comp (Polynomial.X + 1) - P).evalNatPowerSeries) =
          PowerSeries.X * ((1 - PowerSeries.X) ^ (d + 1) *
            (P.comp (Polynomial.X + 1) - P).evalNatPowerSeries) := by
        rw [← mul_assoc, (PowerSeries.commute_X ((1 - PowerSeries.X) ^ (d + 1))).eq, mul_assoc]
      rw [hcommC, hcommX, hVser]
      push_cast
      rfl
    · rw [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, sub_self,
        zero_pow (Nat.succ_ne_zero d), mul_zero, zero_add, eval_mul, eval_X, one_mul, hVeval,
        hcoeffQ, Nat.factorial_succ]
      push_cast
      ring

/-- The degree of `P.genSeriesNum` is strictly bounded by `P.natDegree + 1`. -/
theorem degree_genSeriesNum_lt (P : R[X]) :
    P.genSeriesNum.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) :=
  PowerSeries.degree_trunc_lt _ _

/-- The natural degree of `P.genSeriesNum` never exceeds `P.natDegree`. -/
theorem natDegree_genSeriesNum_le (P : R[X]) :
    P.genSeriesNum.natDegree ≤ P.natDegree :=
  Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

/-- For any nonzero polynomial `P`, `P.genSeriesNum.degree ≤ P.degree`. -/
theorem degree_genSeriesNum_le_of_ne_zero {P : R[X]} (hP : P ≠ 0) :
    P.genSeriesNum.degree ≤ P.degree := by
  rw [degree_eq_natDegree hP]
  exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr P.natDegree_genSeriesNum_le)

/-- Fundamental rational generating series identity:
$(1 - X)^{\mathrm{natDegree}(P) + 1} \sum_{n \ge 0} P(n) X^n = A_P(X)$ in
$R\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_evalNatPowerSeries (P : R[X]) :
    (1 - PowerSeries.X) ^ (P.natDegree + 1) * P.evalNatPowerSeries =
      (P.genSeriesNum : PowerSeries R) := by
  have hPdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  obtain ⟨U, hUdeg, hUser, _⟩ := exists_one_sub_X_pow_mul_evalNatPowerSeries P.natDegree P hPdeg
  have hUnat : U.natDegree < P.natDegree + 1 := by
    by_cases hU0 : U = 0
    · subst hU0; exact Nat.succ_pos _
    · exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree hU0).symm.trans_lt hUdeg)
  have hUeq : P.genSeriesNum = U := by
    rw [genSeriesNum_def, hUser, PowerSeries.trunc_coe_eq_self hUnat]
  rw [hUeq, hUser]

/-- Polynomial-coercion form of `one_sub_X_pow_mul_evalNatPowerSeries`. -/
theorem coe_one_sub_X_pow_mul_evalNatPowerSeries (P : R[X]) :
    (((1 - Polynomial.X : R[X]) ^ (P.natDegree + 1) : R[X]) : PowerSeries R) *
      P.evalNatPowerSeries = (P.genSeriesNum : PowerSeries R) := by
  simpa using one_sub_X_pow_mul_evalNatPowerSeries P

/-- Explicit inverse-power representation
$\sum_{n \ge 0} P(n) X^n = A_P(X) (1 - X)^{-(\mathrm{natDegree}(P) + 1)}$ in
$R\llbracket X \rrbracket$. -/
theorem evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow (P : R[X]) :
    P.evalNatPowerSeries =
      (P.genSeriesNum : PowerSeries R) *
        (PowerSeries.invOneSubPow R (P.natDegree + 1)).val := by
  rw [← one_sub_X_pow_mul_evalNatPowerSeries, mul_comm ((1 - PowerSeries.X) ^ _), mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow R (P.natDegree + 1)).inv_val, mul_one]

/-- Uniqueness of the numerator polynomial $A_P$ at exponent `P.natDegree + 1`. -/
theorem eq_genSeriesNum_of_one_sub_X_pow_mul {P A : R[X]}
    (h : (1 - PowerSeries.X) ^ (P.natDegree + 1) * P.evalNatPowerSeries =
      (A : PowerSeries R)) :
    A = P.genSeriesNum :=
  coe_inj.mp (h.symm.trans (one_sub_X_pow_mul_evalNatPowerSeries P))

/-- Evaluating the canonical numerator polynomial $A_P(X)$ at $X = 1$ yields
$(\mathrm{natDegree}(P))! \cdot \mathrm{leadingCoeff}(P)$ over any commutative ring. -/
@[simp, grind =]
theorem eval_one_genSeriesNum (P : R[X]) :
    P.genSeriesNum.eval 1 = (P.natDegree.factorial : R) * P.leadingCoeff := by
  have hPdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  obtain ⟨U, _, hUser, hUeval⟩ := exists_one_sub_X_pow_mul_evalNatPowerSeries P.natDegree P hPdeg
  rw [← eq_genSeriesNum_of_one_sub_X_pow_mul hUser, hUeval, coeff_natDegree]

/-- Over-clearing the denominator to exponent $d + 1$ with $\mathrm{natDegree}(P) \le d$ multiplies
$A_P(X)$ by $(1 - X)^{d - \mathrm{natDegree}(P)}$. -/
theorem one_sub_X_pow_mul_evalNatPowerSeries_of_natDegree_le {P : R[X]} {d : ℕ}
    (hd : P.natDegree ≤ d) :
    (1 - PowerSeries.X) ^ (d + 1) * P.evalNatPowerSeries =
      (((1 - Polynomial.X) ^ (d - P.natDegree) * P.genSeriesNum : R[X]) : PowerSeries R) := by
  have hadd : d + 1 = (d - P.natDegree) + (P.natDegree + 1) := by omega
  rw [hadd, pow_add, mul_assoc, one_sub_X_pow_mul_evalNatPowerSeries]
  push_cast
  rfl

/-! ### Explicit low-degree numerator polynomials -/

@[simp]
theorem genSeriesNum_zero : (0 : R[X]).genSeriesNum = 0 := by
  symm
  apply eq_genSeriesNum_of_one_sub_X_pow_mul
  simp

@[simp]
theorem genSeriesNum_C (c : R) : (Polynomial.C c).genSeriesNum = Polynomial.C c := by
  symm
  apply eq_genSeriesNum_of_one_sub_X_pow_mul
  have hser : (Polynomial.C c).evalNatPowerSeries = PowerSeries.C c * PowerSeries.mk 1 := by
    ext n; simp
  rw [natDegree_C, zero_add, pow_one, hser, mul_left_comm, mul_comm (1 - PowerSeries.X),
    PowerSeries.mk_one_mul_one_sub_eq_one, mul_one, coe_C]

@[simp]
theorem genSeriesNum_one : (1 : R[X]).genSeriesNum = 1 := by
  simpa using genSeriesNum_C (1 : R)

/-- The generating series $\sum_{n \ge 0} n X^n = X / (1 - X)^2$ has numerator polynomial $X$. -/
@[simp]
theorem genSeriesNum_X : (Polynomial.X : R[X]).genSeriesNum = Polynomial.X := by
  nontriviality R
  symm
  apply eq_genSeriesNum_of_one_sub_X_pow_mul
  rw [natDegree_X]
  ext n
  have hexpand :
      (1 - PowerSeries.X : PowerSeries R) ^ 2 * (Polynomial.X : R[X]).evalNatPowerSeries =
        (Polynomial.X : R[X]).evalNatPowerSeries -
          PowerSeries.C 2 * (PowerSeries.X * (Polynomial.X : R[X]).evalNatPowerSeries) +
          PowerSeries.X * (PowerSeries.X * (Polynomial.X : R[X]).evalNatPowerSeries) := by
    rw [map_ofNat]
    ring
  rw [hexpand]
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_evalNatPowerSeries, eval_X, coeff_coe, coeff_X]
    push_cast
    ring

/-- The generating series $\sum_{n \ge 0} n^2 X^n = X(X + 1) / (1 - X)^3$ has Eulerian numerator
polynomial $X(X + 1)$. -/
theorem genSeriesNum_X_pow_two :
    ((Polynomial.X : R[X]) ^ 2).genSeriesNum = Polynomial.X * (Polynomial.X + 1) := by
  nontriviality R
  symm
  apply eq_genSeriesNum_of_one_sub_X_pow_mul
  rw [natDegree_X_pow]
  ext n
  have hexpand :
      (1 - PowerSeries.X : PowerSeries R) ^ 3 *
        ((Polynomial.X : R[X]) ^ 2).evalNatPowerSeries =
      ((Polynomial.X : R[X]) ^ 2).evalNatPowerSeries -
        PowerSeries.C 3 *
          (PowerSeries.X * ((Polynomial.X : R[X]) ^ 2).evalNatPowerSeries) +
        PowerSeries.C 3 *
          (PowerSeries.X * (PowerSeries.X * ((Polynomial.X : R[X]) ^ 2).evalNatPowerSeries)) -
        PowerSeries.X *
          (PowerSeries.X * (PowerSeries.X * ((Polynomial.X : R[X]) ^ 2).evalNatPowerSeries)) := by
    rw [map_ofNat]
    ring
  rw [hexpand]
  have hrhs : (Polynomial.X * (Polynomial.X + 1) : R[X]) = Polynomial.X ^ 2 + Polynomial.X := by
    ring
  rw [hrhs]
  rcases n with _ | _ | _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_evalNatPowerSeries, eval_pow, eval_X, coeff_coe, coeff_add, coeff_X_pow, coeff_X]
    norm_num
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_evalNatPowerSeries, eval_pow, eval_X, coeff_coe, coeff_add, coeff_X_pow, coeff_X,
      show ¬ (n + 3 = 2) by omega, ↓reduceIte]
    push_cast
    ring

private lemma degree_descPochhammer_le : ∀ m : ℕ, (descPochhammer R m).degree ≤ (m : WithBot ℕ)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right]
    refine (degree_mul_le _ _).trans ?_
    have h1 : (Polynomial.X - (m : R[X])).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le degree_X_le (by
        rw [← C_eq_natCast]; exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))))
    calc (descPochhammer R m).degree + (Polynomial.X - (m : R[X])).degree
        ≤ (m : WithBot ℕ) + 1 := add_le_add (degree_descPochhammer_le m) h1
      _ = ((m + 1 : ℕ) : WithBot ℕ) := by norm_cast

end GenSeriesNum

/-! ### Non-vanishing at `1` and injectivity over characteristic-zero integral domains -/

section DomainCharZero
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, $A_P(1) \neq 0$ for every nonzero $P \in R[X]$. -/
theorem eval_one_genSeriesNum_ne_zero {P : R[X]} (hP : P ≠ 0) :
    P.genSeriesNum.eval 1 ≠ 0 := by
  rw [eval_one_genSeriesNum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (leadingCoeff_ne_zero.mpr hP)

/-- Over a characteristic-zero integral domain, $A_P \neq 0$ for every nonzero $P \in R[X]$. -/
theorem genSeriesNum_ne_zero {P : R[X]} (hP : P ≠ 0) : P.genSeriesNum ≠ 0 := by
  intro h0
  exact eval_one_genSeriesNum_ne_zero hP (by simp [h0])

@[simp]
theorem genSeriesNum_eq_zero_iff {P : R[X]} : P.genSeriesNum = 0 ↔ P = 0 :=
  ⟨fun h ↦ by_contra fun hP ↦ genSeriesNum_ne_zero hP h, fun h ↦ by simp [h]⟩

/-- A polynomial over a characteristic-zero integral domain is uniquely determined by its
ordinary generating series $\sum_{n \ge 0} P(n) X^n$. -/
theorem evalNatPowerSeries_injective :
    Function.Injective (evalNatPowerSeries : R[X] → PowerSeries R) := by
  intro P Q hPQ
  have hsub : (P - Q).evalNatPowerSeries = 0 := by rw [evalNatPowerSeries_sub, hPQ, sub_self]
  have hnum : (P - Q).genSeriesNum = 0 := by
    rw [genSeriesNum_def, hsub, mul_zero, map_zero]
  exact sub_eq_zero.mp (genSeriesNum_eq_zero_iff.mp hnum)

@[simp]
theorem evalNatPowerSeries_inj {P Q : R[X]} :
    P.evalNatPowerSeries = Q.evalNatPowerSeries ↔ P = Q :=
  evalNatPowerSeries_injective.eq_iff

end DomainCharZero

end Polynomial

/-! ### Equivalence between inverse-power and polynomial-product identities -/

namespace PowerSeries

/-- Clearing $(1 - X)^\alpha$ in $R\llbracket X \rrbracket$ via `PowerSeries.invOneSubPow`. -/
theorem eq_coe_mul_invOneSubPow_iff {R : Type*} [CommRing R] {F : PowerSeries R} {U : R[X]}
    {α : ℕ} :
    F = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val ↔
      (((1 - Polynomial.X : R[X]) ^ α : R[X]) : PowerSeries R) * F = (U : PowerSeries R) := by
  have hcoe : (((1 - Polynomial.X : R[X]) ^ α : R[X]) : PowerSeries R) =
      (1 - PowerSeries.X) ^ α := by push_cast; rfl
  rw [hcoe]
  constructor
  · intro h
    rw [h, mul_comm ((1 - PowerSeries.X) ^ α), mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow R α).val_inv,
      mul_one]
  · intro h
    rw [← h, mul_comm ((1 - PowerSeries.X) ^ α), mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow R α).inv_val,
      mul_one]

end PowerSeries

namespace Polynomial

/-- Clearing $(1 - X)^\alpha$ for `Polynomial.evalNatPowerSeries`. -/
theorem evalNatPowerSeries_eq_mul_invOneSubPow_iff {R : Type*} [CommRing R] {P U : R[X]}
    {α : ℕ} :
    P.evalNatPowerSeries = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val ↔
      (1 - PowerSeries.X) ^ α * P.evalNatPowerSeries = (U : PowerSeries R) := by
  simpa using (PowerSeries.eq_coe_mul_invOneSubPow_iff (F := P.evalNatPowerSeries)
    (U := U) (α := α))

/-! ### Linear isomorphism on `Polynomial.degreeLT` over commutative `ℚ`-algebras -/

section RatAlgebra
variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable (R) in
private noncomputable def multichoosePoly (m : ℕ) : R[X] :=
  Polynomial.C (algebraMap ℚ R (m.factorial : ℚ)⁻¹) *
    (descPochhammer R m).comp (Polynomial.X + Polynomial.C (m : R))

private lemma eval_multichoosePoly_natCast (m n : ℕ) :
    (multichoosePoly R m).eval (n : R) = (Nat.choose (m + n) m : R) := by
  rw [multichoosePoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, add_comm (n : R),
    ← Nat.cast_add, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc]
  have hunit : algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  rw [hunit, one_mul]

private lemma evalNatPowerSeries_multichoosePoly (m : ℕ) :
    (multichoosePoly R m).evalNatPowerSeries = (PowerSeries.invOneSubPow R (m + 1)).val := by
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  ext n
  simp [eval_multichoosePoly_natCast]

private lemma degree_multichoosePoly_le (m : ℕ) :
    (multichoosePoly R m).degree ≤ (m : WithBot ℕ) := by
  rw [multichoosePoly]
  refine (degree_mul_le _ _).trans ?_
  have hlin : (Polynomial.X + Polynomial.C (m : R)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  have hcomp : ((descPochhammer R m).comp (Polynomial.X + Polynomial.C (m : R))).degree ≤
      (m : WithBot ℕ) := by
    refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    calc ((descPochhammer R m).comp (Polynomial.X + Polynomial.C (m : R))).natDegree
        ≤ (descPochhammer R m).natDegree * (Polynomial.X + Polynomial.C (m : R)).natDegree :=
          natDegree_comp_le
      _ ≤ (descPochhammer R m).natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ = (descPochhammer R m).natDegree := mul_one _
      _ ≤ m := natDegree_le_iff_degree_le.mpr (degree_descPochhammer_le m)
  exact (add_le_add degree_C_le hcomp).trans_eq (zero_add _)

private lemma evalNatPowerSeries_injective_ratAlgebra :
    Function.Injective (evalNatPowerSeries : R[X] → PowerSeries R) := by
  intro P Q hPQ
  have hsub : (P - Q).evalNatPowerSeries = 0 := by rw [evalNatPowerSeries_sub, hPQ, sub_self]
  have hnum : (P - Q).genSeriesNum = 0 := by
    rw [genSeriesNum_def, hsub, mul_zero, map_zero]
  have heval := eval_one_genSeriesNum (P - Q)
  rw [hnum, eval_zero] at heval
  have hlc : (P - Q).leadingCoeff = 0 := by
    have hmul := congrArg (algebraMap ℚ R ((P - Q).natDegree.factorial : ℚ)⁻¹ * ·) heval.symm
    have hunit : algebraMap ℚ R ((P - Q).natDegree.factorial : ℚ)⁻¹ *
        ((P - Q).natDegree.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one]
    rwa [mul_zero, ← mul_assoc, hunit, one_mul] at hmul
  exact sub_eq_zero.mp (leadingCoeff_eq_zero.mp hlc)

variable (R) in
private noncomputable def invGenSeriesPoly (α : ℕ) (U : R[X]) : R[X] :=
  ∑ j ∈ range α,
    Polynomial.C ((U.comp (1 - Polynomial.X)).coeff j) * multichoosePoly R (α - 1 - j)

private lemma degree_invGenSeriesPoly_lt (α : ℕ) (U : R[X]) :
    (invGenSeriesPoly R α U).degree < (α : WithBot ℕ) := by
  rw [invGenSeriesPoly]
  rcases α with _ | d
  · simp
  · refine (degree_sum_le _ _).trans_lt ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (d + 1))).mpr
    intro j hj
    rw [mem_range] at hj
    refine (degree_mul_le _ _).trans_lt ?_
    have hlt : d - j < d + 1 := by omega
    calc (Polynomial.C ((U.comp (1 - Polynomial.X)).coeff j)).degree +
          (multichoosePoly R (d + 1 - 1 - j)).degree
        ≤ 0 + ((d + 1 - 1 - j : ℕ) : WithBot ℕ) :=
          add_le_add degree_C_le (degree_multichoosePoly_le _)
      _ = ((d - j : ℕ) : WithBot ℕ) := by simp
      _ < ((d + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt

private lemma evalNatPowerSeries_invGenSeriesPoly {α : ℕ} {U : R[X]}
    (hU : U.degree < (α : WithBot ℕ)) :
    (invGenSeriesPoly R α U).evalNatPowerSeries =
      (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val := by
  nontriviality R
  rcases α with _ | d
  · have hU0 : U = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hU
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hU)
    subst hU0
    simp [invGenSeriesPoly]
  · let V : R[X] := U.comp (1 - Polynomial.X)
    have hVdeg : V.natDegree < d + 1 := by
      by_cases hU0 : U = 0
      · subst hU0; simp [V]
      · have hUnat : U.natDegree < d + 1 :=
          WithBot.coe_lt_coe.mp ((degree_eq_natDegree hU0).symm.trans_lt hU)
        have h1 : (1 - Polynomial.X : R[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (by simp)
        calc V.natDegree ≤ U.natDegree * (1 - Polynomial.X : R[X]).natDegree := natDegree_comp_le
          _ ≤ U.natDegree * 1 := Nat.mul_le_mul_left _ h1
          _ = U.natDegree := mul_one _
          _ < d + 1 := hUnat
    have hVsum : V = ∑ j ∈ range (d + 1), Polynomial.monomial j (V.coeff j) :=
      V.as_sum_range' (d + 1) hVdeg
    have hUeq : U = ∑ j ∈ range (d + 1), Polynomial.C (V.coeff j) * (1 - Polynomial.X) ^ j := by
      have hcomp : V.comp (1 - Polynomial.X) = U := by
        dsimp only [V]
        rw [comp_assoc]
        have h1X : (1 - Polynomial.X : R[X]).comp (1 - Polynomial.X) = Polynomial.X := by
          rw [sub_comp, one_comp, X_comp]; ring
        rw [h1X, comp_X]
      rw [← hcomp]
      conv_lhs => rw [hVsum]
      rw [sum_comp]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [monomial_comp]
    have hser_sum : ∀ s : Finset ℕ, ∀ f : ℕ → R[X],
        (∑ j ∈ s, f j).evalNatPowerSeries = ∑ j ∈ s, (f j).evalNatPowerSeries := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, evalNatPowerSeries_add, ih, sum_insert ha]
    rw [invGenSeriesPoly, hser_sum]
    conv_rhs => rw [hUeq, ← coeToPowerSeries.ringHom_apply, map_sum]
    rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hsub_add : d + 1 = (d - j + 1) + j := by omega
    have hidx : d + 1 - 1 - j = d - j := by omega
    have hsmul : ∀ (c : R) (Q : R[X]),
        (Polynomial.C c * Q).evalNatPowerSeries = PowerSeries.C c * Q.evalNatPowerSeries := by
      intro c Q
      rw [← smul_eq_C_mul, evalNatPowerSeries_smul, PowerSeries.smul_eq_C_mul]
    rw [hsmul, hidx, evalNatPowerSeries_multichoosePoly, coeToPowerSeries.ringHom_apply,
      coe_mul, coe_C, coe_pow, coe_sub, coe_one, coe_X, mul_assoc, hsub_add,
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val]

variable (R) in
/-- Over any commutative `ℚ`-algebra `R`, the operator
$P \mapsto (1 - X)^\alpha \sum_{n \ge 0} P(n) X^n$ restricts to an $R$-linear automorphism of
`Polynomial.degreeLT R α`. -/
noncomputable def degreeLTGenSeriesEquiv (α : ℕ) :
    Polynomial.degreeLT R α ≃ₗ[R] Polynomial.degreeLT R α where
  toFun P := ⟨PowerSeries.trunc α ((1 - PowerSeries.X) ^ α * (P : R[X]).evalNatPowerSeries),
    mem_degreeLT.mpr (PowerSeries.degree_trunc_lt _ _)⟩
  map_add' P Q := by
    ext1
    simp [Submodule.coe_add, mul_add]
  map_smul' c P := by
    ext1
    simp
  invFun U := ⟨invGenSeriesPoly R α (U : R[X]),
    mem_degreeLT.mpr (degree_invGenSeriesPoly_lt α (U : R[X]))⟩
  left_inv P := by
    ext1
    apply evalNatPowerSeries_injective_ratAlgebra
    have hP : (P : R[X]).degree < (α : WithBot ℕ) := mem_degreeLT.mp P.property
    have hcoe : (((PowerSeries.trunc α
        ((1 - PowerSeries.X) ^ α * (P : R[X]).evalNatPowerSeries)) : R[X]) : PowerSeries R) =
        (1 - PowerSeries.X) ^ α * (P : R[X]).evalNatPowerSeries := by
      nontriviality R
      rcases α with _ | d
      · have hP0 : (P : R[X]) = 0 := by
          by_contra hne
          rw [degree_eq_natDegree hne] at hP
          exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hP)
        simp [hP0]
      · obtain ⟨W, hWdeg, hWser, _⟩ := exists_one_sub_X_pow_mul_evalNatPowerSeries d (P : R[X]) hP
        have hWnat : W.natDegree < d + 1 := by
          by_cases hW0 : W = 0
          · subst hW0; exact Nat.succ_pos _
          · exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree hW0).symm.trans_lt hWdeg)
        rw [hWser, PowerSeries.trunc_coe_eq_self hWnat]
    rw [evalNatPowerSeries_invGenSeriesPoly (PowerSeries.degree_trunc_lt _ _), hcoe,
      mul_comm ((1 - PowerSeries.X) ^ α), mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow R α).inv_val,
      mul_one]
  right_inv U := by
    ext1
    have hU : (U : R[X]).degree < (α : WithBot ℕ) := mem_degreeLT.mp U.property
    have hser := (evalNatPowerSeries_eq_mul_invOneSubPow_iff.mp
      (evalNatPowerSeries_invGenSeriesPoly hU))
    nontriviality R
    rcases α with _ | d
    · have hU0 : (U : R[X]) = 0 := by
        by_contra hne
        rw [degree_eq_natDegree hne] at hU
        exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hU)
      simp [hU0]
    · have hUnat : (U : R[X]).natDegree < d + 1 := by
        by_cases hU0 : (U : R[X]) = 0
        · rw [hU0]; exact Nat.succ_pos _
        · exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree hU0).symm.trans_lt hU)
      simpa [hser] using PowerSeries.trunc_coe_eq_self hUnat

/-- Power-series action of `degreeLTGenSeriesEquiv R α` on `P ∈ degreeLT R α`. -/
theorem coe_degreeLTGenSeriesEquiv_apply {α : ℕ} (P : Polynomial.degreeLT R α) :
    ((degreeLTGenSeriesEquiv R α P : R[X]) : PowerSeries R) =
      (1 - PowerSeries.X) ^ α * (P : R[X]).evalNatPowerSeries := by
  nontriviality R
  have hP : (P : R[X]).degree < (α : WithBot ℕ) := mem_degreeLT.mp P.property
  rcases α with _ | d
  · have hP0 : (P : R[X]) = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hP
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hP)
    change (((PowerSeries.trunc 0
      ((1 - PowerSeries.X) ^ 0 * (P : R[X]).evalNatPowerSeries)) : R[X]) : PowerSeries R) = _
    simp [hP0]
  · obtain ⟨W, hWdeg, hWser, _⟩ := exists_one_sub_X_pow_mul_evalNatPowerSeries d (P : R[X]) hP
    have hWnat : W.natDegree < d + 1 := by
      by_cases hW0 : W = 0
      · subst hW0; exact Nat.succ_pos _
      · exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree hW0).symm.trans_lt hWdeg)
    change (((PowerSeries.trunc (d + 1)
      ((1 - PowerSeries.X) ^ (d + 1) * (P : R[X]).evalNatPowerSeries)) : R[X]) : PowerSeries R) = _
    rw [hWser, PowerSeries.trunc_coe_eq_self hWnat]

/-- Generating series of the inverse isomorphism `(degreeLTGenSeriesEquiv R α).symm U`. -/
theorem evalNatPowerSeries_degreeLTGenSeriesEquiv_symm {α : ℕ} (U : Polynomial.degreeLT R α) :
    ((degreeLTGenSeriesEquiv R α).symm U : R[X]).evalNatPowerSeries =
      ((U : R[X]) : PowerSeries R) * (PowerSeries.invOneSubPow R α).val :=
  evalNatPowerSeries_eq_mul_invOneSubPow_iff.mpr <| by
    simpa using (coe_degreeLTGenSeriesEquiv_apply ((degreeLTGenSeriesEquiv R α).symm U)).symm

/-- Cleared-denominator identity for `(degreeLTGenSeriesEquiv R α).symm U`. -/
theorem one_sub_X_pow_mul_evalNatPowerSeries_degreeLTGenSeriesEquiv_symm {α : ℕ}
    (U : Polynomial.degreeLT R α) :
    (1 - PowerSeries.X) ^ α * ((degreeLTGenSeriesEquiv R α).symm U : R[X]).evalNatPowerSeries =
      ((U : R[X]) : PowerSeries R) := by
  simpa using (coe_degreeLTGenSeriesEquiv_apply ((degreeLTGenSeriesEquiv R α).symm U)).symm

/-- Over any commutative `ℚ`-algebra `R`, every polynomial `U` with `U.degree < α` determines a
unique polynomial `P : R[X]` whose generating series equals `U(X) (1 - X)^(-α)`. -/
theorem existsUnique_evalNatPowerSeries_eq_mul_invOneSubPow {α : ℕ} {U : R[X]}
    (hU : U.degree < (α : WithBot ℕ)) :
    ∃! P : R[X],
      P.evalNatPowerSeries = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val := by
  refine ⟨((degreeLTGenSeriesEquiv R α).symm ⟨U, mem_degreeLT.mpr hU⟩ : R[X]),
    evalNatPowerSeries_degreeLTGenSeriesEquiv_symm ⟨U, mem_degreeLT.mpr hU⟩, ?_⟩
  intro Q hQ
  exact evalNatPowerSeries_injective_ratAlgebra
    (hQ.trans (evalNatPowerSeries_degreeLTGenSeriesEquiv_symm ⟨U, mem_degreeLT.mpr hU⟩).symm)

/-- Any polynomial `P` satisfying `P.evalNatPowerSeries = U * (invOneSubPow R α).val` for
`U.degree < α` automatically satisfies `P.degree < α`. -/
theorem degree_lt_of_evalNatPowerSeries_eq_mul_invOneSubPow {α : ℕ} {P U : R[X]}
    (hU : U.degree < (α : WithBot ℕ))
    (h : P.evalNatPowerSeries = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val) :
    P.degree < (α : WithBot ℕ) := by
  let Q := (degreeLTGenSeriesEquiv R α).symm ⟨U, mem_degreeLT.mpr hU⟩
  have hPQ : P = (Q : R[X]) :=
    evalNatPowerSeries_injective_ratAlgebra
      (h.trans (evalNatPowerSeries_degreeLTGenSeriesEquiv_symm ⟨U, mem_degreeLT.mpr hU⟩).symm)
  rw [hPQ]
  exact mem_degreeLT.mp Q.property

end RatAlgebra

/-! ### Exact degree and numerator uniqueness when `U.eval 1 ≠ 0` -/

section ExactDegree
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, if $(1 - X)^\alpha \sum_{n \ge 0} P(n) X^n = U(X)$
with $\alpha > 0$ and $U(1) \neq 0$, then $P \neq 0$, $\alpha = \mathrm{natDegree}(P) + 1$,
$\mathrm{natDegree}(P) = \alpha - 1$, $\deg P = \alpha - 1$, and $U = A_P$. -/
theorem eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul {P U : R[X]} {α : ℕ} (hα : 0 < α)
    (hU1 : U.eval 1 ≠ 0)
    (h : (1 - PowerSeries.X) ^ α * P.evalNatPowerSeries = (U : PowerSeries R)) :
    P ≠ 0 ∧ α = P.natDegree + 1 ∧ P.natDegree = α - 1 ∧
      P.degree = ((α - 1 : ℕ) : WithBot ℕ) ∧ U = P.genSeriesNum := by
  have hP0 : P ≠ 0 := by
    intro h0
    subst h0
    rw [evalNatPowerSeries_zero, mul_zero] at h
    have hU0 : U = 0 := coe_eq_zero_iff.mp h.symm
    exact hU1 (by simp [hU0])
  have hα_eq : α = P.natDegree + 1 := by
    rcases lt_trichotomy α (P.natDegree + 1) with hlt | heq | hgt
    · have hk : P.natDegree + 1 = (P.natDegree + 1 - α) + α := by omega
      have hser := one_sub_X_pow_mul_evalNatPowerSeries P
      rw [hk, pow_add, mul_assoc, h] at hser
      have hpoly : P.genSeriesNum = (1 - Polynomial.X) ^ (P.natDegree + 1 - α) * U :=
        coe_inj.mp (by simpa using hser.symm)
      have heval : P.genSeriesNum.eval 1 = 0 := by
        rw [hpoly, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
          zero_pow (by omega), zero_mul]
      exact False.elim (eval_one_genSeriesNum_ne_zero hP0 heval)
    · exact heq
    · have hk : α = (α - (P.natDegree + 1)) + (P.natDegree + 1) := by omega
      rw [hk, pow_add, mul_assoc, one_sub_X_pow_mul_evalNatPowerSeries] at h
      have hpoly : U = (1 - Polynomial.X) ^ (α - (P.natDegree + 1)) * P.genSeriesNum :=
        coe_inj.mp (by simpa using h.symm)
      have heval : U.eval 1 = 0 := by
        rw [hpoly, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
          zero_pow (by omega), zero_mul]
      exact False.elim (hU1 heval)
  have hnat : P.natDegree = α - 1 := by omega
  have hdeg : P.degree = ((α - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hP0, hnat]
  have hUeq : U = P.genSeriesNum := by
    subst hα_eq
    exact eq_genSeriesNum_of_one_sub_X_pow_mul h
  exact ⟨hP0, hα_eq, hnat, hdeg, hUeq⟩

/-- Inverse-power form of `eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul`. -/
theorem eq_genSeriesNum_and_natDegree_of_evalNatPowerSeries_eq {P U : R[X]} {α : ℕ}
    (hα : 0 < α) (hU1 : U.eval 1 ≠ 0)
    (h : P.evalNatPowerSeries = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val) :
    P ≠ 0 ∧ α = P.natDegree + 1 ∧ P.natDegree = α - 1 ∧
      P.degree = ((α - 1 : ℕ) : WithBot ℕ) ∧ U = P.genSeriesNum :=
  eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul hα hU1
    (evalNatPowerSeries_eq_mul_invOneSubPow_iff.mp h)

end ExactDegree

section DomainRatAlgebra
variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]

/-- Under `degreeLTGenSeriesEquiv R α` ($\alpha > 0$), the image polynomial $U$ satisfies
$U(1) \neq 0$ if and only if $P$ is nonzero of exact degree $\alpha - 1$. -/
theorem eval_one_degreeLTGenSeriesEquiv_ne_zero_iff {α : ℕ} (hα : 0 < α)
    (P : Polynomial.degreeLT R α) :
    (degreeLTGenSeriesEquiv R α P : R[X]).eval 1 ≠ 0 ↔
      (P : R[X]) ≠ 0 ∧ (P : R[X]).natDegree = α - 1 := by
  have : CharZero R := algebraRat.charZero R
  constructor
  · intro hU1
    obtain ⟨hP0, _, hnat, _, _⟩ :=
      eq_genSeriesNum_and_natDegree_of_one_sub_X_pow_mul hα hU1
        (coe_degreeLTGenSeriesEquiv_apply P).symm
    exact ⟨hP0, hnat⟩
  · rintro ⟨hP0, hnat⟩
    let Q : R[X] := P
    have hQnat : Q.natDegree = α - 1 := hnat
    have hα_eq : α = Q.natDegree + 1 := by omega
    have hcoe : ((degreeLTGenSeriesEquiv R α P : R[X]) : PowerSeries R) =
        (Q.genSeriesNum : PowerSeries R) := by
      calc ((degreeLTGenSeriesEquiv R α P : R[X]) : PowerSeries R)
          = (1 - PowerSeries.X) ^ α * Q.evalNatPowerSeries := coe_degreeLTGenSeriesEquiv_apply P
        _ = (Q.genSeriesNum : PowerSeries R) := by
            rw [hα_eq, one_sub_X_pow_mul_evalNatPowerSeries]
    rw [coe_inj.mp hcoe]
    exact eval_one_genSeriesNum_ne_zero hP0

end DomainRatAlgebra

end Polynomial

/-! ### Stanley's rational generating series characterization and sharpness witnesses -/

namespace PowerSeries

section RatAlgebra
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over any commutative `ℚ`-algebra `R`, a sequence `a : ℕ → R` is given by evaluating a
polynomial `P ∈ R[X]` at every `n : ℕ` if and only if its ordinary generating series has the form
`U(X) (1 - X)^(-α)` with `deg U < α`. -/
theorem exists_polynomial_eval_eq_iff {a : ℕ → R} :
    (∃ P : R[X], ∀ n : ℕ, a n = P.eval (n : R)) ↔
      ∃ (α : ℕ) (U : R[X]), U.degree < (α : WithBot ℕ) ∧
        PowerSeries.mk a = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val := by
  constructor
  · rintro ⟨P, ha⟩
    have hmk : PowerSeries.mk a = P.evalNatPowerSeries := by ext n; simp [ha n]
    exact ⟨P.natDegree + 1, P.genSeriesNum, P.degree_genSeriesNum_lt,
      hmk.trans P.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow⟩
  · rintro ⟨α, U, hUdeg, hmk⟩
    obtain ⟨P, hP, _⟩ := Polynomial.existsUnique_evalNatPowerSeries_eq_mul_invOneSubPow hUdeg
    refine ⟨P, fun n ↦ ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff n) (hmk.trans hP.symm)
    simpa using hcoeff

end RatAlgebra

section DomainRatAlgebra
variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]

/-- Stanley's characterization of nonzero polynomial sequences (*Enumerative Combinatorics*, Vol. 1,
Corollary 4.3.1, inverse-power form): a nonzero sequence `a : ℕ → R` over a characteristic-zero
`ℚ`-algebra integral domain (such as any characteristic-zero field `K`, `ℚ`, `ℝ`, or `ℂ`) is given
by a polynomial `P ∈ R[X]` if and only if $\sum_{n \ge 0} a_n X^n = U(X) (1 - X)^{-\alpha}$ for
some $\alpha > 0$ and $U \in R[X]$ with $\deg U < \alpha$ and $U(1) \neq 0$. -/
theorem exists_polynomial_eval_eq_iff_invOneSubPow {a : ℕ → R} (ha : a ≠ 0) :
    (∃ P : R[X], ∀ n : ℕ, a n = P.eval (n : R)) ↔
      ∃ (α : ℕ) (U : R[X]), 0 < α ∧ U.degree < (α : WithBot ℕ) ∧ U.eval 1 ≠ 0 ∧
        PowerSeries.mk a = (U : PowerSeries R) * (PowerSeries.invOneSubPow R α).val := by
  have : CharZero R := algebraRat.charZero R
  constructor
  · rintro ⟨P, hP⟩
    have hP0 : P ≠ 0 := by
      intro h0
      apply ha
      ext n
      simp [hP n, h0]
    have hmk : PowerSeries.mk a = P.evalNatPowerSeries := by ext n; simp [hP n]
    exact ⟨P.natDegree + 1, P.genSeriesNum, Nat.succ_pos _, P.degree_genSeriesNum_lt,
      Polynomial.eval_one_genSeriesNum_ne_zero hP0,
      hmk.trans P.evalNatPowerSeries_eq_genSeriesNum_mul_invOneSubPow⟩
  · rintro ⟨α, U, _, hUdeg, _, hmk⟩
    exact exists_polynomial_eval_eq_iff.mpr ⟨α, U, hUdeg, hmk⟩

/-- Cleared-denominator form of `exists_polynomial_eval_eq_iff_invOneSubPow`:
$(1 - X)^\alpha \sum_{n \ge 0} a_n X^n = U(X)$ with $\alpha > 0$, $\deg U < \alpha$, and
$U(1) \neq 0$. -/
theorem exists_polynomial_eval_eq_iff_one_sub_X_pow_mul {a : ℕ → R} (ha : a ≠ 0) :
    (∃ P : R[X], ∀ n : ℕ, a n = P.eval (n : R)) ↔
      ∃ (α : ℕ) (U : R[X]), 0 < α ∧ U.degree < (α : WithBot ℕ) ∧ U.eval 1 ≠ 0 ∧
        (((1 - Polynomial.X : R[X]) ^ α : R[X]) : PowerSeries R) * PowerSeries.mk a =
          (U : PowerSeries R) := by
  rw [exists_polynomial_eval_eq_iff_invOneSubPow ha]
  refine ⟨fun ⟨α, U, hα, hdeg, hU1, hmk⟩ ↦
    ⟨α, U, hα, hdeg, hU1, eq_coe_mul_invOneSubPow_iff.mp hmk⟩,
    fun ⟨α, U, hα, hdeg, hU1, hmul⟩ ↦
    ⟨α, U, hα, hdeg, hU1, eq_coe_mul_invOneSubPow_iff.mpr hmul⟩⟩

end DomainRatAlgebra

/-! ### Sharpness witnesses -/

/-- Sharpness of the non-vanishing hypothesis $U(1) \neq 0$: taking $\alpha = 2$, $P = 1$, and
$U(X) = 1 - X \in \mathbb{Q}[X]$ satisfies $\deg U = 1 < 2$ and
$\sum_{n \ge 0} P(n) X^n = (1 - X)(1 - X)^{-2}$, yet $U(1) = 0$ and
$\mathrm{natDegree}(P) = 0 \neq 2 - 1$. -/
theorem exists_eval_one_eq_zero_natDegree_ne_sub_one :
    ∃ (α : ℕ) (P U : ℚ[X]), 0 < α ∧ U.degree < (α : WithBot ℕ) ∧ U.eval 1 = 0 ∧ P ≠ 0 ∧
      P.evalNatPowerSeries = (U : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ α).val ∧
      P.natDegree ≠ α - 1 := by
  refine ⟨2, 1, 1 - Polynomial.X, by omega, ?_, by simp, one_ne_zero, ?_, by simp⟩
  · refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · simp
    · exact Polynomial.degree_X_le.trans_lt (by norm_cast)
  · rw [Polynomial.evalNatPowerSeries_eq_mul_invOneSubPow_iff]
    have hser := Polynomial.one_sub_X_pow_mul_evalNatPowerSeries_of_natDegree_le
      (P := (1 : ℚ[X])) (d := 1) (by simp)
    simpa using hser

/-- Sharpness of the strict degree bound $\deg U < \alpha$: taking $\alpha = 1$ and
$U(X) = X \in \mathbb{Q}[X]$ satisfies $U(1) = 1 \neq 0$, yet the series
$X(1 - X)^{-1} = \sum_{n \ge 1} X^n$ is not the ordinary generating series of any polynomial
$P \in \mathbb{Q}[X]$ on all $n \ge 0$. -/
theorem exists_degree_ge_not_exists_polynomial_eval_eq :
    ∃ (α : ℕ) (U : ℚ[X]) (a : ℕ → ℚ), 0 < α ∧ U.eval 1 ≠ 0 ∧
      PowerSeries.mk a = (U : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ α).val ∧
      ¬ ∃ P : ℚ[X], ∀ n : ℕ, a n = P.eval (n : ℚ) := by
  let a : ℕ → ℚ := fun n ↦ if n = 0 then 0 else 1
  refine ⟨1, Polynomial.X, a, Nat.one_pos, by simp, ?_, ?_⟩
  · rw [eq_coe_mul_invOneSubPow_iff]
    ext n
    rcases n with _ | _ | n
    · simp [a]
    · simp [a, sub_mul, PowerSeries.coeff_succ_X_mul]
    · simp [a, sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
  · rintro ⟨P, hP⟩
    have hshift : (P.comp (Polynomial.X + 1)).evalNatPowerSeries =
        (1 : ℚ[X]).evalNatPowerSeries := by
      ext n
      simp only [Polynomial.coeff_evalNatPowerSeries, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have hn1 : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hn1, ← hP (n + 1)]
      simp [a]
    have hcomp : P.comp (Polynomial.X + 1) = 1 :=
      Polynomial.evalNatPowerSeries_injective hshift
    have hP0 := hP 0
    have heval0 : P.eval 0 = 1 := by
      have h := congrArg (Polynomial.eval (-1 : ℚ)) hcomp
      simpa using h
    simp [a, heval0] at hP0

end PowerSeries
