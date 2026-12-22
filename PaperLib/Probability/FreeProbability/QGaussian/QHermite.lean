module

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import PaperLib.Analysis.QCalculus.Basic
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Continuous and Rescaled $q$-Hermite Polynomials

This module develops the algebraic and analytic theory of the rescaled $q$-Hermite polynomials
$H_n(x \mid q)$ and the unrescaled continuous $q$-Hermite polynomials $h_n(x \mid q)$ in
`namespace PaperLib.ProbabilityTheory`:

1. **Positivity for $|q| < 1$**: strict positivity of `[n]_q`, `[n]_q!`, and `(q; q)_n` over `ℝ`
   for `|q| < 1` (`qInt_pos_of_abs_lt_one`, `qFactorial_pos_of_abs_lt_one`,
   `qPochhammer_self_pos_of_abs_lt_one`).
2. **Rescaled $q$-Hermite polynomials**: `qHermite q n` over `[CommRing R]` satisfying
   $H_0 = 1$, $H_1 = X$, $H_{n+2} = X H_{n+1} - [n+1]_q H_n$, with monicity, exact degree,
   leading coefficient, homomorphism naturality, and the `R`-module basis span theorem
   (`exists_eq_sum_qHermite`, `span_qHermite_eq_top`).
3. **Unrescaled continuous $q$-Hermite polynomials**: `continuousQHermite q n` satisfying
   $h_0 = 1$, $h_1 = 2 X$, $h_{n+2} = 2 X h_{n+1} - (1 - q^{n+1}) h_n$, trigonometric cosine
   expansion over `ℂ` (`eval_cos_continuousQHermite`), scaling bridge to `qHermite` over `ℝ` for
   `q < 1` (`eval_qHermite_eq_eval_continuousQHermite_div`), uniform linear growth bound on
   `[-1, 1]` for `|q| < 1` (`exists_bound_eval_continuousQHermite`), and the 5-term algebraic
   Poisson kernel polynomial recurrence identity (`continuousQHermite_five_term_poisson_identity`).

## Main declarations

* `PaperLib.ProbabilityTheory.qInt_pos_of_abs_lt_one`,
  `PaperLib.ProbabilityTheory.qFactorial_pos_of_abs_lt_one`,
  `PaperLib.ProbabilityTheory.qPochhammer_self_pos_of_abs_lt_one`.
* `PaperLib.ProbabilityTheory.qHermite`, `PaperLib.ProbabilityTheory.qHermite_def`,
  `PaperLib.ProbabilityTheory.qHermite_zero`, `PaperLib.ProbabilityTheory.qHermite_one`,
  `PaperLib.ProbabilityTheory.qHermite_add_two`, `PaperLib.ProbabilityTheory.X_mul_qHermite_succ`,
  `PaperLib.ProbabilityTheory.X_mul_qHermite`, `PaperLib.ProbabilityTheory.qHermite_monic`,
  `PaperLib.ProbabilityTheory.natDegree_qHermite`, `PaperLib.ProbabilityTheory.degree_qHermite`,
  `PaperLib.ProbabilityTheory.leadingCoeff_qHermite`, `PaperLib.ProbabilityTheory.map_qHermite`,
  `PaperLib.ProbabilityTheory.eval_qHermite_add_two`,
  `PaperLib.ProbabilityTheory.aeval_qHermite_add_two`,
  `PaperLib.ProbabilityTheory.exists_eq_sum_qHermite`,
  `PaperLib.ProbabilityTheory.span_qHermite_eq_top`.
* `PaperLib.ProbabilityTheory.continuousQHermite`,
  `PaperLib.ProbabilityTheory.continuousQHermite_def`,
  `PaperLib.ProbabilityTheory.continuousQHermite_zero`,
  `PaperLib.ProbabilityTheory.continuousQHermite_one`,
  `PaperLib.ProbabilityTheory.continuousQHermite_add_two`,
  `PaperLib.ProbabilityTheory.map_continuousQHermite`,
  `PaperLib.ProbabilityTheory.eval_continuousQHermite_add_two`,
  `PaperLib.ProbabilityTheory.eval_cos_continuousQHermite`,
  `PaperLib.ProbabilityTheory.eval_qHermite_eq_eval_continuousQHermite_div`,
  `PaperLib.ProbabilityTheory.exists_bound_eval_continuousQHermite`,
  `PaperLib.ProbabilityTheory.continuousQHermite_five_term_poisson_identity`,
  `PaperLib.ProbabilityTheory.continuousQHermite_qBinom_orthog_sum`,
  `PaperLib.ProbabilityTheory.summable_continuousQHermite_poisson_series`,
  `PaperLib.ProbabilityTheory.continuousQHermite_poisson_series_step`,
  `PaperLib.ProbabilityTheory.tendsto_continuousQHermite_poisson_series_zero`.

## References

* Ismail–Stanton–Viennot (1987), *The combinatorics of $q$-Hermite polynomials and the Askey–Wilson
  integral*, European J. Combin. 8, 379–392.
* Koekoek–Swarttouw (1998), *The Askey-scheme of hypergeometric orthogonal polynomials and its
  $q$-analogue*, Section 3.26 (Continuous $q$-Hermite polynomials).
* arXiv:math_0009023 (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Polynomial

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Positivity Helpers for `|q| < 1` -/

section Positivity

/-- Strict positivity $0 < [n]_q$ over `ℝ` for `|q| < 1` and $0 < n$. -/
theorem qInt_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : 0 < n) :
    0 < QAnalogue.qInt q n := by
  have h1q : 0 < 1 - q := sub_pos.mpr (abs_lt.mp hq).2
  have hqn : q ^ n < 1 := by
    have hpow : |q ^ n| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg q) hq hn.ne'
    exact (abs_lt.mp hpow).2
  have hmul : (1 - q) * QAnalogue.qInt q n = 1 - q ^ n := QAnalogue.one_sub_mul_qInt q n
  nlinarith

/-- Strict positivity $0 < [n]_q!$ over `ℝ` for `|q| < 1`. -/
theorem qFactorial_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_pos ih (qInt_pos_of_abs_lt_one hq (Nat.succ_pos n))

/-- Strict positivity $0 < (q; q)_n$ over `ℝ` for `|q| < 1`. -/
theorem qPochhammer_self_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer q q n := by
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have h1q : 0 < 1 - q := sub_pos.mpr (abs_lt.mp hq).2
  exact mul_pos (pow_pos h1q n) (qFactorial_pos_of_abs_lt_one hq n)

end Positivity

/-! ### Section 2: Rescaled $q$-Hermite Polynomials -/

section QHermite

variable {R : Type*} [CommRing R]

/-- The rescaled $q$-Hermite polynomial $H_n(X \mid q) \in R[X]$ over a commutative ring `R`,
defined by $H_0 = 1$, $H_1 = X$, and $H_{n + 2} = X H_{n + 1} - [n + 1]_q H_n$. -/
@[expose] noncomputable def qHermite (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * qHermite q (n + 1) - C (QAnalogue.qInt q (n + 1)) * qHermite q n

/-- Explicit structural definition of `PaperLib.ProbabilityTheory.qHermite`. -/
theorem qHermite_def (q : R) (n : ℕ) :
    qHermite q n =
      match n with
      | 0 => 1
      | 1 => X
      | n + 2 => X * qHermite q (n + 1) - C (QAnalogue.qInt q (n + 1)) * qHermite q n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base case $H_0(X \mid q) = 1$. -/
@[simp, grind =]
theorem qHermite_zero (q : R) : qHermite q 0 = 1 := rfl

/-- Degree-one evaluation $H_1(X \mid q) = X$. -/
@[simp, grind =]
theorem qHermite_one (q : R) : qHermite q 1 = X := rfl

/-- Three-term recurrence
$H_{n + 2}(X \mid q) = X H_{n + 1}(X \mid q) - [n + 1]_q H_n(X \mid q)$. -/
theorem qHermite_add_two (q : R) (n : ℕ) :
    qHermite q (n + 2) =
      X * qHermite q (n + 1) - C (QAnalogue.qInt q (n + 1)) * qHermite q n := rfl

/-- Multiplication by `X`:
$X H_{n + 1}(X \mid q) = H_{n + 2}(X \mid q) + [n + 1]_q H_n(X \mid q)$. -/
theorem X_mul_qHermite_succ (q : R) (n : ℕ) :
    X * qHermite q (n + 1) =
      qHermite q (n + 2) + C (QAnalogue.qInt q (n + 1)) * qHermite q n := by
  rw [qHermite_add_two]
  ring

/-- General multiplication by `X` for $H_n(X \mid q)$ (`n = 0` or `n ≥ 1`). -/
theorem X_mul_qHermite (q : R) (n : ℕ) :
    X * qHermite q n =
      if n = 0 then qHermite q 1
      else qHermite q (n + 1) + C (QAnalogue.qInt q n) * qHermite q (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact X_mul_qHermite_succ q k

private lemma degree_qHermite_and_monic (q : R) (n : ℕ) :
    (qHermite q n).Monic ∧ (Nontrivial R → (qHermite q n).degree = (n : WithBot ℕ)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨Polynomial.monic_one, fun _ ↦ Polynomial.degree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, fun _ ↦ Polynomial.degree_X⟩
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨hm1, hd1⟩
      rcases ih m (by omega) with ⟨_, hd0⟩
      rcases subsingleton_or_nontrivial R with _ | hnt
      · exact ⟨Polynomial.monic_of_subsingleton _, fun h ↦ absurd h (not_nontrivial R)⟩
      · have hxm : (X * qHermite q (m + 1)).Monic := Polynomial.monic_X.mul hm1
        have hdeg_lhs : (X * qHermite q (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
          rw [hm1.degree_mul, Polynomial.degree_X, hd1 hnt]
          norm_cast
          omega
        have hdeg_rhs :
            (C (QAnalogue.qInt q (m + 1)) * qHermite q m).degree <
              (X * qHermite q (m + 1)).degree := by
          have hle : (C (QAnalogue.qInt q (m + 1)) * qHermite q m).degree ≤ (m : WithBot ℕ) := by
            refine (Polynomial.degree_mul_le _ _).trans ?_
            have h0 := add_le_add (Polynomial.degree_C_le (a := QAnalogue.qInt q (m + 1)))
              (hd0 hnt).le
            simpa using h0
          rw [hdeg_lhs]
          exact lt_of_le_of_lt hle (by norm_cast; omega)
        rw [qHermite_add_two, sub_eq_add_neg]
        have hneg : (- (C (QAnalogue.qInt q (m + 1)) * qHermite q m)).degree <
            (X * qHermite q (m + 1)).degree := by
          simpa only [Polynomial.degree_neg] using hdeg_rhs
        refine ⟨hxm.add_of_left hneg, fun _ ↦ ?_⟩
        rw [Polynomial.degree_add_eq_left_of_degree_lt hneg, hdeg_lhs]

/-- Every rescaled $q$-Hermite polynomial $H_n(X \mid q)$ is monic over any commutative ring `R`. -/
theorem qHermite_monic (q : R) (n : ℕ) : (qHermite q n).Monic :=
  (degree_qHermite_and_monic q n).1

/-- Exact degree of $H_n(X \mid q)$ over a nontrivial commutative ring `R`. -/
@[simp, grind =]
theorem natDegree_qHermite [Nontrivial R] (q : R) (n : ℕ) : (qHermite q n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some ((degree_qHermite_and_monic q n).2 inferInstance)

/-- Exact `WithBot ℕ`-valued degree of $H_n(X \mid q)$ over a nontrivial commutative ring `R`. -/
@[simp]
theorem degree_qHermite [Nontrivial R] (q : R) (n : ℕ) : (qHermite q n).degree = n :=
  (degree_qHermite_and_monic q n).2 inferInstance

/-- Leading coefficient of $H_n(X \mid q)$ equals `1` over any commutative ring `R`. -/
@[simp]
theorem leadingCoeff_qHermite (q : R) (n : ℕ) : (qHermite q n).leadingCoeff = 1 :=
  (qHermite_monic q n).leadingCoeff

/-- Commutativity of `qHermite` with polynomial mapping along any ring homomorphism
`f : R →+* S`. -/
@[simp, grind =]
theorem map_qHermite {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    (qHermite q n).map f = qHermite (f q) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [qHermite_add_two, qHermite_add_two, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, QAnalogue.map_qInt,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Pointwise evaluation recurrence for $H_{n + 2}(x \mid q)$. -/
theorem eval_qHermite_add_two (q x : R) (n : ℕ) :
    (qHermite q (n + 2)).eval x =
      x * (qHermite q (n + 1)).eval x - QAnalogue.qInt q (n + 1) * (qHermite q n).eval x := by
  rw [qHermite_add_two, eval_sub, eval_mul, eval_mul, eval_X, eval_C]

/-- Algebra evaluation recurrence for `Polynomial.aeval x (qHermite q (n + 2))`. -/
theorem aeval_qHermite_add_two {A : Type*} [CommRing A] [Algebra R A] (q : R) (x : A) (n : ℕ) :
    Polynomial.aeval x (qHermite q (n + 2)) =
      x * Polynomial.aeval x (qHermite q (n + 1)) -
        algebraMap R A (QAnalogue.qInt q (n + 1)) * Polynomial.aeval x (qHermite q n) := by
  rw [qHermite_add_two, map_sub, map_mul, map_mul, aeval_X, aeval_C]

/-- Every polynomial `P : R[X]` over a commutative ring `R` is an `R`-linear combination of
`qHermite q k` for `k ≤ P.natDegree`. -/
theorem exists_eq_sum_qHermite (q : R) (P : R[X]) :
    ∃ c : ℕ → R, P = ∑ k ∈ Finset.range (P.natDegree + 1), C (c k) * qHermite q k := by
  rcases subsingleton_or_nontrivial R with _ | hnt
  · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  · suffices h : ∀ d : ℕ, ∀ Q : R[X], Q.natDegree ≤ d →
        ∃ c : ℕ → R, Q = ∑ k ∈ Finset.range (d + 1), C (c k) * qHermite q k from
      h P.natDegree P le_rfl
    intro d
    induction d with
    | zero =>
      intro Q hQ
      refine ⟨fun _ ↦ Q.coeff 0, ?_⟩
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, qHermite_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hQ
    | succ d ih =>
      intro Q hQ
      let a : R := Q.coeff (d + 1)
      let Q' : R[X] := Q - C a * qHermite q (d + 1)
      have hQ'deg : Q'.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        have hdeg_term : (C a * qHermite q (d + 1)).degree ≤ ((d + 1 : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_mul_le _ _).trans ?_
          simpa using add_le_add (Polynomial.degree_C_le (a := a)) (degree_qHermite q (d + 1)).le
        rw [show Q' = Q - C a * qHermite q (d + 1) from rfl, Polynomial.coeff_sub]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk_gt
        · have hcoeff_top : (C a * qHermite q (d + 1)).coeff (d + 1) = a := by
            rw [Polynomial.coeff_C_mul]
            nth_rw 2 [← natDegree_qHermite q (d + 1)]
            rw [Polynomial.coeff_natDegree, leadingCoeff_qHermite, mul_one]
          rw [hcoeff_top, sub_self]
        · have hQ_zero : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hterm_zero : (C a * qHermite q (d + 1)).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_le_of_lt hdeg_term (by exact_mod_cast hk_gt))
          rw [hQ_zero, hterm_zero, sub_zero]
      obtain ⟨c', hc'⟩ := ih Q' hQ'deg
      refine ⟨fun k ↦ if k = d + 1 then a else c' k, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum_eq : ∑ x ∈ Finset.range (d + 1),
          C (if x = d + 1 then a else c' x) * qHermite q x = Q' := by
        rw [hc']
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ d + 1 := (Finset.mem_range.mp hk).ne
        simp [hkne]
      rw [hsum_eq]
      dsimp only [Q']
      ring

/-- The rescaled $q$-Hermite polynomials $\{H_n(X \mid q)\}_{n \in \mathbb{N}}$ span `R[X]` as an
`R`-module over any commutative ring `R`. -/
theorem span_qHermite_eq_top (q : R) :
    Submodule.span R (Set.range (qHermite q)) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  obtain ⟨c, hc⟩ := exists_eq_sum_qHermite q P
  rw [hc]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, rfl⟩)

end QHermite

/-! ### Section 3: Unrescaled Continuous $q$-Hermite Polynomials -/

section ContinuousQHermite

variable {R : Type*} [CommRing R]

/-- The unrescaled continuous $q$-Hermite polynomial $h_n(X \mid q) \in R[X]$ over a commutative
ring `R`, defined by $h_0 = 1$, $h_1 = 2 X$, and
$h_{n + 2} = 2 X h_{n + 1} - (1 - q^{n + 1}) h_n$. -/
@[expose] noncomputable def continuousQHermite (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 =>
      C 2 * X * continuousQHermite q (n + 1) - C (1 - q ^ (n + 1)) * continuousQHermite q n

/-- Explicit structural definition of `PaperLib.ProbabilityTheory.continuousQHermite`. -/
theorem continuousQHermite_def (q : R) (n : ℕ) :
    continuousQHermite q n =
      match n with
      | 0 => 1
      | 1 => C 2 * X
      | n + 2 =>
          C 2 * X * continuousQHermite q (n + 1) -
            C (1 - q ^ (n + 1)) * continuousQHermite q n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base case $h_0(X \mid q) = 1$. -/
@[simp, grind =]
theorem continuousQHermite_zero (q : R) : continuousQHermite q 0 = 1 := rfl

/-- Degree-one evaluation $h_1(X \mid q) = 2 X$. -/
@[simp, grind =]
theorem continuousQHermite_one (q : R) : continuousQHermite q 1 = C 2 * X := rfl

/-- Three-term recurrence
$h_{n + 2}(X \mid q) = 2 X h_{n + 1}(X \mid q) - (1 - q^{n + 1}) h_n(X \mid q)$. -/
theorem continuousQHermite_add_two (q : R) (n : ℕ) :
    continuousQHermite q (n + 2) =
      C 2 * X * continuousQHermite q (n + 1) -
        C (1 - q ^ (n + 1)) * continuousQHermite q n := rfl

/-- Commutativity of `continuousQHermite` with polynomial mapping along any ring homomorphism
`f : R →+* S`. -/
@[simp, grind =]
theorem map_continuousQHermite {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    (continuousQHermite q n).map f = continuousQHermite (f q) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [continuousQHermite_one, continuousQHermite_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_ofNat]
    | m + 2 =>
      rw [continuousQHermite_add_two, continuousQHermite_add_two, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X, map_ofNat, map_sub, map_one, map_pow,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Pointwise evaluation recurrence for $h_{n + 2}(x \mid q)$. -/
theorem eval_continuousQHermite_add_two (q x : R) (n : ℕ) :
    (continuousQHermite q (n + 2)).eval x =
      2 * x * (continuousQHermite q (n + 1)).eval x -
        (1 - q ^ (n + 1)) * (continuousQHermite q n).eval x := by
  rw [continuousQHermite_add_two, eval_sub, eval_mul, eval_mul, eval_mul, eval_C, eval_X, eval_C]

end ContinuousQHermite

section TrigonometricAndBounds

private lemma two_mul_cos_eq_exp_add_exp (θ : ℝ) :
    2 * (Real.cos θ : ℂ) =
      Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (θ : ℂ) * Complex.I = Complex.I * θ := mul_comm _ _
  have h2 : -(θ : ℂ) * Complex.I = -Complex.I * θ := by ring
  rw [h1, h2]
  ring

private lemma qBinom_step_continuousQHermite {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    QAnalogue.qBinom q (m + 2) (k + 1) =
      QAnalogue.qBinom q (m + 1) (k + 1) + QAnalogue.qBinom q (m + 1) k -
        (1 - q ^ (m + 1)) * QAnalogue.qBinom q m k := by
  have h1 := QAnalogue.qBinom_succ_succ q (m + 1) k
  have h2 : QAnalogue.qBinom q (m + 1) (k + 1) * (1 - q ^ (k + 1)) =
      QAnalogue.qBinom q m k * (1 - q ^ (m + 1)) := by
    rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
    linear_combination (1 - q) * QAnalogue.qBinom_succ_mul_qInt q m k
  linear_combination h1 - h2

/-- Trigonometric expansion of continuous $q$-Hermite polynomials over `ℂ`:
$h_n(\cos \theta \mid q) = \sum_{k = 0}^n \binom{n}{k}_q e^{i (n - 2k) \theta}$. -/
theorem eval_cos_continuousQHermite (q : ℂ) (θ : ℝ) (n : ℕ) :
    (continuousQHermite q n).eval (Real.cos θ : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * Complex.exp (Complex.I * (((n : ℤ) - 2 * (k : ℤ)) : ℂ) * θ) := by
  let e : ℕ → ℕ → ℂ := fun m k ↦
    Complex.exp (Complex.I * (((m : ℤ) - 2 * (k : ℤ)) : ℂ) * θ)
  change (continuousQHermite q n).eval (Real.cos θ : ℂ) =
    ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * e n k
  have he_plus : ∀ m k : ℕ, Complex.exp (Complex.I * θ) * e m k = e (m + 1) k := fun m k ↦ by
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_minus : ∀ m k : ℕ, Complex.exp (-Complex.I * θ) * e m k = e (m + 1) (k + 1) :=
    fun m k ↦ by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have he_shift : ∀ m k : ℕ, e m k = e (m + 2) (k + 1) := fun m k ↦ by
    dsimp only [e]
    congr 1
    push_cast
    ring
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [continuousQHermite_zero, eval_one, e]
      simp
    | 1 =>
      rw [continuousQHermite_one, eval_mul, eval_C, eval_X, two_mul_cos_eq_exp_add_exp,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, one_mul, e]
      congr 2 <;> push_cast <;> ring
    | m + 2 =>
      rw [eval_continuousQHermite_add_two, ih (m + 1) (by omega), ih m (by omega),
        two_mul_cos_eq_exp_add_exp, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ k ∈ Finset.range (m + 2),
          Complex.exp (Complex.I * θ) * (QAnalogue.qBinom q (m + 1) k * e (m + 1) k)) =
          ∑ k ∈ Finset.range (m + 2), QAnalogue.qBinom q (m + 1) k * e (m + 2) k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_left_comm, he_plus]
      have h2 : (∑ k ∈ Finset.range (m + 2),
          Complex.exp (-Complex.I * θ) * (QAnalogue.qBinom q (m + 1) k * e (m + 1) k)) =
          ∑ k ∈ Finset.range (m + 2), QAnalogue.qBinom q (m + 1) k * e (m + 2) (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_left_comm, he_minus]
      have h3 : (∑ k ∈ Finset.range (m + 1),
          (1 - q ^ (m + 1)) * (QAnalogue.qBinom q m k * e m k)) =
          ∑ k ∈ Finset.range (m + 1),
            (1 - q ^ (m + 1)) * QAnalogue.qBinom q m k * e (m + 2) (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, he_shift]
      rw [h1, h2, h3]
      have hdrop : (∑ k ∈ Finset.range (m + 2), QAnalogue.qBinom q (m + 1) k * e (m + 2) k) =
          e (m + 2) 0 + ∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q (m + 1) (k + 1) * e (m + 2) (k + 1) := by
        rw [Finset.sum_range_succ', QAnalogue.qBinom_zero_right, one_mul, add_comm]
      have hdrop2 : (∑ k ∈ Finset.range (m + 2),
            QAnalogue.qBinom q (m + 1) k * e (m + 2) (k + 1)) =
          (∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q (m + 1) k * e (m + 2) (k + 1)) +
            e (m + 2) (m + 2) := by
        rw [Finset.sum_range_succ, QAnalogue.qBinom_self, one_mul]
      have hrhs : (∑ k ∈ Finset.range (m + 3), QAnalogue.qBinom q (m + 2) k * e (m + 2) k) =
          e (m + 2) 0 +
            (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q (m + 2) (k + 1) * e (m + 2) (k + 1)) +
            e (m + 2) (m + 2) := by
        rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ' _ (m + 1),
          QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, one_mul, one_mul]
        ring
      rw [hdrop, hdrop2, hrhs]
      have hmid : (∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q (m + 1) (k + 1) * e (m + 2) (k + 1)) +
          (∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q (m + 1) k * e (m + 2) (k + 1)) -
          (∑ k ∈ Finset.range (m + 1),
            (1 - q ^ (m + 1)) * QAnalogue.qBinom q m k * e (m + 2) (k + 1)) =
          ∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q (m + 2) (k + 1) * e (m + 2) (k + 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [qBinom_step_continuousQHermite]
        ring
      linear_combination hmid

/-- Scaling bridge between rescaled $q$-Hermite polynomials `qHermite` and unrescaled continuous
$q$-Hermite polynomials `continuousQHermite` over `ℝ` for `q < 1`:
`H_n(2x / √(1 - q) | q) = h_n(x | q) / (√(1 - q)) ^ n`. -/
theorem eval_qHermite_eq_eval_continuousQHermite_div {q : ℝ} (hq : q < 1) (x : ℝ) (n : ℕ) :
    (qHermite q n).eval (2 * x / Real.sqrt (1 - q)) =
      (continuousQHermite q n).eval x / (Real.sqrt (1 - q)) ^ n := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  have hs_sq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [eval_qHermite_add_two, eval_continuousQHermite_add_two,
        ih (m + 1) (by omega), ih m (by omega)]
      have hqint : QAnalogue.qInt q (m + 1) = (1 - q ^ (m + 1)) / (1 - q) :=
        QCalculus.qInt_eq_one_sub_pow_div hq.ne (m + 1)
      rw [hqint]
      have hpow0 : Real.sqrt (1 - q) ^ m ≠ 0 := pow_ne_zero _ hs_pos.ne'
      have hpow2 : Real.sqrt (1 - q) ^ (m + 2) = Real.sqrt (1 - q) ^ m * (1 - q) := by
        rw [pow_add, hs_sq]
      rw [hpow2, show Real.sqrt (1 - q) ^ (m + 1) = Real.sqrt (1 - q) ^ m * Real.sqrt (1 - q) by
        rw [pow_succ]]
      field_simp [hs_pos.ne', hpow0, h1q.ne']
      rw [hs_sq]
      ring

/-- Uniform linear growth bound for continuous $q$-Hermite polynomials on `[-1, 1]` when
`|q| < 1`: there exists `C > 0` such that `|h_n(cos θ | q)| ≤ C * (n + 1)` for all `n, θ`. -/
theorem exists_bound_eval_continuousQHermite {q : ℝ} (hq : |q| < 1) :
    ∃ C > 0, ∀ n (θ : ℝ), |(continuousQHermite q n).eval (Real.cos θ)| ≤ C * (n + 1) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have htend := TauCeti.tendsto_qPochhammer hq_norm (q : ℂ)
  have hne_inf : TauCeti.qPochhammerInf (q : ℂ) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  have hnorm_tend : Filter.Tendsto (fun n : ℕ ↦ ‖TauCeti.qPochhammer (q : ℂ) q n‖)
      Filter.atTop (nhds ‖TauCeti.qPochhammerInf (q : ℂ) q‖) := htend.norm
  have hpos_inf : 0 < ‖TauCeti.qPochhammerInf (q : ℂ) q‖ := norm_pos_iff.mpr hne_inf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend
    (‖TauCeti.qPochhammerInf (q : ℂ) q‖ / 2) (half_pos hpos_inf)
  let M_hi : ℝ := Real.exp (|q| / (1 - |q|))
  let fin_min : ℝ := (Finset.range (N + 1)).inf'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ ‖TauCeti.qPochhammer (q : ℂ) q k‖)
  let m_lo : ℝ := min fin_min (‖TauCeti.qPochhammerInf (q : ℂ) q‖ / 2)
  have hfin_pos : 0 < fin_min := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
      (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ : (Finset.range (N + 1)).Nonempty)
      (fun k ↦ ‖TauCeti.qPochhammer (q : ℂ) q k‖)
    change 0 < (Finset.range (N + 1)).inf' _ _
    rw [hk]
    exact norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm k)
  have hm_pos : 0 < m_lo := lt_min hfin_pos (half_pos hpos_inf)
  have hlo : ∀ k : ℕ, m_lo ≤ ‖TauCeti.qPochhammer (q : ℂ) q k‖ := fun k ↦ by
    by_cases hk : k ≤ N
    · exact (min_le_left _ _).trans
        (Finset.inf'_le (f := fun j ↦ ‖TauCeti.qPochhammer (q : ℂ) q j‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · have hkN : N ≤ k := by omega
      have hdist := hN k hkN
      rw [Real.dist_eq, abs_lt] at hdist
      exact (min_le_right _ _).trans (by linarith)
  have hhi : ∀ k : ℕ, ‖TauCeti.qPochhammer (q : ℂ) q k‖ ≤ M_hi := fun k ↦ by
    simpa [Complex.norm_real] using QCalculus.norm_qPochhammer_le_exp (q : ℂ) hq_norm k
  refine ⟨M_hi / (m_lo * m_lo), by positivity, fun n θ ↦ ?_⟩
  have hcast : (((continuousQHermite q n).eval (Real.cos θ) : ℝ) : ℂ) =
      (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        rw [eval_continuousQHermite_add_two, eval_continuousQHermite_add_two]
        push_cast [ih (m + 1) (by omega), ih m (by omega)]
        rfl
  have hnorm_eq : |(continuousQHermite q n).eval (Real.cos θ)| =
      ‖(continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ)‖ := by
    rw [← hcast, Complex.norm_real]
    rfl
  rw [hnorm_eq, eval_cos_continuousQHermite]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 1),
        ‖QAnalogue.qBinom (q : ℂ) n k *
          Complex.exp (Complex.I * (((n : ℤ) - 2 * (k : ℤ)) : ℂ) * θ)‖
      = ∑ k ∈ Finset.range (n + 1), ‖QAnalogue.qBinom (q : ℂ) n k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, show Complex.I * (((n : ℤ) - 2 * (k : ℤ)) : ℂ) * θ =
            ((((n : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (M_hi / (m_lo * m_lo)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq_norm hkn, norm_div, norm_mul]
        exact div_le_div₀ (by positivity) (hhi n) (mul_pos hm_pos hm_pos)
          (mul_le_mul (hlo k) (hlo (n - k)) hm_pos.le (norm_nonneg _))
    _ = M_hi / (m_lo * m_lo) * (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        norm_cast

/-- Algebraic 5-term Poisson kernel polynomial identity over any `[CommRing R]`.
Writing $p_k = h_k(x \mid q)\, h_k(y \mid q)$, clearing denominators in
$(1 - q^{n+4}) a_{n+4} = 4 x y a_{n+3} - (4 x^2 + 4 y^2 - 2 + (1 + q) q^{n+2}) a_{n+2}
  + 4 x y a_{n+1} - (1 - q^{n+1}) a_n$ for $a_k = p_k / (q; q)_k$ yields an exact polynomial
identity relating $p_{n+4}$ down to $p_n$. -/
theorem continuousQHermite_five_term_poisson_identity {R : Type*} [CommRing R]
    (q x y : R) (n : ℕ) :
    let p : ℕ → R := fun k ↦
      (continuousQHermite q k).eval x * (continuousQHermite q k).eval y
    p (n + 4) - 4 * x * y * p (n + 3) +
        (4 * x ^ 2 + 4 * y ^ 2 - 2 + (1 + q) * q ^ (n + 2)) * (1 - q ^ (n + 3)) * p (n + 2) -
        4 * x * y * (1 - q ^ (n + 2)) * (1 - q ^ (n + 3)) * p (n + 1) +
        (1 - q ^ (n + 1)) ^ 2 * (1 - q ^ (n + 2)) * (1 - q ^ (n + 3)) * p n = 0 := by
  intro p
  dsimp only [p]
  set hx0 := (continuousQHermite q n).eval x
  set hx1 := (continuousQHermite q (n + 1)).eval x
  set hy0 := (continuousQHermite q n).eval y
  set hy1 := (continuousQHermite q (n + 1)).eval y
  have hx2 : (continuousQHermite q (n + 2)).eval x = 2 * x * hx1 - (1 - q ^ (n + 1)) * hx0 :=
    eval_continuousQHermite_add_two q x n
  have hx3 : (continuousQHermite q (n + 3)).eval x =
      2 * x * (2 * x * hx1 - (1 - q ^ (n + 1)) * hx0) - (1 - q ^ (n + 2)) * hx1 := by
    rw [eval_continuousQHermite_add_two q x (n + 1), hx2]
  have hx4 : (continuousQHermite q (n + 4)).eval x =
      2 * x * (2 * x * (2 * x * hx1 - (1 - q ^ (n + 1)) * hx0) - (1 - q ^ (n + 2)) * hx1) -
        (1 - q ^ (n + 3)) * (2 * x * hx1 - (1 - q ^ (n + 1)) * hx0) := by
    rw [eval_continuousQHermite_add_two q x (n + 2), hx3, hx2]
  have hy2 : (continuousQHermite q (n + 2)).eval y = 2 * y * hy1 - (1 - q ^ (n + 1)) * hy0 :=
    eval_continuousQHermite_add_two q y n
  have hy3 : (continuousQHermite q (n + 3)).eval y =
      2 * y * (2 * y * hy1 - (1 - q ^ (n + 1)) * hy0) - (1 - q ^ (n + 2)) * hy1 := by
    rw [eval_continuousQHermite_add_two q y (n + 1), hy2]
  have hy4 : (continuousQHermite q (n + 4)).eval y =
      2 * y * (2 * y * (2 * y * hy1 - (1 - q ^ (n + 1)) * hy0) - (1 - q ^ (n + 2)) * hy1) -
        (1 - q ^ (n + 3)) * (2 * y * hy1 - (1 - q ^ (n + 1)) * hy0) := by
    rw [eval_continuousQHermite_add_two q y (n + 2), hy3, hy2]
  rw [hx4, hy4, hx3, hy3, hx2, hy2, pow_succ q (n + 2), pow_succ q (n + 1)]
  ring

/-- Coercion bridge for evaluating `continuousQHermite` over `ℝ` inside `ℂ`. -/
theorem eval_continuousQHermite_ofReal (q x : ℝ) (n : ℕ) :
    (((continuousQHermite q n).eval x : ℝ) : ℂ) =
      (continuousQHermite (q : ℂ) n).eval (x : ℂ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [eval_continuousQHermite_add_two, eval_continuousQHermite_add_two]
      push_cast [ih (m + 1) (by omega), ih m (by omega)]
      rfl

/-- Uniform positive lower bound on `(q; q)_n` for `|q| < 1`. -/
theorem exists_pos_le_qPochhammer_self {q : ℝ} (hq : |q| < 1) :
    ∃ m > 0, ∀ n : ℕ, m ≤ TauCeti.qPochhammer q q n := by
  have hq_real : ‖q‖ < 1 := by simpa using hq
  have htend := (TauCeti.tendsto_qPochhammer hq_real q).norm
  have hpos_inf : 0 < ‖TauCeti.qPochhammerInf q q‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_real hq_real)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (‖TauCeti.qPochhammerInf q q‖ / 2)
    (half_pos hpos_inf)
  let fin_min : ℝ := (Finset.range (N + 1)).inf'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k ↦ TauCeti.qPochhammer q q k)
  have hfin_pos : 0 < fin_min := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
      (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ : (Finset.range (N + 1)).Nonempty)
      (fun k ↦ TauCeti.qPochhammer q q k)
    change 0 < (Finset.range (N + 1)).inf' _ _
    rw [hk]
    exact qPochhammer_self_pos_of_abs_lt_one hq k
  refine ⟨min fin_min (‖TauCeti.qPochhammerInf q q‖ / 2), lt_min hfin_pos (half_pos hpos_inf),
    fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact (min_le_left _ _).trans
      (Finset.inf'_le (f := fun j ↦ TauCeti.qPochhammer q q j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hdist := hN k (by omega)
    rw [Real.dist_eq, abs_lt, Real.norm_of_nonneg (qPochhammer_self_pos_of_abs_lt_one hq k).le]
      at hdist
    exact (min_le_right _ _).trans (by linarith)

/-- Real-valued infinite $q$-Pochhammer positivity: if `|a| < 1` and `|q| < 1` over `ℝ`, then
`TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)` is real and has strictly positive real part. -/
theorem qPochhammerInf_ofReal_eq_and_pos {a q : ℝ} (ha : |a| < 1) (hq : |q| < 1) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re : ℂ) ∧
      0 < (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hq_real : ‖q‖ < 1 := by simpa using hq
  have ha_real : ‖a‖ < 1 := by simpa using ha
  have hreal : TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) =
      ((TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re : ℂ) := by
    have hs : star (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)) =
        TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
      rw [TauCeti.star_qPochhammerInf hq_norm, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
    have him := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp [show (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im = 0 by
      linarith])
  refine ⟨hreal, ?_⟩
  have hre : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re = TauCeti.qPochhammerInf a q := by
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).re)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (TauCeti.tendsto_qPochhammer hq_norm (a : ℂ))
    have ht2 : Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer a q m)
        Filter.atTop (nhds (TauCeti.qPochhammerInf a q)) :=
      TauCeti.tendsto_qPochhammer hq_real a
    have hcon : (fun m : ℕ ↦ (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).re) =
        fun m : ℕ ↦ TauCeti.qPochhammer a q m := by
      ext m
      have hm : Complex.ofRealHom (TauCeti.qPochhammer a q m) =
          TauCeti.qPochhammer (a : ℂ) (q : ℂ) m :=
        TauCeti.map_qPochhammer Complex.ofRealHom a q m
      rw [← hm]; exact Complex.ofReal_re _
    rw [hcon] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [hre]
  have hpos_fin : ∀ m : ℕ, 0 < TauCeti.qPochhammer a q m := fun m ↦ by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
    have habs : |a * q ^ k| < 1 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ (abs_nonneg q) hq.le)).trans_lt ha
    exact (abs_lt.mp habs).2
  have hle : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq_real a)
      (Filter.Eventually.of_forall fun m ↦ (hpos_fin m).le)
  exact lt_of_le_of_ne hle (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_real ha_real).symm

/-- Low-degree algebraic identities for the continuous $q$-Hermite Poisson kernel recurrence at
degrees `1`, `2`, and `3` over any commutative ring `R`. -/
theorem continuousQHermite_poisson_low_deg {R : Type*} [CommRing R] (q x y : R) :
    let p : ℕ → R := fun k ↦
      (continuousQHermite q k).eval x * (continuousQHermite q k).eval y
    p 1 = 4 * x * y ∧
      p 2 - 4 * x * y * p 1 + (4 * x ^ 2 + 4 * y ^ 2 - 1 + q) * (1 - q) * p 0 = 0 ∧
      p 3 - 4 * x * y * p 2 + (4 * x ^ 2 + 4 * y ^ 2 - 2 + (1 + q) * q) * (1 - q ^ 2) * p 1 -
        4 * x * y * (1 - q) * (1 - q ^ 2) * p 0 = 0 := by
  intro p
  have h0 : ∀ z : R, (continuousQHermite q 0).eval z = 1 := fun z ↦ by simp
  have h1 : ∀ z : R, (continuousQHermite q 1).eval z = 2 * z := fun z ↦ by simp
  have h2 : ∀ z : R, (continuousQHermite q 2).eval z = 4 * z ^ 2 - (1 - q) := fun z ↦ by
    rw [eval_continuousQHermite_add_two, h1, h0, pow_one]; ring
  have h3 : ∀ z : R, (continuousQHermite q 3).eval z =
      2 * z * (4 * z ^ 2 - (1 - q)) - (1 - q ^ 2) * (2 * z) := fun z ↦ by
    rw [eval_continuousQHermite_add_two, h2, h1]
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [p] <;> simp only [h0, h1, h2, h3] <;> ring

private lemma tri_int_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
  have hsq : k * (k - 1) = 2 * m := by linarith
  rw [hsq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hge : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  omega

private lemma tri_succ_int_nonneg (k : ℤ) : 0 ≤ k * (k + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
  have hsq : k * (k + 1) = 2 * m := by linarith
  rw [hsq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hge : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  omega

private lemma continuous_qBinom_real (n k : ℕ) : Continuous fun q : ℝ ↦ QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using continuous_const
    | succ k => simpa using continuous_const
  | succ n ih =>
    cases k with
    | zero => simpa using continuous_const
    | succ k =>
      have h : (fun q : ℝ ↦ QAnalogue.qBinom q (n + 1) (k + 1)) =
          fun q : ℝ ↦ q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) + QAnalogue.qBinom q n k := by
        ext q; exact QAnalogue.qBinom_succ_succ q n k
      rw [h]
      exact ((continuous_pow (k + 1)).mul (ih (k + 1))).add (ih k)

private lemma continuousQHermite_qBinom_orthog_sum_ne_zero {q : ℝ} (hq : q ≠ 0) {n m d : ℕ}
    (hmn : m ≤ n) (hd : n + m = 2 * d) :
    ∑ l ∈ Finset.range (m + 1), QAnalogue.qBinom q m l *
      ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j *
        ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
          (q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
           q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat)) =
      if n = m then 2 * TauCeti.qPochhammer q q n else 0 := by
  have hinner : ∀ l ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j *
        ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
          (q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
           q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat))) =
      (if n = m ∧ l = 0 then TauCeti.qPochhammer q q n else 0) +
        (if n = m ∧ l = n then TauCeti.qPochhammer q q n else 0) := fun l hl ↦ by
    set r : ℤ := (d : ℤ) - (l : ℤ)
    have hsplit1 : ∀ j : ℕ,
        QAnalogue.qBinom q n j *
          ((-1 : ℝ) ^ (r - (j : ℤ)) *
            (q ^ (-(r - (j : ℤ)) * (-(r - (j : ℤ)) - 1) / 2).toNat +
              q ^ (-(r - (j : ℤ)) * (-(r - (j : ℤ)) + 1) / 2).toNat)) =
        ((-1 : ℝ) ^ r * q ^ (r * (r - 1) / 2) *
          ((-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q n j * (q ^ (1 - r)) ^ j)) +
        ((-1 : ℝ) ^ r * q ^ (r * (r + 1) / 2) *
          ((-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q n j * (q ^ (-r)) ^ j)) :=
      fun j ↦ by
        have hc : 2 * (j.choose 2 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
          rw [Nat.choose_two_right]
          have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
          zify at h2
          rcases j with _ | j'
          · simp
          · simp at h2 ⊢; linarith
        have hexp1 : ((-(r - (j : ℤ)) * (-(r - (j : ℤ)) - 1) / 2).toNat : ℤ) =
            r * (r + 1) / 2 + (j.choose 2 : ℤ) + (-r) * (j : ℤ) := by
          rw [Int.toNat_of_nonneg (tri_int_nonneg (-(r - (j : ℤ))))]
          obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (-(r - (j : ℤ)))).two_dvd
          obtain ⟨b, hb⟩ := (Int.even_mul_succ_self r).two_dvd
          have ha' : -(r - (j : ℤ)) * (-(r - (j : ℤ)) - 1) / 2 = a := by
            rw [show -(r - (j : ℤ)) * (-(r - (j : ℤ)) - 1) = 2 * a by linarith,
              Int.mul_ediv_cancel_left _ (by norm_num)]
          have hb' : r * (r + 1) / 2 = b := by
            rw [show r * (r + 1) = 2 * b by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
          rw [ha', hb']; nlinarith
        have hexp2 : ((-(r - (j : ℤ)) * (-(r - (j : ℤ)) + 1) / 2).toNat : ℤ) =
            r * (r - 1) / 2 + (j.choose 2 : ℤ) + (1 - r) * (j : ℤ) := by
          rw [Int.toNat_of_nonneg (tri_succ_int_nonneg (-(r - (j : ℤ))))]
          obtain ⟨a, ha⟩ := (Int.even_mul_succ_self (-(r - (j : ℤ)))).two_dvd
          obtain ⟨b, hb⟩ := (Int.even_mul_pred_self r).two_dvd
          have ha' : -(r - (j : ℤ)) * (-(r - (j : ℤ)) + 1) / 2 = a := by
            rw [show -(r - (j : ℤ)) * (-(r - (j : ℤ)) + 1) = 2 * a by linarith,
              Int.mul_ediv_cancel_left _ (by norm_num)]
          have hb' : r * (r - 1) / 2 = b := by
            rw [show r * (r - 1) = 2 * b by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
          rw [ha', hb']; nlinarith
        have hp1 : q ^ (-(r - (j : ℤ)) * (-(r - (j : ℤ)) - 1) / 2).toNat =
            q ^ (r * (r + 1) / 2) * q ^ (j.choose 2) * (q ^ (-r)) ^ j := by
          rw [← zpow_natCast q, hexp1, zpow_add₀ hq, zpow_add₀ hq,
            zpow_natCast, ← zpow_natCast (q ^ (-r)) j, ← zpow_mul]
        have hp2 : q ^ (-(r - (j : ℤ)) * (-(r - (j : ℤ)) + 1) / 2).toNat =
            q ^ (r * (r - 1) / 2) * q ^ (j.choose 2) * (q ^ (1 - r)) ^ j := by
          rw [← zpow_natCast q, hexp2, zpow_add₀ hq, zpow_add₀ hq,
            zpow_natCast, ← zpow_natCast (q ^ (1 - r)) j, ← zpow_mul]
        have hsign : (-1 : ℝ) ^ (r - (j : ℤ)) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ j := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
            ← inv_pow, inv_neg, inv_one]
        rw [hp1, hp2, hsign]; ring
    simp_rw [hsplit1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← QCalculus.qPochhammer_eq_sum_qBinom, ← QCalculus.qPochhammer_eq_sum_qBinom]
    have hm_lt : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rcases eq_or_lt_of_le hmn with hnm | hlt
    · subst hnm
      have hr_eq : r = (m : ℤ) - (l : ℤ) := by dsimp [r]; omega
      rw [hr_eq]
      cases m with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hm_lt; simp
      | succ n' =>
        rcases eq_or_lt_of_le (Nat.zero_le l) with hl0 | hlpos
        · obtain rfl := hl0.symm
          have h0ne : (0 : ℕ) ≠ n' + 1 := (Nat.succ_ne_zero n').symm
          simp only [Nat.cast_zero, sub_zero, true_and, h0ne, ↓reduceIte, add_zero]
          have hvan1 : TauCeti.qPochhammer (q ^ (1 - ((n' + 1 : ℕ) : ℤ))) q (n' + 1) = 0 := by
            rw [show (1 - ((n' + 1 : ℕ) : ℤ)) = -((n' : ℕ) : ℤ) by push_cast; ring]
            exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (Nat.lt_succ_self n')
          rw [hvan1, mul_zero, zero_add]
          have hrev := QCalculus.qPochhammer_inv_pow_mul hq (n := n' + 1) (k := n' + 1) le_rfl
          simp only [Nat.sub_self, TauCeti.qPochhammer_zero, mul_one] at hrev
          rw [zpow_neg, zpow_natCast, zpow_natCast]
          have hexp_sum : ((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2 +
              ((n' + 1).choose 2 : ℤ) = (((n' + 1) * (n' + 1) : ℕ) : ℤ) := by
            have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (n' + 1)).two_dvd
            have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (n' + 1)).two_dvd
            rw [Nat.choose_two_right]
            rw [Nat.add_sub_cancel] at h2 ⊢
            have hnat : (n' + 1) * (n' + 1 + 1) / 2 + (n' + 1) * n' / 2 = (n' + 1) * (n' + 1) := by
              nlinarith
            have hd1 : (((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2) =
                (((n' + 1) * (n' + 1 + 1) / 2 : ℕ) : ℤ) := by push_cast; norm_cast
            rw [hd1]
            exact_mod_cast hnat
          have hpow_eq : q ^ ((((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2)) *
              q ^ ((n' + 1).choose 2) = q ^ ((n' + 1) * (n' + 1)) := by
            rw [← zpow_natCast q ((n' + 1).choose 2), ← zpow_add₀ hq, hexp_sum, zpow_natCast]
          apply mul_right_cancel₀ (pow_ne_zero ((n' + 1) * (n' + 1)) hq)
          calc
            (-1 : ℝ) ^ ((n' + 1 : ℕ) : ℤ) *
                  q ^ (((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2) *
                  TauCeti.qPochhammer ((q ^ (n' + 1))⁻¹) q (n' + 1) *
                  q ^ ((n' + 1) * (n' + 1))
                = (-1 : ℝ) ^ ((n' + 1 : ℕ) : ℤ) *
                    q ^ (((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2) *
                    (TauCeti.qPochhammer ((q ^ (n' + 1))⁻¹) q (n' + 1) *
                      q ^ ((n' + 1) * (n' + 1))) := by ring
            _ = (-1 : ℝ) ^ ((n' + 1 : ℕ) : ℤ) *
                    q ^ (((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2) *
                    ((-1 : ℝ) ^ (n' + 1) * q ^ ((n' + 1).choose 2) *
                      TauCeti.qPochhammer q q (n' + 1)) := by rw [hrev]
            _ = ((-1 : ℝ) ^ (n' + 1) * (-1 : ℝ) ^ (n' + 1)) *
                    (q ^ (((n' + 1 : ℕ) : ℤ) * (((n' + 1 : ℕ) : ℤ) + 1) / 2) *
                      q ^ ((n' + 1).choose 2)) *
                    TauCeti.qPochhammer q q (n' + 1) := by rw [zpow_natCast]; ring
            _ = TauCeti.qPochhammer q q (n' + 1) * q ^ ((n' + 1) * (n' + 1)) := by
                  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hpow_eq]; ring
        · rcases eq_or_lt_of_le hm_lt with rfl | hl_lt
          · simp only [sub_self, neg_zero, zero_mul, Int.zero_ediv, zpow_zero, one_mul,
              mul_one, Nat.succ_ne_zero, ↓reduceIte, and_true, true_and, zero_add]
            rw [TauCeti.qPochhammer_one_left q n', add_zero, sub_zero, zpow_one]
          · have hl_le : l ≤ n' := by omega
            have hvan1 : TauCeti.qPochhammer (q ^ (1 - (((n' + 1 : ℕ) : ℤ) - (l : ℤ))))
                q (n' + 1) = 0 := by
              rw [show 1 - (((n' + 1 : ℕ) : ℤ) - (l : ℤ)) = -((n' - l : ℕ) : ℤ) by
                rw [Nat.cast_sub hl_le]; push_cast; ring]
              exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (by omega)
            have hvan2 : TauCeti.qPochhammer (q ^ (-(((n' + 1 : ℕ) : ℤ) - (l : ℤ))))
                q (n' + 1) = 0 := by
              rw [show -(((n' + 1 : ℕ) : ℤ) - (l : ℤ)) = -((n' + 1 - l : ℕ) : ℤ) by omega]
              exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (by omega)
            rw [hvan1, hvan2]
            simp [hlpos.ne', hl_lt.ne]
    · have hne : n ≠ m := hlt.ne'
      have hvan1 : TauCeti.qPochhammer (q ^ (1 - r)) q n = 0 := by
        have hr1 : 1 - r = -((d - l - 1 : ℕ) : ℤ) := by dsimp [r]; omega
        rw [hr1]
        exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (by omega)
      have hvan2 : TauCeti.qPochhammer (q ^ (-r)) q n = 0 := by
        have hr2 : -r = -((d - l : ℕ) : ℤ) := by dsimp [r]; omega
        rw [hr2]
        exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (by omega)
      rw [hvan1, hvan2]
      simp [hne]
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [hinner l hl]]
  rcases eq_or_ne n m with rfl | hne
  · simp only [↓reduceIte, true_and]
    cases n with
    | zero => simp; norm_num
    | succ n' =>
      simp only [mul_add, Finset.sum_add_distrib]
      have hs0 : (∑ l ∈ Finset.range (n' + 2), QAnalogue.qBinom q (n' + 1) l *
          if l = 0 then TauCeti.qPochhammer q q (n' + 1) else 0) =
          TauCeti.qPochhammer q q (n' + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hl0; simp [hl0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
      have hsn : (∑ l ∈ Finset.range (n' + 2), QAnalogue.qBinom q (n' + 1) l *
          if l = n' + 1 then TauCeti.qPochhammer q q (n' + 1) else 0) =
          TauCeti.qPochhammer q q (n' + 1) := by
        rw [Finset.sum_eq_single (n' + 1)]
        · simp
        · intro l _ hln; simp [hln]
        · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn'
      rw [hs0, hsn, two_mul]
  · simp [hne]

/-- Finite $q$-binomial double-sum orthogonality identity over `ℝ` (valid for ALL `q : ℝ`,
including `q = 0` by continuity). -/
theorem continuousQHermite_qBinom_orthog_sum (q : ℝ) {n m d : ℕ}
    (hmn : m ≤ n) (hd : n + m = 2 * d) :
    ∑ l ∈ Finset.range (m + 1), QAnalogue.qBinom q m l *
      ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j *
        ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
          (q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
           q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat)) =
      if n = m then 2 * TauCeti.qPochhammer q q n else 0 := by
  by_cases hq : q = 0
  · subst hq
    let L : ℝ → ℝ := fun t ↦
      ∑ l ∈ Finset.range (m + 1), QAnalogue.qBinom t m l *
        ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom t n j *
          ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
            (t ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
                (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
             t ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
                (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat))
    let R_fun : ℝ → ℝ := fun t ↦ if n = m then 2 * TauCeti.qPochhammer t t n else 0
    have hL_cont : Continuous L := by
      refine continuous_finsetSum _ fun l _ ↦ (continuous_qBinom_real m l).mul ?_
      refine continuous_finsetSum _ fun j _ ↦ (continuous_qBinom_real n j).mul ?_
      exact continuous_const.mul ((continuous_pow _).add (continuous_pow _))
    have hR_cont : Continuous R_fun := by
      rcases eq_or_ne n m with rfl | hnm
      · simp only [R_fun, ↓reduceIte]
        have hqp : Continuous fun t : ℝ ↦ TauCeti.qPochhammer t t n := by
          simp_rw [TauCeti.qPochhammer_def]
          exact continuous_finsetProd _ fun k _ ↦
            continuous_const.sub (continuous_id.mul (continuous_pow k))
        exact continuous_const.mul hqp
      · simp only [R_fun, hnm, ↓reduceIte]; exact continuous_const
    have hseq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heq_seq : ∀ k : ℕ, L (((k : ℝ) + 1)⁻¹) = R_fun (((k : ℝ) + 1)⁻¹) := fun k ↦
      continuousQHermite_qBinom_orthog_sum_ne_zero (inv_ne_zero (by positivity)) hmn hd
    exact tendsto_nhds_unique (hL_cont.tendsto 0 |>.comp hseq)
      ((hR_cont.tendsto 0 |>.comp hseq).congr fun k ↦ (heq_seq k).symm)
  · exact continuousQHermite_qBinom_orthog_sum_ne_zero hq hmn hd

private lemma summable_sq_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have h2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (r := r) 2 hnorm
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * r ^ n :=
    (summable_pow_mul_geometric_of_norm_lt_one (r := r) 1 hnorm).congr fun n ↦ by simp
  have h0 : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hsplit : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n) =
      fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n + 2 * ((n : ℝ) * r ^ n) + r ^ n := by ext n; ring
  rw [hsplit]
  exact (h2.add (h1.mul_left 2)).add h0

/-- Absolute summability of the complex continuous $q$-Hermite Poisson kernel series for `|q| < 1`
and `‖r‖ < 1`. -/
theorem summable_continuousQHermite_poisson_series {q : ℝ} (hq : |q| < 1) {r : ℂ} (hr : ‖r‖ < 1)
    (θ φ : ℝ) :
    Summable fun n : ℕ ↦
      Complex.ofReal ((continuousQHermite q n).eval (Real.cos θ)) *
        Complex.ofReal ((continuousQHermite q n).eval (Real.cos φ)) * r ^ n /
        Complex.ofReal (TauCeti.qPochhammer q q n) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_eval_continuousQHermite hq
  obtain ⟨m_lo, hm_pos, hlo⟩ := exists_pos_le_qPochhammer_self hq
  have hdom := (summable_sq_succ_mul_pow (norm_nonneg r) hr).mul_left (C ^ 2 / m_lo)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (qPochhammer_self_pos_of_abs_lt_one hq n).le]
  have hn1 := hC n θ
  have hn2 := hC n φ
  calc
    |(continuousQHermite q n).eval (Real.cos θ)| *
        |(continuousQHermite q n).eval (Real.cos φ)| * ‖r‖ ^ n / TauCeti.qPochhammer q q n
      ≤ (C * ((n : ℝ) + 1)) * (C * ((n : ℝ) + 1)) * ‖r‖ ^ n / m_lo := by
          refine div_le_div₀ (by positivity) ?_ hm_pos (hlo n)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hn1 hn2 (abs_nonneg _) (by positivity)) (pow_nonneg (norm_nonneg r) n)
    _ = (C ^ 2 / m_lo) * (((n : ℝ) + 1) ^ 2 * ‖r‖ ^ n) := by ring

/-- One-step `q`-difference functional equation satisfied by the continuous $q$-Hermite Poisson
kernel power series for `|q| < 1` and `‖r‖ < 1`. -/
theorem continuousQHermite_poisson_series_step {q : ℝ} (hq : |q| < 1) {r : ℂ} (hr : ‖r‖ < 1)
    (θ φ : ℝ) :
    let x := Real.cos θ
    let y := Real.cos φ
    let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ,
      Complex.ofReal ((continuousQHermite q n).eval x) *
        Complex.ofReal ((continuousQHermite q n).eval y) * w ^ n /
        Complex.ofReal (TauCeti.qPochhammer q q n)
    (1 - (1 + (q : ℂ)) * r ^ 2 + (q : ℂ) * r ^ 4) * S ((q : ℂ) * r) =
      (1 - 4 * (x : ℂ) * (y : ℂ) * r + (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 -
        4 * (x : ℂ) * (y : ℂ) * r ^ 3 + r ^ 4) * S r := by
  intro x y S
  have hqr : ‖(q : ℂ) * r‖ < 1 := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_right (abs_nonneg q) hr.le).trans_lt hq
  let a : ℕ → ℂ := fun n ↦
    Complex.ofReal ((continuousQHermite q n).eval x) *
      Complex.ofReal ((continuousQHermite q n).eval y) /
      Complex.ofReal (TauCeti.qPochhammer q q n)
  have ha_sum : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n : ℕ ↦ a n * w ^ n := fun w hw ↦
    (summable_continuousQHermite_poisson_series hq hw θ φ).congr fun n ↦ by dsimp only [a]; ring
  have hS_eq : ∀ w : ℂ, S w = ∑' n : ℕ, a n * w ^ n := fun w ↦
    tsum_congr fun n ↦ by dsimp only [S, a]; ring
  have hs_r := ha_sum r hr
  have hs_qr := ha_sum ((q : ℂ) * r) hqr
  have hdn : ∀ k : ℕ, Complex.ofReal (TauCeti.qPochhammer q q k) ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr (qPochhammer_self_pos_of_abs_lt_one hq k).ne'
  have hqp : ∀ k : ℕ, Complex.ofReal (TauCeti.qPochhammer q q (k + 1)) =
      Complex.ofReal (TauCeti.qPochhammer q q k) * (1 - (q : ℂ) ^ (k + 1)) := fun k ↦ by
    have hh := TauCeti.qPochhammer_succ q q k
    rw [← pow_succ'] at hh; exact_mod_cast hh
  have h1n : ∀ k : ℕ, 1 - (q : ℂ) ^ (k + 1) ≠ 0 := fun k ↦ by
    have hh := (qPochhammer_self_pos_of_abs_lt_one hq (k + 1)).ne'
    rw [TauCeti.qPochhammer_succ, ← pow_succ'] at hh
    exact_mod_cast right_ne_zero_of_mul hh
  have h_rec_a : ∀ n : ℕ,
      (1 - (q : ℂ) ^ (n + 4)) * a (n + 4) - 4 * (x : ℂ) * (y : ℂ) * a (n + 3) +
        (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2 + (1 + (q : ℂ)) * (q : ℂ) ^ (n + 2)) *
          a (n + 2) -
        4 * (x : ℂ) * (y : ℂ) * a (n + 1) + (1 - (q : ℂ) ^ (n + 1)) * a n = 0 := fun n ↦ by
    have hid := continuousQHermite_five_term_poisson_identity (q : ℂ) (x : ℂ) (y : ℂ) n
    dsimp only [a]
    rw [hqp (n + 3), hqp (n + 2), hqp (n + 1), hqp n]
    field_simp [hdn n, h1n n, h1n (n + 1), h1n (n + 2), h1n (n + 3)]
    dsimp only at hid
    simp_rw [eval_continuousQHermite_ofReal]
    linear_combination hid
  obtain ⟨hl1, hl2, hl3⟩ := continuousQHermite_poisson_low_deg (q : ℂ) (x : ℂ) (y : ℂ)
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : (1 - (q : ℂ)) * a 1 = 4 * (x : ℂ) * (y : ℂ) * a 0 := by
    rw [ha0, mul_one]
    dsimp only [a]; rw [hqp 0, TauCeti.qPochhammer_zero, Complex.ofReal_one, one_mul, pow_one]
    field_simp [show 1 - (q : ℂ) ≠ 0 by simpa using h1n 0]
    simp_rw [eval_continuousQHermite_ofReal]; exact hl1
  have ha2 : (1 - (q : ℂ) ^ 2) * a 2 - 4 * (x : ℂ) * (y : ℂ) * a 1 +
      (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2 + (1 + (q : ℂ))) * a 0 = 0 := by
    dsimp only [a]
    rw [hqp 1, hqp 0, TauCeti.qPochhammer_zero, Complex.ofReal_one, one_mul, pow_one]
    field_simp [show 1 - (q : ℂ) ≠ 0 by simpa using h1n 0, h1n 1]
    simp_rw [eval_continuousQHermite_ofReal]; linear_combination hl2
  have ha3 : (1 - (q : ℂ) ^ 3) * a 3 - 4 * (x : ℂ) * (y : ℂ) * a 2 +
      (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2 + (1 + (q : ℂ)) * (q : ℂ)) * a 1 -
      4 * (x : ℂ) * (y : ℂ) * a 0 = 0 := by
    dsimp only [a]
    rw [hqp 2, hqp 1, hqp 0, TauCeti.qPochhammer_zero, Complex.ofReal_one, one_mul, pow_one]
    field_simp [show 1 - (q : ℂ) ≠ 0 by simpa using h1n 0, h1n 1, h1n 2]
    simp_rw [eval_continuousQHermite_ofReal]; linear_combination hl3
  rw [hS_eq ((q : ℂ) * r), hS_eq r]
  have hshift : ∀ (w : ℂ), (Summable fun n : ℕ ↦ a n * w ^ n) → ∀ (k : ℕ),
      ∑' n : ℕ, a n * w ^ n = (∑ i ∈ Finset.range k, a i * w ^ i) +
        ∑' n : ℕ, a (n + k) * w ^ (n + k) := fun w hw k ↦ (hw.sum_add_tsum_nat_add k).symm
  have ht_qr4 : Summable fun n : ℕ ↦ a (n + 4) * ((q : ℂ) * r) ^ (n + 4) :=
    (summable_nat_add_iff 4).mpr hs_qr
  have ht_qr2 : Summable fun n : ℕ ↦
      (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) :=
    ((summable_nat_add_iff 2).mpr hs_qr).mul_left _
  have ht_qr0 : Summable fun n : ℕ ↦ (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n) :=
    hs_qr.mul_left _
  have ht_r4 : Summable fun n : ℕ ↦ a (n + 4) * r ^ (n + 4) :=
    (summable_nat_add_iff 4).mpr hs_r
  have ht_r3 : Summable fun n : ℕ ↦ (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) :=
    ((summable_nat_add_iff 3).mpr hs_r).mul_left _
  have ht_r2 : Summable fun n : ℕ ↦
      (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) :=
    ((summable_nat_add_iff 2).mpr hs_r).mul_left _
  have ht_r1 : Summable fun n : ℕ ↦ (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr hs_r).mul_left _
  have ht_r0 : Summable fun n : ℕ ↦ r ^ 4 * (a n * r ^ n) := hs_r.mul_left _
  have hdiff_tail :
      (∑' n : ℕ, (a (n + 4) * ((q : ℂ) * r) ^ (n + 4) -
          (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) +
          (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n))) -
        (∑' n : ℕ, (a (n + 4) * r ^ (n + 4) -
          (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) +
          (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) -
          (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) +
          r ^ 4 * (a n * r ^ n))) = 0 := by
    rw [← ((ht_qr4.sub ht_qr2).add ht_qr0).tsum_sub
      ((((ht_r4.sub ht_r3).add ht_r2).sub ht_r1).add ht_r0)]
    have hzero : ∀ n : ℕ,
        (a (n + 4) * ((q : ℂ) * r) ^ (n + 4) -
            (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) +
            (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n)) -
          (a (n + 4) * r ^ (n + 4) -
            (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) +
            (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) -
            (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) +
            r ^ 4 * (a n * r ^ n)) = 0 := fun n ↦ by
      have hrew : (a (n + 4) * ((q : ℂ) * r) ^ (n + 4) -
            (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) +
            (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n)) -
          (a (n + 4) * r ^ (n + 4) -
            (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) +
            (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) -
            (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) +
            r ^ 4 * (a n * r ^ n)) =
          -(r ^ (n + 4)) * ((1 - (q : ℂ) ^ (n + 4)) * a (n + 4) -
            4 * (x : ℂ) * (y : ℂ) * a (n + 3) +
            (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2 + (1 + (q : ℂ)) * (q : ℂ) ^ (n + 2)) *
              a (n + 2) -
            4 * (x : ℂ) * (y : ℂ) * a (n + 1) + (1 - (q : ℂ) ^ (n + 1)) * a n) := by
        rw [mul_pow, mul_pow, mul_pow, pow_succ r (n + 3), pow_succ r (n + 2), pow_succ r (n + 1),
          pow_succ r n, pow_succ (q : ℂ) (n + 3), pow_succ (q : ℂ) (n + 2),
          pow_succ (q : ℂ) (n + 1), pow_succ (q : ℂ) n]
        ring
      rw [hrew, h_rec_a n, mul_zero]
    simp_rw [hzero, tsum_zero]
  have hLHS : (1 - (1 + (q : ℂ)) * r ^ 2 + (q : ℂ) * r ^ 4) * ∑' n : ℕ, a n * ((q : ℂ) * r) ^ n =
      (a 0 + a 1 * ((q : ℂ) * r) + a 2 * ((q : ℂ) * r) ^ 2 + a 3 * ((q : ℂ) * r) ^ 3 -
        (1 + (q : ℂ)) * r ^ 2 * (a 0 + a 1 * ((q : ℂ) * r))) +
      ∑' n : ℕ, (a (n + 4) * ((q : ℂ) * r) ^ (n + 4) -
        (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) +
        (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n)) := by
    have e0 : (1 : ℂ) * ∑' n : ℕ, a n * ((q : ℂ) * r) ^ n =
        (a 0 + a 1 * ((q : ℂ) * r) + a 2 * ((q : ℂ) * r) ^ 2 + a 3 * ((q : ℂ) * r) ^ 3) +
          ∑' n : ℕ, a (n + 4) * ((q : ℂ) * r) ^ (n + 4) := by
      rw [one_mul, hshift _ hs_qr 4]; simp [Finset.sum_range_succ, add_assoc]
    have e2 : ((1 + (q : ℂ)) * r ^ 2) * ∑' n : ℕ, a n * ((q : ℂ) * r) ^ n =
        (1 + (q : ℂ)) * r ^ 2 * (a 0 + a 1 * ((q : ℂ) * r)) +
          ∑' n : ℕ, (1 + (q : ℂ)) * r ^ 2 * (a (n + 2) * ((q : ℂ) * r) ^ (n + 2)) := by
      rw [hshift _ hs_qr 2, mul_add, tsum_mul_left]; simp [Finset.sum_range_succ]
    have e4 : ((q : ℂ) * r ^ 4) * ∑' n : ℕ, a n * ((q : ℂ) * r) ^ n =
        ∑' n : ℕ, (q : ℂ) * r ^ 4 * (a n * ((q : ℂ) * r) ^ n) := by rw [tsum_mul_left]
    rw [add_mul, sub_mul, e0, e2, e4]
    linear_combination (ht_qr4.tsum_sub ht_qr2).symm + ((ht_qr4.sub ht_qr2).tsum_add ht_qr0).symm
  have hRHS : (1 - 4 * (x : ℂ) * (y : ℂ) * r + (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 -
        4 * (x : ℂ) * (y : ℂ) * r ^ 3 + r ^ 4) * ∑' n : ℕ, a n * r ^ n =
      (a 0 + a 1 * r + a 2 * r ^ 2 + a 3 * r ^ 3 -
        4 * (x : ℂ) * (y : ℂ) * r * (a 0 + a 1 * r + a 2 * r ^ 2) +
        (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a 0 + a 1 * r) -
        4 * (x : ℂ) * (y : ℂ) * r ^ 3 * a 0) +
      ∑' n : ℕ, (a (n + 4) * r ^ (n + 4) -
        (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) +
        (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) -
        (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) +
        r ^ 4 * (a n * r ^ n)) := by
    have e0 : (1 : ℂ) * ∑' n : ℕ, a n * r ^ n =
        (a 0 + a 1 * r + a 2 * r ^ 2 + a 3 * r ^ 3) + ∑' n : ℕ, a (n + 4) * r ^ (n + 4) := by
      rw [one_mul, hshift _ hs_r 4]; simp [Finset.sum_range_succ, add_assoc]
    have e1 : (4 * (x : ℂ) * (y : ℂ) * r) * ∑' n : ℕ, a n * r ^ n =
        (4 * (x : ℂ) * (y : ℂ) * r) * (a 0 + a 1 * r + a 2 * r ^ 2) +
          ∑' n : ℕ, (4 * (x : ℂ) * (y : ℂ) * r) * (a (n + 3) * r ^ (n + 3)) := by
      rw [hshift _ hs_r 3, mul_add, tsum_mul_left]; simp [Finset.sum_range_succ, add_assoc]
    have e2 : (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * ∑' n : ℕ, a n * r ^ n =
        (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a 0 + a 1 * r) +
          ∑' n : ℕ,
            (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a (n + 2) * r ^ (n + 2)) := by
      rw [hshift _ hs_r 2, mul_add, tsum_mul_left]; simp [Finset.sum_range_succ]
    have e3 : (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * ∑' n : ℕ, a n * r ^ n =
        (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * a 0 +
          ∑' n : ℕ, (4 * (x : ℂ) * (y : ℂ) * r ^ 3) * (a (n + 1) * r ^ (n + 1)) := by
      rw [hshift _ hs_r 1, mul_add, tsum_mul_left]; simp
    have e4 : r ^ 4 * ∑' n : ℕ, a n * r ^ n = ∑' n : ℕ, r ^ 4 * (a n * r ^ n) := by
      rw [tsum_mul_left]
    rw [add_mul, sub_mul, add_mul, sub_mul, e0, e1, e2, e3, e4]
    linear_combination (ht_r4.tsum_sub ht_r3).symm + ((ht_r4.sub ht_r3).tsum_add ht_r2).symm +
      (((ht_r4.sub ht_r3).add ht_r2).tsum_sub ht_r1).symm +
      ((((ht_r4.sub ht_r3).add ht_r2).sub ht_r1).tsum_add ht_r0).symm
  have hhead :
      (a 0 + a 1 * ((q : ℂ) * r) + a 2 * ((q : ℂ) * r) ^ 2 + a 3 * ((q : ℂ) * r) ^ 3 -
          (1 + (q : ℂ)) * r ^ 2 * (a 0 + a 1 * ((q : ℂ) * r))) -
        (a 0 + a 1 * r + a 2 * r ^ 2 + a 3 * r ^ 3 -
          4 * (x : ℂ) * (y : ℂ) * r * (a 0 + a 1 * r + a 2 * r ^ 2) +
          (4 * (x : ℂ) ^ 2 + 4 * (y : ℂ) ^ 2 - 2) * r ^ 2 * (a 0 + a 1 * r) -
          4 * (x : ℂ) * (y : ℂ) * r ^ 3 * a 0) = 0 := by
    linear_combination -r * ha1 - r ^ 2 * ha2 - r ^ 3 * ha3
  rw [hLHS, hRHS]
  linear_combination hhead + hdiff_tail

/-- Limit of the continuous $q$-Hermite Poisson kernel power series at `0`: `S w → 1` as `w → 0`. -/
theorem tendsto_continuousQHermite_poisson_series_zero {q : ℝ} (hq : |q| < 1) (θ φ : ℝ) :
    let x := Real.cos θ
    let y := Real.cos φ
    let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ,
      Complex.ofReal ((continuousQHermite q n).eval x) *
        Complex.ofReal ((continuousQHermite q n).eval y) * w ^ n /
        Complex.ofReal (TauCeti.qPochhammer q q n)
    Filter.Tendsto S (nhds 0) (nhds 1) := by
  intro x y S
  let R₀ : ℝ := 1 / 2
  have hR0 : 0 < R₀ := by norm_num
  have hR0_lt : R₀ < 1 := by norm_num
  have hR0_c : ‖(R₀ : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hR0] using hR0_lt
  have hs_tail : Summable fun m : ℕ ↦
      ‖Complex.ofReal ((continuousQHermite q (m + 1)).eval x) *
          Complex.ofReal ((continuousQHermite q (m + 1)).eval y) *
          (R₀ : ℂ) ^ m / Complex.ofReal (TauCeti.qPochhammer q q (m + 1))‖ := by
    have hs1 := ((summable_nat_add_iff 1).mpr
      (summable_continuousQHermite_poisson_series hq hR0_c θ φ).norm).div_const R₀
    refine hs1.congr fun m ↦ ?_
    rw [pow_succ (R₀ : ℂ) m]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    field_simp [hR0.ne']
    dsimp only [x, y]
  let M_tail : ℝ := ∑' m : ℕ,
    ‖Complex.ofReal ((continuousQHermite q (m + 1)).eval x) *
        Complex.ofReal ((continuousQHermite q (m + 1)).eval y) *
        (R₀ : ℂ) ^ m / Complex.ofReal (TauCeti.qPochhammer q q (m + 1))‖
  have : 0 ≤ M_tail := tsum_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards
    [Metric.ball_mem_nhds (0 : ℂ) (lt_min hR0 (by positivity : 0 < ε / (M_tail + 1)))]
    with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_lt : ‖w‖ < R₀ := hw.trans_le (min_le_left _ _)
  have hSw := summable_continuousQHermite_poisson_series hq (hw_lt.trans hR0_lt) θ φ
  have hS_split : S w - 1 = ∑' m : ℕ,
      Complex.ofReal ((continuousQHermite q (m + 1)).eval x) *
        Complex.ofReal ((continuousQHermite q (m + 1)).eval y) *
        w ^ (m + 1) / Complex.ofReal (TauCeti.qPochhammer q q (m + 1)) := by
    dsimp only [S]
    rw [hSw.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, continuousQHermite_zero, eval_one, Complex.ofReal_one,
      TauCeti.qPochhammer_zero, div_one]
    ring
  have hsum_w := (summable_nat_add_iff 1).mpr hSw
  have hbound_w : ‖S w - 1‖ ≤ ‖w‖ * M_tail := by
    rw [hS_split]
    refine (norm_tsum_le_tsum_norm hsum_w.norm).trans ?_
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_w.norm (hs_tail.mul_left ‖w‖)
    rw [pow_succ w m, show Complex.ofReal ((continuousQHermite q (m + 1)).eval x) *
          Complex.ofReal ((continuousQHermite q (m + 1)).eval y) * (w ^ m * w) /
          Complex.ofReal (TauCeti.qPochhammer q q (m + 1)) =
        w * (Complex.ofReal ((continuousQHermite q (m + 1)).eval x) *
          Complex.ofReal ((continuousQHermite q (m + 1)).eval y) * w ^ m /
          Complex.ofReal (TauCeti.qPochhammer q q (m + 1))) by ring, norm_mul]
    gcongr
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    gcongr
  rw [Complex.dist_eq]
  have hwε : ‖w‖ * (M_tail + 1) < ε := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < M_tail + 1)).mp (hw.trans_le (min_le_right _ _))
    linarith
  nlinarith [norm_nonneg w]

end TrigonometricAndBounds

end PaperLib.ProbabilityTheory
