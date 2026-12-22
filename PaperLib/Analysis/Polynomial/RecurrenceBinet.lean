module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Algebraic Theory, Binet Formula, and Non-Degeneracy for Polynomial Recurrences

For an order-$k$ linear polynomial recurrence sequence $P_n \in R[X]$ defined by
$P_n = \sum_{j=0}^{k-1} f_j P_{n-1-j}$ for $n \ge k$ with initial polynomials
$P_0, \dots, P_{k-1} \in R[X]$, this module formalizes:

* `Polynomial.linearRecurrenceSeq`, `Polynomial.linearRecurrenceCharPoly`,
  `Polynomial.linearRecurrenceDominantCoeff`: canonical order-$k$ polynomial recurrence sequence,
  characteristic polynomial $\lambda^k - \sum_{j=0}^{k-1} f_j(z) \lambda^{k-1-j}$, and dominant
  Binet coefficient $\left(\sum_{m=0}^{k-1} q_m P_m(x)\right) / Q(\mu)$.
* `Polynomial.linearRecurrenceSeq_eval_eq_sum_of_isRoot`,
  `Polynomial.existsUnique_binetCoeff_linearRecurrenceSeq`,
  `Polynomial.linearRecurrenceDominantCoeff_eq_binetCoeff`: Binet expansion, unique Vandermonde
  determination of Binet coefficients for distinct roots, and equivalence with
  `Polynomial.linearRecurrenceDominantCoeff`.
* `Polynomial.cofinite_separable_linearRecurrenceCharPoly`,
  `Polynomial.last_coeff_ne_zero_of_minimal`,
  `Polynomial.not_infinite_binetCoeff_zero_of_minimal`,
  `Polynomial.not_infinite_common_root_mul_of_nondeg`: discriminant/resultant generic separability,
  Hankel-matrix minimality obstructions for vanishing Binet coefficients, and resultant obstruction
  for unimodularly proportional characteristic roots.

## References

* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Set

namespace Polynomial

/-! ### Order-$k$ Polynomial Recurrences, Characteristic Polynomial, and Binet Formula -/

/-- General order-$k$ linear polynomial recurrence $\{P_n\}_{n \ge 0}$ in $R[X]$ with coefficient
polynomials $f_0, \dots, f_{k-1} \in R[X]$ and initial polynomials $P_0, \dots, P_{k-1} \in R[X]$,
defined by $P_n = \mathrm{init}(n)$ for $n < k$ and
$P_n = \sum_{j=0}^{k-1} f_j P_{n - 1 - j}$ for $n \ge k$. -/
noncomputable def linearRecurrenceSeq {R : Type*} [CommRing R] {k : ℕ}
    (f init : Fin k → R[X]) (n : ℕ) : R[X] :=
  if hn : n < k then init ⟨n, hn⟩
  else ∑ j : Fin k, f j * linearRecurrenceSeq f init (n - 1 - (j : ℕ))
termination_by n
decreasing_by have := j.isLt; omega

/-- Branch unfolding lemma for `Polynomial.linearRecurrenceSeq`. -/
theorem linearRecurrenceSeq_eq_ite {R : Type*} [CommRing R] {k : ℕ}
    (f init : Fin k → R[X]) (n : ℕ) :
    linearRecurrenceSeq f init n =
      if hn : n < k then init ⟨n, hn⟩
      else ∑ j : Fin k, f j * linearRecurrenceSeq f init (n - 1 - (j : ℕ)) := by
  conv_lhs => rw [linearRecurrenceSeq]

/-- For $n < k$, `linearRecurrenceSeq f init n` coincides with `init ⟨n, hn⟩`. -/
@[simp] theorem linearRecurrenceSeq_of_lt {R : Type*} [CommRing R] {k n : ℕ}
    (f init : Fin k → R[X]) (hn : n < k) :
    linearRecurrenceSeq f init n = init ⟨n, hn⟩ := by
  rw [linearRecurrenceSeq_eq_ite]; simp [hn]

/-- Order-$k$ recurrence relation for `linearRecurrenceSeq`: for $n \ge k$,
$P_n = \sum_{j=0}^{k-1} f_j P_{n - 1 - j}$. -/
theorem linearRecurrenceSeq_of_le {R : Type*} [CommRing R] {k n : ℕ}
    (f init : Fin k → R[X]) (hn : k ≤ n) :
    linearRecurrenceSeq f init n =
      ∑ j : Fin k, f j * linearRecurrenceSeq f init (n - 1 - (j : ℕ)) := by
  rw [linearRecurrenceSeq_eq_ite]; simp [not_lt.mpr hn]

/-- The characteristic polynomial
$\lambda^k - \sum_{j=0}^{k-1} f_j(z) \lambda^{k-1-j} \in R[\lambda]$ of the order-$k$ polynomial
recurrence `linearRecurrenceSeq f init` evaluated at $z \in R$. -/
noncomputable def linearRecurrenceCharPoly {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R[X]) (z : R) : R[X] :=
  X ^ k - ∑ j : Fin k, C ((f j).eval z) * X ^ (k - 1 - (j : ℕ))

/-- Definitional unfolding of `Polynomial.linearRecurrenceCharPoly`. -/
theorem linearRecurrenceCharPoly_def {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R[X]) (z : R) :
    linearRecurrenceCharPoly f z =
      X ^ k - ∑ j : Fin k, C ((f j).eval z) * X ^ (k - 1 - (j : ℕ)) := by
  unfold linearRecurrenceCharPoly; rfl

private theorem natDegree_sum_charPoly_lt {R : Type*} [CommRing R] {k : ℕ}
    (c : Fin k → R) (hk : 1 ≤ k) :
    (∑ j : Fin k, C (c j) * X ^ (k - 1 - (j : ℕ))).natDegree < k := by
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hk, fun j _ ↦ ?_⟩
  have hj : (j : ℕ) < k := j.isLt
  exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)

/-- The characteristic polynomial `linearRecurrenceCharPoly f z` is always monic. -/
theorem monic_linearRecurrenceCharPoly {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R[X]) (z : R) :
    (linearRecurrenceCharPoly f z).Monic := by
  rw [linearRecurrenceCharPoly_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Finset.univ_eq_empty]
  · have hlt :
        (∑ j : Fin k, C ((f j).eval z) * X ^ (k - 1 - (j : ℕ))).degree < (k : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_sum_charPoly_lt
        (fun j ↦ (f j).eval z) (Nat.pos_of_ne_zero hk)))
    exact monic_X_pow_sub hlt

/-- The characteristic polynomial `linearRecurrenceCharPoly f z` has degree $k$ when $R$ is
nontrivial (and is $1$ of degree $0$ when $k = 0$). -/
theorem natDegree_linearRecurrenceCharPoly {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (f : Fin k → R[X]) (z : R) :
    (linearRecurrenceCharPoly f z).natDegree = k := by
  rw [linearRecurrenceCharPoly_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Finset.univ_eq_empty]
  · have hlt : (∑ j : Fin k, C ((f j).eval z) * X ^ (k - 1 - (j : ℕ))).natDegree <
        (X ^ k : R[X]).natDegree := by
      rw [natDegree_X_pow]
      exact natDegree_sum_charPoly_lt (fun j ↦ (f j).eval z) (Nat.pos_of_ne_zero hk)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Explicit coefficients of `linearRecurrenceCharPoly f z` for indices $m < k$. -/
theorem coeff_linearRecurrenceCharPoly_of_lt {R : Type*} [CommRing R] {k m : ℕ} (hm : m < k)
    (f : Fin k → R[X]) (z : R) :
    (linearRecurrenceCharPoly f z).coeff m = -(f ⟨k - 1 - m, by omega⟩).eval z := by
  rw [linearRecurrenceCharPoly_def, coeff_sub, coeff_X_pow,
    ite_eq_right_iff.mpr (False.elim ∘ hm.ne), zero_sub, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  congr 1
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k - 1 - m, by omega⟩]
  · split_ifs with heq
    · rfl
    · exfalso; dsimp only at heq; omega
  · intro j _ hj
    split_ifs with heq
    · exfalso; apply hj; ext
      have hj_lt : (j : ℕ) < k := j.isLt
      simp only at heq ⊢
      omega
    · rfl
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- In characteristic zero, for $1 \le k$, the derivative of `linearRecurrenceCharPoly f z` has
degree $k - 1$. -/
theorem natDegree_derivative_linearRecurrenceCharPoly {R : Type*} [CommRing R] [CharZero R]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k → R[X]) (z : R) :
    (linearRecurrenceCharPoly f z).derivative.natDegree = k - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_derivative]
    have hgt : (linearRecurrenceCharPoly f z).natDegree < n + 1 := by
      rw [natDegree_linearRecurrenceCharPoly]; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · have hcoeff : (linearRecurrenceCharPoly f z).coeff k = 1 := by
      have hlc := (monic_linearRecurrenceCharPoly f z).leadingCoeff
      rwa [leadingCoeff, natDegree_linearRecurrenceCharPoly] at hlc
    rw [coeff_derivative, Nat.sub_add_cancel hk, hcoeff, one_mul, ← Nat.cast_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    exact Nat.cast_ne_zero.mpr (by omega)

/-- The Binet coefficient of a simple root $\mu$ of `linearRecurrenceCharPoly f x`, defined via
the quotient polynomial $Q(\lambda) = \chi_f(x)(\lambda) / (\lambda - \mu)$ as
$\left(\sum_{m=0}^{k-1} q_m P_m(x)\right) / Q(\mu)$. Whenever all roots of $\chi_f(x)$ are
distinct, this equals the Vandermonde Binet coefficient $\alpha(\mu)$, and it extends analytically
even when subdominant roots coalesce. -/
noncomputable def linearRecurrenceDominantCoeff {K : Type*} [Field K] {k : ℕ}
    (f init : Fin k → K[X]) (x μ : K) : K :=
  let Q : K[X] := linearRecurrenceCharPoly f x /ₘ (X - C μ)
  (∑ m : Fin k, Q.coeff (m : ℕ) * (init m).eval x) / Q.eval μ

/-- Definitional unfolding of `Polynomial.linearRecurrenceDominantCoeff`. -/
theorem linearRecurrenceDominantCoeff_def {K : Type*} [Field K] {k : ℕ}
    (f init : Fin k → K[X]) (x μ : K) :
    linearRecurrenceDominantCoeff f init x μ =
      (∑ m : Fin k, (linearRecurrenceCharPoly f x /ₘ (X - C μ)).coeff (m : ℕ) *
        (init m).eval x) / (linearRecurrenceCharPoly f x /ₘ (X - C μ)).eval μ := by
  unfold linearRecurrenceDominantCoeff; rfl

/-- Polynomial-coefficient and derivative expression for `linearRecurrenceDominantCoeff`. -/
theorem linearRecurrenceDominantCoeff_eq_sum_Icc_div_deriv {K : Type*} [Field K] {k : ℕ}
    (f init : Fin k → K[X]) (x μ : K) :
    linearRecurrenceDominantCoeff f init x μ =
      (∑ m : Fin k,
        (∑ i ∈ Finset.Icc ((m : ℕ) + 1) k,
          μ ^ (i - ((m : ℕ) + 1)) * (linearRecurrenceCharPoly f x).coeff i) *
          (init m).eval x) /
        (linearRecurrenceCharPoly f x).derivative.eval μ := by
  rw [linearRecurrenceDominantCoeff_def, eval_divByMonic_X_sub_C_self]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_divByMonic_X_sub_C, natDegree_linearRecurrenceCharPoly]

/-- Binet expansion for a general order-$k$ polynomial recurrence: if $\lambda_0, \dots,
\lambda_{k-1} \in R$ are roots of `linearRecurrenceCharPoly f z` and $\alpha_0, \dots,
\alpha_{k-1} \in R$ solve the initial system $\sum_j \alpha_j \lambda_j^i = P_i(z)$
($0 \le i < k$), then $P_n(z) = \sum_{j=0}^{k-1} \alpha_j \lambda_j^n$ for all $n \ge 0$. -/
theorem linearRecurrenceSeq_eval_eq_sum_of_isRoot {R : Type*} [CommRing R] {k : ℕ}
    (f init : Fin k → R[X]) (z : R) (α lam : Fin k → R)
    (hroot : ∀ j : Fin k, (linearRecurrenceCharPoly f z).IsRoot (lam j))
    (hinit : ∀ i : Fin k, ∑ j : Fin k, α j * (lam j) ^ (i : ℕ) = (init i).eval z) (n : ℕ) :
    (linearRecurrenceSeq f init n).eval z = ∑ j : Fin k, α j * (lam j) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · rw [linearRecurrenceSeq_of_lt f init hnk, ← hinit ⟨n, hnk⟩]
    · have hle : k ≤ n := le_of_not_gt hnk
      rw [linearRecurrenceSeq_of_le f init hle, eval_finsetSum]
      have hstep :
          (∑ i : Fin k, (f i * linearRecurrenceSeq f init (n - 1 - (i : ℕ))).eval z) =
            ∑ i : Fin k, ∑ j : Fin k,
              α j * ((f i).eval z * (lam j) ^ (n - 1 - (i : ℕ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < k := i.isLt
        rw [eval_mul, ih (n - 1 - (i : ℕ)) (by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      have hsplit :
          (∑ i : Fin k, (f i).eval z * (lam j) ^ (n - 1 - (i : ℕ))) =
            (lam j) ^ (n - k) * ∑ i : Fin k, (f i).eval z * (lam j) ^ (k - 1 - (i : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < k := i.isLt
        have hpow : n - 1 - (i : ℕ) = (n - k) + (k - 1 - (i : ℕ)) := by omega
        rw [hpow, pow_add]; ring
      have hchar : ∑ i : Fin k, (f i).eval z * (lam j) ^ (k - 1 - (i : ℕ)) = (lam j) ^ k := by
        have hr := hroot j
        rw [IsRoot.def, linearRecurrenceCharPoly_def, eval_sub, eval_pow, eval_X,
          eval_finsetSum, sub_eq_zero] at hr
        rw [hr]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hsplit, hchar, ← pow_add, Nat.sub_add_cancel hle]

/-- When the characteristic roots $\lambda_0, \dots, \lambda_{k-1} \in K$ are pairwise distinct,
there exists a unique coefficient vector $\alpha : \mathrm{Fin}\,k \to K$ solving the
initial-condition linear system $\sum_{j=0}^{k-1} \alpha_j \lambda_j^i = P_i(z)$ for all
$0 \le i < k$. -/
theorem existsUnique_binetCoeff_linearRecurrenceSeq {K : Type*} [Field K] {k : ℕ}
    (init : Fin k → K[X]) (z : K) (lam : Fin k → K) (hlam : Function.Injective lam) :
    ∃! α : Fin k → K,
      ∀ i : Fin k, ∑ j : Fin k, α j * (lam j) ^ (i : ℕ) = (init i).eval z := by
  let L : (Fin k → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun α i ↦ ∑ j : Fin k, α j * (lam j) ^ (i : ℕ)
      map_add' := fun _ _ ↦ _root_.funext fun _ ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ _root_.funext fun _ ↦ by
        simp [mul_assoc, ← Finset.mul_sum] }
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun α hα ↦
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam (congrFun hα)
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  change ∃! α : Fin k → K, ∀ i : Fin k, L α i = (init i).eval z
  simpa only [funext_iff] using hbij.existsUnique (fun i ↦ (init i).eval z)

private lemma divByMonic_prod_erase {R : Type*} [CommRing R] {k : ℕ}
    (lam : Fin k → R) (j₀ : Fin k) :
    (∏ j : Fin k, (X - C (lam j))) /ₘ (X - C (lam j₀)) =
      ∏ i ∈ Finset.univ.erase j₀, (X - C (lam i)) := by
  have hprod : (∏ j : Fin k, (X - C (lam j))) =
      (X - C (lam j₀)) * ∏ i ∈ Finset.univ.erase j₀, (X - C (lam i)) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (lam j)) (Finset.mem_univ j₀)).symm
  rw [hprod]
  exact mul_divByMonic_cancel_left _ (monic_X_sub_C (lam j₀))

private lemma natDegree_prod_erase_lt {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    (hk : 1 ≤ k) (lam : Fin k → R) (j₀ : Fin k) :
    (∏ i ∈ Finset.univ.erase j₀, (X - C (lam i))).natDegree < k := by
  have hdeg : (∏ i ∈ Finset.univ.erase j₀, (X - C (lam i))).natDegree = k - 1 := by
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero (lam i)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  omega

/-- Whenever $\lambda_0, \dots, \lambda_{k-1}$ are the pairwise distinct roots of
`linearRecurrenceCharPoly f x` and $\alpha$ satisfies the initial Vandermonde system,
`linearRecurrenceDominantCoeff f init x (lam j₀)` equals $\alpha_{j_0}$. -/
theorem linearRecurrenceDominantCoeff_eq_binetCoeff {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (f init : Fin k → K[X]) (x : K) (α lam : Fin k → K)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    (hinj : Function.Injective lam)
    (hinit : ∀ i : Fin k, ∑ j : Fin k, α j * (lam j) ^ (i : ℕ) = (init i).eval x)
    (j₀ : Fin k) :
    linearRecurrenceDominantCoeff f init x (lam j₀) = α j₀ := by
  rw [linearRecurrenceDominantCoeff_def, hsplit, divByMonic_prod_erase]
  set Q : K[X] := ∏ i ∈ Finset.univ.erase j₀, (X - C (lam i))
  have hQdeg : Q.natDegree < k := natDegree_prod_erase_lt hk lam j₀
  have hQeval : ∀ y : K, ∑ m : Fin k, Q.coeff (m : ℕ) * y ^ (m : ℕ) = Q.eval y := by
    intro y
    rw [eval_eq_sum_range' hQdeg, ← Fin.sum_univ_eq_sum_range]
  have hnum : (∑ m : Fin k, Q.coeff (m : ℕ) * (init m).eval x) = α j₀ * Q.eval (lam j₀) := by
    calc (∑ m : Fin k, Q.coeff (m : ℕ) * (init m).eval x)
        = ∑ m : Fin k, Q.coeff (m : ℕ) * ∑ j : Fin k, α j * (lam j) ^ (m : ℕ) := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hinit m]
      _ = ∑ j : Fin k, α j * ∑ m : Fin k, Q.coeff (m : ℕ) * (lam j) ^ (m : ℕ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ j : Fin k, α j * Q.eval (lam j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hQeval (lam j)]
      _ = α j₀ * Q.eval (lam j₀) := by
          refine Finset.sum_eq_single j₀
            (fun j _ hj ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hjmem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hqzero : Q.eval (lam j) = 0 := by
            dsimp [Q]; rw [eval_prod]
            exact Finset.prod_eq_zero hjmem (by simp)
          rw [hqzero, mul_zero]
  have hQne : Q.eval (lam j₀) ≠ 0 := by
    dsimp [Q]; rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hi).1 (hinj h).symm
  rw [hnum, mul_div_cancel_right₀ _ hQne]

/-! ### Resultant Generic Separability, Non-Proportionality, and Hankel Minimality -/

private noncomputable def charPolyPoly {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R[X]) : (R[X])[X] :=
  X ^ k - ∑ j : Fin k, C (f j) * X ^ (k - 1 - (j : ℕ))

private lemma map_evalRingHom_charPolyPoly {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R[X]) (z : R) :
    (charPolyPoly f).map (evalRingHom z) = linearRecurrenceCharPoly f z := by
  unfold charPolyPoly
  rw [linearRecurrenceCharPoly_def, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, coe_evalRingHom]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (i : ℕ) :
    (p.comp (C a * X)).coeff i = a ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q ihp ihq => simp [add_comp, ihp, ihq, mul_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hi
    · subst hi; ring
    · rw [mul_zero]

private lemma natDegree_comp_C_mul_X {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) {a : R} (ha : a ≠ 0) :
    (p.comp (C a * X)).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [coeff_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt hn, mul_zero]
    · rw [coeff_comp_C_mul_X]
      exact mul_ne_zero (pow_ne_zero _ ha) (leadingCoeff_ne_zero.mpr hp)

private lemma natDegree_charPolyPoly {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (f : Fin k → R[X]) :
    (charPolyPoly f).natDegree = k := by
  unfold charPolyPoly
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Finset.univ_eq_empty]
  · have hlt : (∑ j : Fin k, C (f j) * X ^ (k - 1 - (j : ℕ))).natDegree <
        (X ^ k : (R[X])[X]).natDegree := by
      rw [natDegree_X_pow]
      exact natDegree_sum_charPoly_lt f (Nat.pos_of_ne_zero hk)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma monic_charPolyPoly {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R[X]) :
    (charPolyPoly f).Monic := by
  unfold charPolyPoly
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Finset.univ_eq_empty]
  · have hlt : (∑ j : Fin k, C (f j) * X ^ (k - 1 - (j : ℕ))).degree < (k : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_sum_charPoly_lt f
        (Nat.pos_of_ne_zero hk)))
    exact monic_X_pow_sub hlt

private lemma finite_roots_eval_eq_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0) :
    {z : K | p.eval z = 0}.Finite := by
  classical
  have heq : {z : K | p.eval z = 0} = (p.roots.toFinset : Set K) := by
    ext z
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  rw [heq]
  exact p.roots.toFinset.finite_toSet

private lemma eq_zero_of_infinite_eval_eq_zero {K : Type*} [Field K] {p : K[X]}
    {S : Set K} (hS : S.Infinite) (heval : ∀ z ∈ S, p.eval z = 0) : p = 0 := by
  by_contra hp
  exact hS ((finite_roots_eval_eq_zero hp).subset fun z hz ↦ heval z hz)

/-- Over a field $K$ of characteristic zero, if `linearRecurrenceCharPoly f z₀` is separable for
at least one $z₀ \in K$ ($1 \le k$), then `linearRecurrenceCharPoly f z` is separable for all but
finitely many $z \in K$. -/
theorem cofinite_separable_linearRecurrenceCharPoly {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k → K[X])
    (hsep : ∃ z₀ : K, (linearRecurrenceCharPoly f z₀).Separable) :
    ∀ᶠ z in Filter.cofinite, (linearRecurrenceCharPoly f z).Separable := by
  let D : K[X] := (charPolyPoly f).resultant (charPolyPoly f).derivative k (k - 1)
  have hD_eval : ∀ z : K,
      D.eval z = (linearRecurrenceCharPoly f z).resultant
        (linearRecurrenceCharPoly f z).derivative := by
    intro z
    have h1 : k = (linearRecurrenceCharPoly f z).natDegree :=
      (natDegree_linearRecurrenceCharPoly f z).symm
    have h2 : k - 1 = (linearRecurrenceCharPoly f z).derivative.natDegree :=
      (natDegree_derivative_linearRecurrenceCharPoly hk f z).symm
    calc D.eval z
        = (evalRingHom z)
            ((charPolyPoly f).resultant (charPolyPoly f).derivative k (k - 1)) := by
          simp [D, coe_evalRingHom]
      _ = ((charPolyPoly f).map (evalRingHom z)).resultant
            ((charPolyPoly f).derivative.map (evalRingHom z)) k (k - 1) := by
          rw [resultant_map_map]
      _ = (linearRecurrenceCharPoly f z).resultant
            (linearRecurrenceCharPoly f z).derivative k (k - 1) := by
          rw [← derivative_map, map_evalRingHom_charPolyPoly]
      _ = (linearRecurrenceCharPoly f z).resultant
            (linearRecurrenceCharPoly f z).derivative := by
          rw [← h1, ← h2]
  have hsep_iff : ∀ z : K, (linearRecurrenceCharPoly f z).Separable ↔ D.eval z ≠ 0 := by
    intro z
    rw [hD_eval z, ne_eq, resultant_eq_zero_iff, separable_def]
    have hne : linearRecurrenceCharPoly f z ≠ 0 := (monic_linearRecurrenceCharPoly f z).ne_zero
    simp [hne]
  obtain ⟨z₀, hz₀⟩ := hsep
  have hD_ne : D ≠ 0 := fun hD ↦ (hsep_iff z₀).mp hz₀ (by rw [hD, eval_zero])
  refine (Filter.eventually_cofinite.mpr ((finite_roots_eval_eq_zero hD_ne).subset fun z hz ↦ ?_))
  simpa [hsep_iff] using hz

/-- If `linearRecurrenceSeq f init` satisfies no eventual polynomial recursion of order strictly
less than $k$ ($1 \le k$) over a nontrivial commutative ring, then the last recurrence coefficient
$f_{k-1} \in R[X]$ is nonzero. -/
theorem last_coeff_ne_zero_of_minimal {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) (f init : Fin k → R[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → R[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0) :
    f ⟨k - 1, by omega⟩ ≠ 0 := by
  intro hlast
  let m : ℕ := k - 1
  let q : Fin (m + 1) → R[X] := fun j ↦
    if hj : (j : ℕ) = 0 then 1 else -f ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
  have hq : ∃ j, q j ≠ 0 := ⟨0, by simp [q]⟩
  obtain ⟨n, hn1, hne⟩ := hmin m (by omega) q hq 1
  apply hne
  have hle : k ≤ n + m := by omega
  have hrec := linearRecurrenceSeq_of_le f init hle
  rw [Fin.sum_univ_succ]
  have hq0 : q 0 = 1 := by simp [q]
  have hsub0 : n + m - ((0 : Fin (m + 1)) : ℕ) = n + m := by simp
  rw [hq0, one_mul, hsub0, hrec]
  have hrest :
      (∑ i : Fin m, q i.succ * linearRecurrenceSeq f init (n + m - (i.succ : ℕ))) =
        -∑ i : Fin m,
          f ⟨(i : ℕ), by have := i.isLt; omega⟩ *
            linearRecurrenceSeq f init (n + m - 1 - (i : ℕ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : q i.succ = -f ⟨(i : ℕ), by have := i.isLt; omega⟩ := by
      simp [q]
    have hidx : n + m - (i.succ : ℕ) = n + m - 1 - (i : ℕ) := by
      simp only [Fin.val_succ]; omega
    rw [hi, hidx, neg_mul]
  have hsplit_rec :
      (∑ j : Fin k, f j * linearRecurrenceSeq f init (n + m - 1 - (j : ℕ))) =
        ∑ i : Fin m,
          f ⟨(i : ℕ), by have := i.isLt; omega⟩ *
            linearRecurrenceSeq f init (n + m - 1 - (i : ℕ)) := by
    let e : Fin k ≃ Fin (m + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
    have hlast_term :
        f (e.symm (Fin.last m)) *
          linearRecurrenceSeq f init (n + m - 1 - (e.symm (Fin.last m) : ℕ)) = 0 := by
      have he : e.symm (Fin.last m) = ⟨k - 1, by omega⟩ := by ext; simp [e, m]
      rw [he, hlast, zero_mul]
    rw [hlast_term, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : e.symm (Fin.castSucc i) = ⟨(i : ℕ), by have := i.isLt; omega⟩ := by
      ext; simp [e]
    rw [he]
  rw [hrest, hsplit_rec, add_neg_cancel]

/-- Hankel-matrix obstruction to vanishing Binet coefficients: if `linearRecurrenceSeq f init`
is minimal of order $k$ ($1 \le k$) over a field $K$, then there cannot exist an infinite set
$S \subseteq K$ such that at every $w \in S$, `linearRecurrenceCharPoly f w` is separable and
splits over $K$ and some characteristic root at $w$ has vanishing dominant Binet coefficient. -/
theorem not_infinite_binetCoeff_zero_of_minimal {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (f init : Fin k → K[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → K[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    {S : Set K} (hS : S.Infinite)
    (hw_spec : ∀ w ∈ S,
      (linearRecurrenceCharPoly f w).Separable ∧
      (linearRecurrenceCharPoly f w).Splits ∧
      ∃ μ : K, (linearRecurrenceCharPoly f w).IsRoot μ ∧
        linearRecurrenceDominantCoeff f init w μ = 0) :
    False := by
  classical
  let H : Matrix (Fin k) (Fin k) K[X] :=
    Matrix.of fun r s ↦ linearRecurrenceSeq f init ((r : ℕ) + (s : ℕ))
  have hdet_eval : ∀ w ∈ S, H.det.eval w = 0 := by
    intro w hw
    obtain ⟨hsep, hsplit, μ, hμ_root, hμ_dom⟩ := hw_spec w hw
    have hcard : (linearRecurrenceCharPoly f w).roots.card = k := by
      rw [← hsplit.natDegree_eq_card_roots, natDegree_linearRecurrenceCharPoly]
    let l : List K := (linearRecurrenceCharPoly f w).roots.toList
    have hl_len : l.length = k := by simp [l, hcard]
    let lam : Fin k → K := fun j ↦ l.get (j.cast hl_len.symm)
    have hnodup : l.Nodup :=
      Multiset.coe_nodup.mp (by simpa [l] using nodup_roots hsep)
    have hinj : Function.Injective lam := by
      intro a b hab
      have hget := hnodup.get_inj_iff.mp hab
      exact Fin.ext (by simpa using congrArg Fin.val hget)
    have hmap_lam : Finset.univ.val.map lam = (linearRecurrenceCharPoly f w).roots := by
      have hofFn : List.ofFn lam = l := by
        refine List.ext_getElem (by simp [hl_len]) fun i hi _ ↦ ?_
        simp [lam]
      have hl_coe : (l : Multiset K) = (linearRecurrenceCharPoly f w).roots :=
        Multiset.coe_toList _
      rw [← hl_coe]
      simpa [Fin.univ_def, List.ofFn_eq_map] using
        congrArg (Multiset.ofList) hofFn
    have hprod : linearRecurrenceCharPoly f w = ∏ j : Fin k, (X - C (lam j)) := by
      have heq := hsplit.eq_prod_roots_of_monic (monic_linearRecurrenceCharPoly f w)
      rw [← hmap_lam, Multiset.map_map] at heq
      simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using heq
    have hμ_mem : μ ∈ (linearRecurrenceCharPoly f w).roots :=
      (mem_roots (monic_linearRecurrenceCharPoly f w).ne_zero).mpr hμ_root
    rw [← hmap_lam] at hμ_mem
    obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp hμ_mem
    obtain ⟨α, hα_init, -⟩ := existsUnique_binetCoeff_linearRecurrenceSeq init w lam hinj
    have hα_j₀ : α j₀ = 0 := by
      rw [← linearRecurrenceDominantCoeff_eq_binetCoeff hk f init w α lam hprod hinj
        hα_init j₀, hj₀, hμ_dom]
    have hbinet : ∀ n : ℕ, (linearRecurrenceSeq f init n).eval w =
        ∑ j : Fin k, α j * (lam j) ^ n := fun n ↦
      linearRecurrenceSeq_eval_eq_sum_of_isRoot f init w α lam (fun j ↦ by
        rw [IsRoot.def, hprod, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)) hα_init n
    let Q : K[X] := ∏ j ∈ Finset.univ.erase j₀, (X - C (lam j))
    have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hQ_deg : Q.natDegree = k - 1 := by
      rw [natDegree_prod _ _ fun j _ ↦ X_sub_C_ne_zero _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    let c : Fin k → K := fun s ↦ Q.coeff (s : ℕ)
    have hck : c ⟨k - 1, by omega⟩ ∈ nonZeroDivisors K := by
      have h1 : c ⟨k - 1, by omega⟩ = 1 := by
        dsimp [c]; rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [h1]
      exact Submonoid.one_mem _
    have hmul : Matrix.mulVec (H.map (evalRingHom w)) c = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
        Pi.zero_apply, H]
      simp_rw [hbinet ((r : ℕ) + _)]
      have hsum : (∑ s : Fin k, (∑ j : Fin k, α j * (lam j) ^ ((r : ℕ) + (s : ℕ))) * c s) =
          ∑ j : Fin k, α j * (lam j) ^ (r : ℕ) *
            ∑ s : Fin k, Q.coeff (s : ℕ) * (lam j) ^ (s : ℕ) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [c]; rw [pow_add]; ring
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; rw [hα_j₀, zero_mul, zero_mul]
      · have hQ_eval : ∑ s : Fin k, Q.coeff (s : ℕ) * (lam j) ^ (s : ℕ) = Q.eval (lam j) := by
          rw [eval_eq_sum_range' (by omega : Q.natDegree < k), ← Fin.sum_univ_eq_sum_range]
        have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hQ_zero : Q.eval (lam j) = 0 := by
          dsimp [Q]; rw [eval_prod]
          exact Finset.prod_eq_zero hj_mem (by simp)
        rw [hQ_eval, hQ_zero, mul_zero]
    have hdet_map : (H.map (evalRingHom w)).det = 0 :=
      Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul hck
    have hdet_eq : (evalRingHom w) H.det = (H.map (evalRingHom w)).det :=
      RingHom.map_det (evalRingHom w) H
    simpa [coe_evalRingHom] using hdet_eq.trans hdet_map
  have hdet0 : H.det = 0 := eq_zero_of_infinite_eval_eq_zero hS hdet_eval
  let HK : Matrix (Fin k) (Fin k) (RatFunc K) := H.map (algebraMap K[X] (RatFunc K))
  have hHK_det : HK.det = 0 := by
    have hmap : algebraMap K[X] (RatFunc K) H.det = HK.det :=
      RingHom.map_det (algebraMap K[X] (RatFunc K)) H
    rw [← hmap, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hHK_det
  let D : K[X] := ∏ s : Fin k, (v s).denom
  let qRev : Fin k → K[X] := fun s ↦ (v s).num * ∏ t ∈ Finset.univ.erase s, (v t).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ RatFunc.denom_ne_zero (v s)
  have hqRev_rel : ∀ s : Fin k, algebraMap K[X] (RatFunc K) (qRev s) =
      algebraMap K[X] (RatFunc K) D * v s := fun s ↦ by
    have hden_ne : (algebraMap K[X] (RatFunc K)) (v s).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (v s))
    have hnum_eq : algebraMap K[X] (RatFunc K) (v s).num =
        v s * algebraMap K[X] (RatFunc K) (v s).denom :=
      (div_eq_iff hden_ne).mp (RatFunc.num_div_denom (v s))
    dsimp [qRev, D]
    rw [map_mul, hnum_eq, map_prod]
    calc (v s * algebraMap K[X] (RatFunc K) (v s).denom) *
          ∏ t ∈ Finset.univ.erase s, algebraMap K[X] (RatFunc K) (v t).denom
        = v s * (algebraMap K[X] (RatFunc K) (v s).denom *
            ∏ t ∈ Finset.univ.erase s, algebraMap K[X] (RatFunc K) (v t).denom) := by ring
      _ = v s * ∏ t : Fin k, algebraMap K[X] (RatFunc K) (v t).denom := by
          rw [Finset.mul_prod_erase Finset.univ (fun t ↦ algebraMap K[X] (RatFunc K) (v t).denom)
            (Finset.mem_univ s)]
      _ = algebraMap K[X] (RatFunc K) (∏ t : Fin k, (v t).denom) * v s := by
          rw [map_prod, mul_comm]
  have hqRev_ne : ∃ s₀ : Fin k, qRev s₀ ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hv_ne
    have hs₀' : v s₀ ≠ 0 := hs₀
    refine ⟨s₀, ?_⟩
    have hnum_ne : (v s₀).num ≠ 0 := fun h0 ↦ hs₀' <| by
      rw [← RatFunc.num_div_denom (v s₀), h0, map_zero, zero_div]
    exact mul_ne_zero hnum_ne
      (Finset.prod_ne_zero_iff.mpr fun t _ ↦ RatFunc.denom_ne_zero (v t))
  let Y : ℕ → K[X] := fun n ↦ ∑ s : Fin k, qRev s * linearRecurrenceSeq f init (n + (s : ℕ))
  have hY_lt : ∀ r : Fin k, Y (r : ℕ) = 0 := fun r ↦ by
    apply (IsFractionRing.injective K[X] (RatFunc K))
    rw [map_zero]
    dsimp [Y]
    rw [map_sum]
    have hrow := congrFun hv_mul r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply,
      HK, H] at hrow
    calc (∑ s : Fin k, algebraMap K[X] (RatFunc K)
          (qRev s * linearRecurrenceSeq f init ((r : ℕ) + (s : ℕ))))
        = ∑ s : Fin k, (algebraMap K[X] (RatFunc K) D * v s) *
            algebraMap K[X] (RatFunc K) (linearRecurrenceSeq f init ((r : ℕ) + (s : ℕ))) := by
          refine Finset.sum_congr rfl fun s _ ↦ by rw [map_mul, hqRev_rel s]
      _ = algebraMap K[X] (RatFunc K) D *
            ∑ s : Fin k, algebraMap K[X] (RatFunc K)
              (linearRecurrenceSeq f init ((r : ℕ) + (s : ℕ))) * v s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 0 := by rw [hrow, mul_zero]
  have hY_all : ∀ n : ℕ, Y n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnk : n < k
      · exact hY_lt ⟨n, hnk⟩
      · have hle : k ≤ n := le_of_not_gt hnk
        dsimp [Y]
        have hstep :
            (∑ s : Fin k, qRev s * linearRecurrenceSeq f init (n + (s : ℕ))) =
              ∑ s : Fin k, qRev s *
                ∑ j : Fin k, f j * linearRecurrenceSeq f init (n + (s : ℕ) - 1 - (j : ℕ)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [linearRecurrenceSeq_of_le f init (by omega)]
        rw [hstep]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : (j : ℕ) < k := j.isLt
        have hsub : (∑ s : Fin k,
            qRev s * (f j * linearRecurrenceSeq f init (n + (s : ℕ) - 1 - (j : ℕ)))) =
            f j * Y (n - 1 - (j : ℕ)) := by
          dsimp [Y]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show n + (s : ℕ) - 1 - (j : ℕ) = n - 1 - (j : ℕ) + (s : ℕ) by omega]
          ring
        rw [hsub, ih (n - 1 - (j : ℕ)) (by omega), mul_zero]
  let m : ℕ := k - 1
  let q : Fin (m + 1) → K[X] := fun j ↦ qRev ⟨m - (j : ℕ), by have := j.isLt; omega⟩
  obtain ⟨s₀, hs₀⟩ := hqRev_ne
  have hq : ∃ j : Fin (m + 1), q j ≠ 0 := by
    refine ⟨⟨m - (s₀ : ℕ), by have := s₀.isLt; omega⟩, ?_⟩
    have hidx : (⟨m - (m - (s₀ : ℕ)), by have := s₀.isLt; omega⟩ : Fin k) = s₀ := by
      ext; have := s₀.isLt; simp only [m]; omega
    simpa [q, hidx] using hs₀
  obtain ⟨n, -, hne⟩ := hmin m (by omega) q hq 0
  apply hne
  let e : Fin (m + 1) ≃ Fin k :=
    { toFun := fun j ↦ ⟨m - (j : ℕ), by have := j.isLt; omega⟩
      invFun := fun s ↦ ⟨m - (s : ℕ), by have := s.isLt; omega⟩
      left_inv := fun j ↦ by ext; have := j.isLt; simp only [m]; omega
      right_inv := fun s ↦ by ext; have := s.isLt; simp only [m]; omega }
  have hsum_eq :
      (∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ))) = Y n := by
    dsimp [Y]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hes : q (e.symm s) = qRev s := by
      dsimp [q, e]; congr 1; ext; have := s.isLt; simp only [m]; omega
    have hes_val : ((e.symm s : Fin (m + 1)) : ℕ) = m - (s : ℕ) := rfl
    have hidx : n + m - ((e.symm s : Fin (m + 1)) : ℕ) = n + (s : ℕ) := by
      rw [hes_val]; have := s.isLt; simp only [m]; omega
    rw [hes, hidx]
  rw [hsum_eq, hY_all n]

/-- Resultant obstruction to unimodularly proportional characteristic roots: if $f_{k-1} \ne 0$,
$\omega \in K^\times$, and $K$ is algebraically closed with infinitely many non-proportional
characteristic points for $\omega$, then there cannot exist an infinite set $S \subseteq K$ on
which $\chi_f(w)$ admits roots $\mu$ and $\omega \mu$ for every $w \in S$. -/
theorem not_infinite_common_root_mul_of_nondeg {K : Type*} [Field K] [IsAlgClosed K]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k → K[X]) (hf_last : f ⟨k - 1, by omega⟩ ≠ 0)
    (ω : K) (hω₀ : ω ≠ 0)
    (hnondeg : ∃ᶠ z in Filter.cofinite,
      ∀ μ : K, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
        ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ))
    {S : Set K} (hS : S.Infinite)
    (hcommon : ∀ w ∈ S, ∃ μ : K,
      (linearRecurrenceCharPoly f w).IsRoot μ ∧
      (linearRecurrenceCharPoly f w).IsRoot (ω * μ)) :
    False := by
  classical
  let G : (K[X])[X] := (charPolyPoly f).comp (C (C ω) * X)
  let R : K[X] := (charPolyPoly f).resultant G k k
  have hG_map : ∀ w : K,
      G.map (evalRingHom w) = (linearRecurrenceCharPoly f w).comp (C ω * X) := by
    intro w
    dsimp [G]
    rw [map_comp, map_evalRingHom_charPolyPoly, Polynomial.map_mul, map_C, map_X,
      coe_evalRingHom, eval_C]
  have hR_eval : ∀ w : K,
      R.eval w = (linearRecurrenceCharPoly f w).resultant
        ((linearRecurrenceCharPoly f w).comp (C ω * X)) := by
    intro w
    have h1 : k = (linearRecurrenceCharPoly f w).natDegree :=
      (natDegree_linearRecurrenceCharPoly f w).symm
    have h2 : k = ((linearRecurrenceCharPoly f w).comp (C ω * X)).natDegree := by
      rw [natDegree_comp_C_mul_X _ hω₀, natDegree_linearRecurrenceCharPoly]
    calc R.eval w
        = (evalRingHom w) ((charPolyPoly f).resultant G k k) := by
          simp [R, coe_evalRingHom]
      _ = ((charPolyPoly f).map (evalRingHom w)).resultant (G.map (evalRingHom w)) k k := by
          rw [resultant_map_map]
      _ = (linearRecurrenceCharPoly f w).resultant
            ((linearRecurrenceCharPoly f w).comp (C ω * X)) k k := by
          rw [map_evalRingHom_charPolyPoly, hG_map w]
      _ = (linearRecurrenceCharPoly f w).resultant
            ((linearRecurrenceCharPoly f w).comp (C ω * X)) := by
          rw [← h1, ← h2]
  have hnot_coprime_of_common : ∀ w : K,
      (∃ μ : K, (linearRecurrenceCharPoly f w).IsRoot μ ∧
        (linearRecurrenceCharPoly f w).IsRoot (ω * μ)) →
      ¬ IsCoprime (linearRecurrenceCharPoly f w)
        ((linearRecurrenceCharPoly f w).comp (C ω * X)) := by
    rintro w ⟨μ, hμ₁, hμ₂⟩ ⟨a, b, hab⟩
    have hev := congrArg (eval μ) hab
    have hcomp_root : ((linearRecurrenceCharPoly f w).comp (C ω * X)).eval μ = 0 := by
      rw [eval_comp, eval_mul, eval_C, eval_X, IsRoot.def.mp hμ₂]
    simp only [eval_add, eval_mul, IsRoot.def.mp hμ₁, hcomp_root, mul_zero, add_zero, eval_one,
      zero_ne_one] at hev
  have hR_on_S : ∀ w ∈ S, R.eval w = 0 := fun w hw ↦ by
    rw [hR_eval w, resultant_eq_zero_iff]
    exact ⟨Or.inl (monic_linearRecurrenceCharPoly f w).ne_zero,
      hnot_coprime_of_common w (hcommon w hw)⟩
  have hR0 : R = 0 := eq_zero_of_infinite_eval_eq_zero hS hR_on_S
  have hnot_coprime_all : ∀ z : K,
      ¬ IsCoprime (linearRecurrenceCharPoly f z)
        ((linearRecurrenceCharPoly f z).comp (C ω * X)) := fun z ↦ by
    have hz : R.eval z = 0 := by rw [hR0, eval_zero]
    rw [hR_eval z, resultant_eq_zero_iff] at hz
    exact hz.2
  have hlast_ev : ∀ᶠ z in Filter.cofinite, (f ⟨k - 1, by omega⟩).eval z ≠ 0 :=
    Filter.eventually_cofinite.mpr (by
      simpa using finite_roots_eval_eq_zero hf_last)
  obtain ⟨z, hz_nondeg, hz_last⟩ := (hnondeg.and_eventually hlast_ev).exists
  let p := linearRecurrenceCharPoly f z
  let q := p.comp (C ω * X)
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    dsimp [d] at hd0
    exact (monic_linearRecurrenceCharPoly f z).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hd0).1
  have hd_not_unit : ¬ IsUnit d := by
    intro hunit
    rcases hunit with ⟨u, hu⟩
    refine hnot_coprime_all z ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA p q,
      (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB p q, ?_⟩
    have hbez := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
    calc ((u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA p q) * p +
          ((u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB p q) * q
        = (u⁻¹ : K[X]ˣ) * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
      _ = (u⁻¹ : K[X]ˣ) * d := by rw [hbez]
      _ = (u⁻¹ : K[X]ˣ) * (u : K[X]ˣ) := by rw [← hu]
      _ = 1 := by simp
  have hd_deg : d.degree ≠ 0 := by
    intro hdeg
    apply hd_not_unit
    have h0 : d.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le
    have hcoeff0 : d.coeff 0 ≠ 0 := by
      rw [← h0]; exact leadingCoeff_ne_zero.mpr hd_ne
    rw [eq_C_of_degree_eq_zero hdeg]
    exact isUnit_C.mpr (Ne.isUnit hcoeff0)
  obtain ⟨μ, hμ_d⟩ := IsAlgClosed.exists_root d hd_deg
  have hμ_p : p.IsRoot μ :=
    dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hμ_d).trans (EuclideanDomain.gcd_dvd_left p q))
  have hμ_q : q.IsRoot μ :=
    dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hμ_d).trans (EuclideanDomain.gcd_dvd_right p q))
  have hμ_ω : p.IsRoot (ω * μ) := by
    have heq := IsRoot.def.mp hμ_q
    dsimp [q] at heq
    rw [eval_comp, eval_mul, eval_C, eval_X] at heq
    exact heq
  have hμ_ne : μ ≠ 0 := by
    intro h0
    subst h0
    have he0 := IsRoot.def.mp hμ_p
    rw [← coeff_zero_eq_eval_zero, coeff_linearRecurrenceCharPoly_of_lt hk f z] at he0
    exact hz_last (neg_eq_zero.mp he0)
  exact hz_nondeg μ hμ_ne hμ_p hμ_ω

end Polynomial
