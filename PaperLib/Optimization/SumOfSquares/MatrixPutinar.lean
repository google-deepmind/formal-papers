module

public import PaperLib.Optimization.SumOfSquares.SOSConvex

import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Putinar's Matrix Positivstellensatz and Quadratic SOS Decomposition

This module develops bounded-degree quadratic sum-of-squares (SOS) decompositions, positive
Gauss–Legendre cubature for Helton–Nie remainders, Archimedean ball and product quadratic modules,
and Putinar's Matrix Positivstellensatz (Scherer–Hol 2006 / Lasserre) over `MvPolynomial σ ℝ`:

1. **Bounded-degree SOS multiplication and nonnegative quadratics**:
   `IsBoundedDegreeSOS.mul`, `hessianMatrix_eq_map_C_of_totalDegree_le_two`,
   `eq_secondOrderTaylor_of_totalDegree_le_two`,
   `isBoundedDegreeSOS_one_of_totalDegree_le_two_of_nonneg`, `affShift`, and
   `isBoundedDegreeSOS_one_jensen_diff_of_totalDegree_le_two`.
2. **Gauss–Legendre cubature of `firstOrderRemainder`**:
   `exists_positive_cubature_firstOrderRemainder`.
3. **Archimedean ball and product quadratic modules**:
   `isArchimedeanQuadraticModule_of_sub_sum_sq_mem`,
   `isArchimedeanQuadraticModule_sum_of_left_right`, and `mem_basicClosedSet_sum_iff`.
4. **Matrix quadratic modules and Putinar's Matrix Positivstellensatz**:
   `isSOSMatrix_iff_exists_mul_transpose`, `MemMatrixQuadraticModule`, `IsMatrixSOSModule`,
   `memMatrixQuadraticModule_quadraticModuleClosure_iff`, `posDef_of_sub_smul_one_posSemidef`,
   `memMatrixQuadraticModule_of_forall_posDef`, and `isMatrixSOSModule_of_forall_posDef`.
5. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses for degree-`1` quadratic SOS
   and `2 × 2` matrix quadratic modules on the unit disk.

## Main declarations

- `Optimization.SumOfSquares.IsBoundedDegreeSOS.mul`,
  `Optimization.SumOfSquares.hessianMatrix_eq_map_C_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.eq_secondOrderTaylor_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_one_of_totalDegree_le_two_of_nonneg`,
  `Optimization.SumOfSquares.affShift`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_one_jensen_diff_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.exists_positive_cubature_firstOrderRemainder`,
  `Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_sub_sum_sq_mem`,
  `Optimization.SumOfSquares.isArchimedeanQuadraticModule_sum_of_left_right`,
  `Optimization.SumOfSquares.mem_basicClosedSet_sum_iff`,
  `Optimization.SumOfSquares.isSOSMatrix_iff_exists_mul_transpose`,
  `Optimization.SumOfSquares.MemMatrixQuadraticModule`,
  `Optimization.SumOfSquares.IsMatrixSOSModule`,
  `Optimization.SumOfSquares.memMatrixQuadraticModule_quadraticModuleClosure_iff`,
  `Optimization.SumOfSquares.posDef_of_sub_smul_one_posSemidef`,
  `Optimization.SumOfSquares.memMatrixQuadraticModule_of_forall_posDef`,
  `Optimization.SumOfSquares.isMatrixSOSModule_of_forall_posDef`.

## References

* Srećko Ðurašinović, Jean B. Lasserre, *Finite convergence of the Moment-SOS hierarchy under
  hidden convexity*, arXiv:2603.00284 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Bounded-degree SOS multiplication and nonnegative quadratics -/

section BoundedDegreeMulAndQuadratics

variable {σ : Type*}

/-- Bounded-degree sums of squares over `ℝ` are closed under multiplication, summing the
half-degree bounds. -/
theorem IsBoundedDegreeSOS.mul {d₁ d₂ : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d₁ p) (hq : IsBoundedDegreeSOS d₂ q) :
    IsBoundedDegreeSOS (d₁ + d₂) (p * q) := by
  refine isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hp.isSumSq.mul hq.isSumSq) ?_
  have h1 := hp.totalDegree_le; have h2 := hq.totalDegree_le
  exact (totalDegree_mul p q).trans (by omega)

private lemma totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hc : p.coeff (m + Finsupp.single i 1) * (m i + 1) ≠ 0 := by
    simpa only [coeff_pderiv] using mem_support_iff.mp hm
  have hdeg : (m + Finsupp.single i 1).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [map_add, Finsupp.degree_single] at hdeg
  change m.degree ≤ p.totalDegree - 1; omega

/-- Every multivariate real polynomial of total degree at most `2` has constant formal Hessian
matrix `hessianMatrix p = ((hessianMatrix p).map (eval 0)).map C`. -/
theorem hessianMatrix_eq_map_C_of_totalDegree_le_two {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2) :
    hessianMatrix p = ((hessianMatrix p).map (eval 0)).map C := by
  refine Matrix.ext fun i j ↦ ?_
  have h0 : (hessianMatrix p i j).totalDegree = 0 := by
    have h1 := totalDegree_pderiv_le i (pderiv j p); have h2 := totalDegree_pderiv_le j p
    rw [hessianMatrix_apply]; omega
  have hC : hessianMatrix p i j = C ((hessianMatrix p i j).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp h0
  simp only [Matrix.map_apply]; conv_lhs => rw [hC]
  conv_rhs => rw [hC]
  simp only [eval_C]

private lemma pderiv_X_eq_ite [DecidableEq σ] (a i : σ) :
    pderiv a (X i : MvPolynomial σ ℝ) = if i = a then 1 else 0 := by
  by_cases h : i = a <;> [subst h; simp [pderiv_X_of_ne h, h]]; simp

private lemma totalDegree_finset_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℝ)
    {n : ℕ} (hf : ∀ k ∈ s, (f k).totalDegree ≤ n) : (∑ k ∈ s, f k).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s)) (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private noncomputable def betaIntegral (f : Polynomial (MvPolynomial σ ℝ)) : MvPolynomial σ ℝ :=
  f.sum fun k a ↦ C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) * a

private lemma betaIntegral_add (f g : Polynomial (MvPolynomial σ ℝ)) :
    betaIntegral (f + g) = betaIntegral f + betaIntegral g :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma betaIntegral_monomial (k : ℕ) (a : MvPolynomial σ ℝ) :
    betaIntegral (Polynomial.monomial k a) = C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) * a := by
  simp [betaIntegral, Polynomial.sum_monomial_index]

private lemma betaIntegral_derivative_derivative (g : Polynomial (MvPolynomial σ ℝ)) :
    betaIntegral (Polynomial.derivative (Polynomial.derivative g)) =
      g.eval 1 - g.eval 0 - (Polynomial.derivative g).eval 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, betaIntegral_add, Polynomial.eval_add, hp, hq]; ring
  | monomial n a =>
    match n with
    | 0 => simp [betaIntegral]
    | 1 => simp [betaIntegral]
    | k + 2 =>
      have hderiv : Polynomial.derivative (Polynomial.derivative (Polynomial.monomial (k + 2) a)) =
          Polynomial.monomial k (C (((k + 1 : ℝ) * (k + 2 : ℝ))) * a) := by
        rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial,
          show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
        congr 1; rw [← C_eq_natCast, ← C_eq_natCast]; push_cast; rw [RingHom.map_mul]; ring
      have hne : ((k + 1 : ℝ) * (k + 2 : ℝ)) ≠ 0 := by positivity
      have hmul : C (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) *
          (C ((k + 1 : ℝ) * (k + 2 : ℝ)) * a) = a := by
        rw [← mul_assoc, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
      rw [hderiv, betaIntegral_monomial, hmul, Polynomial.eval_monomial, one_pow, mul_one,
        Polynomial.eval_monomial, zero_pow (by omega), mul_zero, Polynomial.derivative_monomial,
        show k + 2 - 1 = k + 1 by omega, Polynomial.eval_monomial, zero_pow (by omega),
        mul_zero, sub_zero, sub_zero]

private noncomputable def lineSub (z : σ → ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] Polynomial (MvPolynomial σ ℝ) :=
  aeval fun i : σ ↦ Polynomial.C (C (z i)) + Polynomial.X * Polynomial.C (X i - C (z i))

private lemma eval_zero_lineSub (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (lineSub z q).eval 0 = C (eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lineSub]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X, map_mul]; simp [lineSub]

private lemma eval_one_lineSub (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (lineSub z q).eval 1 = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lineSub]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp]; simp [lineSub]

private lemma natDegree_lineSub_le (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (lineSub z q).natDegree ≤ q.totalDegree := by
  classical
  have hlin : ∀ i : σ, (lineSub z (X i)).natDegree ≤ 1 := fun i ↦ by
    rw [lineSub, aeval_X]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hq : lineSub z q = ∑ s ∈ q.support, lineSub z (monomial s (q.coeff s)) := by
    conv_lhs => rw [q.as_sum, map_sum]
  rw [hq]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  change (lineSub z (monomial s (q.coeff s))).natDegree ≤ q.totalDegree
  have hmon : lineSub z (monomial s (q.coeff s)) =
      Polynomial.C (C (q.coeff s)) * ∏ i ∈ s.support, (lineSub z (X i)) ^ s i := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]; simp [lineSub]
  rw [hmon]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, ((lineSub z (X i)) ^ s i).natDegree
      ≤ ∑ i ∈ s.support, s i * (lineSub z (X i)).natDegree :=
        Finset.sum_le_sum fun _ _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hlin i)
    _ = s.degree := by simp only [mul_one]; rfl
    _ ≤ q.totalDegree := le_totalDegree hs

private lemma derivative_lineSub [Fintype σ] (z : σ → ℝ) (q : MvPolynomial σ ℝ) :
    Polynomial.derivative (lineSub z q) =
      ∑ i : σ, lineSub z (pderiv i q) * Polynomial.C (X i - C (z i)) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [lineSub]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hX : Polynomial.derivative (lineSub z (X j)) = Polynomial.C (X j - C (z j)) := by
      simp [lineSub]
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Finset.sum_mul]
    have hterm : ∀ i : σ,
        lineSub z (pderiv i (p * X j)) * Polynomial.C (X i - C (z i)) =
          lineSub z (pderiv i p) * Polynomial.C (X i - C (z i)) * lineSub z (X j) +
            (if j = i then lineSub z p * Polynomial.C (X i - C (z i)) else 0) := fun i ↦ by
      rw [pderiv_mul, pderiv_X_eq_ite]
      split_ifs <;> [simp only [mul_one, map_add, map_mul]; simp only [mul_zero, add_zero, map_mul]]
        <;> ring
    symm; simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma second_derivative_lineSub [Fintype σ] (z : σ → ℝ) (p : MvPolynomial σ ℝ) :
    Polynomial.derivative (Polynomial.derivative (lineSub z p)) =
      ∑ i : σ, ∑ j : σ,
        lineSub z (hessianMatrix p i j) * Polynomial.C ((X i - C (z i)) * (X j - C (z j))) := by
  rw [derivative_lineSub, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
    derivative_lineSub, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hessianMatrix_apply, pderiv_comm, ← hessianMatrix_apply, Polynomial.C_mul]; ring

private lemma eval_zero_derivative_lineSub [Fintype σ] (z : σ → ℝ) (p : MvPolynomial σ ℝ) :
    (Polynomial.derivative (lineSub z p)).eval 0 =
      ∑ i : σ, C (eval z (pderiv i p)) * (X i - C (z i)) := by
  rw [derivative_lineSub]; change Polynomial.evalRingHom 0 _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (lineSub z (pderiv i p) * Polynomial.C (X i - C (z i))).eval 0 = _
  rw [Polynomial.eval_mul, eval_zero_lineSub, Polynomial.eval_C]

/-- **Second-order Taylor formula for polynomials of total degree at most `2`**: every polynomial
`p` with `p.totalDegree ≤ 2` equals its exact second-order Taylor expansion at any basepoint
`z : σ → ℝ`. -/
theorem eq_secondOrderTaylor_of_totalDegree_le_two [Fintype σ] {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2) (z : σ → ℝ) :
    p = C (eval z p) + ∑ i : σ, C (eval z (pderiv i p)) * (X i - C (z i)) +
      C (1 / 2 : ℝ) * ∑ i : σ, ∑ j : σ,
        C (eval z (hessianMatrix p i j)) * (X i - C (z i)) * (X j - C (z j)) := by
  have hdd_deg : (Polynomial.derivative (Polynomial.derivative (lineSub z p))).natDegree = 0 := by
    have h0 := natDegree_lineSub_le z p
    have h1 := Polynomial.natDegree_derivative_le (lineSub z p)
    have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative (lineSub z p))
    omega
  have hdd_eq : Polynomial.derivative (Polynomial.derivative (lineSub z p)) =
      Polynomial.C ((Polynomial.derivative (Polynomial.derivative (lineSub z p))).eval 0) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdd_deg, Polynomial.eval_C]
  have hdd_eval0 : (Polynomial.derivative (Polynomial.derivative (lineSub z p))).eval 0 =
      ∑ i : σ, ∑ j : σ,
        C (eval z (hessianMatrix p i j)) * (X i - C (z i)) * (X j - C (z j)) := by
    rw [second_derivative_lineSub]; change Polynomial.evalRingHom 0 _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (lineSub z (hessianMatrix p i j) *
      Polynomial.C ((X i - C (z i)) * (X j - C (z j)))).eval 0 = _
    rw [Polynomial.eval_mul, eval_zero_lineSub, Polynomial.eval_C, mul_assoc]
  have hbeta := betaIntegral_derivative_derivative (lineSub z p)
  rw [eval_one_lineSub, eval_zero_lineSub, eval_zero_derivative_lineSub] at hbeta
  rw [hdd_eq, hdd_eval0, ← Polynomial.monomial_zero_left, betaIntegral_monomial] at hbeta
  have hhalf : C (1 / (((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) + 2 : ℝ))) =
      (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) := by norm_num
  rw [hhalf] at hbeta; linear_combination -hbeta

private lemma pderiv_secondOrderTaylor_zero [Fintype σ] {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2) (i : σ) :
    pderiv i p = C (eval 0 (pderiv i p)) + ∑ j : σ, C (eval 0 (hessianMatrix p i j)) * X j := by
  classical
  conv_lhs => rw [eq_secondOrderTaylor_of_totalDegree_le_two hdeg 0, map_add, map_add,
    pderiv_C, zero_add]
  have hlin : pderiv i (∑ k : σ, C (eval 0 (pderiv k p)) * (X k - C ((0 : σ → ℝ) k))) =
      C (eval 0 (pderiv i p)) := by
    simp only [map_sum, Pi.zero_apply, map_zero, sub_zero, pderiv_C_mul, pderiv_X_eq_ite]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have hquad : pderiv i (C (1 / 2 : ℝ) * ∑ j : σ, ∑ k : σ,
        C (eval 0 (hessianMatrix p j k)) * (X j - C ((0 : σ → ℝ) j)) *
          (X k - C ((0 : σ → ℝ) k))) =
      ∑ j : σ, C (eval 0 (hessianMatrix p i j)) * X j := by
    simp only [Pi.zero_apply, map_zero, sub_zero, pderiv_C_mul, map_sum]
    have hterm : ∀ j k : σ,
        pderiv i (C (eval 0 (hessianMatrix p j k)) * X j * X k) =
          C (eval 0 (hessianMatrix p j k)) *
            ((if j = i then (1 : MvPolynomial σ ℝ) else 0) * X k +
              X j * (if k = i then 1 else 0)) := fun j k ↦ by
      rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X_eq_ite, pderiv_X_eq_ite]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ j : σ, ∑ k : σ, C (eval 0 (hessianMatrix p j k)) *
          ((if j = i then (1 : MvPolynomial σ ℝ) else 0) * X k) =
        ∑ k : σ, C (eval 0 (hessianMatrix p i k)) * X k := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    have hs2 : ∑ j : σ, ∑ k : σ, C (eval 0 (hessianMatrix p j k)) *
          (X j * (if k = i then (1 : MvPolynomial σ ℝ) else 0)) =
        ∑ j : σ, C (eval 0 (hessianMatrix p i j)) * X j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [hessianMatrix_apply, pderiv_comm]
    rw [hs1, hs2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← two_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num
  rw [hlin, hquad]

/-- Every globally nonnegative real multivariate polynomial of total degree at most `2` is a
bounded-degree sum of squares of half-degree at most `1`. -/
theorem isBoundedDegreeSOS_one_of_totalDegree_le_two_of_nonneg [Finite σ]
    {p : MvPolynomial σ ℝ} (hdeg : p.totalDegree ≤ 2) (hp : ∀ x : σ → ℝ, 0 ≤ eval x p) :
    IsBoundedDegreeSOS 1 p := by
  cases nonempty_fintype σ; classical
  let H : Matrix σ σ ℝ := (hessianMatrix p).map (eval 0)
  let g : σ → ℝ := fun i ↦ eval 0 (pderiv i p)
  have hH_symm : H.IsSymm := by
    ext i j
    simp only [H, Matrix.transpose_apply, Matrix.map_apply, hessianMatrix_apply, pderiv_comm]
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  have heval_smul : ∀ (v : σ → ℝ) (t : ℝ),
      eval (t • v) p =
        eval 0 p + t * dotProduct g v + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H *ᵥ v) := by
    intro v t; conv_lhs => rw [eq_secondOrderTaylor_of_totalDegree_le_two hdeg 0]
    simp only [map_add, map_sum, map_mul, map_sub, eval_C, eval_X, Pi.zero_apply, sub_zero,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, g, H,
      Matrix.map_apply]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hH_psd : H.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_herm fun v ↦ ?_
    rw [star_trivial]; by_contra! hlt
    let a : ℝ := -(1 / 2 : ℝ) * dotProduct v (H *ᵥ v)
    have ha : 0 < a := by dsimp [a]; linarith
    let b : ℝ := dotProduct g v; let c : ℝ := eval 0 p
    let t : ℝ := (|b| + |c| + 1) / a + 1
    have ht_pos : 0 < t := by positivity
    have hge1 : 1 ≤ t := by
      dsimp [t]; linarith [div_nonneg (by positivity : 0 ≤ |b| + |c| + 1) ha.le]
    have hmul : a * t = |b| + |c| + 1 + a := by
      dsimp [t]; rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one]
    have h1 : |b| * t ≤ (|b| + |c| + 1) * t :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) ht_pos.le
    have h2 : |c| ≤ |c| * t := le_mul_of_one_le_right (abs_nonneg c) hge1
    have h3 : (|b| + |c| + 1) * t ≤ a * t * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have hnonneg := hp (t • v); rw [heval_smul] at hnonneg
    have hEq : eval 0 p + t * dotProduct g v + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H *ᵥ v) =
        c + b * t - a * t ^ 2 := by dsimp [a, b, c]; ring
    rw [hEq] at hnonneg
    nlinarith [le_abs_self (b * t), neg_le_abs (b * t), abs_mul b t, abs_of_pos ht_pos,
      le_abs_self c]
  have hker_orth : ∀ v : σ → ℝ, H *ᵥ v = 0 → dotProduct g v = 0 := fun v hv ↦ by
    by_contra hne
    have hnonneg := hp ((-(eval 0 p + 1) / dotProduct g v) • v)
    rw [heval_smul, hv, dotProduct_zero, mul_zero, add_zero, div_mul_cancel₀ _ hne] at hnonneg
    linarith
  let T := Matrix.toEuclideanLin H
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm
  have hrange : WithLp.toLp 2 g ∈ LinearMap.range T := by
    rw [← hT_symm.adjoint_eq, ← LinearMap.orthogonal_ker, Submodule.mem_orthogonal]
    intro vE hvE; rw [LinearMap.mem_ker] at hvE
    have hHv : H *ᵥ vE.ofLp = 0 := by
      simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hvE
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact hker_orth vE.ofLp hHv
  obtain ⟨wE, hwE⟩ := hrange
  have hHw : H *ᵥ wE.ofLp = g := by
    simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hwE
  let z : σ → ℝ := -wE.ofLp
  have hHz : H *ᵥ z = -g := by dsimp [z]; rw [Matrix.mulVec_neg, hHw]
  have hz_grad : ∀ i : σ, eval z (pderiv i p) = 0 := fun i ↦ by
    rw [pderiv_secondOrderTaylor_zero hdeg i]
    have hzi : ∑ j : σ, H i j * z j = -g i := congrFun hHz i
    simp only [map_add, map_sum, map_mul, eval_C, eval_X]
    change g i + ∑ j : σ, H i j * z j = 0; linarith
  have hp_split : p = C (eval z p) + firstOrderRemainder p z := by
    simp [firstOrderRemainder_def, hz_grad]
  have hsos_conv : IsSOSConvex p :=
    isSOSConvex_of_hessianMatrix_eq_map_C (hessianMatrix_eq_map_C_of_totalDegree_le_two hdeg) hH_psd
  rw [hp_split]
  refine (isBoundedDegreeSOS_C 1 (hp z)).add ?_
  simpa only [mul_one] using hsos_conv.isBoundedDegreeSOS_firstOrderRemainder (by omega) z

/-- Affine line shift `i ↦ C (z i) + C t * (X i - C (z i))` parameterizing the segment from `z`
to `X`. -/
noncomputable def affShift (z : σ → ℝ) (t : ℝ) : σ → MvPolynomial σ ℝ :=
  fun i ↦ C (z i) + C t * (X i - C (z i))

/-- Definitional formula for `Optimization.SumOfSquares.affShift`. -/
theorem affShift_def (z : σ → ℝ) (t : ℝ) :
    affShift z t = fun i ↦ C (z i) + C t * (X i - C (z i)) := rfl

/-- Component evaluation formula for `Optimization.SumOfSquares.affShift`. -/
@[simp, grind =] lemma affShift_apply (z : σ → ℝ) (t : ℝ) (i : σ) :
    affShift z t i = C (z i) + C t * (X i - C (z i)) := rfl

/-- Pointwise evaluation of `Optimization.SumOfSquares.affShift` at `x : σ → ℝ`. -/
theorem eval_affShift (x z : σ → ℝ) (t : ℝ) (i : σ) :
    eval x (affShift z t i) = z i + t * (x i - z i) := by
  simp [affShift_apply]

/-- Pointwise evaluation of `aeval (affShift z t) p` equals evaluation of `p` at
`i ↦ z i + t * (x i - z i)`. -/
theorem eval_aeval_affShift (x z : σ → ℝ) (t : ℝ) (p : MvPolynomial σ ℝ) :
    eval x (aeval (affShift z t) p) = eval (fun i ↦ z i + t * (x i - z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Substitution along `Optimization.SumOfSquares.affShift z t` does not increase total degree. -/
theorem totalDegree_aeval_affShift_le (z : σ → ℝ) (t : ℝ) (p : MvPolynomial σ ℝ) :
    (aeval (affShift z t) p).totalDegree ≤ p.totalDegree := by
  classical
  have hlin : ∀ i : σ, (affShift z t i).totalDegree ≤ 1 := fun i ↦ by
    rw [affShift_apply]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp))
  have hp : aeval (affShift z t) p =
      ∑ s ∈ p.support, aeval (affShift z t) (monomial s (p.coeff s)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp]
  refine totalDegree_finset_sum_le p.support _ fun s hs ↦ ?_
  have hmon : aeval (affShift z t) (monomial s (p.coeff s)) =
      C (p.coeff s) * ∏ i ∈ s.support, (affShift z t i) ^ s i := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]; simp
  rw [hmon]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hprod : (∏ i ∈ s.support, (affShift z t i) ^ s i).totalDegree ≤
      ∑ i ∈ s.support, ((affShift z t i) ^ s i).totalDegree := by
    induction s.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  refine hprod.trans ?_
  calc ∑ i ∈ s.support, ((affShift z t i) ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (affShift z t i).totalDegree :=
        Finset.sum_le_sum fun _ _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hlin i)
    _ = s.degree := by simp only [mul_one]; rfl
    _ ≤ p.totalDegree := le_totalDegree hs

/-- **Quadratic Jensen-difference SOS certificate**: if `-g` is SOS-convex and
`g.totalDegree ≤ 2`, then for every `t ∈ [0, 1]` and `z : σ → ℝ`, the concavity gap
`aeval (affShift z t) g - (C t * g + C (1 - t) * C (eval z g))` lies in
`IsBoundedDegreeSOS 1`. -/
theorem isBoundedDegreeSOS_one_jensen_diff_of_totalDegree_le_two [Finite σ]
    {g : MvPolynomial σ ℝ} (hdeg : g.totalDegree ≤ 2) (hg : IsSOSConvex (-g))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : σ → ℝ) :
    IsBoundedDegreeSOS 1 (aeval (affShift z t) g - (C t * g + C (1 - t) * C (eval z g))) := by
  let q : MvPolynomial σ ℝ := aeval (affShift z t) g - (C t * g + C (1 - t) * C (eval z g))
  have hq_deg : q.totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans
      (max_le ((totalDegree_aeval_affShift_le z t g).trans hdeg) ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdeg)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_C]; omega)
  have hq_nonneg : ∀ x : σ → ℝ, 0 ≤ eval x q := fun x ↦ by
    have hconv := hg.convexOn.2 (Set.mem_univ x) (Set.mem_univ z) ht.1 (sub_nonneg.mpr ht.2)
      (by ring)
    have hpt : (fun i ↦ z i + t * (x i - z i)) = t • x + (1 - t) • z := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [q, map_sub, map_add, map_mul, eval_C, eval_aeval_affShift, hpt, map_neg,
      smul_eq_mul] at hconv ⊢
    linarith
  exact isBoundedDegreeSOS_one_of_totalDegree_le_two_of_nonneg hq_deg hq_nonneg

end BoundedDegreeMulAndQuadratics

/-! ### Gauss–Legendre cubature representation of `firstOrderRemainder` -/

section CubatureRemainder

variable {σ : Type*}

private lemma eval_betaIntegral {x : σ → ℝ} (R : Polynomial (MvPolynomial σ ℝ)) :
    eval x (betaIntegral R) = ∫ u in (0 : ℝ)..1, (1 - u) * (R.map (eval x)).eval u := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [betaIntegral_add, map_add, Polynomial.map_add, Polynomial.eval_add, mul_add]
    rw [hp, hq, intervalIntegral.integral_add]
    · exact ((continuous_const.sub continuous_id).mul
        (p.map (eval x)).continuous).intervalIntegrable 0 1
    · exact ((continuous_const.sub continuous_id).mul
        (q.map (eval x)).continuous).intervalIntegrable 0 1
  | monomial k a =>
    rw [betaIntegral_monomial, map_mul, eval_C, Polynomial.map_monomial]
    have hfun : (fun u : ℝ ↦ (1 - u) * (Polynomial.monomial k (eval x a)).eval u) =
        fun u : ℝ ↦ eval x a * (u ^ k - u ^ (k + 1)) := by
      ext u; rw [Polynomial.eval_monomial]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable 0 1)
        ((continuous_pow (k + 1)).intervalIntegrable 0 1),
      integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring

private lemma eval_map_lineSub (z x : σ → ℝ) (q : MvPolynomial σ ℝ) (u : ℝ) :
    ((lineSub z q).map (eval x)).eval u = eval x (aeval (affShift z u) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lineSub]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, aeval_X, eval_affShift]
    congr 1; simp [lineSub]

/-- **Positive Gauss–Legendre cubature of Helton–Nie remainders**: for any `p : MvPolynomial σ ℝ`
over finitely many variables (`[Fintype σ]`) and any basepoint `z : σ → ℝ`, the `(M + 1)`-point
Gauss–Legendre quadrature rule (`M = (p.totalDegree + 1) / 2`) yields nodes `t k ∈ (0, 1)` and
strictly positive weights `γ k > 0` representing `firstOrderRemainder p z` exactly as a weighted
sum of evaluated Hessian quadratic forms along `affShift z (t k)`. -/
theorem exists_positive_cubature_firstOrderRemainder [Fintype σ]
    (p : MvPolynomial σ ℝ) (z : σ → ℝ) :
    ∃ (s : ℕ) (t γ : Fin s → ℝ), 1 ≤ s ∧ (∀ k, t k ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ k, 0 < γ k) ∧
      firstOrderRemainder p z = ∑ k : Fin s, C (γ k * (1 - t k)) *
        ∑ i : σ, ∑ j : σ, (X i - C (z i)) * (X j - C (z j)) *
          aeval (affShift z (t k)) (hessianMatrix p i j) := by
  let M : ℕ := (p.totalDegree + 1) / 2
  refine ⟨M + 1, Quadrature.gaussLegendreUnitNodes M,
    (Quadrature.gaussLegendreUnitRule M).weights, Nat.succ_pos M,
    Quadrature.gaussLegendreUnitNodes_mem_Ioo M,
    Quadrature.isPositive_gaussLegendreUnitRule M, ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  have hrem_eq : firstOrderRemainder p z =
      betaIntegral (Polynomial.derivative (Polynomial.derivative (lineSub z p))) := by
    rw [betaIntegral_derivative_derivative, eval_one_lineSub, eval_zero_lineSub,
      eval_zero_derivative_lineSub, firstOrderRemainder_def]
  let Q := Polynomial.derivative (Polynomial.derivative (lineSub z p))
  have hQ_deg : Q.natDegree ≤ 2 * M := by
    have h0 := natDegree_lineSub_le z p
    have h1 := Polynomial.natDegree_derivative_le (lineSub z p)
    have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative (lineSub z p))
    dsimp [Q, M]; omega
  let r : Polynomial ℝ := (1 - Polynomial.X) * Q.map (eval x)
  have hr_deg : r.natDegree ≤ 2 * M + 1 := by
    have h1X : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hQmap : (Q.map (eval x)).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M r hr_deg
  have hr_eval : ∀ u : ℝ, r.eval u = (1 - u) * (Q.map (eval x)).eval u := fun u ↦ by simp [r]
  have hQ_eval : ∀ u : ℝ, (Q.map (eval x)).eval u =
      ∑ i : σ, ∑ j : σ, (x i - z i) * (x j - z j) *
        eval x (aeval (affShift z u) (hessianMatrix p i j)) := fun u ↦ by
    rw [show Q = ∑ i : σ, ∑ j : σ,
        lineSub z (hessianMatrix p i j) * Polynomial.C ((X i - C (z i)) * (X j - C (z j))) from
      second_derivative_lineSub z p, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      eval_map_lineSub]
    simp only [map_mul, map_sub, eval_X, eval_C]; ring
  rw [hrem_eq, eval_betaIntegral]
  have hr_int : (∫ u in (0 : ℝ)..1, (1 - u) * ((lineSub z p).derivative.derivative.map
      (eval x)).eval u) = ∫ u in (0 : ℝ)..1, r.eval u :=
    intervalIntegral.integral_congr fun u _ ↦ (hr_eval u).symm
  rw [hr_int, ← hexact, Quadrature.UnitRule.eval_apply]
  simp only [Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul, map_sum, map_mul, eval_C,
    map_sub, eval_X]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hr_eval, hQ_eval, mul_assoc]

end CubatureRemainder

/-! ### Archimedean ball and product-space quadratic modules -/

section ArchimedeanBallAndSum

/-- **Archimedean ball criterion**: if a quadratic module `M` on `MvPolynomial σ ℝ` in finitely
many variables (`[Fintype σ]`) contains `C R - ∑ i, X i ^ 2` for some `R : ℝ`, then `M` is
Archimedean. -/
theorem isArchimedeanQuadraticModule_of_sub_sum_sq_mem {σ : Type*} [Fintype σ]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule)
    {R : ℝ} (hR : C R - ∑ i : σ, X i ^ 2 ∈ M) : M.IsArchimedeanQuadraticModule := by
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hM, ⌈max R 0⌉₊, ?_⟩
  have hdiff_nonneg : 0 ≤ (⌈max R 0⌉₊ : ℝ) - R :=
    sub_nonneg.mpr ((le_max_left R 0).trans (Nat.le_ceil _))
  have hdiff_mem : C ((⌈max R 0⌉₊ : ℝ) - R) ∈ M :=
    (show (C ((⌈max R 0⌉₊ : ℝ) - R) : MvPolynomial σ ℝ) =
        C (Real.sqrt ((⌈max R 0⌉₊ : ℝ) - R)) ^ 2 by
      rw [← map_pow, Real.sq_sqrt hdiff_nonneg]) ▸ hM.sq_mem _
  have hrew : (⌈max R 0⌉₊ : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2 =
      (C R - ∑ i : σ, X i ^ 2) + C ((⌈max R 0⌉₊ : ℝ) - R) := by
    rw [← C_eq_natCast, map_sub]; ring
  exact hrew ▸ M.add_mem hR hdiff_mem

/-- **Product-space Archimedean lifting**: if `M₁` and `M₂` are Archimedean quadratic modules on
`MvPolynomial σ₁ ℝ` and `MvPolynomial σ₂ ℝ`, and `M` is a quadratic module on
`MvPolynomial (σ₁ ⊕ σ₂) ℝ` containing the coordinate embeddings of `M₁` and `M₂` under
`rename Sum.inl` and `rename Sum.inr`, then `M` is Archimedean. -/
theorem isArchimedeanQuadraticModule_sum_of_left_right {σ₁ σ₂ : Type*}
    {M₁ : AddSubmonoid (MvPolynomial σ₁ ℝ)} {M₂ : AddSubmonoid (MvPolynomial σ₂ ℝ)}
    {M : AddSubmonoid (MvPolynomial (σ₁ ⊕ σ₂) ℝ)}
    (hM₁ : M₁.IsArchimedeanQuadraticModule) (hM₂ : M₂.IsArchimedeanQuadraticModule)
    (hM : M.IsQuadraticModule)
    (h₁ : ∀ p ∈ M₁, rename Sum.inl p ∈ M) (h₂ : ∀ q ∈ M₂, rename Sum.inr q ∈ M) :
    M.IsArchimedeanQuadraticModule := by
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun i ↦ ?_⟩
  rcases i with i₁ | i₂
  · obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp hM₁).2 i₁
    exact ⟨N, by simpa only [map_sub, map_natCast, map_pow, rename_X] using h₁ _ hN⟩
  · obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp hM₂).2 i₂
    exact ⟨N, by simpa only [map_sub, map_natCast, map_pow, rename_X] using h₂ _ hN⟩

/-- **Product basic closed locus**: a point `z : σ₁ ⊕ σ₂ → ℝ` belongs to the basic closed locus of
`(rename Sum.inl '' G₁) ∪ (rename Sum.inr '' G₂)` if and only if its restrictions `z ∘ Sum.inl`
and `z ∘ Sum.inr` belong to `basicClosedSet G₁` and `basicClosedSet G₂` respectively. -/
theorem mem_basicClosedSet_sum_iff {σ₁ σ₂ : Type*}
    {G₁ : Set (MvPolynomial σ₁ ℝ)} {G₂ : Set (MvPolynomial σ₂ ℝ)} {z : σ₁ ⊕ σ₂ → ℝ} :
    z ∈ basicClosedSet ((rename Sum.inl '' G₁) ∪ (rename Sum.inr '' G₂)) ↔
      (z ∘ Sum.inl) ∈ basicClosedSet G₁ ∧ (z ∘ Sum.inr) ∈ basicClosedSet G₂ := by
  simp only [basicClosedSet_union, Set.mem_inter_iff, mem_basicClosedSet_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, eval_rename]

end ArchimedeanBallAndSum

/-! ### Matrix quadratic modules and Putinar's Matrix Positivstellensatz -/

section MatrixQuadraticModule

variable {σ ι : Type*}

/-- Alternative column-factorization characterization of `IsSOSMatrix`: `M` is an SOS matrix if
and only if `M = L * Lᵀ` for some `r : ℕ` and `L : Matrix ι (Fin r) (MvPolynomial σ ℝ)`. -/
theorem isSOSMatrix_iff_exists_mul_transpose {M : Matrix ι ι (MvPolynomial σ ℝ)} :
    IsSOSMatrix M ↔ ∃ (r : ℕ) (L : Matrix ι (Fin r) (MvPolynomial σ ℝ)), M = L * Lᵀ := by
  rw [isSOSMatrix_iff]
  exact ⟨fun ⟨r, V, hV⟩ ↦ ⟨r, Vᵀ, by simpa only [Matrix.transpose_transpose] using hV⟩,
    fun ⟨r, L, hL⟩ ↦ ⟨r, Lᵀ, by simpa only [Matrix.transpose_transpose] using hL⟩⟩

/-- Scaling an SOS polynomial matrix by a square `a ^ 2` yields an SOS polynomial matrix. -/
theorem IsSOSMatrix.smul_sq (a : MvPolynomial σ ℝ) {S : Matrix ι ι (MvPolynomial σ ℝ)}
    (hS : IsSOSMatrix S) : IsSOSMatrix (a ^ 2 • S) := by
  obtain ⟨s, V, rfl⟩ := hS
  refine ⟨s, a • V, Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scaling an SOS polynomial matrix by a sum-of-squares polynomial `s` (`IsSumSq s`) yields an
SOS polynomial matrix. -/
theorem IsSOSMatrix.smul_isSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s)
    {S : Matrix ι ι (MvPolynomial σ ℝ)} (hS : IsSOSMatrix S) : IsSOSMatrix (s • S) := by
  induction hs with
  | zero => simpa only [zero_smul] using isSOSMatrix_zero
  | sq_add a _ ih => rw [add_smul, ← sq]; exact (hS.smul_sq a).add ih

/-- Any rank-one outer product `Matrix.vecMulVec v v` of a polynomial vector `v` is an SOS
polynomial matrix. -/
theorem isSOSMatrix_vecMulVec_self (v : ι → MvPolynomial σ ℝ) :
    IsSOSMatrix (Matrix.vecMulVec v v) := by
  refine ⟨1, Matrix.of fun _ j ↦ v j, Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_one]

/-- Over a finite index type `[Finite ι]`, the identity polynomial matrix `1` is an SOS matrix. -/
theorem isSOSMatrix_one [Finite ι] [DecidableEq ι] :
    IsSOSMatrix (1 : Matrix ι ι (MvPolynomial σ ℝ)) := by
  have h1 : (1 : Matrix ι ι (MvPolynomial σ ℝ)) =
      (1 : Matrix ι ι ℝ).map (C : ℝ →+* MvPolynomial σ ℝ) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1]
  exact isSOSMatrix_map_C_of_posSemidef Matrix.PosSemidef.one

private lemma isSOSMatrix_transpose_mul_self [Fintype ι]
    (W : Matrix ι ι (MvPolynomial σ ℝ)) : IsSOSMatrix (Wᵀ * W) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, W.submatrix e.symm id, Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

/-- A symmetric polynomial matrix `H : Matrix ι ι (MvPolynomial σ ℝ)` belongs to the *matrix
quadratic module* `MemMatrixQuadraticModule M H` generated by `M : AddSubmonoid (MvPolynomial σ ℝ)`
if `H = ∑ r, p r • S r` for finitely many `p r ∈ M` and SOS polynomial matrices `S r`. -/
def MemMatrixQuadraticModule (M : AddSubmonoid (MvPolynomial σ ℝ))
    (H : Matrix ι ι (MvPolynomial σ ℝ)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → MvPolynomial σ ℝ) (S : Fin k → Matrix ι ι (MvPolynomial σ ℝ)),
    (∀ r, p r ∈ M) ∧ (∀ r, IsSOSMatrix (S r)) ∧ H = ∑ r, p r • S r

/-- Definitional formula for `Optimization.SumOfSquares.MemMatrixQuadraticModule`. -/
theorem memMatrixQuadraticModule_def (M : AddSubmonoid (MvPolynomial σ ℝ))
    (H : Matrix ι ι (MvPolynomial σ ℝ)) :
    MemMatrixQuadraticModule M H =
      (∃ (k : ℕ) (p : Fin k → MvPolynomial σ ℝ) (S : Fin k → Matrix ι ι (MvPolynomial σ ℝ)),
        (∀ r, p r ∈ M) ∧ (∀ r, IsSOSMatrix (S r)) ∧ H = ∑ r, p r • S r) := rfl

/-- Characterization of `Optimization.SumOfSquares.MemMatrixQuadraticModule`. -/
@[simp, grind =] theorem memMatrixQuadraticModule_iff
    {M : AddSubmonoid (MvPolynomial σ ℝ)} {H : Matrix ι ι (MvPolynomial σ ℝ)} :
    MemMatrixQuadraticModule M H ↔
      ∃ (k : ℕ) (p : Fin k → MvPolynomial σ ℝ) (S : Fin k → Matrix ι ι (MvPolynomial σ ℝ)),
        (∀ r, p r ∈ M) ∧ (∀ r, IsSOSMatrix (S r)) ∧ H = ∑ r, p r • S r := Iff.rfl

/-- The zero matrix belongs to every matrix quadratic module. -/
theorem memMatrixQuadraticModule_zero (M : AddSubmonoid (MvPolynomial σ ℝ)) :
    MemMatrixQuadraticModule M (0 : Matrix ι ι (MvPolynomial σ ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, by simp⟩

/-- Matrix quadratic modules are closed under addition. -/
theorem MemMatrixQuadraticModule.add {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {H₁ H₂ : Matrix ι ι (MvPolynomial σ ℝ)}
    (h₁ : MemMatrixQuadraticModule M H₁) (h₂ : MemMatrixQuadraticModule M H₂) :
    MemMatrixQuadraticModule M (H₁ + H₂) := by
  obtain ⟨k₁, p₁, S₁, hp₁, hS₁, rfl⟩ := h₁
  obtain ⟨k₂, p₂, S₂, hp₂, hS₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.addCases p₁ p₂, Fin.addCases S₁ S₂, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · simpa only [Fin.addCases_left] using hp₁ i
    · simpa only [Fin.addCases_right] using hp₂ i
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · simpa only [Fin.addCases_left] using hS₁ i
    · simpa only [Fin.addCases_right] using hS₂ i
  · rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by simp

/-- Finite sums of elements of a matrix quadratic module remain in the matrix quadratic module. -/
theorem MemMatrixQuadraticModule.sum {κ : Type*} {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {s : Finset κ} {f : κ → Matrix ι ι (MvPolynomial σ ℝ)}
    (hf : ∀ a ∈ s, MemMatrixQuadraticModule M (f a)) :
    MemMatrixQuadraticModule M (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using memMatrixQuadraticModule_zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Scaling a member of a matrix quadratic module by a nonnegative real number preserves
membership. -/
theorem MemMatrixQuadraticModule.smul_nonneg {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {c : ℝ} (hc : 0 ≤ c) {H : Matrix ι ι (MvPolynomial σ ℝ)}
    (hH : MemMatrixQuadraticModule M H) : MemMatrixQuadraticModule M (c • H) := by
  obtain ⟨k, p, S, hp, hS, rfl⟩ := hH
  refine ⟨k, p, fun r ↦ c • S r, hp, fun r ↦ (hS r).smul hc, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, smul_eq_C_mul]; ring

/-- Any product `m • S` of `m ∈ M` and an SOS matrix `S` belongs to `MemMatrixQuadraticModule M`. -/
theorem MemMatrixQuadraticModule.smul_mem {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {m : MvPolynomial σ ℝ} (hm : m ∈ M) {S : Matrix ι ι (MvPolynomial σ ℝ)}
    (hS : IsSOSMatrix S) : MemMatrixQuadraticModule M (m • S) :=
  ⟨1, fun _ ↦ m, fun _ ↦ S, fun _ ↦ hm, fun _ ↦ hS, by simp⟩

/-- Every SOS polynomial matrix belongs to `MemMatrixQuadraticModule M` whenever `M` is a quadratic
module. -/
theorem MemMatrixQuadraticModule.of_isSOSMatrix {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) {S : Matrix ι ι (MvPolynomial σ ℝ)} (hS : IsSOSMatrix S) :
    MemMatrixQuadraticModule M S := by
  simpa only [one_smul] using MemMatrixQuadraticModule.smul_mem hM.one_mem hS

/-- When `M` is a quadratic module, `MemMatrixQuadraticModule M` is closed under scaling by any
sum-of-squares polynomial `s` (`IsSumSq s`). -/
theorem MemMatrixQuadraticModule.smul_isSumSq {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) {s : MvPolynomial σ ℝ} (hs : IsSumSq s)
    {H : Matrix ι ι (MvPolynomial σ ℝ)} (hH : MemMatrixQuadraticModule M H) :
    MemMatrixQuadraticModule M (s • H) := by
  obtain ⟨k, p, S, hp, hS, rfl⟩ := hH
  refine ⟨k, fun r ↦ s * p r, S, fun r ↦ hM.isSumSq_mul_mem hs (hp r), hS, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]

/-- Every matrix in a matrix quadratic module is symmetric. -/
theorem MemMatrixQuadraticModule.isSymm {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {H : Matrix ι ι (MvPolynomial σ ℝ)} (hH : MemMatrixQuadraticModule M H) : H.IsSymm := by
  obtain ⟨k, p, S, -, hS, rfl⟩ := hH
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsym := congrFun (congrFun (hS r).isSymm i) j
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]

/-- Every matrix in `MemMatrixQuadraticModule M` evaluates to a positive semidefinite matrix at
every point of `basicClosedSet (M : Set _)`. -/
theorem MemMatrixQuadraticModule.posSemidef_eval [Finite ι]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} {H : Matrix ι ι (MvPolynomial σ ℝ)}
    (hH : MemMatrixQuadraticModule M H)
    {x : σ → ℝ} (hx : x ∈ basicClosedSet (M : Set (MvPolynomial σ ℝ))) :
    (H.map (eval x)).PosSemidef := by
  cases nonempty_fintype ι
  obtain ⟨k, p, S, hp, hS, rfl⟩ := hH
  have hmap : (∑ r : Fin k, p r • S r).map (eval x) =
      ∑ r : Fin k, (eval x (p r)) • ((S r).map (eval x)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul]
  rw [hmap]
  exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
    ((hS r).posSemidef_eval x).smul (hx (p r) (hp r))

/-- Explicit finite-generator matrix SOS module `S₀ + ∑ j, g j • S j` associated to a family
`g : J → MvPolynomial σ ℝ`. -/
def IsMatrixSOSModule {J : Type*} [Fintype J] (g : J → MvPolynomial σ ℝ)
    (H : Matrix ι ι (MvPolynomial σ ℝ)) : Prop :=
  ∃ (S₀ : Matrix ι ι (MvPolynomial σ ℝ)) (S : J → Matrix ι ι (MvPolynomial σ ℝ)),
    IsSOSMatrix S₀ ∧ (∀ j, IsSOSMatrix (S j)) ∧ H = S₀ + ∑ j, g j • S j

/-- Definitional formula for `Optimization.SumOfSquares.IsMatrixSOSModule`. -/
theorem isMatrixSOSModule_def {J : Type*} [Fintype J] (g : J → MvPolynomial σ ℝ)
    (H : Matrix ι ι (MvPolynomial σ ℝ)) :
    IsMatrixSOSModule g H =
      (∃ (S₀ : Matrix ι ι (MvPolynomial σ ℝ)) (S : J → Matrix ι ι (MvPolynomial σ ℝ)),
        IsSOSMatrix S₀ ∧ (∀ j, IsSOSMatrix (S j)) ∧ H = S₀ + ∑ j, g j • S j) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsMatrixSOSModule`. -/
@[simp, grind =] theorem isMatrixSOSModule_iff {J : Type*} [Fintype J]
    {g : J → MvPolynomial σ ℝ} {H : Matrix ι ι (MvPolynomial σ ℝ)} :
    IsMatrixSOSModule g H ↔
      ∃ (S₀ : Matrix ι ι (MvPolynomial σ ℝ)) (S : J → Matrix ι ι (MvPolynomial σ ℝ)),
        IsSOSMatrix S₀ ∧ (∀ j, IsSOSMatrix (S j)) ∧ H = S₀ + ∑ j, g j • S j := Iff.rfl

/-- For a finite generator family `g : J → MvPolynomial σ ℝ`, membership in the matrix quadratic
module generated by `AddSubmonoid.quadraticModuleClosure (Set.range g)` coincides with
`IsMatrixSOSModule g`. -/
theorem memMatrixQuadraticModule_quadraticModuleClosure_iff {J : Type*} [Fintype J]
    (g : J → MvPolynomial σ ℝ) (H : Matrix ι ι (MvPolynomial σ ℝ)) :
    MemMatrixQuadraticModule (AddSubmonoid.quadraticModuleClosure (Set.range g)) H ↔
      IsMatrixSOSModule g H := by
  classical
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
  · let Mrep : AddSubmonoid (MvPolynomial σ ℝ) :=
      { carrier := {p | ∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ),
          IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧ p = s₀ + ∑ j : J, s j * g j}
        zero_mem' := ⟨0, fun _ ↦ 0, .zero, fun _ ↦ .zero, by simp⟩
        add_mem' := fun {p q} ⟨a₀, a, ha₀, ha, hp⟩ ⟨b₀, b, hb₀, hb, hq⟩ ↦
          ⟨a₀ + b₀, fun j ↦ a j + b j, ha₀.add hb₀, fun j ↦ (ha j).add (hb j), by
            simp only [hp, hq, add_mul, Finset.sum_add_distrib]; ring⟩ }
    have hMrep_qm : Mrep.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, fun _ ↦ 0, .one, fun _ ↦ .zero, by simp⟩,
        fun a p ⟨s₀, s, hs₀, hs, hp⟩ ↦
          ⟨a ^ 2 * s₀, fun j ↦ a ^ 2 * s j, (IsSquare.sq a).isSumSq.mul hs₀,
            fun j ↦ (IsSquare.sq a).isSumSq.mul (hs j), by
            rw [hp, mul_add, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring⟩⟩
    have hle : AddSubmonoid.quadraticModuleClosure (Set.range g) ≤ Mrep := by
      rw [AddSubmonoid.quadraticModuleClosure_le_iff hMrep_qm]
      rintro _ ⟨j₀, rfl⟩
      refine ⟨0, fun j ↦ if j = j₀ then 1 else 0, .zero, fun j ↦ ?_, by simp⟩
      dsimp only; split_ifs <;> [exact .one; exact .zero]
    obtain ⟨k, p, T, hp, hT, rfl⟩ := hH
    have hdecomp : ∀ r : Fin k, ∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ),
        IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧ p r = s₀ + ∑ j : J, s j * g j := fun r ↦ hle (hp r)
    choose s₀ s hs₀ hs hp_eq using hdecomp
    refine ⟨∑ r : Fin k, s₀ r • T r, fun j ↦ ∑ r : Fin k, s r j • T r,
      IsSOSMatrix.sum fun r _ ↦ (hT r).smul_isSumSq (hs₀ r),
      fun j ↦ IsSOSMatrix.sum fun r _ ↦ (hT r).smul_isSumSq (hs r j), ?_⟩
    have hterm : ∀ r : Fin k, p r • T r = s₀ r • T r + ∑ j : J, g j • (s r j • T r) := fun r ↦ by
      rw [hp_eq r, add_smul, Finset.sum_smul]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm (s r j) (g j)]
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.smul_sum]
  · obtain ⟨S₀, S, hS₀, hS, rfl⟩ := hH
    exact (MemMatrixQuadraticModule.of_isSOSMatrix
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _) hS₀).add
      (MemMatrixQuadraticModule.sum fun j _ ↦ MemMatrixQuadraticModule.smul_mem
        (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_range_self j)) (hS j))

/-- A symmetric real matrix `A` satisfying `(A - μ • 1).PosSemidef` for some `μ > 0` is
positive definite. -/
theorem posDef_of_sub_smul_one_posSemidef [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ) (hA : (A - μ • 1).PosSemidef) : A.PosDef := by
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hμ)

private lemma memMatrixQuadraticModule_of_diag_dominant [Fintype ι]
    {M : AddSubmonoid (MvPolynomial σ ℝ)}
    {E : Matrix ι ι (MvPolynomial σ ℝ)} (hE_symm : E.IsSymm) {C₀ : ℝ}
    (hplus : ∀ i j : ι, i ≠ j → C (1 / 4 : ℝ) * (C C₀ + E i j) ∈ M)
    (hminus : ∀ i j : ι, i ≠ j → C (1 / 4 : ℝ) * (C C₀ - E i j) ∈ M)
    (hdiag : ∀ i : ι, E i i - C (((Fintype.card ι - 1 : ℕ) : ℝ) * C₀) ∈ M) :
    MemMatrixQuadraticModule M E := by
  classical
  let e : ι → ι → MvPolynomial σ ℝ := fun i ↦ Pi.single i 1
  let Spos (i j : ι) := Matrix.vecMulVec (e i + e j) (e i + e j)
  let Sneg (i j : ι) := Matrix.vecMulVec (e i - e j) (e i - e j)
  let D (i : ι) := Matrix.vecMulVec (e i) (e i)
  have hvec_add : ∀ u v : ι → MvPolynomial σ ℝ,
      Matrix.vecMulVec (u + v) (u + v) =
        Matrix.vecMulVec u u + Matrix.vecMulVec v v +
          (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := fun u v ↦
    Matrix.ext fun a b ↦ by simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply]; ring
  have hvec_sub : ∀ u v : ι → MvPolynomial σ ℝ,
      Matrix.vecMulVec (u - v) (u - v) =
        Matrix.vecMulVec u u + Matrix.vecMulVec v v -
          (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := fun u v ↦
    Matrix.ext fun a b ↦ by
      simp only [Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply]; ring
  have hD_single : ∀ i : ι, D i = Matrix.single i i (1 : MvPolynomial σ ℝ) := fun i ↦
    (Matrix.single_eq_single_vecMulVec_single i i).symm
  have huv : ∀ i j : ι, Matrix.vecMulVec (e i) (e j) =
      Matrix.single i j (1 : MvPolynomial σ ℝ) := fun i j ↦
    (Matrix.single_eq_single_vecMulVec_single i j).symm
  have h14 : (C (1 / 4 : ℝ) : MvPolynomial σ ℝ) * 2 = C (1 / 2 : ℝ) := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have h12 : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hmod : ∀ (p q : MvPolynomial σ ℝ) (u v : Matrix ι ι (MvPolynomial σ ℝ)),
      p • (u + v) + q • (u - v) = (p + q) • u + (p - q) • v := fun p q u v ↦ by
    simp only [smul_add, smul_sub, add_smul, sub_smul]; abel
  have hpair : ∀ i j : ι,
      (C (1 / 4 : ℝ) * (C C₀ + E i j)) • Spos i j + (C (1 / 4 : ℝ) * (C C₀ - E i j)) • Sneg i j =
        (C (1 / 2 : ℝ) * C C₀) •
          (Matrix.single i i (1 : MvPolynomial σ ℝ) + Matrix.single j j 1) +
        (C (1 / 2 : ℝ) * E i j) •
          (Matrix.single i j (1 : MvPolynomial σ ℝ) + Matrix.single j i 1) := fun i j ↦ by
    dsimp [Spos, Sneg]
    rw [hvec_add, hvec_sub, huv i i, huv j j, huv i j, huv j i, hmod]
    have hsum : C (1 / 4 : ℝ) * (C C₀ + E i j) + C (1 / 4 : ℝ) * (C C₀ - E i j) =
        C (1 / 2 : ℝ) * C C₀ := by
      calc C (1 / 4 : ℝ) * (C C₀ + E i j) + C (1 / 4 : ℝ) * (C C₀ - E i j)
          = (C (1 / 4 : ℝ) * 2) * C C₀ := by ring
        _ = C (1 / 2 : ℝ) * C C₀ := by rw [h14]
    have hdiff : C (1 / 4 : ℝ) * (C C₀ + E i j) - C (1 / 4 : ℝ) * (C C₀ - E i j) =
        C (1 / 2 : ℝ) * E i j := by
      calc C (1 / 4 : ℝ) * (C C₀ + E i j) - C (1 / 4 : ℝ) * (C C₀ - E i j)
          = (C (1 / 4 : ℝ) * 2) * E i j := by ring
        _ = C (1 / 2 : ℝ) * E i j := by rw [h14]
    rw [hsum, hdiff]
  have hswap_erase : ∀ (f : ι → ι → Matrix ι ι (MvPolynomial σ ℝ)),
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f j i := fun f ↦ by
    have hrew : ∀ (g : ι → ι → Matrix ι ι (MvPolynomial σ ℝ)) (i : ι),
        ∑ j ∈ Finset.univ.erase i, g i j = ∑ j : ι, if j = i then 0 else g i j := fun g i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.mem_erase.mp hj).1).symm
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
  have hdiag_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (C (1 / 2 : ℝ) * C C₀ : MvPolynomial σ ℝ) •
          (Matrix.single i i (1 : MvPolynomial σ ℝ) + Matrix.single j j 1) =
      ∑ i : ι, (C (((Fintype.card ι - 1 : ℕ) : ℝ) * C₀) : MvPolynomial σ ℝ) •
        Matrix.single i i (1 : MvPolynomial σ ℝ) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [hswap_erase (fun _ j ↦
      (C (1 / 2 : ℝ) * C C₀ : MvPolynomial σ ℝ) • Matrix.single j j (1 : MvPolynomial σ ℝ))]
    simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul (MvPolynomial σ ℝ), smul_smul, ← add_smul]
    congr 1
    rw [← two_mul, ← C_eq_natCast, ← map_ofNat C 2, ← map_mul, ← map_mul, ← map_mul]
    congr 1; ring
  have hoff_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (C (1 / 2 : ℝ) * E i j) • (Matrix.single i j (1 : MvPolynomial σ ℝ) + Matrix.single j i 1) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, E i j • Matrix.single i j 1 := by
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [hswap_erase (fun i j ↦ (C (1 / 2 : ℝ) * E i j) • Matrix.single j i (1 : MvPolynomial σ ℝ))]
    have hsym_eq : ∀ i j : ι, E j i = E i j := fun i j ↦ by
      have h := congrFun (congrFun hE_symm j) i
      simp only [Matrix.transpose_apply] at h; exact h.symm
    simp_rw [hsym_eq, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    calc C (1 / 2 : ℝ) * E i j + C (1 / 2 : ℝ) * E i j
        = (C (1 / 2 : ℝ) * 2) * E i j := by ring
      _ = E i j := by rw [h12, one_mul]
  have heq : E =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((C (1 / 4 : ℝ) * (C C₀ + E i j)) • Spos i j +
          (C (1 / 4 : ℝ) * (C C₀ - E i j)) • Sneg i j)) +
      ∑ i : ι, (E i i - C (((Fintype.card ι - 1 : ℕ) : ℝ) * C₀)) • D i := by
    simp_rw [hpair, Finset.sum_add_distrib, hdiag_sum, hoff_sum, hD_single]
    have hdiag_cancel :
        ∑ i : ι, (C (((Fintype.card ι - 1 : ℕ) : ℝ) * C₀) : MvPolynomial σ ℝ) •
            Matrix.single i i (1 : MvPolynomial σ ℝ) +
          ∑ i : ι, (E i i - C (((Fintype.card ι - 1 : ℕ) : ℝ) * C₀)) •
            Matrix.single i i 1 =
        ∑ i : ι, E i i • Matrix.single i i 1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; congr 1; ring
    rw [add_right_comm, hdiag_cancel, add_comm]
    conv_lhs => rw [Matrix.matrix_eq_sum_single E]
    have hsplit : ∀ i : ι, ∑ j : ι, Matrix.single i j (E i j) =
        E i i • Matrix.single i i 1 + ∑ j ∈ Finset.univ.erase i, E i j • Matrix.single i j 1 :=
      fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [Matrix.smul_single, smul_eq_mul, mul_one]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp_rw [hsplit, Finset.sum_add_distrib]; abel
  rw [heq]
  refine (MemMatrixQuadraticModule.sum fun i _ ↦
    MemMatrixQuadraticModule.sum fun j hj ↦ ?_).add (MemMatrixQuadraticModule.sum fun i _ ↦ ?_)
  · have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact (MemMatrixQuadraticModule.smul_mem (hplus i j hne) (isSOSMatrix_vecMulVec_self _)).add
      (MemMatrixQuadraticModule.smul_mem (hminus i j hne) (isSOSMatrix_vecMulVec_self _))
  · exact MemMatrixQuadraticModule.smul_mem (hdiag i) (isSOSMatrix_vecMulVec_self _)

private lemma exists_pos_sub_smul_one_posSemidef_on_compact [Finite σ] [Finite ι] [DecidableEq ι]
    [Nonempty ι] {K : Set (σ → ℝ)} (hK_compact : IsCompact K) (hK_ne : K.Nonempty)
    {H : Matrix ι ι (MvPolynomial σ ℝ)} (hH_symm : H.IsSymm)
    (hH_pos : ∀ x ∈ K, (H.map (eval x)).PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ K, (H.map (eval x) - μ • 1).PosSemidef := by
  cases nonempty_fintype σ; cases nonempty_fintype ι
  let S : Set (ι → ℝ) := {y : ι → ℝ | ∑ i : ι, y i ^ 2 = 1}
  have hS_closed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := fun y hy i _ ↦ by
    have hsq : y i ^ 2 ≤ ∑ j : ι, y j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hy] at hsq; exact abs_le_of_sq_le_sq' (by nlinarith) zero_le_one
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hS_closed hS_sub
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS_ne : S.Nonempty := ⟨Pi.single i₀ (1 : ℝ), by
    dsimp [S]
    rw [Finset.sum_eq_single i₀ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp⟩
  let q : (σ → ℝ) × (ι → ℝ) → ℝ := fun z ↦ dotProduct z.2 ((H.map (eval z.1)) *ᵥ z.2)
  have hq_cont : Continuous q := by
    have hev : ∀ i j : ι, Continuous fun z : (σ → ℝ) × (ι → ℝ) ↦ eval z.1 (H i j) :=
      fun i j ↦ (continuous_eval (H i j)).comp continuous_fst
    dsimp [q, dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨⟨x₀, y₀⟩, hx₀y₀, hmin⟩ :=
    (hK_compact.prod hS_compact).exists_isMinOn (hK_ne.prod hS_ne) hq_cont.continuousOn
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by have h1 := hx₀y₀.2; simp [S, h0] at h1
  have hμ₀_pos : 0 < q (x₀, y₀) := by
    simpa only [q, star_trivial] using (hH_pos x₀ hx₀y₀.1).dotProduct_mulVec_pos hy₀_ne
  refine ⟨q (x₀, y₀) / 2, half_pos hμ₀_pos, fun x hx ↦ ?_⟩
  have hsym_x : (H.map (eval x) - (q (x₀, y₀) / 2) • 1).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; refine Matrix.ext fun i j ↦ ?_
    have hsym := congrFun (congrFun hH_symm i) j; simp only [Matrix.transpose_apply] at hsym
    by_cases hij : i = j <;> [subst hij; simp [hij, Ne.symm hij, hsym]]; simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym_x fun y ↦ ?_
  rw [star_trivial]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · let r : ℝ := Real.sqrt (∑ i : ι, y i ^ 2)
    have hr_sq : r ^ 2 = ∑ i : ι, y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
      by_contra! hle
      have h0 : ∑ i : ι, y i ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact hy0 (funext fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))))
    let u : ι → ℝ := r⁻¹ • y
    have huS : u ∈ S := by
      dsimp [S, u]
      have hsum : ∑ i : ι, (r⁻¹ * y i) ^ 2 = r⁻¹ ^ 2 * ∑ i : ι, y i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum, ← hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
    have hle : q (x₀, y₀) ≤ q (x, u) := hmin ⟨hx, huS⟩
    have hquad_u : q (x, u) = r⁻¹ ^ 2 * dotProduct y ((H.map (eval x)) *ᵥ y) := by
      simp only [q, u, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul, smul_dotProduct]; ring
    have hquad_y : q (x₀, y₀) * r ^ 2 ≤ dotProduct y ((H.map (eval x)) *ᵥ y) := by
      rw [hquad_u] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg r)
      have hinv : r⁻¹ ^ 2 * dotProduct y ((H.map (eval x)) *ᵥ y) * r ^ 2 =
          dotProduct y ((H.map (eval x)) *ᵥ y) := by field_simp [hr_pos.ne']
      rwa [hinv] at hmul
    have hyy : dotProduct y y = r ^ 2 := by rw [hr_sq]; simp only [dotProduct, sq]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hyy]
    nlinarith [sq_nonneg r]

private lemma entry_abs_sub_lt_of_poly_approx [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ B δ : ℝ} (hμ : 0 < μ) (hδ1 : δ ≤ 1)
    (hδ2 : δ ≤ μ / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) *
      (2 * Real.sqrt B + 1)))
    {p : Polynomial ℝ} (hp : ∀ t ∈ Set.Icc 0 B, |p.eval t - Real.sqrt t| < δ)
    {Hx Ax : Matrix ι ι ℝ} (hHx : Ax = Hx - μ • 1) (hAx_psd : Ax.PosSemidef)
    (hAx_tr : Ax.trace ≤ B) (Wx : Matrix ι ι ℝ) (hWx_symm : Wxᵀ = Wx)
    (hWx : Wx = Polynomial.aeval Ax p) (i j : ι) :
    |((Hx - Wxᵀ * Wx) - μ • 1) i j| < μ / (4 * ((Fintype.card ι : ℝ) + 1)) := by
  let m : ℕ := Fintype.card ι
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let C₀ : ℝ := μ / (4 * ((m : ℝ) + 1))
  have hC₀_pos : 0 < C₀ := by positivity
  have hAx_herm : Ax.IsHermitian := hAx_psd.isHermitian
  let U : Matrix ι ι ℝ := (hAx_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hAx_herm.eigenvalues
  have hlam_mem : ∀ k : ι, lam k ∈ Set.Icc 0 B := fun k ↦
    ⟨hAx_psd.eigenvalues_nonneg k,
      (Finset.single_le_sum (fun l _ ↦ hAx_psd.eigenvalues_nonneg l) (Finset.mem_univ k)).trans
        (hAx_herm.trace_eq_sum_eigenvalues.symm ▸ hAx_tr)⟩
  have hdiag_aeval : ∀ q : Polynomial ℝ,
      Polynomial.aeval (Matrix.diagonal lam) q = Matrix.diagonal fun k ↦ q.eval (lam k) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, Matrix.diagonal_add]
    | monomial n c =>
      refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow, hab]
  have hW_eval : Wx = Unitary.conjStarAlgAut ℝ _ hAx_herm.eigenvectorUnitary
      (Matrix.diagonal fun k ↦ p.eval (lam k)) := by
    rw [hWx]; conv_lhs => rw [hAx_herm.spectral_theorem]
    rw [Polynomial.aeval_algHom_apply]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, lam] at *
    rw [hdiag_aeval p]
  have hWW_eval : Wxᵀ * Wx = Unitary.conjStarAlgAut ℝ _ hAx_herm.eigenvectorUnitary
      (Matrix.diagonal fun k ↦ (p.eval (lam k)) ^ 2) := by
    rw [hWx_symm, hW_eval, ← sq, ← map_pow]; congr 1
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b <;> simp [Matrix.diagonal_pow, hab]
  have hdiff_eq : (Hx - Wxᵀ * Wx) - μ • 1 =
      U * Matrix.diagonal (fun k ↦ lam k - (p.eval (lam k)) ^ 2) * star U := by
    rw [show (Hx - Wxᵀ * Wx) - μ • 1 = Ax - Wxᵀ * Wx by rw [hHx]; abel, hWW_eval]
    conv_lhs => arg 1; rw [hAx_herm.spectral_theorem]
    rw [← map_sub, Unitary.conjStarAlgAut_apply]; congr 2
    refine Matrix.ext fun a b ↦ ?_; by_cases hab : a = b <;> simp [lam, hab]
  let d : ι → ℝ := fun k ↦ lam k - (p.eval (lam k)) ^ 2
  have hd_bound : ∀ k : ι, |d k| < C₀ / (m : ℝ) := fun k ↦ by
    have hlam_k := hlam_mem k; have hpk := hp (lam k) hlam_k
    have hsum_abs : |Real.sqrt (lam k) + p.eval (lam k)| ≤ 2 * Real.sqrt B + 1 := by
      have hsqrt_le : 2 * Real.sqrt (lam k) ≤ 2 * Real.sqrt B :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_k.2) zero_le_two
      calc |Real.sqrt (lam k) + p.eval (lam k)|
          = |2 * Real.sqrt (lam k) + (p.eval (lam k) - Real.sqrt (lam k))| := by ring_nf
        _ ≤ |2 * Real.sqrt (lam k)| + |p.eval (lam k) - Real.sqrt (lam k)| := abs_add_le _ _
        _ ≤ 2 * Real.sqrt B + 1 := by
            gcongr
            · rw [abs_of_nonneg (by positivity)]; exact hsqrt_le
            · exact hpk.le.trans hδ1
    have hd_eq : d k = (Real.sqrt (lam k) - p.eval (lam k)) *
        (Real.sqrt (lam k) + p.eval (lam k)) := by
      dsimp [d]; nth_rw 1 [← Real.sq_sqrt hlam_k.1]; ring
    rw [hd_eq, abs_mul, abs_sub_comm]
    calc |p.eval (lam k) - Real.sqrt (lam k)| * |Real.sqrt (lam k) + p.eval (lam k)|
        ≤ |p.eval (lam k) - Real.sqrt (lam k)| * (2 * Real.sqrt B + 1) :=
          mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
      _ < δ * (2 * Real.sqrt B + 1) := mul_lt_mul_of_pos_right hpk (by positivity)
      _ ≤ (μ / (8 * (m : ℝ) * ((m : ℝ) + 1) * (2 * Real.sqrt B + 1))) *
            (2 * Real.sqrt B + 1) := by gcongr
      _ < C₀ / (m : ℝ) := by
          have hb1 : (0 : ℝ) < 2 * Real.sqrt B + 1 := by positivity
          have hval : μ / (8 * (m : ℝ) * ((m : ℝ) + 1) * (2 * Real.sqrt B + 1)) *
              (2 * Real.sqrt B + 1) = μ / (8 * (m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hb1.ne']
          rw [hval]; dsimp [C₀]
          have hden : (0 : ℝ) < 4 * ((m : ℝ) + 1) * (m : ℝ) := by positivity
          rw [div_div, div_lt_div_iff₀ (by positivity) hden]; nlinarith [mul_pos hm_pos hμ]
  have hentry : ((Hx - Wxᵀ * Wx) - μ • 1) i j = ∑ k : ι, U i k * d k * U j k := by
    rw [hdiff_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal]; simp only [Matrix.star_apply, star_trivial]; ring
  rw [hentry]
  calc |∑ k : ι, U i k * d k * U j k|
      ≤ ∑ k : ι, |U i k * d k * U j k| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _k : ι, C₀ / (m : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
        have hUi := entry_norm_bound_of_unitary hAx_herm.eigenvectorUnitary.property i k
        have hUj := entry_norm_bound_of_unitary hAx_herm.eigenvectorUnitary.property j k
        rw [abs_mul, abs_mul]
        calc |U i k| * |d k| * |U j k|
            ≤ 1 * |d k| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hUi (abs_nonneg _))
              hUj (abs_nonneg _) (by positivity)
          _ = |d k| := by ring
          _ < C₀ / (m : ℝ) := hd_bound k
    _ = C₀ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_div_cancel₀ _ hm_pos.ne'

/-- **Putinar's Matrix Positivstellensatz (Scherer–Hol 2006 / Lasserre)**: for an Archimedean
quadratic module `M` on `MvPolynomial σ ℝ` in finitely many variables (`[Finite σ]`) and a finite
index type `[Finite ι]`, every symmetric polynomial matrix `H : Matrix ι ι (MvPolynomial σ ℝ)` that
is positive definite at every point `x ∈ MvPolynomial.basicClosedSet (M : Set _)` belongs to the
matrix quadratic module `MemMatrixQuadraticModule M H`. -/
theorem memMatrixQuadraticModule_of_forall_posDef [Finite σ] [Finite ι]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsArchimedeanQuadraticModule)
    {H : Matrix ι ι (MvPolynomial σ ℝ)} (hH_symm : H.IsSymm)
    (hH_pos : ∀ x ∈ basicClosedSet (M : Set (MvPolynomial σ ℝ)), (H.map (eval x)).PosDef) :
    MemMatrixQuadraticModule M H := by
  cases nonempty_fintype σ; cases nonempty_fintype ι; classical
  by_cases hι_empty : IsEmpty ι
  · exact (Matrix.ext fun i _ ↦ isEmptyElim i : H = 0) ▸ memMatrixQuadraticModule_zero M
  rw [not_isEmpty_iff] at hι_empty
  by_cases hK_ne : (basicClosedSet (M : Set (MvPolynomial σ ℝ))).Nonempty
  · have hK_compact := hM.isCompact_basicClosedSet
    obtain ⟨μ, hμ_pos, hμ_psd⟩ :=
      exists_pos_sub_smul_one_posSemidef_on_compact hK_compact hK_ne hH_symm hH_pos
    let H₀ : Matrix ι ι (MvPolynomial σ ℝ) :=
      H - (C μ : MvPolynomial σ ℝ) • (1 : Matrix ι ι (MvPolynomial σ ℝ))
    have hH₀_symm : H₀.IsSymm := by
      refine Matrix.ext fun i j ↦ ?_
      have hsym := congrFun (congrFun hH_symm i) j; simp only [Matrix.transpose_apply] at hsym
      by_cases hij : i = j <;> [subst hij; simp [H₀, hij, Ne.symm hij, hsym]]; simp [H₀]
    obtain ⟨B₀, hB₀⟩ := (hK_compact.image (continuous_eval H₀.trace)).bddAbove
    let B : ℝ := max B₀ 1; let m : ℕ := Fintype.card ι; let C₀ : ℝ := μ / (4 * ((m : ℝ) + 1))
    let δ : ℝ := min 1 (μ / (8 * (m : ℝ) * ((m : ℝ) + 1) * (2 * Real.sqrt B + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨p, hp_approx⟩ := exists_polynomial_near_of_continuousOn 0 B Real.sqrt
      Real.continuous_sqrt.continuousOn δ hδ_pos
    let W : Matrix ι ι (MvPolynomial σ ℝ) := Polynomial.aeval H₀ p
    have hW_symm : W.IsSymm := by
      have hpow_symm : ∀ n : ℕ, (H₀ ^ n).IsSymm := fun n ↦ by
        induction n with
        | zero => simp [Matrix.isSymm_one]
        | succ n ih =>
          change (H₀ ^ (n + 1))ᵀ = H₀ ^ (n + 1)
          conv_lhs => rw [pow_succ', Matrix.transpose_mul, ih, hH₀_symm]
          rw [← pow_succ]
      change Wᵀ = W; dsimp [W]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.transpose_smul, hpow_symm n]
    let E : Matrix ι ι (MvPolynomial σ ℝ) := H - Wᵀ * W
    have hE_symm : E.IsSymm := by
      refine Matrix.ext fun i j ↦ ?_
      have h1 := congrFun (congrFun hH_symm i) j
      have h2 := congrFun (congrFun (Matrix.isSymm_transpose_mul_self W) i) j
      simp only [E, Matrix.transpose_apply, Matrix.sub_apply] at h1 h2 ⊢; rw [h1, h2]
    have hE_bound : ∀ x ∈ basicClosedSet (M : Set (MvPolynomial σ ℝ)), ∀ i j : ι,
        |(E.map (eval x) - μ • 1) i j| < C₀ := fun x hx i j ↦ by
      let Ax : Matrix ι ι ℝ := H.map (eval x) - μ • 1
      have hAx_eval : H₀.map (eval x) = Ax := by
        refine Matrix.ext fun a b ↦ ?_; by_cases hab : a = b <;> simp [H₀, Ax, hab]
      have hAx_tr : Ax.trace ≤ B := by
        have htr_eval : Ax.trace = eval x H₀.trace := by
          rw [← hAx_eval]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
        exact htr_eval ▸ (hB₀ ⟨x, hx, rfl⟩).trans (le_max_left B₀ 1)
      have hW_symm_x : (W.map (eval x))ᵀ = W.map (eval x) := by
        refine Matrix.ext fun a b ↦ ?_
        have hsym := congrFun (congrFun hW_symm a) b
        simp only [Matrix.transpose_apply] at hsym; simp [hsym]
      have hW_aeval : W.map (eval x) = Polynomial.aeval Ax p := by
        let φ : Matrix ι ι (MvPolynomial σ ℝ) →ₐ[ℝ] Matrix ι ι ℝ := AlgHom.mapMatrix (aeval x)
        change φ W = _; dsimp [W]; rw [← Polynomial.aeval_algHom_apply φ H₀ p]
        exact congrArg (fun M ↦ Polynomial.aeval M p) hAx_eval
      have hE_map : E.map (eval x) = H.map (eval x) - (W.map (eval x))ᵀ * W.map (eval x) := by
        refine Matrix.ext fun a b ↦ ?_; simp [E, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hE_map]
      exact entry_abs_sub_lt_of_poly_approx hμ_pos (min_le_left _ _) (min_le_right _ _)
        hp_approx rfl (hμ_psd x hx) hAx_tr (W.map (eval x)) hW_symm_x hW_aeval i j
    have hE_mem : MemMatrixQuadraticModule M E := by
      refine memMatrixQuadraticModule_of_diag_dominant hE_symm (C₀ := C₀) ?_ ?_ ?_
      · intro i j hij
        refine mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ ?_
        have hb := hE_bound x hx i j
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne hij, mul_zero, sub_zero] at hb
        have hlt := (abs_lt.mp hb).1; simp only [map_mul, map_add, eval_C]; linarith
      · intro i j hij
        refine mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ ?_
        have hb := hE_bound x hx i j
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne hij, mul_zero, sub_zero] at hb
        have hlt := (abs_lt.mp hb).2; simp only [map_mul, map_sub, eval_C]; linarith
      · intro i
        refine mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ ?_
        have hb := hE_bound x hx i i
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, mul_one] at hb
        have hlt := (abs_lt.mp hb).1
        have hcard_le : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.sub_le (Fintype.card ι) 1
        have hrem : C₀ + ((Fintype.card ι - 1 : ℕ) : ℝ) * C₀ < μ := by
          calc C₀ + ((Fintype.card ι - 1 : ℕ) : ℝ) * C₀ ≤ C₀ + (m : ℝ) * C₀ := by gcongr
            _ = μ / 4 := by dsimp [C₀]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
            _ < μ := by linarith
        simp only [map_sub, eval_C]; linarith
    rw [show H = Wᵀ * W + E by simp [E]]
    exact (MemMatrixQuadraticModule.of_isSOSMatrix hM.1
      (isSOSMatrix_transpose_mul_self W)).add hE_mem
  · have hK_empty : basicClosedSet (M : Set (MvPolynomial σ ℝ)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hK_ne
    exact memMatrixQuadraticModule_of_diag_dominant hH_symm (C₀ := 1)
      (fun _ _ _ ↦ mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ by
        rw [hK_empty] at hx; exact False.elim hx)
      (fun _ _ _ ↦ mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ by
        rw [hK_empty] at hx; exact False.elim hx)
      (fun _ ↦ mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ by
        rw [hK_empty] at hx; exact False.elim hx)

/-- **Putinar's Matrix Positivstellensatz (finite generator family)**: if `g : J → MvPolynomial σ ℝ`
is a finite generator family whose generated quadratic module `AddSubmonoid.quadraticModuleClosure
(Set.range g)` is Archimedean, then every symmetric polynomial matrix
`H : Matrix ι ι (MvPolynomial σ ℝ)` that is positive definite on `basicClosedSet (Set.range g)`
belongs to `IsMatrixSOSModule g H`. -/
theorem isMatrixSOSModule_of_forall_posDef [Finite σ] [Finite ι] {J : Type*} [Fintype J]
    {g : J → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    {H : Matrix ι ι (MvPolynomial σ ℝ)} (hH_symm : H.IsSymm)
    (hH_pos : ∀ x ∈ basicClosedSet (Set.range g), (H.map (eval x)).PosDef) :
    IsMatrixSOSModule g H := by
  rw [← memMatrixQuadraticModule_quadraticModuleClosure_iff]
  refine memMatrixQuadraticModule_of_forall_posDef hArch hH_symm fun x hx ↦ ?_
  rw [basicClosedSet_quadraticModuleClosure] at hx; exact hH_pos x hx

end MatrixQuadraticModule

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the globally nonnegative quadratic polynomial
`(X 0 - X 1) ^ 2 + 1` satisfies `IsBoundedDegreeSOS 1`. -/
theorem isBoundedDegreeSOS_one_quad_fin_two :
    IsBoundedDegreeSOS 1 (((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) - X 1) ^ 2 + 1) := by
  have hdeg : (((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) - X 1) ^ 2 + 1).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_pow _ 2).trans ?_
    have hsub : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) - X 1).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X 0).le (totalDegree_X 1).le)
    omega
  refine isBoundedDegreeSOS_one_of_totalDegree_le_two_of_nonneg hdeg fun x ↦ ?_
  simp only [map_add, map_pow, map_sub, eval_X, map_one]; positivity

/-- Negative non-tautology witness on `Fin 2`: `X 0 ^ 2 - 1` is not a bounded-degree sum of
squares of half-degree `1`. -/
theorem not_isBoundedDegreeSOS_one_X_zero_sq_sub_one :
    ¬ IsBoundedDegreeSOS 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - 1) := by
  intro h
  have hev := h.eval_nonneg 0
  simp only [map_sub, map_pow, eval_X, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, map_one, zero_sub] at hev
  linarith

/-- Positive matrix Putinar witness on `Fin 2`: on the closed unit disk `1 - X 0 ^ 2 - X 1 ^ 2 ≥ 0`,
the symmetric polynomial matrix `diag(X 0 + 2, 1)` belongs to
`IsMatrixSOSModule (fun _ : Fin 1 ↦ 1 - X 0 ^ 2 - X 1 ^ 2)`. -/
theorem isMatrixSOSModule_disk_diag_pos_fin_two :
    IsMatrixSOSModule
      (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2)
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then X 0 + 2 else 1) else 0) := by
  let g : Fin 1 → MvPolynomial (Fin 2) ℝ :=
    fun _ ↦ (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2
  let H : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then X 0 + 2 else 1) else 0
  have hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule :=
    by
    refine isArchimedeanQuadraticModule_of_sub_sum_sq_mem
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _) (R := 1) ?_
    have hmem := AddSubmonoid.subset_quadraticModuleClosure (Set.range g) ⟨0, rfl⟩
    have heq : (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2 = C 1 - ∑ i : Fin 2, X i ^ 2 := by
      rw [Fin.sum_univ_two, map_one, sub_sub]
    exact heq ▸ hmem
  have hH_symm : H.IsSymm := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [H]
  refine isMatrixSOSModule_of_forall_posDef hArch hH_symm fun x hx ↦ ?_
  have hdisk : 0 ≤ eval x (g 0) := hx (g 0) ⟨0, rfl⟩
  simp only [g, map_sub, map_one, map_pow, eval_X] at hdisk
  have hx0 : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
  have hmap : H.map (eval x) - (1 / 2 : ℝ) • 1 = Matrix.diagonal ![x 0 + 3 / 2, 1 / 2] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [H] <;> ring
  refine posDef_of_sub_smul_one_posSemidef (μ := 1 / 2) (by norm_num) ?_
  rw [hmap, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> simp; linarith

/-- Negative matrix Putinar witness on `Fin 2`: on the closed unit disk `1 - X 0 ^ 2 - X 1 ^ 2 ≥ 0`,
`diag(X 0, 1)` is indefinite at `![-1, 0]` and therefore does not belong to the matrix quadratic
module. -/
theorem not_memMatrixQuadraticModule_disk_diag_neg_fin_two :
    ¬ MemMatrixQuadraticModule
      (AddSubmonoid.quadraticModuleClosure
        {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2})
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then X 0 else 1) else 0) := by
  intro hmem
  have hpt : (![-1, 0] : Fin 2 → ℝ) ∈ basicClosedSet
      (AddSubmonoid.quadraticModuleClosure
        {(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℝ)) := by
    rw [basicClosedSet_quadraticModuleClosure]
    intro p hp; rw [Set.mem_singleton_iff.mp hp]; norm_num
  have hpsd := hmem.posSemidef_eval hpt
  have h00 := hpsd.diag_nonneg (i := (0 : Fin 2))
  simp at h00; linarith

end Witnesses

end Optimization.SumOfSquares

