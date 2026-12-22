/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Fernando–Hou $r^m$-Linearized Fiber Criterion for Permutation Polynomials

This module develops the conventional $q$-associate of a univariate polynomial, the Fernando–Hou
$r^m$-linearized fiber criterion for permutation polynomials over towers of finite fields, and the
characteristic-$2$ coprimality criteria needed for cyclotomic and monomial determinants, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Conventional $q$-associate (`Polynomial.qAssociate`)**: sends $\sum_k a_k X^k \in R[X]$ to
   $\sum_i a_{q^i} X^i \in R[X]$; establishes the coefficient and linearity API, the inverse
   identities with `Polynomial.qLinearizedMap` on `Polynomial.IsQLinearized`, base-change
   commutativity `Polynomial.map_qAssociate`, and the Frobenius operator evaluation bridge
   `Polynomial.eval_eq_aeval_qAssociate` via `FiniteField.frobeniusLinearMap` and `Module.AEval`.
2. **Fernando–Hou $r^m$-linearized fiber criterion (`FiniteField.linearizedFiberMatrix`,
   `FiniteField.isPermutation_of_rPowLinearizedFiber`)**: over a finite-field tower
   $F_0 \subseteq K \subseteq L$ with $r = |F_0|$, $m = [K : F_0]$, $q = |K| = r^m$, and
   $e = [L : K]$, defines the circulant-twisted $m \times m$ polynomial matrix $A_c \in M_m(K[X])$
   attached to fiber coefficients $a_c : \mathrm{Fin}\,m \to K$ and $q$-linearized polynomials
   $f_c : \mathrm{Fin}\,m \to F_0[X]$, and proves that if $P \in L[X]$ induces a permutation
   polynomial on $K$ via $\mathrm{Tr}_{L/K}$, restricts on each $\mathrm{Tr}_{L/K}$-fiber $c \in K$
   to $\sum_{i=0}^{m-1} a_{c,i} f_{c,i}(x)^{r^i} + b_c$, and satisfies
   $\gcd(\det A_c, \sum_{j=0}^{e-1} X^j) = 1$ for every $c \in K$, then $P$ is a permutation
   polynomial of $L$.
3. **Characteristic-$2$ coprimality helpers and finite-field tower examples**: proves coprimality
   of $1 + X + X^2 + X^3 + X^4$ and $X^k$ with $\sum_{j=0}^{e-1} X^j$ in characteristic $2$,
   together with a positive permutation example on $\mathbb{F}_{64} / \mathbb{F}_4 / \mathbb{F}_2$
   ($e = 3$) and sharpness counterexamples on $\mathbb{F}_{16} / \mathbb{F}_4 / \mathbb{F}_2$
   ($e = 2$) where $\det A_c$ shares the factor $1 + X$ with $\sum_{j=0}^1 X^j$ and injectivity
   fails.

## Main definitions

* `Polynomial.qAssociate`: the conventional $q$-associate
  $\widetilde{P}(X) = \sum_{i \ge 0} P_{q^i} X^i \in R[X]$.
* `FiniteField.linearizedFiberMatrix`: the $m \times m$ circulant-twisted polynomial matrix
  $A(a, f) \in M_m(K[X])$.

## Main results

* `Polynomial.qAssociate_def`, `Polynomial.coeff_qAssociate`, `Polynomial.qAssociate_zero`,
  `Polynomial.qAssociate_add`, `Polynomial.qAssociate_smul`, `PaperLib.Polynomial.qAssociate_C`,
  `PaperLib.Polynomial.qAssociate_one`, `Polynomial.qAssociate_monomial`,
  `Polynomial.qAssociate_C_mul_X_pow`, `Polynomial.qAssociate_C_mul_X`,
  `Polynomial.qAssociate_X_pow`, `Polynomial.qAssociate_X`,
  `Polynomial.qAssociate_qLinearizedMap`,
  `Polynomial.qLinearizedMap_qAssociate_of_isQLinearized`,
  `Polynomial.isQLinearized_iff_qLinearizedMap_qAssociate`, `Polynomial.map_qAssociate`,
  `PaperLib.Polynomial.qAssociate_neg`, `PaperLib.Polynomial.qAssociate_sub`,
  `Polynomial.eval_eq_aeval_qAssociate`, `Polynomial.smul_of_qAssociate_eq_eval`: coefficient,
  linearity, inverse, base-change, and Frobenius operator evaluation laws for the conventional
  $q$-associate.
* `FiniteField.algebraMap_trace_eq_geomSum`, `FiniteField.linearizedFiberMatrix_def`,
  `FiniteField.linearizedFiberMatrix_apply_le`, `FiniteField.linearizedFiberMatrix_apply_lt`,
  `FiniteField.isPermutation_of_rPowLinearizedFiber`,
  `FiniteField.isPermutation_of_rPowLinearizedFiber_div`,
  `FiniteField.isPermutation_of_rPowLinearizedFiber_gcd`,
  `FiniteField.isPermutation_of_rPowLinearizedFiber_exists`: trace geometric-sum identity,
  entrywise evaluation of the fiber matrix, and the Fernando–Hou $r^m$-linearized fiber
  permutation criteria.
* `FiniteField.isCoprime_one_add_X_pow_four_geomSum_of_charTwo`,
  `FiniteField.isCoprime_X_pow_geomSum`: characteristic-$2$ and monomial coprimality criteria.
* `FiniteField.exists_algHom_galoisField_two_two_six`,
  `FiniteField.exists_algHom_galoisField_two_two_four`,
  `FiniteField.isPermutation_rPowLinearizedFiber_witness_galoisField_two_six`,
  `FiniteField.exists_sharpness_counterexample_galoisField_two_four`,
  `FiniteField.not_isPermutation_X_add_X_pow_four_galoisField_two_four`: concrete finite-field
  tower embeddings, permutation example, and determinant-coprimality sharpness counterexamples.

## References

* O. Ore, *On a special class of polynomials*, Trans. Amer. Math. Soc. 35 (1933), no. 3,
  559–584, doi:10.1090/s0002-9947-1933-1501703-0.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications 20, Cambridge University Press, 1997, Ch. 3 (§3.4) and Ch. 7,
  doi:10.1017/cbo9780511525926.
* N. Fernando and X.-d. Hou, *A piecewise construction of permutation polynomials over finite
  fields*, Finite Fields Appl. 18 (2012), no. 6, 1184–1194, doi:10.1016/j.ffa.2012.08.010.
* X.-d. Hou, *Permutation polynomials over finite fields — A survey of recent advances*, Finite
  Fields Appl. (2014), doi:10.1016/j.ffa.2014.10.001.
* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).

## Tags

finite fields, permutation polynomials, linearized polynomials, Fernando-Hou criterion
-/

public section

open Finset Polynomial

/-! ### 1. Conventional $q$-Associate of a Univariate Polynomial -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The conventional $q$-associate $\widetilde{P}(X) = \sum_{i \ge 0} P_{q^i} X^i \in R[X]$ of a
univariate polynomial $P \in R[X]$, extracting the coefficients at $q$-power degrees $q^i$. -/
@[expose]
noncomputable def qAssociate (q : ℕ) (P : R[X]) : R[X] :=
  P.sum fun k a ↦ if k = q ^ Nat.log q k then monomial (Nat.log q k) a else 0

/-- Explicit unfolding of `Polynomial.qAssociate`. -/
theorem qAssociate_def (q : ℕ) (P : R[X]) :
    P.qAssociate q =
      P.sum fun k a ↦ if k = q ^ Nat.log q k then monomial (Nat.log q k) a else 0 :=
  rfl

/-- For $1 < q$, the $i$-th coefficient of `P.qAssociate q` equals `P.coeff (q ^ i)`. -/
@[simp]
theorem coeff_qAssociate {q : ℕ} (hq : 1 < q) (P : R[X]) (i : ℕ) :
    (P.qAssociate q).coeff i = P.coeff (q ^ i) := by
  classical
  rw [qAssociate_def, Polynomial.sum_def, finsetSum_coeff]
  by_cases hmem : q ^ i ∈ P.support
  · rw [Finset.sum_eq_single (q ^ i)]
    · rw [ite_eq_left (by rw [Nat.log_pow hq]), coeff_monomial_apply,
        ite_eq_left (Nat.log_pow hq i).symm]
    · intro k _ hne
      split_ifs with hklog
      · rw [coeff_monomial_apply]
        exact ite_eq_right fun hki : i = Nat.log q k ↦
          hne (hklog.trans (congrArg (q ^ ·) hki.symm))
      · exact coeff_zero i
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero, notMem_support_iff.mp hmem]
    intro k hk
    split_ifs with hklog
    · rw [coeff_monomial_apply]
      exact ite_eq_right fun hki : i = Nat.log q k ↦
        hmem (hklog.trans (congrArg (q ^ ·) hki.symm) ▸ hk)
    · exact coeff_zero i

/-- The conventional $q$-associate of `0` is `0`. -/
@[simp]
theorem qAssociate_zero (q : ℕ) : (0 : R[X]).qAssociate q = 0 := by
  simp [qAssociate_def]

/-- `Polynomial.qAssociate` is additive. -/
@[simp]
theorem qAssociate_add (q : ℕ) (P Q : R[X]) :
    (P + Q).qAssociate q = P.qAssociate q + Q.qAssociate q := by
  rw [qAssociate_def, qAssociate_def, qAssociate_def]
  exact sum_add_index P Q _ (fun _ ↦ by split_ifs <;> simp)
    (fun k a b ↦ by split_ifs <;> simp [map_add])

/-- `Polynomial.qAssociate` commutes with left scalar multiplication. -/
@[simp]
theorem qAssociate_smul {M : Type*} [Semiring M] [Module M R] (q : ℕ) (c : M) (P : R[X]) :
    (c • P).qAssociate q = c • P.qAssociate q := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => rw [smul_add, qAssociate_add, qAssociate_add, smul_add, hp, hr]
  | monomial k a =>
    rw [smul_monomial, qAssociate_def, qAssociate_def, sum_monomial_index, sum_monomial_index]
    · split_ifs
      · simp [smul_monomial]
      · simp
    · split_ifs <;> simp
    · split_ifs <;> simp

/-- For $1 < q$, the $q$-associate of `monomial (q ^ i) a` is `monomial i a`. -/
@[simp]
theorem qAssociate_monomial {q : ℕ} (hq : 1 < q) (i : ℕ) (a : R) :
    (monomial (q ^ i) a).qAssociate q = monomial i a := by
  ext j
  rw [coeff_qAssociate hq, coeff_monomial_apply, coeff_monomial_apply,
    ite_congr (propext (Nat.pow_right_injective hq).eq_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- For $1 < q$, the $q$-associate of `C a * X ^ q ^ i` is `C a * X ^ i`. -/
@[simp]
theorem qAssociate_C_mul_X_pow {q : ℕ} (hq : 1 < q) (i : ℕ) (a : R) :
    (C a * X ^ q ^ i).qAssociate q = C a * X ^ i := by
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, qAssociate_monomial hq]

/-- For $1 < q$, the $q$-associate of `C a * X` is `C a`. -/
@[simp]
theorem qAssociate_C_mul_X {q : ℕ} (hq : 1 < q) (a : R) :
    (C a * X).qAssociate q = C a := by
  simpa using qAssociate_C_mul_X_pow hq 0 a

/-- For $1 < q$, the $q$-associate of `X ^ q ^ i` is `X ^ i`. -/
@[simp]
theorem qAssociate_X_pow {q : ℕ} (hq : 1 < q) (i : ℕ) :
    (X ^ q ^ i : R[X]).qAssociate q = X ^ i := by
  simpa only [map_one, one_mul] using qAssociate_C_mul_X_pow hq i (1 : R)

/-- For $1 < q$, the $q$-associate of `X` is `1`. -/
@[simp]
theorem qAssociate_X {q : ℕ} (hq : 1 < q) : (X : R[X]).qAssociate q = 1 := by
  simpa using qAssociate_C_mul_X hq (1 : R)

/-- For $1 < q$, `Polynomial.qAssociate` is a left inverse to `Polynomial.qLinearizedMap`. -/
@[simp]
theorem qAssociate_qLinearizedMap {q : ℕ} (hq : 1 < q) (f : R[X]) :
    (qLinearizedMap R q f).qAssociate q = f := by
  ext i
  rw [coeff_qAssociate hq, coeff_qLinearizedMap_pow hq]

/-- For $1 < q$, applying `Polynomial.qLinearizedMap` to the conventional $q$-associate of a
$q$-linearized polynomial $P$ recovers $P$. -/
theorem qLinearizedMap_qAssociate_of_isQLinearized {q : ℕ} (hq : 1 < q) {P : R[X]}
    (hP : P.IsQLinearized q) :
    qLinearizedMap R q (P.qAssociate q) = P := by
  ext m
  by_cases hm : ∃ i : ℕ, m = q ^ i
  · rcases hm with ⟨i, rfl⟩
    rw [coeff_qLinearizedMap_pow hq, coeff_qAssociate hq]
  · push Not at hm
    rw [coeff_qLinearizedMap_of_forall_ne _ hm]
    exact Classical.not_not.mp fun h0 ↦ let ⟨i, hi⟩ := hP m (Ne.symm h0); hm i hi

/-- For $1 < q$, $P \in R[X]$ is $q$-linearized if and only if
`qLinearizedMap R q (P.qAssociate q) = P`. -/
theorem isQLinearized_iff_qLinearizedMap_qAssociate {q : ℕ} (hq : 1 < q) {P : R[X]} :
    P.IsQLinearized q ↔ qLinearizedMap R q (P.qAssociate q) = P :=
  ⟨qLinearizedMap_qAssociate_of_isQLinearized hq, fun h ↦ h ▸ isQLinearized_qLinearizedMap q _⟩

/-- `Polynomial.qAssociate` commutes with coefficient-wise semiring homomorphisms. -/
theorem map_qAssociate {S : Type*} [Semiring S] (φ : R →+* S) (q : ℕ) (P : R[X]) :
    (P.qAssociate q).map φ = (P.map φ).qAssociate q := by
  classical
  rw [qAssociate_def, qAssociate_def, Polynomial.sum_def, Polynomial.sum_def, Polynomial.map_sum]
  refine (Finset.sum_subset (support_map_subset φ P) fun k _ hk ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [notMem_support_iff, coeff_map] at hk
    split_ifs <;> simp [hk]
  · rw [coeff_map]
    split_ifs <;> simp

end Semiring

section OperatorBridge

/-- Evaluating a $|K|$-linearized polynomial $f \in F_0[X]$ on an extension $L / K / F_0$ coincides
with applying the operator polynomial $\widetilde{f}(\phi_{K,L}) \in \mathrm{End}_K(L)$ formed
from its conventional $|K|$-associate and `FiniteField.frobeniusLinearMap K L`. -/
theorem eval_eq_aeval_qAssociate {F₀ K L : Type*} [Field F₀] [Field K] [Fintype K]
    [CommRing L] [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {f : F₀[X]} (hf : f.IsQLinearized (Fintype.card K)) (y : L) :
    (f.map (algebraMap F₀ L)).eval y =
      (aeval (FiniteField.frobeniusLinearMap K L)
        ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K))) y := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hf_eq : f = qLinearizedMap F₀ (Fintype.card K) (f.qAssociate (Fintype.card K)) :=
    (qLinearizedMap_qAssociate_of_isQLinearized hq hf).symm
  calc (f.map (algebraMap F₀ L)).eval y
      = ((qLinearizedMap F₀ (Fintype.card K)
          (f.qAssociate (Fintype.card K))).map (algebraMap F₀ L)).eval y := by
          rw [← hf_eq]
    _ = (qLinearizedMap L (Fintype.card K)
          ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ L))).eval y := by
          rw [map_qLinearizedMap]
    _ = (qLinearizedMap L (Fintype.card K)
          (((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K)).map
            (algebraMap K L))).eval y := by
          rw [Polynomial.map_map, IsScalarTower.algebraMap_eq F₀ K L]
    _ = ((qLinearizedMap K (Fintype.card K)
          ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K))).map
            (algebraMap K L)).eval y := by
          rw [map_qLinearizedMap]
    _ = aeval y (qLinearizedMap K (Fintype.card K)
          ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K))) := by
          rw [eval_map_algebraMap]
    _ = (aeval (FiniteField.frobeniusLinearMap K L)
          ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K))) y := by
          rw [aeval_qLinearizedMap_eq_frobeniusAlgHom, FiniteField.frobeniusLinearMap_def]

/-- `Module.AEval` formulation of `Polynomial.eval_eq_aeval_qAssociate`: scalar multiplication by
the conventional $|K|$-associate on `Module.AEval K L (FiniteField.frobeniusLinearMap K L)` agrees
with evaluating `f.map (algebraMap F₀ L)`. -/
theorem smul_of_qAssociate_eq_eval {F₀ K L : Type*} [Field F₀] [Field K] [Fintype K]
    [CommRing L] [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {f : F₀[X]} (hf : f.IsQLinearized (Nat.card K)) (y : L) :
    ((f.qAssociate (Nat.card K)).map (algebraMap F₀ K)) •
        Module.AEval.of K L (FiniteField.frobeniusLinearMap K L) y =
      Module.AEval.of K L (FiniteField.frobeniusLinearMap K L)
        ((f.map (algebraMap F₀ L)).eval y) := by
  rw [Nat.card_eq_fintype_card] at hf ⊢
  rw [← Module.AEval.of_aeval_smul]
  change Module.AEval.of K L (FiniteField.frobeniusLinearMap K L)
    ((aeval (FiniteField.frobeniusLinearMap K L)
      ((f.qAssociate (Fintype.card K)).map (algebraMap F₀ K))) y) = _
  rw [← eval_eq_aeval_qAssociate hf]

end OperatorBridge

end Polynomial

namespace PaperLib

section Semiring

variable {R : Type*} [Semiring R]

/-- For $1 < q$, the $q$-associate of `C a` is `0`. -/
@[simp]
theorem Polynomial.qAssociate_C {q : ℕ} (hq : 1 < q) (a : R) : (C a).qAssociate q = 0 := by
  ext i
  rw [coeff_qAssociate hq, coeff_C, coeff_zero, ite_eq_right]
  exact fun h ↦ absurd h (pow_ne_zero i (by omega))

/-- For $1 < q$, the $q$-associate of `1` is `0`. -/
@[simp]
theorem Polynomial.qAssociate_one {q : ℕ} (hq : 1 < q) : (1 : R[X]).qAssociate q = 0 := by
  simpa using Polynomial.qAssociate_C hq (1 : R)

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- `Polynomial.qAssociate` commutes with negation. -/
@[simp]
theorem Polynomial.qAssociate_neg (q : ℕ) (P : R[X]) : (-P).qAssociate q = -P.qAssociate q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← qAssociate_add, neg_add_cancel, qAssociate_zero]

/-- `Polynomial.qAssociate` commutes with subtraction. -/
@[simp]
theorem Polynomial.qAssociate_sub (q : ℕ) (P Q : R[X]) :
    (P - Q).qAssociate q = P.qAssociate q - Q.qAssociate q := by
  rw [sub_eq_add_neg, qAssociate_add, Polynomial.qAssociate_neg, sub_eq_add_neg]

end Ring

end PaperLib

/-! ### 2. Fernando–Hou $r^m$-Linearized Fiber Criterion -/

namespace FiniteField

section LinearizedFiberMatrix

/-- Over a finite field extension $L / K$ of degree $e = [L : K]$ with $q = |K|$, the image of the
relative trace $\mathrm{Tr}_{L/K}(x)$ in $L$ equals $\sum_{j=0}^{e-1} x^{q^j}$. -/
theorem algebraMap_trace_eq_geomSum (K L : Type*) [Field K] [Field L] [Finite L]
    [Algebra K L] (x : L) :
    algebraMap K L (Algebra.trace K L x) =
      ∑ j ∈ Finset.range (Module.finrank K L), x ^ Nat.card K ^ j :=
  FiniteField.algebraMap_trace_eq_sum_pow K L x

/-- The $m \times m$ circulant-twisted polynomial matrix over $K[X]$ associated to a field
extension $K / F_0$ of degree $m = [K : F_0]$ with $r = |F_0|$ and $q = |K|$, fiber coefficients
$a : \mathrm{Fin}\,m \to K$, and $q$-linearized polynomials $f : \mathrm{Fin}\,m \to F_0[X]$. -/
@[expose]
noncomputable def linearizedFiberMatrix (F₀ K : Type*) [Field F₀]
    [Field K] [Algebra F₀ K] (a : Fin (Module.finrank F₀ K) → K)
    (f : Fin (Module.finrank F₀ K) → F₀[X]) :
    Matrix (Fin (Module.finrank F₀ K)) (Fin (Module.finrank F₀ K)) K[X] :=
  Matrix.of fun u v ↦
    let r := Nat.card F₀
    let q := Nat.card K
    let m := Module.finrank F₀ K
    if _ : u.val ≤ v.val then
      let idx : Fin m := ⟨v.val - u.val, by omega⟩
      C (a idx ^ r ^ u.val) * ((f idx).qAssociate q).map (algebraMap F₀ K)
    else
      let idx : Fin m := ⟨m + v.val - u.val, by omega⟩
      C (a idx ^ r ^ u.val) * ((f idx).qAssociate q).map (algebraMap F₀ K) * X

/-- Definitional unfolding of `FiniteField.linearizedFiberMatrix`. -/
theorem linearizedFiberMatrix_def (F₀ K : Type*) [Field F₀]
    [Field K] [Algebra F₀ K] (a : Fin (Module.finrank F₀ K) → K)
    (f : Fin (Module.finrank F₀ K) → F₀[X]) :
    linearizedFiberMatrix F₀ K a f =
      Matrix.of fun u v ↦
        let r := Nat.card F₀
        let q := Nat.card K
        let m := Module.finrank F₀ K
        if _ : u.val ≤ v.val then
          let idx : Fin m := ⟨v.val - u.val, by omega⟩
          C (a idx ^ r ^ u.val) * ((f idx).qAssociate q).map (algebraMap F₀ K)
        else
          let idx : Fin m := ⟨m + v.val - u.val, by omega⟩
          C (a idx ^ r ^ u.val) * ((f idx).qAssociate q).map (algebraMap F₀ K) * X :=
  rfl

/-- Upper-triangular ($u \le v$) entries of `FiniteField.linearizedFiberMatrix`. -/
theorem linearizedFiberMatrix_apply_le (F₀ K : Type*) [Field F₀]
    [Field K] [Algebra F₀ K] (a : Fin (Module.finrank F₀ K) → K)
    (f : Fin (Module.finrank F₀ K) → F₀[X])
    {u v : Fin (Module.finrank F₀ K)} (h : u.val ≤ v.val) :
    linearizedFiberMatrix F₀ K a f u v =
      C (a ⟨v.val - u.val, by omega⟩ ^ Nat.card F₀ ^ u.val) *
        ((f ⟨v.val - u.val, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K) := by
  rw [linearizedFiberMatrix_def, Matrix.of_apply, dite_eq_left h]

/-- Strictly lower-triangular ($v < u$) entries of `FiniteField.linearizedFiberMatrix`. -/
theorem linearizedFiberMatrix_apply_lt (F₀ K : Type*) [Field F₀]
    [Field K] [Algebra F₀ K] (a : Fin (Module.finrank F₀ K) → K)
    (f : Fin (Module.finrank F₀ K) → F₀[X])
    {u v : Fin (Module.finrank F₀ K)} (h : v.val < u.val) :
    linearizedFiberMatrix F₀ K a f u v =
      C (a ⟨Module.finrank F₀ K + v.val - u.val, by omega⟩ ^ Nat.card F₀ ^ u.val) *
        ((f ⟨Module.finrank F₀ K + v.val - u.val, by omega⟩).qAssociate (Nat.card K)).map
          (algebraMap F₀ K) * X := by
  rw [linearizedFiberMatrix_def, Matrix.of_apply, dite_eq_right (by omega)]

end LinearizedFiberMatrix

section FiberCriterion

private lemma sub_pow_natCard_pow (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] (n : ℕ) (a b : A) :
    (a - b) ^ Nat.card F ^ n = a ^ Nat.card F ^ n - b ^ Nat.card F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, TauCeti.FiniteField.sub_pow_natCard F A,
      ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]

private lemma eval_map_pow_natCard_pow {F₀ L : Type*} [Field F₀] [Finite F₀]
    [CommRing L] [Algebra F₀ L] (f : F₀[X]) (k : ℕ) (y : L) :
    ((f.map (algebraMap F₀ L)).eval y) ^ Nat.card F₀ ^ k =
      (f.map (algebraMap F₀ L)).eval (y ^ Nat.card F₀ ^ k) := by
  let _ := Fintype.ofFinite F₀
  let Φ : L →ₐ[F₀] L := FiniteField.frobeniusAlgHom F₀ L ^ k
  have hΦ : ∀ z : L, Φ z = z ^ Nat.card F₀ ^ k :=
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply F₀ L k
  rw [← hΦ, ← hΦ, eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply]

private lemma det_smul_eq_zero_of_sum_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j • w j = 0) (k : Fin n) :
    A.det • w k = 0 := by
  calc A.det • w k
      = ∑ j : Fin n, ((A.det • (1 : Matrix (Fin n) (Fin n) R)) k j) • w j := by
          simp [Matrix.one_apply]
    _ = ∑ j : Fin n, ((A.adjugate * A) k j) • w j := by
          rw [Matrix.adjugate_mul]
    _ = ∑ j : Fin n, (∑ i : Fin n, A.adjugate k i * A i j) • w j := by
          simp_rw [Matrix.mul_apply]
    _ = ∑ i : Fin n, A.adjugate k i • (∑ j : Fin n, A i j • w j) := by
          simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
    _ = 0 := by simp [hrow]

private lemma geomSum_smul_of_eq_zero_of_trace_eq_zero (K L : Type*) [Field K] [Fintype K]
    [Field L] [Finite L] [Algebra K L] {y : L} (hy : Algebra.trace K L y = 0) :
    (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j) •
        Module.AEval.of K L (FiniteField.frobeniusLinearMap K L) y = 0 := by
  have htr := FiniteField.aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace K L y
  rw [hy, map_zero] at htr
  apply (Module.AEval.of K L (FiniteField.frobeniusLinearMap K L)).symm.injective
  rw [map_zero, Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply]
  simpa [Polynomial.tracePoly_def] using htr

private lemma linearizedFiberMatrix_row_sum_eq_zero (F₀ K L : Type*) [Field F₀] [Finite F₀]
    [Field K] [Fintype K] [Field L] [Algebra F₀ K] [Algebra K L] [Algebra F₀ L]
    [IsScalarTower F₀ K L] (a : Fin (Module.finrank F₀ K) → K)
    (f : Fin (Module.finrank F₀ K) → F₀[X])
    (hf : ∀ i : Fin (Module.finrank F₀ K), (f i).IsQLinearized (Fintype.card K))
    {y : L}
    (hsum : ∑ v : Fin (Module.finrank F₀ K),
      algebraMap K L (a v) *
        ((f v).map (algebraMap F₀ L)).eval y ^ Nat.card F₀ ^ v.val = 0)
    (u : Fin (Module.finrank F₀ K)) :
    ∑ j : Fin (Module.finrank F₀ K),
      linearizedFiberMatrix F₀ K a f u j •
        Module.AEval.of K L (FiniteField.frobeniusLinearMap K L)
          (y ^ Nat.card F₀ ^ j.val) = 0 := by
  have hq_card : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have hq_pow : Fintype.card K = Nat.card F₀ ^ Module.finrank F₀ K := by
    rw [← hq_card]
    exact Module.natCard_eq_pow_finrank (K := F₀) (V := K)
  have hm_pos : 0 < Module.finrank F₀ K := Module.finrank_pos
  have : NeZero (Module.finrank F₀ K) := ⟨hm_pos.ne'⟩
  let φ := FiniteField.frobeniusLinearMap K L
  let of := Module.AEval.of K L φ
  -- Step 1: raise the fiber sum to the `r ^ u`-th power using `F₀`-algebra Frobenius
  have hu_eq :
      ∑ v : Fin (Module.finrank F₀ K), algebraMap K L (a v ^ Nat.card F₀ ^ u.val) *
        ((f v).map (algebraMap F₀ L)).eval (y ^ Nat.card F₀ ^ (u.val + v.val)) = 0 := by
    let _ := Fintype.ofFinite F₀
    let Φ : L →ₐ[F₀] L := FiniteField.frobeniusAlgHom F₀ L ^ u.val
    have hΦ : ∀ z : L, Φ z = z ^ Nat.card F₀ ^ u.val :=
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F₀ L u.val
    have h0 := congrArg Φ hsum
    rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).symm.trans h0
    rw [map_mul, map_pow, hΦ, hΦ, ← map_pow, ← pow_mul, ← pow_add, eval_map_pow_natCard_pow]
  -- Step 2: reindex `j = u + v` in `Fin m` and match the circulant-twisted matrix entries
  have hreidx :
      (∑ v : Fin (Module.finrank F₀ K),
        linearizedFiberMatrix F₀ K a f u (u + v) • of (y ^ Nat.card F₀ ^ (u + v).val)) =
        ∑ j : Fin (Module.finrank F₀ K),
          linearizedFiberMatrix F₀ K a f u j • of (y ^ Nat.card F₀ ^ j.val) :=
    Fintype.sum_equiv (Equiv.addLeft u)
      (fun v ↦ linearizedFiberMatrix F₀ K a f u (u + v) • of (y ^ Nat.card F₀ ^ (u + v).val))
      (fun j ↦ linearizedFiberMatrix F₀ K a f u j • of (y ^ Nat.card F₀ ^ j.val))
      fun _ ↦ rfl
  change (∑ j : Fin (Module.finrank F₀ K),
    linearizedFiberMatrix F₀ K a f u j • of (y ^ Nat.card F₀ ^ j.val)) = 0
  rw [← hreidx]
  have hof0 : of (∑ v : Fin (Module.finrank F₀ K), algebraMap K L (a v ^ Nat.card F₀ ^ u.val) *
      ((f v).map (algebraMap F₀ L)).eval (y ^ Nat.card F₀ ^ (u.val + v.val))) = 0 := by
    rw [hu_eq, map_zero]
  rw [map_sum] at hof0
  refine (Finset.sum_congr rfl fun v _ ↦ ?_).symm.trans hof0
  have huv_add : (u + v).val = (u.val + v.val) % Module.finrank F₀ K := Fin.val_add u v
  have hu_lt : u.val < Module.finrank F₀ K := u.isLt
  have hv_lt : v.val < Module.finrank F₀ K := v.isLt
  by_cases hlt : u.val + v.val < Module.finrank F₀ K
  · have hval : (u + v).val = u.val + v.val := huv_add.trans (Nat.mod_eq_of_lt hlt)
    have hle : u.val ≤ (u + v).val := by omega
    have hidx : (⟨(u + v).val - u.val, by omega⟩ : Fin (Module.finrank F₀ K)) = v :=
      Fin.ext (by dsimp only; omega)
    rw [linearizedFiberMatrix_apply_le F₀ K a f hle, hidx, mul_smul, Module.AEval.C_smul,
      Polynomial.smul_of_qAssociate_eq_eval
        (F₀ := F₀) (K := K) (L := L) (hq_card.symm ▸ hf v),
      ← map_smul, Algebra.smul_def, hval]
  · have hsub_lt : u.val + v.val - Module.finrank F₀ K < Module.finrank F₀ K := by omega
    have hval : (u + v).val = u.val + v.val - Module.finrank F₀ K := by
      rw [huv_add]
      conv_lhs =>
        rw [show u.val + v.val =
            (u.val + v.val - Module.finrank F₀ K) + Module.finrank F₀ K by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    have hlt' : (u + v).val < u.val := by omega
    have hidx : (⟨Module.finrank F₀ K + (u + v).val - u.val, by omega⟩ :
        Fin (Module.finrank F₀ K)) = v := Fin.ext (by dsimp only; omega)
    have hpow_y : y ^ Nat.card F₀ ^ (u.val + v.val) = φ (y ^ Nat.card F₀ ^ (u + v).val) := by
      rw [show u.val + v.val =
          (u + v).val + Module.finrank F₀ K by omega, pow_add, pow_mul, ← hq_pow]
      exact (FiniteField.frobeniusLinearMap_apply K L (y ^ Nat.card F₀ ^ (u + v).val)).symm
    rw [linearizedFiberMatrix_apply_lt F₀ K a f hlt', hidx, mul_assoc, mul_smul,
      Module.AEval.C_smul, mul_smul, Module.AEval.X_smul_of, Module.End.smul_def, ← hpow_y,
      Polynomial.smul_of_qAssociate_eq_eval
        (F₀ := F₀) (K := K) (L := L) (hq_card.symm ▸ hf v),
      ← map_smul, Algebra.smul_def]

/-- **Fernando–Hou $r^m$-linearized fiber criterion**: over a tower of finite fields
$F_0 \subseteq K \subseteq L$ with $r = |F_0|$, $m = [K : F_0]$, $q = |K| = r^m$, and
$e = [L : K]$, let $P \in L[X]$ satisfy:
1. there exists a permutation polynomial $\bar{f} \in K[X]$ such that
   $\mathrm{Tr}_{L/K}(P(x)) = \bar{f}(\mathrm{Tr}_{L/K}(x))$ for all $x \in L$;
2. on every trace fiber $\{x \in L : \mathrm{Tr}_{L/K}(x) = c\}$ ($c \in K$), $P$ restricts to
   $\sum_{i=0}^{m-1} a_{c,i} f_{c,i}(x)^{r^i} + b_c$ for $q$-linearized polynomials
   $f_{c,i} \in F_0[X]$, coefficients $a_{c,i} \in K$, and $b_c \in L$;
3. for every $c \in K$, $\det A_c \in K[X]$ is coprime to $\sum_{j=0}^{e-1} X^j$, where
   $A_c = \mathrm{linearizedFiberMatrix}(F_0, K, a_c, f_c)$.

Then $P$ is a permutation polynomial of $L$. -/
theorem isPermutation_of_rPowLinearizedFiber (F₀ K : Type*) {L : Type*}
    [Field F₀] [Finite F₀] [Field K] [Finite K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {P : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L (P.eval x) = fBar.eval (Algebra.trace K L x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Nat.card K))
    (h_fiber : ∀ c : K, ∀ x : L, Algebra.trace K L x = c →
      P.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.val) + bc c)
    (h_coprime : ∀ c : K,
      IsCoprime (linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j)) :
    P.IsPermutation := by
  let _ := Fintype.ofFinite K
  rw [Polynomial.isPermutation_iff_injective]
  intro x₁ x₂ hx
  -- Step 1: reduce injectivity on `L` to trace-fiber difference `y = x₁ - x₂`
  obtain ⟨fBar, hfBar_perm, hfBar_eq⟩ := h_comm
  have hc_eq : Algebra.trace K L x₁ = Algebra.trace K L x₂ := by
    apply hfBar_perm.1
    change fBar.eval (Algebra.trace K L x₁) = fBar.eval (Algebra.trace K L x₂)
    dsimp only at hx
    rw [← hfBar_eq x₁, ← hfBar_eq x₂, hx]
  set c : K := Algebra.trace K L x₁
  have hx₁_tr : Algebra.trace K L x₁ = c := rfl
  have hx₂_tr : Algebra.trace K L x₂ = c := hc_eq.symm
  set y : L := x₁ - x₂
  have hy_tr : Algebra.trace K L y = 0 := by
    rw [map_sub, hx₁_tr, hx₂_tr, sub_self]
  -- Step 2: form the linearized system on `y` and annihilate `y` by `det A_c` and the trace sum
  have hsum_eq :
      (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x₁ ^ Nat.card F₀ ^ i.val) =
      (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x₂ ^ Nat.card F₀ ^ i.val) := by
    have h1 := h_fiber c x₁ hx₁_tr
    have h2 := h_fiber c x₂ hx₂_tr
    linear_combination hx - h1 + h2
  have hsum_y :
      ∑ v : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c v) *
          ((fc c v).map (algebraMap F₀ L)).eval y ^ Nat.card F₀ ^ v.val = 0 := by
    have hsub0 :
        (∑ v : Fin (Module.finrank F₀ K),
          algebraMap K L (ac c v) *
            ((fc c v).map (algebraMap F₀ L)).eval x₁ ^ Nat.card F₀ ^ v.val) -
        (∑ v : Fin (Module.finrank F₀ K),
          algebraMap K L (ac c v) *
            ((fc c v).map (algebraMap F₀ L)).eval x₂ ^ Nat.card F₀ ^ v.val) = 0 :=
      sub_eq_zero.mpr hsum_eq
    rw [← Finset.sum_sub_distrib] at hsub0
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).symm.trans hsub0
    have hlin_v : ((fc c v).map (algebraMap F₀ L)).IsQLinearized (Nat.card K) :=
      (h_lin c v).map (algebraMap F₀ L)
    rw [hlin_v.eval_sub x₁ x₂, sub_pow_natCard_pow F₀ L v.val, mul_sub]
  have hlin_fintype : ∀ i : Fin (Module.finrank F₀ K), (fc c i).IsQLinearized (Fintype.card K) :=
    fun i ↦ by simpa [← Nat.card_eq_fintype_card] using h_lin c i
  let φ := FiniteField.frobeniusLinearMap K L
  let of := Module.AEval.of K L φ
  have hm_pos : 0 < Module.finrank F₀ K := Module.finrank_pos
  have hdet_y : (linearizedFiberMatrix F₀ K (ac c) (fc c)).det • of y = 0 := by
    have h0 := det_smul_eq_zero_of_sum_smul_eq_zero
      (linearizedFiberMatrix F₀ K (ac c) (fc c))
      (fun j : Fin (Module.finrank F₀ K) ↦ of (y ^ Nat.card F₀ ^ j.val))
      (linearizedFiberMatrix_row_sum_eq_zero F₀ K L (ac c) (fc c) hlin_fintype hsum_y)
      ⟨0, hm_pos⟩
    simpa [of] using h0
  have hgeom_y :
      (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j) • of y = 0 :=
    geomSum_smul_of_eq_zero_of_trace_eq_zero K L hy_tr
  -- Step 3: conclude `y = 0` from Bézout coprimality of `det A_c` and `∑ j < e, X ^ j`
  obtain ⟨U, V, hUV⟩ := h_coprime c
  have hof_y0 : of y = 0 := by
    calc of y = (1 : K[X]) • of y := (one_smul K[X] (of y)).symm
      _ = (U * (linearizedFiberMatrix F₀ K (ac c) (fc c)).det +
            V * ∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j) • of y := by
            rw [hUV]
      _ = U • ((linearizedFiberMatrix F₀ K (ac c) (fc c)).det • of y) +
            V • ((∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j) • of y) := by
            rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hdet_y, hgeom_y, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp (of.injective (hof_y0.trans (map_zero of).symm))

/-- Quotient-polynomial formulation of `FiniteField.isPermutation_of_rPowLinearizedFiber`
using `((X ^ e - 1) / (X - 1))` in place of `∑ j ∈ Finset.range e, X ^ j`. -/
theorem isPermutation_of_rPowLinearizedFiber_div (F₀ K : Type*) {L : Type*}
    [Field F₀] [Finite F₀] [Field K] [Finite K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {P : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L (P.eval x) = fBar.eval (Algebra.trace K L x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Nat.card K))
    (h_fiber : ∀ c : K, ∀ x : L, Algebra.trace K L x = c →
      P.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.val) + bc c)
    (h_coprime : ∀ c : K,
      IsCoprime (linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (((X : K[X]) ^ Module.finrank K L - 1) / (X - 1))) :
    P.IsPermutation := by
  refine isPermutation_of_rPowLinearizedFiber F₀ K fc ac bc h_comm h_lin h_fiber fun c ↦ ?_
  have hdiv : (((X : K[X]) ^ Module.finrank K L - 1) / (X - 1)) =
      ∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j := by
    rw [← Polynomial.divByMonic_eq_div _ (by simpa using monic_X_sub_C (1 : K)),
      ← Polynomial.tracePoly_def,
      Polynomial.X_pow_sub_one_divByMonic_X_sub_one]
  exact hdiv ▸ h_coprime c

/-- Euclidean-GCD formulation of `FiniteField.isPermutation_of_rPowLinearizedFiber`
assuming `EuclideanDomain.gcd (det A_c) ((X ^ e - 1) / (X - 1)) = 1`. -/
theorem isPermutation_of_rPowLinearizedFiber_gcd (F₀ K : Type*) {L : Type*}
    [Field F₀] [Finite F₀] [Field K] [Finite K] [DecidableEq K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {P : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L (P.eval x) = fBar.eval (Algebra.trace K L x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Nat.card K))
    (h_fiber : ∀ c : K, ∀ x : L, Algebra.trace K L x = c →
      P.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.val) + bc c)
    (h_gcd : ∀ c : K,
      EuclideanDomain.gcd (linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (((X : K[X]) ^ Module.finrank K L - 1) / (X - 1)) = 1) :
    P.IsPermutation := by
  refine isPermutation_of_rPowLinearizedFiber_div F₀ K fc ac bc h_comm h_lin h_fiber fun c ↦ ?_
  set D := (linearizedFiberMatrix F₀ K (ac c) (fc c)).det
  set Q := ((X : K[X]) ^ Module.finrank K L - 1) / (X - 1)
  refine ⟨EuclideanDomain.gcdA D Q, EuclideanDomain.gcdB D Q, ?_⟩
  rw [mul_comm _ D, mul_comm _ Q, ← EuclideanDomain.gcd_eq_gcd_ab, h_gcd c]

/-- Existential-witness formulation of `FiniteField.isPermutation_of_rPowLinearizedFiber`
where each fiber $c \in K$ supplies its own $(f_c, a_c, b_c)$ satisfying the $q$-linearization,
fiber restriction, and determinant coprimality conditions. -/
theorem isPermutation_of_rPowLinearizedFiber_exists (F₀ K : Type*) {L : Type*}
    [Field F₀] [Finite F₀] [Field K] [Finite K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {P : L[X]}
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L (P.eval x) = fBar.eval (Algebra.trace K L x))
    (h_fiber : ∀ c : K,
      ∃ (fc : Fin (Module.finrank F₀ K) → F₀[X])
        (ac : Fin (Module.finrank F₀ K) → K) (bc : L),
        (∀ i : Fin (Module.finrank F₀ K), (fc i).IsQLinearized (Nat.card K)) ∧
        (∀ x : L, Algebra.trace K L x = c →
          P.eval x = (∑ i : Fin (Module.finrank F₀ K),
            algebraMap K L (ac i) *
              ((fc i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.val) + bc) ∧
        IsCoprime (linearizedFiberMatrix F₀ K ac fc).det
          (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j)) :
    P.IsPermutation := by
  classical
  choose fc ac bc hlin hrep hcop using h_fiber
  exact isPermutation_of_rPowLinearizedFiber F₀ K fc ac bc h_comm hlin hrep hcop

end FiberCriterion

/-! ### 3. Characteristic-2 Coprimality Helpers and Concrete Tower Witnesses -/

section CharTwoCoprimality

/-- Over any field $K$ of characteristic $2$ and any $e \in \mathbb{N}$ with $5 \nmid e$, the
fifth cyclotomic polynomial $1 + X + X^2 + X^3 + X^4 \in K[X]$ is coprime to
$\sum_{j=0}^{e-1} X^j$. -/
theorem isCoprime_one_add_X_pow_four_geomSum_of_charTwo {K : Type*} [Field K] [CharP K 2]
    {e : ℕ} (he : ¬ 5 ∣ e) :
    IsCoprime (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : K[X])
      (∑ j ∈ Finset.range e, (X : K[X]) ^ j) := by
  set P : K[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4
  set Q : K[X] := ∑ j ∈ Finset.range e, (X : K[X]) ^ j
  have hP0 : P ≠ 0 := by
    intro h0
    have hc : P.coeff 4 = 0 := by rw [h0, coeff_zero]
    have hc1 : P.coeff 4 = 1 := by simp [P, coeff_one, coeff_X]
    exact one_ne_zero (hc1.symm.trans hc)
  refine isCoprime_of_irreducible_dvd (fun ⟨h, _⟩ ↦ hP0 h) fun h h_irr hP hQ ↦ ?_
  have : Fact (Irreducible h) := ⟨h_irr⟩
  let E := AdjoinRoot h
  let α : E := AdjoinRoot.root h
  have : CharP E 2 := (RingHom.charP_iff (algebraMap K E) (RingHom.injective _) 2).mp ‹_›
  have haP : aeval α P = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hP
  have haQ : aeval α Q = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hQ
  have hsumP : 1 + α + α ^ 2 + α ^ 3 + α ^ 4 = 0 := by
    simpa [P] using haP
  have hpow5 : α ^ 5 = 1 := by
    rw [← sub_eq_zero]
    calc α ^ 5 - 1 = (α - 1) * (1 + α + α ^ 2 + α ^ 3 + α ^ 4) := by ring
      _ = 0 := by rw [hsumP, mul_zero]
  have hne1 : α ≠ 1 := by
    intro h1
    rw [h1] at hsumP
    have h1' : (1 : E) = 0 := by
      calc (1 : E) = (1 + 1) + (1 + 1) + 1 := by
            rw [CharTwo.add_self_eq_zero (1 : E), zero_add, zero_add]
        _ = 1 + 1 + 1 ^ 2 + 1 ^ 3 + 1 ^ 4 := by ring
        _ = 0 := hsumP
    exact one_ne_zero h1'
  have hord5 : orderOf α = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp (orderOf_dvd_of_pow_eq_one hpow5) with h1 | h5
    · exact False.elim (hne1 (by simpa [h1] using pow_orderOf_eq_one α))
    · exact h5
  have hsumQ : ∑ j ∈ Finset.range e, α ^ j = 0 := by
    simpa [Q] using haQ
  have hpow_e : α ^ e = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul α e, hsumQ, zero_mul]
  exact he (hord5 ▸ orderOf_dvd_of_pow_eq_one hpow_e)

/-- Over any commutative ring $K$, every monomial $X^k \in K[X]$ is coprime to
$\sum_{j=0}^{e-1} X^j$ whenever $0 < e$. -/
theorem isCoprime_X_pow_geomSum {K : Type*} [CommRing K] (k : ℕ) {e : ℕ} (he : 0 < e) :
    IsCoprime ((X : K[X]) ^ k) (∑ j ∈ Finset.range e, (X : K[X]) ^ j) := by
  refine IsCoprime.pow_left ⟨-∑ j ∈ Finset.range (e - 1), (X : K[X]) ^ j, 1, ?_⟩
  have hsum : (∑ j ∈ Finset.range e, (X : K[X]) ^ j) =
      X * (∑ j ∈ Finset.range (e - 1), (X : K[X]) ^ j) + 1 := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, Finset.sum_range_succ']
    simp [pow_succ', Finset.mul_sum]
  rw [hsum]
  ring

end CharTwoCoprimality

section Witnesses

private lemma charTwo_add_pow_four {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [CharTwo.add_sq]
    _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by rw [CharTwo.add_sq]
    _ = a ^ 4 + b ^ 4 := by ring

private lemma pow_three_eq_one_of_pow_four_eq_self {F : Type*} [Field F] {x : F}
    (hx0 : x ≠ 0) (hx4 : x ^ 4 = x) : x ^ 3 = 1 := by
  have hx4' : x * x ^ 3 = x * 1 := by linear_combination hx4
  exact mul_left_cancel₀ hx0 hx4'

private lemma sum_finrank_two {F₀ K M : Type*} [Field F₀] [Field K] [Algebra F₀ K]
    [AddCommMonoid M] (hm : Module.finrank F₀ K = 2)
    (g : Fin (Module.finrank F₀ K) → M) :
    (∑ i : Fin (Module.finrank F₀ K), g i) =
      g ⟨0, hm ▸ Nat.zero_lt_two⟩ + g ⟨1, hm ▸ Nat.one_lt_two⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm g, Fin.sum_univ_two]
  rfl

private lemma det_linearizedFiberMatrix_fin_two (F₀ K : Type*) [Field F₀] [Field K]
    [Algebra F₀ K] (hm : Module.finrank F₀ K = 2)
    (a : Fin (Module.finrank F₀ K) → K) (f : Fin (Module.finrank F₀ K) → F₀[X]) :
    (linearizedFiberMatrix F₀ K a f).det =
      (C (a ⟨0, by omega⟩) *
        ((f ⟨0, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) *
      (C (a ⟨0, by omega⟩ ^ Nat.card F₀) *
        ((f ⟨0, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) -
      (C (a ⟨1, by omega⟩) *
        ((f ⟨1, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) *
      (C (a ⟨1, by omega⟩ ^ Nat.card F₀) *
        ((f ⟨1, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K) * X) := by
  rw [← Matrix.det_reindex_self (finCongr hm), Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h0_eq : (finCongr hm).symm 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h1_eq : (finCongr hm).symm 1 = ⟨1, by omega⟩ := Fin.ext (by simp)
  rw [h0_eq, h1_eq,
    linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    linearizedFiberMatrix_apply_lt F₀ K a f (by dsimp only; omega)]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    show Module.finrank F₀ K + 0 - 1 = 1 by omega]

/-- Existence of a `ZMod 2`-algebra embedding `GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 6`. -/
theorem exists_algHom_galoisField_two_two_six :
    Nonempty (GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 6) := by
  have h2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (n := 2) (by decide)
  have h6 : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 :=
    GaloisField.finrank 2 (n := 6) (by decide)
  exact FiniteField.nonempty_algHom_of_finrank_dvd (by rw [h2, h6]; decide)

/-- Existence of a `ZMod 2`-algebra embedding `GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 4`. -/
theorem exists_algHom_galoisField_two_two_four :
    Nonempty (GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 4) := by
  have h2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (n := 2) (by decide)
  have h4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (n := 4) (by decide)
  exact FiniteField.nonempty_algHom_of_finrank_dvd (by rw [h2, h4]; decide)

/-- Concrete positive witness on $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{64}$
($m = 2$, $e = 3$, $5 \nmid 3$): the nonlinear polynomial
$S_3(X) + (X + S_3(X)^3 X^4)^2 \in \mathbb{F}_{64}[X]$ (with $S_3(X) = X + X^4 + X^{16}$) is a
permutation polynomial of $\mathbb{F}_{64}$ via
`FiniteField.isPermutation_of_rPowLinearizedFiber`, with $\det A_0 = X$ and
$\det A_c = 1 + X + X^2 + X^3 + X^4$ for $c \neq 0$. -/
theorem isPermutation_rPowLinearizedFiber_witness_galoisField_two_six :
    let S : (GaloisField 2 6)[X] := X + X ^ 4 + X ^ 16
    (S + (X + S ^ 3 * X ^ 4) ^ 2).IsPermutation := by
  classical
  obtain ⟨φ⟩ := exists_algHom_galoisField_two_two_six
  algebraize [φ.toRingHom]
  let F₀ := ZMod 2
  let K := GaloisField 2 2
  let L := GaloisField 2 6
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  have hr : Nat.card F₀ = 2 := Nat.card_zmod 2
  have hm : Module.finrank F₀ K = 2 := GaloisField.finrank 2 (n := 2) (by decide)
  have hq : Nat.card K = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := F₀) (V := K), hr, hm]
    norm_num
  have hq_ft : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans hq
  have he : Module.finrank K L = 3 := by
    have hmul := Module.finrank_mul_finrank F₀ K L
    have h6 : Module.finrank F₀ L = 6 := GaloisField.finrank 2 (n := 6) (by decide)
    rw [hm, h6] at hmul
    omega
  have hcharK : CharP K 2 := (Algebra.charP_iff F₀ K 2).mp inferInstance
  have hcharL : CharP L 2 := (Algebra.charP_iff F₀ L 2).mp inferInstance
  have h_tr_eq : ∀ x : L, algebraMap K L (Algebra.trace K L x) = x + x ^ 4 + x ^ 16 := by
    intro x
    rw [FiniteField.algebraMap_trace_eq_sum_pow K L x, he, hq]
    simp [Finset.sum_range_succ, add_assoc]
  -- Step 1: verify trace commutation with `fBar = X`
  have h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L
        ((X + X ^ 4 + X ^ 16 + (X + (X + X ^ 4 + X ^ 16) ^ 3 * X ^ 4) ^ 2 : L[X]).eval x) =
        fBar.eval (Algebra.trace K L x) := by
    refine ⟨X, Polynomial.isPermutation_X, fun x ↦ ?_⟩
    apply (algebraMap K L).injective
    rw [eval_X]
    set c : K := Algebra.trace K L x
    set s : L := algebraMap K L c
    have h3 : (3 : K) = 1 := by
      calc (3 : K) = 2 + 1 := by ring
        _ = 1 := by rw [CharTwo.two_eq_zero (R := K), zero_add]
    have htr_s' : Algebra.trace K L s = c := by
      rw [Algebra.trace_algebraMap, he, nsmul_eq_mul]
      norm_num
      rw [h3, one_mul]
    have hs4 : s ^ 4 = s := by
      have hc4 : c ^ 4 = c := by simpa [hq_ft] using FiniteField.pow_card c
      rw [← map_pow, hc4]
    have h_quad_tr : Algebra.trace K L ((x + s ^ 3 * x ^ 4) ^ 2) = 0 := by
      apply (algebraMap K L).injective
      rw [map_zero, h_tr_eq]
      have hx64 : x ^ 64 = x := by
        have h6 : Module.finrank F₀ L = 6 := GaloisField.finrank 2 (n := 6) (by decide)
        have hcardL : Fintype.card L = 64 := by
          rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F₀) (V := L), hr, h6]
          norm_num
        simpa [hcardL] using FiniteField.pow_card x
      have h1 : (x + s ^ 3 * x ^ 4) ^ 2 = x ^ 2 + s ^ 6 * x ^ 8 := by
        rw [CharTwo.add_sq, mul_pow, ← pow_mul, ← pow_mul]
      have h2 : (x ^ 2 + s ^ 6 * x ^ 8) ^ 4 = x ^ 8 + s ^ 24 * x ^ 32 := by
        rw [charTwo_add_pow_four, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h3p : (x ^ 2 + s ^ 6 * x ^ 8) ^ 16 = x ^ 32 + s ^ 96 * x ^ 128 := by
        calc (x ^ 2 + s ^ 6 * x ^ 8) ^ 16
            = ((x ^ 2 + s ^ 6 * x ^ 8) ^ 4) ^ 4 := by ring
          _ = (x ^ 8 + s ^ 24 * x ^ 32) ^ 4 := by rw [h2]
          _ = (x ^ 8) ^ 4 + (s ^ 24 * x ^ 32) ^ 4 := by rw [charTwo_add_pow_four]
          _ = x ^ 32 + s ^ 96 * x ^ 128 := by ring
      have hs6 : s ^ 6 = s ^ 3 := by
        calc s ^ 6 = s ^ 4 * s ^ 2 := by ring
          _ = s ^ 3 := by rw [hs4]; ring
      have hs24 : s ^ 24 = s ^ 3 := by
        calc s ^ 24 = (s ^ 4) ^ 6 := by ring
          _ = s ^ 6 := by rw [hs4]
          _ = s ^ 3 := hs6
      have hs96 : s ^ 96 = s ^ 3 := by
        calc s ^ 96 = (s ^ 24) ^ 4 := by ring
          _ = (s ^ 3) ^ 4 := by rw [hs24]
          _ = (s ^ 4) ^ 3 := by ring
          _ = s ^ 3 := by rw [hs4]
      have hx128 : x ^ 128 = x ^ 2 := by
        calc x ^ 128 = (x ^ 64) ^ 2 := by ring
          _ = x ^ 2 := by rw [hx64]
      rw [h1, h2, h3p, hs24, hs6, hs96, hx128]
      by_cases hs0 : s = 0
      · have hs_tr0 : x + x ^ 4 + x ^ 16 = 0 := (h_tr_eq x).symm.trans hs0
        simp only [hs0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
        calc x ^ 2 + x ^ 8 + x ^ 32
            = x ^ 2 + (x ^ 4) ^ 2 + (x ^ 16) ^ 2 := by ring
          _ = (x + x ^ 4) ^ 2 + (x ^ 16) ^ 2 := by rw [← CharTwo.add_sq]
          _ = (x + x ^ 4 + x ^ 16) ^ 2 := by rw [← CharTwo.add_sq]
          _ = 0 := by rw [hs_tr0, sq, zero_mul]
      · rw [pow_three_eq_one_of_pow_four_eq_self hs0 hs4]
        calc x ^ 2 + 1 * x ^ 8 + (x ^ 8 + 1 * x ^ 32) + (x ^ 32 + 1 * x ^ 2)
            = (x ^ 2 + x ^ 2) + (x ^ 8 + x ^ 8) + (x ^ 32 + x ^ 32) := by ring
          _ = 0 := by simp only [CharTwo.add_self_eq_zero]
    have hx_tr : x + x ^ 4 + x ^ 16 = s := (h_tr_eq x).symm
    have heval : (X + X ^ 4 + X ^ 16 + (X + (X + X ^ 4 + X ^ 16) ^ 3 * X ^ 4) ^ 2 : L[X]).eval x =
        s + (x + s ^ 3 * x ^ 4) ^ 2 := by
      simp only [eval_add, eval_X, eval_pow, eval_mul, hx_tr]
    rw [heval, map_add, htr_s', h_quad_tr, add_zero]
  -- Step 2: construct the fiber decomposition `(fc, ac, bc)` and verify `4`-linearization
  let fc : K → Fin (Module.finrank F₀ K) → F₀[X] := fun c i ↦
    if c = 0 then (if i.val = 0 then 0 else X)
    else (if i.val = 0 then X + X ^ 4 + X ^ 16 else X + X ^ 4)
  let ac : K → Fin (Module.finrank F₀ K) → K := fun c i ↦
    if c = 0 then (if i.val = 0 then 0 else 1) else 1
  let bc : K → L := fun _ ↦ 0
  have h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K), (fc c i).IsQLinearized (Nat.card K) := by
    intro c i
    rw [hq]
    dsimp [fc]
    split_ifs
    · exact Polynomial.IsQLinearized.zero 4
    · exact Polynomial.IsQLinearized.X 4
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      have h16 : (X ^ 16 : F₀[X]) = X ^ 4 ^ 2 := by norm_num
      rw [h4, h16]
      exact ((Polynomial.IsQLinearized.X 4).add
        (Polynomial.IsQLinearized.X_pow 4 1)).add
          (Polynomial.IsQLinearized.X_pow 4 2)
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      rw [h4]
      exact (Polynomial.IsQLinearized.X 4).add (Polynomial.IsQLinearized.X_pow 4 1)
  have h_fiber : ∀ c : K, ∀ x : L, Algebra.trace K L x = c →
      (X + X ^ 4 + X ^ 16 + (X + (X + X ^ 4 + X ^ 16) ^ 3 * X ^ 4) ^ 2 : L[X]).eval x =
        (∑ i : Fin (Module.finrank F₀ K),
          algebraMap K L (ac c i) *
            ((fc c i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.val) + bc c := by
    intro c x hxc
    rw [sum_finrank_two hm, hr]
    have htr_x : x + x ^ 4 + x ^ 16 = algebraMap K L c := by rw [← hxc, h_tr_eq]
    by_cases hc0 : c = 0
    · have htr0 : x + x ^ 4 + x ^ 16 = 0 := by simpa [hc0] using htr_x
      simp [fc, ac, bc, hc0, htr0]
    · have hc4 : c ^ 4 = c := by simpa [hq_ft] using FiniteField.pow_card c
      have htr_c3 : (x + x ^ 4 + x ^ 16) ^ 3 = 1 := by
        rw [htr_x, ← map_pow, pow_three_eq_one_of_pow_four_eq_self hc0 hc4, map_one]
      dsimp only [fc, ac, bc]
      simp only [hc0, Nat.one_ne_zero, ↓reduceIte, map_one, one_mul, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_pow, pow_zero, pow_one, add_zero, eval_add,
        eval_X, eval_pow, eval_mul, htr_c3]
  -- Step 3: verify determinant coprimality on every fiber `c : K`
  have h_coprime : ∀ c : K,
      IsCoprime (linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j) := by
    intro c
    rw [he, det_linearizedFiberMatrix_fin_two F₀ K hm, hq, hr]
    by_cases hc0 : c = 0
    · have hdet_eq :
          (C (ac c ⟨0, by omega⟩) *
            ((fc c ⟨0, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) *
          (C (ac c ⟨0, by omega⟩ ^ 2) *
            ((fc c ⟨0, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) -
          (C (ac c ⟨1, by omega⟩) *
            ((fc c ⟨1, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) *
          (C (ac c ⟨1, by omega⟩ ^ 2) *
            ((fc c ⟨1, by omega⟩).qAssociate 4).map
              (algebraMap F₀ K) * X) = -X := by
        simp [fc, ac, hc0]
      rw [hdet_eq]
      simpa using (isCoprime_X_pow_geomSum (K := K) 1 (by decide)).neg_left
    · have hdet_eq :
          (C (ac c ⟨0, by omega⟩) *
            ((fc c ⟨0, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) *
          (C (ac c ⟨0, by omega⟩ ^ 2) *
            ((fc c ⟨0, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) -
          (C (ac c ⟨1, by omega⟩) *
            ((fc c ⟨1, by omega⟩).qAssociate 4).map (algebraMap F₀ K)) *
          (C (ac c ⟨1, by omega⟩ ^ 2) *
            ((fc c ⟨1, by omega⟩).qAssociate 4).map
              (algebraMap F₀ K) * X) =
          1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
        dsimp only [fc, ac]
        simp only [hc0, Nat.one_ne_zero, ↓reduceIte, one_pow, map_one, one_mul,
          show (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 from by norm_num,
          show (X ^ 16 : F₀[X]) = X ^ 4 ^ 2 from by norm_num,
          Polynomial.qAssociate_add,
          Polynomial.qAssociate_X (R := F₀) (q := 4) (by decide),
          Polynomial.qAssociate_X_pow (R := F₀) (q := 4) (by decide),
          Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
          Polynomial.map_pow]
        ring
      rw [hdet_eq]
      exact isCoprime_one_add_X_pow_four_geomSum_of_charTwo (by decide)
  exact isPermutation_of_rPowLinearizedFiber F₀ K fc ac bc h_comm h_lin h_fiber h_coprime

/-- Sharpness counterexample on $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$
($m = 2$, $e = 2$): for $u \in \mathbb{F}_{16}$ with
$\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_4}(u) = 1$, the polynomial
$P(X) = u(X + X^4) + X + X^2 \in \mathbb{F}_{16}[X]$ satisfies the trace-commutation and
$4$-linearized fiber conditions, yet $\det A_c = 1 + X$ divides $\sum_{j=0}^1 X^j = 1 + X$
(failing coprimality) and $P(0) = 0 = P(1)$, so $P$ is not a permutation polynomial. -/
theorem exists_sharpness_counterexample_galoisField_two_four :
    ∃ (P : (GaloisField 2 4)[X]) (φ : GaloisField 2 2 →ₐ[ZMod 2] GaloisField 2 4),
      let _ := φ.toAlgebra
      have : IsScalarTower (ZMod 2) (GaloisField 2 2) (GaloisField 2 4) :=
        IsScalarTower.of_algHom φ
      ¬ P.IsPermutation ∧
      (∃ fBar : (GaloisField 2 2)[X], fBar.IsPermutation ∧
        ∀ x : GaloisField 2 4,
          Algebra.trace (GaloisField 2 2) (GaloisField 2 4) (P.eval x) =
            fBar.eval (Algebra.trace (GaloisField 2 2) (GaloisField 2 4) x)) ∧
      ∃ (fc : GaloisField 2 2 →
          Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) → (ZMod 2)[X])
        (ac : GaloisField 2 2 →
          Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) → GaloisField 2 2)
        (bc : GaloisField 2 2 → GaloisField 2 4),
        (∀ c i, (fc c i).IsQLinearized (Nat.card (GaloisField 2 2))) ∧
        (∀ c x, Algebra.trace (GaloisField 2 2) (GaloisField 2 4) x = c →
          P.eval x = (∑ i, algebraMap (GaloisField 2 2) (GaloisField 2 4) (ac c i) *
            ((fc c i).map (algebraMap (ZMod 2) (GaloisField 2 4))).eval x ^
              Nat.card (ZMod 2) ^ i.val) + bc c) ∧
        (∀ c, (linearizedFiberMatrix (ZMod 2) (GaloisField 2 2) (ac c) (fc c)).det = 1 + X ∧
          ¬ IsCoprime
            (linearizedFiberMatrix (ZMod 2) (GaloisField 2 2) (ac c) (fc c)).det
            (∑ j ∈ Finset.range (Module.finrank (GaloisField 2 2) (GaloisField 2 4)),
              (X : (GaloisField 2 2)[X]) ^ j)) := by
  classical
  obtain ⟨φ⟩ := exists_algHom_galoisField_two_two_four
  algebraize [φ.toRingHom]
  let F₀ := ZMod 2
  let K := GaloisField 2 2
  let L := GaloisField 2 4
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  have hr : Nat.card F₀ = 2 := Nat.card_zmod 2
  have hm : Module.finrank F₀ K = 2 := GaloisField.finrank 2 (n := 2) (by decide)
  have hq : Nat.card K = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := F₀) (V := K), hr, hm]
    norm_num
  have he : Module.finrank K L = 2 := by
    have hmul := Module.finrank_mul_finrank F₀ K L
    have h4 : Module.finrank F₀ L = 4 := GaloisField.finrank 2 (n := 4) (by decide)
    rw [hm, h4] at hmul
    omega
  have hcharK : CharP K 2 := (Algebra.charP_iff F₀ K 2).mp inferInstance
  have hcharL : CharP L 2 := (Algebra.charP_iff F₀ L 2).mp inferInstance
  obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := K) (L := L) (1 : K)
  let P : L[X] := C u * (X + X ^ 4) + X + X ^ 2
  refine ⟨P, φ, ?_, ?_, ?_⟩
  -- Step 1: non-permutation via `P.eval 0 = 0 = P.eval 1`
  · intro hperm
    have h0 : P.eval (0 : L) = 0 := by simp [P]
    have h1 : P.eval (1 : L) = 0 := by
      simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow]
      calc u * (1 + 1) + 1 + 1 = u * (1 + 1) + (1 + 1) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero (1 : L), mul_zero, add_zero]
    exact one_ne_zero (hperm.1 (h1.trans h0.symm))
  -- Step 2: trace commutation with `fBar = X ^ 2`
  · have h_tr_eq : ∀ x : L, algebraMap K L (Algebra.trace K L x) = x + x ^ 4 := by
      intro x
      rw [FiniteField.algebraMap_trace_eq_sum_pow K L x, he, hq]
      simp [Finset.sum_range_succ]
    refine ⟨X ^ 2, (FiniteField.isPermutation_X_pow_iff (K := K) (n := 2) (by decide)).mpr
      (by rw [hq]; decide), fun x ↦ ?_⟩
    apply (algebraMap K L).injective
    rw [eval_pow, eval_X, map_pow]
    have hmul_tr : Algebra.trace K L (u * algebraMap K L (Algebra.trace K L x)) =
        Algebra.trace K L x := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, hu, smul_eq_mul, mul_one]
    have htr_x2 : Algebra.trace K L (x ^ 2) = (Algebra.trace K L x) ^ 2 := by
      apply (algebraMap K L).injective
      simp only [map_pow, h_tr_eq, CharTwo.add_sq, ← pow_mul]
    have hx4 : x + x ^ 4 = algebraMap K L (Algebra.trace K L x) := (h_tr_eq x).symm
    have heval : P.eval x = u * algebraMap K L (Algebra.trace K L x) + (x + x ^ 2) := by
      simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow, hx4]
      ring
    rw [heval, LinearMap.map_add, hmul_tr, LinearMap.map_add, htr_x2]
    simp only [map_add, map_pow]
    calc algebraMap K L (Algebra.trace K L x) +
          (algebraMap K L (Algebra.trace K L x) + algebraMap K L (Algebra.trace K L x) ^ 2)
        = (algebraMap K L (Algebra.trace K L x) + algebraMap K L (Algebra.trace K L x)) +
            algebraMap K L (Algebra.trace K L x) ^ 2 := by ring
      _ = algebraMap K L (Algebra.trace K L x) ^ 2 := by
          rw [CharTwo.add_self_eq_zero, zero_add]
  -- Step 3: construct the fiber decomposition and prove `det A_c = 1 + X` fails coprimality
  · let fc : K → Fin (Module.finrank F₀ K) → F₀[X] := fun _ _ ↦ X
    let ac : K → Fin (Module.finrank F₀ K) → K := fun _ _ ↦ 1
    let bc : K → L := fun c ↦ algebraMap K L c * u
    refine ⟨fc, ac, bc, fun _ _ ↦ hq ▸ Polynomial.IsQLinearized.X 4,
      fun c x hxc ↦ ?_, fun c ↦ ?_⟩
    · rw [sum_finrank_two hm, hr]
      have htr_x : x + x ^ 4 = algebraMap K L c := by
        rw [← hxc, FiniteField.algebraMap_trace_eq_sum_pow K L x, he, hq]
        simp [Finset.sum_range_succ]
      simp [fc, ac, bc, P, htr_x]
      ring
    · have hdet1X : (linearizedFiberMatrix F₀ K (ac c) (fc c)).det = 1 + X := by
        rw [det_linearizedFiberMatrix_fin_two F₀ K hm, hq]
        simp only [fc, ac, one_pow, map_one, one_mul,
          Polynomial.qAssociate_X (R := F₀) (q := 4) (by decide)]
        simpa using CharTwo.sub_eq_add (1 : K[X]) X
      refine ⟨hdet1X, fun hcop ↦ ?_⟩
      rw [hdet1X, he] at hcop
      have hsum2_poly : (∑ j ∈ Finset.range 2, (X : K[X]) ^ j) = 1 + X := by
        simp [Finset.sum_range_succ]
      rw [hsum2_poly] at hcop
      have hunit : IsUnit (1 + X : K[X]) := by
        obtain ⟨U, V, hUV⟩ := hcop
        refine ⟨⟨1 + X, U + V, ?_, ?_⟩, rfl⟩
        · linear_combination hUV
        · linear_combination hUV
      have hdeg1 : (1 + X : K[X]).natDegree = 1 := by compute_degree!
      have hdeg0 : (1 + X : K[X]).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega

/-- Direct non-injectivity witness for $X + X^4$ on $\mathbb{F}_{16}$:
$0^1 + 0^4 = 0 = 1^1 + 1^4$. -/
theorem not_isPermutation_X_add_X_pow_four_galoisField_two_four :
    ¬ (X + X ^ 4 : (GaloisField 2 4)[X]).IsPermutation := by
  intro hperm
  have hchar : CharP (GaloisField 2 4) 2 := inferInstance
  have h0 : (X + X ^ 4 : (GaloisField 2 4)[X]).eval 0 = 0 := by simp
  have h1 : (X + X ^ 4 : (GaloisField 2 4)[X]).eval 1 = 0 := by
    simp [CharTwo.add_self_eq_zero (1 : GaloisField 2 4)]
  exact one_ne_zero (hperm.1 (h1.trans h0.symm))

end Witnesses

end FiniteField
