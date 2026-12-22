module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Polynomial.Dickson
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Dickson Trace Polynomials, Girard–Newton Power Sums, and Linear Power-Sum Pairings

This module develops the algebraic infrastructure underlying $q$-scaled Chebyshev (first-kind
Dickson) trace polynomials and formal Girard–Newton power-sum evaluations:

1. **First-kind Dickson trace polynomials (`Polynomial.dickson 1 q r`)**: explicit quadratic and
   cubic expansions, algebra evaluation identities $D_r(u + v, q) = u^r + v^r$ for $u v = q$ and
   $D_r(z + q / z, q) = z^r + (q / z)^r$, computable coefficient recursion
   `Polynomial.dicksonOneCoeff`, exact degree, monicity, and parity vanishing.
2. **Formal univariate Girard–Newton power sums (`Polynomial.newtonPowerSum`)**: computable
   univariate power-sum recursion $S_k(g, h) \in R$ at formal genus $g$, bridged directly to Layer 2
   `TauCeti.newtonMvPolynomial` via `Polynomial.newtonPowerSum_eq_aeval_newtonMvPolynomial`,
   compatibility with ring homomorphisms, and root-power sum identities over integral domains and
   splitting fields.
3. **Linear power-sum pairings (`Polynomial.powerSumSeqEval` and `Polynomial.powerSumEval`)**:
   $R$-linear pairings evaluating polynomials along arbitrary sequences $S : \mathbb{N} \to R$ and
   along `Polynomial.newtonPowerSum`, together with root-sum evaluation formulas.

## Main declarations

- `Polynomial.dickson_one_two`, `Polynomial.dickson_one_three`,
  `Polynomial.aeval_dickson_one_of_mul_eq`, `Polynomial.aeval_dickson_one_add_div`: low-degree
  formulas and Joukowsky–Dickson evaluation identities for `Polynomial.dickson 1 q r`.
- `Polynomial.dicksonOneCoeff`, `Polynomial.coeff_dickson_one`,
  `Polynomial.dicksonOneCoeff_eq_zero_of_lt`, `Polynomial.dicksonOneCoeff_self`,
  `Polynomial.natDegree_dickson_one`, `Polynomial.monic_dickson_one`,
  `Polynomial.dicksonOneCoeff_eq_zero_of_odd_add`: computable coefficient recursion, degree,
  monicity, and parity vanishing for first-kind Dickson polynomials.
- `Polynomial.newtonPowerSum`, `Polynomial.newtonPowerSum_eq_aeval_newtonMvPolynomial`,
  `Polynomial.newtonPowerSum_eq_sum_roots`, `Polynomial.cast_newtonPowerSum_eq_sum_roots_map`:
  computable formal Girard–Newton power sums, multivariate Newton polynomial bridge, and root-sum
  realizations.
- `Polynomial.powerSumSeqEval`, `Polynomial.powerSumSeqEvalLinearMap`, `Polynomial.powerSumEval`,
  `Polynomial.powerSumEvalLinearMap`, `Polynomial.cast_powerSumEval_eq_sum_roots_aeval`: linear
  polynomial pairings against sequences and formal Newton power sums.
-/

@[expose] public section

open scoped BigOperators

namespace Polynomial

section DicksonFirstKind

variable {R : Type*} [CommRing R]

/-- Explicit quadratic formula $D_2(X, q) = X^2 - 2q$ for the second Dickson polynomial of the
first kind. -/
theorem dickson_one_two (q : R) : dickson 1 q 2 = X ^ 2 - C (2 * q) := by
  rw [dickson_add_two, dickson_one, dickson_zero, Nat.cast_one, map_mul, map_ofNat]
  ring

/-- Explicit cubic formula $D_3(X, q) = X^3 - 3q X$ for the third Dickson polynomial of the first
kind. -/
theorem dickson_one_three (q : R) : dickson 1 q 3 = X ^ 3 - C (3 * q) * X := by
  rw [dickson_add_two, dickson_one_two, dickson_one]
  simp only [map_mul, map_ofNat]
  ring

/-- Over any commutative $R$-algebra $A$, if $u, v \in A$ satisfy $u v = \mathrm{algebraMap}(q)$,
then evaluating `Polynomial.dickson 1 q r` at $u + v$ gives $u^r + v^r$. -/
theorem aeval_dickson_one_of_mul_eq {A : Type*} [CommRing A] [Algebra R A] (q : R) (r : ℕ)
    {u v : A} (huv : u * v = algebraMap R A q) :
    aeval (u + v) (dickson 1 q r) = u ^ r + v ^ r := by
  rw [aeval_def, ← eval_map, map_dickson]
  exact dickson_one_eval_add huv r

/-- Over any field $K$ that is an $R$-algebra and any $z \in K^\times$, evaluating
`Polynomial.dickson 1 q r` at $z + q / z$ gives $z^r + (q / z)^r$. -/
theorem aeval_dickson_one_add_div {K : Type*} [Field K] [Algebra R K] (q : R) (r : ℕ) {z : K}
    (hz : z ≠ 0) :
    aeval (z + algebraMap R K q / z) (dickson 1 q r) = z ^ r + (algebraMap R K q / z) ^ r :=
  aeval_dickson_one_of_mul_eq q r (mul_div_cancel₀ (algebraMap R K q) hz)

/-- Computable coefficient recursion for first-kind Dickson polynomials `Polynomial.dickson 1 q r`
over a commutative ring $R$. -/
def dicksonOneCoeff (q : R) : ℕ → ℕ → R
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, _ + 2 => 0
  | r + 2, 0 => -q * dicksonOneCoeff q r 0
  | r + 2, k + 1 => dicksonOneCoeff q (r + 1) k - q * dicksonOneCoeff q r (k + 1)

/-- Match-expression unfolding of `Polynomial.dicksonOneCoeff`. -/
lemma dicksonOneCoeff_def (q : R) (r k : ℕ) :
    dicksonOneCoeff q r k =
      match r, k with
      | 0, 0 => 2
      | 0, _ + 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, _ + 2 => 0
      | m + 2, 0 => -q * dicksonOneCoeff q m 0
      | m + 2, j + 1 => dicksonOneCoeff q (m + 1) j - q * dicksonOneCoeff q m (j + 1) := by
  rcases r with _ | _ | m <;> rcases k with _ | _ | j <;> rfl

/-- Constant coefficient $v_{q, 0, 0} = 2$ of $D_0(X, q)$. -/
@[simp, grind =] lemma dicksonOneCoeff_zero_zero (q : R) : dicksonOneCoeff q 0 0 = 2 := rfl

/-- Higher coefficients $v_{q, 0, k + 1} = 0$ of $D_0(X, q)$. -/
@[simp, grind =]
lemma dicksonOneCoeff_zero_succ (q : R) (k : ℕ) : dicksonOneCoeff q 0 (k + 1) = 0 := rfl

/-- Constant coefficient $v_{q, 1, 0} = 0$ of $D_1(X, q)$. -/
@[simp, grind =] lemma dicksonOneCoeff_one_zero (q : R) : dicksonOneCoeff q 1 0 = 0 := rfl

/-- Linear coefficient $v_{q, 1, 1} = 1$ of $D_1(X, q)$. -/
@[simp, grind =] lemma dicksonOneCoeff_one_one (q : R) : dicksonOneCoeff q 1 1 = 1 := rfl

/-- Higher coefficients $v_{q, 1, k + 2} = 0$ of $D_1(X, q)$. -/
@[simp, grind =]
lemma dicksonOneCoeff_one_add_two (q : R) (k : ℕ) : dicksonOneCoeff q 1 (k + 2) = 0 := rfl

/-- Constant-term recurrence $v_{q, r + 2, 0} = -q \cdot v_{q, r, 0}$ for
`Polynomial.dicksonOneCoeff`. -/
@[simp, grind =]
lemma dicksonOneCoeff_add_two_zero (q : R) (r : ℕ) :
    dicksonOneCoeff q (r + 2) 0 = -q * dicksonOneCoeff q r 0 := rfl

/-- Coefficient recurrence $v_{q, r + 2, k + 1} = v_{q, r + 1, k} - q \cdot v_{q, r, k + 1}$ for
`Polynomial.dicksonOneCoeff`. -/
@[simp, grind =]
lemma dicksonOneCoeff_add_two_succ (q : R) (r k : ℕ) :
    dicksonOneCoeff q (r + 2) (k + 1) =
      dicksonOneCoeff q (r + 1) k - q * dicksonOneCoeff q r (k + 1) := rfl

/-- Coefficient agreement between `Polynomial.dickson 1 q r` and `Polynomial.dicksonOneCoeff`. -/
@[simp, grind =]
theorem coeff_dickson_one (q : R) (r k : ℕ) :
    (dickson 1 q r).coeff k = dicksonOneCoeff q r k := by
  induction r using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [dickson_zero, Nat.cast_one]
    have h31 : (3 - 1 : R[X]) = 2 := by norm_num
    rw [h31]
    rcases k with _ | k <;> simp
  | one => rcases k with _ | _ | k <;> simp [coeff_X]
  | more r ih0 ih1 =>
    rcases k with _ | k
    · simp [ih0 0]
    · rw [dickson_add_two, coeff_sub, mul_comm X, coeff_mul_X, coeff_C_mul, ih1 k,
        ih0 (k + 1), dicksonOneCoeff_add_two_succ]

/-- Above degree $r$, every coefficient of `Polynomial.dickson 1 q r` vanishes. -/
theorem dicksonOneCoeff_eq_zero_of_lt (q : R) {r k : ℕ} (hrk : r < k) :
    dicksonOneCoeff q r k = 0 := by
  induction r using Nat.twoStepInduction generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrk.ne'; rfl
  | one =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; rfl
  | more r ih0 ih1 =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [dicksonOneCoeff_add_two_succ, ih1 (by omega), ih0 (by omega)]; ring

/-- For $r \ge 1$, the degree-$r$ coefficient of `Polynomial.dickson 1 q r` equals $1$. -/
theorem dicksonOneCoeff_self (q : R) {r : ℕ} (hr : 1 ≤ r) :
    dicksonOneCoeff q r r = 1 := by
  induction r using Nat.twoStepInduction with
  | zero => omega
  | one => rfl
  | more r _ ih1 =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · rw [dicksonOneCoeff_add_two_succ, ih1 (by omega),
        dicksonOneCoeff_eq_zero_of_lt q (by omega : r < r + 2)]
      ring

/-- For $r \ge 1$ over a nontrivial commutative ring $R$, `Polynomial.dickson 1 q r` has exact
degree $r$. -/
theorem natDegree_dickson_one [Nontrivial R] (q : R) {r : ℕ} (hr : 1 ≤ r) :
    (dickson 1 q r).natDegree = r := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hrk ↦ ?_) ?_
  · rw [coeff_dickson_one, dicksonOneCoeff_eq_zero_of_lt q hrk]
  · rw [coeff_dickson_one, dicksonOneCoeff_self q hr]; exact one_ne_zero

/-- For $r \ge 1$, `Polynomial.dickson 1 q r` is monic. -/
theorem monic_dickson_one (q : R) {r : ℕ} (hr : 1 ≤ r) :
    (dickson 1 q r).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_dickson_one q hr, coeff_dickson_one, dicksonOneCoeff_self q hr]

/-- Parity vanishing of `Polynomial.dicksonOneCoeff`: whenever $r + k$ is odd, the $k$-th
coefficient of $D_r(X, q)$ vanishes. -/
theorem dicksonOneCoeff_eq_zero_of_odd_add (q : R) {r k : ℕ} (hodd : Odd (r + k)) :
    dicksonOneCoeff q r k = 0 := by
  induction r using Nat.twoStepInduction generalizing k with
  | zero =>
    rcases k with _ | k
    · simp at hodd
    · rfl
  | one =>
    rcases k with _ | _ | k
    · rfl
    · obtain ⟨m, hm⟩ := hodd; omega
    · rfl
  | more r ih0 ih1 =>
    rcases k with _ | k
    · have h0 : Odd (r + 0) := ⟨hodd.choose - 1, by have := hodd.choose_spec; omega⟩
      rw [dicksonOneCoeff_add_two_zero, ih0 h0, mul_zero]
    · have h1 : Odd ((r + 1) + k) := ⟨hodd.choose - 1, by have := hodd.choose_spec; omega⟩
      have h0 : Odd (r + (k + 1)) := ⟨hodd.choose - 1, by have := hodd.choose_spec; omega⟩
      rw [dicksonOneCoeff_add_two_succ, ih1 h1, ih0 h0]; ring

end DicksonFirstKind

section NewtonPowerSum

variable {R : Type*} [CommRing R]

private lemma esymm_fin_eq_zero {g m : ℕ} (hgm : g < m) :
    MvPolynomial.esymm (Fin g) R m = 0 := by
  rw [congrFun (MvPolynomial.esymm_eq_multiset_esymm (Fin g) R) m]
  exact Multiset.esymm_of_card_lt (by simpa using hgm)

private lemma sum_ico_esymm_psum_eq_neg_antidiagonal (g k : ℕ) :
    ∑ i ∈ Finset.Ico 1 k,
      (-1) ^ (i + 1) * MvPolynomial.esymm (Fin g) R i * MvPolynomial.psum (Fin g) R (k - i) =
    -∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      (-1) ^ a.1 * MvPolynomial.esymm (Fin g) R a.1 * MvPolynomial.psum (Fin g) R a.2 := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun i ↦ (i, k - i)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo]; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo, Finset.mem_Ico] at ha ⊢
    omega
  · intro _ _; rfl
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    exact Prod.ext rfl (by dsimp; omega)
  · intro i _; dsimp; rw [pow_succ, mul_neg_one, neg_mul, neg_mul]

private lemma newtonMvPolynomial_rec_le {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g) :
    TauCeti.newtonMvPolynomial R g k =
      (∑ i ∈ (Finset.Ico 1 k).attach,
        (-1 : MvPolynomial (Fin g) R) ^ (i.val + 1) *
          MvPolynomial.X ⟨i.val - 1, by have := Finset.mem_Ico.mp i.property; omega⟩ *
          TauCeti.newtonMvPolynomial R g (k - i.val)) +
        (-1 : MvPolynomial (Fin g) R) ^ (k + 1) * (k : MvPolynomial (Fin g) R) *
          MvPolynomial.X ⟨k - 1, by omega⟩ := by
  symm
  rw [TauCeti.eq_newtonMvPolynomial_iff]
  simp only [map_add, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, TauCeti.aeval_esymm_newtonMvPolynomial]
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin g) R k hk1, sub_eq_add_neg,
    add_comm (∑ i ∈ _, _)]
  refine congrArg₂ (· + ·) (by rw [Nat.sub_add_cancel hk1]) ?_
  have hattach : ∑ i ∈ (Finset.Ico 1 k).attach,
      (-1) ^ (i.val + 1) * MvPolynomial.esymm (Fin g) R (i.val - 1 + 1) *
        MvPolynomial.psum (Fin g) R (k - i.val) =
    ∑ i ∈ Finset.Ico 1 k,
      (-1) ^ (i + 1) * MvPolynomial.esymm (Fin g) R i * MvPolynomial.psum (Fin g) R (k - i) := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_attach _ _)
    rw [Nat.sub_add_cancel (Finset.mem_Ico.mp i.property).1]
  rw [hattach, sum_ico_esymm_psum_eq_neg_antidiagonal]

private lemma newtonMvPolynomial_rec_gt {g k : ℕ} (hgk : g < k) :
    TauCeti.newtonMvPolynomial R g k =
      ∑ i ∈ (Finset.Icc 1 g).attach,
        (-1 : MvPolynomial (Fin g) R) ^ (i.val + 1) *
          MvPolynomial.X ⟨i.val - 1, by have := Finset.mem_Icc.mp i.property; omega⟩ *
          TauCeti.newtonMvPolynomial R g (k - i.val) := by
  have hk1 : 1 ≤ k := by omega
  symm
  rw [TauCeti.eq_newtonMvPolynomial_iff]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one,
    MvPolynomial.aeval_X, TauCeti.aeval_esymm_newtonMvPolynomial]
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin g) R k hk1,
    esymm_fin_eq_zero hgk, mul_zero, zero_sub]
  have hattach : ∑ i ∈ (Finset.Icc 1 g).attach,
      (-1) ^ (i.val + 1) * MvPolynomial.esymm (Fin g) R (i.val - 1 + 1) *
        MvPolynomial.psum (Fin g) R (k - i.val) =
    ∑ i ∈ Finset.Icc 1 g,
      (-1) ^ (i + 1) * MvPolynomial.esymm (Fin g) R i * MvPolynomial.psum (Fin g) R (k - i) := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_attach _ _)
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp i.property).1]
  rw [hattach]
  have hico : ∑ i ∈ Finset.Icc 1 g,
      (-1) ^ (i + 1) * MvPolynomial.esymm (Fin g) R i * MvPolynomial.psum (Fin g) R (k - i) =
    ∑ i ∈ Finset.Ico 1 k,
      (-1) ^ (i + 1) * MvPolynomial.esymm (Fin g) R i * MvPolynomial.psum (Fin g) R (k - i) := by
    refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
    · rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc, not_and] at hnot
      rw [esymm_fin_eq_zero (Nat.lt_of_not_ge (hnot hi.1)), mul_zero, zero_mul]
  rw [hico, sum_ico_esymm_psum_eq_neg_antidiagonal]

/-- Computable $k$-th formal Girard–Newton power sum $S_k(g, h) \in R$ of a polynomial
$h \in R[X]$ viewed at formal degree $g$, defined by $S_0(g, h) = g$ and, for $k \ge 1$,
$S_k(g, h) = -\sum_{i=1}^{k-1} h_{g-i} S_{k-i}(g, h) - k h_{g-k}$ when $k \le g$ and
$S_k(g, h) = -\sum_{i=1}^g h_{g-i} S_{k-i}(g, h)$ when $g < k$. -/
def newtonPowerSum (h : R[X]) (g : ℕ) : ℕ → R
  | 0 => (g : R)
  | k + 1 =>
    if k + 1 ≤ g then
      -(∑ i ∈ (Finset.Ico 1 (k + 1)).attach,
          h.coeff (g - i.val) * newtonPowerSum h g (k + 1 - i.val)) -
        ((k + 1 : ℕ) : R) * h.coeff (g - (k + 1))
    else
      -∑ i ∈ (Finset.Icc 1 g).attach, h.coeff (g - i.val) * newtonPowerSum h g (k + 1 - i.val)
termination_by k => k
decreasing_by
  · have := Finset.mem_Ico.mp i.property; omega
  · have := Finset.mem_Icc.mp i.property; omega

/-- Definitional unfolding of `Polynomial.newtonPowerSum` by Girard–Newton cases on $k$. -/
theorem newtonPowerSum_def (h : R[X]) (g k : ℕ) :
    h.newtonPowerSum g k =
      if k = 0 then (g : R)
      else if k ≤ g then
        -(∑ i ∈ Finset.Ico 1 k, h.coeff (g - i) * h.newtonPowerSum g (k - i)) -
          (k : R) * h.coeff (g - k)
      else
        -∑ i ∈ Finset.Icc 1 g, h.coeff (g - i) * h.newtonPowerSum g (k - i) := by
  cases k with
  | zero => rw [newtonPowerSum]; simp
  | succ m =>
    rw [newtonPowerSum, ite_eq_right (Nat.succ_ne_zero m)]
    by_cases hm : m + 1 ≤ g
    · rw [ite_eq_left hm, ite_eq_left hm]
      congr 2; exact Finset.sum_attach (Finset.Ico 1 (m + 1))
        (fun i ↦ h.coeff (g - i) * h.newtonPowerSum g (m + 1 - i))
    · rw [ite_eq_right hm, ite_eq_right hm]
      congr 1; exact Finset.sum_attach (Finset.Icc 1 g)
        (fun i ↦ h.coeff (g - i) * h.newtonPowerSum g (m + 1 - i))

/-- Zeroth formal Newton power sum: $S_0(g, h) = g$. -/
@[simp, grind =]
lemma newtonPowerSum_zero (h : R[X]) (g : ℕ) : h.newtonPowerSum g 0 = (g : R) := by
  rw [newtonPowerSum]

/-- Girard–Newton recursion for `Polynomial.newtonPowerSum` in the range $1 \le k \le g$. -/
theorem newtonPowerSum_of_le (h : R[X]) (g : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g) :
    h.newtonPowerSum g k =
      -(∑ i ∈ Finset.Ico 1 k, h.coeff (g - i) * h.newtonPowerSum g (k - i)) -
        (k : R) * h.coeff (g - k) := by
  rw [newtonPowerSum_def, ite_eq_right (by omega), ite_eq_left hkg]

/-- Girard–Newton recursion for `Polynomial.newtonPowerSum` in the range $g < k$. -/
theorem newtonPowerSum_of_gt (h : R[X]) (g : ℕ) {k : ℕ} (hgk : g < k) :
    h.newtonPowerSum g k =
      -∑ i ∈ Finset.Icc 1 g, h.coeff (g - i) * h.newtonPowerSum g (k - i) := by
  rw [newtonPowerSum_def, ite_eq_right (by omega), ite_eq_right (not_le_of_gt hgk)]

/-- At formal degree $g = 0$, every formal Newton power sum `Polynomial.newtonPowerSum` vanishes. -/
@[simp, grind =]
lemma newtonPowerSum_genus_zero (h : R[X]) (k : ℕ) : h.newtonPowerSum 0 k = 0 := by
  rcases k with _ | k
  · simp
  · rw [newtonPowerSum_of_gt h 0 (Nat.succ_pos k)]; simp

/-- First formal Newton power sum: for $g \ge 1$, $S_1(g, h) = -h_{g - 1}$. -/
theorem newtonPowerSum_one (h : R[X]) {g : ℕ} (hg : 1 ≤ g) :
    h.newtonPowerSum g 1 = -h.coeff (g - 1) := by
  rw [newtonPowerSum_of_le h g le_rfl hg]; simp

/-- Second formal Newton power sum: for $g \ge 2$, $S_2(g, h) = h_{g - 1}^2 - 2 h_{g - 2}$. -/
theorem newtonPowerSum_two (h : R[X]) {g : ℕ} (hg : 2 ≤ g) :
    h.newtonPowerSum g 2 = h.coeff (g - 1) ^ 2 - 2 * h.coeff (g - 2) := by
  rw [newtonPowerSum_of_le h g (by decide : 1 ≤ 2) hg,
    Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, zero_add,
    newtonPowerSum_one h (by omega)]
  push_cast; ring

/-- Bridge to Layer 2 `TauCeti.newtonMvPolynomial`: for every $h \in R[X]$ and $g, k \in
\mathbb{N}$, `h.newtonPowerSum g k` equals `TauCeti.newtonMvPolynomial R g k` evaluated at the
signed coefficients $(-1)^{j+1} h_{g - (j+1)}$. -/
theorem newtonPowerSum_eq_aeval_newtonMvPolynomial (h : R[X]) (g k : ℕ) :
    h.newtonPowerSum g k =
      MvPolynomial.aeval (fun j : Fin g ↦ (-1) ^ (j.val + 1) * h.coeff (g - (j.val + 1)))
        (TauCeti.newtonMvPolynomial R g k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases le_or_gt k g with hkg | hgk
    · rw [newtonPowerSum_of_le h g hk0 hkg, newtonMvPolynomial_rec_le hk0 hkg]
      simp only [map_add, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
        MvPolynomial.aeval_X]
      have hterm : (-1 : R) ^ (k + 1) * (k : R) *
          ((-1 : R) ^ (k - 1 + 1) * h.coeff (g - (k - 1 + 1))) = -(k : R) * h.coeff (g - k) := by
        rw [Nat.sub_add_cancel hk0, show (-1 : R) ^ (k + 1) * k * ((-1) ^ k * h.coeff (g - k)) =
          ((-1) ^ k * (-1) ^ k) * (-1) * k * h.coeff (g - k) by rw [pow_succ]; ring,
          ← pow_add, ← two_mul, Even.neg_one_pow ⟨k, two_mul k⟩]
        ring
      rw [hterm, sub_eq_add_neg, neg_mul]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_attach (s := Finset.Ico 1 k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ i.val := (Finset.mem_Ico.mp i.property).1
      have hi_lt : k - i.val < k := by have := Finset.mem_Ico.mp i.property; omega
      rw [ih (k - i.val) hi_lt, Nat.sub_add_cancel hi1,
        show (-1 : R) ^ (i.val + 1) * ((-1) ^ i.val * h.coeff (g - i.val)) =
          ((-1) ^ i.val * (-1) ^ i.val) * (-1) * h.coeff (g - i.val) by rw [pow_succ]; ring,
        ← pow_add, ← two_mul, Even.neg_one_pow ⟨i.val, two_mul i.val⟩]
      ring
    · rw [newtonPowerSum_of_gt h g hgk, newtonMvPolynomial_rec_gt hgk]
      simp only [map_sum, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_attach (s := Finset.Icc 1 g)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ i.val := (Finset.mem_Icc.mp i.property).1
      have hi_lt : k - i.val < k := by omega
      rw [ih (k - i.val) hi_lt, Nat.sub_add_cancel hi1,
        show (-1 : R) ^ (i.val + 1) * ((-1) ^ i.val * h.coeff (g - i.val)) =
          ((-1) ^ i.val * (-1) ^ i.val) * (-1) * h.coeff (g - i.val) by rw [pow_succ]; ring,
        ← pow_add, ← two_mul, Even.neg_one_pow ⟨i.val, two_mul i.val⟩]
      ring

/-- Compatibility of `Polynomial.newtonPowerSum` with ring homomorphisms. -/
@[simp]
theorem newtonPowerSum_map {S : Type*} [CommRing S] (φ : R →+* S) (h : R[X]) (g k : ℕ) :
    (h.map φ).newtonPowerSum g k = φ (h.newtonPowerSum g k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases le_or_gt k g with hkg | hgk
    · rw [newtonPowerSum_of_le (h.map φ) g hk0 hkg, newtonPowerSum_of_le h g hk0 hkg]
      simp only [coeff_map, map_sub, map_neg, map_sum, map_mul, map_natCast]
      congr 2
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ih (k - i) (by have := Finset.mem_Ico.mp hi; omega)]
    · rw [newtonPowerSum_of_gt (h.map φ) g hgk, newtonPowerSum_of_gt h g hgk]
      simp only [coeff_map, map_neg, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ih (k - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- Over an integral domain $R$, if $h \in R[X]$ is monic of degree $g$ and splits in $R[X]$, then
`h.newtonPowerSum g k` equals the sum of $k$-th powers of the roots of $h$ counted with
multiplicity. -/
theorem newtonPowerSum_eq_sum_roots [IsDomain R] {g : ℕ} {h : R[X]}
    (hsp : h.Splits) (hmon : h.Monic) (hdeg : h.natDegree = g) (k : ℕ) :
    h.newtonPowerSum g k = (h.roots.map (· ^ k)).sum := by
  have hcard : h.roots.card = g := by rw [splits_iff_card_roots.mp hsp, hdeg]
  rw [newtonPowerSum_eq_aeval_newtonMvPolynomial,
    ← Multiset.aeval_esymm_newtonMvPolynomial (R := R) h.roots hcard]
  have hfun : (fun j : Fin g ↦ (-1 : R) ^ (j.val + 1) * h.coeff (g - (j.val + 1))) =
      fun j : Fin g ↦ h.roots.esymm (j.val + 1) := by
    funext j
    have hj : g - (j.val + 1) ≤ h.natDegree := by omega
    have hsub : h.natDegree - (g - (j.val + 1)) = j.val + 1 := by omega
    rw [h.coeff_eq_esymm_roots_of_card (splits_iff_card_roots.mp hsp) hj, hmon.leadingCoeff,
      one_mul, hsub, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨j.val + 1, two_mul _⟩,
      one_mul]
  rw [hfun]

/-- Over any field $K$, if a monic integer polynomial $h \in \mathbb{Z}[X]$ of degree $g$ splits in
$K[X]$, then `Polynomial.newtonPowerSum` cast to $K$ equals the sum of $k$-th powers of the roots
of $h_K$ counted with multiplicity. -/
theorem cast_newtonPowerSum_eq_sum_roots_map {K : Type*} [Field K] {g : ℕ} {h : ℤ[X]}
    (hsp : (h.map (algebraMap ℤ K)).Splits) (hmon : h.Monic) (hdeg : h.natDegree = g) (k : ℕ) :
    (h.newtonPowerSum g k : K) = ((h.map (algebraMap ℤ K)).roots.map (· ^ k)).sum := by
  rw [← eq_intCast (algebraMap ℤ K), ← newtonPowerSum_map]
  exact newtonPowerSum_eq_sum_roots hsp (hmon.map _) (by rw [hmon.natDegree_map, hdeg]) k

end NewtonPowerSum

section PowerSumPairing

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Computable linear pairing evaluating a polynomial $P \in R[X]$ over a commutative semiring $R$
against an arbitrary sequence $S : \mathbb{N} \to R$. -/
def powerSumSeqEval (S : ℕ → R) (P : R[X]) : R :=
  ∑ k ∈ P.support, P.coeff k * S k

/-- Definitional support-sum unfolding of `Polynomial.powerSumSeqEval`. -/
lemma powerSumSeqEval_def (S : ℕ → R) (P : R[X]) :
    powerSumSeqEval S P = ∑ k ∈ P.support, P.coeff k * S k := rfl

/-- Evaluating `Polynomial.powerSumSeqEval` on the zero polynomial gives $0$. -/
@[simp, grind =]
lemma powerSumSeqEval_zero (S : ℕ → R) : powerSumSeqEval S 0 = 0 := by
  simp [powerSumSeqEval_def]

/-- Range-sum expansion of `Polynomial.powerSumSeqEval` when all coefficients above $n$ vanish. -/
lemma powerSumSeqEval_eq_sum_range (S : ℕ → R) (n : ℕ) {P : R[X]}
    (hP : ∀ k, n < k → P.coeff k = 0) :
    powerSumSeqEval S P = ∑ k ∈ Finset.range (n + 1), P.coeff k * S k := by
  rw [powerSumSeqEval_def]
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hnot ↦ by
    rw [notMem_support_iff.mp hnot, zero_mul]
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_contra hgt
  exact (mem_support_iff.mp hk) (hP k (Nat.lt_of_not_ge hgt))

/-- Evaluating `Polynomial.powerSumSeqEval` on a monomial $c X^m$ gives $c \cdot S(m)$. -/
@[simp, grind =]
lemma powerSumSeqEval_monomial (S : ℕ → R) (m : ℕ) (c : R) :
    powerSumSeqEval S (monomial m c) = c * S m := by
  rw [powerSumSeqEval_eq_sum_range S m fun k hk ↦ coeff_monomial_of_ne c hk.ne',
    Finset.sum_eq_single m]
  · simp
  · intro k _ hkm; rw [coeff_monomial_of_ne c hkm, zero_mul]
  · simp

/-- Evaluating `Polynomial.powerSumSeqEval` on a constant polynomial `C c` gives $c \cdot S(0)$. -/
@[simp, grind =]
lemma powerSumSeqEval_C (S : ℕ → R) (c : R) : powerSumSeqEval S (C c) = c * S 0 := by
  rw [← monomial_zero_left, powerSumSeqEval_monomial]

/-- Evaluating `Polynomial.powerSumSeqEval` on $1$ gives $S(0)$. -/
@[simp, grind =]
lemma powerSumSeqEval_one (S : ℕ → R) : powerSumSeqEval S 1 = S 0 := by
  rw [← C_1, powerSumSeqEval_C, one_mul]

/-- Evaluating `Polynomial.powerSumSeqEval` on $X^m$ gives $S(m)$. -/
@[simp, grind =]
lemma powerSumSeqEval_X_pow (S : ℕ → R) (m : ℕ) : powerSumSeqEval S (X ^ m) = S m := by
  rw [← monomial_one_right_eq_X_pow, powerSumSeqEval_monomial, one_mul]

/-- Evaluating `Polynomial.powerSumSeqEval` on $X$ gives $S(1)$. -/
@[simp, grind =]
lemma powerSumSeqEval_X (S : ℕ → R) : powerSumSeqEval S X = S 1 := by
  simpa using powerSumSeqEval_X_pow S 1

/-- Additivity of `Polynomial.powerSumSeqEval` in the polynomial argument. -/
@[simp, grind =]
lemma powerSumSeqEval_add (S : ℕ → R) (P Q : R[X]) :
    powerSumSeqEval S (P + Q) = powerSumSeqEval S P + powerSumSeqEval S Q := by
  set n := max P.natDegree Q.natDegree
  have hP : ∀ k, n < k → P.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt hk)
  have hQ : ∀ k, n < k → Q.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt ((le_max_right _ _).trans_lt hk)
  have hPQ : ∀ k, n < k → (P + Q).coeff k = 0 := fun k hk ↦ by
    rw [coeff_add, hP k hk, hQ k hk, add_zero]
  rw [powerSumSeqEval_eq_sum_range S n hPQ, powerSumSeqEval_eq_sum_range S n hP,
    powerSumSeqEval_eq_sum_range S n hQ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul]

/-- Scalar-multiplication homogeneity of `Polynomial.powerSumSeqEval`. -/
@[simp, grind =]
lemma powerSumSeqEval_smul (S : ℕ → R) (c : R) (P : R[X]) :
    powerSumSeqEval S (c • P) = c * powerSumSeqEval S P := by
  rw [powerSumSeqEval_eq_sum_range S P.natDegree fun k hk ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt hk, smul_zero],
    powerSumSeqEval_eq_sum_range S P.natDegree fun k hk ↦ coeff_eq_zero_of_natDegree_lt hk,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- Left multiplication by `C c` pulls out of `Polynomial.powerSumSeqEval`. -/
@[simp, grind =]
lemma powerSumSeqEval_C_mul (S : ℕ → R) (c : R) (P : R[X]) :
    powerSumSeqEval S (C c * P) = c * powerSumSeqEval S P := by
  rw [← smul_eq_C_mul, powerSumSeqEval_smul]

/-- Bundled $R$-linear map sending $P \in R[X]$ to `Polynomial.powerSumSeqEval` along
$S : \mathbb{N} \to R$. -/
def powerSumSeqEvalLinearMap (S : ℕ → R) : R[X] →ₗ[R] R where
  toFun := powerSumSeqEval S
  map_add' := powerSumSeqEval_add S
  map_smul' := powerSumSeqEval_smul S

/-- Definitional unfolding of `Polynomial.powerSumSeqEvalLinearMap`. -/
lemma powerSumSeqEvalLinearMap_def (S : ℕ → R) :
    powerSumSeqEvalLinearMap S =
      { toFun := powerSumSeqEval S
        map_add' := powerSumSeqEval_add S
        map_smul' := powerSumSeqEval_smul S } := rfl

/-- Evaluation of `Polynomial.powerSumSeqEvalLinearMap` agrees with `Polynomial.powerSumSeqEval`. -/
@[simp, grind =]
lemma powerSumSeqEvalLinearMap_apply (S : ℕ → R) (P : R[X]) :
    powerSumSeqEvalLinearMap S P = powerSumSeqEval S P := rfl

/-- Finite-sum linearity of `Polynomial.powerSumSeqEval` in the polynomial argument. -/
lemma powerSumSeqEval_sum {ι : Type*} (S : ℕ → R) (s : Finset ι) (f : ι → R[X]) :
    powerSumSeqEval S (∑ i ∈ s, f i) = ∑ i ∈ s, powerSumSeqEval S (f i) :=
  map_sum (powerSumSeqEvalLinearMap S) f s

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Compatibility of `Polynomial.powerSumSeqEval` with negation. -/
@[simp, grind =]
lemma powerSumSeqEval_neg (S : ℕ → R) (P : R[X]) :
    powerSumSeqEval S (-P) = -powerSumSeqEval S P :=
  map_neg (powerSumSeqEvalLinearMap S) P

/-- Compatibility of `Polynomial.powerSumSeqEval` with subtraction. -/
@[simp, grind =]
lemma powerSumSeqEval_sub (S : ℕ → R) (P Q : R[X]) :
    powerSumSeqEval S (P - Q) = powerSumSeqEval S P - powerSumSeqEval S Q :=
  map_sub (powerSumSeqEvalLinearMap S) P Q

/-- Computable linear pairing evaluating a polynomial $P \in R[X]$ over a commutative ring $R$
against the formal Girard–Newton power sums `Polynomial.newtonPowerSum` of a formal degree-$g$
polynomial $h \in R[X]$. -/
def powerSumEval (g : ℕ) (h P : R[X]) : R :=
  powerSumSeqEval (h.newtonPowerSum g) P

/-- Definitional unfolding of `Polynomial.powerSumEval` via `Polynomial.powerSumSeqEval`. -/
lemma powerSumEval_def (g : ℕ) (h P : R[X]) :
    powerSumEval g h P = powerSumSeqEval (h.newtonPowerSum g) P := rfl

/-- Bundled $R$-linear map sending $P \in R[X]$ to `Polynomial.powerSumEval` against
`Polynomial.newtonPowerSum` of $(g, h)$. -/
def powerSumEvalLinearMap (g : ℕ) (h : R[X]) : R[X] →ₗ[R] R :=
  powerSumSeqEvalLinearMap (h.newtonPowerSum g)

/-- Definitional unfolding of `Polynomial.powerSumEvalLinearMap`. -/
lemma powerSumEvalLinearMap_def (g : ℕ) (h : R[X]) :
    powerSumEvalLinearMap g h = powerSumSeqEvalLinearMap (h.newtonPowerSum g) := rfl

/-- Evaluation of `Polynomial.powerSumEvalLinearMap` agrees with `Polynomial.powerSumEval`. -/
@[simp, grind =]
lemma powerSumEvalLinearMap_apply (g : ℕ) (h P : R[X]) :
    powerSumEvalLinearMap g h P = powerSumEval g h P := rfl

/-- Evaluating `Polynomial.powerSumEval` on the zero polynomial gives $0$. -/
@[simp, grind =]
lemma powerSumEval_zero (g : ℕ) (h : R[X]) : powerSumEval g h 0 = 0 :=
  powerSumSeqEval_zero _

/-- Evaluating `Polynomial.powerSumEval` on $c X^m$ gives $c \cdot S_m(g, h)$. -/
@[simp, grind =]
lemma powerSumEval_monomial (g : ℕ) (h : R[X]) (m : ℕ) (c : R) :
    powerSumEval g h (monomial m c) = c * h.newtonPowerSum g m :=
  powerSumSeqEval_monomial _ m c

/-- Evaluating `Polynomial.powerSumEval` on a constant polynomial `C c` gives $c \cdot g$. -/
@[simp, grind =]
lemma powerSumEval_C (g : ℕ) (h : R[X]) (c : R) : powerSumEval g h (C c) = c * (g : R) := by
  simp [powerSumEval_def]

/-- Evaluating `Polynomial.powerSumEval` on $1$ gives $g$. -/
@[simp, grind =]
lemma powerSumEval_one (g : ℕ) (h : R[X]) : powerSumEval g h 1 = (g : R) := by
  simp [powerSumEval_def]

/-- Evaluating `Polynomial.powerSumEval` on $X^m$ gives $S_m(g, h)$. -/
@[simp, grind =]
lemma powerSumEval_X_pow (g : ℕ) (h : R[X]) (m : ℕ) :
    powerSumEval g h (X ^ m) = h.newtonPowerSum g m :=
  powerSumSeqEval_X_pow _ m

/-- Evaluating `Polynomial.powerSumEval` on $X$ gives $S_1(g, h)$. -/
@[simp, grind =]
lemma powerSumEval_X (g : ℕ) (h : R[X]) : powerSumEval g h X = h.newtonPowerSum g 1 :=
  powerSumSeqEval_X _

/-- Additivity of `Polynomial.powerSumEval` in the evaluated polynomial argument. -/
@[simp, grind =]
lemma powerSumEval_add (g : ℕ) (h P Q : R[X]) :
    powerSumEval g h (P + Q) = powerSumEval g h P + powerSumEval g h Q :=
  powerSumSeqEval_add _ P Q

/-- Compatibility of `Polynomial.powerSumEval` with negation. -/
@[simp, grind =]
lemma powerSumEval_neg (g : ℕ) (h P : R[X]) :
    powerSumEval g h (-P) = -powerSumEval g h P :=
  powerSumSeqEval_neg _ P

/-- Compatibility of `Polynomial.powerSumEval` with subtraction. -/
@[simp, grind =]
lemma powerSumEval_sub (g : ℕ) (h P Q : R[X]) :
    powerSumEval g h (P - Q) = powerSumEval g h P - powerSumEval g h Q :=
  powerSumSeqEval_sub _ P Q

/-- Scalar-multiplication homogeneity of `Polynomial.powerSumEval`. -/
@[simp, grind =]
lemma powerSumEval_smul (g : ℕ) (h : R[X]) (c : R) (P : R[X]) :
    powerSumEval g h (c • P) = c * powerSumEval g h P :=
  powerSumSeqEval_smul _ c P

/-- Left multiplication by `C c` pulls out of `Polynomial.powerSumEval`. -/
@[simp, grind =]
lemma powerSumEval_C_mul (g : ℕ) (h : R[X]) (c : R) (P : R[X]) :
    powerSumEval g h (C c * P) = c * powerSumEval g h P :=
  powerSumSeqEval_C_mul _ c P

/-- Finite-sum linearity of `Polynomial.powerSumEval` in the evaluated polynomial argument. -/
lemma powerSumEval_sum {ι : Type*} (g : ℕ) (h : R[X]) (s : Finset ι) (f : ι → R[X]) :
    powerSumEval g h (∑ i ∈ s, f i) = ∑ i ∈ s, powerSumEval g h (f i) :=
  map_sum (powerSumEvalLinearMap g h) f s

/-- `Polynomial.powerSumEval` agrees with `Polynomial.powerSumSeqEval` whenever a sequence $S$
matches `Polynomial.newtonPowerSum` on the support of $P$. -/
theorem powerSumEval_eq_powerSumSeqEval (g : ℕ) (h P : R[X]) {S : ℕ → R}
    (hS : ∀ k ∈ P.support, S k = h.newtonPowerSum g k) :
    powerSumEval g h P = powerSumSeqEval S P :=
  Finset.sum_congr rfl fun k hk ↦ by rw [hS k hk]

/-- `Polynomial.powerSumEval` depends only on the values of `Polynomial.newtonPowerSum` at
exponents in the support of $P$. -/
theorem powerSumEval_congr (g₁ g₂ : ℕ) (h₁ h₂ P : R[X])
    (hS : ∀ k ∈ P.support, h₁.newtonPowerSum g₁ k = h₂.newtonPowerSum g₂ k) :
    powerSumEval g₁ h₁ P = powerSumEval g₂ h₂ P :=
  Finset.sum_congr rfl fun k hk ↦ by rw [hS k hk]

/-- Range-sum formula for `Polynomial.powerSumEval` when coefficients of $P$ above $n$ vanish. -/
lemma powerSumEval_eq_sum_range (g n : ℕ) (h : R[X]) {P : R[X]}
    (hP : ∀ k, n < k → P.coeff k = 0) :
    powerSumEval g h P = ∑ k ∈ Finset.range (n + 1), P.coeff k * h.newtonPowerSum g k :=
  powerSumSeqEval_eq_sum_range (h.newtonPowerSum g) n hP

private lemma sum_support_coeff_mul_multiset_pow_sum {A : Type*} [CommRing A] [Algebra R A]
    (P : R[X]) (s : Multiset A) :
    ∑ k ∈ P.support, algebraMap R A (P.coeff k) * (s.map (· ^ k)).sum =
      (s.map (fun x ↦ aeval x P)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1; rw [aeval_def, eval₂_eq_sum]; rfl

/-- Over any field $K$, if a monic integer polynomial $h \in \mathbb{Z}[X]$ of degree $g$ splits in
$K[X]$, then `Polynomial.powerSumEval` equals the sum of $P(x)$ over the roots $x$ of $h_K$ counted
with multiplicity. -/
theorem cast_powerSumEval_eq_sum_roots_aeval {K : Type*} [Field K] {g : ℕ} {h : ℤ[X]}
    (hsp : (h.map (algebraMap ℤ K)).Splits) (hmon : h.Monic) (hdeg : h.natDegree = g) (P : ℤ[X]) :
    ((powerSumEval g h P : ℤ) : K) =
      ((h.map (algebraMap ℤ K)).roots.map (fun x ↦ aeval x P)).sum := by
  rw [powerSumEval_def, powerSumSeqEval_def]
  push_cast
  simp_rw [cast_newtonPowerSum_eq_sum_roots_map hsp hmon hdeg]
  exact sum_support_coeff_mul_multiset_pow_sum P _

end CommRing

end PowerSumPairing

end Polynomial
