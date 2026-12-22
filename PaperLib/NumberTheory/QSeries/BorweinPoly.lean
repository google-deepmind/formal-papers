module

public import PaperLib.Algebra.Polynomial.Multisection
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Borwein Quotient Polynomials and Andrews Recurrences

This module introduces the Borwein quotient polynomial
`QSeries.borweinPoly R n k = ∏ j ∈ Finset.Ico 1 k, (X^j; X^k)_n ∈ R[X]` over an arbitrary
commutative ring `R`, establishes its product and quotient identities relating it to
`(X; X)_{k n}` and `(X^k; X^k)_n` in `R[X]` and `RatFunc K`, determines its constant term,
leading coefficient, natural degree, and fixed-degree palindromicity (`Polynomial.IsReciprocalAt`)
whenever `(k - 1) * n` is even (in particular for all odd `k`), proves Andrews's three-term
signed trisection recurrences for `k = 3`, and records explicit witnesses over `ℤ[X]` under
standard Lean axioms.

## Main declarations

* `QSeries.borweinPoly`: the Borwein quotient polynomial
  `∏ j ∈ Finset.Ico 1 k, TauCeti.qPochhammer (Polynomial.X ^ j) (Polynomial.X ^ k) n`, with
  `borweinPoly_def`, `borweinPoly_zero_left`, `borweinPoly_zero_right`, `borweinPoly_one_right`,
  `borweinPoly_succ_left`, `borweinPoly_eq_prod_range`, `borweinPoly_three_eq_prod`,
  `borweinPoly_five_eq_prod`, `borweinPoly_seven_eq_prod`, `map_borweinPoly`, `eval_borweinPoly`,
  and `aeval_borweinPoly`.
* `QSeries.qPochhammer_pow_mul_borweinPoly`, `QSeries.eval_qPochhammer_pow_mul_borweinPoly`,
  `QSeries.eval_borweinPoly_eq_div`, `QSeries.isRegular_qPochhammer_pow`,
  `QSeries.algebraMap_borweinPoly_eq_div`: $q$-Pochhammer product factorization, regularity of
  `(X^k; X^k)_n` for `0 < k`, and rational-function quotient identity in `RatFunc K`.
* `QSeries.coeff_zero_borweinPoly`, `QSeries.leadingCoeff_borweinPoly`,
  `QSeries.natDegree_borweinPoly`, `QSeries.natDegree_borweinPoly_three`,
  `QSeries.natDegree_borweinPoly_five`, `QSeries.natDegree_borweinPoly_seven`,
  `QSeries.natDegree_borweinPoly_pow`: constant term, leading coefficient, and exact degree
  formulas.
* `QSeries.isReciprocalAt_one_sub_X_pow_mul`, `QSeries.isReciprocalAt_borweinPoly_of_even`,
  `QSeries.isReciprocalAt_borweinPoly_of_odd`, `QSeries.isReciprocalAt_borweinPoly_pow_of_odd`,
  `QSeries.isReciprocalAt_borweinPoly_three_pow`, `QSeries.isReciprocalAt_borweinPoly_five_pow`:
  fixed-degree palindromicity for even `(k - 1) * n`, odd `k`, and powers at `k = 3, 5`.
* `QSeries.signedMultisect_three_borweinPoly_zero_succ`,
  `QSeries.signedMultisect_three_borweinPoly_one_succ`,
  `QSeries.signedMultisect_three_borweinPoly_two_succ`: Andrews's three-term recurrences for the
  signed trisections of `borweinPoly R n 3`.
* `QSeries.borweinPoly_one_three`, `QSeries.borweinPoly_two_three`,
  `QSeries.signedMultisect_three_borweinPoly_zero`,
  `QSeries.signedMultisect_three_borweinPoly_one`,
  `QSeries.signedMultisect_three_borweinPoly_two`,
  `QSeries.not_isReciprocalAt_borweinPoly_one_two`: concrete polynomial, signed-trisection, and
  non-palindromic sharpness witnesses over `ℤ[X]`.

## References

* Alexander Berkovich, Aritram Dhar, *New Borwein-type conjectures*, arXiv:2407.13788 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace QSeries

open scoped Polynomial

section BorweinPoly

/-- The Borwein quotient polynomial
`B_{n, k}(X) = ∏ j ∈ Finset.Ico 1 k, (X ^ j; X ^ k)_n ∈ R[X]`. For `k ≥ 1`, this equals the
polynomial quotient `(X; X)_{k * n} / (X ^ k; X ^ k)_n`. -/
noncomputable def borweinPoly (R : Type*) [CommRing R] (n k : ℕ) : R[X] :=
  ∏ j ∈ Finset.Ico 1 k,
    TauCeti.qPochhammer (Polynomial.X ^ j : R[X]) (Polynomial.X ^ k : R[X]) n

/-- Definitional unfolding of `QSeries.borweinPoly`. -/
theorem borweinPoly_def (R : Type*) [CommRing R] (n k : ℕ) :
    borweinPoly R n k =
      ∏ j ∈ Finset.Ico 1 k,
        TauCeti.qPochhammer (Polynomial.X ^ j : R[X]) (Polynomial.X ^ k : R[X]) n :=
  by rfl

/-- At `n = 0`, `borweinPoly R 0 k = 1`. -/
@[simp, grind =]
theorem borweinPoly_zero_left (R : Type*) [CommRing R] (k : ℕ) : borweinPoly R 0 k = 1 := by
  simp [borweinPoly_def]

/-- At `k = 0`, `borweinPoly R n 0 = 1`. -/
@[simp, grind =]
theorem borweinPoly_zero_right (R : Type*) [CommRing R] (n : ℕ) : borweinPoly R n 0 = 1 := by
  simp [borweinPoly_def]

/-- At `k = 1`, `borweinPoly R n 1 = 1`. -/
@[simp, grind =]
theorem borweinPoly_one_right (R : Type*) [CommRing R] (n : ℕ) : borweinPoly R n 1 = 1 := by
  simp [borweinPoly_def]

/-- Step recurrence in `n` for `QSeries.borweinPoly`:
`borweinPoly R (n + 1) k = borweinPoly R n k * ∏ j ∈ Finset.Ico 1 k, (1 - X ^ (k * n + j))`. -/
theorem borweinPoly_succ_left (R : Type*) [CommRing R] (n k : ℕ) :
    borweinPoly R (n + 1) k =
      borweinPoly R n k * ∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * n + j)) := by
  rw [borweinPoly_def, borweinPoly_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, add_comm j (k * n)]

/-- Double-product representation of `QSeries.borweinPoly` over `Finset.range n` and
`Finset.Ico 1 k`. -/
theorem borweinPoly_eq_prod_range (R : Type*) [CommRing R] (n k : ℕ) :
    borweinPoly R n k =
      ∏ r ∈ Finset.range n, ∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * r + j)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [borweinPoly_succ_left, ih, Finset.prod_range_succ]

private lemma prod_Ico_one_three {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Ico 1 3, f j = f 1 * f 2 := by
  rw [Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.prod_empty, one_mul]

private lemma prod_Ico_one_five {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Ico 1 5, f j = f 1 * f 2 * f 3 * f 4 := by
  rw [Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.prod_empty, one_mul]

private lemma prod_Ico_one_seven {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.Ico 1 7, f j = f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by
  rw [Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.prod_Ico_succ_top (by decide), Finset.prod_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.prod_empty, one_mul]

/-- Explicit `Finset.Icc 1 n` product representation of `borweinPoly R n 3`. -/
theorem borweinPoly_three_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    borweinPoly R n 3 =
      ∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) * (1 - Polynomial.X ^ (3 * j - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [borweinPoly_succ_left, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n),
      prod_Ico_one_three]
    simp only [show 3 * (n + 1) - 2 = 3 * n + 1 by omega,
      show 3 * (n + 1) - 1 = 3 * n + 2 by omega]

/-- Explicit `Finset.Icc 1 n` product representation of `borweinPoly R n 5`. -/
theorem borweinPoly_five_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    borweinPoly R n 5 =
      ∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (5 * j - 4)) * (1 - Polynomial.X ^ (5 * j - 3)) *
          (1 - Polynomial.X ^ (5 * j - 2)) * (1 - Polynomial.X ^ (5 * j - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [borweinPoly_succ_left, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n),
      prod_Ico_one_five]
    simp only [show 5 * (n + 1) - 4 = 5 * n + 1 by omega,
      show 5 * (n + 1) - 3 = 5 * n + 2 by omega,
      show 5 * (n + 1) - 2 = 5 * n + 3 by omega,
      show 5 * (n + 1) - 1 = 5 * n + 4 by omega]

/-- Explicit `Finset.Icc 1 n` product representation of `borweinPoly R n 7`. -/
theorem borweinPoly_seven_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    borweinPoly R n 7 =
      ∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (7 * j - 6)) * (1 - Polynomial.X ^ (7 * j - 5)) *
          (1 - Polynomial.X ^ (7 * j - 4)) * (1 - Polynomial.X ^ (7 * j - 3)) *
          (1 - Polynomial.X ^ (7 * j - 2)) * (1 - Polynomial.X ^ (7 * j - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [borweinPoly_succ_left, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n),
      prod_Ico_one_seven]
    simp only [show 7 * (n + 1) - 6 = 7 * n + 1 by omega,
      show 7 * (n + 1) - 5 = 7 * n + 2 by omega,
      show 7 * (n + 1) - 4 = 7 * n + 3 by omega,
      show 7 * (n + 1) - 3 = 7 * n + 4 by omega,
      show 7 * (n + 1) - 2 = 7 * n + 5 by omega,
      show 7 * (n + 1) - 1 = 7 * n + 6 by omega]

/-- Mapping `QSeries.borweinPoly` along a ring homomorphism `f : R →+* S` gives `borweinPoly` over
`S`. -/
@[simp, grind =]
theorem map_borweinPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n k : ℕ) :
    (borweinPoly R n k).map f = borweinPoly S n k := by
  simp only [borweinPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Evaluating `QSeries.borweinPoly` at `q : R` gives `∏ j ∈ Finset.Ico 1 k, (q ^ j; q ^ k)_n`. -/
@[simp, grind =]
theorem eval_borweinPoly {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (borweinPoly R n k).eval q =
      ∏ j ∈ Finset.Ico 1 k, TauCeti.qPochhammer (q ^ j) (q ^ k) n := by
  simp only [borweinPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Algebra evaluation of `QSeries.borweinPoly` at `q : A` gives
`∏ j ∈ Finset.Ico 1 k, (q ^ j; q ^ k)_n`. -/
@[simp, grind =]
theorem aeval_borweinPoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : A) (n k : ℕ) :
    Polynomial.aeval q (borweinPoly R n k) =
      ∏ j ∈ Finset.Ico 1 k, TauCeti.qPochhammer (q ^ j) (q ^ k) n := by
  simp only [borweinPoly_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

end BorweinPoly

section QPochhammerProduct

private lemma qPochhammer_mul_prod_Ico_succ {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    TauCeti.qPochhammer (q * q ^ m) q k =
      ∏ j ∈ Finset.Ico 1 (k + 1), (1 - q ^ (m + j)) := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    congr 2
    ring

/-- Polynomial $q$-Pochhammer factorization: for `0 < k`,
`(X^k; X^k)_n * borweinPoly R n k = (X; X)_{k * n}` in `R[X]`. -/
theorem qPochhammer_pow_mul_borweinPoly (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n *
        borweinPoly R n k =
      TauCeti.qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) (k * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, borweinPoly_succ_left]
    calc
      TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n *
            (1 - Polynomial.X ^ k * (Polynomial.X ^ k : R[X]) ^ n) *
          (borweinPoly R n k * ∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * n + j)))
        = (TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n *
              borweinPoly R n k) *
            ((∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * n + j))) *
              (1 - Polynomial.X ^ (k * n + k))) := by
          rw [← pow_mul, ← pow_add, add_comm k (k * n)]
          ring
      _ = TauCeti.qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) (k * n) *
            ∏ j ∈ Finset.Ico 1 (k + 1), (1 - Polynomial.X ^ (k * n + j)) := by
          rw [ih, Finset.prod_Ico_succ_top hk]
      _ = TauCeti.qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) (k * (n + 1)) := by
          rw [Nat.mul_succ, TauCeti.qPochhammer_add,
            qPochhammer_mul_prod_Ico_succ (Polynomial.X : R[X]) (k * n) k]

/-- Scalar $q$-Pochhammer factorization: for `0 < k` and `q : R`,
`(q^k; q^k)_n * (borweinPoly R n k).eval q = (q; q)_{k * n}`. -/
theorem eval_qPochhammer_pow_mul_borweinPoly {R : Type*} [CommRing R] (q : R) (n : ℕ)
    {k : ℕ} (hk : 0 < k) :
    TauCeti.qPochhammer (q ^ k) (q ^ k) n * (borweinPoly R n k).eval q =
      TauCeti.qPochhammer q q (k * n) := by
  have h := congr_arg (Polynomial.evalRingHom q) (qPochhammer_pow_mul_borweinPoly R n hk)
  rw [map_mul, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer] at h
  simpa using h

/-- Quotient evaluation over a field `K`: for `0 < k` and `(q^k; q^k)_n ≠ 0`,
`(borweinPoly K n k).eval q = (q; q)_{k * n} / (q^k; q^k)_n`. -/
theorem eval_borweinPoly_eq_div {K : Type*} [Field K] {n k : ℕ} (hk : 0 < k) {q : K}
    (hq : TauCeti.qPochhammer (q ^ k) (q ^ k) n ≠ 0) :
    (borweinPoly K n k).eval q =
      TauCeti.qPochhammer q q (k * n) / TauCeti.qPochhammer (q ^ k) (q ^ k) n := by
  rw [← eval_qPochhammer_pow_mul_borweinPoly q n hk, mul_comm, mul_div_cancel_right₀ _ hq]

private lemma isRegular_one_sub_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsRegular (1 - Polynomial.X ^ m : R[X]) := by
  have heq : (1 - Polynomial.X ^ m : R[X]) = (-1 : R[X]) * (Polynomial.X ^ m - Polynomial.C 1) := by
    simp only [map_one]
    ring
  rw [heq]
  exact ((isUnit_one.neg).isRegular).mul (Polynomial.monic_X_pow_sub_C (1 : R) hm).isRegular

/-- Over any commutative ring `R`, `(X^k; X^k)_n` is a regular element (non-zerodivisor)
of `R[X]` whenever `0 < k`. -/
theorem isRegular_qPochhammer_pow (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    IsRegular (TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n) := by
  induction n with
  | zero =>
    rw [TauCeti.qPochhammer_zero]
    exact isRegular_one
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, add_comm k (k * n), ← Nat.mul_succ]
    exact ih.mul (isRegular_one_sub_X_pow (Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero n)))

/-- Rational-function quotient identity in `RatFunc K` for any field `K` and `0 < k`:
`borweinPoly K n k = (X; X)_{k * n} / (X^k; X^k)_n` in `RatFunc K`. -/
theorem algebraMap_borweinPoly_eq_div (K : Type*) [Field K] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    algebraMap K[X] (RatFunc K) (borweinPoly K n k) =
      algebraMap K[X] (RatFunc K)
          (TauCeti.qPochhammer (Polynomial.X : K[X]) (Polynomial.X : K[X]) (k * n)) /
        algebraMap K[X] (RatFunc K)
          (TauCeti.qPochhammer (Polynomial.X ^ k : K[X]) (Polynomial.X ^ k : K[X]) n) := by
  have hreg := isRegular_qPochhammer_pow K n hk
  have hne : TauCeti.qPochhammer (Polynomial.X ^ k : K[X]) (Polynomial.X ^ k : K[X]) n ≠ 0 := by
    intro h0
    rw [h0] at hreg
    exact one_ne_zero (hreg.left (by simp))
  have hden : algebraMap K[X] (RatFunc K)
      (TauCeti.qPochhammer (Polynomial.X ^ k : K[X]) (Polynomial.X ^ k : K[X]) n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hne
  have hmul := congr_arg (algebraMap K[X] (RatFunc K)) (qPochhammer_pow_mul_borweinPoly K n hk)
  rw [map_mul, mul_comm] at hmul
  exact eq_div_of_mul_eq hden hmul

end QPochhammerProduct

section DegreeAndPalindromicity

/-- Every Borwein quotient polynomial has constant coefficient `1`. -/
@[simp, grind =]
theorem coeff_zero_borweinPoly (R : Type*) [CommRing R] (n k : ℕ) :
    (borweinPoly R n k).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_borweinPoly]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [zero_pow (by omega : j ≠ 0), TauCeti.qPochhammer_zero_left]

private lemma monic_neg_one_pow_mul_qPochhammer_pow {R : Type*} [CommRing R] (n : ℕ) {k : ℕ}
    (hk : 0 < k) :
    ((-1 : R[X]) ^ n *
        TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    have heq :
        (-1 : R[X]) ^ (n + 1) *
          TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) (n + 1) =
          ((-1 : R[X]) ^ n *
            TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n) *
          (Polynomial.X ^ (k * (n + 1)) - Polynomial.C 1) := by
      rw [TauCeti.qPochhammer_succ, pow_succ', ← pow_mul, ← pow_add, add_comm k (k * n),
        map_one, show k * (n + 1) = k * n + k by ring]
      ring
    rw [heq]
    exact ih.mul
      (Polynomial.monic_X_pow_sub_C (1 : R) (Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero n)))

private lemma monic_neg_one_pow_mul_borweinPoly {R : Type*} [CommRing R] (n : ℕ) {k : ℕ}
    (hk : 0 < k) :
    ((-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Polynomial.monic_of_subsingleton _
  · let M₁ : R[X] := (-1 : R[X]) ^ n *
      TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n
    let B' : R[X] := (-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k
    let M₂ : R[X] := (-1 : R[X]) ^ (k * n) *
      TauCeti.qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) (k * n)
    have hM₁ : M₁.Monic := monic_neg_one_pow_mul_qPochhammer_pow n hk
    have hM₂ : M₂.Monic := by
      simpa only [M₂, pow_one] using monic_neg_one_pow_mul_qPochhammer_pow (k * n) Nat.zero_lt_one
    have hexp : n + (k - 1) * n = k * n := by
      have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      calc n + (k - 1) * n = ((k - 1) + 1) * n := by ring
        _ = k * n := by rw [hk1]
    have hprod : M₁ * B' = M₂ := by
      dsimp only [M₁, B', M₂]
      calc ((-1 : R[X]) ^ n *
              TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n) *
            ((-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k)
          = (-1 : R[X]) ^ (n + (k - 1) * n) *
              (TauCeti.qPochhammer (Polynomial.X ^ k : R[X]) (Polynomial.X ^ k : R[X]) n *
                borweinPoly R n k) := by rw [pow_add]; ring
        _ = (-1 : R[X]) ^ (k * n) *
              TauCeti.qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) (k * n) := by
          rw [hexp, qPochhammer_pow_mul_borweinPoly R n hk]
    have hB'0 : B' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      have hlc := hM₂.leadingCoeff
      rw [← hprod, Polynomial.leadingCoeff_zero] at hlc
      exact zero_ne_one hlc
    have hlc_mul : M₁.leadingCoeff * B'.leadingCoeff ≠ 0 := by
      rw [hM₁.leadingCoeff, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hB'0
    change B'.Monic
    calc B'.leadingCoeff = M₁.leadingCoeff * B'.leadingCoeff := by rw [hM₁.leadingCoeff, one_mul]
      _ = (M₁ * B').leadingCoeff := (Polynomial.leadingCoeff_mul' hlc_mul).symm
      _ = M₂.leadingCoeff := by rw [hprod]
      _ = 1 := hM₂.leadingCoeff

private lemma leadingCoeff_neg_one_pow_mul {R : Type*} [Ring R] (m : ℕ) (p : R[X]) :
    ((-1 : R[X]) ^ m * p).leadingCoeff = (-1 : R) ^ m * p.leadingCoeff := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, Polynomial.leadingCoeff_neg, ih, pow_succ', neg_mul,
      one_mul]
    exact (neg_mul _ _).symm

private lemma natDegree_neg_one_pow_mul {R : Type*} [Ring R] (m : ℕ) (p : R[X]) :
    ((-1 : R[X]) ^ m * p).natDegree = p.natDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, Polynomial.natDegree_neg, ih]

/-- For `0 < k`, the leading coefficient of `borweinPoly R n k` is `(-1) ^ ((k - 1) * n)`. -/
theorem leadingCoeff_borweinPoly (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (borweinPoly R n k).leadingCoeff = (-1 : R) ^ ((k - 1) * n) := by
  have hlc := (monic_neg_one_pow_mul_borweinPoly (R := R) n hk).leadingCoeff
  rw [leadingCoeff_neg_one_pow_mul] at hlc
  have h := congr_arg (fun x : R ↦ (-1 : R) ^ ((k - 1) * n) * x) hlc
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_one] at h
  exact h

private lemma two_mul_sum_Ico_one (k : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 k, j = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
      have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      calc k * (k - 1) + 2 * k = k * ((k - 1) + 2) := by ring
        _ = k * (k + 1) := by rw [show (k - 1) + 2 = k + 1 by omega]
        _ = (k + 1) * k := mul_comm _ _

private lemma sum_Ico_one_eq_div (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 k, j = k * (k - 1) / 2 := by
  rw [← two_mul_sum_Ico_one k, Nat.mul_div_right _ (by decide)]

private lemma sum_range_sum_Ico_eq (n k : ℕ) :
    ∑ r ∈ Finset.range n, ∑ j ∈ Finset.Ico 1 k, (k * r + j) = k * (k - 1) / 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      smul_eq_mul, sum_Ico_one_eq_div]
    have h2 : k * (k - 1) = 2 * (k * (k - 1) / 2) := by
      rw [← two_mul_sum_Ico_one k, Nat.mul_div_right _ (by decide)]
    calc k * (k - 1) / 2 * n ^ 2 + ((k - 1) * (k * n) + k * (k - 1) / 2)
        = k * (k - 1) / 2 * n ^ 2 + (k * (k - 1) * n + k * (k - 1) / 2) := by ring
      _ = k * (k - 1) / 2 * n ^ 2 + (2 * (k * (k - 1) / 2) * n + k * (k - 1) / 2) := by rw [← h2]
      _ = k * (k - 1) / 2 * (n + 1) ^ 2 := by ring

private lemma monic_neg_one_pow_mul_prod_one_sub_X_pow {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 0 < f i) :
    ((-1 : R[X]) ^ s.card * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X])).Monic := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | insert a s ha ih =>
    have hf_a : f a ≠ 0 := (hf a (Finset.mem_insert_self a s)).ne'
    have hf_s : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmon_a : (Polynomial.X ^ f a - Polynomial.C (1 : R)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hf_a
    have heq : (-1 : R[X]) ^ (insert a s).card *
          ∏ i ∈ insert a s, (1 - Polynomial.X ^ f i : R[X]) =
        (Polynomial.X ^ f a - Polynomial.C 1) *
          ((-1 : R[X]) ^ s.card * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X])) := by
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ', map_one]
      ring
    rw [heq]
    exact hmon_a.mul (ih hf_s)

private lemma natDegree_prod_one_sub_X_pow {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X])).natDegree = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hm_a : (Polynomial.X ^ f a - Polynomial.C (1 : R)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hf_a.ne'
    have hm_s : ((-1 : R[X]) ^ s.card * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X])).Monic :=
      monic_neg_one_pow_mul_prod_one_sub_X_pow s f hf_s
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ← natDegree_neg_one_pow_mul (1 + s.card), pow_add, pow_one]
    calc ((-1 : R[X]) * (-1 : R[X]) ^ s.card *
          ((1 - Polynomial.X ^ f a : R[X]) * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X]))).natDegree
        = ((Polynomial.X ^ f a - Polynomial.C 1) *
            ((-1 : R[X]) ^ s.card * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X]))).natDegree := by
          congr 1; simp only [map_one]; ring
      _ = (Polynomial.X ^ f a - Polynomial.C (1 : R)).natDegree +
            ((-1 : R[X]) ^ s.card * ∏ i ∈ s, (1 - Polynomial.X ^ f i : R[X])).natDegree :=
          hm_a.natDegree_mul hm_s
      _ = f a + ∑ i ∈ s, f i := by
          rw [Polynomial.natDegree_X_pow_sub_C, natDegree_neg_one_pow_mul, ih hf_s]

/-- Over a nontrivial commutative ring `R`,
`(borweinPoly R n k).natDegree = k * (k - 1) / 2 * n ^ 2`. -/
theorem natDegree_borweinPoly (R : Type*) [CommRing R] [Nontrivial R] (n k : ℕ) :
    (borweinPoly R n k).natDegree = k * (k - 1) / 2 * n ^ 2 := by
  rw [borweinPoly_eq_prod_range, ← Finset.prod_product']
  rw [natDegree_prod_one_sub_X_pow (Finset.range n ×ˢ Finset.Ico 1 k)
      (fun p ↦ k * p.1 + p.2) fun p hp ↦ by
    have hj1 : 1 ≤ p.2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp).2).1
    omega]
  rw [Finset.sum_product' (f := fun r j ↦ k * r + j)]
  exact sum_range_sum_Ico_eq n k

/-- Degree formula for `k = 3`: `(borweinPoly R n 3).natDegree = 3 * n ^ 2`. -/
theorem natDegree_borweinPoly_three (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (borweinPoly R n 3).natDegree = 3 * n ^ 2 := by
  simpa using natDegree_borweinPoly R n 3

/-- Degree formula for `k = 5`: `(borweinPoly R n 5).natDegree = 10 * n ^ 2`. -/
theorem natDegree_borweinPoly_five (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (borweinPoly R n 5).natDegree = 10 * n ^ 2 := by
  simpa using natDegree_borweinPoly R n 5

/-- Degree formula for `k = 7`: `(borweinPoly R n 7).natDegree = 21 * n ^ 2`. -/
theorem natDegree_borweinPoly_seven (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (borweinPoly R n 7).natDegree = 21 * n ^ 2 := by
  simpa using natDegree_borweinPoly R n 7

/-- Degree formula for powers of `borweinPoly`:
`((borweinPoly R n k) ^ i).natDegree = i * (k * (k - 1) / 2 * n ^ 2)`. -/
theorem natDegree_borweinPoly_pow (R : Type*) [CommRing R] [Nontrivial R] (n k i : ℕ) :
    ((borweinPoly R n k) ^ i).natDegree = i * (k * (k - 1) / 2 * n ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hm : ((-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k).Monic :=
      monic_neg_one_pow_mul_borweinPoly n hk
    calc ((borweinPoly R n k) ^ i).natDegree
        = (((-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k) ^ i).natDegree := by
          rw [mul_pow, ← pow_mul, natDegree_neg_one_pow_mul]
      _ = i * ((-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k).natDegree := hm.natDegree_pow i
      _ = i * (k * (k - 1) / 2 * n ^ 2) := by
          rw [natDegree_neg_one_pow_mul, natDegree_borweinPoly]

private lemma reflect_one_sub_X_pow {R : Type*} [Ring R] (m : ℕ) :
    (1 - Polynomial.X ^ m : R[X]).reflect m = -(1 - Polynomial.X ^ m) := by
  rw [Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_monomial,
    Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, neg_sub]

private lemma natDegree_one_sub_X_pow_le {R : Type*} [Ring R] (m : ℕ) :
    (1 - Polynomial.X ^ m : R[X]).natDegree ≤ m :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (Polynomial.natDegree_X_pow_le m))

/-- Over any ring `R`, `(1 - X ^ a) * (1 - X ^ b)` is reciprocal at formal degree `a + b`. -/
theorem isReciprocalAt_one_sub_X_pow_mul (R : Type*) [Ring R] (a b : ℕ) :
    ((1 - Polynomial.X ^ a : R[X]) * (1 - Polynomial.X ^ b)).IsReciprocalAt (a + b) := by
  rw [Polynomial.isReciprocalAt_iff_reflect]
  refine ⟨Polynomial.natDegree_mul_le.trans
    (add_le_add (natDegree_one_sub_X_pow_le a) (natDegree_one_sub_X_pow_le b)), ?_⟩
  rw [Polynomial.reflect_mul _ _ (natDegree_one_sub_X_pow_le a) (natDegree_one_sub_X_pow_le b),
    reflect_one_sub_X_pow, reflect_one_sub_X_pow, neg_mul_neg]

private lemma natDegree_borweinPoly_le {R : Type*} [CommRing R] (n k : ℕ) :
    (borweinPoly R n k).natDegree ≤ k * (k - 1) / 2 * n ^ 2 := by
  rw [borweinPoly_eq_prod_range, ← sum_range_sum_Ico_eq]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  exact (Polynomial.natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ natDegree_one_sub_X_pow_le _)

private lemma reflect_borweinPoly {R : Type*} [CommRing R] (n k : ℕ) :
    (borweinPoly R n k).reflect (k * (k - 1) / 2 * n ^ 2) =
      (-1 : R[X]) ^ ((k - 1) * n) * borweinPoly R n k := by
  rw [borweinPoly_eq_prod_range, ← sum_range_sum_Ico_eq]
  have houter := Polynomial.reflect_prod (Finset.range n)
    (fun r ↦ ∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * r + j) : R[X]))
    (fun r ↦ ∑ j ∈ Finset.Ico 1 k, (k * r + j))
    fun r _ ↦ (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ natDegree_one_sub_X_pow_le _)
  rw [houter]
  have hinner : ∀ r ∈ Finset.range n,
      (∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * r + j) : R[X])).reflect
        (∑ j ∈ Finset.Ico 1 k, (k * r + j)) =
        (-1 : R[X]) ^ (k - 1) * ∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (k * r + j)) := by
    intro r _
    have hir := Polynomial.reflect_prod (Finset.Ico 1 k)
      (fun j ↦ (1 - Polynomial.X ^ (k * r + j) : R[X])) (fun j ↦ k * r + j)
      fun j _ ↦ natDegree_one_sub_X_pow_le _
    rw [hir]
    have hc : (-1 : R[X]) ^ (k - 1) = ∏ _j ∈ Finset.Ico 1 k, (-1 : R[X]) := by
      rw [Finset.prod_const, Nat.card_Ico]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [reflect_one_sub_X_pow, neg_one_mul]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul]

/-- If `(k - 1) * n` is even, then `borweinPoly R n k` is reciprocal at formal degree
`k * (k - 1) / 2 * n ^ 2`. -/
theorem isReciprocalAt_borweinPoly_of_even (R : Type*) [CommRing R] {n k : ℕ}
    (h : Even ((k - 1) * n)) :
    (borweinPoly R n k).IsReciprocalAt (k * (k - 1) / 2 * n ^ 2) := by
  rw [Polynomial.isReciprocalAt_iff_reflect]
  refine ⟨natDegree_borweinPoly_le n k, ?_⟩
  rw [reflect_borweinPoly]
  obtain ⟨m, hm⟩ := h
  rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Whenever `k` is odd, `borweinPoly R n k` is reciprocal at formal degree
`k * (k - 1) / 2 * n ^ 2`. -/
theorem isReciprocalAt_borweinPoly_of_odd (R : Type*) [CommRing R] (n : ℕ) {k : ℕ}
    (hk : Odd k) :
    (borweinPoly R n k).IsReciprocalAt (k * (k - 1) / 2 * n ^ 2) := by
  obtain ⟨m, rfl⟩ := hk
  exact isReciprocalAt_borweinPoly_of_even R ⟨m * n, by
    rw [show 2 * m + 1 - 1 = 2 * m by omega]
    ring⟩

/-- Whenever `k` is odd, every natural power `(borweinPoly R n k) ^ i` is reciprocal at formal
degree `i * (k * (k - 1) / 2 * n ^ 2)`. -/
theorem isReciprocalAt_borweinPoly_pow_of_odd (R : Type*) [CommRing R] (n : ℕ) {k : ℕ}
    (hk : Odd k) (i : ℕ) :
    ((borweinPoly R n k) ^ i).IsReciprocalAt (i * (k * (k - 1) / 2 * n ^ 2)) :=
  (isReciprocalAt_borweinPoly_of_odd R n hk).pow i

/-- Specialization at `k = 3`: `((borweinPoly R n 3) ^ i).IsReciprocalAt (3 * i * n ^ 2)`. -/
theorem isReciprocalAt_borweinPoly_three_pow (R : Type*) [CommRing R] (n i : ℕ) :
    ((borweinPoly R n 3) ^ i).IsReciprocalAt (3 * i * n ^ 2) := by
  simpa [mul_assoc, mul_left_comm] using
    isReciprocalAt_borweinPoly_pow_of_odd R n (⟨1, rfl⟩ : Odd 3) i

/-- Specialization at `k = 5`: `((borweinPoly R n 5) ^ i).IsReciprocalAt (10 * i * n ^ 2)`. -/
theorem isReciprocalAt_borweinPoly_five_pow (R : Type*) [CommRing R] (n i : ℕ) :
    ((borweinPoly R n 5) ^ i).IsReciprocalAt (10 * i * n ^ 2) := by
  simpa [mul_assoc, mul_left_comm] using
    isReciprocalAt_borweinPoly_pow_of_odd R n (⟨2, rfl⟩ : Odd 5) i

end DegreeAndPalindromicity

section AndrewsRecurrences

private lemma signedMultisect_three_borweinPoly_succ_all (R : Type*) [CommRing R] (n : ℕ) :
    ((1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 0 +
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 1 +
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 2 =
      (borweinPoly R (n + 1) 3).signedMultisect 3 0) ∧
    ((1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 1 +
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 0 -
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 2 =
      (borweinPoly R (n + 1) 3).signedMultisect 3 1) ∧
    ((1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 2 +
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 0 -
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 1 =
      (borweinPoly R (n + 1) 3).signedMultisect 3 2) := by
  set P := borweinPoly R n 3
  set A := P.signedMultisect 3 0
  set B := P.signedMultisect 3 1
  set C := P.signedMultisect 3 2
  set A' := (1 + Polynomial.X ^ (2 * n + 1)) * A + Polynomial.X ^ (n + 1) * B +
    Polynomial.X ^ (n + 1) * C
  set B' := (1 + Polynomial.X ^ (2 * n + 1)) * B + Polynomial.X ^ n * A -
    Polynomial.X ^ (n + 1) * C
  set C' := (1 + Polynomial.X ^ (2 * n + 1)) * C + Polynomial.X ^ n * A -
    Polynomial.X ^ n * B
  have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 3) P
  have hico : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  have hP : P = A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
      Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) := by
    rw [← hrecon, hico, Finset.sum_pair (by decide)]
    simp only [A, B, C, pow_one, sub_add_eq_sub_sub]
  have hsucc : borweinPoly R (n + 1) 3 =
      P * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2))) := by
    rw [borweinPoly_succ_left, prod_Ico_one_three]
  have hcomp_pow : ∀ m : ℕ, (Polynomial.X ^ m : R[X]).comp (Polynomial.X ^ 3) =
      Polynomial.X ^ (3 * m) := fun m ↦ by
    rw [Polynomial.X_pow_comp, ← pow_mul, mul_comm]
  have hstep : borweinPoly R (n + 1) 3 =
      A'.comp (Polynomial.X ^ 3) - Polynomial.X * B'.comp (Polynomial.X ^ 3) -
        Polynomial.X ^ 2 * C'.comp (Polynomial.X ^ 3) := by
    rw [hsucc, hP]
    simp only [A', B', C', Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.one_comp, hcomp_pow]
    have hx1 : (Polynomial.X : R[X]) ^ (3 * n + 1) = Polynomial.X * Polynomial.X ^ (3 * n) := by
      rw [pow_succ']
    have hx2 : (Polynomial.X : R[X]) ^ (3 * n + 2) = Polynomial.X ^ 2 * Polynomial.X ^ (3 * n) := by
      rw [add_comm, pow_add]
    have hx3 : (Polynomial.X : R[X]) ^ (3 * (n + 1)) =
        Polynomial.X ^ 3 * Polynomial.X ^ (3 * n) := by
      rw [mul_add, mul_one, add_comm, pow_add]
    have hx6 : (Polynomial.X : R[X]) ^ (3 * (2 * n + 1)) =
        Polynomial.X ^ 3 * (Polynomial.X ^ (3 * n)) ^ 2 := by
      rw [mul_add, mul_one, add_comm, pow_add, ← pow_mul]
      congr 2
      ring
    rw [hx1, hx2, hx3, hx6]
    ring
  exact Polynomial.eq_signedMultisect_three_of_eq hstep

/-- First Andrews three-term recurrence for the `0`-th signed trisection of `borweinPoly R n 3`. -/
theorem signedMultisect_three_borweinPoly_zero_succ (R : Type*) [CommRing R] (n : ℕ) :
    (borweinPoly R (n + 1) 3).signedMultisect 3 0 =
      (1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 0 +
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 1 +
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 2 :=
  (signedMultisect_three_borweinPoly_succ_all R n).1.symm

/-- Second Andrews three-term recurrence for the `1`-st signed trisection of `borweinPoly R n 3`. -/
theorem signedMultisect_three_borweinPoly_one_succ (R : Type*) [CommRing R] (n : ℕ) :
    (borweinPoly R (n + 1) 3).signedMultisect 3 1 =
      (1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 1 +
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 0 -
        Polynomial.X ^ (n + 1) * (borweinPoly R n 3).signedMultisect 3 2 :=
  (signedMultisect_three_borweinPoly_succ_all R n).2.1.symm

/-- Third Andrews three-term recurrence for the `2`-nd signed trisection of `borweinPoly R n 3`. -/
theorem signedMultisect_three_borweinPoly_two_succ (R : Type*) [CommRing R] (n : ℕ) :
    (borweinPoly R (n + 1) 3).signedMultisect 3 2 =
      (1 + Polynomial.X ^ (2 * n + 1)) * (borweinPoly R n 3).signedMultisect 3 2 +
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 0 -
        Polynomial.X ^ n * (borweinPoly R n 3).signedMultisect 3 1 :=
  (signedMultisect_three_borweinPoly_succ_all R n).2.2.symm

end AndrewsRecurrences

section Witnesses

/-- Concrete expansion witness: `borweinPoly ℤ 1 3 = 1 - X - X ^ 2 + X ^ 3`. -/
theorem borweinPoly_one_three :
    borweinPoly ℤ 1 3 = 1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [borweinPoly_three_eq_prod, Finset.Icc_self, Finset.prod_singleton]
  ring

/-- Concrete signed trisections of `borweinPoly ℤ 0 3 = 1`. -/
theorem signedMultisect_three_borweinPoly_zero :
    (borweinPoly ℤ 0 3).signedMultisect 3 0 = 1 ∧
      (borweinPoly ℤ 0 3).signedMultisect 3 1 = 0 ∧
      (borweinPoly ℤ 0 3).signedMultisect 3 2 = 0 := by
  rw [borweinPoly_zero_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.signedMultisect_zero, ← Polynomial.C_1, Polynomial.multisect_C]
    simp
  · rw [Polynomial.signedMultisect_of_pos 3 (by decide), ← Polynomial.C_1, Polynomial.multisect_C]
    simp
  · rw [Polynomial.signedMultisect_of_pos 3 (by decide), ← Polynomial.C_1, Polynomial.multisect_C]
    simp

/-- Concrete signed trisections of `borweinPoly ℤ 1 3`, computed via Andrews's recurrences. -/
theorem signedMultisect_three_borweinPoly_one :
    (borweinPoly ℤ 1 3).signedMultisect 3 0 = 1 + Polynomial.X ∧
      (borweinPoly ℤ 1 3).signedMultisect 3 1 = 1 ∧
      (borweinPoly ℤ 1 3).signedMultisect 3 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [signedMultisect_three_borweinPoly_zero_succ ℤ 0, h0, h1, h2]
    ring
  · rw [signedMultisect_three_borweinPoly_one_succ ℤ 0, h0, h1, h2]
    ring
  · rw [signedMultisect_three_borweinPoly_two_succ ℤ 0, h0, h1, h2]
    ring

/-- Concrete signed trisections of `borweinPoly ℤ 2 3`, computed via Andrews's recurrences. -/
theorem signedMultisect_three_borweinPoly_two :
    (borweinPoly ℤ 2 3).signedMultisect 3 0 =
        1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      (borweinPoly ℤ 2 3).signedMultisect 3 1 = 1 + Polynomial.X + Polynomial.X ^ 3 ∧
      (borweinPoly ℤ 2 3).signedMultisect 3 2 = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_one
  refine ⟨?_, ?_, ?_⟩
  · rw [signedMultisect_three_borweinPoly_zero_succ ℤ 1, h0, h1, h2]
    ring
  · rw [signedMultisect_three_borweinPoly_one_succ ℤ 1, h0, h1, h2]
    ring
  · rw [signedMultisect_three_borweinPoly_two_succ ℤ 1, h0, h1, h2]
    ring

/-- Concrete expansion witness: `borweinPoly ℤ 2 3` computed from its signed trisections. -/
theorem borweinPoly_two_three :
    borweinPoly ℤ 2 3 =
      1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 - Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 6 - Polynomial.X ^ 8 + Polynomial.X ^ 9 - Polynomial.X ^ 10 -
        Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_two
  have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 3)
    (borweinPoly ℤ 2 3)
  have hico : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  rw [← hrecon, hico, Finset.sum_pair (by decide), h0, h1, h2]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
    Polynomial.one_comp, Polynomial.X_pow_comp, Polynomial.X_comp]
  ring

/-- Non-palindromic sharpness witness: for `k = 2` and `n = 1` (so `(k - 1) * n = 1` is odd),
`borweinPoly ℤ 1 2 = 1 - X` is not reciprocal at its degree `1`. -/
theorem not_isReciprocalAt_borweinPoly_one_two :
    ¬ (borweinPoly ℤ 1 2).IsReciprocalAt 1 := by
  have h12 : borweinPoly ℤ 1 2 = 1 - Polynomial.X := by
    rw [borweinPoly_eq_prod_range, Finset.range_one, Finset.prod_singleton,
      show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.prod_singleton, mul_zero,
      zero_add, pow_one]
  intro hrec
  have hc := hrec.coeff_sub (k := 0) (by decide)
  rw [h12, Nat.sub_zero] at hc
  simp [Polynomial.coeff_one] at hc

end Witnesses

end QSeries
