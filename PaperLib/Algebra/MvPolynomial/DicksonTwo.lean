module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Generalized Multivariate Dickson Polynomials of the Second Kind

This module defines the multivariate generalized Dickson polynomials of the second kind
`MvPolynomial.dicksonTwo k n R : MvPolynomial (Fin k) R` as weighted multinomial sums over
`MvPolynomial.weightedTuples k n`, establishes their basic API, proves their ordinary generating
function as the power-series inverse of `1 - ∑ r, β r * X ^ (r + 1)` over any commutative ring,
and specializes `k = 2` to Mathlib's `Polynomial.dickson 2 a n` and `Polynomial.Chebyshev.S`.

## Main declarations

* `MvPolynomial.weightedTuples`: finset of `k`-tuples `a : Fin k → ℕ` of total weight
  `∑ r : Fin k, (r.1 + 1) * a r = w`.
* `MvPolynomial.dicksonTwo`: the multivariate Dickson polynomial of the second kind of weight `n` in
  `k` variables.
* `MvPolynomial.one_sub_sum_mul_mk_eval_dicksonTwo`: generating series identity
  `(1 - ∑ r, C (β r) * X ^ (r + 1)) * mk (fun n ↦ eval β (dicksonTwo k n R)) = 1`.
* `MvPolynomial.mk_eval_dicksonTwo_eq_invOfUnit`, `MvPolynomial.mk_eval_dicksonTwo_eq_inv`:
  closed power-series inverse formulas.
* `MvPolynomial.eval_pair_dicksonTwo_eq_dickson_two`,
  `MvPolynomial.eval_pair_one_neg_one_dicksonTwo_eq_chebyshev_S`: univariate specializations at
  `k = 2` to Dickson polynomials of the second kind and Chebyshev `S` polynomials.

## References

* S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*,
  arXiv:2410.07922 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open Finset

/-- The finite set of `k`-tuples `a : Fin k → ℕ` of weighted degree `w`, meaning
`∑ r : Fin k, (r.1 + 1) * a r = w`. -/
@[expose]
def weightedTuples (k w : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (w + 1)).filter
    fun a ↦ ∑ r : Fin k, (r.val + 1) * a r = w

/-- Definitional unfolding of `MvPolynomial.weightedTuples`. -/
theorem weightedTuples_def (k w : ℕ) :
    weightedTuples k w =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (w + 1)).filter
        fun a ↦ ∑ r : Fin k, (r.val + 1) * a r = w :=
  rfl

@[simp]
theorem mem_weightedTuples {k w : ℕ} {a : Fin k → ℕ} :
    a ∈ weightedTuples k w ↔ ∑ r : Fin k, (r.val + 1) * a r = w := by
  simp only [weightedTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h r
  have hle : a r ≤ ∑ i : Fin k, (i.val + 1) * a i := by
    calc
      a r = 1 * a r := (one_mul _).symm
      _ ≤ (r.val + 1) * a r := Nat.mul_le_mul_right _ (Nat.succ_pos _)
      _ ≤ ∑ i : Fin k, (i.val + 1) * a i :=
        Finset.single_le_sum (f := fun i : Fin k ↦ (i.val + 1) * a i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- At weight `0`, the only weighted tuple is the zero tuple. -/
@[simp]
theorem weightedTuples_zero (k : ℕ) : weightedTuples k 0 = {0} := by
  ext a
  simp only [mem_weightedTuples, Finset.mem_singleton, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies, mul_eq_zero, funext_iff, Pi.zero_apply]
  refine ⟨fun h r ↦ ?_, fun h r ↦ Or.inr (h r)⟩
  rcases h r with h0 | ha
  · exact absurd h0 (Nat.succ_ne_zero _)
  · exact ha

/-- At weight `1` with `1 ≤ k`, the unique weighted tuple puts `1` in coordinate `0` and `0`
elsewhere. -/
@[simp]
theorem weightedTuples_one {k : ℕ} (hk : 1 ≤ k) :
    weightedTuples k 1 = {Pi.single ⟨0, hk⟩ 1} := by
  ext a
  simp only [mem_weightedTuples, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [Pi.single_apply]⟩
  have hzero : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → a i = 0 := by
    intro i hi
    have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    have hle : (i.val + 1) * a i ≤ 1 :=
      (Finset.single_le_sum (f := fun j : Fin k ↦ (j.val + 1) * a j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h
    by_contra hai
    have hai1 : 1 ≤ a i := Nat.pos_of_ne_zero hai
    have hge : 2 ≤ (i.val + 1) * a i := by
      calc
        2 ≤ i.val + 1 := Nat.succ_le_succ hi1
        _ = (i.val + 1) * 1 := (mul_one _).symm
        _ ≤ (i.val + 1) * a i := Nat.mul_le_mul_left _ hai1
    omega
  rw [Finset.sum_eq_single ⟨0, hk⟩ (fun i _ hi ↦ by simp [hzero i hi]) (by simp)] at h
  simp only [zero_add, one_mul] at h
  ext r
  by_cases hr : r = ⟨0, hk⟩
  · subst hr; simp [h]
  · simp [hr, hzero r hr]

/-- The generalized multivariate Dickson polynomial of the second kind of weight `n` in `k`
variables over `R`. -/
noncomputable def dicksonTwo (k n : ℕ) (R : Type*) [CommSemiring R] : MvPolynomial (Fin k) R :=
  ∑ a ∈ weightedTuples k n,
    (Nat.multinomial Finset.univ a : MvPolynomial (Fin k) R) * ∏ r : Fin k, X r ^ a r

/-- Definitional formula for `MvPolynomial.dicksonTwo`. -/
theorem dicksonTwo_def (k n : ℕ) (R : Type*) [CommSemiring R] :
    dicksonTwo k n R =
      ∑ a ∈ weightedTuples k n,
        (Nat.multinomial Finset.univ a : MvPolynomial (Fin k) R) * ∏ r : Fin k, X r ^ a r := by
  unfold dicksonTwo
  rfl

@[simp]
theorem eval_dicksonTwo (k n : ℕ) {R : Type*} [CommSemiring R] (β : Fin k → R) :
    eval β (dicksonTwo k n R) =
      ∑ a ∈ weightedTuples k n,
        (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r := by
  simp [dicksonTwo_def]

/-- Weight-`0` multivariate Dickson polynomial is `1`. -/
@[simp]
theorem dicksonTwo_zero (k : ℕ) (R : Type*) [CommSemiring R] : dicksonTwo k 0 R = 1 := by
  simp [dicksonTwo_def, Nat.multinomial]

/-- Weight-`1` multivariate Dickson polynomial is the first indeterminate `X 0` whenever `1 ≤ k`. -/
@[simp]
theorem dicksonTwo_one {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] :
    dicksonTwo k 1 R = X ⟨0, hk⟩ := by
  simp only [dicksonTwo_def, weightedTuples_one hk, Finset.sum_singleton,
    Nat.multinomial_single, Nat.cast_one, one_mul]
  rw [Finset.prod_eq_single ⟨0, hk⟩ (fun r _ hr ↦ by simp [hr]) (by simp)]
  simp

/-- Base change along any semiring homomorphism preserves `MvPolynomial.dicksonTwo`. -/
theorem map_dicksonTwo (k n : ℕ) {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    map f (dicksonTwo k n R) = dicksonTwo k n S := by
  simp [dicksonTwo_def, map_sum, map_mul, map_prod, map_pow]

private lemma coeff_sum_pow {R : Type*} [CommRing R] {k : ℕ} (β : Fin k → R) (m n : ℕ) :
    PowerSeries.coeff n ((∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) ^ m) =
      ∑ a ∈ Finset.piAntidiag Finset.univ m,
        if ∑ r : Fin k, (r.val + 1) * a r = n then
          (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r
        else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod :
      ∏ r : Fin k, (PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) ^ a r =
        PowerSeries.C (∏ r : Fin k, β r ^ a r) *
          PowerSeries.X ^ (∑ r : Fin k, (r.val + 1) * a r) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul]
  rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases h : ∑ r : Fin k, (r.val + 1) * a r = n
  · simp [h]
  · have hne : n ≠ ∑ r : Fin k, (r.val + 1) * a r := fun h' ↦ h h'.symm
    simp [h, hne]

private lemma coeff_sum_pow_eq_zero_of_lt {R : Type*} [CommRing R] {k : ℕ} (β : Fin k → R)
    {j m : ℕ} (hjm : j < m) :
    PowerSeries.coeff j ((∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) ^ m) =
      0 := by
  rw [coeff_sum_pow]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finset.mem_piAntidiag] at ha
  have hle : m ≤ ∑ r : Fin k, (r.val + 1) * a r := by
    rw [← ha.1]
    exact Finset.sum_le_sum fun r _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma sum_range_coeff_sum_pow {R : Type*} [CommRing R] {k : ℕ} (β : Fin k → R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n
          ((∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) ^ m) =
      eval β (dicksonTwo k n R) := by
  simp_rw [coeff_sum_pow]
  rw [eval_dicksonTwo]
  let f : (Fin k → ℕ) → R := fun a ↦ (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r
  have h1 :
      ∑ m ∈ Finset.range (n + 1),
          ∑ a ∈ Finset.piAntidiag Finset.univ m,
            (if ∑ r : Fin k, (r.val + 1) * a r = n then f a else 0) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ a ∈ (Finset.piAntidiag Finset.univ m).filter
            (fun a ↦ ∑ r : Fin k, (r.val + 1) * a r = n), f a := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
  rw [h1]
  have hbij := Finset.sum_sigma' (Finset.range (n + 1))
    (fun m ↦ (Finset.piAntidiag Finset.univ m).filter
      fun a ↦ ∑ r : Fin k, (r.val + 1) * a r = n)
    (fun _ a ↦ f a)
  rw [hbij]
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    exact mem_weightedTuples.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_piAntidiag] at hp₁ hp₂
    have hm : p₁.1 = p₂.1 := by
      rw [← hp₁.2.1.1, ← hp₂.2.1.1, heq]
    exact Sigma.ext hm (heq_of_eq heq)
  · intro a ha
    rw [mem_weightedTuples] at ha
    have hle : ∑ r : Fin k, a r ≤ n := by
      rw [← ha]
      exact Finset.sum_le_sum fun r _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ⟨⟨∑ r : Fin k, a r, a⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
    exact ⟨Nat.lt_succ_of_le hle, Finset.mem_piAntidiag.mpr ⟨rfl, fun r _ ↦ Finset.mem_univ r⟩, ha⟩
  · intro _ _; rfl

/-- **Generating series identity for `MvPolynomial.dicksonTwo`**: over any commutative ring `R`,
`(1 - ∑ r, C (β r) * X ^ (r + 1)) * mk (fun n ↦ eval β (dicksonTwo k n R)) = 1`. -/
theorem one_sub_sum_mul_mk_eval_dicksonTwo {R : Type*} [CommRing R] {k : ℕ} (β : Fin k → R) :
    (1 - ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) *
      PowerSeries.mk (fun n ↦ eval β (dicksonTwo k n R)) = 1 := by
  let S : PowerSeries R := ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)
  let G : PowerSeries R := PowerSeries.mk fun n ↦ eval β (dicksonTwo k n R)
  change (1 - S) * G = 1
  ext n
  have htrunc : ∀ j ≤ n, PowerSeries.coeff j G =
      PowerSeries.coeff j (∑ m ∈ Finset.range (n + 1), S ^ m) := by
    intro j hj
    rw [PowerSeries.coeff_mk, map_sum, ← Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ hj))]
    · exact (sum_range_coeff_sum_pow β j).symm
    · intro m hm hmj
      rw [Finset.mem_range] at hm hmj
      exact coeff_sum_pow_eq_zero_of_lt β (by omega)
  have hmul : PowerSeries.coeff n ((1 - S) * G) =
      PowerSeries.coeff n ((1 - S) * ∑ m ∈ Finset.range (n + 1), S ^ m) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [htrunc p.2 (by omega)]
  have hgeom : (1 - S) * ∑ m ∈ Finset.range (n + 1), S ^ m = 1 - S ^ (n + 1) := by
    calc
      (1 - S) * ∑ m ∈ Finset.range (n + 1), S ^ m
        = -((S - 1) * ∑ m ∈ Finset.range (n + 1), S ^ m) := by ring
      _ = -(S ^ (n + 1) - 1) := by rw [mul_geom_sum]
      _ = 1 - S ^ (n + 1) := by ring
  rw [hmul, hgeom, map_sub, coeff_sum_pow_eq_zero_of_lt β (Nat.lt_succ_self n), sub_zero]

/-- Over any commutative ring `R`, the generating series of `eval β (dicksonTwo k n R)` is the
unit power-series inverse of `1 - ∑ r, C (β r) * X ^ (r + 1)`. -/
theorem mk_eval_dicksonTwo_eq_invOfUnit {R : Type*} [CommRing R] {k : ℕ} (β : Fin k → R) :
    PowerSeries.mk (fun n ↦ eval β (dicksonTwo k n R)) =
      (1 - ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)).invOfUnit 1 := by
  let S : PowerSeries R := ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)
  let G : PowerSeries R := PowerSeries.mk fun n ↦ eval β (dicksonTwo k n R)
  have hconst : PowerSeries.constantCoeff (1 - S) = ((1 : Rˣ) : R) := by
    simp [S, map_sub, map_sum]
  have hinv := PowerSeries.invOfUnit_mul (1 - S) 1 hconst
  calc
    G = 1 * G := (one_mul G).symm
    _ = ((1 - S).invOfUnit 1 * (1 - S)) * G := by rw [hinv]
    _ = (1 - S).invOfUnit 1 * ((1 - S) * G) := mul_assoc _ _ _
    _ = (1 - S).invOfUnit 1 * 1 := by rw [one_sub_sum_mul_mk_eval_dicksonTwo β]
    _ = (1 - S).invOfUnit 1 := mul_one _

/-- Over any field `K`, the generating series of `eval β (dicksonTwo k n K)` is the power-series
inverse `(1 - ∑ r, C (β r) * X ^ (r + 1))⁻¹`. -/
theorem mk_eval_dicksonTwo_eq_inv {K : Type*} [Field K] {k : ℕ} (β : Fin k → K) :
    PowerSeries.mk (fun n ↦ eval β (dicksonTwo k n K)) =
      (1 - ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1))⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff
          (1 - ∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.val + 1)) =
        ((1 : Kˣ) : K) := by
    simp [map_sub, map_sum]
  rw [mk_eval_dicksonTwo_eq_invOfUnit, PowerSeries.invOfUnit_eq' _ 1 hconst]

/-- At `k = 2` and `β = ![t, -a]`, `MvPolynomial.dicksonTwo 2 n R` specializes to Mathlib's
univariate Dickson polynomial of the second kind `(Polynomial.dickson 2 a n).eval t`. -/
theorem eval_pair_dicksonTwo_eq_dickson_two {R : Type*} [CommRing R] (t a : R) (n : ℕ) :
    eval ![t, -a] (dicksonTwo 2 n R) = (Polynomial.dickson 2 a n).eval t := by
  let P : PowerSeries R := 1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2
  have hP : 1 - ∑ r : Fin 2, PowerSeries.C (![t, -a] r) * PowerSeries.X ^ (r.val + 1) = P := by
    simp [P, Fin.sum_univ_two, pow_one, map_neg]
    ring
  have h1 : P * PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R)) = 1 := by
    rw [← hP]
    exact one_sub_sum_mul_mk_eval_dicksonTwo ![t, -a]
  have h2 : (PowerSeries.mk fun m ↦ (Polynomial.dickson 2 a m).eval t) * P = 1 :=
    Polynomial.mk_dickson_two_eval_mul_one_sub_add_eq_one t a
  have hseries :
      PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R)) =
        PowerSeries.mk fun m ↦ (Polynomial.dickson 2 a m).eval t := by
    calc
      PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R))
        = 1 * PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R)) := (one_mul _).symm
      _ = ((PowerSeries.mk fun m ↦ (Polynomial.dickson 2 a m).eval t) * P) *
            PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R)) := by rw [h2]
      _ = (PowerSeries.mk fun m ↦ (Polynomial.dickson 2 a m).eval t) *
            (P * PowerSeries.mk (fun m ↦ eval ![t, -a] (dicksonTwo 2 m R))) := mul_assoc _ _ _
      _ = PowerSeries.mk fun m ↦ (Polynomial.dickson 2 a m).eval t := by rw [h1, mul_one]
  have hcoeff := congr_arg (PowerSeries.coeff n) hseries
  simpa using hcoeff

/-- At `k = 2` and `β = ![t, -1]`, `MvPolynomial.dicksonTwo 2 n R` specializes to Mathlib's
Chebyshev polynomial `(Polynomial.Chebyshev.S R n).eval t`. -/
theorem eval_pair_one_neg_one_dicksonTwo_eq_chebyshev_S {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    eval ![t, (-1 : R)] (dicksonTwo 2 n R) = (Polynomial.Chebyshev.S R n).eval t := by
  rw [eval_pair_dicksonTwo_eq_dickson_two t (1 : R) n, Polynomial.dickson_two_one_eq_chebyshev_S]

end MvPolynomial
