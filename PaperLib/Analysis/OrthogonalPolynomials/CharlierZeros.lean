module

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Charlier Orthogonality, Three-Term Recurrence, and Zeros

This module extends `PaperLib.Analysis.OrthogonalPolynomials.Charlier` with the
falling-factorial expansion and three-term recurrence of `Polynomial.charlierPoly`, the
integer-polynomial specialization `Polynomial.charlierPolyInt` for `a = 1`, the algebraic Poisson
linear functional `Polynomial.poissonFunctional` over arbitrary characteristic-zero fields, the
real Poisson series representation and strict positivity of `poissonFunctional ℝ a (Q ^ 2)` for
`0 < a`, the Szegő simple positive real root theory and ordered zero API
(`Polynomial.charlierZero`, `Polynomial.charlierLargestZero`), the orthonormal Charlier polynomials
`Polynomial.orthonormalCharlierPoly`, Krasikov's upper bound on the largest Charlier zero, and
non-integrality and explicit sign-bracket bounds for `a = 1`.

## Main declarations

* `Polynomial.charlierPoly_eq_sum_descPochhammer`, `Polynomial.X_mul_charlierPoly_zero`,
  `Polynomial.X_mul_charlierPoly_succ`: falling-factorial expansion and three-term recurrence for
  `Polynomial.charlierPoly`.
* `Polynomial.charlierPolyInt`, `Polynomial.charlierPolyInt_def`,
  `Polynomial.charlierPolyInt_map`, `Polynomial.eval_zero_charlierPolyInt`,
  `Polynomial.eval_one_charlierPolyInt`, `Polynomial.eval_neg_one_charlierPolyInt_pos`: integral
  specialization `C_n(X; 1) ∈ ℤ[X]` and its values at `0`, `1`, and `-1`.
* `Polynomial.poissonFunctional`, `Polynomial.poissonFunctional_def`,
  `Polynomial.poissonFunctional_C`, `Polynomial.poissonFunctional_descPochhammer`,
  `Polynomial.poissonFunctional_descPochhammer_mul_comp`,
  `Polynomial.poissonFunctional_charlierPoly_mul`,
  `Polynomial.poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt`,
  `Polynomial.poissonFunctional_charlierPoly_mul_charlierPoly`: Poisson linear functional and
  algebraic orthogonality of Charlier polynomials over characteristic-zero fields.
* `Polynomial.summable_poisson_eval`, `Polynomial.poissonFunctional_eq_tsum`,
  `Polynomial.poissonFunctional_sq_pos`: Poisson series representation and strict positivity over
  `ℝ` for `0 < a`.
* `Polynomial.splits_charlierPoly`, `Polynomial.nodup_roots_charlierPoly`,
  `Polynomial.separable_charlierPoly`, `Polynomial.pos_of_mem_roots_charlierPoly`,
  `Polynomial.card_roots_charlierPoly`, `Polynomial.card_roots_toFinset_charlierPoly`: real
  splitting, simplicity, separability, and positivity of all roots for `0 < a`.
* `Polynomial.charlierZero`, `Polynomial.charlierZero_def`,
  `Polynomial.strictMono_charlierZero`, `Polynomial.charlierZero_mem_roots`,
  `Polynomial.charlierZero_pos`, `Polynomial.eval_charlierZero`,
  `Polynomial.mem_roots_charlierPoly_iff_exists_charlierZero`,
  `Polynomial.charlierLargestZero`, `Polynomial.charlierLargestZero_def`,
  `Polynomial.charlierLargestZero_pos`, `Polynomial.eval_charlierLargestZero`,
  `Polynomial.charlierZero_le_charlierLargestZero`, `Polynomial.charlierLargestZero_le_iff`,
  `Polynomial.charlierLargestZero_one`, `Polynomial.charlierLargestZero_one_two`: ordered zero
  enumeration and largest zero API.
* `Polynomial.orthonormalCharlierPoly`, `Polynomial.orthonormalCharlierPoly_def`,
  `Polynomial.poissonFunctional_orthonormalCharlierPoly_mul`,
  `Polynomial.X_mul_orthonormalCharlierPoly_zero`,
  `Polynomial.X_mul_orthonormalCharlierPoly_succ`,
  `Polynomial.charlierLargestZero_le_krasikov_sharp`,
  `Polynomial.charlierLargestZero_le_krasikov`: orthonormal Charlier polynomials and Krasikov's
  upper bound on the largest zero.
* `Polynomial.not_isRoot_intCast_charlierPoly_one`, `Polynomial.two_lt_charlierLargestZero_one_two`,
  `Polynomial.charlierLargestZero_one_two_lt_three`,
  `Polynomial.four_lt_charlierLargestZero_one_three`,
  `Polynomial.charlierLargestZero_one_three_lt_five`,
  `Polynomial.five_lt_charlierLargestZero_one_four`,
  `Polynomial.charlierLargestZero_one_four_lt_six`,
  `Polynomial.charlierLargestZero_one_lt_two_mul_sub_one`: non-integrality of roots and sharp
  `a = 1` bounds on `charlierLargestZero 1 n`.
* `Polynomial.charlierZeros_witness_one`, `Polynomial.charlierZeros_witness_two`: concrete
  non-vacuity witnesses.

## References

* Patrick Solé, *The covering radius of permutation designs*, arXiv:2108.04275 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Nat fwdDiff

namespace Polynomial

/-! ### Section 1: Falling-Factorial Expansion, Three-Term Recurrence, and `a = 1` Integer Form -/

section RecurrenceAndInt

private lemma ascPochhammer_comp_neg_X (K : Type*) [CommRing K] (k : ℕ) :
    (ascPochhammer K k).comp (-X) = C ((-1 : K) ^ k) * descPochhammer K k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, add_comp, X_comp, natCast_comp,
      descPochhammer_succ_right, pow_succ, map_mul, map_neg, map_one]
    have hneg : -X + (k : K[X]) = -(X - (k : K[X])) := by ring
    rw [hneg]
    ring

/-- Expansion of `charlierPoly K a n` in the falling-factorial (`descPochhammer`) basis:
`C_n(X; a) = ∑ k ∈ range (n + 1), C ((-a⁻¹) ^ k * n.choose k) * descPochhammer K k`. -/
theorem charlierPoly_eq_sum_descPochhammer (K : Type*) [Field K] (a : K) (n : ℕ) :
    charlierPoly K a n =
      ∑ k ∈ range (n + 1), C ((-a⁻¹) ^ k * (n.choose k : K)) * descPochhammer K k := by
  rw [charlierPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ascPochhammer_comp_neg_X, ← mul_assoc, ← C_mul]
  congr 2
  rw [neg_eq_neg_one_mul a⁻¹, mul_pow]
  ring

/-- Base three-term recurrence for `charlierPoly` at `n = 0` (`a ≠ 0`):
`X * C_0(X; a) = -a * C_1(X; a) + a * C_0(X; a)`. -/
theorem X_mul_charlierPoly_zero (K : Type*) [Field K] {a : K} (ha : a ≠ 0) :
    X * charlierPoly K a 0 = -C a * charlierPoly K a 1 + C a * charlierPoly K a 0 := by
  rw [charlierPoly_zero, charlierPoly_one]
  have ha_inv : C a * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, map_one]
  linear_combination (norm := ring) X * ha_inv.symm

/-- Three-term recurrence for `charlierPoly` (`a ≠ 0`):
`X * C_{n+1}(X; a) = -a * C_{n+2}(X; a) + (n + 1 + a) * C_{n+1}(X; a) - (n + 1) * C_n(X; a)`. -/
theorem X_mul_charlierPoly_succ (K : Type*) [Field K] {a : K} (ha : a ≠ 0) (n : ℕ) :
    X * charlierPoly K a (n + 1) =
      -C a * charlierPoly K a (n + 2) + C ((n : K) + 1 + a) * charlierPoly K a (n + 1) -
        C ((n : K) + 1) * charlierPoly K a n := by
  have hc_step (k : ℕ) : -C a * C ((-a⁻¹) ^ (k + 1)) = C ((-a⁻¹) ^ k) := by
    rw [← map_neg, ← C_mul, pow_succ]
    congr 1
    field_simp [ha]
  have hX_desc (k : ℕ) : X * descPochhammer K k =
      descPochhammer K (k + 1) + C (k : K) * descPochhammer K k := by
    have h := descPochhammer_succ_right K k
    rw [C_eq_natCast]
    linear_combination -h
  have h_top : -C a * charlierPoly K a (n + 2) + C a * charlierPoly K a (n + 1) =
      ∑ k ∈ range (n + 2),
        C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * descPochhammer K (k + 1) := by
    rw [charlierPoly_eq_sum_descPochhammer K a (n + 2),
      charlierPoly_eq_sum_descPochhammer K a (n + 1), mul_sum, mul_sum,
      sum_range_succ' _ (n + 2), add_right_comm, ← sum_add_distrib]
    have h_split : ∑ k ∈ range (n + 2),
        (-C a * (C ((-a⁻¹) ^ (k + 1) * ((n + 2).choose (k + 1) : K)) *
            descPochhammer K (k + 1)) +
          C a * (C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * descPochhammer K k)) =
        ∑ k ∈ range (n + 2),
          C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * descPochhammer K (k + 1) +
        ∑ k ∈ range (n + 2),
          (C ((-a⁻¹) ^ (k + 1) * ((n + 1).choose (k + 1) : K)) *
              (-C a * descPochhammer K (k + 1)) -
            C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * (-C a * descPochhammer K k)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ (n + 1) k, Nat.cast_add, mul_add, map_add, add_mul]
      have hs : -C a * (C ((-a⁻¹) ^ (k + 1) * ((n + 1).choose k : K)) *
          descPochhammer K (k + 1)) =
          C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * descPochhammer K (k + 1) := by
        rw [map_mul, ← mul_assoc (-C a), ← mul_assoc (-C a), hc_step k, ← C_mul]
      linear_combination (norm := ring) hs
    rw [h_split, sum_range_sub (fun k ↦
      C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * (-C a * descPochhammer K k)) (n + 2)]
    simp only [Nat.cast_one, mul_one, Nat.choose_zero_right,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), Nat.cast_zero, mul_zero,
      map_zero, zero_mul]
    ring
  have h_mid : C ((n : K) + 1) * charlierPoly K a (n + 1) -
      C ((n : K) + 1) * charlierPoly K a n =
      ∑ k ∈ range (n + 2),
        C ((-a⁻¹) ^ k * ((n + 1).choose k : K) * (k : K)) * descPochhammer K k := by
    rw [charlierPoly_eq_sum_descPochhammer K a (n + 1),
      charlierPoly_eq_sum_descPochhammer K a n, mul_sum, mul_sum]
    have h_pad : ∑ k ∈ range (n + 1),
          C ((n : K) + 1) * (C ((-a⁻¹) ^ k * (n.choose k : K)) * descPochhammer K k) =
        ∑ k ∈ range (n + 2),
          C ((n : K) + 1) * (C ((-a⁻¹) ^ k * (n.choose k : K)) * descPochhammer K k) :=
      sum_subset (range_mono (Nat.le_succ (n + 1))) fun k hk hnot ↦ by
        have hkn : n < k := by
          have := mem_range.mp hk
          have hnk : ¬ k < n + 1 := fun h ↦ hnot (mem_range.mpr h)
          omega
        simp [Nat.choose_eq_zero_of_lt hkn]
    rw [h_pad, show (n : ℕ) + 1 + 1 = n + 2 by rfl, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hbin : ((n : K) + 1) * ((n + 1).choose k : K) - ((n : K) + 1) * (n.choose k : K) =
        ((n + 1).choose k : K) * (k : K) := by
      cases k with
      | zero => simp
      | succ m =>
        have hm : (((n + 1) * n.choose m : ℕ) : K) =
            (((n + 1).choose (m + 1) * (m + 1) : ℕ) : K) :=
          congrArg Nat.cast (Nat.add_one_mul_choose_eq n m)
        push_cast at hm
        calc ((n : K) + 1) * ((n + 1).choose (m + 1) : K) -
              ((n : K) + 1) * (n.choose (m + 1) : K)
            = ((n : K) + 1) * (((n + 1).choose (m + 1) : K) - (n.choose (m + 1) : K)) := by ring
          _ = ((n : K) + 1) * (n.choose m : K) := by
              rw [Nat.choose_succ_succ n m, Nat.cast_add]; ring
          _ = ((n + 1).choose (m + 1) : K) * ((m + 1 : ℕ) : K) := by push_cast; exact hm
    rw [← mul_sub, ← sub_mul, ← C_sub, ← mul_assoc (C ((n : K) + 1)), ← C_mul]
    congr 2
    linear_combination (-a⁻¹) ^ k * hbin
  have hLHS : X * charlierPoly K a (n + 1) =
      ∑ k ∈ range (n + 2),
        C ((-a⁻¹) ^ k * ((n + 1).choose k : K)) * descPochhammer K (k + 1) +
      ∑ k ∈ range (n + 2),
        C ((-a⁻¹) ^ k * ((n + 1).choose k : K) * (k : K)) * descPochhammer K k := by
    rw [charlierPoly_eq_sum_descPochhammer K a (n + 1), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm X, hX_desc k, mul_add, ← mul_assoc (C ((-a⁻¹) ^ k * ((n + 1).choose k : K))),
      ← C_mul]
  rw [hLHS, ← h_top, ← h_mid,
    show C ((n : K) + 1 + a) = C ((n : K) + 1) + C a by rw [← map_add]]
  ring

/-- Integral specialization of the Charlier polynomial at `a = 1` in `ℤ[X]`:
`charlierPolyInt n = ∑ k ∈ range (n + 1), C ((-1) ^ k * n.choose k) * descPochhammer ℤ k`. -/
noncomputable def charlierPolyInt (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * descPochhammer ℤ k

/-- Definitional expansion of `Polynomial.charlierPolyInt`. -/
theorem charlierPolyInt_def (n : ℕ) :
    charlierPolyInt n =
      ∑ k ∈ range (n + 1), C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * descPochhammer ℤ k :=
  rfl

/-- Mapping `charlierPolyInt n` into any field `K` gives `charlierPoly K 1 n`. -/
theorem charlierPolyInt_map (K : Type*) [Field K] (n : ℕ) :
    (charlierPolyInt n).map (Int.castRingHom K) = charlierPoly K 1 n := by
  rw [charlierPolyInt_def, charlierPoly_eq_sum_descPochhammer K 1 n, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map]
  simp

/-- Constant term evaluation of `charlierPolyInt n`: `(charlierPolyInt n).eval 0 = 1`. -/
@[simp]
theorem eval_zero_charlierPolyInt (n : ℕ) : (charlierPolyInt n).eval 0 = 1 := by
  rw [charlierPolyInt_def, eval_finsetSum, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [eval_mul, descPochhammer_ne_zero_eval_zero ℤ hk, mul_zero]
  · simp

/-- Evaluation of `charlierPolyInt n` at `1`: `(charlierPolyInt n).eval 1 = 1 - n`. -/
theorem eval_one_charlierPolyInt (n : ℕ) : (charlierPolyInt n).eval 1 = 1 - (n : ℤ) := by
  rw [charlierPolyInt_def, eval_finsetSum]
  cases n with
  | zero => simp
  | succ m =>
    have hsub : ∀ k ∈ range (m + 2), k ≠ 0 ∧ k ≠ 1 →
        (C ((-1 : ℤ) ^ k * ((m + 1).choose k : ℤ)) * descPochhammer ℤ k).eval 1 = 0 := by
      intro k _ ⟨_, hk1⟩
      have hk2 : 1 < k := by omega
      have h1 : (descPochhammer ℤ k).eval ((1 : ℕ) : ℤ) = 0 := descPochhammer_eval_natCast_of_lt hk2
      rw [Nat.cast_one] at h1
      rw [eval_mul, h1, mul_zero]
    rw [sum_eq_add 0 1 (by norm_num) hsub (fun h ↦ absurd (mem_range.mpr (by omega)) h)
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
    simp [Nat.cast_add, Nat.cast_one]

/-- Strict positivity of `charlierPolyInt n` at `-1`: `0 < (charlierPolyInt n).eval (-1)`. -/
theorem eval_neg_one_charlierPolyInt_pos (n : ℕ) : 0 < (charlierPolyInt n).eval (-1) := by
  rw [charlierPolyInt_def, eval_finsetSum]
  have hterm : ∀ k : ℕ,
      (C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * descPochhammer ℤ k).eval (-1) =
        ((n.descFactorial k : ℕ) : ℤ) := fun k ↦ by
    have hasc := ascPochhammer_eval_neg_eq_descPochhammer ℤ (-1 : ℤ) k
    rw [neg_neg, ascPochhammer_eval_one] at hasc
    have hdesc : (descPochhammer ℤ k).eval (-1 : ℤ) = (-1 : ℤ) ^ k * (k ! : ℤ) := by
      calc (descPochhammer ℤ k).eval (-1 : ℤ)
          = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (descPochhammer ℤ k).eval (-1 : ℤ)) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
        _ = (-1 : ℤ) ^ k * (k ! : ℤ) := by rw [← hasc]
    rw [eval_mul, eval_C, hdesc]
    calc (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ))
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * ((k ! : ℤ) * (n.choose k : ℤ)) := by ring
      _ = ((n.descFactorial k : ℕ) : ℤ) := by
          rw [← mul_pow, Nat.descFactorial_eq_factorial_mul_choose]; norm_num
  simp_rw [hterm]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have hnonneg : 0 ≤ ∑ k ∈ Ico 1 (n + 1), ((n.descFactorial k : ℕ) : ℤ) :=
    sum_nonneg fun k _ ↦ Int.natCast_nonneg _
  simp only [Nat.descFactorial_zero, Nat.cast_one]
  linarith

end RecurrenceAndInt

/-! ### Section 2: Poisson Linear Functional over Characteristic-Zero Fields -/

section PoissonFunctional

private lemma eq_of_eval_natCast_eq {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P Q : K[X]} (h : ∀ n : ℕ, P.eval (n : K) = Q.eval (n : K)) : P = Q :=
  eq_of_infinite_eval_eq P Q
    (Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → K)) Nat.cast_injective
      fun n ↦ h n)

private lemma poissonFunctional_sum_eq_of_natDegree_le {K : Type*} [Field K] (a : K) {P : K[X]}
    {N : ℕ} (hN : P.natDegree ≤ N) :
    ∑ k ∈ range (P.natDegree + 1), a ^ k / (k ! : K) * Δ_[1]^[k] P.eval 0 =
      ∑ k ∈ range (N + 1), a ^ k / (k ! : K) * Δ_[1]^[k] P.eval 0 := by
  refine sum_subset (range_mono (Nat.succ_le_succ hN)) fun k hk hnot ↦ ?_
  have hlt : P.natDegree < k := by
    have hkm := mem_range.mp hk
    have hkn : ¬ k < P.natDegree + 1 := fun h ↦ hnot (mem_range.mpr h)
    omega
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt, Pi.zero_apply, mul_zero]

private lemma eval_iterate_comp_add_one_sub {K : Type*} [CommRing K] (P : K[X]) (r : ℕ) (x : K) :
    ((fun R : K[X] ↦ R.comp (X + 1) - R)^[r] P).eval x = Δ_[1]^[r] P.eval x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eval_sub, eval_comp,
      eval_add, eval_X, eval_one, ih, ih]
    rfl

variable (K : Type*) [Field K] [CharZero K]

/-- The algebraic Poisson linear functional `Λ_a : K[X] →ₗ[K] K` defined on polynomials by
`Λ_a(P) = ∑_{k=0}^{\deg P} (a^k / k!) (Δ_[1]^k P)(0)`. Over `ℝ`, this agrees with the Poisson
expectation series `∑_{m=0}^∞ e^{-a} (a^m / m!) P(m)`. -/
noncomputable def poissonFunctional (a : K) : K[X] →ₗ[K] K where
  toFun P := ∑ k ∈ range (P.natDegree + 1), a ^ k / (k ! : K) * Δ_[1]^[k] P.eval 0
  map_add' P Q := by
    rw [poissonFunctional_sum_eq_of_natDegree_le a (natDegree_add_le P Q |>.trans le_rfl),
      poissonFunctional_sum_eq_of_natDegree_le a (le_max_left P.natDegree Q.natDegree),
      poissonFunctional_sum_eq_of_natDegree_le a (le_max_right P.natDegree Q.natDegree),
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have heval : (P + Q).eval = P.eval + Q.eval := by ext x; simp
    rw [heval, fwdDiff_iter_add, Pi.add_apply, mul_add]
  map_smul' c P := by
    rw [poissonFunctional_sum_eq_of_natDegree_le a (natDegree_smul_le c P), RingHom.id_apply,
      smul_eq_mul, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have heval : (c • P).eval = c • P.eval := by ext x; simp
    rw [heval, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Definitional expansion of `Polynomial.poissonFunctional`. -/
theorem poissonFunctional_def (a : K) (P : K[X]) :
    poissonFunctional K a P =
      ∑ k ∈ range (P.natDegree + 1), a ^ k / (k ! : K) * Δ_[1]^[k] P.eval 0 :=
  rfl

/-- `poissonFunctional` evaluates constants to themselves: `Λ_a(C c) = c`. -/
@[simp]
theorem poissonFunctional_C (a c : K) : poissonFunctional K a (C c) = c := by
  rw [poissonFunctional_def, natDegree_C, range_one, sum_singleton]
  simp

/-- Falling-factorial moment identity for `poissonFunctional`: `Λ_a((X)_m) = a ^ m`. -/
@[simp]
theorem poissonFunctional_descPochhammer (a : K) (m : ℕ) :
    poissonFunctional K a (descPochhammer K m) = a ^ m := by
  rw [poissonFunctional_def, descPochhammer_natDegree, sum_eq_single m]
  · simp only [TauCeti.fwdDiff_iter_descPochhammer_eval, Nat.descFactorial_self, tsub_self,
      descPochhammer_zero, eval_one, mul_one]
    have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hmf]
  · intro k hk hkm
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub : m - k ≠ 0 := by omega
    simp only [TauCeti.fwdDiff_iter_descPochhammer_eval, descPochhammer_ne_zero_eval_zero K hsub,
      mul_zero]
  · intro hnot
    exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hnot

private lemma poissonFunctional_X_mul_comp_sub_one (a : K) (P : K[X]) :
    poissonFunctional K a (X * P.comp (X - 1)) = a * poissonFunctional K a P := by
  let N := max (X * P.comp (X - 1)).natDegree (P.natDegree + 1)
  rw [poissonFunctional_def, poissonFunctional_sum_eq_of_natDegree_le a (N := N) (le_max_left _ _),
    poissonFunctional_def,
    poissonFunctional_sum_eq_of_natDegree_le a (N := N) ((Nat.le_succ _).trans (le_max_right _ _)),
    mul_sum]
  have hdiff : ∀ k : ℕ, Δ_[1]^[k] (X * P.comp (X - 1)).eval 0 =
      if k = 0 then 0 else (k : K) * Δ_[1]^[k - 1] P.eval 0 := fun k ↦ by
    have hprod : (X * P.comp (X - 1)).eval =
        (fun t : K ↦ t) • (fun t : K ↦ P.eval (t - 1)) := by
      ext t; simp
    rw [hprod, TauCeti.fwdDiff_iter_smul_eq_sum_range]
    cases k with
    | zero => simp
    | succ m =>
      have hid1 : Δ_[1]^[1] (fun t : K ↦ t) 0 = 1 := by simp [fwdDiff]
      have hid_ge : ∀ i, 2 ≤ i → Δ_[1]^[i] (fun t : K ↦ t) 0 = 0 := fun i hi ↦ by
        have hlin : (fun t : K ↦ t) = (X : K[X]).eval := by ext t; simp
        rw [hlin, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by rw [natDegree_X]; omega),
          Pi.zero_apply]
      rw [sum_eq_single 1]
      · simp only [Nat.choose_one_right, hid1, one_smul, nsmul_eq_mul, smul_eq_mul, one_mul,
          zero_add, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        congr 1
        have hshift : (fun t : K ↦ P.eval (t - 1)) = fun t : K ↦ P.eval (t + (-1 : K)) := by
          ext t; rw [sub_eq_add_neg]
        rw [hshift, fwdDiff_iter_comp_add 1 P.eval (-1) m 1, add_neg_cancel]
      · intro i _ hi1
        rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
        · have : i = 0 := by omega
          subst this; simp [show Δ_[1]^[0] (fun t : K ↦ t) 0 = 0 from rfl]
        · exact absurd rfl hi1
        · rw [hid_ge i hi2, zero_smul, nsmul_zero]
      · intro hnot
        exact absurd (mem_range.mpr (by omega)) hnot
  rw [sum_range_succ' _ N, sum_range_succ _ N]
  have hzero : a ^ 0 / ((0 : ℕ)! : K) * Δ_[1]^[0] (X * P.comp (X - 1)).eval 0 = 0 := by simp
  have hlast : a * (a ^ N / (N ! : K) * Δ_[1]^[N] P.eval 0) = 0 := by
    have hlt : P.natDegree < N := by have : P.natDegree + 1 ≤ N := le_max_right _ _; omega
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt, Pi.zero_apply, mul_zero, mul_zero]
  rw [hzero, add_zero, hlast, add_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hdiff (k + 1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hkn : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hkn, hkf]

/-- Shift-multiplication identity for `poissonFunctional`:
`Λ_a((X)_m * P(X - m)) = a ^ m * Λ_a(P)`. -/
theorem poissonFunctional_descPochhammer_mul_comp (a : K) (P : K[X]) (m : ℕ) :
    poissonFunctional K a (descPochhammer K m * P.comp (X - C (m : K))) =
      a ^ m * poissonFunctional K a P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : descPochhammer K (m + 1) * P.comp (X - C ((m + 1 : ℕ) : K)) =
        X * (descPochhammer K m * P.comp (X - C (m : K))).comp (X - 1) := by
      rw [descPochhammer_succ_left, mul_comp, comp_assoc, sub_comp, X_comp, C_comp]
      have harg : (X - 1) - C (m : K) = X - C ((m + 1 : ℕ) : K) := by
        rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
      rw [harg, mul_assoc]
    rw [hdecomp, poissonFunctional_X_mul_comp_sub_one K a, ih, pow_succ', mul_assoc]

private lemma iterate_comp_add_one_sub_eq_sum (Q : K[X]) (r : ℕ) :
    ((fun R : K[X] ↦ R.comp (X + 1) - R)^[r] Q) =
      ∑ k ∈ range (r + 1), C ((-1 : K) ^ (r - k) * (r.choose k : K)) * Q.comp (X + C (k : K)) := by
  refine eq_of_eval_natCast_eq fun m ↦ ?_
  rw [eval_iterate_comp_add_one_sub, fwdDiff_iter_eq_sum_shift, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, zsmul_eq_mul, nsmul_eq_mul,
    mul_one]
  push_cast
  rfl

/-- Discrete integration by parts for `poissonFunctional` against `charlierPoly` (`a ≠ 0`):
`Λ_a(C_r(X; a) * Q) = (-1)^r * Λ_a(Δ^r Q)`. -/
theorem poissonFunctional_charlierPoly_mul {a : K} (ha : a ≠ 0) (r : ℕ) (Q : K[X]) :
    poissonFunctional K a (charlierPoly K a r * Q) =
      (-1 : K) ^ r * poissonFunctional K a ((fun R : K[X] ↦ R.comp (X + 1) - R)^[r] Q) := by
  rw [charlierPoly_eq_sum_descPochhammer K a r, sum_mul, map_sum]
  have hterm : ∀ k ∈ range (r + 1),
      poissonFunctional K a (C ((-a⁻¹) ^ k * (r.choose k : K)) * descPochhammer K k * Q) =
        (-1 : K) ^ k * (r.choose k : K) * poissonFunctional K a (Q.comp (X + C (k : K))) := by
    intro k _
    have hQshift : Q = (Q.comp (X + C (k : K))).comp (X - C (k : K)) := by
      rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    conv_lhs => rw [mul_assoc, hQshift, ← smul_eq_C_mul]
    rw [map_smul, smul_eq_mul, poissonFunctional_descPochhammer_mul_comp,
      neg_eq_neg_one_mul a⁻¹, mul_pow]
    have ha_k : a⁻¹ ^ k * a ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
    calc (-1 : K) ^ k * a⁻¹ ^ k * (r.choose k : K) *
          (a ^ k * poissonFunctional K a (Q.comp (X + C (k : K))))
        = (-1 : K) ^ k * (a⁻¹ ^ k * a ^ k) * (r.choose k : K) *
            poissonFunctional K a (Q.comp (X + C (k : K))) := by ring
      _ = (-1 : K) ^ k * (r.choose k : K) * poissonFunctional K a (Q.comp (X + C (k : K))) := by
          rw [ha_k, mul_one]
  rw [sum_congr rfl hterm, iterate_comp_add_one_sub_eq_sum, map_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsign : (-1 : K) ^ r * (-1 : K) ^ (r - k) = (-1 : K) ^ k := by
    rw [← pow_add, show r + (r - k) = 2 * (r - k) + k by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hsign]

/-- Orthogonality of `charlierPoly K a r` to all polynomials of degree `< r` under
`poissonFunctional K a` (`a ≠ 0`). -/
theorem poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt {a : K} (ha : a ≠ 0)
    {r : ℕ} {Q : K[X]} (hQ : Q.degree < r) :
    poissonFunctional K a (charlierPoly K a r * Q) = 0 := by
  rw [poissonFunctional_charlierPoly_mul K ha r Q]
  have hQdiff : ((fun R : K[X] ↦ R.comp (X + 1) - R)^[r] Q) = 0 := by
    refine eq_of_eval_natCast_eq fun m ↦ ?_
    rw [eval_iterate_comp_add_one_sub, eval_zero]
    by_cases hQ0 : Q = 0
    · subst hQ0; simp [fwdDiff_iter_eq_sum_shift]
    · have hnd : Q.natDegree < r := by
        rw [degree_eq_natDegree hQ0] at hQ
        exact WithBot.coe_lt_coe.mp hQ
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hnd, Pi.zero_apply]
  rw [hQdiff, map_zero, mul_zero]

/-- Full `poissonFunctional` orthogonality and squared norm of Charlier polynomials (`a ≠ 0`):
`Λ_a(C_r(X; a) * C_s(X; a)) = if r = s then a⁻¹ ^ r * r! else 0`. -/
theorem poissonFunctional_charlierPoly_mul_charlierPoly {a : K} (ha : a ≠ 0) (r s : ℕ) :
    poissonFunctional K a (charlierPoly K a r * charlierPoly K a s) =
      if r = s then a⁻¹ ^ r * (r ! : K) else 0 := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [ite_eq_right hrs.ne, mul_comm]
    exact poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt K ha
      ((degree_charlierPoly_le K a r).trans_lt (WithBot.coe_lt_coe.mpr hrs))
  · rw [ite_eq_left rfl, poissonFunctional_charlierPoly_mul K ha r]
    have hdiff : ((fun R : K[X] ↦ R.comp (X + 1) - R)^[r] (charlierPoly K a r)) =
        C ((-a⁻¹) ^ r * (r ! : K)) := by
      refine eq_of_eval_natCast_eq fun m ↦ ?_
      rw [eval_iterate_comp_add_one_sub, eval_C]
      have hfd := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial (charlierPoly K a r))
        (m : K)
      simp only [natDegree_charlierPoly K ha r, leadingCoeff_charlierPoly K ha r, Pi.smul_apply,
        smul_eq_mul] at hfd
      simpa [mul_comm] using hfd
    rw [hdiff, poissonFunctional_C, neg_eq_neg_one_mul a⁻¹, mul_pow]
    have hsq : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (a⁻¹ ^ r * (r ! : K)) * hsq
  · rw [ite_eq_right hsr.ne']
    exact poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt K ha
      ((degree_charlierPoly_le K a s).trans_lt (WithBot.coe_lt_coe.mpr hsr))

end PoissonFunctional

/-! ### Section 3: Real Poisson Series Representation and Strict Positivity -/

section RealPoisson

private lemma hasSum_poisson_descPochhammer (a : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ Real.exp (-a) * a ^ m / (m ! : ℝ) * (descPochhammer ℝ k).eval (m : ℝ))
      (a ^ k) := by
  have hexp : HasSum (fun j : ℕ ↦ a ^ j / (j ! : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial a).hasSum
  have hshift : HasSum
      (fun j : ℕ ↦ Real.exp (-a) * a ^ (j + k) / ((j + k)! : ℝ) *
        (descPochhammer ℝ k).eval ((j + k : ℕ) : ℝ)) (a ^ k) := by
    have hmul := hexp.mul_left (Real.exp (-a) * a ^ k)
    have hval : Real.exp (-a) * a ^ k * Real.exp a = a ^ k := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hval] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial]
    have hfac : ((j + k).descFactorial k : ℝ) * (j ! : ℝ) = ((j + k)! : ℝ) := by
      exact_mod_cast (by
        have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
        rw [Nat.add_sub_cancel] at hc
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        nlinarith)
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hjkf : ((j + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + k).factorial_ne_zero
    rw [pow_add]
    field_simp [hjf, hjkf]
    rw [← hfac]
    ring
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ range k,
      Real.exp (-a) * a ^ i / (i ! : ℝ) * (descPochhammer ℝ k).eval (i : ℝ) = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [descPochhammer_eval_natCast_of_lt (mem_range.mp hi), mul_zero]
  simpa [hzero] using hshift

private lemma pow_eq_sum_stirlingSecond_mul_descPochhammer (m : ℕ) :
    (X ^ m : ℝ[X]) =
      ∑ j ∈ range (m + 1), (m.stirlingSecond j : ℝ[X]) * descPochhammer ℝ j := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_pow, eval_X, eval_finsetSum]
  simpa [eval_mul, eval_natCast] using TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval m x

private lemma exists_coeffs_descPochhammer (P : ℝ[X]) :
    ∃ c : ℕ → ℝ, P = ∑ j ∈ range (P.natDegree + 1), C (c j) * descPochhammer ℝ j := by
  let c : ℕ → ℝ := fun j ↦ ∑ i ∈ range (P.natDegree + 1), P.coeff i * (i.stirlingSecond j : ℝ)
  refine ⟨c, ?_⟩
  calc P = ∑ i ∈ range (P.natDegree + 1), C (P.coeff i) * X ^ i := by
        conv_lhs => rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self P.natDegree)]
        exact sum_congr rfl fun i _ ↦ (C_mul_X_pow_eq_monomial).symm
    _ = ∑ i ∈ range (P.natDegree + 1), C (P.coeff i) *
          ∑ j ∈ range (i + 1), (i.stirlingSecond j : ℝ[X]) * descPochhammer ℝ j := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [pow_eq_sum_stirlingSecond_mul_descPochhammer]
    _ = ∑ i ∈ range (P.natDegree + 1),
          ∑ j ∈ range (P.natDegree + 1),
            C (P.coeff i * (i.stirlingSecond j : ℝ)) * descPochhammer ℝ j := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hid : i ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [mul_sum, ← sum_subset (range_mono (Nat.succ_le_succ hid)) fun j hj hnot ↦ ?_]
        · refine sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, C_eq_natCast, mul_assoc]
        · have hij : i < j := by
            have := mem_range.mp hj
            have hni : ¬ j < i + 1 := fun h ↦ hnot (mem_range.mpr h)
            omega
          simp [Nat.stirlingSecond_eq_zero_of_lt hij]
    _ = ∑ j ∈ range (P.natDegree + 1), C (c j) * descPochhammer ℝ j := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_mul, map_sum]

/-- Summability of any real polynomial against the Poisson weights `e^{-a} a^m / m!`. -/
theorem summable_poisson_eval (a : ℝ) (P : ℝ[X]) :
    Summable (fun m : ℕ ↦ Real.exp (-a) * a ^ m / (m ! : ℝ) * P.eval (m : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer P
  have hsum : Summable (fun m : ℕ ↦ ∑ j ∈ range (P.natDegree + 1),
      c j * (Real.exp (-a) * a ^ m / (m ! : ℝ) * (descPochhammer ℝ j).eval (m : ℝ))) :=
    summable_sum fun j _ ↦ (hasSum_poisson_descPochhammer a j).summable.mul_left (c j)
  refine hsum.congr fun m ↦ ?_
  conv_rhs => rw [hc, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C]
  ring

/-- Equality between the algebraic functional `poissonFunctional ℝ a P` and the convergent Poisson
series `∑' m : ℕ, Real.exp (-a) * a ^ m / m! * P.eval m` for every `a : ℝ`. -/
theorem poissonFunctional_eq_tsum (a : ℝ) (P : ℝ[X]) :
    poissonFunctional ℝ a P =
      ∑' m : ℕ, Real.exp (-a) * a ^ m / (m ! : ℝ) * P.eval (m : ℝ) := by
  obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer P
  have hLHS : poissonFunctional ℝ a P = ∑ j ∈ range (P.natDegree + 1), c j * a ^ j := by
    conv_lhs => rw [hc, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, poissonFunctional_descPochhammer]
  have hRHS : ∑' m : ℕ, Real.exp (-a) * a ^ m / (m ! : ℝ) * P.eval (m : ℝ) =
      ∑ j ∈ range (P.natDegree + 1), c j * a ^ j := by
    have hfun : (fun m : ℕ ↦ Real.exp (-a) * a ^ m / (m ! : ℝ) * P.eval (m : ℝ)) =
        fun m : ℕ ↦ ∑ j ∈ range (P.natDegree + 1),
          c j * (Real.exp (-a) * a ^ m / (m ! : ℝ) * (descPochhammer ℝ j).eval (m : ℝ)) := by
      ext m
      conv_lhs => rw [hc, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C]
      ring
    rw [hfun, Summable.tsum_finsetSum fun j _ ↦
      (hasSum_poisson_descPochhammer a j).summable.mul_left (c j)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, (hasSum_poisson_descPochhammer a j).tsum_eq]
  rw [hLHS, hRHS]

/-- Strict positivity of `poissonFunctional ℝ a (Q ^ 2)` for `0 < a` and `Q ≠ 0`. -/
theorem poissonFunctional_sq_pos {a : ℝ} (ha : 0 < a) {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < poissonFunctional ℝ a (Q ^ 2) := by
  rw [poissonFunctional_eq_tsum]
  have hne : ∃ m : ℕ, Q.eval (m : ℝ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (eq_zero_of_infinite_isRoot Q
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m ↦ hall m))
  obtain ⟨m₀, hm₀⟩ := hne
  have hpos_m₀ : 0 < Real.exp (-a) * a ^ m₀ / (m₀ ! : ℝ) * (Q ^ 2).eval (m₀ : ℝ) := by
    rw [eval_pow]
    have hsq : 0 < Q.eval (m₀ : ℝ) ^ 2 := sq_pos_of_ne_zero hm₀
    positivity
  have hnonneg : ∀ m : ℕ, 0 ≤ Real.exp (-a) * a ^ m / (m ! : ℝ) * (Q ^ 2).eval (m : ℝ) := by
    intro m; rw [eval_pow]; positivity
  exact (summable_poisson_eval a (Q ^ 2)).tsum_pos hnonneg m₀ hpos_m₀

end RealPoisson

/-! ### Section 4: Real Splitting, Simplicity, Positivity of Roots, and Ordered Zero API -/

section RealRoots

private lemma eval_constant_sign_on_nonneg {R : ℝ[X]} (hR : ∀ x : ℝ, 0 ≤ x → R.eval x ≠ 0) :
    (∀ x : ℝ, 0 ≤ x → 0 < R.eval x) ∨ (∀ x : ℝ, 0 ≤ x → R.eval x < 0) := by
  have h0 : R.eval 0 ≠ 0 := hR 0 le_rfl
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    intro x hx
    by_contra hge
    push Not at hge
    have hlt : 0 < R.eval x := lt_of_le_of_ne hge (hR x hx).symm
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx R.continuous.continuousOn ⟨hneg.le, hlt.le⟩
    exact hR c hc.1 hce
  · left
    intro x hx
    by_contra hle
    push Not at hle
    have hlt : R.eval x < 0 := lt_of_le_of_ne hle (hR x hx)
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx R.continuous.continuousOn ⟨hlt.le, hpos.le⟩
    exact hR c hc.1 hce

private lemma charlierPoly_odd_pos_roots_card_ge {a : ℝ} (ha : 0 < a) (n : ℕ) :
    n ≤ ((charlierPoly ℝ a n).roots.toFinset.filter
      (fun r ↦ 0 < r ∧ Odd ((charlierPoly ℝ a n).rootMultiplicity r))).card := by
  classical
  set P := charlierPoly ℝ a n
  have hPne : P ≠ 0 := charlierPoly_ne_zero ℝ a n
  set S : Finset ℝ :=
    P.roots.toFinset.filter (fun r ↦ 0 < r ∧ Odd (P.rootMultiplicity r))
  by_contra hlt
  push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQmon : Q.Monic := monic_prod_X_sub_C id S
  have hQdeg : Q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hQmon.ne_zero, natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simpa using WithBot.coe_lt_coe.mpr hlt
  have horth : poissonFunctional ℝ a (P * Q) = 0 :=
    poissonFunctional_charlierPoly_mul_eq_zero_of_degree_lt ℝ ha.ne' hQdeg
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hPne (by rw [hPfac, hq0, mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ 0 < r)
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ ¬ 0 < r)
  have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ by
    simp only [S, A, mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ P.rootMultiplicity r) * q
  have hRno : ∀ x : ℝ, 0 ≤ x → R.eval x ≠ 0 := by
    intro x hx hRx
    rw [eval_mul, eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0
    · rw [Finset.prod_eq_zero_iff] at hB0
      rcases hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      have hxr : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
      subst hxr
      have hx0 : x = 0 := le_antisymm (not_lt.mp (mem_filter.mp hrB).2) hx
      subst hx0
      have hev0 : P.eval 0 = 0 :=
        (mem_roots hPne).mp (Multiset.mem_toFinset.mp (mem_filter.mp hrB).1)
      rw [eval_zero_charlierPoly] at hev0
      exact one_ne_zero hev0
    · have hmem : x ∈ q.roots := (mem_roots hqne).mpr hq0
      rw [hqroots] at hmem
      exact Multiset.notMem_zero x hmem
  have hPQeval : ∀ x : ℝ, (P * Q).eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x := by
    intro x
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [R, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      refine Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [eval_mul, hPev, hQev, mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add]
  have heven_exp : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (P.rootMultiplicity r)
    · have hrS : r ∈ S := by
        simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]
      exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hPQne : P * Q ≠ 0 := mul_ne_zero hPne hQmon.ne_zero
  have hm_ex : ∃ m : ℕ, (P * Q).eval (m : ℝ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPQne (eq_zero_of_infinite_isRoot (P * Q)
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m ↦ hall m))
  obtain ⟨m₀, hm₀⟩ := hm_ex
  rcases eval_constant_sign_on_nonneg hRno with hRpos | hRneg
  · have hnonneg : ∀ m : ℕ, 0 ≤ Real.exp (-a) * a ^ m / (m ! : ℝ) * (P * Q).eval (m : ℝ) := by
      intro m
      rw [hPQeval]
      exact mul_nonneg (by positivity)
        (mul_nonneg (hprod_nonneg _) (hRpos (m : ℝ) (Nat.cast_nonneg _)).le)
    have htsum_pos := (summable_poisson_eval a (P * Q)).tsum_pos hnonneg m₀
      (lt_of_le_of_ne (hnonneg m₀) (mul_ne_zero (by positivity) hm₀).symm)
    rw [← poissonFunctional_eq_tsum, horth] at htsum_pos
    exact lt_irrefl 0 htsum_pos
  · have hnonneg : ∀ m : ℕ,
        0 ≤ Real.exp (-a) * a ^ m / (m ! : ℝ) * (-(P * Q)).eval (m : ℝ) := by
      intro m
      rw [eval_neg, hPQeval]
      exact mul_nonneg (by positivity) (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg _) (hRneg (m : ℝ) (Nat.cast_nonneg _)).le))
    have htsum_pos := (summable_poisson_eval a (-(P * Q))).tsum_pos hnonneg m₀
      (lt_of_le_of_ne (hnonneg m₀) (by
        rw [eval_neg]
        exact (mul_ne_zero (by positivity) (neg_ne_zero.mpr hm₀)).symm))
    rw [← poissonFunctional_eq_tsum, map_neg, horth, neg_zero] at htsum_pos
    exact lt_irrefl 0 htsum_pos

/-- For `0 < a`, the Charlier polynomial `charlierPoly ℝ a n` has `n` roots counted with
multiplicity. -/
theorem card_roots_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (charlierPoly ℝ a n).roots.card = n := by
  classical
  have hodd := charlierPoly_odd_pos_roots_card_ge ha n
  have h1 := Finset.card_filter_le (charlierPoly ℝ a n).roots.toFinset
    (fun r ↦ 0 < r ∧ Odd ((charlierPoly ℝ a n).rootMultiplicity r))
  have h2 : (charlierPoly ℝ a n).roots.toFinset.card ≤ (charlierPoly ℝ a n).roots.card :=
    Multiset.toFinset_card_le _
  have h3 : (charlierPoly ℝ a n).roots.card ≤ n := by
    simpa [natDegree_charlierPoly ℝ ha.ne' n] using card_roots' (charlierPoly ℝ a n)
  omega

/-- For `0 < a`, the Charlier polynomial `charlierPoly ℝ a n` has `n` distinct real roots. -/
theorem card_roots_toFinset_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (charlierPoly ℝ a n).roots.toFinset.card = n := by
  classical
  have hodd := charlierPoly_odd_pos_roots_card_ge ha n
  have h1 := Finset.card_filter_le (charlierPoly ℝ a n).roots.toFinset
    (fun r ↦ 0 < r ∧ Odd ((charlierPoly ℝ a n).rootMultiplicity r))
  have h2 : (charlierPoly ℝ a n).roots.toFinset.card ≤ (charlierPoly ℝ a n).roots.card :=
    Multiset.toFinset_card_le _
  rw [card_roots_charlierPoly ha n] at h2
  omega

/-- For `0 < a`, `charlierPoly ℝ a n` splits completely over `ℝ`. -/
theorem splits_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) : (charlierPoly ℝ a n).Splits := by
  rw [splits_iff_card_roots, card_roots_charlierPoly ha n, natDegree_charlierPoly ℝ ha.ne' n]

/-- For `0 < a`, all real roots of `charlierPoly ℝ a n` are simple (no duplicates). -/
theorem nodup_roots_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (charlierPoly ℝ a n).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, card_roots_toFinset_charlierPoly ha n,
    card_roots_charlierPoly ha n]

/-- For `0 < a`, `charlierPoly ℝ a n` is separable over `ℝ`. -/
theorem separable_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) : (charlierPoly ℝ a n).Separable :=
  (nodup_roots_iff_of_splits (charlierPoly_ne_zero ℝ a n) (splits_charlierPoly ha n)).mp
    (nodup_roots_charlierPoly ha n)

/-- For `0 < a`, every real root of `charlierPoly ℝ a n` is strictly positive. -/
theorem pos_of_mem_roots_charlierPoly {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ}
    (hx : x ∈ (charlierPoly ℝ a n).roots) : 0 < x := by
  classical
  set S := (charlierPoly ℝ a n).roots.toFinset.filter
    (fun r ↦ 0 < r ∧ Odd ((charlierPoly ℝ a n).rootMultiplicity r))
  have hsub : S ⊆ (charlierPoly ℝ a n).roots.toFinset := Finset.filter_subset _ _
  have hcard : S.card = (charlierPoly ℝ a n).roots.toFinset.card := by
    have hle : S.card ≤ (charlierPoly ℝ a n).roots.toFinset.card := Finset.card_le_card hsub
    have hge : n ≤ S.card := charlierPoly_odd_pos_roots_card_ge ha n
    rw [card_roots_toFinset_charlierPoly ha n] at hle ⊢
    omega
  have heq : S = (charlierPoly ℝ a n).roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hxS : x ∈ S := by rw [heq]; exact Multiset.mem_toFinset.mpr hx
  exact (Finset.mem_filter.mp hxS).2.1

/-- The `k`-th smallest real zero of `charlierPoly ℝ a n` for `k : Fin n` (defaulting to `0` if
the distinct root set does not have cardinality `n`). -/
noncomputable def charlierZero (a : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if h : (charlierPoly ℝ a n).roots.toFinset.card = n then
    (charlierPoly ℝ a n).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional expansion of `Polynomial.charlierZero`. -/
theorem charlierZero_def (a : ℝ) (n : ℕ) (k : Fin n) :
    charlierZero a n k =
      if h : (charlierPoly ℝ a n).roots.toFinset.card = n then
        (charlierPoly ℝ a n).roots.toFinset.orderEmbOfFin h k
      else 0 :=
  rfl

private lemma charlierZero_eq_orderEmbOfFin {a : ℝ} (ha : 0 < a) (n : ℕ) (k : Fin n) :
    charlierZero a n k =
      (charlierPoly ℝ a n).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_charlierPoly ha n) k := by
  simp only [charlierZero_def, card_roots_toFinset_charlierPoly ha n, ↓reduceDIte]

/-- For `0 < a`, the zeros `charlierZero a n` are strictly increasing in `k : Fin n`. -/
theorem strictMono_charlierZero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    StrictMono (charlierZero a n) := by
  intro i j hij
  rw [charlierZero_eq_orderEmbOfFin ha n i, charlierZero_eq_orderEmbOfFin ha n j]
  exact ((charlierPoly ℝ a n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_charlierPoly ha n)).strictMono hij

/-- For `0 < a`, every ordered zero `charlierZero a n k` lies in `(charlierPoly ℝ a n).roots`. -/
theorem charlierZero_mem_roots {a : ℝ} (ha : 0 < a) (n : ℕ) (k : Fin n) :
    charlierZero a n k ∈ (charlierPoly ℝ a n).roots := by
  rw [charlierZero_eq_orderEmbOfFin ha n k]
  exact Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ _ k)

/-- For `0 < a`, every ordered zero `charlierZero a n k` is strictly positive. -/
theorem charlierZero_pos {a : ℝ} (ha : 0 < a) (n : ℕ) (k : Fin n) :
    0 < charlierZero a n k :=
  pos_of_mem_roots_charlierPoly ha n (charlierZero_mem_roots ha n k)

/-- For `0 < a`, `charlierPoly ℝ a n` vanishes at `charlierZero a n k`. -/
@[simp]
theorem eval_charlierZero {a : ℝ} (ha : 0 < a) (n : ℕ) (k : Fin n) :
    (charlierPoly ℝ a n).eval (charlierZero a n k) = 0 :=
  ((mem_roots (charlierPoly_ne_zero ℝ a n)).mp (charlierZero_mem_roots ha n k)).eq_zero

/-- For `0 < a`, membership in `(charlierPoly ℝ a n).roots` is equivalent to being
`charlierZero a n k` for some `k : Fin n`. -/
theorem mem_roots_charlierPoly_iff_exists_charlierZero {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ} :
    x ∈ (charlierPoly ℝ a n).roots ↔ ∃ k : Fin n, charlierZero a n k = x := by
  constructor
  · intro hx
    have hx' : x ∈ ((charlierPoly ℝ a n).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.mpr hx
    rw [← range_orderEmbOfFin _ (card_roots_toFinset_charlierPoly ha n)] at hx'
    rcases hx' with ⟨k, rfl⟩
    exact ⟨k, charlierZero_eq_orderEmbOfFin ha n k⟩
  · rintro ⟨k, rfl⟩
    exact charlierZero_mem_roots ha n k

/-- The largest real zero of `charlierPoly ℝ a n` for `0 < n` (and `0` at `n = 0`). -/
noncomputable def charlierLargestZero (a : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then charlierZero a n ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0

/-- Definitional expansion of `Polynomial.charlierLargestZero`. -/
theorem charlierLargestZero_def (a : ℝ) (n : ℕ) :
    charlierLargestZero a n =
      if h : 0 < n then charlierZero a n ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0 :=
  rfl

/-- For `0 < a` and `0 < n`, `charlierLargestZero a n` is strictly positive. -/
theorem charlierLargestZero_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    0 < charlierLargestZero a n := by
  simp only [charlierLargestZero_def, hn, ↓reduceDIte]
  exact charlierZero_pos ha n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- For `0 < a` and `0 < n`, `charlierPoly ℝ a n` vanishes at `charlierLargestZero a n`. -/
@[simp]
theorem eval_charlierLargestZero {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    (charlierPoly ℝ a n).eval (charlierLargestZero a n) = 0 := by
  simp only [charlierLargestZero_def, hn, ↓reduceDIte]
  exact eval_charlierZero ha n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Upper extremity: every ordered zero `charlierZero a n k` is at most
`charlierLargestZero a n`. -/
theorem charlierZero_le_charlierLargestZero {a : ℝ} (ha : 0 < a) {n : ℕ} (k : Fin n) :
    charlierZero a n k ≤ charlierLargestZero a n := by
  have hn : 0 < n := Fin.pos k
  simp only [charlierLargestZero_def, hn, ↓reduceDIte]
  exact (strictMono_charlierZero ha n).monotone (by change k.val ≤ n - 1; omega)

/-- Upper-bound characterization of the largest zero: for `0 < a` and `0 < n`,
`charlierLargestZero a n ≤ B` holds iff every real root of `charlierPoly ℝ a n` is at most `B`. -/
theorem charlierLargestZero_le_iff {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) {B : ℝ} :
    charlierLargestZero a n ≤ B ↔ ∀ x ∈ (charlierPoly ℝ a n).roots, x ≤ B := by
  constructor
  · intro hB x hx
    obtain ⟨k, rfl⟩ := (mem_roots_charlierPoly_iff_exists_charlierZero ha n).mp hx
    exact (charlierZero_le_charlierLargestZero ha k).trans hB
  · intro hall
    apply hall
    rw [mem_roots (charlierPoly_ne_zero ℝ a n), IsRoot.def]
    exact eval_charlierLargestZero ha hn

/-- For `0 < a`, the unique zero of `C_1(X; a) = 1 - a⁻¹ * X` is `a`. -/
@[simp]
theorem charlierLargestZero_one {a : ℝ} (ha : 0 < a) : charlierLargestZero a 1 = a := by
  have hev := eval_charlierLargestZero ha zero_lt_one
  rw [charlierPoly_one, eval_sub, eval_one, eval_mul, eval_C, eval_X] at hev
  have hmul : a⁻¹ * charlierLargestZero a 1 = 1 := by linarith
  have := congrArg (a * ·) hmul
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_one] at this
  exact this

/-- Explicit quadratic largest zero at `a = 1`, `n = 2`: `(3 + √5) / 2`. -/
theorem charlierLargestZero_one_two : charlierLargestZero 1 2 = (3 + Real.sqrt 5) / 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let r : Fin 2 → ℝ := fun i ↦ if i.val = 0 then (3 - Real.sqrt 5) / 2 else (3 + Real.sqrt 5) / 2
  have hr_mem : ∀ i : Fin 2, r i ∈ (charlierPoly ℝ 1 2).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (charlierPoly_ne_zero ℝ 1 2), IsRoot.def,
      charlierPoly_two]
    simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, inv_one,
      mul_one, one_pow]
    fin_cases i <;> dsimp [r] <;> nlinarith [hsq5]
  have hr_mono : StrictMono r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    dsimp [r]
    linarith
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_charlierPoly zero_lt_one 2)
    hr_mem hr_mono
  have h1 := congrFun huniq 1
  simp only [charlierLargestZero_def, Nat.zero_lt_two, ↓reduceDIte,
    charlierZero_eq_orderEmbOfFin zero_lt_one]
  simpa [r] using h1.symm

end RealRoots

/-! ### Section 5: Orthonormal Charlier Polynomials and Krasikov's Upper Bound -/

section OrthonormalAndKrasikov

/-- The `n`-th orthonormal Charlier polynomial `p_n(X; a) = √(a^n / n!) * C_n(X; a)` over `ℝ`,
satisfying `poissonFunctional ℝ a (p_r * p_s) = δ_{rs}` for `0 < a`. -/
noncomputable def orthonormalCharlierPoly (a : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (a ^ n / (n ! : ℝ))) * charlierPoly ℝ a n

/-- Definitional expansion of `Polynomial.orthonormalCharlierPoly`. -/
theorem orthonormalCharlierPoly_def (a : ℝ) (n : ℕ) :
    orthonormalCharlierPoly a n = C (Real.sqrt (a ^ n / (n ! : ℝ))) * charlierPoly ℝ a n :=
  rfl

/-- Orthonormality of `orthonormalCharlierPoly` under `poissonFunctional ℝ a` for `0 < a`. -/
theorem poissonFunctional_orthonormalCharlierPoly_mul {a : ℝ} (ha : 0 < a) (r s : ℕ) :
    poissonFunctional ℝ a (orthonormalCharlierPoly a r * orthonormalCharlierPoly a s) =
      if r = s then 1 else 0 := by
  rw [orthonormalCharlierPoly_def, orthonormalCharlierPoly_def,
    show C (Real.sqrt (a ^ r / (r ! : ℝ))) * charlierPoly ℝ a r *
        (C (Real.sqrt (a ^ s / (s ! : ℝ))) * charlierPoly ℝ a s) =
      (Real.sqrt (a ^ r / (r ! : ℝ)) * Real.sqrt (a ^ s / (s ! : ℝ))) •
        (charlierPoly ℝ a r * charlierPoly ℝ a s) by
      rw [smul_eq_C_mul, map_mul]; ring,
    map_smul, smul_eq_mul, poissonFunctional_charlierPoly_mul_charlierPoly ℝ ha.ne' r s]
  split_ifs with hrs
  · subst hrs
    rw [Real.mul_self_sqrt (by positivity), inv_pow]
    have har : a ^ r ≠ 0 := pow_ne_zero r ha.ne'
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    field_simp [har, hrf]
  · simp

/-- Base three-term recurrence for `orthonormalCharlierPoly` at `n = 0` (`0 < a`):
`X * p_0(X; a) = -√a * p_1(X; a) + a * p_0(X; a)`. -/
theorem X_mul_orthonormalCharlierPoly_zero {a : ℝ} (ha : 0 < a) :
    X * orthonormalCharlierPoly a 0 =
      -C (Real.sqrt a) * orthonormalCharlierPoly a 1 + C a * orthonormalCharlierPoly a 0 := by
  rw [orthonormalCharlierPoly_def, orthonormalCharlierPoly_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one, map_one,
    one_mul, pow_one, Nat.factorial_one]
  rw [← mul_assoc, neg_mul, ← C_mul, Real.mul_self_sqrt ha.le, X_mul_charlierPoly_zero ℝ ha.ne']

private lemma sqrt_mul_ratio {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a * Real.sqrt (a ^ n / (n ! : ℝ)) =
      Real.sqrt (((n : ℝ) + 1) * a) * Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn1, hnf]
  ring

/-- Three-term recurrence for `orthonormalCharlierPoly` (`0 < a`):
`X * p_{n+1}(X; a) = -√((n+2)a) * p_{n+2}(X; a) + (n + 1 + a) * p_{n+1}(X; a)
  - √((n+1)a) * p_n(X; a)`. -/
theorem X_mul_orthonormalCharlierPoly_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    X * orthonormalCharlierPoly a (n + 1) =
      -C (Real.sqrt (((n : ℝ) + 2) * a)) * orthonormalCharlierPoly a (n + 2) +
        C ((n : ℝ) + 1 + a) * orthonormalCharlierPoly a (n + 1) -
        C (Real.sqrt (((n : ℝ) + 1) * a)) * orthonormalCharlierPoly a n := by
  have hc_succ : a * Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ)) =
      Real.sqrt (((n : ℝ) + 2) * a) * Real.sqrt (a ^ (n + 2) / ((n + 2)! : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      sqrt_mul_ratio ha (n + 1)
  have hc_prev : ((n : ℝ) + 1) * Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ)) =
      Real.sqrt (((n : ℝ) + 1) * a) * Real.sqrt (a ^ n / (n ! : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn1, hnf]
    ring
  rw [orthonormalCharlierPoly_def, orthonormalCharlierPoly_def, orthonormalCharlierPoly_def]
  have hrec := congrArg (C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) * ·)
    (X_mul_charlierPoly_succ ℝ ha.ne' n)
  rw [mul_sub, mul_add] at hrec
  have hL : C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) * (X * charlierPoly ℝ a (n + 1)) =
      X * (C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) * charlierPoly ℝ a (n + 1)) := by ring
  have hR1 : C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) *
        (-C a * charlierPoly ℝ a (n + 2)) =
      -C (Real.sqrt (((n : ℝ) + 2) * a)) *
        (C (Real.sqrt (a ^ (n + 2) / ((n + 2)! : ℝ))) * charlierPoly ℝ a (n + 2)) := by
    rw [show C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) * (-C a * charlierPoly ℝ a (n + 2)) =
        -(C (a * Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) * charlierPoly ℝ a (n + 2)) by
          rw [map_mul]; ring,
      hc_succ, map_mul]
    ring
  have hR3 : C (Real.sqrt (a ^ (n + 1) / ((n + 1)! : ℝ))) *
        (C ((n : ℝ) + 1) * charlierPoly ℝ a n) =
      C (Real.sqrt (((n : ℝ) + 1) * a)) *
        (C (Real.sqrt (a ^ n / (n ! : ℝ))) * charlierPoly ℝ a n) := by
    rw [← mul_assoc, ← map_mul, mul_comm (Real.sqrt _), hc_prev, map_mul, mul_assoc]
  rw [hL, hR1, hR3] at hrec
  linear_combination hrec

/-- **Krasikov's sharp upper bound** on the largest zero of `charlierPoly ℝ a n` for `0 < a` and
`1 ≤ n`:
`charlierLargestZero a n ≤ (n - 1) + a + 2 * √((n - 1) * a)`. -/
theorem charlierLargestZero_le_krasikov_sharp {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    charlierLargestZero a n ≤ (n - 1 : ℝ) + a + 2 * Real.sqrt ((n - 1 : ℝ) * a) := by
  let x := charlierLargestZero a n
  let p : ℕ → ℝ[X] := orthonormalCharlierPoly a
  have hxn : (p n).eval x = 0 := by
    dsimp only [p]
    rw [orthonormalCharlierPoly_def, eval_mul, eval_charlierLargestZero ha hn, mul_zero]
  obtain ⟨k₀, -, hk₀_max⟩ :=
    Finset.univ.exists_max_image (fun k : Fin n ↦ |(p k.val).eval x|) ⟨⟨0, hn⟩, mem_univ _⟩
  let M : ℝ := |(p k₀.val).eval x|
  have hM_pos : 0 < M := by
    have h0 : |(p 0).eval x| = 1 := by simp [p, orthonormalCharlierPoly_def, charlierPoly_zero]
    exact zero_lt_one.trans_le (h0 ▸ hk₀_max ⟨0, hn⟩ (mem_univ _))
  have hrec : (x - ((k₀.val : ℝ) + a)) * (p k₀.val).eval x =
      -(if k₀.val + 1 < n then Real.sqrt (((k₀.val : ℝ) + 1) * a) * (p (k₀.val + 1)).eval x
        else 0) -
      (if 0 < k₀.val then Real.sqrt ((k₀.val : ℝ) * a) * (p (k₀.val - 1)).eval x else 0) := by
    cases hkval : k₀.val with
    | zero =>
      have h0 := congrArg (eval x) (X_mul_orthonormalCharlierPoly_zero ha)
      simp only [eval_mul, eval_X, eval_add, eval_neg, eval_C] at h0
      change x * (p 0).eval x = -Real.sqrt a * (p 1).eval x + a * (p 0).eval x at h0
      simp only [Nat.cast_zero, zero_add, lt_self_iff_false, ↓reduceIte, sub_zero, one_mul]
      split_ifs with hn1
      · linear_combination h0
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        rw [hxn, mul_zero, zero_add] at h0
        linear_combination h0
    | succ m =>
      have hm1 := congrArg (eval x) (X_mul_orthonormalCharlierPoly_succ ha m)
      simp only [eval_mul, eval_X, eval_sub, eval_add, eval_neg, eval_C] at hm1
      change x * (p (m + 1)).eval x =
        -Real.sqrt (((m : ℝ) + 2) * a) * (p (m + 2)).eval x +
          ((m : ℝ) + 1 + a) * (p (m + 1)).eval x -
        Real.sqrt (((m : ℝ) + 1) * a) * (p m).eval x at hm1
      simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      split_ifs with hm2
      · linear_combination hm1
      · have hm2_eq : m + 2 = n := by omega
        rw [hm2_eq, hxn, mul_zero, zero_add] at hm1
        linear_combination hm1
  have h_upper_term :
      |-(if k₀.val + 1 < n then Real.sqrt (((k₀.val : ℝ) + 1) * a) * (p (k₀.val + 1)).eval x
          else 0)| ≤ Real.sqrt ((n - 1 : ℝ) * a) * M := by
    rw [abs_neg]
    split_ifs with hk1
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle_k : ((k₀.val : ℝ) + 1) ≤ (n - 1 : ℝ) := by
        have hnat : ((k₀.val + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one] at hnat
      exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle_k ha.le))
        (hk₀_max ⟨k₀.val + 1, hk1⟩ (mem_univ _)) (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hM_pos.le
  have h_lower_term :
      |if 0 < k₀.val then Real.sqrt ((k₀.val : ℝ) * a) * (p (k₀.val - 1)).eval x else 0| ≤
        Real.sqrt ((n - 1 : ℝ) * a) * M := by
    split_ifs with hk0
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle_k : (k₀.val : ℝ) ≤ (n - 1 : ℝ) := by
        have hnat : (k₀.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_sub hn, Nat.cast_one] at hnat
      exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle_k ha.le))
        (hk₀_max ⟨k₀.val - 1, by omega⟩ (mem_univ _)) (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hM_pos.le
  have habs_rec : |x - ((k₀.val : ℝ) + a)| * M ≤ 2 * Real.sqrt ((n - 1 : ℝ) * a) * M := by
    calc |x - ((k₀.val : ℝ) + a)| * M
        = |(x - ((k₀.val : ℝ) + a)) * (p k₀.val).eval x| := (abs_mul _ _).symm
      _ ≤ _ := by rw [hrec]; exact abs_sub _ _
      _ ≤ Real.sqrt ((n - 1 : ℝ) * a) * M + Real.sqrt ((n - 1 : ℝ) * a) * M :=
          add_le_add h_upper_term h_lower_term
      _ = 2 * Real.sqrt ((n - 1 : ℝ) * a) * M := by ring
  have hdist : |x - ((k₀.val : ℝ) + a)| ≤ 2 * Real.sqrt ((n - 1 : ℝ) * a) :=
    le_of_mul_le_mul_right habs_rec hM_pos
  have hk_le : (k₀.val : ℝ) ≤ (n - 1 : ℝ) := by
    have hnat : (k₀.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_sub hn, Nat.cast_one] at hnat
  linarith [(abs_le.mp hdist).2]

/-- **Krasikov's upper bound** on the largest zero of `charlierPoly ℝ a n` for `0 < a` and
all `n : ℕ`: `charlierLargestZero a n ≤ n + a + 2 * √(n * a)`. -/
theorem charlierLargestZero_le_krasikov {a : ℝ} (ha : 0 < a) (n : ℕ) :
    charlierLargestZero a n ≤ (n : ℝ) + a + 2 * Real.sqrt ((n : ℝ) * a) := by
  cases n with
  | zero =>
    simp only [charlierLargestZero_def, lt_self_iff_false, ↓reduceDIte, Nat.cast_zero, zero_add,
      zero_mul, Real.sqrt_zero, mul_zero, add_zero]
    exact ha.le
  | succ m =>
    have hsharp := charlierLargestZero_le_krasikov_sharp ha (Nat.succ_pos m)
    have hmul : Real.sqrt ((((m + 1 : ℕ) : ℝ) - 1) * a) ≤
        Real.sqrt (((m + 1 : ℕ) : ℝ) * a) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) ha.le)
    linarith

end OrthonormalAndKrasikov

/-! ### Section 6: Non-Integrality and Sharp Bounds for `a = 1` -/

section ParameterOneBounds

/-- For `1 < n`, `charlierPoly ℝ 1 n` has no integer roots. -/
theorem not_isRoot_intCast_charlierPoly_one {n : ℕ} (hn : 1 < n) (z : ℤ) :
    (charlierPoly ℝ 1 n).eval (z : ℝ) ≠ 0 := by
  intro hroot
  have hint_real : (Int.castRingHom ℝ) ((charlierPolyInt n).eval z) = 0 := by
    rw [← eval_map_apply, charlierPolyInt_map ℝ n]
    simpa using hroot
  have hint : (charlierPolyInt n).eval z = 0 := Int.cast_eq_zero.mp hint_real
  have hunit : IsUnit z := by
    have hsub := sub_dvd_eval_sub z 0 (charlierPolyInt n)
    rw [sub_zero, hint, eval_zero_charlierPolyInt, zero_sub] at hsub
    exact isUnit_iff_dvd_one.mpr (dvd_neg.mp hsub)
  rcases Int.isUnit_iff.mp hunit with rfl | rfl
  · rw [eval_one_charlierPolyInt] at hint
    have hlt : (1 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    omega
  · have hpos := eval_neg_one_charlierPolyInt_pos n
    omega

private lemma eval_charlierPoly_one_three (x : ℝ) :
    (charlierPoly ℝ 1 3).eval x = -x ^ 3 + 6 * x ^ 2 - 8 * x + 1 := by
  have h3 := congrArg (eval x) (X_mul_charlierPoly_succ ℝ one_ne_zero 1)
  have h2 := congrArg (eval x) (charlierPoly_two ℝ (1 : ℝ))
  have h1 := congrArg (eval x) (charlierPoly_one ℝ (1 : ℝ))
  simp only [eval_mul, eval_X, eval_sub, eval_add, eval_neg, eval_C, eval_one, eval_pow,
    inv_one, one_mul, mul_one, one_pow, Nat.cast_one] at h1 h2 h3
  norm_num at h3
  linear_combination (norm := ring) h3 - (x - 3) * h2 - 2 * h1

private lemma eval_charlierPoly_one_four (x : ℝ) :
    (charlierPoly ℝ 1 4).eval x = x ^ 4 - 10 * x ^ 3 + 29 * x ^ 2 - 24 * x + 1 := by
  have h4 := congrArg (eval x) (X_mul_charlierPoly_succ ℝ one_ne_zero 2)
  have h2 := congrArg (eval x) (charlierPoly_two ℝ (1 : ℝ))
  simp only [eval_mul, eval_X, eval_sub, eval_add, eval_neg, eval_C, eval_one, eval_pow,
    inv_one, one_mul, mul_one, one_pow, Nat.cast_ofNat] at h2 h4
  norm_num at h4
  have h3 := eval_charlierPoly_one_three x
  linear_combination (norm := ring) h4 - (x - 4) * h3 - 3 * h2

private lemma lt_charlierLargestZero_of_sign_change {n : ℕ} {u v : ℝ} (huv : u ≤ v)
    (hu : (charlierPoly ℝ 1 n).eval u ≠ 0)
    (h0 : (0 : ℝ) ∈ Set.Icc ((charlierPoly ℝ 1 n).eval u) ((charlierPoly ℝ 1 n).eval v) ∨
      (0 : ℝ) ∈ Set.Icc ((charlierPoly ℝ 1 n).eval v) ((charlierPoly ℝ 1 n).eval u)) :
    u < charlierLargestZero 1 n := by
  have hex : ∃ r ∈ Set.Icc u v, (charlierPoly ℝ 1 n).eval r = 0 := by
    rcases h0 with h | h
    · exact intermediate_value_Icc huv (charlierPoly ℝ 1 n).continuous.continuousOn h
    · exact intermediate_value_Icc' huv (charlierPoly ℝ 1 n).continuous.continuousOn h
  obtain ⟨r, hrIcc, hr0⟩ := hex
  have hur : u < r := lt_of_le_of_ne hrIcc.1 fun h ↦ hu (h ▸ hr0)
  have hrmem : r ∈ (charlierPoly ℝ 1 n).roots :=
    (mem_roots (charlierPoly_ne_zero ℝ 1 n)).mpr hr0
  obtain ⟨k, rfl⟩ := (mem_roots_charlierPoly_iff_exists_charlierZero zero_lt_one n).mp hrmem
  exact hur.trans_le (charlierZero_le_charlierLargestZero zero_lt_one k)

/-- Lower bound `2 < charlierLargestZero 1 2`. -/
theorem two_lt_charlierLargestZero_one_two : 2 < charlierLargestZero 1 2 := by
  rw [charlierLargestZero_one_two]
  have hsq : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

/-- Upper bound `charlierLargestZero 1 2 < 3`. -/
theorem charlierLargestZero_one_two_lt_three : charlierLargestZero 1 2 < 3 := by
  rw [charlierLargestZero_one_two]
  have hsq : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

/-- Lower bound `4 < charlierLargestZero 1 3`. -/
theorem four_lt_charlierLargestZero_one_three : 4 < charlierLargestZero 1 3 := by
  have hev4 : (charlierPoly ℝ 1 3).eval 4 = 1 := by rw [eval_charlierPoly_one_three]; norm_num
  have hev5 : (charlierPoly ℝ 1 3).eval 5 = -14 := by rw [eval_charlierPoly_one_three]; norm_num
  exact lt_charlierLargestZero_of_sign_change (by norm_num : (4 : ℝ) ≤ 5)
    (by rw [hev4]; norm_num) (Or.inr ⟨by linarith, by linarith⟩)

/-- Upper bound `charlierLargestZero 1 3 < 5`. -/
theorem charlierLargestZero_one_three_lt_five : charlierLargestZero 1 3 < 5 := by
  by_contra hge
  push Not at hge
  set x := charlierLargestZero 1 3
  have hev : (charlierPoly ℝ 1 3).eval x = 0 := eval_charlierLargestZero zero_lt_one (by decide)
  rw [eval_charlierPoly_one_three] at hev
  have hneg : 0 < (x - 5) ^ 3 + 9 * (x - 5) ^ 2 + 23 * (x - 5) + 14 := by
    have ht : 0 ≤ x - 5 := sub_nonneg.mpr hge
    positivity
  linarith

/-- Lower bound `5 < charlierLargestZero 1 4`. -/
theorem five_lt_charlierLargestZero_one_four : 5 < charlierLargestZero 1 4 := by
  have hev5 : (charlierPoly ℝ 1 4).eval 5 = -19 := by rw [eval_charlierPoly_one_four]; norm_num
  have hev6 : (charlierPoly ℝ 1 4).eval 6 = 37 := by rw [eval_charlierPoly_one_four]; norm_num
  exact lt_charlierLargestZero_of_sign_change (by norm_num : (5 : ℝ) ≤ 6)
    (by rw [hev5]; norm_num) (Or.inl ⟨by linarith, by linarith⟩)

/-- Upper bound `charlierLargestZero 1 4 < 6`. -/
theorem charlierLargestZero_one_four_lt_six : charlierLargestZero 1 4 < 6 := by
  by_contra hge
  push Not at hge
  set x := charlierLargestZero 1 4
  have hev : (charlierPoly ℝ 1 4).eval x = 0 := eval_charlierLargestZero zero_lt_one (by decide)
  rw [eval_charlierPoly_one_four] at hev
  have hpos : 0 < (x - 6) ^ 4 + 14 * (x - 6) ^ 3 + 65 * (x - 6) ^ 2 + 108 * (x - 6) + 37 := by
    have ht : 0 ≤ x - 6 := sub_nonneg.mpr hge
    positivity
  linarith

/-- Strict bound `charlierLargestZero 1 n < 2 * n - 1` for every `2 ≤ n`. -/
theorem charlierLargestZero_one_lt_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    charlierLargestZero 1 n < 2 * (n : ℝ) - 1 := by
  by_cases hn2 : n = 2
  · subst hn2; exact charlierLargestZero_one_two_lt_three.trans_le (by norm_num)
  by_cases hn3 : n = 3
  · subst hn3; exact charlierLargestZero_one_three_lt_five.trans_le (by norm_num)
  by_cases hn4 : n = 4
  · subst hn4; exact charlierLargestZero_one_four_lt_six.trans_le (by norm_num)
  by_cases hn5 : n = 5
  · subst hn5
    have hk := charlierLargestZero_le_krasikov_sharp (a := 1) zero_lt_one (by decide : 1 ≤ 5)
    simp only [Nat.cast_ofNat, mul_one] at hk
    have hsq : Real.sqrt (5 - 1 : ℝ) = 2 := by
      rw [show (5 - 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : charlierLargestZero 1 5 ≤ 9 := by linarith [hk, hsq]
    have hne : charlierLargestZero 1 5 ≠ 9 := by
      intro heq
      have hroot := eval_charlierLargestZero (a := 1) zero_lt_one (by decide : 0 < 5)
      rw [heq] at hroot
      exact not_isRoot_intCast_charlierPoly_one (by decide : 1 < 5) 9 (by simpa using hroot)
    exact (lt_of_le_of_ne h9 hne).trans_le (by norm_num)
  · have hn6 : 6 ≤ n := by omega
    have hk := charlierLargestZero_le_krasikov_sharp (a := 1) zero_lt_one (by omega : 1 ≤ n)
    have hn6r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    have hsq : 4 * ((n - 1 : ℝ) * 1) < (n - 1 : ℝ) ^ 2 := by nlinarith
    have hsqrt : 2 * Real.sqrt ((n - 1 : ℝ) * 1) < n - 1 := by
      have hpos : 0 ≤ (n - 1 : ℝ) := by linarith
      nlinarith [Real.sq_sqrt (show 0 ≤ (n - 1 : ℝ) * 1 by linarith),
        Real.sqrt_nonneg ((n - 1 : ℝ) * 1)]
    linarith

end ParameterOneBounds

/-! ### Section 7: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` and degree-`2` non-vacuity witness: `charlierLargestZero 1 1 = 1`,
`poissonFunctional ℚ 1 (C_2(X; 1)^2) = 2`, and `0 < poissonFunctional ℝ 1 (X^2)`. -/
theorem charlierZeros_witness_one :
    charlierLargestZero 1 1 = 1 ∧
      poissonFunctional ℚ 1 (charlierPoly ℚ 1 2 * charlierPoly ℚ 1 2) = 2 ∧
      0 < poissonFunctional ℝ 1 (X ^ 2) := by
  refine ⟨charlierLargestZero_one zero_lt_one, ?_, poissonFunctional_sq_pos zero_lt_one X_ne_zero⟩
  rw [poissonFunctional_charlierPoly_mul_charlierPoly ℚ one_ne_zero 2 2, ite_eq_left rfl]
  norm_num

/-- Concrete degree-`2` and degree-`3` non-vacuity witness for `a = 1`:
`charlierLargestZero 1 2 = (3 + √5) / 2` is a root of `C_2(X; 1)`, `C_3(X; 1)` has no integer
roots, and `4 < charlierLargestZero 1 3 < 5`. -/
theorem charlierZeros_witness_two :
    charlierLargestZero 1 2 = (3 + Real.sqrt 5) / 2 ∧
      (charlierPoly ℝ 1 2).eval (charlierLargestZero 1 2) = 0 ∧
      (∀ z : ℤ, (charlierPoly ℝ 1 3).eval (z : ℝ) ≠ 0) ∧
      4 < charlierLargestZero 1 3 ∧ charlierLargestZero 1 3 < 5 :=
  ⟨charlierLargestZero_one_two,
    eval_charlierLargestZero zero_lt_one (by decide : 0 < 2),
    not_isRoot_intCast_charlierPoly_one (by decide : 1 < 3),
    four_lt_charlierLargestZero_one_three,
    charlierLargestZero_one_three_lt_five⟩

end Polynomial
