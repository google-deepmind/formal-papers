module

public import PaperLib.Analysis.OrthogonalPolynomials.Meixner
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Meixner Polynomials

This module defines the classical Meixner polynomials `Polynomial.meixner β c n` in `K[X]` over
any field `K` via their pole-free binomial–Pochhammer expansion (Koekoek–Lesky–Swarttouw):
$$M_n(X; \beta, c) = \sum_{k=0}^n \binom{n}{k} (-1)^k (1 - c^{-1})^k (\beta + k)_{n - k}
  (-X)_k,$$
establishes their low-degree expansions, origin normalization `M_n(0; β, c) = (β)_n`, degree
bounds and exact degree / leading coefficient for `c ≠ 1`, base-change functoriality,
terminating and ordinary hypergeometric `₂F₁` representations, the unconditional Pfaff
polynomial representation, the formal power-series generating function and three-term recurrence
(with uniqueness), the reciprocity identity `M_n(X; β, c) = c^{-n} M_n(-β - X; β, c^{-1})`,
and both the exponential and ordinary complex analytic generating functions.

## Main declarations

* `Polynomial.meixner`, `Polynomial.meixner_def`, `Polynomial.meixner_zero`,
  `Polynomial.meixner_one`, `Polynomial.meixner_two`, `Polynomial.eval_meixner`,
  `Polynomial.eval_zero_meixner`.
* `Polynomial.degree_meixner_le`, `Polynomial.natDegree_meixner_le`,
  `Polynomial.coeff_meixner_self`, `Polynomial.degree_meixner`, `Polynomial.natDegree_meixner`,
  `Polynomial.leadingCoeff_meixner`, `Polynomial.meixner_ne_zero`, `Polynomial.map_meixner`.
* `Polynomial.eval_meixner_eq_pfaff`, `Polynomial.eval_meixner_eq_terminatingGeneralized`,
  `Polynomial.eval_meixner_eq_ordinaryHypergeometric`.
* `Polynomial.meixner_add_two`, `Polynomial.meixner_succ_of_one_le`,
  `Polynomial.eval_meixner_add_two`, `Polynomial.eval_meixner_recurrence`,
  `Polynomial.eq_mul_eval_meixner_of_recurrence`, `Polynomial.meixner_reciprocity`.
* `Polynomial.hasSum_meixner_exp_gf`, `Polynomial.hasSum_meixner_ordinary_gf`.
* `Polynomial.meixner_witness_one`, `Polynomial.meixner_witness_two`,
  `Polynomial.meixner_recurrence_witness`: concrete non-vacuity witnesses over `ℚ`.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Pochhammer and Polynomial Helpers -/

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) =
      (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_add_split {R : Type*} [CommSemiring R] (w : R) {k n : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  have h := congrArg (eval w) (ascPochhammer_mul R k (n - k))
  rw [Nat.add_sub_of_le hk, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
  exact h

private lemma natDegree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).leadingCoeff = (-1 : K) ^ k := by
  have hdeg : (-X : K[X]).natDegree ≠ 0 := by
    rw [natDegree_neg, natDegree_X]
    exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer K k).leadingCoeff, one_mul,
    leadingCoeff_neg, leadingCoeff_X, ascPochhammer_natDegree]

private lemma degree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).degree = k := by
  have hne : (ascPochhammer K k).comp (-X) ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k (by norm_num) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_neg_X]

private lemma one_sub_inv_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 1) :
    1 - c⁻¹ ≠ 0 := by
  intro h
  apply hc
  have hinv : c⁻¹ = 1 := (sub_eq_zero.mp h).symm
  rw [← inv_inv c, hinv, inv_one]

/-! ### Section 1: Definition, Low Degrees, Evaluations, and Degree Bounds -/

section Field

variable {K : Type*} [Field K]

/-- The `n`-th Meixner polynomial $M_n(X; \beta, c) \in K[X]$ over a field `K`, defined in
pole-free binomial–Pochhammer form for all parameters `β c : K`. -/
def meixner (β c : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k : K) * (-1 : K) ^ k * (1 - c⁻¹) ^ k *
      (ascPochhammer K (n - k)).eval (β + k)) * (ascPochhammer K k).comp (-X)

/-- Definitional expansion of `Polynomial.meixner`. -/
theorem meixner_def (β c : K) (n : ℕ) :
    meixner β c n =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : K) * (-1 : K) ^ k * (1 - c⁻¹) ^ k *
          (ascPochhammer K (n - k)).eval (β + k)) * (ascPochhammer K k).comp (-X) :=
  (rfl)

/-- The degree-`0` Meixner polynomial is `1`. -/
@[simp, grind =]
theorem meixner_zero (β c : K) : meixner β c 0 = 1 := by
  rw [meixner_def, range_one, sum_singleton]
  simp

/-- The degree-`1` Meixner polynomial is `C β + C (1 - c⁻¹) * X`. -/
theorem meixner_one (β c : K) : meixner β c 1 = C β + C (1 - c⁻¹) * X := by
  rw [meixner_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, add_zero, mul_one, one_mul, ascPochhammer_zero,
    ascPochhammer_one, eval_one, eval_X, one_comp, X_comp, map_mul, map_neg, map_sub, map_one]
  ring

/-- The degree-`2` Meixner polynomial is
`C (β * (β + 1)) + C ((2 * β + 1 + c⁻¹) * (1 - c⁻¹)) * X + C ((1 - c⁻¹) ^ 2) * X ^ 2`. -/
theorem meixner_two (β c : K) :
    meixner β c 2 =
      C (β * (β + 1)) + C ((2 * β + 1 + c⁻¹) * (1 - c⁻¹)) * X + C ((1 - c⁻¹) ^ 2) * X ^ 2 := by
  rw [meixner_def, sum_range_succ, sum_range_succ, sum_range_one]
  have hcomp2 : (ascPochhammer K 2).comp (-X) = (-X) * (-X + 1) := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, mul_comp, add_comp, X_comp,
      Nat.cast_one, one_comp]
  have hev2 : (ascPochhammer K 2).eval β = β * (β + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    ring
  have hch : ((2 : ℕ).choose 1 : K) = 2 := by norm_num
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, Nat.cast_zero, add_zero,
    hcomp2, hev2, hch, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, one_comp, X_comp,
    map_mul, map_add, map_sub, map_neg, map_one, map_ofNat, map_pow]
  ring

/-- Pointwise evaluation formula for `meixner β c n`. -/
theorem eval_meixner (β c x : K) (n : ℕ) :
    (meixner β c n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (1 - c⁻¹) ^ k *
          (ascPochhammer K (n - k)).eval (β + k) * (ascPochhammer K k).eval (-x) := by
  rw [meixner_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

/-- Origin normalization: `(meixner β c n).eval 0 = (ascPochhammer K n).eval β`. -/
@[simp]
theorem eval_zero_meixner (β c : K) (n : ℕ) :
    (meixner β c n).eval 0 = (ascPochhammer K n).eval β := by
  rw [eval_meixner, neg_zero, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [ascPochhammer_ne_zero_eval_zero K hk, mul_zero]
  · simp

/-- The degree of `meixner β c n` is at most `n`. -/
theorem degree_meixner_le (β c : K) (n : ℕ) : (meixner β c n).degree ≤ n := by
  rw [meixner_def]
  refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine (degree_mul_le _ _).trans ?_
  rw [degree_ascPochhammer_comp_neg_X]
  exact (add_le_add degree_C_le le_rfl).trans (by simpa using WithBot.coe_le_coe.mpr hkn)

/-- The `natDegree` of `meixner β c n` is at most `n`. -/
theorem natDegree_meixner_le (β c : K) (n : ℕ) : (meixner β c n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_meixner_le β c n)

/-- The `X ^ n`-coefficient of `meixner β c n` is `(1 - c⁻¹) ^ n`. -/
theorem coeff_meixner_self (β c : K) (n : ℕ) :
    (meixner β c n).coeff n = (1 - c⁻¹) ^ n := by
  rw [meixner_def, finsetSum_coeff, sum_eq_single n]
  · simp only [coeff_C_mul, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      ascPochhammer_zero, eval_one, mul_one]
    have hcoeff : ((ascPochhammer K n).comp (-X)).coeff n = (-1 : K) ^ n := by
      have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) n
      rw [leadingCoeff, natDegree_ascPochhammer_comp_neg_X] at hlc
      exact hlc
    rw [hcoeff]
    have hneg : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (1 - c⁻¹) ^ n * hneg
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_ascPochhammer_comp_neg_X]), mul_zero]
  · simp

/-- For `c ≠ 1`, `meixner β c n` has exact degree `n`. -/
theorem degree_meixner (β : K) {c : K} (hc : c ≠ 1) (n : ℕ) :
    (meixner β c n).degree = n := by
  refine le_antisymm (degree_meixner_le β c n) (le_degree_of_ne_zero ?_)
  rw [coeff_meixner_self]
  exact pow_ne_zero n (one_sub_inv_ne_zero hc)

/-- For `c ≠ 1`, `meixner β c n` has exact `natDegree` equal to `n`. -/
theorem natDegree_meixner (β : K) {c : K} (hc : c ≠ 1) (n : ℕ) :
    (meixner β c n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_meixner β hc n)

/-- For `c ≠ 1`, the leading coefficient of `meixner β c n` is `(1 - c⁻¹) ^ n`. -/
theorem leadingCoeff_meixner (β : K) {c : K} (hc : c ≠ 1) (n : ℕ) :
    (meixner β c n).leadingCoeff = (1 - c⁻¹) ^ n := by
  rw [leadingCoeff, natDegree_meixner β hc n, coeff_meixner_self]

/-- For `c ≠ 1`, `meixner β c n` is nonzero. -/
theorem meixner_ne_zero (β : K) {c : K} (hc : c ≠ 1) (n : ℕ) : meixner β c n ≠ 0 := by
  intro h0
  have h := coeff_meixner_self β c n
  rw [h0, coeff_zero] at h
  exact pow_ne_zero n (one_sub_inv_ne_zero hc) h.symm

/-- Bridge to unit-origin-normalized `Polynomial.meixnerPoly` from
`PaperLib.Analysis.OrthogonalPolynomials.Meixner`:
`meixner β c n = C ((ascPochhammer K n).eval β) * meixnerPoly K β c n` whenever
`β + k ≠ 0` for all `k < n`. -/
theorem meixner_eq_C_ascPochhammer_mul_meixnerPoly (β c : K) (n : ℕ)
    (hβ : ∀ k < n, β + (k : K) ≠ 0) :
    meixner β c n = C ((ascPochhammer K n).eval β) * meixnerPoly K β c n := by
  have hβn : (ascPochhammer K n).eval β ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    exact hβ k hk (by linear_combination h0)
  rw [meixner_def, meixnerPoly_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit := ascPochhammer_eval_add_split (R := K) β hkn
  have hβk : (ascPochhammer K k).eval β ≠ 0 := left_ne_zero_of_mul (hsplit.symm ▸ hβn)
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [← hsplit]
  field_simp [hβk]

end Field

/-- Functoriality of `meixner` under field homomorphisms. -/
@[simp]
theorem map_meixner {K L : Type*} [Field K] [Field L] (f : K →+* L) (β c : K) (n : ℕ) :
    (meixner β c n).map f = meixner (f β) (f c) n := by
  rw [meixner_def, meixner_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
    Polynomial.map_neg, map_X]
  congr 2
  rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_neg, map_one, map_pow, map_sub,
    map_one, map_inv₀, ← eval_map_apply, ascPochhammer_map, map_add, map_natCast]

/-! ### Section 2: Pfaff and Hypergeometric `₂F₁` Representations -/

section Pfaff

variable {K : Type*} [Field K]

/-- Unconditional Pfaff polynomial representation of `meixner β c n` for `c ≠ 0` (requiring no
non-pole condition on `β`):
`M_n(x; β, c) = c⁻¹ ^ n * ∑ k, C(n, k) * (c - 1) ^ k * (β + x)_k * (β + k)_{n - k}`. -/
theorem eval_meixner_eq_pfaff (β : K) {c : K} (hc : c ≠ 0) (x : K) (n : ℕ) :
    (meixner β c n).eval x =
      c⁻¹ ^ n * ∑ k ∈ range (n + 1),
        (n.choose k : K) * (c - 1) ^ k * (ascPochhammer K k).eval (β + x) *
          (ascPochhammer K (n - k)).eval (β + k) := by
  have hpoch_id : ∀ j : ℕ, (ascPochhammer K j).eval (β + x) =
      ∑ k ∈ range (j + 1), (j.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval (-x) * (ascPochhammer K (j - k)).eval (β + k) := by
    intro j
    have h := (TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (R := K) j (-x) β).symm
    rw [sub_neg_eq_add] at h
    exact h.trans (sum_congr rfl fun k _ ↦ by ring)
  have hstep1 :
      ∑ j ∈ range (n + 1),
        (n.choose j : K) * (c - 1) ^ j * (ascPochhammer K j).eval (β + x) *
          (ascPochhammer K (n - j)).eval (β + j) =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
          (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hpoch_id j, mul_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsplit := ascPochhammer_eval_add_split (R := K) (β + (k : K)) (k := j - k) (n := n - k)
      (by omega)
    rw [show n - k - (j - k) = n - j by omega,
      show β + (k : K) + ((j - k : ℕ) : K) = β + (j : K) by
        rw [Nat.cast_sub hkj]; ring] at hsplit
    linear_combination ((n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
      (ascPochhammer K k).eval (-x)) * hsplit
  have hswap :
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
          (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k) =
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
          (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k) := by
    let F : ℕ → ℕ → K := fun k j ↦
      (n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
        (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k)
    simpa only [range_eq_Ico, F] using (sum_Ico_Ico_comm 0 (n + 1) F).symm
  have hstep2 :
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : K) * (j.choose k : K) * (-1 : K) ^ k * (c - 1) ^ j *
          (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k) =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (c - 1) ^ k * c ^ (n - k) *
          (ascPochhammer K (n - k)).eval (β + k) * (ascPochhammer K k).eval (-x) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
    have hbin : ∑ m ∈ range (n - k + 1), ((n - k).choose m : K) * (c - 1) ^ m = c ^ (n - k) := by
      have hp := add_pow (c - 1) (1 : K) (n - k)
      rw [sub_add_cancel] at hp
      rw [hp]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    calc ∑ m ∈ range (n - k + 1),
          (n.choose (k + m) : K) * ((k + m).choose k : K) * (-1 : K) ^ k * (c - 1) ^ (k + m) *
            (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k)
        = (n.choose k : K) * (-1 : K) ^ k * (c - 1) ^ k *
            (ascPochhammer K (n - k)).eval (β + k) * (ascPochhammer K k).eval (-x) *
            ∑ m ∈ range (n - k + 1), ((n - k).choose m : K) * (c - 1) ^ m := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          have hcomb : (n.choose (k + m) : K) * ((k + m).choose k : K) =
              (n.choose k : K) * ((n - k).choose m : K) := by
            have hnat := Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
            rw [Nat.add_sub_cancel_left] at hnat
            simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) hnat
          rw [pow_add]
          linear_combination ((-1 : K) ^ k * (c - 1) ^ k * (c - 1) ^ m *
            (ascPochhammer K k).eval (-x) * (ascPochhammer K (n - k)).eval (β + k)) * hcomb
      _ = _ := by rw [hbin]; ring
  rw [hstep1, hswap, hstep2, mul_sum, eval_meixner]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : c⁻¹ ^ n = c⁻¹ ^ (n - k) * c⁻¹ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have hcpow : c⁻¹ ^ n * ((c - 1) ^ k * c ^ (n - k)) = (1 - c⁻¹) ^ k := by
    calc c⁻¹ ^ n * ((c - 1) ^ k * c ^ (n - k))
        = (c⁻¹ ^ (n - k) * c ^ (n - k)) * (c⁻¹ ^ k * (c - 1) ^ k) := by
          rw [hpow]; ring
      _ = 1 * ((c - 1) * c⁻¹) ^ k := by
          rw [← mul_pow, inv_mul_cancel₀ hc, one_pow, ← mul_pow, mul_comm (c⁻¹)]
      _ = (1 - c⁻¹) ^ k := by
          rw [one_mul, sub_mul, mul_inv_cancel₀ hc, one_mul]
  linear_combination ((n.choose k : K) * (-1 : K) ^ k *
    (ascPochhammer K (n - k)).eval (β + k) * (ascPochhammer K k).eval (-x)) * hcpow.symm

end Pfaff

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Terminating generalized hypergeometric `${}_2F_1$` representation of `meixner β c n` whenever
`β + k ≠ 0` for all `k < n`. -/
theorem eval_meixner_eq_terminatingGeneralized (β c x : K) (n : ℕ)
    (hβ : ∀ k < n, β + (k : K) ≠ 0) :
    (meixner β c n).eval x =
      (ascPochhammer K n).eval β *
        Hypergeometric.terminatingGeneralized n ![-(n : K), -x] ![β] (1 - c⁻¹) := by
  have hβn : (ascPochhammer K n).eval β ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    exact hβ k hk (by linear_combination h0)
  rw [eval_meixner, Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit := ascPochhammer_eval_add_split (R := K) β hkn
  have hck : (ascPochhammer K k).eval β ≠ 0 := left_ne_zero_of_mul (hsplit.symm ▸ hβn)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ascPochhammer_eval_neg_natCast_eq, ← hsplit]
  field_simp [hck, hkf]

/-- Full `ordinaryHypergeometric` (`₂F₁`) representation of `meixner β c n` over any
characteristic-zero topological field `K`, whenever `β + k ≠ 0` for all `k < n`. -/
theorem eval_meixner_eq_ordinaryHypergeometric [TopologicalSpace K] [IsTopologicalRing K]
    (β c x : K) (n : ℕ) (hβ : ∀ k < n, β + (k : K) ≠ 0) :
    (meixner β c n).eval x =
      (ascPochhammer K n).eval β *
        ordinaryHypergeometric (-(n : K)) (-x) β (1 - c⁻¹) := by
  rw [eval_meixner_eq_terminatingGeneralized β c x n hβ,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  congr 1
  rw [Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ordinaryHypergeometricCoefficient]
  ring

end CharZero

/-! ### Section 3: Generating Power Series, Recurrence, Uniqueness, and Reciprocity -/

section GeneratingSeries

open PowerSeries

section

variable {K : Type*} [Field K]

private def mpFactor (u a : K) : PowerSeries K :=
  PowerSeries.mk fun k ↦ (ascPochhammer K k).eval a / (k ! : K) * u ^ k

private lemma coeff_mpFactor (u a : K) (k : ℕ) :
    PowerSeries.coeff k (mpFactor u a) = (ascPochhammer K k).eval a / (k ! : K) * u ^ k :=
  PowerSeries.coeff_mk k _

end

variable {K : Type*} [Field K] [CharZero K]

private lemma mpFactor_deriv_eq (u a : K) :
    (1 - PowerSeries.C u * PowerSeries.X) * (d⁄dX (mpFactor u a)) =
      PowerSeries.C (a * u) * mpFactor u a := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, mul_assoc (PowerSeries.C u),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, ascPochhammer_one, eval_X,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_mpFactor,
      ascPochhammer_zero, eval_one, Nat.factorial_zero, div_one, pow_zero,
      Nat.cast_succ, Nat.factorial_one, pow_one]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_mpFactor,
      coeff_mpFactor, ascPochhammer_succ_eval (m + 1) a, Nat.factorial_succ (m + 1),
      pow_succ u (m + 1)]
    push_cast
    have hm2 : ((m : K) + 1 + 1) ≠ 0 := by
      rw [show (m : K) + 1 + 1 = ((m + 2 : ℕ) : K) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((m + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    field_simp [hm2, hfac_ne]
    ring

private lemma prod_mpFactor_deriv_eq (u v a b : K) :
    let G := mpFactor u a * mpFactor v b
    (1 - PowerSeries.C (u + v) * PowerSeries.X + PowerSeries.C (u * v) * PowerSeries.X ^ 2) *
        (d⁄dX G) =
      (PowerSeries.C (a * u + b * v) -
        PowerSeries.C ((a + b) * (u * v)) * PowerSeries.X) * G := by
  intro G
  have hA := mpFactor_deriv_eq u a
  have hB := mpFactor_deriv_eq v b
  have hprod :
      (1 - PowerSeries.C u * PowerSeries.X) * (1 - PowerSeries.C v * PowerSeries.X) =
        1 - PowerSeries.C (u + v) * PowerSeries.X +
          PowerSeries.C (u * v) * PowerSeries.X ^ 2 := by
    simp only [map_add, map_mul]
    ring
  have hleib : d⁄dX G =
      mpFactor u a * d⁄dX (mpFactor v b) + mpFactor v b * d⁄dX (mpFactor u a) := by
    dsimp [G]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [← hprod, hleib]
  calc (1 - PowerSeries.C u * PowerSeries.X) * (1 - PowerSeries.C v * PowerSeries.X) *
        (mpFactor u a * d⁄dX (mpFactor v b) + mpFactor v b * d⁄dX (mpFactor u a))
      = (1 - PowerSeries.C u * PowerSeries.X) * mpFactor u a *
          ((1 - PowerSeries.C v * PowerSeries.X) * d⁄dX (mpFactor v b)) +
        (1 - PowerSeries.C v * PowerSeries.X) * mpFactor v b *
          ((1 - PowerSeries.C u * PowerSeries.X) * d⁄dX (mpFactor u a)) := by ring
    _ = (1 - PowerSeries.C u * PowerSeries.X) * mpFactor u a *
          (PowerSeries.C (b * v) * mpFactor v b) +
        (1 - PowerSeries.C v * PowerSeries.X) * mpFactor v b *
          (PowerSeries.C (a * u) * mpFactor u a) := by rw [hA, hB]
    _ = ((1 - PowerSeries.C u * PowerSeries.X) * PowerSeries.C (b * v) +
          (1 - PowerSeries.C v * PowerSeries.X) * PowerSeries.C (a * u)) * G := by
        dsimp [G]; ring
    _ = (PowerSeries.C (a * u + b * v) -
          PowerSeries.C ((a + b) * (u * v)) * PowerSeries.X) * G := by
        simp only [map_add, map_mul]
        ring

private lemma coeff_prod_mpFactor_eq_meixner
    (β : K) {c : K} (hc : c ≠ 0) (x : K) (n : ℕ) :
    PowerSeries.coeff n (mpFactor c (β + x) * mpFactor (1 : K) (-x)) =
      c ^ n / (n ! : K) * (meixner β c n).eval x := by
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hstep1 :
      ∑ j ∈ range (n + 1),
        PowerSeries.coeff j (mpFactor c (β + x)) *
          PowerSeries.coeff (n - j) (mpFactor (1 : K) (-x)) =
      (1 : K) / (n ! : K) * ∑ j ∈ range (n + 1),
        (n.choose j : K) * c ^ j * (ascPochhammer K j).eval (β + x) *
          (ascPochhammer K (n - j)).eval (-x) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hnjf : ((n - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hbin : (n.choose j : K) * (j ! : K) * ((n - j)! : K) = (n ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hch_ne : (n.choose j : K) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (hbin.symm ▸ hnf))
    rw [coeff_mpFactor, coeff_mpFactor, one_pow, mul_one, ← hbin]
    field_simp [hnf, hjf, hnjf, hch_ne]
  have hstep2 :
      ∑ j ∈ range (n + 1),
        (n.choose j : K) * c ^ j * (ascPochhammer K j).eval (β + x) *
          (ascPochhammer K (n - j)).eval (-x) =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : K) * (j.choose k : K) * (c - 1) ^ k *
          (ascPochhammer K j).eval (β + x) * (ascPochhammer K (n - j)).eval (-x) := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hbin : c ^ j = ∑ k ∈ range (j + 1), (j.choose k : K) * (c - 1) ^ k := by
      have hp := add_pow (c - 1) (1 : K) j
      rw [sub_add_cancel] at hp
      rw [hp]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hbin, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have hswap :
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : K) * (j.choose k : K) * (c - 1) ^ k *
          (ascPochhammer K j).eval (β + x) * (ascPochhammer K (n - j)).eval (-x) =
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : K) * (j.choose k : K) * (c - 1) ^ k *
          (ascPochhammer K j).eval (β + x) * (ascPochhammer K (n - j)).eval (-x) := by
    let F : ℕ → ℕ → K := fun k j ↦
      (n.choose j : K) * (j.choose k : K) * (c - 1) ^ k *
        (ascPochhammer K j).eval (β + x) * (ascPochhammer K (n - j)).eval (-x)
    simpa only [range_eq_Ico, F] using (sum_Ico_Ico_comm 0 (n + 1) F).symm
  have hstep3 :
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : K) * (j.choose k : K) * (c - 1) ^ k *
          (ascPochhammer K j).eval (β + x) * (ascPochhammer K (n - j)).eval (-x) =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (c - 1) ^ k * (ascPochhammer K k).eval (β + x) *
          (ascPochhammer K (n - k)).eval (β + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
    have hcv := ascPochhammer_eval_add_eq_sum (β + x + (k : K)) (-x) (n - k)
    rw [show β + x + (k : K) + -x = β + (k : K) by ring] at hcv
    calc ∑ m ∈ range (n - k + 1),
          (n.choose (k + m) : K) * ((k + m).choose k : K) * (c - 1) ^ k *
            (ascPochhammer K (k + m)).eval (β + x) * (ascPochhammer K (n - (k + m))).eval (-x)
        = (n.choose k : K) * (c - 1) ^ k * (ascPochhammer K k).eval (β + x) *
            ∑ m ∈ range (n - k + 1),
              ((n - k).choose m : K) * (ascPochhammer K m).eval (β + x + (k : K)) *
                (ascPochhammer K (n - k - m)).eval (-x) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          have hcomb : (n.choose (k + m) : K) * ((k + m).choose k : K) =
              (n.choose k : K) * ((n - k).choose m : K) := by
            have hnat := Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
            rw [Nat.add_sub_cancel_left] at hnat
            simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) hnat
          have hsplit := ascPochhammer_eval_add_split (R := K) (β + x)
            (k := k) (n := k + m) (Nat.le_add_right k m)
          rw [Nat.add_sub_cancel_left] at hsplit
          rw [show n - (k + m) = n - k - m by omega, ← hsplit]
          linear_combination ((c - 1) ^ k * (ascPochhammer K k).eval (β + x) *
            (ascPochhammer K m).eval (β + x + (k : K)) *
            (ascPochhammer K (n - k - m)).eval (-x)) * hcomb
      _ = _ := by rw [← hcv]
  rw [hstep1, hstep2, hswap, hstep3, eval_meixner_eq_pfaff β hc x n]
  have hcn : c ^ n * c⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
  field_simp [hnf]
  linear_combination (∑ k ∈ range (n + 1), (n.choose k : K) * (c - 1) ^ k *
    (ascPochhammer K k).eval (β + x) * (ascPochhammer K (n - k)).eval (β + k)) * hcn.symm

/-- **Three-term recurrence for Meixner polynomials** in `K[X]` for `c ≠ 0`:
`c * M_{n+2}(X; β, c) - ((c - 1) X + (c + 1)(n + 1) + β c) M_{n+1}(X; β, c)
  + (n + 1)(n + β) M_n(X; β, c) = 0`. -/
theorem meixner_add_two (β : K) {c : K} (hc : c ≠ 0) (n : ℕ) :
    C c * meixner β c (n + 2) -
      (C (c - 1) * X + C ((c + 1) * ((n : K) + 1) + β * c)) * meixner β c (n + 1) +
      C (((n : K) + 1) * ((n : K) + β)) * meixner β c n = 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero]
  set G := mpFactor c (β + x) * mpFactor (1 : K) (-x)
  have hG := congrArg (PowerSeries.coeff (n + 1))
    (prod_mpFactor_deriv_eq c (1 : K) (β + x) (-x))
  have hG_lhs :
      PowerSeries.coeff (n + 1)
          ((1 - PowerSeries.C (c + 1) * PowerSeries.X +
            PowerSeries.C (c * 1) * PowerSeries.X ^ 2) * d⁄dX G) =
        ((n : K) + 2) * PowerSeries.coeff (n + 2) G -
          (c + 1) * ((n : K) + 1) * PowerSeries.coeff (n + 1) G +
          c * (n : K) * PowerSeries.coeff n G := by
    rw [mul_one, add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_derivative,
      mul_assoc (PowerSeries.C (c + 1)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative,
      show PowerSeries.C c * PowerSeries.X ^ 2 * d⁄dX G =
        PowerSeries.C c * (PowerSeries.X * (PowerSeries.X * d⁄dX G)) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, PowerSeries.coeff_zero_X_mul, mul_zero]
      ring
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  have hG_rhs :
      PowerSeries.coeff (n + 1)
          ((PowerSeries.C ((β + x) * c + -x * 1) -
            PowerSeries.C ((β + x + -x) * (c * 1)) * PowerSeries.X) * G) =
        ((c - 1) * x + β * c) * PowerSeries.coeff (n + 1) G -
          β * c * PowerSeries.coeff n G := by
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C _),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  rw [hG_lhs, hG_rhs, coeff_prod_mpFactor_eq_meixner β hc x (n + 2),
    coeff_prod_mpFactor_eq_meixner β hc x (n + 1),
    coeff_prod_mpFactor_eq_meixner β hc x n] at hG
  have hfac1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac_n : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_n1 : ((n + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
  have hfac_n2 : ((n + 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  have hcn1 : c ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc
  have hscale := congrArg (fun z : K ↦ ((n + 1)! : K) / c ^ (n + 1) * z) hG
  have h0 : ((n + 1)! : K) / c ^ (n + 1) *
      (((n : K) + 2) * (c ^ (n + 2) / ((n + 2)! : K) * (meixner β c (n + 2)).eval x) -
        (c + 1) * ((n : K) + 1) *
          (c ^ (n + 1) / ((n + 1)! : K) * (meixner β c (n + 1)).eval x) +
        c * (n : K) * (c ^ n / (n ! : K) * (meixner β c n).eval x)) =
      c * (meixner β c (n + 2)).eval x -
        (c + 1) * ((n : K) + 1) * (meixner β c (n + 1)).eval x +
        (n : K) * ((n : K) + 1) * (meixner β c n).eval x := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ c (n + 1), pow_succ c n]
    push_cast
    have hn2 : ((n + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hn2
    have hn2' : ((n : K) + 2) ≠ 0 := by
      intro h
      apply hn2
      linear_combination h
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast hfac1
    field_simp [hc, hfac_n, hfac_n1, hfac_n2, hcn1, hn1, hn2, hn2']
    ring
  have h1 : ((n + 1)! : K) / c ^ (n + 1) *
      (((c - 1) * x + β * c) *
          (c ^ (n + 1) / ((n + 1)! : K) * (meixner β c (n + 1)).eval x) -
        β * c * (c ^ n / (n ! : K) * (meixner β c n).eval x)) =
      ((c - 1) * x + β * c) * (meixner β c (n + 1)).eval x -
        ((n : K) + 1) * (β * (meixner β c n).eval x) := by
    rw [Nat.factorial_succ n, pow_succ c n]
    push_cast
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast hfac1
    field_simp [hc, hfac_n, hfac_n1, hcn1, hn1]
  rw [h0, h1] at hscale
  linear_combination hscale

end GeneratingSeries

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Three-term recurrence for `1 ≤ n` and `c ≠ 0`:
`c * M_{n+1}(X; β, c) - ((c - 1) X + (c + 1) n + β c) M_n(X; β, c)
  + n * (n + β - 1) * M_{n-1}(X; β, c) = 0`. -/
theorem meixner_succ_of_one_le (β : K) {c : K} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    C c * meixner β c (n + 1) -
      (C (c - 1) * X + C ((c + 1) * (n : K) + β * c)) * meixner β c n +
      C ((n : K) * ((n : K) + β - 1)) * meixner β c (n - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := meixner_add_two β hc m
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  convert h using 4
  ring_nf

/-- Pointwise evaluation of the three-term recurrence `meixner_add_two` at `x : K`. -/
theorem eval_meixner_add_two (β : K) {c : K} (hc : c ≠ 0) (x : K) (n : ℕ) :
    c * (meixner β c (n + 2)).eval x -
      ((c - 1) * x + (c + 1) * ((n : K) + 1) + β * c) * (meixner β c (n + 1)).eval x +
      ((n : K) + 1) * ((n : K) + β) * (meixner β c n).eval x = 0 := by
  have h := congrArg (eval x) (meixner_add_two β hc n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
  linear_combination h

/-- Pointwise three-term recurrence for all `n : ℕ` (with the `n = 0` boundary term vanishing). -/
theorem eval_meixner_recurrence (β : K) {c : K} (hc : c ≠ 0) (x : K) (n : ℕ) :
    c * (meixner β c (n + 1)).eval x -
      ((c - 1) * x + (c + 1) * (n : K) + β * c) * (meixner β c n).eval x +
      (if n = 0 then 0 else (n : K) * ((n : K) + β - 1) * (meixner β c (n - 1)).eval x) = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, Nat.zero_add, mul_zero, add_zero, ↓reduceIte, meixner_zero,
      meixner_one, eval_add, eval_mul, eval_C, eval_X, eval_one, mul_one]
    have hci : c * (1 - c⁻¹) = c - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hc]
    linear_combination x * hci
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg (eval x) (meixner_succ_of_one_le β hc (n := m + 1) (by omega))
    simp only [Nat.add_sub_cancel, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
    linear_combination h

/-- Uniqueness for the three-term Meixner recurrence: for `c ≠ 0`, any sequence `a : ℕ → K`
satisfying the Meixner three-term recurrence equals `n ↦ a 0 * (meixner β c n).eval x`. -/
theorem eq_mul_eval_meixner_of_recurrence (β : K) {c : K} (hc : c ≠ 0) (x : K) (a : ℕ → K)
    (hrec : ∀ n : ℕ,
      c * a (n + 1) - ((c - 1) * x + (c + 1) * (n : K) + β * c) * a n +
        (if n = 0 then 0 else (n : K) * ((n : K) + β - 1) * a (n - 1)) = 0)
    (n : ℕ) :
    a n = a 0 * (meixner β c n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [meixner_zero, eval_one, mul_one]
    | succ k =>
      have h1 := hrec k
      have h2 := eval_meixner_recurrence β hc x k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero, ↓reduceIte] at h1 h2 ⊢
        rw [meixner_zero, eval_one, mul_one] at h2
        have hmul : c * a 1 = c * (a 0 * (meixner β c 1).eval x) := by
          linear_combination h1 - a 0 * h2
        exact mul_left_cancel₀ hc hmul
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : c * a (m + 1 + 1) = c * (a 0 * (meixner β c (m + 1 + 1)).eval x) := by
          linear_combination h1 - a 0 * h2
        exact mul_left_cancel₀ hc hmul

/-- **Pfaff reciprocity for Meixner polynomials** (`c ≠ 0`):
`M_n(X; β, c) = c⁻¹ ^ n * M_n(-β - X; β, c⁻¹)` in `K[X]`. -/
theorem meixner_reciprocity (β : K) {c : K} (hc : c ≠ 0) (n : ℕ) :
    meixner β c n = C (c⁻¹ ^ n) * (meixner β c⁻¹ n).comp (-C β - X) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_C, eval_X,
    eval_meixner_eq_pfaff β hc x n, eval_meixner]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [inv_inv, show -(-β - x) = β + x by ring]
  have hneg : (-1 : K) ^ k * (1 - c) ^ k = (c - 1) ^ k := by
    rw [← mul_pow]; congr 1; ring
  linear_combination ((n.choose k : K) * (ascPochhammer K (n - k)).eval (β + k) *
    (ascPochhammer K k).eval (β + x)) * hneg.symm

end CharZero

/-! ### Section 4: Complex Exponential and Ordinary Generating Functions -/

section ComplexGenerating

open scoped Topology NNReal ENNReal

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (ascPochhammer R n).eval a = ∏ k ∈ range n, (a + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma norm_ascPochhammer_le_real_add_one (a : ℂ) (j : ℕ) :
    ‖(ascPochhammer ℂ j).eval a‖ ≤ (ascPochhammer ℝ j).eval (‖a‖ + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hle : ‖a + (j : ℂ)‖ ≤ (‖a‖ + 1) + (j : ℝ) := by
      have h1 := norm_add_le a (j : ℂ)
      rw [Complex.norm_natCast] at h1
      linarith
    exact mul_le_mul ih hle (norm_nonneg _)
      (ascPochhammer_pos j (‖a‖ + 1) (by positivity)).le

private lemma ascPochhammer_div_factorial_eq_choose {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) :
    (ascPochhammer K n).eval a / (n ! : K) = Ring.choose (a + n - 1) n := by
  have h1 : (n ! : K) * Ring.multichoose a n = (ascPochhammer ℕ n).smeval a := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
  have hn : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_eq_iff hn, ← h1, mul_comm]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n‖) := by
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (‖a‖ + 1)
  have hmem : ‖w‖ ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg (norm_nonneg w)]
    exact ENNReal.ofReal_lt_one.mpr hw
  have hreal : Summable
      (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (‖a‖ + 1) / (n ! : ℝ) * ‖w‖ ^ n) := by
    refine (hfps.hasSum hmem).summable.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ascPochhammer_div_factorial_eq_choose]
  refine hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hle := norm_ascPochhammer_le_real_add_one a n
  have hn_pos : (0 : ℝ) ≤ (n ! : ℝ) := by positivity
  gcongr

/-- **Complex exponential generating function for Meixner polynomials**:
for `c ≠ 0`, `‖t‖ < 1`, and `‖c * t‖ < 1`,
`∑' n, (c * t) ^ n / n! * M_n(x; β, c) = (1 - c * t) ^ (-β - x) * (1 - t) ^ x`. -/
theorem hasSum_meixner_exp_gf (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℂ)
    (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (n ! : ℂ) * (meixner β c n).eval x)
      ((1 - c * t) ^ (-β - x) * (1 - t) ^ x) := by
  let f : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval (β + x) / (n ! : ℂ) * (c * t) ^ n
  let g : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval (-x) / (n ! : ℂ) * t ^ n
  have hf_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow (β + x) hct
  have hg_norm : Summable (fun n : ℕ ↦ ‖g n‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow (-x) ht
  have hf_sum : HasSum f ((1 - c * t) ^ (-β - x)) := by
    have h := Complex.hasSum_one_sub_cpow_neg (β + x) hct
    rwa [show -(β + x) = -β - x by ring] at h
  have hg_sum : HasSum g ((1 - t) ^ x) := by
    have h := Complex.hasSum_one_sub_cpow_neg (-x) ht
    rwa [neg_neg] at h
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hcoeff : ∑ k ∈ range (n + 1), f k * g (n - k) =
      PowerSeries.coeff n (mpFactor c (β + x) * mpFactor (1 : ℂ) (-x)) * t ^ n := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_mpFactor, coeff_mpFactor, one_pow, mul_one]
    dsimp only [f, g]
    have hpow : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [mul_pow, hpow]
    ring
  rw [hcoeff, coeff_prod_mpFactor_eq_meixner β hc x n, mul_pow]
  ring

private lemma summable_meixner_div_ascPochhammer_mul_rpow
    (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x : ℂ) (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hsc : s < ‖c‖) :
    Summable (fun n : ℕ ↦ ‖(meixner β c n).eval x / (ascPochhammer ℂ n).eval β‖ * s ^ n) := by
  let r : ℝ := (s + min 1 ‖c‖) / 2
  have hmin : s < min 1 ‖c‖ := lt_min hs1 hsc
  have hsr : s < r := by dsimp [r]; linarith
  have hr_lt : r < min 1 ‖c‖ := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt hs0 hsr
  have hr1 : r < 1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hrc : r < ‖c‖ := lt_of_lt_of_le hr_lt (min_le_right _ _)
  let u : ℂ := (r : ℂ) / c
  have hu : ‖u‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (div_lt_one (norm_pos_iff.mpr hc)).mpr hrc
  have hcu : c * u = (r : ℂ) := by dsimp [u]; exact mul_div_cancel₀ _ hc
  have hcu_norm : ‖c * u‖ < 1 := by
    rw [hcu, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hsum_exp := hasSum_meixner_exp_gf β hc x u hu hcu_norm
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖(c * u) ^ n / (n ! : ℂ) * (meixner β c n).eval x‖)
      Filter.atTop (𝓝 0) := by
    simpa using hsum_exp.summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let B : ℝ := 1 + ∑ k ∈ range N, ‖(c * u) ^ k / (k ! : ℂ) * (meixner β c k).eval x‖
  have hB_pos : 0 < B := by positivity
  have hB : ∀ n : ℕ, r ^ n / (n ! : ℝ) * ‖(meixner β c n).eval x‖ ≤ B := by
    intro n
    have hnorm_eq : r ^ n / (n ! : ℝ) * ‖(meixner β c n).eval x‖ =
        ‖(c * u) ^ n / (n ! : ℂ) * (meixner β c n).eval x‖ := by
      rw [hcu, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_natCast]
    rw [hnorm_eq]
    have hsum_nn :
        0 ≤ ∑ k ∈ range N, ‖(c * u) ^ k / (k ! : ℂ) * (meixner β c k).eval x‖ :=
      sum_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hn : n < N
    · have hle : ‖(c * u) ^ n / (n ! : ℂ) * (meixner β c n).eval x‖ ≤
          ∑ k ∈ range N, ‖(c * u) ^ k / (k ! : ℂ) * (meixner β c k).eval x‖ :=
        single_le_sum (f := fun k ↦ ‖(c * u) ^ k / (k ! : ℂ) * (meixner β c k).eval x‖)
          (fun _ _ ↦ norm_nonneg _) (mem_range.mpr hn)
      dsimp [B]
      linarith
    · have hlt : ‖(c * u) ^ n / (n ! : ℂ) * (meixner β c n).eval x‖ < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n (Nat.le_of_not_lt hn)
      dsimp [B]
      linarith
  let M : ℕ := ⌈‖β‖⌉₊ + 1
  let P₀ : ℝ := ∏ k ∈ range M, (‖β + (k : ℂ)‖ / ((k + 1 : ℕ) : ℝ))
  have hP₀_pos : 0 < P₀ := by
    refine prod_pos fun k _ ↦ div_pos (norm_pos_iff.mpr (hβ k)) (by positivity)
  have hpoch_lb : ∀ m : ℕ,
      P₀ * ((M + m : ℝ) ^ M)⁻¹ ≤
        ‖(ascPochhammer ℂ (M + m)).eval β / ((M + m)! : ℂ)‖ := by
    intro m
    have hprod_eq : ∀ n : ℕ,
        ‖(ascPochhammer ℂ n).eval β / (n ! : ℂ)‖ =
          ∏ k ∈ range n, (‖β + (k : ℂ)‖ / ((k + 1 : ℕ) : ℝ)) := by
      intro n
      rw [norm_div, ascPochhammer_eval_eq_prod, norm_prod, ← prod_range_add_one_eq_factorial n,
        Complex.norm_natCast, Nat.cast_prod, prod_div_distrib]
    rw [hprod_eq (M + m), prod_range_add]
    have htail :
        ((M + m : ℝ) ^ M)⁻¹ ≤
          ∏ j ∈ range m, (‖β + ((M + j : ℕ) : ℂ)‖ / ((M + j + 1 : ℕ) : ℝ)) := by
      have hterm_ge : ∀ j ∈ range m,
          ((j + 1 : ℕ) : ℝ) / ((M + j + 1 : ℕ) : ℝ) ≤
            ‖β + ((M + j : ℕ) : ℂ)‖ / ((M + j + 1 : ℕ) : ℝ) := by
        intro j _
        have hM_ge : ‖β‖ ≤ (M - 1 : ℕ) := by
          simpa [M] using Nat.le_ceil ‖β‖
        have htri : (M + j : ℝ) - ‖β‖ ≤ ‖β + ((M + j : ℕ) : ℂ)‖ := by
          have h1 := norm_sub_norm_le ((M + j : ℕ) : ℂ) (-β)
          rw [sub_neg_eq_add, add_comm _ β, norm_neg, Complex.norm_natCast, Nat.cast_add] at h1
          exact h1
        have hle_num : ((j + 1 : ℕ) : ℝ) ≤ ‖β + ((M + j : ℕ) : ℂ)‖ := by
          have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hM1] at hM_ge
          push_cast at htri ⊢
          linarith
        exact div_le_div_of_nonneg_right hle_num (by positivity)
      have hprod_ge :
          ∏ j ∈ range m, (((j + 1 : ℕ) : ℝ) / ((M + j + 1 : ℕ) : ℝ)) ≤
            ∏ j ∈ range m, (‖β + ((M + j : ℕ) : ℂ)‖ / ((M + j + 1 : ℕ) : ℝ)) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_ge
      have hfac_prod :
          (M ! : ℝ) * ∏ j ∈ range m, ((M + j + 1 : ℕ) : ℝ) = ((M + m)! : ℝ) := by
        have hnat := prod_range_add_one_eq_factorial (M + m)
        rw [prod_range_add, prod_range_add_one_eq_factorial] at hnat
        exact_mod_cast hnat
      have hchoose_eq :
          ∏ j ∈ range m, (((j + 1 : ℕ) : ℝ) / ((M + j + 1 : ℕ) : ℝ)) =
            (((M + m).choose M : ℕ) : ℝ)⁻¹ := by
        rw [prod_div_distrib, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
        have hbin : ((M + m).choose M : ℝ) * (M ! : ℝ) * (m ! : ℝ) = ((M + m)! : ℝ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial (n := M + m) (k := M)
            (Nat.le_add_right M m)
          rw [Nat.add_sub_cancel_left] at hnat
          exact_mod_cast hnat
        have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hM_ne : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
        have hch_pos : 0 < (M + m).choose M := Nat.choose_pos (Nat.le_add_right M m)
        have hch_ne : ((M + m).choose M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
        have hprod_den : ∏ j ∈ range m, ((M + j + 1 : ℕ) : ℝ) =
            ((M + m).choose M : ℝ) * (m ! : ℝ) :=
          mul_left_cancel₀ hM_ne (by linear_combination hfac_prod - hbin)
        rw [hprod_den]
        field_simp [hm_ne, hch_ne]
      have hchoose_le : (((M + m).choose M : ℕ) : ℝ) ≤ (M + m : ℝ) ^ M := by
        have hnat : (M + m).choose M ≤ (M + m) ^ M := by
          have h1 := Nat.descFactorial_le_pow (M + m) M
          rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
          exact le_trans (Nat.le_mul_of_pos_left _ M.factorial_pos) h1
        exact_mod_cast hnat
      have hinv_le : ((M + m : ℝ) ^ M)⁻¹ ≤ (((M + m).choose M : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_right M m)) hchoose_le
      exact hinv_le.trans (hchoose_eq ▸ hprod_ge)
    exact mul_le_mul_of_nonneg_left htail hP₀_pos.le
  have hmaj : Summable
      (fun m : ℕ ↦ (B * P₀⁻¹) * ((M + m : ℝ) ^ M * (s / r) ^ (M + m))) := by
    have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ M * (s / r) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one M (by
        rw [Real.norm_of_nonneg (div_nonneg hs0 hr0.le)]
        exact (div_lt_one hr0).mpr hsr)
    have hshift : Summable (fun m : ℕ ↦ (M + m : ℝ) ^ M * (s / r) ^ (M + m)) := by
      have h := (summable_nat_add_iff M).mpr hgeom
      refine h.congr fun m ↦ ?_
      rw [Nat.cast_add, add_comm (m : ℝ) (M : ℝ), add_comm m M]
    exact hshift.mul_left (B * P₀⁻¹)
  rw [← summable_nat_add_iff M]
  refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hMm_eq : ‖(meixner β c (m + M)).eval x / (ascPochhammer ℂ (m + M)).eval β‖ *
      s ^ (m + M) =
      (r ^ (M + m) / ((M + m)! : ℝ) * ‖(meixner β c (M + m)).eval x‖) *
        ‖((M + m)! : ℂ) / (ascPochhammer ℂ (M + m)).eval β‖ * (s / r) ^ (M + m) := by
    have hsr_eq : r ^ (M + m) * (s / r) ^ (M + m) = s ^ (M + m) := by
      rw [← mul_pow, mul_div_cancel₀ _ hr0.ne']
    rw [add_comm m M, norm_div, norm_div, Complex.norm_natCast]
    have hfac_ne : ((M + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M + m).factorial_ne_zero
    have hpoch_ne : ‖(ascPochhammer ℂ (M + m)).eval β‖ ≠ 0 := by
      rw [norm_ne_zero_iff, Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      exact hβ k (by linear_combination hk)
    field_simp [hfac_ne, hpoch_ne]
    linear_combination ‖(meixner β c (M + m)).eval x‖ * hsr_eq.symm
  have hpoch_ub : ‖((M + m)! : ℂ) / (ascPochhammer ℂ (M + m)).eval β‖ ≤
      P₀⁻¹ * (M + m : ℝ) ^ M := by
    have hpos_lhs : 0 < P₀ * ((M + m : ℝ) ^ M)⁻¹ := by positivity
    have hinv := inv_anti₀ hpos_lhs (hpoch_lb m)
    rw [← norm_inv, inv_div] at hinv
    refine hinv.trans_eq ?_
    rw [mul_inv, inv_inv, mul_comm]
  rw [hMm_eq]
  calc (r ^ (M + m) / ((M + m)! : ℝ) * ‖(meixner β c (M + m)).eval x‖) *
        ‖((M + m)! : ℂ) / (ascPochhammer ℂ (M + m)).eval β‖ * (s / r) ^ (M + m)
      ≤ B * (P₀⁻¹ * (M + m : ℝ) ^ M) * (s / r) ^ (M + m) := by
        have h1 := hB (M + m)
        have hs_nn : 0 ≤ (s / r) ^ (M + m) := by positivity
        gcongr
    _ = (B * P₀⁻¹) * ((M + m : ℝ) ^ M * (s / r) ^ (M + m)) := by ring

private lemma starConvex_meixner_gf_domain {c : ℂ} (hc : c ≠ 0) :
    StarConvex ℝ (0 : ℂ)
      {w : ℂ | ‖w‖ < 1 ∧ ‖w / c‖ < 1 ∧ ‖w * (1 - c) / (c * (1 - w))‖ < 1} := by
  intro w ⟨hw1, hwc, hwm⟩ a b ha hb hab
  simp only [smul_zero, zero_add, Complex.real_smul, Set.mem_ofPred_eq]
  have hb1 : b ≤ 1 := by linarith
  by_cases hb0 : b = 0
  · subst hb0
    simp
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hbw1 : ‖(b : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) hb1) hw1
  refine ⟨hbw1, ?_, ?_⟩
  · rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb1) hwc
  · have hw1_ne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hw1
      exact lt_irrefl 1 hw1
    have hbw1_ne : 1 - (b : ℂ) * w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hbw1
      exact lt_irrefl 1 hbw1
    have hmob_le : ‖(b : ℂ) * w / (1 - (b : ℂ) * w)‖ ≤ ‖w / (1 - w)‖ := by
      by_cases hw0 : w = 0
      · simp [hw0]
      have hbinv_ne : ((b⁻¹ : ℝ) : ℂ) - w ≠ 0 := by
        intro h
        have hbw_eq : (b : ℂ) * w = 1 := by
          have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
          calc (b : ℂ) * w = (b : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
                rw [sub_eq_zero.mp h]
            _ = 1 := by
                rw [Complex.ofReal_inv, mul_inv_cancel₀ hb_ne]
        rw [hbw_eq, norm_one] at hbw1
        exact lt_irrefl 1 hbw1
      have hrew : (b : ℂ) * w / (1 - (b : ℂ) * w) = w / (((b⁻¹ : ℝ) : ℂ) - w) := by
        have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        rw [div_eq_div_iff hbw1_ne hbinv_ne, Complex.ofReal_inv]
        field_simp [hb_ne]
      rw [hrew, norm_div, norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg w) (norm_pos_iff.mpr hw1_ne) ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have hre : w.re < 1 := lt_of_le_of_lt (Complex.re_le_norm w) hw1
      have hbinv : 1 ≤ b⁻¹ := by
        calc (1 : ℝ) = b⁻¹ * b := (inv_mul_cancel₀ hb_pos.ne').symm
          _ ≤ b⁻¹ * 1 := mul_le_mul_of_nonneg_left hb1 (inv_nonneg.mpr hb)
          _ = b⁻¹ := mul_one _
      have hprod : 0 ≤ (b⁻¹ - 1) * (b⁻¹ + 1 - 2 * w.re) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hsplit : ∀ {z : ℂ}, 1 - z ≠ 0 →
        z * (1 - c) / (c * (1 - z)) = (z / (1 - z)) * ((1 - c) / c) := by
      intro z hz
      field_simp [hc, hz]
    rw [hsplit hbw1_ne, norm_mul]
    rw [hsplit hw1_ne, norm_mul] at hwm
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmob_le (norm_nonneg _)) hwm

private lemma hasSum_meixner_ordinary_gf_small (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℂ)
    (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    (ht : ‖t‖ < min (1 / 2 : ℝ) (1 / (2 * (‖(1 - c) / c‖ + 1)))) :
    (∑' n : ℕ, (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) := by
  let a : ℂ := (1 - c) / c
  have ht_half : ‖t‖ < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht1 : ‖t‖ < 1 := lt_trans ht_half (by norm_num)
  have h1t_lb : 1 / 2 ≤ 1 - ‖t‖ := by linarith
  have h1t_norm : 1 - ‖t‖ ≤ ‖1 - t‖ := by simpa using norm_sub_norm_le (1 : ℂ) t
  have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at ht1
    exact lt_irrefl 1 ht1
  have hat_lt : ‖a‖ * ‖t‖ < 1 / 2 := by
    have hlt := lt_of_lt_of_le ht (min_le_right _ _)
    calc ‖a‖ * ‖t‖ ≤ ‖a‖ * (1 / (2 * (‖a‖ + 1))) :=
          mul_le_mul_of_nonneg_left hlt.le (norm_nonneg a)
      _ < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hat_div_real : ‖a‖ * ‖t‖ / (1 - ‖t‖) < 1 :=
    (div_lt_one (by linarith)).mpr (lt_of_lt_of_le hat_lt h1t_lb)
  have hat_div_complex : ‖t * (1 - c) / (c * (1 - t))‖ < 1 := by
    have hrew : t * (1 - c) / (c * (1 - t)) = a * t / (1 - t) := by
      dsimp [a]
      field_simp [hc, h1t_ne]
    rw [hrew, norm_div, norm_mul]
    calc ‖a‖ * ‖t‖ / ‖1 - t‖ ≤ ‖a‖ * ‖t‖ / (1 - ‖t‖) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg a) (norm_nonneg t))
            (by linarith) h1t_norm
      _ < 1 := hat_div_real
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((p.1 + p.2).choose p.1 : ℂ) *
      ((ascPochhammer ℂ p.1).eval (-x) / (ascPochhammer ℂ p.1).eval β) *
      a ^ p.1 * t ^ (p.1 + p.2)
  have hcoeff_eq : ∀ k : ℕ, ordinaryHypergeometricCoefficient 1 (-x) β k =
      (ascPochhammer ℂ k).eval (-x) / (ascPochhammer ℂ k).eval β := by
    intro k
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hk_ne]
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    have hbin_real : ∀ k : ℕ, HasSum (fun m : ℕ ↦ (((k + m).choose k : ℕ) : ℝ) * ‖t‖ ^ m)
        (1 / (1 - ‖t‖) ^ (k + 1)) := by
      intro k
      have hcplx := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum
        (y := (‖t‖ : ℂ))
        (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg t)]
          exact ENNReal.ofReal_lt_one.mpr ht1)
      have hre := Complex.reCLM.hasSum hcplx
      rw [zero_add, Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re] at hre
      refine hre.congr_fun fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.reCLM_apply,
        ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hinner : ∀ k : ℕ, Summable (fun m : ℕ ↦ ‖F (k, m)‖) := by
      intro k
      refine ((hbin_real k).summable.mul_left
        ‖ordinaryHypergeometricCoefficient 1 (-x) β k * (a * t) ^ k‖).congr fun m ↦ ?_
      dsimp only [F]
      rw [← hcoeff_eq k, pow_add, mul_pow]
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      ring
    refine ⟨hinner, ?_⟩
    have houter : Summable (fun k : ℕ ↦ ‖ordinaryHypergeometricCoefficient 1 (-x) β k‖ *
        (‖a‖ * ‖t‖ / (1 - ‖t‖)) ^ k) := by
      have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (1 : ℂ) (-x) β
      have hmem : ((‖a‖ * ‖t‖ / (1 - ‖t‖) : ℝ) : ℂ) ∈
          Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ (1 : ℂ) (-x) β).radius :=
        Metric.eball_subset_eball hrad (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg t)) (by linarith))]
          exact ENNReal.ofReal_lt_one.mpr hat_div_real)
      refine ((ordinaryHypergeometricSeries ℂ (1 : ℂ) (-x) β).summable_norm_apply hmem).congr
        fun k ↦ ?_
      rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg t)) (by linarith))]
    refine (houter.mul_left (1 - ‖t‖)⁻¹).congr fun k ↦ ?_
    have hsum_k : (∑' m : ℕ, ‖F (k, m)‖) =
        ‖ordinaryHypergeometricCoefficient 1 (-x) β k * (a * t) ^ k‖ *
          (1 / (1 - ‖t‖) ^ (k + 1)) := by
      rw [← ((hbin_real k).mul_left
        ‖ordinaryHypergeometricCoefficient 1 (-x) β k * (a * t) ^ k‖).tsum_eq]
      refine tsum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hcoeff_eq k, pow_add, mul_pow]
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      ring
    rw [hsum_k, norm_mul _ ((a * t) ^ k), norm_pow, norm_mul a t, pow_succ, one_div, mul_inv,
      div_pow]
    ring
  have hF_sum : Summable F := hF_norm_sum.of_norm
  have hF_col : ∀ k : ℕ, Summable (fun m : ℕ ↦ F (k, m)) := fun k ↦
    hF_sum.comp_injective (Prod.mk_right_injective k)
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.val, s.1 - s.2.val)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
        have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
        refine Sigma.ext hn ?_
        exact (Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl
      right_inv := fun ⟨k, m⟩ ↦ by simp }
  have hsum_sig : HasSum (fun s : Σ n : ℕ, Fin (n + 1) ↦ F (e s)) (∑' p : ℕ × ℕ, F p) :=
    (Equiv.hasSum_iff e).mpr hF_sum.hasSum
  have hlhs_eq : (∑' p : ℕ × ℕ, F p) =
      ∑' n : ℕ, (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n := by
    rw [← hsum_sig.tsum_eq, hsum_sig.summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (k, n - k)) n.succ, eval_meixner, sum_div, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp only [F]
    rw [Nat.add_sub_of_le hkn]
    have hsplit := ascPochhammer_eval_add_split (R := ℂ) β hkn
    have hβn : (ascPochhammer ℂ n).eval β ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hβ j (by linear_combination hj)
    have hβk : (ascPochhammer ℂ k).eval β ≠ 0 := left_ne_zero_of_mul (hsplit.symm ▸ hβn)
    have hβnk : (ascPochhammer ℂ (n - k)).eval (β + (k : ℂ)) ≠ 0 :=
      right_ne_zero_of_mul (hsplit.symm ▸ hβn)
    have ha_eq : (-1 : ℂ) ^ k * (1 - c⁻¹) ^ k = a ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp only [a]
      field_simp [hc]
      ring
    rw [← hsplit, ← ha_eq]
    field_simp [hβk, hβnk]
  have hrhs_eq : (∑' p : ℕ × ℕ, F p) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) := by
    rw [hF_sum.tsum_prod' hF_col,
      ← (hasSum_ordinaryHypergeometric 1 (-x) β hat_div_complex).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hbin := ((Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum (y := t)
      (by simpa [Metric.mem_eball, edist_dist, dist_zero_right] using
        ENNReal.ofReal_lt_one.mpr ht1)).mul_left
      (ordinaryHypergeometricCoefficient 1 (-x) β k * (a * t) ^ k)
    rw [zero_add] at hbin
    have hsum_m : (∑' m : ℕ, F (k, m)) =
        ordinaryHypergeometricCoefficient 1 (-x) β k * (a * t) ^ k * (1 / (1 - t) ^ (k + 1)) := by
      rw [← hbin.tsum_eq]
      refine tsum_congr fun m ↦ ?_
      dsimp only [F]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← hcoeff_eq k, pow_add,
        mul_pow]
      ring
    have harg_eq : t * (1 - c) / (c * (1 - t)) = a * t / (1 - t) := by
      dsimp [a]
      field_simp [hc, h1t_ne]
    rw [hsum_m, harg_eq, pow_succ, div_pow, one_div, mul_inv]
    ring
  exact hlhs_eq.symm.trans hrhs_eq

/-- **Complex ordinary generating function for Meixner polynomials**:
for `c ≠ 0`, `β + k ≠ 0` (`∀ k : ℕ`), `‖t‖ < 1`, `‖t / c‖ < 1`, and
`‖t * (1 - c) / (c * (1 - t))‖ < 1`,
`∑' n, M_n(x; β, c) / (β)_n * t ^ n = (1 - t)⁻¹ * ₂F₁(1, -x; β; t (1 - c) / (c (1 - t)))`. -/
theorem hasSum_meixner_ordinary_gf (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℂ)
    (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    (ht : ‖t‖ < 1) (htc : ‖t / c‖ < 1) (htw : ‖t * (1 - c) / (c * (1 - t))‖ < 1) :
    HasSum (fun n : ℕ ↦ (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) := by
  have ht_lt_c : ‖t‖ < ‖c‖ := by
    rw [norm_div] at htc
    exact (div_lt_one (norm_pos_iff.mpr hc)).mp htc
  have h_summable :
      Summable (fun n : ℕ ↦ (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n) :=
    ((summable_meixner_div_ascPochhammer_mul_rpow β hc x hβ (norm_nonneg t) ht
      ht_lt_c).congr fun n ↦ by rw [← norm_pow, ← norm_mul]).of_norm
  let U : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ ‖w / c‖ < 1 ∧ ‖w * (1 - c) / (c * (1 - w))‖ < 1}
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ ↦ (meixner β c n).eval x / (ascPochhammer ℂ n).eval β)
  let f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * w ^ n
  let g : ℂ → ℂ := fun w ↦
    (1 - w)⁻¹ * ordinaryHypergeometric 1 (-x) β (w * (1 - c) / (c * (1 - w)))
  have hp_sum : p.sum = f := by
    ext w
    simp only [FormalMultilinearSeries.sum, p, f, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have hf_ana : AnalyticOnNhd ℂ f U := by
    rw [← hp_sum]
    intro w ⟨hw1, hwc, _⟩
    have hwc' : ‖w‖ < ‖c‖ := by
      rw [norm_div] at hwc
      exact (div_lt_one (norm_pos_iff.mpr hc)).mp hwc
    have hw_min : ‖w‖ < min 1 ‖c‖ := lt_min hw1 hwc'
    let r : ℝ≥0 := ⟨(‖w‖ + min 1 ‖c‖) / 2, by positivity⟩
    have hr_val : (r : ℝ) = (‖w‖ + min 1 ‖c‖) / 2 := rfl
    have hr_lt : (r : ℝ) < min 1 ‖c‖ := by rw [hr_val]; linarith
    have hw_lt_r : ‖w‖ < (r : ℝ) := by rw [hr_val]; linarith
    have hsum_r : Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) := by
      refine (summable_meixner_div_ascPochhammer_mul_rpow β hc x hβ r.val_nonneg
        (lt_of_lt_of_le hr_lt (min_le_left _ _))
        (lt_of_lt_of_le hr_lt (min_le_right _ _))).congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      rfl
    have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm hsum_r
    have hrad_pos : 0 < p.radius :=
      lt_of_lt_of_le
        (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (lt_of_le_of_lt (norm_nonneg w) hw_lt_r))) hrad
    have hw_ball : w ∈ Metric.eball (0 : ℂ) p.radius := by
      refine Metric.eball_subset_eball hrad ?_
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg w)).mpr hw_lt_r
    exact (p.hasFPowerSeriesOnBall hrad_pos).analyticOnNhd w hw_ball
  have hg_ana : AnalyticOnNhd ℂ g U := by
    intro w ⟨hw1, _, hwm⟩
    have hw1_ne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hw1
      exact lt_irrefl 1 hw1
    have h1w : AnalyticAt ℂ (fun u : ℂ ↦ (1 - u)⁻¹) w :=
      (analyticAt_const.sub analyticAt_id).inv hw1_ne
    have harg : AnalyticAt ℂ (fun u : ℂ ↦ u * (1 - c) / (c * (1 - u))) w :=
      (analyticAt_id.mul analyticAt_const).div
        (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) (mul_ne_zero hc hw1_ne)
    have h2F1 : AnalyticAt ℂ (ordinaryHypergeometric 1 (-x) β)
        (w * (1 - c) / (c * (1 - w))) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ 1 (-x) β _
        (by simpa [Metric.mem_ball, dist_zero_right] using hwm)
    have hcomp : AnalyticAt ℂ
        (fun u : ℂ ↦ ordinaryHypergeometric 1 (-x) β (u * (1 - c) / (c * (1 - u)))) w :=
      AnalyticAt.comp (f := fun u : ℂ ↦ u * (1 - c) / (c * (1 - u))) h2F1 harg
    exact h1w.mul hcomp
  have h0 : (0 : ℂ) ∈ U := by
    dsimp [U]
    norm_num
  have hU_pre : IsPreconnected U :=
    ((starConvex_meixner_gf_domain hc).isPathConnected h0).isConnected.isPreconnected
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * (‖(1 - c) / c‖ + 1)))
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hasSum_meixner_ordinary_gf_small β hc x w hβ hw
  have hfg : f t = g t :=
    hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_pre h0 hev ⟨ht, htc, htw⟩
  have hsum_val :
      (∑' n : ℕ, (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n) =
        (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) := hfg
  rw [← hsum_val]
  exact h_summable.hasSum

end ComplexGenerating

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` non-vacuity witness at `β = 2`, `c = 3` over `ℚ`, verifying the explicit
expansion, exact degree `1`, and `₂F₁` evaluation at `x = 3`. -/
theorem meixner_witness_one :
    meixner (2 : ℚ) 3 1 = C 2 + C (2 / 3) * X ∧
      (meixner (2 : ℚ) 3 1).natDegree = 1 ∧
      (meixner (2 : ℚ) 3 1).eval 3 =
        (ascPochhammer ℚ 1).eval 2 * ordinaryHypergeometric (-1 : ℚ) (-3) 2 (1 - (3 : ℚ)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meixner_one]
    norm_num
  · exact natDegree_meixner 2 (by norm_num) 1
  · exact eval_meixner_eq_ordinaryHypergeometric 2 3 3 1 (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      norm_num)

/-- Concrete degree-`2` non-vacuity witness at `β = 2`, `c = 3` over `ℚ`, verifying the explicit
expansion, exact degree `2`, and evaluation `(meixner 2 3 2).eval 3 = 62 / 3`. -/
theorem meixner_witness_two :
    meixner (2 : ℚ) 3 2 = C 6 + C (32 / 9) * X + C (4 / 9) * X ^ 2 ∧
      (meixner (2 : ℚ) 3 2).natDegree = 2 ∧
      (meixner (2 : ℚ) 3 2).eval 3 = 62 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meixner_two]
    norm_num
  · exact natDegree_meixner 2 (by norm_num) 2
  · rw [meixner_two]
    norm_num

/-- Concrete three-term recurrence witness at `β = 2`, `c = 3`, `x = 3`, `n = 0` over `ℚ`. -/
theorem meixner_recurrence_witness :
    (meixner (2 : ℚ) 3 0).eval 3 = 1 ∧
      (meixner (2 : ℚ) 3 1).eval 3 = 4 ∧
      (meixner (2 : ℚ) 3 2).eval 3 = 62 / 3 ∧
      (3 : ℚ) * (meixner 2 3 2).eval 3 -
        ((3 - 1) * 3 + (3 + 1) * ((0 : ℚ) + 1) + 2 * 3) * (meixner 2 3 1).eval 3 +
        ((0 : ℚ) + 1) * ((0 : ℚ) + 2) * (meixner 2 3 0).eval 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [meixner_zero, eval_one]
  · rw [meixner_one]
    norm_num
  · rw [meixner_two]
    norm_num
  · exact eval_meixner_add_two (2 : ℚ) (by norm_num) 3 0

end Polynomial

end
