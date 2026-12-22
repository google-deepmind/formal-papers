module

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Three-Term Polynomial Recurrence Sequences and Conjectures of Tran, Shapiro, and Ndikubwayo

This module develops the algebraic and analytic theory of three-term linear recurrence sequences
over commutative rings and $\mathbb{C}$, establishes both formal and convergent generating-function
identities, and formulates the canonical open-conjecture predicates of Tran (2014), Shapiro, and
Ndikubwayo (2019) together with unconditional base-case results under standard Lean axioms:

1. **Three-term recurrence sequences (`Polynomial.threeTermRecSeq`)**:
   the sequence `P : ℕ → R` determined by `P 0 = 1` and
   `P n = -(if 0 < l ∧ l ≤ n then B * P (n - l) else 0)`
   `- (if 0 < k ∧ k ≤ n then A * P (n - k) else 0)` for `n ≥ 1`, its embedding into
   `LinearRecurrence R` (`Polynomial.threeTermLinearRecurrence`), the reciprocal denominator
   `Polynomial.threeTermDenom` (`1 + C B * X ^ l + C A * X ^ k`), ring-homomorphism and evaluation
   compatibility, weighted scaling homogeneity (`Polynomial.threeTermRecSeq_scale`,
   `Polynomial.threeTermRecSeq_const_scale`), and explicit binomial expansion with Frobenius-gap
   vanishing (`Polynomial.threeTermRecSeq_eq_zero_of_notMem_closure`).
2. **Generating-function identities (formal and convergent)**:
   over any commutative ring `R` with `1 ≤ k` and `1 ≤ l`,
   `(threeTermDenom A B k l : R⟦X⟧) * PowerSeries.mk (threeTermRecSeq A B k l) = 1`; over `ℂ`,
   any `t` with `Summable (fun n ↦ threeTermRecSeq A B k l n * t ^ n)` satisfies
   `(1 + B * t ^ l + A * t ^ k) * (∑' n, threeTermRecSeq A B k l n * t ^ n) = 1`, and we prove
   open-disk convergence whenever `‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1`.
3. **Canonical open-conjecture predicates**:
   - `Polynomial.TranConjectureAt`, `Polynomial.TranConjecture`,
     `Polynomial.TranConjectureFromSix`: Tran's curve and interval conjecture (`l = 1`);
   - `Polynomial.ShapiroThreeTermConjectureAt`, `Polynomial.ShapiroThreeTermConjecture`:
     Shapiro's general coprime real-curve conjecture for nonzero polynomials `P_n`;
   - `Polynomial.NdikubwayoSignConjectureAt`, `Polynomial.NdikubwayoSignConjecture`:
     Ndikubwayo's half-line sign refinement for `2 ≤ l < k`,
   together with unfolding lemmas and equivalences between `threeTermRecSeq A B k l n ≠ 0` and
   membership `n ∈ AddSubmonoid.closure {k, l}` avoiding Frobenius coin-problem gaps.
4. **Unconditional theorems and witnesses under standard Lean axioms**:
   unconditional proof of Tran's conjecture in lengths `1` and `2`
   (`Polynomial.tranConjectureAt_one`, `Polynomial.tranConjectureAt_two`), small-index zero-locus
   characterizations, and an explicit `n = 1` witness
   (`Polynomial.exists_counterexample_at_one_of_two_le`) showing why `2 ≤ l < k` requires
   excluding identically zero polynomials `P_n` (or Frobenius gaps
   `n ∉ AddSubmonoid.closure {k, l}`).

## Main declarations

* `Polynomial.threeTermRecSeq`, `Polynomial.threeTermRecSeq_zero`,
  `Polynomial.threeTermRecSeq_succ`, `Polynomial.threeTermRecSeq_add_recurrence`,
  `Polynomial.map_threeTermRecSeq`, `Polynomial.threeTermRecSeq_eval`,
  `Polynomial.threeTermRecSeq_scale`, `Polynomial.threeTermRecSeq_const_scale`.
* `Polynomial.threeTermDenom`, `Polynomial.threeTermDenom_def`,
  `Polynomial.threeTermLinearRecurrence`, `Polynomial.isSolution_threeTermRecSeq`,
  `Polynomial.threeTermLinearRecurrence_denomPoly`,
  `Polynomial.threeTermLinearRecurrence_charPoly`.
* `Polynomial.coe_threeTermDenom_mul_mk`, `Polynomial.mk_threeTermRecSeq_eq_inv`,
  `Polynomial.threeTermLinearRecurrence_numeratorPoly`,
  `Polynomial.threeTermRecSeq_eq_sum_binomial`,
  `Polynomial.threeTermRecSeq_eq_zero_of_notMem_closure`,
  `Polynomial.threeTermRecSeq_X_add_C_ne_zero`.
* `Polynomial.threeTermDenom_mul_tsum_eq_one`, `Polynomial.hasSum_threeTermRecSeq_of_summable`,
  `Polynomial.summable_threeTermRecSeq_mul_pow`, `Polynomial.hasSum_threeTermRecSeq`,
  `Polynomial.exists_radius_pos_hasSum_threeTermRecSeq`,
  `Polynomial.hasSum_threeTermRecSeq_eval`.
* `Polynomial.TranConjectureAt`, `Polynomial.TranConjecture`, `Polynomial.TranConjectureFromSix`,
  `Polynomial.ShapiroThreeTermConjectureAt`, `Polynomial.ShapiroThreeTermConjecture`,
  `Polynomial.NdikubwayoSignConjectureAt`, `Polynomial.NdikubwayoSignConjecture`,
  `Polynomial.shapiroThreeTermConjectureAt_iff_mem_closure`,
  `Polynomial.ndikubwayoSignConjectureAt_iff_mem_closure`.
* `Polynomial.tranConjectureAt_one`, `Polynomial.tranConjectureAt_two`,
  `Polynomial.exists_counterexample_at_one_of_two_le`.

## References

* Innocent Ndikubwayo, *Around a Conjecture of K. Tran*, arXiv:1910.00278 (2019) (source
  licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries

namespace Polynomial

section ThreeTermSequence

/-- The three-term polynomial recurrence sequence `P : ℕ → R` associated with parameters
`A, B : R` and lags `k, l : ℕ`, defined by `P 0 = 1` and
`P n = -(if 0 < l ∧ l ≤ n then B * P (n - l) else 0)`
`- (if 0 < k ∧ k ≤ n then A * P (n - k) else 0)` for `n ≥ 1`.

When `1 ≤ l ≤ k`, this agrees with the unique solution of `P_n + B * P_{n - l} + A * P_{n - k} = 0`
subject to `P_0 = 1` and `P_{-1} = ⋯ = P_{1 - k} = 0`. -/
@[expose]
def threeTermRecSeq {R : Type*} [Ring R] (A B : R) (k l : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 =>
      -(if _ : 0 < l ∧ l ≤ n + 1 then B * threeTermRecSeq A B k l (n + 1 - l) else 0) -
        (if _ : 0 < k ∧ k ≤ n + 1 then A * threeTermRecSeq A B k l (n + 1 - k) else 0)
decreasing_by all_goals omega

section RingProps

variable {R : Type*} [Ring R]

/-- At index `0`, `Polynomial.threeTermRecSeq` equals `1`. -/
@[simp, grind =]
theorem threeTermRecSeq_zero (A B : R) (k l : ℕ) : threeTermRecSeq A B k l 0 = 1 := by
  rw [threeTermRecSeq]

/-- Successor recurrence formula for `Polynomial.threeTermRecSeq`. -/
theorem threeTermRecSeq_succ (A B : R) (k l n : ℕ) :
    threeTermRecSeq A B k l (n + 1) =
      -(if 0 < l ∧ l ≤ n + 1 then B * threeTermRecSeq A B k l (n + 1 - l) else 0) -
        (if 0 < k ∧ k ≤ n + 1 then A * threeTermRecSeq A B k l (n + 1 - k) else 0) := by
  rw [threeTermRecSeq]
  rfl

/-- Any positive index strictly below both `l` and `k` evaluates to `0`. -/
theorem threeTermRecSeq_of_pos_of_lt {A B : R} {k l n : ℕ} (hn0 : 0 < n) (hnl : n < l)
    (hnk : n < k) : threeTermRecSeq A B k l n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [threeTermRecSeq_succ]
      have hl' : ¬ (0 < l ∧ l ≤ m + 1) := by omega
      have hk' : ¬ (0 < k ∧ k ≤ m + 1) := by omega
      simp [hl', hk']

/-- When `l ≤ k`, every positive index `n < l` evaluates to `0`. -/
theorem threeTermRecSeq_of_lt_of_le {A B : R} {k l n : ℕ} (hn0 : 0 < n) (hlk : l ≤ k)
    (hnl : n < l) : threeTermRecSeq A B k l n = 0 :=
  threeTermRecSeq_of_pos_of_lt hn0 hnl (hnl.trans_le hlk)

/-- When `1 ≤ l ≤ n < k`, `threeTermRecSeq A B k l n = -(B * threeTermRecSeq A B k l (n - l))`. -/
theorem threeTermRecSeq_of_le_of_lt {A B : R} {k l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (hnk : n < k) :
    threeTermRecSeq A B k l n = -(B * threeTermRecSeq A B k l (n - l)) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [threeTermRecSeq_succ]
      have hl' : 0 < l ∧ l ≤ m + 1 := by omega
      have hk' : ¬ (0 < k ∧ k ≤ m + 1) := by omega
      simp [hl', hk']

/-- When `1 ≤ l`, `1 ≤ k`, `l ≤ n`, and `k ≤ n`, `threeTermRecSeq A B k l` satisfies
`P n = -(B * P (n - l)) - A * P (n - k)`. -/
theorem threeTermRecSeq_of_le {A B : R} {k l n : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) (hln : l ≤ n)
    (hkn : k ≤ n) :
    threeTermRecSeq A B k l n =
      -(B * threeTermRecSeq A B k l (n - l)) - A * threeTermRecSeq A B k l (n - k) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [threeTermRecSeq_succ]
      have hl' : 0 < l ∧ l ≤ m + 1 := by omega
      have hk' : 0 < k ∧ k ≤ m + 1 := by omega
      simp [hl', hk']

/-- Additive recurrence relation for `n ≥ k` when `1 ≤ l ≤ k`. -/
theorem threeTermRecSeq_add_recurrence (A B : R) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (n : ℕ) :
    threeTermRecSeq A B k l (n + k) + B * threeTermRecSeq A B k l (n + k - l) +
        A * threeTermRecSeq A B k l n = 0 := by
  rw [threeTermRecSeq_of_le hl (hl.trans hlk) (by omega) (Nat.le_add_left k n),
    Nat.add_sub_cancel]
  abel

/-- Additive recurrence relation at `n` when `l ≤ n` and `k ≤ n`. -/
theorem threeTermRecSeq_add_recurrence' (A B : R) {k l n : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k)
    (hln : l ≤ n) (hkn : k ≤ n) :
    threeTermRecSeq A B k l n + B * threeTermRecSeq A B k l (n - l) +
        A * threeTermRecSeq A B k l (n - k) = 0 := by
  rw [threeTermRecSeq_of_le hl hk hln hkn]
  abel

/-- When `l = 1` and `2 ≤ k`, the term at index `1` is `-B`. -/
@[simp]
theorem threeTermRecSeq_one_of_two_le (A B : R) {k : ℕ} (hk : 2 ≤ k) :
    threeTermRecSeq A B k 1 1 = -B := by
  rw [threeTermRecSeq_of_le_of_lt le_rfl le_rfl (by omega : 1 < k), Nat.sub_self,
    threeTermRecSeq_zero, mul_one]

/-- When `2 ≤ l` and `2 ≤ k`, the term at index `1` vanishes identically. -/
@[simp]
theorem threeTermRecSeq_one_of_two_le_two_le (A B : R) {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    threeTermRecSeq A B k l 1 = 0 :=
  threeTermRecSeq_of_pos_of_lt Nat.one_pos (by omega) (by omega)

/-- When `l = 1` and `n < k`, `threeTermRecSeq A B k 1 n = (-B) ^ n`. -/
theorem threeTermRecSeq_one_of_lt (A B : R) {k n : ℕ} (hnk : n < k) :
    threeTermRecSeq A B k 1 n = (-B) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [threeTermRecSeq_of_le_of_lt le_rfl (by omega : 1 ≤ m + 1) hnk,
        Nat.add_sub_cancel, ih (by omega : m < k), pow_succ', neg_mul]

/-- Any ring homomorphism commutes with `Polynomial.threeTermRecSeq`. -/
theorem map_threeTermRecSeq {S : Type*} [Ring S] (f : R →+* S) (A B : R) (k l n : ℕ) :
    f (threeTermRecSeq A B k l n) = threeTermRecSeq (f A) (f B) k l n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [threeTermRecSeq_succ, threeTermRecSeq_succ, map_sub, map_neg]
          congr 1
          · congr 1
            split_ifs with hl
            · rw [map_mul, ih _ (by omega)]
            · exact map_zero f
          · split_ifs with hk
            · rw [map_mul, ih _ (by omega)]
            · exact map_zero f

end RingProps

section CommRingProps

variable {R : Type*} [CommRing R]

/-- Evaluating `Polynomial.threeTermRecSeq A B k l n` for `A, B : R[X]` at `z : R` coincides with
the scalar recurrence sequence with parameters `A.eval z` and `B.eval z`. -/
@[simp, grind =]
theorem threeTermRecSeq_eval (A B : R[X]) (k l n : ℕ) (z : R) :
    (threeTermRecSeq A B k l n).eval z = threeTermRecSeq (A.eval z) (B.eval z) k l n :=
  map_threeTermRecSeq (evalRingHom z) A B k l n

/-- Weighted scaling homogeneity of `Polynomial.threeTermRecSeq` over any commutative ring. -/
theorem threeTermRecSeq_scale (ζ A B : R) (k l n : ℕ) :
    threeTermRecSeq (ζ ^ k * A) (ζ ^ l * B) k l n = ζ ^ n * threeTermRecSeq A B k l n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [threeTermRecSeq_succ, threeTermRecSeq_succ]
          split_ifs with hl hk hk'
          · rw [ih _ (by omega), ih _ (by omega)]
            have hpl : ζ ^ l * ζ ^ (m + 1 - l) = ζ ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hl.2]
            have hpk : ζ ^ k * ζ ^ (m + 1 - k) = ζ ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hk.2]
            linear_combination
              (-(B * threeTermRecSeq A B k l (m + 1 - l))) * hpl -
                (A * threeTermRecSeq A B k l (m + 1 - k)) * hpk
          · rw [ih _ (by omega)]
            have hpl : ζ ^ l * ζ ^ (m + 1 - l) = ζ ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hl.2]
            linear_combination (-(B * threeTermRecSeq A B k l (m + 1 - l))) * hpl
          · rw [ih _ (by omega)]
            have hpk : ζ ^ k * ζ ^ (m + 1 - k) = ζ ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_cancel' hk'.2]
            linear_combination -(A * threeTermRecSeq A B k l (m + 1 - k)) * hpk
          · ring

/-- Field scaling reduction normalizing `A` to `1` whenever `ζ ^ k = A` and `ζ ≠ 0`. -/
theorem threeTermRecSeq_const_scale {K : Type*} [Field K] {k : ℕ} {A B ζ : K} (hζ : ζ ≠ 0)
    (hA : ζ ^ k = A) (l n : ℕ) :
    threeTermRecSeq A B k l n = ζ ^ n * threeTermRecSeq 1 (B / ζ ^ l) k l n := by
  have h1 : ζ ^ k * 1 = A := by rw [mul_one, hA]
  have h2 : ζ ^ l * (B / ζ ^ l) = B := mul_div_cancel₀ B (pow_ne_zero l hζ)
  conv_lhs => rw [← h1, ← h2]
  exact threeTermRecSeq_scale ζ 1 (B / ζ ^ l) k l n

end CommRingProps

end ThreeTermSequence

section DenominatorAndRecurrence

variable {R : Type*} [CommRing R]

/-- The reciprocal denominator polynomial `1 + C B * X ^ l + C A * X ^ k` of the three-term
recurrence `P_n + B * P_{n - l} + A * P_{n - k} = 0`. -/
@[expose]
noncomputable def threeTermDenom (A B : R) (k l : ℕ) : R[X] :=
  1 + C B * X ^ l + C A * X ^ k

/-- Unfolding identity for `Polynomial.threeTermDenom`. -/
theorem threeTermDenom_def (A B : R) (k l : ℕ) :
    threeTermDenom A B k l = 1 + C B * X ^ l + C A * X ^ k :=
  rfl

/-- Equivalent descending-degree presentation `C A * X ^ k + C B * X ^ l + 1`. -/
theorem threeTermDenom_eq_add_one (A B : R) (k l : ℕ) :
    threeTermDenom A B k l = C A * X ^ k + C B * X ^ l + 1 := by
  rw [threeTermDenom_def]
  ring

/-- Evaluating `Polynomial.threeTermDenom A B k l` at `t : R` gives `1 + B * t ^ l + A * t ^ k`. -/
@[simp, grind =]
theorem threeTermDenom_eval (A B : R) (k l : ℕ) (t : R) :
    (threeTermDenom A B k l).eval t = 1 + B * t ^ l + A * t ^ k := by
  simp [threeTermDenom_def]

/-- Mapping coefficients via a ring homomorphism commutes with `Polynomial.threeTermDenom`. -/
theorem map_threeTermDenom {S : Type*} [CommRing S] (f : R →+* S) (A B : R) (k l : ℕ) :
    (threeTermDenom A B k l).map f = threeTermDenom (f A) (f B) k l := by
  simp [threeTermDenom_def]

/-- When `1 ≤ k` and `1 ≤ l`, the constant coefficient of `threeTermDenom A B k l` is `1`. -/
@[simp, grind =]
theorem threeTermDenom_coeff_zero {A B : R} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (threeTermDenom A B k l).coeff 0 = 1 := by
  have hk0 : 0 ≠ k := by omega
  have hl0 : 0 ≠ l := by omega
  simp [threeTermDenom_def, hk0, hl0]

/-- Coerced into `R⟦X⟧`, `threeTermDenom A B k l` is a unit whenever `1 ≤ k` and `1 ≤ l`. -/
theorem isUnit_coe_threeTermDenom (A B : R) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsUnit (threeTermDenom A B k l : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    threeTermDenom_coeff_zero hk hl]
  exact isUnit_one

/-- Embedding of a three-term recurrence `P_n + B * P_{n - l} + A * P_{n - k} = 0` (`1 ≤ l ≤ k`)
into Mathlib's `LinearRecurrence R` of order `k`. -/
@[expose]
noncomputable def threeTermLinearRecurrence (A B : R) (k l : ℕ) : LinearRecurrence R where
  order := k
  coeffs i := (if (i : ℕ) = 0 then -A else 0) + (if (i : ℕ) = k - l then -B else 0)

/-- The order of `Polynomial.threeTermLinearRecurrence A B k l` is `k`. -/
@[simp]
theorem threeTermLinearRecurrence_order (A B : R) (k l : ℕ) :
    (threeTermLinearRecurrence A B k l).order = k :=
  rfl

/-- When `1 ≤ l ≤ k`, `Polynomial.threeTermRecSeq A B k l` solves
`Polynomial.threeTermLinearRecurrence A B k l`. -/
theorem isSolution_threeTermRecSeq (A B : R) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (threeTermLinearRecurrence A B k l).IsSolution (threeTermRecSeq A B k l) := by
  intro n
  have hk : 1 ≤ k := hl.trans hlk
  let E := threeTermLinearRecurrence A B k l
  change threeTermRecSeq A B k l (n + k) = ∑ i : Fin k, E.coeffs i * threeTermRecSeq A B k l (n + i)
  have hsum : ∑ i : Fin k, E.coeffs i * threeTermRecSeq A B k l (n + i) =
      (-A) * threeTermRecSeq A B k l n + (-B) * threeTermRecSeq A B k l (n + (k - l)) := by
    simp only [E, threeTermLinearRecurrence, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨k - l, by omega⟩]
      · simp
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ k - l from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  rw [hsum]
  have hrec := threeTermRecSeq_add_recurrence A B hl hlk n
  rw [show n + k - l = n + (k - l) by omega] at hrec
  linear_combination hrec

/-- When `1 ≤ l ≤ k`, the denominator polynomial of `threeTermLinearRecurrence A B k l` equals
`threeTermDenom A B k l`. -/
theorem threeTermLinearRecurrence_denomPoly (A B : R) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (threeTermLinearRecurrence A B k l).denomPoly = threeTermDenom A B k l := by
  have hk : 1 ≤ k := hl.trans hlk
  rw [LinearRecurrence.denomPoly_def]
  let E := threeTermLinearRecurrence A B k l
  change 1 - ∑ i : Fin k, Polynomial.monomial (k - (i : ℕ)) (E.coeffs i) = threeTermDenom A B k l
  have hsum : ∑ i : Fin k, Polynomial.monomial (k - (i : ℕ)) (E.coeffs i) =
      -(C A * X ^ k) + -(C B * X ^ l) := by
    simp only [E, threeTermLinearRecurrence, map_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp [← C_mul_X_pow_eq_monomial]
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨k - l, by omega⟩]
      · simp [← C_mul_X_pow_eq_monomial, show k - (k - l) = l by omega]
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ k - l from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  rw [hsum, threeTermDenom_def]
  ring

/-- When `1 ≤ l ≤ k`, the characteristic polynomial of `threeTermLinearRecurrence A B k l` equals
`X ^ k + C B * X ^ (k - l) + C A`. -/
theorem threeTermLinearRecurrence_charPoly (A B : R) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (threeTermLinearRecurrence A B k l).charPoly = X ^ k + C B * X ^ (k - l) + C A := by
  have hk : 1 ≤ k := hl.trans hlk
  let E := threeTermLinearRecurrence A B k l
  change Polynomial.monomial k 1 - ∑ i : Fin k, Polynomial.monomial (i : ℕ) (E.coeffs i) =
    X ^ k + C B * X ^ (k - l) + C A
  have hsum : ∑ i : Fin k, Polynomial.monomial (i : ℕ) (E.coeffs i) =
      -(C A) + -(C B * X ^ (k - l)) := by
    simp only [E, threeTermLinearRecurrence, map_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨k - l, by omega⟩]
      · simp [← C_mul_X_pow_eq_monomial]
      · exact fun i _ hi ↦ by simp [show (i : ℕ) ≠ k - l from fun h ↦ hi (Fin.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  rw [hsum, Polynomial.monomial_one_right_eq_X_pow]
  ring

end DenominatorAndRecurrence

section GeneratingFunction

section FormalPowerSeries

variable {R : Type*} [CommRing R]

private lemma coeff_C_mul_X_pow_mul_mk {u : ℕ → R} {d m : ℕ} (a : R) :
    PowerSeries.coeff m (PowerSeries.C a * PowerSeries.X ^ d * PowerSeries.mk u) =
      if d ≤ m then a * u (m - d) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  split_ifs with hdm
  · rw [← Nat.sub_add_cancel hdm, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk,
      Nat.add_sub_cancel]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_zero, mul_zero]
    intro p hp
    have h1 : p.1 ≤ m := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    have hne : p.1 ≠ d := by omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right hne, zero_mul]

/-- **Formal generating-function identity**: for all `1 ≤ k` and `1 ≤ l` over any commutative ring
`R`, `(threeTermDenom A B k l : R⟦X⟧) * PowerSeries.mk (threeTermRecSeq A B k l) = 1`. -/
theorem coe_threeTermDenom_mul_mk (A B : R) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (threeTermDenom A B k l : R⟦X⟧) * PowerSeries.mk (threeTermRecSeq A B k l) = 1 := by
  have hcoe : (threeTermDenom A B k l : R⟦X⟧) =
      1 + PowerSeries.C B * PowerSeries.X ^ l + PowerSeries.C A * PowerSeries.X ^ k := by
    rw [threeTermDenom_def, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcoe, add_mul, add_mul, one_mul]
  ext m
  rw [map_add, map_add, PowerSeries.coeff_mk, coeff_C_mul_X_pow_mul_mk,
    coeff_C_mul_X_pow_mul_mk]
  cases m with
  | zero =>
      simp [show ¬ l ≤ 0 by omega, show ¬ k ≤ 0 by omega]
  | succ n =>
      rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      by_cases hln : l ≤ n + 1 <;> by_cases hkn : k ≤ n + 1
      · simp only [hln, ↓reduceIte, hkn, threeTermRecSeq_of_le hl hk hln hkn]
        abel
      · simp [hln, hkn, threeTermRecSeq_of_le_of_lt hl hln (not_le.mp hkn)]
      · have hlk_cases : threeTermRecSeq A B k l (n + 1) =
            -(A * threeTermRecSeq A B k l (n + 1 - k)) := by
          rw [threeTermRecSeq_succ, ite_eq_right (show ¬ (0 < l ∧ l ≤ n + 1) by omega),
            ite_eq_left ⟨hk, hkn⟩, neg_zero, zero_sub]
        simp [hln, hkn, hlk_cases]
      · simp [hln, hkn,
          threeTermRecSeq_of_pos_of_lt (Nat.succ_pos n) (not_le.mp hln) (not_le.mp hkn)]

/-- When `1 ≤ l ≤ k`, the numerator polynomial of `threeTermLinearRecurrence A B k l` applied to
`threeTermRecSeq A B k l` is `1`. -/
theorem threeTermLinearRecurrence_numeratorPoly (A B : R) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (threeTermLinearRecurrence A B k l).numeratorPoly (threeTermRecSeq A B k l) = 1 := by
  have hk : 1 ≤ k := hl.trans hlk
  symm
  refine LinearRecurrence.eq_numeratorPoly_of_degree_lt ?_ ?_
  · rw [threeTermLinearRecurrence_order]
    exact degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr hk)
  · rw [threeTermLinearRecurrence_denomPoly A B hl hlk, Polynomial.coe_one]
    exact coe_threeTermDenom_mul_mk A B hk hl

/-- Explicit unit-inverse formula in `R⟦X⟧` for `PowerSeries.mk (threeTermRecSeq A B k l)`. -/
theorem mk_threeTermRecSeq_eq_inv (A B : R) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    PowerSeries.mk (threeTermRecSeq A B k l) =
      ↑((isUnit_coe_threeTermDenom A B hk hl).unit⁻¹) := by
  have hinv : (threeTermDenom A B k l : R⟦X⟧) *
      (↑((isUnit_coe_threeTermDenom A B hk hl).unit⁻¹) : R⟦X⟧) = 1 := by
    have h := Units.mul_inv (isUnit_coe_threeTermDenom A B hk hl).unit
    rwa [IsUnit.unit_spec] at h
  have hmul := congrArg (fun x : R⟦X⟧ ↦
    (↑((isUnit_coe_threeTermDenom A B hk hl).unit⁻¹) : R⟦X⟧) * x)
    (coe_threeTermDenom_mul_mk A B hk hl)
  rwa [← mul_assoc, mul_comm (↑((isUnit_coe_threeTermDenom A B hk hl).unit⁻¹) : R⟦X⟧) _,
    hinv, one_mul, mul_one] at hmul

private lemma coeff_pow_eq_zero_of_lt {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    ∀ {m b : ℕ}, b < m → PowerSeries.coeff b (u ^ m) = 0
  | 0, _, hb => absurd hb (Nat.not_lt_zero _)
  | m + 1, b, hb => by
      rw [pow_succ', PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hu, zero_mul]
      · have hp2 : p.2 < m := by omega
        rw [coeff_pow_eq_zero_of_lt hu hp2, mul_zero]

/-- Explicit binomial-sum expansion of `threeTermRecSeq A B k l n` over any commutative ring. -/
theorem threeTermRecSeq_eq_sum_binomial (A B : R) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (n : ℕ) :
    threeTermRecSeq A B k l n =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j * l + (m - j) * k = n then
          (-1 : R) ^ m * (Nat.choose m j : R) * B ^ j * A ^ (m - j)
        else 0 := by
  let u : R⟦X⟧ := PowerSeries.C B * PowerSeries.X ^ l + PowerSeries.C A * PowerSeries.X ^ k
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, show l ≠ 0 by omega, show k ≠ 0 by omega]
  have hdenom : (threeTermDenom A B k l : R⟦X⟧) = 1 + u := by
    rw [threeTermDenom_def, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  let S : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1), (-u) ^ m
  have hS : (1 + u) * S = 1 - (-u) ^ (n + 1) := by
    calc (1 + u) * S = -((-u - 1) * ∑ m ∈ Finset.range (n + 1), (-u) ^ m) := by ring
      _ = -((-u) ^ (n + 1) - 1) := by rw [mul_geom_sum]
      _ = 1 - (-u) ^ (n + 1) := by ring
  have hmul : PowerSeries.mk (threeTermRecSeq A B k l) * (1 - (-u) ^ (n + 1)) = S := by
    calc PowerSeries.mk (threeTermRecSeq A B k l) * (1 - (-u) ^ (n + 1))
        = PowerSeries.mk (threeTermRecSeq A B k l) * ((1 + u) * S) := by rw [hS]
      _ = ((threeTermDenom A B k l : R⟦X⟧) * PowerSeries.mk (threeTermRecSeq A B k l)) * S := by
            rw [hdenom]; ring
      _ = S := by rw [coe_threeTermDenom_mul_mk A B hk hl, one_mul]
  have hzero : PowerSeries.coeff n (PowerSeries.mk (threeTermRecSeq A B k l) * (-u) ^ (n + 1)) =
      0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    have hneg : PowerSeries.constantCoeff (-u) = 0 := by rw [map_neg, hu0, neg_zero]
    rw [coeff_pow_eq_zero_of_lt hneg (by omega), mul_zero]
  have hcoeff := congrArg (PowerSeries.coeff n) hmul
  rw [mul_sub, mul_one, map_sub, hzero, sub_zero, PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  simp only [S, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : u ^ m = ∑ j ∈ Finset.range (m + 1),
      PowerSeries.C ((Nat.choose m j : R) * B ^ j * A ^ (m - j)) *
        PowerSeries.X ^ (j * l + (m - j) * k) := by
    have hcomm : Commute (PowerSeries.C B * PowerSeries.X ^ l)
        (PowerSeries.C A * PowerSeries.X ^ k) := Commute.all _ _
    rw [show u = PowerSeries.C B * PowerSeries.X ^ l + PowerSeries.C A * PowerSeries.X ^ k from rfl,
      hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← map_pow, ← map_pow, pow_add,
      mul_comm l j, mul_comm k (m - j)]
    simp only [map_mul, map_natCast]
    ring
  have hneg : (-u) ^ m = PowerSeries.C ((-1 : R) ^ m) * u ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : R⟦X⟧) ^ m = PowerSeries.C ((-1 : R) ^ m) by
      rw [← map_one (PowerSeries.C : R →+* R⟦X⟧), ← map_neg, ← map_pow]]
  rw [hneg, hpow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h2'
  · rw [mul_one]
    ring
  · exact absurd h1.symm h2
  · exact absurd h2'.symm h1
  · rw [mul_zero]

/-- If `n` does not belong to the additive submonoid generated by `{k, l}`, then
`threeTermRecSeq A B k l n = 0` identically for all parameters `A, B : R`. -/
theorem threeTermRecSeq_eq_zero_of_notMem_closure (A B : R) {k l n : ℕ}
    (hn : n ∉ AddSubmonoid.closure ({k, l} : Set ℕ)) :
    threeTermRecSeq A B k l n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact (hn (zero_mem _)).elim
      | succ m =>
          rw [threeTermRecSeq_succ]
          have hl_mem : l ∈ AddSubmonoid.closure ({k, l} : Set ℕ) :=
            AddSubmonoid.subset_closure (by simp)
          have hk_mem : k ∈ AddSubmonoid.closure ({k, l} : Set ℕ) :=
            AddSubmonoid.subset_closure (by simp)
          have h1 : (if 0 < l ∧ l ≤ m + 1 then
              B * threeTermRecSeq A B k l (m + 1 - l) else 0) = 0 := by
            split_ifs with hl
            · have hsub : m + 1 - l ∉ AddSubmonoid.closure ({k, l} : Set ℕ) := fun hm ↦
                hn (by simpa [Nat.sub_add_cancel hl.2] using add_mem hm hl_mem)
              rw [ih _ (by omega) hsub, mul_zero]
            · rfl
          have h2 : (if 0 < k ∧ k ≤ m + 1 then
              A * threeTermRecSeq A B k l (m + 1 - k) else 0) = 0 := by
            split_ifs with hk
            · have hsub : m + 1 - k ∉ AddSubmonoid.closure ({k, l} : Set ℕ) := fun hm ↦
                hn (by simpa [Nat.sub_add_cancel hk.2] using add_mem hm hk_mem)
              rw [ih _ (by omega) hsub, mul_zero]
            · rfl
          rw [h1, h2, neg_zero, sub_zero]

private lemma mem_closure_pair_iff {k l n : ℕ} :
    n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) ↔ ∃ a b : ℕ, a * l + b * k = n := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨0, 1, by simp⟩
        · exact ⟨1, 0, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
        obtain ⟨ax, bx, rfl⟩ := ihx
        obtain ⟨ay, by_, rfl⟩ := ihy
        exact ⟨ax + ay, bx + by_, by ring⟩
  · rintro ⟨a, b, rfl⟩
    have hk_mem : k ∈ AddSubmonoid.closure ({k, l} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have hl_mem : l ∈ AddSubmonoid.closure ({k, l} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    exact add_mem (by simpa [nsmul_eq_mul] using nsmul_mem hl_mem a)
      (by simpa [nsmul_eq_mul] using nsmul_mem hk_mem b)

/-- Whenever `1 ≤ k`, `1 ≤ l`, `n ∈ AddSubmonoid.closure {k, l}`, and `b ≠ 0` over a field of
characteristic `0`, the polynomial `threeTermRecSeq (X + C c) (C b) k l n` is nonzero. -/
theorem threeTermRecSeq_X_add_C_ne_zero {K : Type*} [Field K] [CharZero K] {k l n : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : n ∈ AddSubmonoid.closure ({k, l} : Set ℕ)) (c : K) {b : K}
    (hb : b ≠ 0) : threeTermRecSeq (X + C c) (C b) k l n ≠ 0 := by
  obtain ⟨a₀, b₀, hab⟩ := mem_closure_pair_iff.mp hn
  let S : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun d ↦ ∃ a < n + 1, a * l + d * k = n)
  have hmemS : ∀ {a d' : ℕ}, a * l + d' * k = n → d' ∈ S := by
    intro a d' hsum
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, a, ?_, hsum⟩
    · have : d' ≤ d' * k := Nat.le_mul_of_pos_right d' hk
      omega
    · have : a ≤ a * l := Nat.le_mul_of_pos_right a hl
      omega
  have hb₀_ne : S.Nonempty := ⟨b₀, hmemS hab⟩
  let d : ℕ := S.max' hb₀_ne
  have hd_mem := Finset.max'_mem S hb₀_ne
  rw [Finset.mem_filter] at hd_mem
  obtain ⟨-, ad, -, had⟩ := hd_mem
  have had' : ad * l + d * k = n := had
  have hd_max : ∀ a d' : ℕ, a * l + d' * k = n → d' ≤ d := fun a d' hs ↦
    Finset.le_max' S d' (hmemS hs)
  have had_le : ad + d ≤ n := by
    have : ad ≤ ad * l := Nat.le_mul_of_pos_right ad hl
    have : d ≤ d * k := Nat.le_mul_of_pos_right d hk
    omega
  have hcoeff_lt : ∀ {m j : ℕ}, m - j < d →
      ((-1 : K[X]) ^ m * (Nat.choose m j : K[X]) * (C b) ^ j * (X + C c) ^ (m - j)).coeff d =
        0 := by
    intro m j hlt
    refine coeff_eq_zero_of_degree_lt ?_
    have hC_deg : ((-1 : K[X]) ^ m * (Nat.choose m j : K[X]) * (C b) ^ j).degree ≤ 0 := by
      rw [show ((-1 : K[X]) ^ m) = C ((-1 : K) ^ m) by simp,
        show (Nat.choose m j : K[X]) = C (Nat.choose m j : K) by simp,
        show (C b) ^ j = C (b ^ j) by simp, ← map_mul, ← map_mul]
      exact degree_C_le
    have hpow_deg : ((X + C c) ^ (m - j)).degree ≤ ((m - j : ℕ) : WithBot ℕ) :=
      degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_pow_le.trans (by simp)))
    calc _ ≤ 0 + ((m - j : ℕ) : WithBot ℕ) :=
            (degree_mul_le _ _).trans (add_le_add hC_deg hpow_deg)
      _ < d := by simpa using WithBot.coe_lt_coe.mpr hlt
  intro hzero
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff d) hzero
  rw [coeff_zero, threeTermRecSeq_eq_sum_binomial (X + C c) (C b) hk hl n,
    finsetSum_coeff] at hcoeff
  have hterm :
      (∑ m ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (m + 1),
          if j * l + (m - j) * k = n then
            (-1 : K[X]) ^ m * (Nat.choose m j : K[X]) * (C b) ^ j * (X + C c) ^ (m - j)
          else 0).coeff d) =
        (-1 : K) ^ (ad + d) * (Nat.choose (ad + d) ad : K) * b ^ ad := by
    rw [Finset.sum_eq_single (ad + d)]
    · rw [finsetSum_coeff, Finset.sum_eq_single ad]
      · rw [Nat.add_sub_cancel_left, ite_eq_left had']
        have hmon : ((X + C c) ^ d).Monic := (monic_X_add_C c).pow d
        have hdeg : ((X + C c) ^ d).natDegree = d := by simp [natDegree_pow]
        have hc_d : ((X + C c) ^ d).coeff d = 1 := by
          have hl' : ((X + C c) ^ d).leadingCoeff = 1 := hmon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at hl'
        rw [show ((-1 : K[X]) ^ (ad + d)) = C ((-1 : K) ^ (ad + d)) by simp,
          show (Nat.choose (ad + d) ad : K[X]) = C (Nat.choose (ad + d) ad : K) by simp,
          show (C b) ^ ad = C (b ^ ad) by simp, ← map_mul, ← map_mul, coeff_C_mul, hc_d, mul_one]
      · intro j _ hne
        split_ifs with hjm
        · refine hcoeff_lt (lt_of_le_of_ne (hd_max j _ hjm) fun heq ↦ hne ?_)
          have h1 : j * l + d * k = ad * l + d * k := by rw [had', ← hjm, heq]
          exact Nat.eq_of_mul_eq_mul_right hl (by omega)
        · exact coeff_zero d
      · exact fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim
    · intro m _ hne
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hjm
      · refine hcoeff_lt (lt_of_le_of_ne (hd_max j _ hjm) fun heq ↦ hne ?_)
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : j * l + d * k = ad * l + d * k := by rw [had', ← hjm, heq]
        have hjeq : j = ad := Nat.eq_of_mul_eq_mul_right hl (by omega)
        omega
      · exact coeff_zero d
    · exact fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim
  rw [hterm] at hcoeff
  have hch_ne : (Nat.choose (ad + d) ad : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right ad d)).ne'
  have hneg1 : (-1 : K) ^ (ad + d) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero (mul_ne_zero hneg1 hch_ne) (pow_ne_zero ad hb) hcoeff

end FormalPowerSeries

section ConvergentComplexSeries

private lemma finite_threeTermRecSeq_sum_eq_one (A B t : ℂ) {k l N : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) (hNk : k ≤ N) (hNl : l ≤ N) :
    (∑ i ∈ Finset.range N, threeTermRecSeq A B k l i * t ^ i) +
        (B * t ^ l) * (∑ i ∈ Finset.range (N - l), threeTermRecSeq A B k l i * t ^ i) +
        (A * t ^ k) * (∑ i ∈ Finset.range (N - k), threeTermRecSeq A B k l i * t ^ i) = 1 := by
  have hshift : ∀ (c : ℂ) (d : ℕ), d ≤ N →
      (c * t ^ d) * (∑ i ∈ Finset.range (N - d), threeTermRecSeq A B k l i * t ^ i) =
        ∑ m ∈ Finset.range N,
          (if d ≤ m then c * threeTermRecSeq A B k l (m - d) else 0) * t ^ m := by
    intro c d hNd
    rw [Finset.mul_sum]
    have hsplit := Finset.sum_range_add
      (fun m ↦ (if d ≤ m then c * threeTermRecSeq A B k l (m - d) else 0) * t ^ m) d (N - d)
    rw [Nat.add_sub_of_le hNd] at hsplit
    rw [hsplit]
    have hlow : (∑ m ∈ Finset.range d,
        (if d ≤ m then c * threeTermRecSeq A B k l (m - d) else 0) * t ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [not_le.mpr (Finset.mem_range.mp hm)]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right d i), Nat.add_sub_cancel_left, pow_add]
    ring
  rw [hshift B l hNl, hshift A k hNk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single 0]
  · simp [show ¬ l ≤ 0 by omega, show ¬ k ≤ 0 by omega]
  · intro m _ hm0
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [← add_mul, ← add_mul]
    suffices threeTermRecSeq A B k l m +
        (if l ≤ m then B * threeTermRecSeq A B k l (m - l) else 0) +
        (if k ≤ m then A * threeTermRecSeq A B k l (m - k) else 0) = 0 by
      rw [this, zero_mul]
    by_cases hlm : l ≤ m <;> by_cases hkm : k ≤ m
    · simp only [hlm, ↓reduceIte, hkm, threeTermRecSeq_of_le hl hk hlm hkm]
      abel
    · simp [hlm, hkm, threeTermRecSeq_of_le_of_lt hl hlm (not_le.mp hkm)]
    · have hrec : threeTermRecSeq A B k l m = -(A * threeTermRecSeq A B k l (m - k)) := by
        cases m with
        | zero => omega
        | succ n =>
            rw [threeTermRecSeq_succ, ite_eq_right (show ¬ (0 < l ∧ l ≤ n + 1) by omega),
              ite_eq_left ⟨hk, hkm⟩, neg_zero, zero_sub]
      simp [hlm, hkm, hrec]
    · simp [hlm, hkm, threeTermRecSeq_of_pos_of_lt hmpos (not_le.mp hlm) (not_le.mp hkm)]
  · exact fun hm ↦ (hm (Finset.mem_range.mpr (hk.trans hNk))).elim

/-- Whenever the complex series `∑' n, threeTermRecSeq A B k l n * t ^ n` is summable (`1 ≤ k`,
`1 ≤ l`), its value satisfies `(1 + B * t ^ l + A * t ^ k) * (∑' n, ...) = 1`. -/
theorem threeTermDenom_mul_tsum_eq_one {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hs : Summable (fun n ↦ threeTermRecSeq A B k l n * t ^ n)) :
    (1 + B * t ^ l + A * t ^ k) * (∑' n, threeTermRecSeq A B k l n * t ^ n) = 1 := by
  let u : ℕ → ℂ := fun n ↦ threeTermRecSeq A B k l n * t ^ n
  let σ : ℂ := ∑' n, u n
  have hσ : HasSum u σ := hs.hasSum
  let N : ℕ := max k l
  have hNk : k ≤ N := le_max_left k l
  have hNl : l ≤ N := le_max_right k l
  have h0 : HasSum (fun n ↦ u (n + N)) (σ - ∑ i ∈ Finset.range N, u i) :=
    (hasSum_nat_add_iff' N).mpr hσ
  have hl_sum : HasSum (fun n ↦ (B * t ^ l) * u (n + (N - l)))
      ((B * t ^ l) * (σ - ∑ i ∈ Finset.range (N - l), u i)) :=
    ((hasSum_nat_add_iff' (N - l)).mpr hσ).mul_left (B * t ^ l)
  have hk_sum : HasSum (fun n ↦ (A * t ^ k) * u (n + (N - k)))
      ((A * t ^ k) * (σ - ∑ i ∈ Finset.range (N - k), u i)) :=
    ((hasSum_nat_add_iff' (N - k)).mpr hσ).mul_left (A * t ^ k)
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ))
      ((σ - ∑ i ∈ Finset.range N, u i) +
        (B * t ^ l) * (σ - ∑ i ∈ Finset.range (N - l), u i) +
        (A * t ^ k) * (σ - ∑ i ∈ Finset.range (N - k), u i)) := by
    refine ((h0.add hl_sum).add hk_sum).congr_fun fun n ↦ ?_
    have hrec := threeTermRecSeq_add_recurrence' A B hl hk
      (by omega : l ≤ n + N) (by omega : k ≤ n + N)
    have hpow_l : t ^ l * t ^ (n + N - l) = t ^ (n + N) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : l ≤ n + N)]
    have hpow_k : t ^ k * t ^ (n + N - k) = t ^ (n + N) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n + N)]
    dsimp only [u]
    rw [show n + (N - l) = n + N - l by omega, show n + (N - k) = n + N - k by omega]
    symm
    calc threeTermRecSeq A B k l (n + N) * t ^ (n + N) +
            (B * t ^ l) * (threeTermRecSeq A B k l (n + N - l) * t ^ (n + N - l)) +
            (A * t ^ k) * (threeTermRecSeq A B k l (n + N - k) * t ^ (n + N - k))
        = threeTermRecSeq A B k l (n + N) * t ^ (n + N) +
            B * threeTermRecSeq A B k l (n + N - l) * (t ^ l * t ^ (n + N - l)) +
            A * threeTermRecSeq A B k l (n + N - k) * (t ^ k * t ^ (n + N - k)) := by ring
      _ = (threeTermRecSeq A B k l (n + N) + B * threeTermRecSeq A B k l (n + N - l) +
            A * threeTermRecSeq A B k l (n + N - k)) * t ^ (n + N) := by
          rw [hpow_l, hpow_k]; ring
      _ = 0 := by rw [hrec, zero_mul]
  have hsum_eq := hzero.unique hasSum_zero
  have hfin := finite_threeTermRecSeq_sum_eq_one A B t hk hl hNk hNl
  change (1 + B * t ^ l + A * t ^ k) * σ = 1
  calc (1 + B * t ^ l + A * t ^ k) * σ
      = ((σ - ∑ i ∈ Finset.range N, u i) +
          (B * t ^ l) * (σ - ∑ i ∈ Finset.range (N - l), u i) +
          (A * t ^ k) * (σ - ∑ i ∈ Finset.range (N - k), u i)) +
          ((∑ i ∈ Finset.range N, u i) + (B * t ^ l) * (∑ i ∈ Finset.range (N - l), u i) +
            (A * t ^ k) * (∑ i ∈ Finset.range (N - k), u i)) := by ring
    _ = 0 + 1 := by rw [hsum_eq, hfin]
    _ = 1 := zero_add 1

/-- Summability of `∑' n, threeTermRecSeq A B k l n * t ^ n` forces
`1 + B * t ^ l + A * t ^ k ≠ 0`. -/
theorem threeTermDenom_ne_zero_of_summable {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hs : Summable (fun n ↦ threeTermRecSeq A B k l n * t ^ n)) :
    1 + B * t ^ l + A * t ^ k ≠ 0 := by
  intro h0
  have h := threeTermDenom_mul_tsum_eq_one hk hl hs
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- **Analytic generating-function identity (general summable form)**: whenever `1 ≤ k`, `1 ≤ l`,
and `∑' n, threeTermRecSeq A B k l n * t ^ n` is summable, its sum equals
`1 / (1 + B * t ^ l + A * t ^ k)`. -/
theorem hasSum_threeTermRecSeq_of_summable {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hs : Summable (fun n ↦ threeTermRecSeq A B k l n * t ^ n)) :
    HasSum (fun n ↦ threeTermRecSeq A B k l n * t ^ n) (1 / (1 + B * t ^ l + A * t ^ k)) := by
  have hne := threeTermDenom_ne_zero_of_summable hk hl hs
  have hmul := threeTermDenom_mul_tsum_eq_one hk hl hs
  have hval : (∑' n, threeTermRecSeq A B k l n * t ^ n) = 1 / (1 + B * t ^ l + A * t ^ k) :=
    eq_div_of_mul_eq hne (by rwa [mul_comm])
  rw [← hval]
  exact hs.hasSum

/-- Geometric growth bound inside the disk `‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1`. -/
theorem norm_threeTermRecSeq_mul_pow_le {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hM : ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1) (n : ℕ) :
    ‖threeTermRecSeq A B k l n * t ^ n‖ ≤ (‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k) ^ (n / max k l) := by
  let M : ℝ := ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k
  let K : ℕ := max k l
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 := hM.le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          have hkK : k ≤ K := le_max_left k l
          have hlK : l ≤ K := le_max_right k l
          have hq : ∀ {d : ℕ}, 1 ≤ d → d ≤ K → d ≤ m + 1 →
              M ^ ((m + 1 - d) / K) ≤ M ^ ((m + 1) / K - 1) := by
            intro d hd hdK hdm
            by_cases hdiv : (m + 1) / K = 0
            · rw [hdiv, Nat.zero_sub, pow_zero]
              exact pow_le_one₀ hM0 hM1
            · have hsub_le : ((m + 1) / K - 1) * K ≤ m + 1 - d := by
                have h1 : (m + 1) / K * K ≤ m + 1 := Nat.div_mul_le_self (m + 1) K
                have h2 : ((m + 1) / K - 1) * K + K = (m + 1) / K * K := by
                  rw [← Nat.succ_mul, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel (Nat.pos_of_ne_zero hdiv)]
                omega
              exact pow_le_pow_of_le_one hM0 hM1
                ((Nat.le_div_iff_mul_le (le_trans hk hkK)).mpr hsub_le)
          have hterm : ∀ {d : ℕ} {C : ℂ}, 1 ≤ d → d ≤ K →
              ‖(if 0 < d ∧ d ≤ m + 1 then C * threeTermRecSeq A B k l (m + 1 - d) else 0) *
                t ^ (m + 1)‖ ≤ ‖C‖ * ‖t‖ ^ d * M ^ ((m + 1) / K - 1) := by
            intro d C hd hdK
            split_ifs with hd'
            · have hpow : t ^ (m + 1) = t ^ d * t ^ (m + 1 - d) := by
                rw [← pow_add, Nat.add_sub_cancel' hd'.2]
              rw [hpow, mul_assoc, mul_left_comm (threeTermRecSeq A B k l (m + 1 - d)),
                ← mul_assoc C, norm_mul, norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left
                ((ih (m + 1 - d) (by omega)).trans (hq hd hdK hd'.2)) (by positivity)
            · simp only [zero_mul, norm_zero]
              positivity
          rw [threeTermRecSeq_succ, sub_mul, neg_mul]
          have htri :
              ‖-((if 0 < l ∧ l ≤ m + 1 then B * threeTermRecSeq A B k l (m + 1 - l) else 0) *
                  t ^ (m + 1)) -
                (if 0 < k ∧ k ≤ m + 1 then A * threeTermRecSeq A B k l (m + 1 - k) else 0) *
                  t ^ (m + 1)‖ ≤ M * M ^ ((m + 1) / K - 1) := by
            calc _ ≤ ‖-((if 0 < l ∧ l ≤ m + 1 then
                    B * threeTermRecSeq A B k l (m + 1 - l) else 0) * t ^ (m + 1))‖ +
                  ‖(if 0 < k ∧ k ≤ m + 1 then
                    A * threeTermRecSeq A B k l (m + 1 - k) else 0) * t ^ (m + 1)‖ :=
                  norm_sub_le _ _
              _ = ‖(if 0 < l ∧ l ≤ m + 1 then
                    B * threeTermRecSeq A B k l (m + 1 - l) else 0) * t ^ (m + 1)‖ +
                  ‖(if 0 < k ∧ k ≤ m + 1 then
                    A * threeTermRecSeq A B k l (m + 1 - k) else 0) * t ^ (m + 1)‖ := by
                  rw [norm_neg]
              _ ≤ ‖B‖ * ‖t‖ ^ l * M ^ ((m + 1) / K - 1) +
                    ‖A‖ * ‖t‖ ^ k * M ^ ((m + 1) / K - 1) :=
                  add_le_add (hterm hl hlK) (hterm hk hkK)
              _ = M * M ^ ((m + 1) / K - 1) := by ring
          by_cases hdiv : (m + 1) / K = 0
          · rw [hdiv, pow_zero]
            rw [hdiv, Nat.zero_sub, pow_zero, mul_one] at htri
            exact htri.trans hM1
          · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hdiv)] at htri
            exact htri

private lemma sum_range_mul_div_eq {M : ℝ} (K : ℕ) (hK : 1 ≤ K) (m : ℕ) :
    (∑ n ∈ Finset.range (m * K), M ^ (n / K)) = (K : ℝ) * ∑ q ∈ Finset.range m, M ^ q := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : (∑ i ∈ Finset.range K, M ^ ((m * K + i) / K)) =
          ∑ _ ∈ Finset.range K, M ^ m := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiK : i < K := Finset.mem_range.mp hi
        rw [add_comm, Nat.add_mul_div_right i m (by omega), Nat.div_eq_of_lt hiK, zero_add]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Summability of `fun n ↦ threeTermRecSeq A B k l n * t ^ n` whenever `1 ≤ k`, `1 ≤ l`, and
`‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1`. -/
theorem summable_threeTermRecSeq_mul_pow {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hM : ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1) :
    Summable (fun n ↦ threeTermRecSeq A B k l n * t ^ n) := by
  let M : ℝ := ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k
  let K : ℕ := max k l
  have hK : 1 ≤ K := hk.trans (le_max_left k l)
  have hM0 : 0 ≤ M := by positivity
  have hmaj : Summable (fun n ↦ M ^ (n / K)) := by
    refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hM0 _) (c := (K : ℝ) * (1 - M)⁻¹) ?_
    intro m
    have hsub : Finset.range m ⊆ Finset.range (m * K) :=
      Finset.range_mono (Nat.le_mul_of_pos_right m hK)
    have hle1 : (∑ n ∈ Finset.range m, M ^ (n / K)) ≤
        ∑ n ∈ Finset.range (m * K), M ^ (n / K) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hM0 _
    rw [sum_range_mul_div_eq K hK m] at hle1
    have hgeom : ∑ q ∈ Finset.range m, M ^ q ≤ (1 - M)⁻¹ := by
      have h1M : 0 < 1 - M := sub_pos.mpr hM
      rw [← one_div, le_div_iff₀ h1M]
      have hgs := geom_sum_mul_neg M m
      linarith [pow_nonneg hM0 m]
    exact hle1.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg K))
  exact hmaj.of_norm_bounded fun n ↦ norm_threeTermRecSeq_mul_pow_le hk hl hM n

/-- **Analytic generating-function identity on the convergence domain**: for `1 ≤ k`, `1 ≤ l`,
and `‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1`,
`HasSum (fun n ↦ threeTermRecSeq A B k l n * t ^ n) (1 / (1 + B * t ^ l + A * t ^ k))`. -/
theorem hasSum_threeTermRecSeq {A B t : ℂ} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hM : ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k < 1) :
    HasSum (fun n ↦ threeTermRecSeq A B k l n * t ^ n) (1 / (1 + B * t ^ l + A * t ^ k)) :=
  hasSum_threeTermRecSeq_of_summable hk hl (summable_threeTermRecSeq_mul_pow hk hl hM)

/-- Existence of a positive convergence radius `r > 0` on which `∑' n, P_n * t ^ n` converges to
`1 / (1 + B * t ^ l + A * t ^ k)`. -/
theorem exists_radius_pos_hasSum_threeTermRecSeq (A B : ℂ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n ↦ threeTermRecSeq A B k l n * t ^ n) (1 / (1 + B * t ^ l + A * t ^ k)) := by
  let D : ℝ := 1 + ‖B‖ + ‖A‖
  have hD : 1 ≤ D := by
    have : 0 ≤ ‖B‖ + ‖A‖ := by positivity
    linarith
  let r : ℝ := (2 * D)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 1 / 2 := by
    rw [show r = 1 / (2 * D) by rw [one_div]]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨r, hr_pos, fun t ht ↦ hasSum_threeTermRecSeq hk hl ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at ht
  have ht1 : ‖t‖ ≤ 1 := ht.le.trans (hr_le.trans (by norm_num))
  have htl : ‖t‖ ^ l ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg t) ht1 (by omega)
  have htk : ‖t‖ ^ k ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg t) ht1 (by omega)
  have hle : ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k ≤ D * ‖t‖ := by
    calc ‖B‖ * ‖t‖ ^ l + ‖A‖ * ‖t‖ ^ k
        ≤ ‖B‖ * ‖t‖ + ‖A‖ * ‖t‖ :=
          add_le_add (mul_le_mul_of_nonneg_left htl (norm_nonneg B))
            (mul_le_mul_of_nonneg_left htk (norm_nonneg A))
      _ = (‖B‖ + ‖A‖) * ‖t‖ := by ring
      _ ≤ D * ‖t‖ := by gcongr; linarith
  have hlt : D * ‖t‖ < D * r := mul_lt_mul_of_pos_left ht (by linarith)
  have hDr : D * r = 1 / 2 := by dsimp only [r]; field_simp
  linarith

/-- Polynomial-coefficient version of `Polynomial.hasSum_threeTermRecSeq` at any point `z : ℂ`. -/
theorem hasSum_threeTermRecSeq_eval (A B : ℂ[X]) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n ↦ (threeTermRecSeq A B k l n).eval z * t ^ n)
        (1 / (1 + B.eval z * t ^ l + A.eval z * t ^ k)) := by
  simpa [threeTermRecSeq_eval] using
    exists_radius_pos_hasSum_threeTermRecSeq (A.eval z) (B.eval z) hk hl

end ConvergentComplexSeries

end GeneratingFunction

section Conjectures

/-- **Length-`k` Tran conjecture** (Tran, *J. Math. Anal. Appl.* 410 (2014), Conjecture 6): for all
`A, B : ℂ[X]` and `n : ℕ`, every zero `z : ℂ` of `P_n` (generated by
`P_n + B P_{n - 1} + A P_{n - k} = 0` with `P_0 = 1`) that is not a zero of `A` satisfies
`(B(z)^k / A(z)).im = 0` and `0 ≤ (-1)^k * (B(z)^k / A(z)).re ≤ k^k / (k - 1)^(k - 1)`. -/
@[expose]
def TranConjectureAt (k : ℕ) : Prop :=
  ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
    (threeTermRecSeq A B k 1 n).IsRoot z → A.eval z ≠ 0 →
      (B.eval z ^ k / A.eval z).im = 0 ∧
        0 ≤ (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ∧
        (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ≤ (k : ℝ) ^ k / (k - 1 : ℝ) ^ (k - 1)

/-- Unfolding characterization of `Polynomial.TranConjectureAt`. -/
theorem tranConjectureAt_def (k : ℕ) :
    TranConjectureAt k ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        (threeTermRecSeq A B k 1 n).IsRoot z → A.eval z ≠ 0 →
          (B.eval z ^ k / A.eval z).im = 0 ∧
            0 ≤ (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ∧
            (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ≤
              (k : ℝ) ^ k / (k - 1 : ℝ) ^ (k - 1) :=
  Iff.rfl

/-- **Tran's conjecture** for all lengths `k ≥ 2`. -/
@[expose]
def TranConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → TranConjectureAt k

/-- Unfolding characterization of `Polynomial.TranConjecture`. -/
theorem tranConjecture_def :
    TranConjecture ↔ ∀ k : ℕ, 2 ≤ k → TranConjectureAt k :=
  Iff.rfl

/-- **Tran's open conjecture** in the remaining open range `k ≥ 6` (Tran settled `2 ≤ k ≤ 5`). -/
@[expose]
def TranConjectureFromSix : Prop :=
  ∀ k : ℕ, 6 ≤ k → TranConjectureAt k

/-- Unfolding characterization of `Polynomial.TranConjectureFromSix`. -/
theorem tranConjectureFromSix_def :
    TranConjectureFromSix ↔ ∀ k : ℕ, 6 ≤ k → TranConjectureAt k :=
  Iff.rfl

/-- `Polynomial.TranConjecture` implies `Polynomial.TranConjectureFromSix`. -/
theorem TranConjecture.tranConjectureFromSix (h : TranConjecture) : TranConjectureFromSix :=
  fun k hk ↦ h k (by omega)

/-- **`(k, l)` Shapiro three-term conjecture** (Shapiro; see Ndikubwayo 2019): for all
`A, B : ℂ[X]` and `n : ℕ` with `threeTermRecSeq A B k l n ≠ 0`, every zero `z : ℂ` of `P_n`
satisfying `A.eval z ≠ 0` and `B.eval z ≠ 0` lies on the real algebraic curve
`(B(z)^k / A(z)^l).im = 0`. -/
@[expose]
def ShapiroThreeTermConjectureAt (k l : ℕ) : Prop :=
  ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
    threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
      A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0

/-- Unfolding characterization of `Polynomial.ShapiroThreeTermConjectureAt`. -/
theorem shapiroThreeTermConjectureAt_def (k l : ℕ) :
    ShapiroThreeTermConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0 :=
  Iff.rfl

/-- Equivalence of `Polynomial.ShapiroThreeTermConjectureAt` with its `Polynomial.rootSet`
formulation. -/
theorem shapiroThreeTermConjectureAt_iff_rootSet (k l : ℕ) :
    ShapiroThreeTermConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        z ∈ (threeTermRecSeq A B k l n).rootSet ℂ →
          A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0 := by
  simp only [shapiroThreeTermConjectureAt_def, mem_rootSet, coe_aeval_eq_eval, ne_eq, IsRoot.def]
  exact ⟨fun h A B n z ⟨hP, hz⟩ hA hB ↦ h A B n z hP hz hA hB,
    fun h A B n z hP hz hA hB ↦ h A B n z ⟨hP, hz⟩ hA hB⟩

/-- **Shapiro's three-term conjecture** across all coprime pairs `1 ≤ l < k`. -/
@[expose]
def ShapiroThreeTermConjecture : Prop :=
  ∀ k l : ℕ, 1 ≤ l → l < k → Nat.Coprime k l → ShapiroThreeTermConjectureAt k l

/-- Unfolding characterization of `Polynomial.ShapiroThreeTermConjecture`. -/
theorem shapiroThreeTermConjecture_def :
    ShapiroThreeTermConjecture ↔
      ∀ k l : ℕ, 1 ≤ l → l < k → Nat.Coprime k l → ShapiroThreeTermConjectureAt k l :=
  Iff.rfl

/-- Tran's conjecture at length `k` implies Shapiro's conjecture at `(k, 1)`. -/
theorem TranConjectureAt.shapiroThreeTermConjectureAt {k : ℕ} (h : TranConjectureAt k) :
    ShapiroThreeTermConjectureAt k 1 := by
  intro A B n z _ hz hAz _
  simpa using (h A B n z hz hAz).1

/-- **`(k, l)` Ndikubwayo sign conjecture** (Ndikubwayo 2019): for `2 ≤ l < k` coprime, every
zero `z` of a nonzero polynomial `threeTermRecSeq A B k l n` with `A.eval z ≠ 0` and
`B.eval z ≠ 0` satisfies `(B(z)^k / A(z)^l).im = 0` together with the real-part sign condition
determined by the parities of `k` and `l`. -/
def NdikubwayoSignConjectureAt (k l : ℕ) : Prop :=
  ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
    threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
      A.eval z ≠ 0 → B.eval z ≠ 0 →
        (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
          (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
          (Odd k →
            if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
            else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re)

/-- Unfolding characterization of `Polynomial.NdikubwayoSignConjectureAt`. -/
theorem ndikubwayoSignConjectureAt_def (k l : ℕ) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k →
                if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
                else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) :=
  Iff.rfl

/-- Equivalence of `Polynomial.NdikubwayoSignConjectureAt` with its `Polynomial.rootSet`
formulation. -/
theorem ndikubwayoSignConjectureAt_iff_rootSet (k l : ℕ) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        z ∈ (threeTermRecSeq A B k l n).rootSet ℂ →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k →
                if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
                else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) := by
  simp only [ndikubwayoSignConjectureAt_def, mem_rootSet, coe_aeval_eq_eval, ne_eq, IsRoot.def]
  exact ⟨fun h A B n z ⟨hP, hz⟩ hA hB ↦ h A B n z hP hz hA hB,
    fun h A B n z hP hz hA hB ↦ h A B n z ⟨hP, hz⟩ hA hB⟩

/-- Ndikubwayo's sign conjecture at `(k, l)` strengthens Shapiro's curve conjecture at `(k, l)`. -/
theorem NdikubwayoSignConjectureAt.shapiroThreeTermConjectureAt {k l : ℕ}
    (h : NdikubwayoSignConjectureAt k l) : ShapiroThreeTermConjectureAt k l :=
  fun A B n z hP hz hA hB ↦ (h A B n z hP hz hA hB).1

/-- **Ndikubwayo's sign conjecture** across all coprime pairs `2 ≤ l < k`. -/
def NdikubwayoSignConjecture : Prop :=
  ∀ k l : ℕ, 2 ≤ l → l < k → Nat.Coprime k l → NdikubwayoSignConjectureAt k l

/-- Unfolding characterization of `Polynomial.NdikubwayoSignConjecture`. -/
theorem ndikubwayoSignConjecture_def :
    NdikubwayoSignConjecture ↔
      ∀ k l : ℕ, 2 ≤ l → l < k → Nat.Coprime k l → NdikubwayoSignConjectureAt k l :=
  Iff.rfl

/-- For `k ≥ 2`, `TranConjectureAt k` is equivalent to its restriction to nonzero polynomials
`threeTermRecSeq A B k 1 n ≠ 0`. -/
theorem tranConjectureAt_iff_nonzero {k : ℕ} (hk : 2 ≤ k) :
    TranConjectureAt k ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        threeTermRecSeq A B k 1 n ≠ 0 → (threeTermRecSeq A B k 1 n).IsRoot z → A.eval z ≠ 0 →
          (B.eval z ^ k / A.eval z).im = 0 ∧
            0 ≤ (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ∧
            (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ≤
              (k : ℝ) ^ k / (k - 1 : ℝ) ^ (k - 1) := by
  constructor
  · exact fun h A B n z _ hz hAz ↦ h A B n z hz hAz
  · intro h A B n z hz hAz
    by_cases hBz : B.eval z = 0
    · have h0 : B.eval z ^ k / A.eval z = 0 := by
        rw [hBz, zero_pow (by omega), zero_div]
      rw [h0]
      refine ⟨by simp, by simp, ?_⟩
      simp only [Complex.zero_re, mul_zero]
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      positivity
    · let A' : ℂ[X] := X + C (A.eval z - z)
      let B' : ℂ[X] := C (B.eval z)
      have hA'z : A'.eval z = A.eval z := by simp [A']
      have hB'z : B'.eval z = B.eval z := by simp [B']
      have hmem : n ∈ AddSubmonoid.closure ({k, 1} : Set ℕ) :=
        mem_closure_pair_iff.mpr ⟨n, 0, by simp⟩
      have hP' : threeTermRecSeq A' B' k 1 n ≠ 0 :=
        threeTermRecSeq_X_add_C_ne_zero (by omega) le_rfl hmem (A.eval z - z) hBz
      have hz' : (threeTermRecSeq A' B' k 1 n).IsRoot z := by
        rw [IsRoot.def, threeTermRecSeq_eval, hA'z, hB'z]
        simpa [IsRoot.def, threeTermRecSeq_eval] using hz
      simpa [hA'z, hB'z] using h A' B' n z hP' hz' (hA'z.symm ▸ hAz)

/-- For any `1 ≤ k` and `1 ≤ l`, `ShapiroThreeTermConjectureAt k l` (requiring `P_n ≠ 0`) is
equivalent to requiring `n ∈ AddSubmonoid.closure {k, l}` instead. -/
theorem shapiroThreeTermConjectureAt_iff_mem_closure {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ShapiroThreeTermConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0 := by
  constructor
  · intro h A B n z hn hz hAz hBz
    let A' : ℂ[X] := X + C (A.eval z - z)
    let B' : ℂ[X] := C (B.eval z)
    have hA'z : A'.eval z = A.eval z := by simp [A']
    have hB'z : B'.eval z = B.eval z := by simp [B']
    have hP' : threeTermRecSeq A' B' k l n ≠ 0 :=
      threeTermRecSeq_X_add_C_ne_zero hk hl hn (A.eval z - z) hBz
    have hz' : (threeTermRecSeq A' B' k l n).IsRoot z := by
      rw [IsRoot.def, threeTermRecSeq_eval, hA'z, hB'z]
      simpa [IsRoot.def, threeTermRecSeq_eval] using hz
    simpa [hA'z, hB'z] using h A' B' n z hP' hz' (hA'z.symm ▸ hAz) (hB'z.symm ▸ hBz)
  · intro h A B n z hP hz hAz hBz
    have hn : n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) := by
      by_contra hnot
      exact hP (threeTermRecSeq_eq_zero_of_notMem_closure A B hnot)
    exact h A B n z hn hz hAz hBz

/-- For any `1 ≤ k` and `1 ≤ l`, `NdikubwayoSignConjectureAt k l` (requiring `P_n ≠ 0`) is
equivalent to requiring `n ∈ AddSubmonoid.closure {k, l}` instead. -/
theorem ndikubwayoSignConjectureAt_iff_mem_closure {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k →
                if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
                else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) := by
  constructor
  · intro h A B n z hn hz hAz hBz
    let A' : ℂ[X] := X + C (A.eval z - z)
    let B' : ℂ[X] := C (B.eval z)
    have hA'z : A'.eval z = A.eval z := by simp [A']
    have hB'z : B'.eval z = B.eval z := by simp [B']
    have hP' : threeTermRecSeq A' B' k l n ≠ 0 :=
      threeTermRecSeq_X_add_C_ne_zero hk hl hn (A.eval z - z) hBz
    have hz' : (threeTermRecSeq A' B' k l n).IsRoot z := by
      rw [IsRoot.def, threeTermRecSeq_eval, hA'z, hB'z]
      simpa [IsRoot.def, threeTermRecSeq_eval] using hz
    simpa [hA'z, hB'z] using h A' B' n z hP' hz' (hA'z.symm ▸ hAz) (hB'z.symm ▸ hBz)
  · intro h A B n z hP hz hAz hBz
    have hn : n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) := by
      by_contra hnot
      exact hP (threeTermRecSeq_eq_zero_of_notMem_closure A B hnot)
    exact h A B n z hn hz hAz hBz

end Conjectures

section Unconditional

/-- `P_0 = 1` has no complex roots for any choice of `A, B, k, l`. -/
theorem not_isRoot_threeTermRecSeq_zero (A B : ℂ[X]) (k l : ℕ) (z : ℂ) :
    ¬ (threeTermRecSeq A B k l 0).IsRoot z := by
  simp [IsRoot.def]

/-- When `l = 1` and `1 ≤ n < k`, every root of `threeTermRecSeq A B k 1 n` is a root of `B`. -/
theorem isRoot_threeTermRecSeq_one_of_lt_iff {A B : ℂ[X]} {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n < k)
    (z : ℂ) : (threeTermRecSeq A B k 1 n).IsRoot z ↔ B.eval z = 0 := by
  rw [IsRoot.def, threeTermRecSeq_one_of_lt A B hnk, eval_pow, eval_neg,
    pow_eq_zero_iff (by omega), neg_eq_zero]

/-- **Necessity of the non-vanishing / numerical-semigroup hypothesis for `2 ≤ l < k`**: for every
pair `(k, l)` with `2 ≤ l < k`, `P_1 = 0` identically, yielding nonconstant linear polynomials
`A, B : ℂ[X]` and `z : ℂ` with `P_1(z) = 0`, `A(z) ≠ 0`, `B(z) ≠ 0`, and
`(B(z)^k / A(z)^l).im ≠ 0`. -/
theorem exists_counterexample_at_one_of_two_le {k l : ℕ} (hl : 2 ≤ l) (hlk : l < k) :
    ∃ (A B : ℂ[X]) (z : ℂ),
      (threeTermRecSeq A B k l 1).IsRoot z ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0 ∧
        (B.eval z ^ k / A.eval z ^ l).im ≠ 0 := by
  have hk : 2 ≤ k := by omega
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ)))
  let A : ℂ[X] := X + C 1
  let B : ℂ[X] := X + C ω
  refine ⟨A, B, 0, ?_, ?_, ?_, ?_⟩
  · rw [IsRoot.def, threeTermRecSeq_one_of_two_le_two_le A B hk hl, eval_zero]
  · simp [A]
  · simp [B, ω, Complex.exp_ne_zero]
  · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA0 : A.eval 0 = 1 := by simp [A]
    have hB0 : B.eval 0 = ω := by simp [B]
    have hωk : ω ^ k = Complex.I := by
      dsimp only [ω]
      rw [← Complex.exp_natCast_mul]
      have harg : (k : ℂ) * (Complex.I * Real.pi / (2 * (k : ℂ))) = Complex.I * (Real.pi / 2) := by
        field_simp [hk0]
      rw [harg, mul_comm Complex.I _, Complex.exp_pi_div_two_mul_I]
    rw [hA0, hB0, hωk, one_pow, div_one]
    simp

/-- **Unconditional Tran conjecture in length `1`**: `Polynomial.TranConjectureAt 1`. -/
theorem tranConjectureAt_one : TranConjectureAt 1 := by
  intro A B n z hz hAz
  have hP1 : ∀ m : ℕ, threeTermRecSeq (A.eval z) (B.eval z) 1 1 m =
      (-(A.eval z + B.eval z)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [threeTermRecSeq_of_le le_rfl le_rfl (by omega : 1 ≤ m + 1) (by omega : 1 ≤ m + 1),
          Nat.add_sub_cancel, ih, pow_succ']
        ring
  have hz' : threeTermRecSeq (A.eval z) (B.eval z) 1 1 n = 0 := by
    simpa [IsRoot.def, threeTermRecSeq_eval] using hz
  rw [hP1] at hz'
  cases n with
  | zero => simp at hz'
  | succ m =>
      have hsum : -(A.eval z + B.eval z) = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero m)).mp hz'
      have hB : B.eval z = -A.eval z := by linear_combination -hsum
      have hdiv : B.eval z ^ 1 / A.eval z = -1 := by
        rw [pow_one, hB, neg_div, div_self hAz]
      rw [hdiv]
      norm_num

private lemma two_step_binet_identity {a b r₁ r₂ : ℂ} (hsum : r₁ + r₂ = -b) (hprod : r₁ * r₂ = a)
    (n : ℕ) : (r₁ - r₂) * threeTermRecSeq a b 2 1 n = r₁ ^ (n + 1) - r₂ ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | m
      · simp
      · rw [threeTermRecSeq_one_of_two_le a b le_rfl, ← hsum]
        ring
      · rw [threeTermRecSeq_of_le le_rfl (by norm_num) (by omega) (by omega)]
        simp only [show m + 2 - 1 = m + 1 by omega]
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        calc (r₁ - r₂) * (-(b * threeTermRecSeq a b 2 1 (m + 1)) - a * threeTermRecSeq a b 2 1 m)
            = (-b) * ((r₁ - r₂) * threeTermRecSeq a b 2 1 (m + 1)) -
                a * ((r₁ - r₂) * threeTermRecSeq a b 2 1 m) := by ring
          _ = (r₁ + r₂) * (r₁ ^ (m + 2) - r₂ ^ (m + 2)) -
                (r₁ * r₂) * (r₁ ^ (m + 1) - r₂ ^ (m + 1)) := by rw [hsum, hprod, ih1, ih0]
          _ = r₁ ^ (m + 3) - r₂ ^ (m + 3) := by ring

/-- **Unconditional Tran conjecture in length `2`**: `Polynomial.TranConjectureAt 2` holds under
standard Lean axioms. -/
theorem tranConjectureAt_two : TranConjectureAt 2 := by
  intro A B n z hz hAz
  set a : ℂ := A.eval z
  set b : ℂ := B.eval z
  have hz' : threeTermRecSeq a b 2 1 n = 0 := by
    simpa [IsRoot.def, threeTermRecSeq_eval, a, b] using hz
  let Q : ℂ[X] := X ^ 2 + C b * X + C a
  have hQ_eq' : Q = X ^ 2 + (C b * X + C a) := by simp [Q, add_assoc]
  have hdeg_lt : (C b * X + C a).degree < (X ^ 2 : ℂ[X]).degree := by
    have h1 : (C b * X + C a).degree < ((2 : ℕ) : WithBot ℕ) :=
      (degree_add_le _ _).trans_lt
        (max_lt ((degree_C_mul_X_le b).trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))
    simpa [degree_X_pow] using h1
  have hQ_monic : Q.Monic := by
    rw [hQ_eq']
    exact monic_X_pow_add (by simpa [degree_X_pow] using hdeg_lt)
  have hQ_deg : Q.natDegree = 2 := by
    have hdeg_eq : Q.degree = (2 : ℕ) := by
      rw [hQ_eq', degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
    exact natDegree_eq_of_degree_eq_some hdeg_eq
  have hcard : Q.roots.card = 2 :=
    (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans hQ_deg
  obtain ⟨r₁, r₂, hroots_eq⟩ := Multiset.card_eq_two.mp hcard
  have hQ_eq : Q = (X - C r₁) * (X - C r₂) := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ_monic, hroots_eq]
    simp
  have hsum : r₁ + r₂ = -b := by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hQ_eq
    have hL : Q.coeff 1 = b := by simp [Q]
    have hR : ((X - C r₁) * (X - C r₂)).coeff 1 = -(r₁ + r₂) := by
      have hexp : (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
        simp only [map_add, map_mul]
        ring
      rw [hexp]
      simp
    rw [hL, hR] at h1
    linear_combination h1
  have hprod : r₁ * r₂ = a := by
    have h0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hQ_eq
    have hL : Q.coeff 0 = a := by simp [Q]
    have hR : ((X - C r₁) * (X - C r₂)).coeff 0 = r₁ * r₂ := by simp
    rw [hL, hR] at h0
    exact h0.symm
  have hr₁ : r₁ ≠ 0 := fun h0 ↦ hAz (by rw [← hprod, h0, zero_mul])
  have hr₂ : r₂ ≠ 0 := fun h0 ↦ hAz (by rw [← hprod, h0, mul_zero])
  by_cases hrr : r₁ = r₂
  · have hb_eq : b = -2 * r₁ := by linear_combination hsum + hrr
    have ha_eq : a = r₁ ^ 2 := by rw [← hprod, hrr, sq]
    have hdiv : b ^ 2 / a = 4 := by
      rw [hb_eq, ha_eq]
      field_simp [hr₁]
      ring
    rw [hdiv]
    norm_num
  · have hbin := two_step_binet_identity hsum hprod n
    rw [hz', mul_zero] at hbin
    have hpow : r₁ ^ (n + 1) = r₂ ^ (n + 1) := (sub_eq_zero.mp hbin.symm)
    let u : ℂ := r₁ / r₂
    have hu_pow : u ^ (n + 1) = 1 := by
      dsimp only [u]
      rw [div_pow, hpow, div_self (pow_ne_zero _ hr₂)]
    have hu_norm : ‖u‖ = 1 := by
      have hp : ‖u‖ ^ (n + 1) = 1 := by rw [← norm_pow, hu_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (Nat.succ_ne_zero n)).mp hp
    have hu_inv : u⁻¹ = star u := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    have hdiv : b ^ 2 / a = u + 2 + u⁻¹ := by
      have hb_eq : b = -(r₁ + r₂) := by linear_combination hsum
      rw [hb_eq, ← hprod]
      dsimp only [u]
      field_simp [hr₁, hr₂]
      ring
    have hreal : b ^ 2 / a = ↑(2 * u.re + 2) := by
      rw [hdiv, hu_inv]
      apply Complex.ext
      · simp
        ring
      · simp
    rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
    have hre_abs : |u.re| ≤ 1 := by
      simpa [hu_norm] using Complex.abs_re_le_norm u
    have hre_bounds := abs_le.mp hre_abs
    refine ⟨rfl, ?_, ?_⟩
    · norm_num
      linarith
    · norm_num
      linarith

end Unconditional

end Polynomial
