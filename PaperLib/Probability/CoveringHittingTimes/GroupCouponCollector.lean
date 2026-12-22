module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

import Mathlib.Algebra.Polynomial.Coeff
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Group-Drawing Coupon Collector Distribution and Entropic Subset-Coverage Bounds

When subsets of fixed cardinality $m$ are drawn independently and uniformly without replacement
from a finite universe $S$ of size $s$, the number of distinct elements covered after $T$ draws
within a prescribed $l$-element target subset $A \subseteq S$ follows Stadje's group-drawing
coupon collector distribution.

This module develops four components:

1. **Non-asymptotic binary-entropy upper bound on binomial coefficients**:
   the binomial probability-mass bound
   `ProbabilityTheory.choose_mul_prob_pow_le_one`
   ($\binom{N}{m} p^m (1 - p)^{N - m} \le 1$) and the entropy bound
   `ProbabilityTheory.choose_le_exp_mul_binEntropy`
   ($\binom{N}{m} \le \exp(N \cdot h(m / N))$ for $1 \le N$ and $m \le N$).
2. **Stadje's alternating binomial sum and polynomial inversion identity**:
   the alternating sum `ProbabilityTheory.stadjeGroupProb` (with
   `ProbabilityTheory.stadjeGroupProb_def` and `ProbabilityTheory.stadjeGroupProb_eq_div`), the
   truncated negative-binomial polynomial inversion identity
   `ProbabilityTheory.sum_negOnePow_choose_mul_choose_eq_one`, and its subset-inclusion counting
   corollary `ProbabilityTheory.sum_negOnePow_choose_card_inter_eq_ite`.
3. **Exact group-drawing coupon collector formula**:
   for $T \ge 1$ independent uniform $m$-subset draws from an $s$-element set $S$ and
   $A \subseteq S$ with $|A| = l$ and $n < l$, the probability that
   $|A \cap \bigcup_{t} B_t| \le n$ equals `ProbabilityTheory.stadjeGroupProb n l s T m`
   (`ProbabilityTheory.stadjeGroupProb_eq_prob`), yielding nonnegativity
   (`ProbabilityTheory.stadjeGroupProb_nonneg`), unit upper bound
   (`ProbabilityTheory.stadjeGroupProb_le_one`), immediate-coverage vanishing
   (`ProbabilityTheory.stadjeGroupProb_eq_zero_of_lt`), and threshold monotonicity
   (`ProbabilityTheory.stadjeGroupProb_mono_left`).
4. **Union bounds for $T$-subset coverage and concrete benchmarks**:
   combinatorial and entropic union bounds over all $\binom{N}{T}$ choices of $T$ nodes drawing
   uniform $k$-subsets of $[M]$
   (`ProbabilityTheory.prob_exists_subset_card_biUnion_le_choose` and
   `ProbabilityTheory.prob_exists_subset_card_biUnion_le`), together with exact rational and
   entropic benchmark evaluations at $(M, N, T, k, \mu) = (4, 4, 2, 2, 1)$
   (`ProbabilityTheory.stadjeGroupProb_four_two_two_one_witness` and
   `ProbabilityTheory.groupCouponCollector_benchmark_witness`).

## Main declarations

- `ProbabilityTheory.choose_mul_prob_pow_le_one`,
  `ProbabilityTheory.choose_le_exp_mul_binEntropy`:
  binomial term bound and binary-entropy upper bound $\binom{N}{m} \le \exp(N \cdot h(m / N))$.
- `ProbabilityTheory.stadjeGroupProb`, `ProbabilityTheory.stadjeGroupProb_def`,
  `ProbabilityTheory.stadjeGroupProb_eq_div`:
  Stadje's alternating binomial formula and common-denominator representation.
- `ProbabilityTheory.sum_negOnePow_choose_mul_choose_eq_one`,
  `ProbabilityTheory.sum_negOnePow_choose_card_inter_eq_ite`:
  alternating binomial identity and subset-inclusion indicator expansion.
- `ProbabilityTheory.stadjeGroupProb_eq_prob`, `ProbabilityTheory.stadjeGroupProb_nonneg`,
  `ProbabilityTheory.stadjeGroupProb_le_one`, `ProbabilityTheory.stadjeGroupProb_eq_zero_of_lt`,
  `ProbabilityTheory.stadjeGroupProb_mono_left`:
  exact group-drawing coupon collector law and analytic properties.
- `ProbabilityTheory.prob_exists_subset_card_biUnion_le_choose`,
  `ProbabilityTheory.prob_exists_subset_card_biUnion_le`:
  binomial and entropic union bounds for $T$-subset coverage failure.
- `ProbabilityTheory.stadjeGroupProb_four_two_two_one_witness`,
  `ProbabilityTheory.groupCouponCollector_benchmark_witness`:
  concrete rational and entropic benchmark witnesses.

## References

* Debarnab Mitra, Lev Tauz, Lara Dolecek, *Communication-Efficient LDPC Code Design for Data
  Availability Oracle in Side Blockchains*, arXiv:2105.06004 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Non-asymptotic binary-entropy upper bound on binomial coefficients -/

section BinomialEntropyBound

/-- For `m ≤ N` and `p ∈ [0, 1]`, the binomial probability mass
`(N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)` is at most `1`. -/
theorem choose_mul_prob_pow_le_one (N m : ℕ) (hm : m ≤ N) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) ≤ 1 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc
    (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)
      = p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ) := by ring
    _ ≤ ∑ j ∈ Finset.range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ))
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
    _ = 1 := by simp

/-- Non-asymptotic binary-entropy upper bound on binomial coefficients: for `1 ≤ N` and `m ≤ N`,
`(N.choose m : ℝ) ≤ Real.exp (N * Real.binEntropy ((m : ℝ) / N))`. -/
theorem choose_le_exp_mul_binEntropy (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    (N.choose m : ℝ) ≤ Real.exp (N * Real.binEntropy ((m : ℝ) / N)) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp
  rcases eq_or_lt_of_le hm with rfl | hmN
  · simp [div_self hN_pos.ne']
  set p : ℝ := (m : ℝ) / N
  have hp_pos : 0 < p := by positivity
  have hp_lt : p < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hmN)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  have hterm := choose_mul_prob_pow_le_one N m hm p hp_pos.le hp_lt.le
  have hNp : (N : ℝ) * p = m := mul_div_cancel₀ (m : ℝ) hN_pos.ne'
  have hN1p : (N : ℝ) * (1 - p) = ((N - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, mul_sub, mul_one, hNp]
  have hexp : Real.exp (-(N * Real.binEntropy p)) = p ^ m * (1 - p) ^ (N - m) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have harg : -((N : ℝ) * (Real.negMulLog p + Real.negMulLog (1 - p))) =
        (m : ℝ) * Real.log p + ((N - m : ℕ) : ℝ) * Real.log (1 - p) := by
      simp only [Real.negMulLog_def]
      rw [← hNp, ← hN1p]
      ring
    rw [harg, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul,
      Real.exp_log hp_pos, Real.exp_log h1p_pos]
  rw [mul_assoc, ← hexp, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hterm
  exact hterm

end BinomialEntropyBound

/-! ### Stadje's alternating binomial sum and polynomial inversion identity -/

section AlternatingBinomialIdentity

/-- Stadje's alternating binomial sum for the probability that `T` independent uniform draws of
`m`-element subsets from an `s`-element universe cover at most `n` elements of a fixed
`l`-element target subset. -/
def stadjeGroupProb (n l s T m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ (n - j) * (l.choose j : ℝ) * ((l - j - 1).choose (l - n - 1) : ℝ) *
      (((s - l + j).choose m : ℝ) / (s.choose m : ℝ)) ^ T

/-- Definitional expansion of `stadjeGroupProb`. -/
theorem stadjeGroupProb_def (n l s T m : ℕ) :
    stadjeGroupProb n l s T m =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (l.choose j : ℝ) * ((l - j - 1).choose (l - n - 1) : ℝ) *
          (((s - l + j).choose m : ℝ) / (s.choose m : ℝ)) ^ T := rfl

/-- Common-denominator representation of `stadjeGroupProb`, factoring out
`1 / (s.choose m : ℝ) ^ T`. -/
theorem stadjeGroupProb_eq_div (n l s T m : ℕ) :
    stadjeGroupProb n l s T m =
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (l.choose j : ℝ) * ((l - j - 1).choose (l - n - 1) : ℝ) *
          ((s - l + j).choose m : ℝ) ^ T) / (s.choose m : ℝ) ^ T := by
  rw [stadjeGroupProb_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_pow, mul_div_assoc']

private def negBinTruncPoly (r d : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C ((-1 : ℤ) ^ k * ((k + d).choose d : ℤ)) * Polynomial.X ^ k

private lemma one_add_X_mul_negBinTruncPoly_succ (r d : ℕ) :
    (1 + Polynomial.X) * negBinTruncPoly r (d + 1) =
      negBinTruncPoly r d +
        Polynomial.X ^ (r + 1) *
          Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)) := by
  rw [add_mul, one_mul]
  have h1 : negBinTruncPoly r (d + 1) =
      (∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * ((k + 1 + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) + 1 := by
    rw [negBinTruncPoly, Finset.sum_range_succ']
    simp
  have h2 : Polynomial.X * negBinTruncPoly r (d + 1) =
      (∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ k * ((k + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) +
        Polynomial.X ^ (r + 1) *
          Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)) := by
    rw [negBinTruncPoly, Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_comm Polynomial.X, mul_assoc, ← pow_succ']
    · rw [← mul_assoc, mul_comm Polynomial.X, mul_assoc, ← pow_succ', mul_comm, add_assoc r d 1]
  nth_rw 1 [h1]
  rw [h2]
  have hcomb :
      (∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * ((k + 1 + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) +
      (∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ k * ((k + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) =
      ∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * ((k + 1 + d).choose d : ℤ)) *
          Polynomial.X ^ (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpas : ((k + 1 + (d + 1)).choose (d + 1) : ℤ) =
        ((k + 1 + d).choose d : ℤ) + ((k + 1 + d).choose (d + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (k + 1 + d) d
    have hcoeff :
        (-1 : ℤ) ^ (k + 1) * ((k + 1 + (d + 1)).choose (d + 1) : ℤ) +
          (-1 : ℤ) ^ k * ((k + (d + 1)).choose (d + 1) : ℤ) =
        (-1 : ℤ) ^ (k + 1) * ((k + 1 + d).choose d : ℤ) := by
      rw [hpas, show k + (d + 1) = k + 1 + d by omega, pow_succ]
      ring
    rw [← add_mul, ← map_add, hcoeff]
  have h0 : (1 : Polynomial ℤ) =
      Polynomial.C ((-1 : ℤ) ^ 0 * ((0 + d).choose d : ℤ)) * Polynomial.X ^ 0 := by simp
  calc
    (∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * ((k + 1 + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) + 1 +
      ((∑ k ∈ Finset.range r,
        Polynomial.C ((-1 : ℤ) ^ k * ((k + (d + 1)).choose (d + 1) : ℤ)) *
          Polynomial.X ^ (k + 1)) +
        Polynomial.X ^ (r + 1) *
          Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)))
      = ((∑ k ∈ Finset.range r,
            Polynomial.C ((-1 : ℤ) ^ (k + 1) * ((k + 1 + d).choose d : ℤ)) *
              Polynomial.X ^ (k + 1)) +
          Polynomial.C ((-1 : ℤ) ^ 0 * ((0 + d).choose d : ℤ)) * Polynomial.X ^ 0) +
          Polynomial.X ^ (r + 1) *
            Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)) := by
          rw [← hcomb, ← h0]
          ring
    _ = negBinTruncPoly r d +
          Polynomial.X ^ (r + 1) *
            Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)) := by
          rw [negBinTruncPoly, Finset.sum_range_succ']

private lemma one_add_X_pow_mul_negBinTruncPoly (r d : ℕ) :
    ∃ R : Polynomial ℤ,
      (1 + Polynomial.X) ^ (d + 1) * negBinTruncPoly r d = 1 + Polynomial.X ^ (r + 1) * R := by
  induction d with
  | zero =>
    refine ⟨Polynomial.C ((-1 : ℤ) ^ r), ?_⟩
    have hsum : negBinTruncPoly r 0 = ∑ k ∈ Finset.range (r + 1), (-Polynomial.X) ^ k := by
      simp only [negBinTruncPoly, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ k
          = (-1 : Polynomial ℤ) ^ k * Polynomial.X ^ k := by simp
        _ = ((-1 : Polynomial ℤ) * Polynomial.X) ^ k := (mul_pow _ _ _).symm
        _ = (-Polynomial.X) ^ k := by rw [neg_one_mul]
    have hgeom := geom_sum_mul (-Polynomial.X : Polynomial ℤ) (r + 1)
    rw [← hsum] at hgeom
    have h1 : (1 + Polynomial.X) * negBinTruncPoly r 0 = 1 - (-Polynomial.X) ^ (r + 1) := by
      linear_combination -hgeom
    rw [pow_one, h1, neg_pow, map_pow, map_neg, map_one]
    have hsign : -((-1 : Polynomial ℤ) ^ (r + 1) * Polynomial.X ^ (r + 1)) =
        Polynomial.X ^ (r + 1) * Polynomial.C ((-1 : ℤ) ^ r) := by
      rw [pow_succ, map_pow, map_neg, map_one]
      ring
    rw [sub_eq_add_neg, hsign]
    simp
  | succ d ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + (1 + Polynomial.X) ^ (d + 1) *
        Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ)), ?_⟩
    calc
      (1 + Polynomial.X) ^ (d + 1 + 1) * negBinTruncPoly r (d + 1)
        = (1 + Polynomial.X) ^ (d + 1) * ((1 + Polynomial.X) * negBinTruncPoly r (d + 1)) := by
            ring
      _ = (1 + Polynomial.X) ^ (d + 1) *
            (negBinTruncPoly r d + Polynomial.X ^ (r + 1) *
              Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ))) := by
            rw [one_add_X_mul_negBinTruncPoly_succ]
      _ = (1 + Polynomial.X) ^ (d + 1) * negBinTruncPoly r d +
            Polynomial.X ^ (r + 1) * ((1 + Polynomial.X) ^ (d + 1) *
              Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ))) := by
            ring
      _ = 1 + Polynomial.X ^ (r + 1) *
            (R + (1 + Polynomial.X) ^ (d + 1) *
              Polynomial.C ((-1 : ℤ) ^ r * ((r + d + 1).choose (d + 1) : ℤ))) := by
            rw [hR]
            ring

/-- Alternating binomial identity: for all `r μ : ℕ` with `1 ≤ μ`, the alternating sum
`∑ i ∈ range (r + 1), (-1)^i * choose (r + μ) (r - i) * choose (i + μ - 1) (μ - 1)` equals `1`. -/
theorem sum_negOnePow_choose_mul_choose_eq_one (r μ : ℕ) (hμ : 1 ≤ μ) :
    ∑ i ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r - i) * ((r + μ).choose i : ℤ) *
        ((r + μ - i - 1).choose (μ - 1) : ℤ) = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ ≠ 0)
  obtain ⟨R, hR⟩ := one_add_X_pow_mul_negBinTruncPoly r d
  have hpoly : (1 + Polynomial.X) ^ (r + (d + 1)) * negBinTruncPoly r d =
      (1 + Polynomial.X) ^ r + Polynomial.X ^ (r + 1) * ((1 + Polynomial.X) ^ r * R) := by
    calc
      (1 + Polynomial.X) ^ (r + (d + 1)) * negBinTruncPoly r d
        = (1 + Polynomial.X) ^ r * ((1 + Polynomial.X) ^ (d + 1) * negBinTruncPoly r d) := by
            ring
      _ = (1 + Polynomial.X) ^ r * (1 + Polynomial.X ^ (r + 1) * R) := by rw [hR]
      _ = (1 + Polynomial.X) ^ r + Polynomial.X ^ (r + 1) * ((1 + Polynomial.X) ^ r * R) := by
            ring
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff r) hpoly
  have hrhs : ((1 + Polynomial.X) ^ r +
      Polynomial.X ^ (r + 1) * ((1 + Polynomial.X) ^ r * R)).coeff r = 1 := by
    rw [Polynomial.coeff_add, add_comm 1 Polynomial.X, Polynomial.coeff_X_add_one_pow,
      Nat.choose_self, Nat.cast_one, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
  have hlhs : ((1 + Polynomial.X) ^ (r + (d + 1)) * negBinTruncPoly r d).coeff r =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * ((r + (d + 1)).choose i : ℤ) *
          ((r + (d + 1) - i - 1).choose d : ℤ) := by
    rw [negBinTruncPoly, Finset.mul_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∑ k ∈ Finset.range (r + 1),
        ((1 + Polynomial.X) ^ (r + (d + 1)) *
          (Polynomial.C ((-1 : ℤ) ^ k * ((k + d).choose d : ℤ)) * Polynomial.X ^ k)).coeff r =
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ k * ((r + (d + 1)).choose (r - k) : ℤ) * ((k + d).choose d : ℤ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← mul_assoc, mul_comm ((1 + Polynomial.X) ^ (r + (d + 1))), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
        ite_eq_left_iff.mpr (fun h ↦ absurd hkr h),
        add_comm 1 Polynomial.X, Polynomial.coeff_X_add_one_pow]
      ring
    rw [hterm, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub0 : r + 1 - 1 - i = r - i := by omega
    have hsub1 : r - (r - i) = i := Nat.sub_sub_self hir
    have hsub2 : r - i + d = r + (d + 1) - i - 1 := by omega
    rw [hsub0, hsub1, hsub2]
  simpa [Nat.succ_sub_one] using hlhs.symm.trans (hcoeff.trans hrhs)

/-- Subset-counting alternating binomial identity: for `A.card = l`, `n < l`, and any
`U : Finset α`, the alternating binomial sum over `powersetCard j A` supersets of `U ∩ A`
equals `if (U ∩ A).card ≤ n then 1 else 0`. -/
theorem sum_negOnePow_choose_card_inter_eq_ite {α : Type*} [DecidableEq α]
    {A : Finset α} {l n : ℕ} (hA : A.card = l) (hn : n < l) (U : Finset α) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * ((l - j - 1).choose (l - n - 1) : ℝ) *
        (((A.powersetCard j).filter (fun J ↦ U ∩ A ⊆ J)).card : ℝ) =
      if (U ∩ A).card ≤ n then 1 else 0 := by
  set k := (U ∩ A).card
  have hzero : ∀ j, j < k → ((A.powersetCard j).filter (fun J ↦ U ∩ A ⊆ J)).card = 0 := by
    intro j hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro J hJ hsub
    have hJc : J.card = j := (Finset.mem_powersetCard.mp hJ).2
    have hle : k ≤ J.card := Finset.card_le_card hsub
    omega
  split_ifs with hk
  · have hsplit : Finset.range (n + 1) = Finset.Ico 0 k ∪ Finset.Ico k (n + 1) := by
      rw [← Nat.Ico_zero_eq_range,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) (Nat.le_succ_of_le hk)]
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 k (n + 1))]
    have hleft : ∑ j ∈ Finset.Ico 0 k,
        (-1 : ℝ) ^ (n - j) * ((l - j - 1).choose (l - n - 1) : ℝ) *
          (((A.powersetCard j).filter (fun J ↦ U ∩ A ⊆ J)).card : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hzero j (Finset.mem_Ico.mp hj).2, Nat.cast_zero, mul_zero]
    rw [hleft, zero_add, Finset.sum_Ico_eq_sum_range]
    have hr_len : n + 1 - k = (n - k) + 1 := by omega
    rw [hr_len]
    have hint : ∑ i ∈ Finset.range ((n - k) + 1),
        (-1 : ℝ) ^ ((n - k) - i) * (((n - k + (l - n)).choose i : ℝ)) *
          (((n - k + (l - n) - i - 1).choose ((l - n) - 1) : ℝ)) = 1 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ)
        (sum_negOnePow_choose_mul_choose_eq_one (n - k) (l - n) (by omega))
      push_cast at hcast
      exact hcast
    refine Eq.trans ?_ hint
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcard_f : ((A.powersetCard (k + i)).filter (fun J ↦ U ∩ A ⊆ J)).card =
        (l - k).choose i := by
      rw [Finset.card_filter_powersetCard_subset (U ∩ A) A (k + i)
        Finset.inter_subset_right (by omega), hA, Nat.add_sub_cancel_left]
    rw [hcard_f]
    have h1 : n - (k + i) = n - k - i := by omega
    have h2 : l - (k + i) - 1 = n - k + (l - n) - i - 1 := by omega
    have h4 : l - k = n - k + (l - n) := by omega
    rw [h1, h2, h4, mul_right_comm]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hzero j (by omega), Nat.cast_zero, mul_zero]

end AlternatingBinomialIdentity

/-! ### Exact group-drawing coupon collector formula -/

section GroupCouponCollectorFormula

private lemma measurableSet_card_inter_biUnion_le {α : Type*} [DecidableEq α]
    (A : Finset α) (T n : ℕ) :
    MeasurableSet {B : Fin T → Finset α | (A ∩ Finset.univ.biUnion B).card ≤ n} := by
  let f : (Fin T → Finset α) → ℕ :=
    fun B ↦ ∑ a ∈ A, if (∃ t : Fin T, a ∈ B t) then 1 else 0
  have hf_eq : ∀ B : Fin T → Finset α, (A ∩ Finset.univ.biUnion B).card = f B := by
    intro B
    have hflt : A ∩ Finset.univ.biUnion B = A.filter (fun a ↦ ∃ t : Fin T, a ∈ B t) := by
      ext a
      simp
    rw [hflt, Finset.card_filter]
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum A fun a _ ↦ ?_
    have hset : MeasurableSet {B : Fin T → Finset α | ∃ t : Fin T, a ∈ B t} := by
      have hunion : {B : Fin T → Finset α | ∃ t : Fin T, a ∈ B t} =
          ⋃ t : Fin T, (fun B : Fin T → Finset α ↦ B t) ⁻¹' {X : Finset α | a ∈ X} := by
        ext B
        simp
      rw [hunion]
      exact MeasurableSet.iUnion fun t ↦
        (measurableSet_mem_finset a).preimage (measurable_pi_apply t)
    exact Measurable.ite hset measurable_const measurable_const
  have hpre : {B : Fin T → Finset α | (A ∩ Finset.univ.biUnion B).card ≤ n} =
      f ⁻¹' {k : ℕ | k ≤ n} := by
    ext B
    simp [hf_eq B]
  rw [hpre]
  exact MeasurableSet.of_discrete.preimage hf_meas

/-- **Stadje's group-drawing coupon collector formula**: when `T ≥ 1` independent `m`-element
subsets `B_0, ..., B_{T-1}` are drawn uniformly at random from an `s`-element universe `S`, and
`A ⊆ S` is an `l`-element target subset with `n < l`, the probability that `A` has at most `n`
covered elements in `⋃ t, B_t` equals `stadjeGroupProb n l s T m`. -/
theorem stadjeGroupProb_eq_prob {α : Type*} [DecidableEq α]
    {S A : Finset α} {n l s T m : ℕ}
    (hS : S.card = s) (hAS : A ⊆ S) (hA : A.card = l)
    (hT : 1 ≤ T) (hms : m ≤ s) (hn : n < l) :
    let μDraw : PMF (Finset α) :=
      PaperLib.PMF.uniformOfFinset (S.powersetCard m) (Finset.powersetCard_nonempty.mpr (hS ▸ hms))
    let μSeq : PMF (Fin T → Finset α) := PMF.pi (fun _ ↦ μDraw)
    (μSeq.toMeasure {B : Fin T → Finset α | (A ∩ Finset.univ.biUnion B).card ≤ n}).toReal =
      stadjeGroupProb n l s T m := by
  classical
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  intro μDraw μSeq
  let ℱ : Finset (Finset α) := S.powersetCard m
  let Ωfin : Finset (Fin (T' + 1) → Finset α) := Fintype.piFinset fun _ : Fin (T' + 1) ↦ ℱ
  have hℱcard : ℱ.card = s.choose m := by rw [Finset.card_powersetCard, hS]
  have hdraw_real : ∀ X : Finset α,
      (μDraw X).toReal = if X ∈ ℱ then ((s.choose m : ℝ))⁻¹ else 0 := by
    intro X
    rw [PaperLib.PMF.apply_uniformOfFinset]
    by_cases hX : X ∈ ℱ
    · rw [Set.indicator_of_mem hX, ENNReal.toReal_inv, ENNReal.toReal_natCast, hℱcard,
        ite_eq_left_iff.mpr fun h ↦ absurd hX h]
    · rw [Set.indicator_of_notMem hX, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hX]
  have hseq_real : ∀ B : Fin (T' + 1) → Finset α,
      (μSeq B).toReal = if B ∈ Ωfin then ((s.choose m : ℝ) ^ (T' + 1))⁻¹ else 0 := by
    intro B
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hdraw_real]
    by_cases hB : B ∈ Ωfin
    · have ht : ∀ t : Fin (T' + 1), B t ∈ ℱ := Fintype.mem_piFinset.mp hB
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h,
        Finset.prod_congr rfl fun t _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (ht t) h,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    · obtain ⟨t, ht⟩ : ∃ t : Fin (T' + 1), B t ∉ ℱ := by
        simpa [Ωfin, Fintype.mem_piFinset] using hB
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB]
      exact Finset.prod_eq_zero (Finset.mem_univ t)
        (ite_eq_right_iff.mpr fun h ↦ absurd h ht)
  let E : Set (Fin (T' + 1) → Finset α) :=
    {B : Fin (T' + 1) → Finset α | (A ∩ Finset.univ.biUnion B).card ≤ n}
  have hmeas : MeasurableSet E := measurableSet_card_inter_biUnion_le A (T' + 1) n
  have htsum : (μSeq.toMeasure E).toReal =
      ∑ B ∈ Ωfin, if (A ∩ Finset.univ.biUnion B).card ≤ n then
        ((s.choose m : ℝ) ^ (T' + 1))⁻¹ else 0 := by
    rw [PMF.toMeasure_apply μSeq hmeas, tsum_eq_sum (s := Ωfin) ?_]
    · rw [ENNReal.toReal_sum fun B _ ↦ ne_top_of_le_ne_top (μSeq.apply_ne_top B)
          (Set.indicator_apply_le fun _ ↦ le_rfl)]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      by_cases hBE : B ∈ E
      · have hcard : (A ∩ Finset.univ.biUnion B).card ≤ n := hBE
        rw [Set.indicator_of_mem hBE, hseq_real B, ite_eq_left_iff.mpr fun h ↦ absurd hB h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
      · have hcard : ¬ (A ∩ Finset.univ.biUnion B).card ≤ n := hBE
        rw [Set.indicator_of_notMem hBE, ENNReal.toReal_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcard]
    · intro B hB
      have hzero : μSeq B = 0 :=
        ((ENNReal.toReal_eq_zero_iff (x := μSeq B)).mp
          (by rw [hseq_real B, ite_eq_right_iff.mpr fun h ↦ absurd h hB])).resolve_right
          (μSeq.apply_ne_top B)
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hzero
  have hsum_Ω : (∑ B ∈ Ωfin, if (A ∩ Finset.univ.biUnion B).card ≤ n then
        ((s.choose m : ℝ) ^ (T' + 1))⁻¹ else 0) =
      (∑ B ∈ Ωfin, if (A ∩ Finset.univ.biUnion B).card ≤ n then (1 : ℝ) else 0) /
        (s.choose m : ℝ) ^ (T' + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [htsum, hsum_Ω, stadjeGroupProb_eq_div]
  congr 1
  have hinner : ∀ B ∈ Ωfin,
      (if (A ∩ Finset.univ.biUnion B).card ≤ n then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * ((l - j - 1).choose (l - n - 1) : ℝ) *
          ∑ J ∈ A.powersetCard j, if (Finset.univ.biUnion B) ∩ A ⊆ J then (1 : ℝ) else 0 := by
    intro B _
    rw [Finset.inter_comm A (Finset.univ.biUnion B),
      ← sum_negOnePow_choose_card_inter_eq_ite hA hn (Finset.univ.biUnion B)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcount : ∀ J ∈ A.powersetCard j,
      (∑ B ∈ Ωfin, if (Finset.univ.biUnion B) ∩ A ⊆ J then (1 : ℝ) else 0) =
        ((s - l + j).choose m : ℝ) ^ (T' + 1) := by
    intro J hJ
    obtain ⟨hJA, hJj⟩ := Finset.mem_powersetCard.mp hJ
    have hflt : Ωfin.filter (fun B ↦ (Finset.univ.biUnion B) ∩ A ⊆ J) =
        Fintype.piFinset fun _ : Fin (T' + 1) ↦ ((S \ A) ∪ J).powersetCard m := by
      ext B
      simp only [Ωfin, Finset.mem_filter, Fintype.mem_piFinset, ℱ, Finset.mem_powersetCard,
        Finset.biUnion_inter, Finset.biUnion_subset_iff_forall_subset, Finset.mem_univ,
        forall_true_left]
      constructor
      · rintro ⟨hB, hsub⟩ t
        refine ⟨fun x hx ↦ ?_, (hB t).2⟩
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_right _ (hsub t (Finset.mem_inter.mpr ⟨hx, hxA⟩))
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hB t).1 hx, hxA⟩)
      · intro hB
        refine ⟨fun t ↦ ⟨(hB t).1.trans (Finset.union_subset Finset.sdiff_subset
          (hJA.trans hAS)), (hB t).2⟩, fun t x hx ↦ ?_⟩
        rcases Finset.mem_union.mp ((hB t).1 (Finset.mem_inter.mp hx).1) with hxs | hxJ
        · exact absurd (Finset.mem_inter.mp hx).2 (Finset.mem_sdiff.mp hxs).2
        · exact hxJ
    rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_powersetCard]
    have hdisj : Disjoint (S \ A) J := Disjoint.mono_right hJA disjoint_sdiff_self_left
    have hcard_U : ((S \ A) ∪ J).card = s - l + j := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAS, hS, hA, hJj]
    rw [hcard_U]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hcount, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, hA]
  simp only [Nat.succ_eq_add_one]
  ring

/-- Nonnegativity of `stadjeGroupProb n l s T m` for `n < l ≤ s`, `m ≤ s`, and `1 ≤ T`. -/
theorem stadjeGroupProb_nonneg {n l s T m : ℕ}
    (hn : n < l) (hls : l ≤ s) (hms : m ≤ s) (hT : 1 ≤ T) :
    0 ≤ stadjeGroupProb n l s T m := by
  let A : Finset (Fin s) :=
    (Finset.univ : Finset (Fin l)).map ⟨Fin.castLE hls, Fin.castLE_injective hls⟩
  have hA : A.card = l := by simp [A]
  rw [← stadjeGroupProb_eq_prob (Finset.card_fin s) (Finset.subset_univ A) hA hT hms hn]
  exact ENNReal.toReal_nonneg

/-- Unit upper bound `stadjeGroupProb n l s T m ≤ 1` for `n < l ≤ s`, `m ≤ s`, and `1 ≤ T`. -/
theorem stadjeGroupProb_le_one {n l s T m : ℕ}
    (hn : n < l) (hls : l ≤ s) (hms : m ≤ s) (hT : 1 ≤ T) :
    stadjeGroupProb n l s T m ≤ 1 := by
  let A : Finset (Fin s) :=
    (Finset.univ : Finset (Fin l)).map ⟨Fin.castLE hls, Fin.castLE_injective hls⟩
  have hA : A.card = l := by simp [A]
  rw [← stadjeGroupProb_eq_prob (Finset.card_fin s) (Finset.subset_univ A) hA hT hms hn]
  exact measureReal_le_one

/-- Vanishing of `stadjeGroupProb n l s T m` when `1 ≤ T` and `s - l + n < m` (in particular when
`l = s` and `n < m`, so a single draw already covers strictly more than `n` elements of `A`). -/
theorem stadjeGroupProb_eq_zero_of_lt {n l s T m : ℕ} (hT : 1 ≤ T) (h : s - l + n < m) :
    stadjeGroupProb n l s T m = 0 := by
  rw [stadjeGroupProb_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt : s - l + j < m := (Nat.add_le_add_left hjn (s - l)).trans_lt h
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp [Nat.pos_iff_ne_zero.mp hT]

/-- Monotonicity of `stadjeGroupProb n l s T m` in the coverage threshold `n` for
`n ≤ n' < l`, `l ≤ s`, `m ≤ s`, and `1 ≤ T`. -/
theorem stadjeGroupProb_mono_left {n n' l s T m : ℕ}
    (hnn' : n ≤ n') (hn'l : n' < l) (hls : l ≤ s) (hms : m ≤ s) (hT : 1 ≤ T) :
    stadjeGroupProb n l s T m ≤ stadjeGroupProb n' l s T m := by
  let A : Finset (Fin s) :=
    (Finset.univ : Finset (Fin l)).map ⟨Fin.castLE hls, Fin.castLE_injective hls⟩
  have hA : A.card = l := by simp [A]
  rw [← stadjeGroupProb_eq_prob (Finset.card_fin s) (Finset.subset_univ A) hA hT hms
      (lt_of_le_of_lt hnn' hn'l),
    ← stadjeGroupProb_eq_prob (Finset.card_fin s) (Finset.subset_univ A) hA hT hms hn'l]
  refine measureReal_mono (fun B hB ↦ ?_) (measure_ne_top _ _)
  exact le_trans hB hnn'

end GroupCouponCollectorFormula

/-! ### Union bounds for T-subset coverage and concrete benchmarks -/

section SubsetCoverageUnionBound

private lemma measureReal_toMeasure_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    (p.toMeasure s).toReal = ∑ ω : Ω, if ω ∈ s then (p ω).toReal else 0 := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ ne_top_of_le_ne_top (p.apply_ne_top ω)
      (Set.indicator_apply_le fun _ ↦ le_rfl)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

private lemma prob_subset_card_biUnion_eq {M N T k μ : ℕ}
    (hT : 1 ≤ T) (hkM : k ≤ M) (hμ1 : 1 ≤ μ) (hμM : μ ≤ M)
    {U : Finset (Fin N)} (hU : U.card = T) :
    let μNode : PMF (Finset (Fin M)) :=
      PaperLib.PMF.uniformOfFinset (Finset.univ.powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hkM))
    let μProt : PMF (Fin N → Finset (Fin M)) := PMF.pi (fun _ ↦ μNode)
    (μProt.toMeasure {C : Fin N → Finset (Fin M) | (U.biUnion C).card ≤ M - μ}).toReal =
      stadjeGroupProb (M - μ) M M T k := by
  classical
  intro μNode μProt
  let μSeq : PMF (Fin T → Finset (Fin M)) := PMF.pi (fun _ ↦ μNode)
  let μRest : PMF ({i : Fin N // i ∉ U} → Finset (Fin M)) := PMF.pi (fun _ ↦ μNode)
  let e : Fin T ≃ U := (U.equivFin.trans (finCongr hU)).symm
  let Φ : (Fin T → Finset (Fin M)) × ({i : Fin N // i ∉ U} → Finset (Fin M)) ≃
      (Fin N → Finset (Fin M)) :=
    { toFun := fun (B, R) i ↦ if hi : i ∈ U then B (e.symm ⟨i, hi⟩) else R ⟨i, hi⟩
      invFun := fun C ↦ (fun t ↦ C (e t).val, fun r ↦ C r.val)
      left_inv := fun (B, R) ↦ by
        ext t
        · simp [(e t).property]
        · simp [t.property]
      right_inv := fun C ↦ by
        ext i
        by_cases hi : i ∈ U <;> simp [hi] }
  have hbiUnion : ∀ (B : Fin T → Finset (Fin M)) (R : {i : Fin N // i ∉ U} → Finset (Fin M)),
      U.biUnion (Φ (B, R)) = Finset.univ.biUnion B := by
    intro B R
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hx⟩
      dsimp only [Φ, Equiv.coe_fn_mk] at hx
      split_ifs at hx
      exact ⟨e.symm ⟨i, hi⟩, hx⟩
    · rintro ⟨t, hx⟩
      refine ⟨(e t).val, (e t).property, ?_⟩
      simpa [Φ, (e t).property] using hx
  have hpmf : ∀ B R, μProt (Φ (B, R)) = μSeq B * μRest R := by
    intro B R
    rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N ↦ i ∈ U)
        (fun i ↦ μNode (Φ (B, R) i))]
    congr 1
    · convert Fintype.prod_equiv e.symm (fun u : U ↦ μNode (Φ (B, R) u.val))
        (fun t ↦ μNode (B t)) fun u ↦ by simp [Φ, u.property]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [Φ, r.property]
  rw [measureReal_toMeasure_eq_sum]
  simp_rw [Set.mem_ofPred_eq]
  rw [← Fintype.sum_equiv Φ
      (fun p : (Fin T → Finset (Fin M)) × ({i : Fin N // i ∉ U} → Finset (Fin M)) ↦
        if (U.biUnion (Φ p)).card ≤ M - μ then (μProt (Φ p)).toReal else 0)
      (fun C : Fin N → Finset (Fin M) ↦
        if (U.biUnion C).card ≤ M - μ then (μProt C).toReal else 0)
      (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hprod_sum :
      (∑ B : Fin T → Finset (Fin M), ∑ R : {i : Fin N // i ∉ U} → Finset (Fin M),
        if (U.biUnion (Φ (B, R))).card ≤ M - μ then (μProt (Φ (B, R))).toReal else 0) =
      ∑ B : Fin T → Finset (Fin M),
        if (Finset.univ ∩ Finset.univ.biUnion B).card ≤ M - μ then (μSeq B).toReal else 0 := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp_rw [hbiUnion, Finset.univ_inter, hpmf, ENNReal.toReal_mul]
    have hfactor : ∀ R : {i : Fin N // i ∉ U} → Finset (Fin M),
        (if (Finset.univ.biUnion B).card ≤ M - μ then (μSeq B).toReal * (μRest R).toReal else 0) =
        (if (Finset.univ.biUnion B).card ≤ M - μ then (μSeq B).toReal else 0) *
          (μRest R).toReal := fun R ↦ by
      split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum, PMF.sum_toReal_eq_one μRest, mul_one]
  have hseq_sum := measureReal_toMeasure_eq_sum μSeq
    {B : Fin T → Finset (Fin M) | (Finset.univ ∩ Finset.univ.biUnion B).card ≤ M - μ}
  simp only [Set.mem_ofPred_eq] at hseq_sum
  rw [hprod_sum, ← hseq_sum]
  exact stadjeGroupProb_eq_prob (Finset.card_fin M) Finset.Subset.rfl (Finset.card_fin M)
    hT hkM (by omega)

/-- Combinatorial union bound for `T`-subset coverage: if `N` nodes independently draw `k`-element
subsets uniformly at random from `Fin M`, then for `1 ≤ T`, `k ≤ M`, and `1 ≤ μ ≤ M`, the
probability that some `T`-element subset `U ⊆ Fin N` has union of cardinality at most `M - μ` is at
most `(N.choose T : ℝ) * stadjeGroupProb (M - μ) M M T k`. -/
theorem prob_exists_subset_card_biUnion_le_choose {M N T k μ : ℕ}
    (hT : 1 ≤ T) (hkM : k ≤ M) (hμ1 : 1 ≤ μ) (hμM : μ ≤ M) :
    let μNode : PMF (Finset (Fin M)) :=
      PaperLib.PMF.uniformOfFinset (Finset.univ.powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hkM))
    let μProt : PMF (Fin N → Finset (Fin M)) := PMF.pi (fun _ ↦ μNode)
    (μProt.toMeasure {C : Fin N → Finset (Fin M) |
      ∃ U : Finset (Fin N), U.card = T ∧ (U.biUnion C).card ≤ M - μ}).toReal ≤
      (N.choose T : ℝ) * stadjeGroupProb (M - μ) M M T k := by
  intro μNode μProt
  let 𝒰 : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard T
  have hunion : {C : Fin N → Finset (Fin M) |
      ∃ U : Finset (Fin N), U.card = T ∧ (U.biUnion C).card ≤ M - μ} =
      ⋃ U ∈ 𝒰, {C : Fin N → Finset (Fin M) | (U.biUnion C).card ≤ M - μ} := by
    ext C
    simp [𝒰, Finset.mem_powersetCard]
  rw [hunion]
  refine (measureReal_biUnion_finset_le 𝒰 _).trans ?_
  have hterm : ∑ U ∈ 𝒰,
      μProt.toMeasure.real {C : Fin N → Finset (Fin M) | (U.biUnion C).card ≤ M - μ} =
      ∑ _U ∈ 𝒰, stadjeGroupProb (M - μ) M M T k := by
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    exact prob_subset_card_biUnion_eq hT hkM hμ1 hμM (Finset.mem_powersetCard.mp hU).2
  rw [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Entropic union bound for `T`-subset coverage: if `N ≥ 1` nodes independently draw `k`-element
subsets uniformly at random from `Fin M`, then for `1 ≤ T ≤ N`, `k ≤ M`, and `1 ≤ μ ≤ M`, the
probability that some `T`-element subset `U ⊆ Fin N` has union of cardinality at most `M - μ` is at
most `Real.exp (N * Real.binEntropy ((T : ℝ) / N)) * stadjeGroupProb (M - μ) M M T k`. -/
theorem prob_exists_subset_card_biUnion_le {M N T k μ : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N) (hkM : k ≤ M) (hμ1 : 1 ≤ μ) (hμM : μ ≤ M) :
    let μNode : PMF (Finset (Fin M)) :=
      PaperLib.PMF.uniformOfFinset (Finset.univ.powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hkM))
    let μProt : PMF (Fin N → Finset (Fin M)) := PMF.pi (fun _ ↦ μNode)
    (μProt.toMeasure {C : Fin N → Finset (Fin M) |
      ∃ U : Finset (Fin N), U.card = T ∧ (U.biUnion C).card ≤ M - μ}).toReal ≤
      Real.exp (N * Real.binEntropy ((T : ℝ) / N)) * stadjeGroupProb (M - μ) M M T k := by
  intro μNode μProt
  refine (prob_exists_subset_card_biUnion_le_choose hT hkM hμ1 hμM).trans ?_
  exact mul_le_mul_of_nonneg_right (choose_le_exp_mul_binEntropy N T hN hTN)
    (stadjeGroupProb_nonneg (by omega) le_rfl hkM hT)

/-- Concrete exact rational evaluation of `stadjeGroupProb` at `(n, l, s, T, m) = (3, 4, 4, 2, 2)`
(corresponding to `M = 4`, `T = 2`, `k = 2`, `μ = 1`), where `stadjeGroupProb 3 4 4 2 2 = 5 / 6`. -/
theorem stadjeGroupProb_four_two_two_one_witness :
    stadjeGroupProb 3 4 4 2 2 = 5 / 6 := by
  rw [stadjeGroupProb_eq_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]

/-- Concrete non-vacuity and benchmark witness at `(M, N, T, k, μ) = (4, 4, 2, 2, 1)` verifying
`choose_le_exp_mul_binEntropy`, `stadjeGroupProb 3 4 4 2 2 = 5 / 6`, and
`prob_exists_subset_card_biUnion_le`. -/
theorem groupCouponCollector_benchmark_witness :
    ((4 : ℕ).choose 2 : ℝ) ≤ Real.exp (4 * Real.binEntropy ((2 : ℝ) / 4)) ∧
      stadjeGroupProb (4 - 1) 4 4 2 2 = 5 / 6 ∧
      let μNode : PMF (Finset (Fin 4)) :=
        PaperLib.PMF.uniformOfFinset ((Finset.univ : Finset (Fin 4)).powersetCard 2)
          (Finset.powersetCard_nonempty.mpr (by decide))
      let μProt : PMF (Fin 4 → Finset (Fin 4)) := PMF.pi (fun _ ↦ μNode)
      (μProt.toMeasure {C : Fin 4 → Finset (Fin 4) |
        ∃ U : Finset (Fin 4), U.card = 2 ∧ (U.biUnion C).card ≤ 4 - 1}).toReal ≤
        Real.exp (4 * Real.binEntropy ((2 : ℝ) / 4)) * stadjeGroupProb (4 - 1) 4 4 2 2 := by
  refine ⟨choose_le_exp_mul_binEntropy 4 2 (by omega) (by omega),
    stadjeGroupProb_four_two_two_one_witness, ?_⟩
  exact prob_exists_subset_card_biUnion_le (M := 4) (N := 4) (T := 2) (k := 2) (μ := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end SubsetCoverageUnionBound

end ProbabilityTheory
