module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Multinomial Entropy Bounds and Binomial Local and Deviation Estimates

This module proves non-asymptotic Csiszár–Shields entropy sandwiches for multinomial coefficients,
a uniform inverse-standard-deviation pointwise upper bound for binomial probability mass terms, and
a variance-sensitive Bernstein-type two-sided deviation inequality for binomial distributions, all
proved under standard Lean axioms:

1. **Csiszár–Shields multinomial bounds (`PaperLib.Nat.choose_multinomial_mul_pow_div_le_one`,
   `PaperLib.Nat.choose_multinomial_le_exp`, `PaperLib.Nat.exp_le_mul_choose_multinomial`)**: for
   `s : Finset ι` and `a : ι → ℕ` summing to `n`,
   `(Nat.multinomial s a : ℝ) * ∏ i ∈ s, (a i / n) ^ a i ≤ 1` and
   `Nat.multinomial s a ≤ exp (∑ i ∈ s, a i * log (n / a i)) ≤ (n + 1) ^ s.card * multinomial s a`.
2. **Relative-entropy (KL) multinomial sandwich
   (`PaperLib.Nat.choose_multinomial_mul_prod_pow_eq_mul_exp_neg_kl`,
   `PaperLib.Nat.choose_multinomial_mul_prod_pow_le_exp_neg_kl`,
   `PaperLib.Nat.exp_neg_kl_le_mul_choose_multinomial_mul_prod_pow`,
   `PaperLib.Nat.sum_mul_log_div_nonneg_of_sum_le_one`)**: for `a : ι → ℕ` summing to `n` on `s`
   and weights `p : ι → ℝ` positive on `{i ∈ s | a i ≠ 0}`,
   `(n + 1) ^ (-s.card) * exp (-D) ≤ multinomial s a * ∏ i ∈ s, p i ^ a i ≤ exp (-D)` where
   `D = ∑ i ∈ s with a i ≠ 0, a i * log (a i / (n * p i))` (and `0 ≤ D` when `∑ i ∈ s, p i ≤ 1`).
3. **Uniform binomial PMF bound (`PaperLib.ProbabilityTheory.binomial_pmf_le_inv_sqrt`)**: for
   `1 ≤ n`, `q ∈ (0, 1)`, and `m : ℕ`,
   `(n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) ≤ 400 / √(n * q * (1 - q))`.
4. **Bernstein binomial deviation (`PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le_exp`,
   `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_exp_of_hasLaw_binomial`,
   `PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le`,
   `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_of_hasLaw_binomial`)**: for all `n : ℕ`,
   `p : unitInterval`, and `δ ≥ 0`,
   `Bin(n, p).real {k : ℕ | δ ≤ |k - p * n|} ≤ 2 * exp (-δ ^ 2 / (2 * (n * p * (1 - p) + δ / 3)))`,
   specializing for `δ = t * √(n * p * (1 - p))` (`0 ≤ t ≤ √(n * p * (1 - p))`) to
   `2 * exp (-t ^ 2 / 3)`.

## Main definitions

No new types or structures are introduced; all statements are formulated directly on
Mathlib's `Nat.multinomial` and the binomial law `Bin(n, p)`.

## Main results

- `PaperLib.Nat.choose_multinomial_mul_pow_div_le_one`,
  `PaperLib.Nat.choose_multinomial_le_exp`,
  `PaperLib.Nat.exp_le_mul_choose_multinomial`: Csiszár–Shields empirical-entropy multinomial
  bounds.
- `PaperLib.Nat.choose_multinomial_mul_prod_pow_eq_mul_exp_neg_kl`,
  `PaperLib.Nat.choose_multinomial_mul_prod_pow_le_exp_neg_kl`,
  `PaperLib.Nat.exp_neg_kl_le_mul_choose_multinomial_mul_prod_pow`,
  `PaperLib.Nat.sum_mul_log_div_nonneg_of_sum_le_one`: Kullback–Leibler multinomial probability
  sandwich and divergence nonnegativity.
- `PaperLib.ProbabilityTheory.binomial_pmf_le_inv_sqrt`: uniform inverse-standard-deviation
  binomial PMF bound.
- `PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_exp_of_hasLaw_binomial`,
  `PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_of_hasLaw_binomial`: unrestricted and
  sub-Gaussian Bernstein binomial deviation inequalities.

## References

- Imre Csiszár and Paul C. Shields (2004), *Information Theory and Statistics: A Tutorial*,
  now Publishers, doi:10.1561/9781933019543.
- Te Sun Han (2003), *Information-Spectrum Methods in Information Theory*, Springer,
  doi:10.1007/978-3-662-12066-8.
- Herbert Robbins (1955), *A Remark on Stirling's Formula*, The American Mathematical Monthly
  62(1), 26, doi:10.2307/2308012.
- P. Mateev (1978), *On the Entropy of the Multinomial Distribution*, Theory of Probability and
  Its Applications 23, 188–190, doi:10.1137/1123020.
- P. Harremoës (2001), *Binomial and Poisson distributions as maximum entropy distributions*,
  IEEE Transactions on Information Theory 47(5), 2039–2041, doi:10.1109/18.930936.
* Jan Hązła, *On arithmetic progressions in symmetric sets in finite field model*,
  arXiv:1811.09947 (2018) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set ProbabilityTheory
open scoped Nat ProbabilityTheory unitInterval

namespace PaperLib

namespace Nat

/-! ### Csiszár–Shields multinomial coefficient entropy bounds -/

private lemma multinomial_eq_one_of_sum_eq_zero {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    (hn : ∑ i ∈ s, a i = 0) : Nat.multinomial s a = 1 := by
  have ha0 : ∀ i ∈ s, a i = 0 := Finset.sum_eq_zero_iff.mp hn
  rw [Nat.multinomial, hn, Finset.prod_eq_one fun i hi ↦ by rw [ha0 i hi]; rfl]
  rfl

private lemma prod_div_pow_eq_exp_neg_sum {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    ∏ i ∈ s, ((a i : ℝ) / n) ^ a i =
      Real.exp (-∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rcases Nat.eq_zero_or_pos (a i) with hai | hai
  · simp [hai]
  · have hn_pos : 0 < n := by
      have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hai_r : (0 : ℝ) < a i := Nat.cast_pos.mpr hai
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hpos : (0 : ℝ) < ((a i : ℝ) / n) ^ a i := pow_pos (div_pos hai_r hn_r) (a i)
    rw [← Real.exp_log hpos, Real.log_pow, Real.log_div hai_r.ne' hn_r.ne',
      Real.log_div hn_r.ne' hai_r.ne']
    congr 1; ring

private lemma factorial_mul_pow_le (p q : ℕ) : p ! * p ^ q ≤ q ! * p ^ p := by
  rcases le_or_gt p q with hpq | hpq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    clear hpq
    induction d with
    | zero => simp
    | succ d ih =>
      calc p ! * p ^ (p + (d + 1)) = (p ! * p ^ (p + d)) * p := by rw [← add_assoc, pow_succ]; ring
        _ ≤ ((p + d)! * p ^ p) * (p + d + 1) := Nat.mul_le_mul ih (by omega)
        _ = (p + (d + 1))! * p ^ p := by rw [← add_assoc, Nat.factorial_succ]; ring
  · suffices ∀ k ≤ p, p ! * p ^ (p - k) ≤ (p - k)! * p ^ p by
      simpa [Nat.sub_sub_self hpq.le] using this (p - q) (Nat.sub_le p q)
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : p - k = p - (k + 1) + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < p)
      calc (p ! * p ^ (p - (k + 1))) * p = p ! * p ^ (p - k) := by rw [hsub, pow_succ, mul_assoc]
        _ ≤ (p - k)! * p ^ p := ih (by omega)
        _ = (p - (k + 1) + 1) * ((p - (k + 1))! * p ^ p) := by rw [hsub, Nat.factorial_succ]; ring
        _ ≤ p * ((p - (k + 1))! * p ^ p) := Nat.mul_le_mul_right _ (by omega)
        _ = ((p - (k + 1))! * p ^ p) * p := mul_comm _ _

private lemma multinomial_mul_prod_pow_le {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {n : ℕ}
    (ha : ∑ i ∈ s, a i = n) (hb : ∑ i ∈ s, b i = n) :
    Nat.multinomial s b * ∏ i ∈ s, a i ^ b i ≤ Nat.multinomial s a * ∏ i ∈ s, a i ^ a i := by
  set D : ℕ := (∏ i ∈ s, (a i)!) * ∏ i ∈ s, (b i)!
  have hD_pos : 0 < D := Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hD_pos
  calc (Nat.multinomial s b * ∏ i ∈ s, a i ^ b i) * D
      = ((∏ i ∈ s, (b i)!) * Nat.multinomial s b) * ∏ i ∈ s, ((a i)! * a i ^ b i) := by
          dsimp only [D]; rw [Finset.prod_mul_distrib]; ring
    _ = n ! * ∏ i ∈ s, ((a i)! * a i ^ b i) := by rw [Nat.multinomial_spec, hb]
    _ ≤ n ! * ∏ i ∈ s, ((b i)! * a i ^ a i) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦ factorial_mul_pow_le (a i) (b i))
    _ = ((∏ i ∈ s, (a i)!) * Nat.multinomial s a) * ∏ i ∈ s, ((b i)! * a i ^ a i) := by
          rw [Nat.multinomial_spec, ha]
    _ = (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) * D := by
          dsimp only [D]; rw [Finset.prod_mul_distrib]; ring

private lemma card_piAntidiag_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (Finset.piAntidiag s n).card ≤ (n + 1) ^ s.card := by
  let T : Finset (s → ℕ) := Fintype.piFinset fun _ : s ↦ Finset.range (n + 1)
  rw [← show T.card = (n + 1) ^ s.card by simp [T, Fintype.card_piFinset]]
  refine Finset.card_le_card_of_injOn (fun (b : ι → ℕ) (i : s) ↦ b i.val) (fun b hb ↦ ?_) ?_
  · obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb)
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) i.property).trans_eq hsum)))
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₁)).2
    have h₂ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₂)).2
    funext j
    by_cases hj : j ∈ s
    · exact congrFun heq ⟨j, hj⟩
    · rw [show b₁ j = 0 by by_contra hne; exact hj (h₁ j hne),
        show b₂ j = 0 by by_contra hne; exact hj (h₂ j hne)]

/-- **Empirical multinomial probability bound**: for any finite set `s : Finset ι` and multiplicity
map `a : ι → ℕ` summing to `n` on `s`, the empirical-frequency multinomial term satisfies
`(Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i ≤ 1`. -/
theorem choose_multinomial_mul_pow_div_le_one {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [multinomial_eq_one_of_sum_eq_zero hn,
      Finset.prod_eq_one fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hn i hi]]
    norm_num
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    let a' : ι → ℕ := fun i ↦ if i ∈ s then a i else 0
    have ha'_mem : a' ∈ Finset.piAntidiag s n := by
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun i hi ↦ by by_contra hni; simp [a', hni] at hi⟩
      rw [← hn]; exact Finset.sum_congr rfl fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    have hmult : Nat.multinomial s a = Nat.multinomial s a' :=
      Nat.multinomial_congr fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    have hprod : ∏ i ∈ s, ((a i : ℝ) / n) ^ a i = ∏ i ∈ s, ((a i : ℝ) / n) ^ a' i :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    calc (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i
        = (Nat.multinomial s a' : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a' i := by rw [hmult, hprod]
      _ ≤ ∑ k ∈ Finset.piAntidiag s n,
            (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ k i :=
          Finset.single_le_sum
            (f := fun k : ι → ℕ ↦ (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ k i)
            (fun k _ ↦ by positivity) ha'_mem
      _ = (∑ i ∈ s, (a i : ℝ) / n) ^ n := by
          simpa using (Finset.sum_pow_eq_sum_piAntidiag s (fun i ↦ (a i : ℝ) / n) n).symm
      _ = 1 := by rw [← Finset.sum_div, ← Nat.cast_sum, hn, div_self hn_ne, one_pow]

/-- **Csiszár–Shields exponential upper bound on multinomial coefficients**: for any `s : Finset ι`
and `a : ι → ℕ` with `∑ i ∈ s, a i = n`,
`(Nat.multinomial s a : ℝ) ≤ exp (∑ i ∈ s, a i * log (n / a i))`, where summands with `a i = 0`
vanish via `0 * log _ = 0`. -/
theorem choose_multinomial_le_exp {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    (Nat.multinomial s a : ℝ) ≤ Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) := by
  set S : ℝ := ∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)
  have h1 := choose_multinomial_mul_pow_div_le_one hn
  rw [prod_div_pow_eq_exp_neg_sum hn] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos S).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

/-- **Csiszár–Shields polynomial-loss lower bound on multinomial coefficients**: for any
`s : Finset ι` and `a : ι → ℕ` with `∑ i ∈ s, a i = n`,
`exp (∑ i ∈ s, a i * log (n / a i)) ≤ (n + 1) ^ s.card * Nat.multinomial s a`. -/
theorem exp_le_mul_choose_multinomial {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) ≤
      ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [multinomial_eq_one_of_sum_eq_zero hn,
      Finset.sum_eq_zero fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hn i hi]]
    simp
  · have hnat : n ^ n ≤ (n + 1) ^ s.card * (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) :=
      calc n ^ n = (∑ i ∈ s, a i) ^ n := by rw [hn]
        _ = ∑ b ∈ Finset.piAntidiag s n, Nat.multinomial s b * ∏ i ∈ s, a i ^ b i :=
              Finset.sum_pow_eq_sum_piAntidiag s a n
        _ ≤ ∑ _b ∈ Finset.piAntidiag s n, (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) :=
              Finset.sum_le_sum fun b hb ↦
                multinomial_mul_prod_pow_le hn (Finset.mem_piAntidiag.mp hb).1
        _ ≤ (n + 1) ^ s.card * (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (card_piAntidiag_le_pow s n)
    have hcast : (n : ℝ) ^ n ≤
        ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) * ∏ i ∈ s, (a i : ℝ) ^ a i := by
      have h : ((n ^ n : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hnat
      push_cast at h; linarith
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn_pos) n
    have hprod_div : (∏ i ∈ s, (a i : ℝ) ^ a i) / (n : ℝ) ^ n =
        ∏ i ∈ s, ((a i : ℝ) / n) ^ a i := by
      rw [show (n : ℝ) ^ n = ∏ i ∈ s, (n : ℝ) ^ a i by rw [Finset.prod_pow_eq_pow_sum, hn],
        ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (div_pow (a i : ℝ) (n : ℝ) (a i)).symm
    have hone : 1 ≤ ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) *
        ∏ i ∈ s, ((a i : ℝ) / n) ^ a i := by
      have hdiv := (div_le_div_iff_of_pos_right hn_pow_pos).mpr hcast
      rwa [div_self hn_pow_pos.ne', mul_div_assoc, hprod_div] at hdiv
    set S : ℝ := ∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)
    rw [prod_div_pow_eq_exp_neg_sum hn] at hone
    have hexp := mul_le_mul_of_nonneg_right hone (Real.exp_pos S).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hexp

/-- Concrete `[Nontrivial]` witness on `Fin 2` for the Csiszár–Shields multinomial bounds at the
balanced profile `a = (1, 1)` summing to `n = 2`. -/
private theorem multinomial_two_one_one_witness :
    let s : Finset (Fin 2) := Finset.univ
    let a : Fin 2 → ℕ := fun _ ↦ 1
    ∑ i ∈ s, a i = 2 ∧
    Nat.multinomial s a = 2 ∧
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / 2) ^ a i = 1 / 2 ∧
    Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((2 : ℝ) / a i)) = 4 ∧
    (Nat.multinomial s a : ℝ) ≤ Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((2 : ℝ) / a i)) ∧
    Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((2 : ℝ) / a i)) ≤
      ((2 + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) := by
  dsimp only
  have hsum : ∑ _i : Fin 2, (1 : ℕ) = 2 := by simp
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1) = 2 := by
    rw [Nat.multinomial, hsum]; norm_num
  have hexp : Real.exp (∑ _i : Fin 2, ((1 : ℕ) : ℝ) * Real.log ((2 : ℝ) / (1 : ℕ))) = 4 := by
    rw [Fin.sum_univ_two, show ((1 : ℕ) : ℝ) * Real.log ((2 : ℝ) / (1 : ℕ)) +
      ((1 : ℕ) : ℝ) * Real.log ((2 : ℝ) / (1 : ℕ)) = Real.log 2 + Real.log 2 by norm_num,
      Real.exp_add, Real.exp_log two_pos]
    norm_num
  refine ⟨hsum, hmult, ?_, hexp, choose_multinomial_le_exp hsum,
    exp_le_mul_choose_multinomial hsum⟩
  rw [hmult, Fin.prod_univ_two]; norm_num

/-- **Empirical-to-KL factorization for multinomial probabilities**: for any `s : Finset ι`,
`a : ι → ℕ` with `∑ i ∈ s, a i = n`, and weights `p : ι → ℝ` positive on `{i ∈ s | a i ≠ 0}`,
`(Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i =
  ((Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i) *
    Real.exp (-∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i)))`. -/
theorem choose_multinomial_mul_prod_pow_eq_mul_exp_neg_kl {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    {n : ℕ} {p : ι → ℝ} (hn : ∑ i ∈ s, a i = n) (hp : ∀ i ∈ s, a i ≠ 0 → 0 < p i) :
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i =
      ((Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i) *
        Real.exp (-∑ i ∈ s with a i ≠ 0,
          (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))) := by
  classical
  rw [mul_assoc]; congr 1
  rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  by_cases hai : a i = 0
  · simp [hai]
  · have hai_pos : 0 < a i := Nat.pos_of_ne_zero hai
    have hn_pos : 0 < n := by
      have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hai_r : (0 : ℝ) < a i := Nat.cast_pos.mpr hai_pos
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hp_pos : 0 < p i := hp i hi hai
    have hq_pos : 0 < (n : ℝ) * p i / a i := by positivity
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hai h,
      show -((a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))) =
        (a i : ℝ) * Real.log (((n : ℝ) * p i) / (a i : ℝ)) by
      rw [Real.log_div hai_r.ne' (mul_pos hn_r hp_pos).ne',
        Real.log_div (mul_pos hn_r hp_pos).ne' hai_r.ne']; ring,
      exp_natCast_mul, Real.exp_log hq_pos, ← mul_pow]
    congr 1; field_simp [hai_r.ne', hn_r.ne']

/-- **Kullback–Leibler multinomial probability upper bound**: for any `s : Finset ι`, `a : ι → ℕ`
with `∑ i ∈ s, a i = n`, and weights `p : ι → ℝ` positive on `{i ∈ s | a i ≠ 0}`,
`(Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i ≤
  Real.exp (-∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i)))`. -/
theorem choose_multinomial_mul_prod_pow_le_exp_neg_kl {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    {n : ℕ} {p : ι → ℝ} (hn : ∑ i ∈ s, a i = n) (hp : ∀ i ∈ s, a i ≠ 0 → 0 < p i) :
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i ≤
      Real.exp (-∑ i ∈ s with a i ≠ 0,
        (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))) := by
  rw [choose_multinomial_mul_prod_pow_eq_mul_exp_neg_kl hn hp]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (choose_multinomial_mul_pow_div_le_one hn)

/-- **Kullback–Leibler multinomial probability lower bound**: for any `s : Finset ι`, `a : ι → ℕ`
with `∑ i ∈ s, a i = n`, and weights `p : ι → ℝ` positive on `{i ∈ s | a i ≠ 0}`,
`Real.exp (-∑ i ∈ s with a i ≠ 0, a i * log (a i / (n * p i))) ≤
  ((n + 1 : ℝ) ^ s.card) * ((Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i)`. -/
theorem exp_neg_kl_le_mul_choose_multinomial_mul_prod_pow {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    {n : ℕ} {p : ι → ℝ} (hn : ∑ i ∈ s, a i = n) (hp : ∀ i ∈ s, a i ≠ 0 → 0 < p i) :
    Real.exp (-∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))) ≤
      ((n + 1 : ℝ) ^ s.card) * ((Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i) := by
  classical
  set D : ℝ := ∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))
  have h1 : 1 ≤ ((n + 1 : ℝ) ^ s.card) *
      ((Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i) := by
    have hexp := exp_le_mul_choose_multinomial hn
    set S : ℝ := ∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-S)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ← prod_div_pow_eq_exp_neg_sum hn] at hmul
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-D)).le
  rwa [one_mul, mul_assoc, ← choose_multinomial_mul_prod_pow_eq_mul_exp_neg_kl hn hp] at h2

/-- **Nonnegativity of empirical Kullback–Leibler divergence**: for any `s : Finset ι`, `a : ι → ℕ`
with `∑ i ∈ s, a i = n`, and sub-probability weights `p : ι → ℝ` satisfying `0 ≤ p i` on `s`,
`∑ i ∈ s, p i ≤ 1`, and `0 < p i` wherever `a i ≠ 0`,
`0 ≤ ∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))`. -/
theorem sum_mul_log_div_nonneg_of_sum_le_one {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    {n : ℕ} {p : ι → ℝ} (hn : ∑ i ∈ s, a i = n) (hp_nn : ∀ i ∈ s, 0 ≤ p i)
    (hp_pos : ∀ i ∈ s, a i ≠ 0 → 0 < p i) (hp_sum : ∑ i ∈ s, p i ≤ 1) :
    0 ≤ ∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i)) := by
  classical
  rw [← neg_nonpos, ← Finset.sum_neg_distrib]
  calc ∑ i ∈ s with a i ≠ 0, -((a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i)))
      ≤ ∑ i ∈ s with a i ≠ 0, ((n : ℝ) * p i - a i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨his, hai⟩ := Finset.mem_filter.mp hi
        have hai_pos : 0 < a i := Nat.pos_of_ne_zero hai
        have hn_pos : 0 < n := by
          have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) his
          omega
        have hai_r : (0 : ℝ) < a i := Nat.cast_pos.mpr hai_pos
        have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have hp_r : 0 < p i := hp_pos i his hai
        rw [show -((a i : ℝ) * Real.log ((a i : ℝ) / ((n : ℝ) * p i))) =
            (a i : ℝ) * Real.log (((n : ℝ) * p i) / (a i : ℝ)) by
          rw [Real.log_div hai_r.ne' (mul_pos hn_r hp_r).ne',
            Real.log_div (mul_pos hn_r hp_r).ne' hai_r.ne']; ring]
        calc (a i : ℝ) * Real.log (((n : ℝ) * p i) / (a i : ℝ))
            ≤ (a i : ℝ) * (((n : ℝ) * p i) / (a i : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hai_r.le
          _ = (n : ℝ) * p i - a i := by field_simp [hai_r.ne']
    _ = (n : ℝ) * (∑ i ∈ s with a i ≠ 0, p i) - ∑ i ∈ s with a i ≠ 0, (a i : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ (n : ℝ) * (∑ i ∈ s, p i) - (n : ℝ) := by
        have hsum_a : ∑ i ∈ s with a i ≠ 0, (a i : ℝ) = n := by
          rw [Finset.sum_filter, ← hn, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : a i = 0 <;> simp [h]
        have hsum_p : ∑ i ∈ s with a i ≠ 0, p i ≤ ∑ i ∈ s, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hp_nn i hi
        rw [hsum_a]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsum_p (Nat.cast_nonneg n)) _
    _ ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Concrete `[Nontrivial]` witness on `Fin 2` for the KL multinomial probability sandwich at the
asymmetric profile `a = (1, 0)` and non-uniform weights `p = (1 / 3, 2 / 3)`. -/
private theorem multinomial_kl_witness :
    let s : Finset (Fin 2) := Finset.univ
    let a : Fin 2 → ℕ := ![1, 0]
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    ∑ i ∈ s, a i = 1 ∧
    (∀ i ∈ s, 0 ≤ p i) ∧
    ∑ i ∈ s, p i = 1 ∧
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, p i ^ a i = 1 / 3 ∧
    Real.exp (-∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / (((1 : ℕ) : ℝ) * p i))) =
      1 / 3 ∧
    0 ≤ ∑ i ∈ s with a i ≠ 0, (a i : ℝ) * Real.log ((a i : ℝ) / (((1 : ℕ) : ℝ) * p i)) := by
  dsimp only
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 0] : Fin 2 → ℕ) i = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![1 / 3, 2 / 3] : Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  have hp_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1 / 3, 2 / 3] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.sum_univ_two]; norm_num
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin 2)) ![1, 0] = 1 := by
    rw [Nat.multinomial, hsum, Fin.prod_univ_two]; norm_num
  have hkl : Real.exp (-∑ i ∈ (Finset.univ : Finset (Fin 2)) with (![1, 0] : Fin 2 → ℕ) i ≠ 0,
      ((![1, 0] : Fin 2 → ℕ) i : ℝ) * Real.log (((![1, 0] : Fin 2 → ℕ) i : ℝ) /
        (((1 : ℕ) : ℝ) * (![1 / 3, 2 / 3] : Fin 2 → ℝ) i))) = 1 / 3 := by
    have hfilt : (Finset.univ : Finset (Fin 2)).filter
        (fun i ↦ (![1, 0] : Fin 2 → ℕ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
    norm_num [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  refine ⟨hsum, hp_nn, hp_sum, ?_, hkl, sum_mul_log_div_nonneg_of_sum_le_one hsum hp_nn
    (fun i _ _ ↦ by fin_cases i <;> norm_num) hp_sum.le⟩
  rw [hmult, Fin.prod_univ_two]; norm_num

end Nat

namespace ProbabilityTheory

/-! ### Uniform pointwise binomial PMF bound and Bernstein deviation inequality -/

private lemma exp_one_le_two_mul_pi : Real.exp 1 ≤ 2 * Real.pi := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp 1 ≤ 4 := by rw [hsq]; nlinarith [Real.exp_pos (1 / 2)]
  linarith [Real.two_le_pi]

private lemma factorial_le_exp_one_mul_sqrt_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hant : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hant
  refine hant.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  field_simp [show (Real.sqrt 2 : ℝ) ≠ 0 by positivity]

private lemma pow_le_pow_mul_exp_sub {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    x ^ r ≤ (r : ℝ) ^ r * Real.exp (x - r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hbase : x / r ≤ Real.exp (x / r - 1) := by linarith [Real.add_one_le_exp (x / r - 1)]
  have hpow : (x / r) ^ r ≤ Real.exp (x - r) :=
    calc (x / r) ^ r ≤ Real.exp (x / r - 1) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = Real.exp ((r : ℝ) * (x / r - 1)) := (exp_natCast_mul r (x / r - 1)).symm
      _ = Real.exp (x - r) := by congr 1; field_simp [hr_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hpow; linarith

private lemma binomial_pmf_le_sqrt_div_sqrt_of_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((m + k).choose m : ℝ) * q ^ m * (1 - q) ^ k ≤
      Real.sqrt ((m + k : ℕ) : ℝ) / Real.sqrt ((m : ℝ) * k) := by
  set n : ℕ := m + k
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hprod_st :
      2 * Real.pi * Real.sqrt ((m : ℝ) * k) * ((m : ℝ) ^ m * (k : ℝ) ^ k / Real.exp 1 ^ n) ≤
        (m ! : ℝ) * (k ! : ℝ) := by
    have hmul := mul_le_mul (Stirling.le_factorial_stirling m) (Stirling.le_factorial_stirling k)
      (by positivity) (by positivity)
    have hsq : Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * k) =
        2 * Real.pi * Real.sqrt ((m : ℝ) * k) := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * Real.pi * m) * (2 * Real.pi * k) = (2 * Real.pi) ^ 2 * ((m : ℝ) * k) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hpow_e : ((m : ℝ) / Real.exp 1) ^ m * ((k : ℝ) / Real.exp 1) ^ k =
        (m : ℝ) ^ m * (k : ℝ) ^ k / Real.exp 1 ^ n := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
    exact (by rw [← hsq, ← hpow_e]; ring : _ = _).trans_le hmul
  have hchoose_id : (n.choose m : ℝ) * ((m ! : ℝ) * (k ! : ℝ)) = (n ! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast (mul_assoc (n.choose m) (m !) (k !)).symm.trans hnat
  have hn_st : (n ! : ℝ) ≤ 2 * Real.pi * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) := by
    refine (factorial_le_exp_one_mul_sqrt_mul_pow (by omega : 1 ≤ n)).trans ?_
    rw [div_pow]; gcongr; exact exp_one_le_two_mul_pi
  have hchoose_bound :
      (n.choose m : ℝ) * Real.sqrt ((m : ℝ) * k) * ((m : ℝ) ^ m * (k : ℝ) ^ k) ≤
        Real.sqrt n * (n : ℝ) ^ n := by
    have h2 := ((mul_le_mul_of_nonneg_left hprod_st (Nat.cast_nonneg _)).trans_eq hchoose_id).trans
      hn_st
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 * Real.pi / Real.exp 1 ^ n)
    linarith [show ((n.choose m : ℝ) * Real.sqrt ((m : ℝ) * k) * ((m : ℝ) ^ m * (k : ℝ) ^ k)) *
        (2 * Real.pi / Real.exp 1 ^ n) = (n.choose m : ℝ) * (2 * Real.pi *
          Real.sqrt ((m : ℝ) * k) * ((m : ℝ) ^ m * (k : ℝ) ^ k / Real.exp 1 ^ n)) by ring,
      show (Real.sqrt n * (n : ℝ) ^ n) * (2 * Real.pi / Real.exp 1 ^ n) =
        2 * Real.pi * Real.sqrt n * ((n : ℝ) ^ n / Real.exp 1 ^ n) by ring]
  have hgibbs : (n : ℝ) ^ n * q ^ m * (1 - q) ^ k ≤ (m : ℝ) ^ m * (k : ℝ) ^ k := by
    have hgmul := mul_le_mul (pow_le_pow_mul_exp_sub (mul_nonneg (Nat.cast_nonneg n) hq0) hm)
      (pow_le_pow_mul_exp_sub (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hq1)) hk)
      (by positivity) (by positivity)
    calc (n : ℝ) ^ n * q ^ m * (1 - q) ^ k
        = ((n : ℝ) * q) ^ m * ((n : ℝ) * (1 - q)) ^ k := by
            dsimp only [n]; rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ ((m : ℝ) ^ m * Real.exp ((n : ℝ) * q - m)) *
            ((k : ℝ) ^ k * Real.exp ((n : ℝ) * (1 - q) - k)) := hgmul
      _ = (m : ℝ) ^ m * (k : ℝ) ^ k := by
            have hz : ((n : ℝ) * q - m) + ((n : ℝ) * (1 - q) - k) = 0 := by
              dsimp only [n]; push_cast; ring
            rw [mul_mul_mul_comm, ← Real.exp_add, hz, Real.exp_zero, mul_one]
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (m : ℝ) ^ m * (k : ℝ) ^ k)
  calc ((n.choose m : ℝ) * q ^ m * (1 - q) ^ k * Real.sqrt ((m : ℝ) * k)) *
          ((m : ℝ) ^ m * (k : ℝ) ^ k)
      = ((n.choose m : ℝ) * Real.sqrt ((m : ℝ) * k) * ((m : ℝ) ^ m * (k : ℝ) ^ k)) *
          (q ^ m * (1 - q) ^ k) := by ring
    _ ≤ (Real.sqrt n * (n : ℝ) ^ n) * (q ^ m * (1 - q) ^ k) :=
          mul_le_mul_of_nonneg_right hchoose_bound (by positivity)
    _ = Real.sqrt n * ((n : ℝ) ^ n * q ^ m * (1 - q) ^ k) := by ring
    _ ≤ Real.sqrt n * ((m : ℝ) ^ m * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hgibbs (Real.sqrt_nonneg n)

private lemma binomial_pmf_le_of_le_half {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : (m : ℝ) ≤ (n : ℝ) * q / 2) :
    (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) ≤ 400 / Real.sqrt (n * q * (1 - q)) := by
  let p : unitInterval := ⟨q, hq0.le, hq1.le⟩
  set v : ℝ := (n : ℝ) * q * (1 - q)
  have hv_pos : 0 < v := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hmem : ({m} : Set ℕ) ⊆ {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * n)} := fun k hk ↦ by
    rw [Set.mem_singleton_iff.mp hk, Set.mem_ofPred_eq]
    change (m : ℝ) ≤ (1 - 1 / 2) * (q * n); linarith
  have hexp_le : Real.exp (-((p : ℝ) * n) * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-v / 8) :=
    Real.exp_le_exp.mpr (by
      have hv_le : v ≤ (n : ℝ) * q := by dsimp only [v]; nlinarith
      change -(q * n) * (1 / 2 : ℝ) ^ 2 / 2 ≤ -v / 8; linarith)
  have hexp_sqrt : Real.exp (-v / 8) ≤ 400 / Real.sqrt v := by
    rw [le_div_iff₀ hsqrt_pos]
    have hquad : Real.sqrt v / 2 ≤ Real.exp (v / 8) := by
      nlinarith [Real.sq_sqrt hv_pos.le, Real.add_one_le_exp (v / 8),
        sq_nonneg (Real.sqrt v / 4 - 1)]
    have hmul := mul_le_mul_of_nonneg_left hquad (Real.exp_pos (-v / 8)).le
    rw [← Real.exp_add, show -v / 8 + v / 8 = 0 by ring, Real.exp_zero] at hmul
    linarith [mul_pos (Real.exp_pos (-v / 8)) hsqrt_pos]
  calc (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m)
      = Bin(n, p).real {m} := (binomial_real_singleton n m p).symm
    _ ≤ Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * n)} :=
          measureReal_mono hmem
    _ ≤ Real.exp (-((p : ℝ) * n) * (1 / 2 : ℝ) ^ 2 / 2) :=
          binomial_real_le_one_sub_mul_le_exp n p (δ := (1 / 2 : ℝ)) (by norm_num)
    _ ≤ Real.exp (-v / 8) := hexp_le
    _ ≤ 400 / Real.sqrt v := hexp_sqrt

/-- **Uniform pointwise binomial PMF upper bound**: for every `n ≥ 1`, `q ∈ (0, 1)`, and `m : ℕ`,
`(n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) ≤ 400 / √(n * q * (1 - q))`. -/
theorem binomial_pmf_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) :
    (Nat.choose n m : ℝ) * q ^ m * (1 - q) ^ (n - m) ≤
      400 / Real.sqrt (n * q * (1 - q)) := by
  by_cases hmn : n < m
  · rw [Nat.choose_eq_zero_of_lt hmn, Nat.cast_zero, zero_mul, zero_mul]; positivity
  push Not at hmn
  by_cases hlow : (m : ℝ) ≤ (n : ℝ) * q / 2
  · exact binomial_pmf_le_of_le_half hn hq0 hq1 hlow
  by_cases hhigh : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) * (1 - q) / 2
  · have hsymm := binomial_pmf_le_of_le_half hn (sub_pos.mpr hq1) (sub_lt_self 1 hq0) hhigh
    rw [Nat.choose_symm hmn, Nat.sub_sub_self hmn, sub_sub_cancel,
      show (n : ℝ) * (1 - q) * q = (n : ℝ) * q * (1 - q) by ring] at hsymm
    exact (by ring : (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) =
      (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m).trans_le hsymm
  push Not at hlow hhigh
  set k : ℕ := n - m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 1 ≤ m := by exact_mod_cast lt_trans (by positivity : 0 < (n : ℝ) * q / 2) hlow
  have hk_pos : 1 ≤ k := by
    exact_mod_cast lt_trans (by positivity : 0 < (n : ℝ) * (1 - q) / 2) hhigh
  have hbulk := binomial_pmf_le_sqrt_div_sqrt_of_pos hm_pos hk_pos hq0.le hq1.le
  rw [Nat.add_sub_of_le hmn] at hbulk
  refine hbulk.trans ?_
  set v : ℝ := (n : ℝ) * q * (1 - q)
  have hv_pos : 0 < v := mul_pos (mul_pos hn_pos hq0) (sub_pos.mpr hq1)
  have hmk_ge : (n : ℝ) * v / 4 ≤ (m : ℝ) * k :=
    calc (n : ℝ) * v / 4 = ((n : ℝ) * q / 2) * ((n : ℝ) * (1 - q) / 2) := by dsimp only [v]; ring
      _ ≤ (m : ℝ) * k := mul_le_mul hlow.le hhigh.le (by positivity) (by positivity)
  have hsqrt_ge : Real.sqrt n * Real.sqrt v / 2 ≤ Real.sqrt ((m : ℝ) * k) := by
    have hsq := Real.sqrt_le_sqrt hmk_ge
    rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg n),
      show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      at hsq
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hv_pos)]
  nlinarith [mul_le_mul_of_nonneg_left hsqrt_ge zero_le_two,
    mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr hv_pos)]

private lemma binomial_real_abs_sub_ge_zero_of_var_zero {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hv : (n : ℝ) * (p : ℝ) * (1 - p) = 0) (hδ : 0 < δ) :
    Bin(n, p).real {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|} = 0 := by
  have hIic : Bin(n, p).real (Set.Iic n) = 1 := by
    rw [binomial_real_Iic_eq_sum]
    have hpow := (add_pow (p : ℝ) (1 - (p : ℝ)) n).symm
    rw [add_sub_cancel, one_pow] at hpow
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hpow
    ring
  have hcompl : Bin(n, p).real (Set.Iic n)ᶜ = 0 := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ, hIic, sub_self]
  let E : Set ℕ := {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|}
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ δ ≤ |(k : ℝ) - (p : ℝ) * n|)
  have hsub : E ⊆ (⋃ k ∈ S, ({k} : Set ℕ)) ∪ (Set.Iic n)ᶜ := by
    intro k hk
    by_cases hkn : k ≤ n
    · left; exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hk⟩, rfl⟩
    · right; exact hkn
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  refine le_antisymm ?_ measureReal_nonneg
  calc Bin(n, p).real E
      ≤ Bin(n, p).real ((⋃ k ∈ S, ({k} : Set ℕ)) ∪ (Set.Iic n)ᶜ) := measureReal_mono hsub
    _ ≤ Bin(n, p).real (⋃ k ∈ S, ({k} : Set ℕ)) + Bin(n, p).real (Set.Iic n)ᶜ :=
          measureReal_union_le _ _
    _ = ∑ k ∈ S, Bin(n, p).real {k} := by
          rw [measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _,
            hcompl, add_zero]
    _ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨hkr, hkE⟩ := Finset.mem_filter.mp hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
          rw [binomial_real_singleton]
          rcases mul_eq_zero.mp hv with hnp | h1p
          · rcases mul_eq_zero.mp hnp with hn0 | hp0
            · have hn : n = 0 := Nat.cast_eq_zero.mp hn0
              subst hn; obtain rfl : k = 0 := by omega
              norm_num at hkE; linarith
            · rw [hp0] at hkE ⊢
              rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · norm_num at hkE; linarith
              · simp [zero_pow hk_pos.ne']
          · have hp1 : (p : ℝ) = 1 := by linarith
            rw [hp1] at hkE ⊢
            rcases eq_or_lt_of_le hkn with rfl | hk_lt
            · norm_num at hkE; linarith
            · simp [zero_pow (Nat.sub_ne_zero_iff_lt.mpr hk_lt)]

/-- **Unrestricted Bernstein-type binomial deviation inequality**: for every `n : ℕ`,
`p : unitInterval`, and `δ ≥ 0`,
`Bin(n, p).real {k : ℕ | δ ≤ |k - p * n|} ≤
  2 * exp (-δ ^ 2 / (2 * (n * p * (1 - p) + δ / 3)))`. -/
theorem binomial_abs_sub_ge_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - p) + δ / 3))) := by
  set v : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hv_nn : 0 ≤ v :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p))
      (sub_nonneg.mpr (unitInterval.le_one p))
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · rcases hδ.eq_or_lt with rfl | hδ_pos
    · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · rw [binomial_real_abs_sub_ge_zero_of_var_zero hv0.symm hδ_pos]
      positivity
  · let μ : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
    let X : Fin n → (Fin n → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - (p : ℝ)
    have hindep : iIndepFun X μ := by
      simpa [X, Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p).comp
        (fun _ (k : ℕ) ↦ (k : ℝ) - (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
    have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) μ := fun i _ ↦
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) - (p : ℝ))).comp
        (measurable_pi_apply i)).aemeasurable
    have hint (i : Fin n) (f : ℕ → ℝ) : ∫ ω, f (ω i) ∂μ = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 := by
      have hlaw := hasLaw_eval_pi_bernoulliMeasure p i
      dsimp only [μ]
      rw [← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        hlaw.map_eq, integral_bernoulliMeasure]; simp
    have hmean : ∀ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = 0 := fun i _ ↦
      (hint i fun k ↦ (k : ℝ) - p).trans (by simp; ring)
    have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ) := fun i _ ↦ by
      have hlaw := hasLaw_eval_pi_bernoulliMeasure p i
      dsimp only [μ, X]; rw [hlaw.ae_iff (Measurable.of_discrete
        (f := fun k : ℕ ↦ |(k : ℝ) - (p : ℝ)| ≤ (1 : ℝ))), ae_iff]
      refine bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete ?_ ?_
      · simp only [Set.mem_ofPred_eq, Nat.cast_one, not_not]
        rw [abs_of_nonneg (by linarith [unitInterval.le_one p])]; linarith [unitInterval.nonneg p]
      · simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_sub, abs_neg, not_not]
        rw [abs_of_nonneg (unitInterval.nonneg p)]; exact unitInterval.le_one p
    have hvar_coord : ∀ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ = (p : ℝ) * (1 - p) := fun i ↦
      (hint i fun k ↦ ((k : ℝ) - p) ^ 2).trans (by simp; ring)
    have hvar_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ^ 2 ∂μ = v := by
      simp [hvar_coord, v, mul_assoc, mul_left_comm]
    have hsum_law : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) μ := by
      simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
    have hevent : Bin(n, p).real {k : ℕ | δ ≤ |(k : ℝ) - (p : ℝ) * n|} =
        μ.real {ω | δ ≤ |∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω|} := by
      rw [← hsum_law.measureReal_eq (p := fun k : ℕ ↦ δ ≤ |(k : ℝ) - (p : ℝ) * n|)
        MeasurableSet.of_discrete]
      congr 1; ext ω; simp [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, mul_comm (n : ℝ) (p : ℝ)]
    rw [hevent]
    have hbennett := hindep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hmeas hmean hb
      zero_lt_one (by rw [hvar_sum]; exact hv_pos) hδ
    rw [hvar_sum, one_pow, div_one, one_mul] at hbennett
    refine hbennett.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hrate := mul_le_mul_of_nonneg_left
      (bernstein_rate_le_bennettRate (div_nonneg hδ hv_pos.le)) hv_pos.le
    have hid : v * ((δ / v) ^ 2 / (2 * (1 + (δ / v) / 3))) =
        δ ^ 2 / (2 * (v + δ / 3)) := by
      have hv_ne : v ≠ 0 := hv_pos.ne'
      have hd_ne : 2 * (v + δ / 3) ≠ 0 := by positivity
      field_simp [hv_ne, hd_ne]
    rw [hid] at hrate
    linarith [show -(δ ^ 2 / (2 * (v + δ / 3))) = -δ ^ 2 / (2 * (v + δ / 3)) by ring,
      show -(v * bennettRate (δ / v)) = -v * bennettRate (δ / v) by ring]

/-- **Unrestricted Bernstein-type deviation inequality for binomial random variables**: if `X`
has law `Bin(n, p)` under `P` and `δ ≥ 0`, then
`P.real {ω | δ ≤ |(X ω : ℝ) - p * n|} ≤ 2 * exp (-δ ^ 2 / (2 * (n * p * (1 - p) + δ / 3)))`. -/
theorem measureReal_abs_sub_ge_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ((n : ℝ) * (p : ℝ) * (1 - p) + δ / 3))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ δ ≤ |(k : ℝ) - (p : ℝ) * n|) MeasurableSet.of_discrete]
  exact binomial_abs_sub_ge_le_exp n p hδ

/-- **Bernstein-type binomial deviation inequality**: for every `n : ℕ`, `p : unitInterval`, and
`0 ≤ t ≤ √(n * p * (1 - p))`,
`Bin(n, p).real {k : ℕ | t * √(n * p * (1 - p)) ≤ |k - p * n|} ≤ 2 * exp (-t ^ 2 / 3)`. -/
theorem binomial_abs_sub_ge_le {n : ℕ} {p : unitInterval} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ Real.sqrt (n * (p : ℝ) * (1 - p))) :
    Bin(n, p).real {k : ℕ | t * Real.sqrt (n * (p : ℝ) * (1 - p)) ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-t ^ 2 / 3) := by
  set sd : ℝ := Real.sqrt (n * (p : ℝ) * (1 - p))
  rcases (Real.sqrt_nonneg (n * (p : ℝ) * (1 - p))).eq_or_lt with hsd0 | hsd_pos
  · rw [le_antisymm (ht1.trans hsd0.symm.le) ht0]
    simp only [sq, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hv_nn : 0 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p))
        (sub_nonneg.mpr (unitInterval.le_one p))
    have hsd_sq : sd ^ 2 = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := Real.sq_sqrt hv_nn
    have hbound := binomial_abs_sub_ge_le_exp n p (δ := t * sd) (mul_nonneg ht0 hsd_pos.le)
    refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [show (n : ℝ) * (p : ℝ) * (1 - p) = sd ^ 2 from hsd_sq.symm]
    have hmul : t * sd ≤ sd ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ht1 hsd_pos.le
    have hden : 2 * (sd ^ 2 + t * sd / 3) ≤ 3 * sd ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (t * sd)) (by positivity) hden
    have hid1 : (t * sd) ^ 2 / (3 * sd ^ 2) = t ^ 2 / 3 := by
      have hne : sd ≠ 0 := hsd_pos.ne'; field_simp [hne]
    rw [hid1] at hdiv
    linarith [show -((t * sd) ^ 2 / (2 * (sd ^ 2 + t * sd / 3))) =
        -(t * sd) ^ 2 / (2 * (sd ^ 2 + t * sd / 3)) by ring,
      show -(t ^ 2 / 3) = -t ^ 2 / 3 by ring]

/-- **Bernstein-type deviation inequality for binomial random variables**: if `X` has law
`Bin(n, p)` under `P` and `0 ≤ t ≤ √(n * p * (1 - p))`, then
`P.real {ω | t * √(n * p * (1 - p)) ≤ |(X ω : ℝ) - p * n|} ≤ 2 * exp (-t ^ 2 / 3)`. -/
theorem measureReal_abs_sub_ge_le_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (ht0 : 0 ≤ t)
    (ht1 : t ≤ Real.sqrt (n * (p : ℝ) * (1 - p))) :
    P.real {ω | t * Real.sqrt (n * (p : ℝ) * (1 - p)) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-t ^ 2 / 3) := by
  rw [hX.measureReal_eq
    (p := fun k : ℕ ↦ t * Real.sqrt (n * (p : ℝ) * (1 - p)) ≤ |(k : ℝ) - (p : ℝ) * n|)
    MeasurableSet.of_discrete]
  exact binomial_abs_sub_ge_le ht0 ht1

/-- Concrete `[Nontrivial]` witness on `Bin(2, 1/2)` verifying both
`PaperLib.ProbabilityTheory.binomial_pmf_le_inv_sqrt` at the central mode `(n, m) = (2, 1)` and
`PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le` at `t = 1 / 2` with positive tail
mass `1 / 2`. -/
private theorem binomial_pmf_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let E : Set ℕ := {k : ℕ |
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ) * (1 - p)) ≤ |(k : ℝ) - (p : ℝ) * 2|}
    ((2 : ℕ).choose 1 : ℝ) * (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (2 - 1) = 1 / 2 ∧
    ((2 : ℕ).choose 1 : ℝ) * (1 / 2 : ℝ) ^ 1 * (1 - 1 / 2) ^ (2 - 1) ≤
      400 / Real.sqrt ((2 : ℝ) * (1 / 2) * (1 - 1 / 2)) ∧
    (1 / 2 : ℝ) ≤ Real.sqrt ((2 : ℝ) * (p : ℝ) * (1 - p)) ∧
    Bin(2, p).real E = 1 / 2 ∧
    Bin(2, p).real E ≤ 2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / 3) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let E : Set ℕ := {k : ℕ |
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * (p : ℝ) * (1 - p)) ≤ |(k : ℝ) - (p : ℝ) * 2|}
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have ht1 : (1 / 2 : ℝ) ≤ Real.sqrt ((2 : ℝ) * (p : ℝ) * (1 - p)) := by
    rw [hp_val, show (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 2 by norm_num]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hset : E = ({1} : Set ℕ)ᶜ := by
    ext k; simp only [E, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, hp_val]
    have hlt1 : (1 / 2 : ℝ) * Real.sqrt (1 / 2) < 1 := by
      linarith [(Real.sqrt_lt' zero_lt_one).mpr (show (1 / 2 : ℝ) < 1 ^ 2 by norm_num)]
    have hpos : 0 < (1 / 2 : ℝ) * Real.sqrt (1 / 2) := by positivity
    rw [show (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 2 by norm_num]
    rcases k with _ | _ | k
    · refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      rw [show |((0 : ℕ) : ℝ) - (1 / 2 : ℝ) * 2| = 1 by norm_num]; exact hlt1.le
    · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      rw [show |((0 + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) * 2| = 0 by norm_num] at h; linarith
    · refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; linarith
  have htail : Bin(2, p).real E = 1 / 2 := by
    rw [hset, measureReal_compl (measurableSet_singleton 1), probReal_univ,
      binomial_real_singleton, hp_val]; norm_num
  exact ⟨by norm_num, binomial_pmf_le_inv_sqrt (by omega) (by norm_num) (by norm_num) 1, ht1,
    htail, binomial_abs_sub_ge_le (n := 2) (by norm_num) ht1⟩

/-- Concrete `[Nontrivial]` large-deviation witness on `Bin(4, 1 / 2)` outside the sub-Gaussian
regime (`δ = 2 > √1 = σ`), verifying `Bin(4, 1 / 2).real {k | 2 ≤ |k - 2|} = 1 / 8 ≤
2 * exp (-12 / 5)`. -/
private theorem binomial_large_deviation_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let E : Set ℕ := {k : ℕ | (2 : ℝ) ≤ |(k : ℝ) - (p : ℝ) * 4|}
    Real.sqrt ((4 : ℝ) * (p : ℝ) * (1 - p)) < 2 ∧
    Bin(4, p).real E = 1 / 8 ∧
    Bin(4, p).real E ≤ 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * ((4 : ℝ) * p * (1 - p) + 2 / 3))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let E : Set ℕ := {k : ℕ | (2 : ℝ) ≤ |(k : ℝ) - (p : ℝ) * 4|}
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hsd : Real.sqrt ((4 : ℝ) * (p : ℝ) * (1 - p)) < 2 := by
    rw [hp_val, show (4 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 by norm_num, Real.sqrt_one]; norm_num
  have hEc : Eᶜ = ({1} ∪ ({2} ∪ {3}) : Set ℕ) := by
    ext k; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_union,
      Set.mem_singleton_iff, hp_val]
    rcases k with _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [abs_of_nonneg (by push_cast; linarith)]
      refine ⟨fun h ↦ by exfalso; push_cast at h; linarith, fun h ↦ by omega⟩
  have hEc_mass : Bin(4, p).real ({1} ∪ ({2} ∪ {3}) : Set ℕ) = 7 / 8 := by
    have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (show Nat.choose 4 2 = 6 by decide)
    rw [measureReal_union (by simp) MeasurableSet.of_discrete,
      measureReal_union (by simp) MeasurableSet.of_discrete,
      binomial_real_singleton, binomial_real_singleton, binomial_real_singleton, hp_val, hc2]
    norm_num
  have hE_mass : Bin(4, p).real E = 1 / 8 := by
    have hc := measureReal_compl (μ := Bin(4, p)) (s := E) MeasurableSet.of_discrete
    rw [probReal_univ, hEc, hEc_mass] at hc; linarith
  exact ⟨hsd, hE_mass, binomial_abs_sub_ge_le_exp 4 p (by norm_num)⟩

end ProbabilityTheory

end PaperLib
