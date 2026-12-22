module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Defs
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Basic

/-!
# Discrete Hyperharmonic Weighted Sums, Generating Series, and Half-Integer Binomials

Building on `PaperLib.Harmonic.hyperharmonic r n` ($H_n^{(r)} \in \mathbb{Q}$) from
`PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Defs`, this module develops discrete linearly
weighted summation identities, formal ordinary generating series over arbitrary commutative
$\mathbb{Q}$-algebras, convergent complex analytic generating series on the open unit disk, and the
central-binomial factorization of the shifted half-integer binomial coefficient
$\binom{r + p - 1/2}{r}$.

## Main definitions

* `PaperLib.PowerSeries.hyperharmonicSeries`: formal ordinary generating series
  $\sum_{n=0}^{\infty} H_n^{(p)} X^n \in R\llbracket X \rrbracket$ over a commutative
  $\mathbb{Q}$-algebra $R$.

## Main results

* `PaperLib.Harmonic.hyperharmonic_zero_left_of_one_le`,
  `PaperLib.Harmonic.hyperharmonic_succ_left_eq_sum_range`,
  `PaperLib.Harmonic.hyperharmonic_succ_sub_right`,
  `PaperLib.Harmonic.hyperharmonic_sub_pred_right`,
  `PaperLib.Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub`: zero-based prefix sum,
  index-difference recurrences, and shifted Conway–Guy formula
  $H_n^{(p+1)} = \binom{n + p}{n}(H_{n+p} - H_p)$.
* `PaperLib.Harmonic.sum_Icc_succ_mul_hyperharmonic`,
  `PaperLib.Harmonic.sum_Icc_mul_hyperharmonic_of_one_le`,
  `PaperLib.Harmonic.sum_Icc_mul_hyperharmonic`: discrete weighted summation
  $\sum_{k=1}^n k H_k^{(p)} = n H_n^{(p+1)} - H_{n-1}^{(p+2)}$.
* `PaperLib.PowerSeries.hyperharmonicSeries_def`,
  `PaperLib.PowerSeries.coeff_hyperharmonicSeries`,
  `PaperLib.PowerSeries.constantCoeff_hyperharmonicSeries`,
  `PaperLib.PowerSeries.map_hyperharmonicSeries`,
  `PaperLib.PowerSeries.hyperharmonicSeries_zero_eq_neg_log_subst_neg_X`,
  `PaperLib.PowerSeries.one_sub_X_mul_hyperharmonicSeries_succ`,
  `PaperLib.PowerSeries.one_sub_X_pow_mul_hyperharmonicSeries`: formal ordinary generating series
  properties and logarithmic functional equations.
* `PaperLib.Complex.summable_norm_hyperharmonic_mul_pow`,
  `PaperLib.Complex.hasSum_hyperharmonic`, `PaperLib.Complex.hasSum_hyperharmonic_succ`:
  norm-summability and complex analytic generating series
  $\sum_{n=0}^{\infty} H_n^{(p+1)} z^n = \frac{-\log(1 - z)}{(1 - z)^{p+1}}$ on
  $\lVert z \rVert < 1$.
* `PaperLib.Ring.choose_add_sub_half_rat`, `PaperLib.Ring.choose_add_sub_half_real`,
  `PaperLib.Ring.choose_add_sub_half_complex`, `PaperLib.Real.gammaChoose_natCast_right`,
  `PaperLib.Real.gammaChoose_add_sub_half`: shifted half-integer binomial coefficient identities
  over $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$, and via `Real.gammaChoose`.

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, New York, 1996,
  `doi:10.1007/978-1-4612-4072-3`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9781107325937`.
* M. Z. Spivey, *Combinatorial sums and finite differences*, Discrete Mathematics (2007),
  `doi:10.1016/j.disc.2007.03.052`.
* A. Dil and I. Mező, *A symmetric algorithm for hyperharmonic and Fibonacci numbers*, Applied
  Mathematics and Computation (2008), `doi:10.1016/j.amc.2008.10.013`.
* A. Dil and K. N. Boyadzhiev, *Euler sums of hyperharmonic numbers*, Journal of Number Theory
  (2014), `doi:10.1016/j.jnt.2014.07.018`.
* Kunle Adegoke, Robert Frontczak, *Combinatorial identities with multiple harmonic-like
  numbers*, arXiv:2406.06797 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Index-step recurrences, shifted Conway–Guy formula, and discrete weighted sums -/

namespace PaperLib.Harmonic

/-- Initial-order identity $H_n^{(0)} = n^{-1}$ for every integer $n \ge 1$. -/
theorem hyperharmonic_zero_left_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    hyperharmonic 0 n = (n : ℚ)⁻¹ := by
  rw [hyperharmonic_zero_left, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Uniform zero-based prefix-sum representation $H_n^{(p+1)} = \sum_{i=0}^n H_i^{(p)}$ for all
$p, n \in \mathbb{N}$. -/
theorem hyperharmonic_succ_left_eq_sum_range (p n : ℕ) :
    hyperharmonic (p + 1) n = ∑ i ∈ Finset.range (n + 1), hyperharmonic p i := by
  rw [hyperharmonic_succ_left]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hrange, sum_insert (by simp), hyperharmonic_zero_right, zero_add]

/-- Index-difference identity $H_{n+1}^{(p+1)} - H_n^{(p+1)} = H_{n+1}^{(p)}$ for all
$p, n \in \mathbb{N}$. -/
theorem hyperharmonic_succ_sub_right (p n : ℕ) :
    hyperharmonic (p + 1) (n + 1) - hyperharmonic (p + 1) n = hyperharmonic p (n + 1) := by
  rw [hyperharmonic_succ_right, add_sub_cancel_left]

/-- Pred-index difference identity $H_k^{(p+1)} - H_{k-1}^{(p+1)} = H_k^{(p)}$ for every integer
$k \ge 1$ and $p \in \mathbb{N}$. -/
theorem hyperharmonic_sub_pred_right (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    hyperharmonic (p + 1) k - hyperharmonic (p + 1) (k - 1) = hyperharmonic p k := by
  rcases k with _ | n
  · omega
  · simpa using hyperharmonic_succ_sub_right p n

/-- Shifted Conway–Guy closed formula $H_n^{(p+1)} = \binom{n + p}{n}(H_{n+p} - H_p)$ for all
$p, n \in \mathbb{N}$. -/
theorem hyperharmonic_succ_left_eq_choose_mul_sub (p n : ℕ) :
    hyperharmonic (p + 1) n = ((n + p).choose n : ℚ) * (harmonic (n + p) - harmonic p) := by
  have h := hyperharmonic_eq_choose_mul_sub_harmonic (Nat.succ_pos p) n
  have hp1 : (p + 1) - 1 = p := Nat.add_sub_cancel p 1
  have hnp1 : n + (p + 1) - 1 = n + p := by omega
  change hyperharmonic (p + 1) n =
    ((n + (p + 1) - 1).choose ((p + 1) - 1) : ℚ) *
      (harmonic (n + (p + 1) - 1) - harmonic ((p + 1) - 1)) at h
  rw [hnp1, hp1, ← Nat.choose_symm_add] at h
  exact h

/-- Discrete weighted summation identity on $\{1, \dots, n + 1\}$:
$\sum_{k=1}^{n+1} k H_k^{(p)} = (n + 1) H_{n+1}^{(p+1)} - H_n^{(p+2)}$ for all
$p, n \in \mathbb{N}$. -/
theorem sum_Icc_succ_mul_hyperharmonic (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) * hyperharmonic p k =
      ((n + 1 : ℕ) : ℚ) * hyperharmonic (p + 1) (n + 1) - hyperharmonic (p + 2) n := by
  induction n with
  | zero =>
    rw [Icc_self, sum_singleton, Nat.cast_one, one_mul, one_mul, hyperharmonic_zero_right, sub_zero,
      hyperharmonic_one_right (Nat.succ_pos p)]
    cases p with
    | zero => simp
    | succ q => exact hyperharmonic_one_right (Nat.succ_pos q)
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih]
    have h1 : hyperharmonic (p + 1) (m + 2) - hyperharmonic (p + 1) (m + 1) =
        hyperharmonic p (m + 2) := hyperharmonic_succ_sub_right p (m + 1)
    have h2 : hyperharmonic (p + 2) (m + 1) - hyperharmonic (p + 2) m =
        hyperharmonic (p + 1) (m + 1) := hyperharmonic_succ_sub_right (p + 1) m
    change _ + (((m + 2 : ℕ) : ℚ) * hyperharmonic p (m + 2)) =
      ((m + 2 : ℕ) : ℚ) * hyperharmonic (p + 1) (m + 2) - hyperharmonic (p + 2) (m + 1)
    rw [show ((m + 2 : ℕ) : ℚ) = (m : ℚ) + 2 by push_cast; ring,
      show ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 by push_cast; ring]
    linear_combination ((m : ℚ) + 2) * h1.symm + h2

/-- Discrete weighted summation identity
$\sum_{k=1}^n k H_k^{(p)} = n H_n^{(p+1)} - H_{n-1}^{(p+2)}$
for all $p \in \mathbb{N}$ and integers $n \ge 1$. -/
theorem sum_Icc_mul_hyperharmonic_of_one_le (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * hyperharmonic p k =
      (n : ℚ) * hyperharmonic (p + 1) n - hyperharmonic (p + 2) (n - 1) := by
  rcases n with _ | m
  · omega
  · simpa using sum_Icc_succ_mul_hyperharmonic p m

/-- Discrete weighted summation identity
$\sum_{k=1}^n k H_k^{(p)} = n H_n^{(p+1)} - H_{n-1}^{(p+2)}$
for all $p, n \in \mathbb{N}$ (at $n = 0$, both sides vanish since $H_0^{(p+2)} = 0$). -/
theorem sum_Icc_mul_hyperharmonic (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * hyperharmonic p k =
      (n : ℚ) * hyperharmonic (p + 1) n - hyperharmonic (p + 2) (n - 1) := by
  cases n with
  | zero => simp
  | succ m => exact sum_Icc_mul_hyperharmonic_of_one_le p (Nat.succ_pos m)

end PaperLib.Harmonic

/-! ### Formal ordinary generating series over commutative `ℚ`-algebras -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section GeneratingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal ordinary generating series
$\sum_{n=0}^{\infty} H_n^{(p)} X^n \in R\llbracket X \rrbracket$
of the discrete hyperharmonic numbers of order $p$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def hyperharmonicSeries (p : ℕ) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦ algebraMap ℚ R (PaperLib.Harmonic.hyperharmonic p n)

variable {R}

/-- Definitional unfolding of `PaperLib.PowerSeries.hyperharmonicSeries`. -/
theorem hyperharmonicSeries_def (p : ℕ) :
    hyperharmonicSeries R p =
      _root_.PowerSeries.mk fun n ↦ algebraMap ℚ R (PaperLib.Harmonic.hyperharmonic p n) := by
  rfl

/-- Coefficient of $X^n$ in `PaperLib.PowerSeries.hyperharmonicSeries R p`. -/
@[simp, grind =]
theorem coeff_hyperharmonicSeries (p n : ℕ) :
    coeff n (hyperharmonicSeries R p) = algebraMap ℚ R (PaperLib.Harmonic.hyperharmonic p n) := by
  exact coeff_mk _ _

/-- Constant term of `PaperLib.PowerSeries.hyperharmonicSeries R p`. -/
@[simp]
theorem constantCoeff_hyperharmonicSeries (p : ℕ) :
    constantCoeff (hyperharmonicSeries R p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hyperharmonicSeries,
    PaperLib.Harmonic.hyperharmonic_zero_right, map_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `hyperharmonicSeries`. -/
@[simp]
theorem map_hyperharmonicSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (p : ℕ) :
    map f (hyperharmonicSeries R p) = hyperharmonicSeries S p := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Order-$0$ formal logarithmic identity
$\mathcal{H}_0(X) = -(\log(1 + X))(-X) = \sum_{n=1}^{\infty} \frac{1}{n} X^n$. -/
theorem hyperharmonicSeries_zero_eq_neg_log_subst_neg_X :
    hyperharmonicSeries R 0 = -(_root_.PowerSeries.log R).subst (-_root_.PowerSeries.X) := by
  have hsubst : HasSubst (-_root_.PowerSeries.X : R⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hneg_pow (d : ℕ) :
      (-_root_.PowerSeries.X : R⟦X⟧) ^ d = C ((-1 : R) ^ d) * _root_.PowerSeries.X ^ d := by
    rw [show (-_root_.PowerSeries.X : R⟦X⟧) = C (-1 : R) * _root_.PowerSeries.X by simp,
      mul_pow, ← map_pow]
  ext n
  rw [map_neg, coeff_subst' hsubst, finsum_eq_single _ n]
  · rw [hneg_pow, coeff_C_mul, coeff_X_pow_self, mul_one, smul_eq_mul, coeff_log]
    cases n with
    | zero => simp
    | succ k =>
      rw [coeff_hyperharmonicSeries,
        PaperLib.Harmonic.hyperharmonic_zero_left_of_one_le (Nat.succ_pos k)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h1 : (-1 : R) ^ (k + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (k + 1)) := by simp
      rw [h1, ← map_mul, ← map_neg]
      congr 1
      have hpow : (-1 : ℚ) ^ (k + 1 + 1) * (-1 : ℚ) ^ (k + 1) = -1 := by
        rw [← pow_add, show (k + 1 + 1) + (k + 1) = 2 * k + 3 by ring, pow_add, pow_mul]
        norm_num
      calc
        (((k + 1 : ℕ) : ℚ))⁻¹ = -((-1 : ℚ) / ((k + 1 : ℕ) : ℚ)) := by ring
        _ = -(((-1 : ℚ) ^ (k + 1 + 1) * (-1 : ℚ) ^ (k + 1)) / ((k + 1 : ℕ) : ℚ)) := by rw [hpow]
        _ = -(((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) * (-1 : ℚ) ^ (k + 1)) := by ring
  · intro d hd
    rw [hneg_pow, coeff_C_mul, coeff_X_pow]
    simp [hd.symm]

/-- Formal step equation $(1 - X)\mathcal{H}_{p+1}(X) = \mathcal{H}_p(X)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem one_sub_X_mul_hyperharmonicSeries_succ (p : ℕ) :
    (1 - _root_.PowerSeries.X) * hyperharmonicSeries R (p + 1) = hyperharmonicSeries R p := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_hyperharmonicSeries, coeff_hyperharmonicSeries,
      coeff_hyperharmonicSeries, ← map_sub, PaperLib.Harmonic.hyperharmonic_succ_sub_right]

/-- Formal generating-function equation
$(1 - X)^{p+1}\mathcal{H}_{p+1}(X) = -(\log(1 + X))(-X)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem one_sub_X_pow_mul_hyperharmonicSeries (p : ℕ) :
    (1 - _root_.PowerSeries.X) ^ (p + 1) * hyperharmonicSeries R (p + 1) =
      -(_root_.PowerSeries.log R).subst (-_root_.PowerSeries.X) := by
  induction p with
  | zero =>
    rw [pow_one, one_sub_X_mul_hyperharmonicSeries_succ,
      hyperharmonicSeries_zero_eq_neg_log_subst_neg_X]
  | succ q ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_hyperharmonicSeries_succ, ih]

end GeneratingSeries

end PaperLib.PowerSeries

/-! ### Convergent complex analytic generating series -/

namespace PaperLib.Complex

open _root_.Complex

private lemma hyperharmonic_zero_mul_pow_eq (z : ℂ) (n : ℕ) :
    (PaperLib.Harmonic.hyperharmonic 0 n : ℂ) * z ^ n = z ^ n / (n : ℂ) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [PaperLib.Harmonic.hyperharmonic_zero_left_of_one_le (Nat.succ_pos k)]
    push_cast
    ring

private lemma sum_range_hyperharmonic_mul_pow_sub (p : ℕ) (z : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (PaperLib.Harmonic.hyperharmonic p k : ℂ) * z ^ k * z ^ (n - k)) =
      (PaperLib.Harmonic.hyperharmonic (p + 1) n : ℂ) * z ^ n := by
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (PaperLib.Harmonic.hyperharmonic p k : ℂ) * z ^ k * z ^ (n - k)) =
      (∑ k ∈ Finset.range (n + 1), (PaperLib.Harmonic.hyperharmonic p k : ℂ)) * z ^ n := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [hsum, PaperLib.Harmonic.hyperharmonic_succ_left_eq_sum_range, Rat.cast_sum]

/-- Norm-summability of the complex hyperharmonic power series
$\sum_{n=0}^{\infty} H_n^{(p)} z^n$ on the open unit disk $\lVert z \rVert < 1$ for every
$p \in \mathbb{N}$. -/
theorem summable_norm_hyperharmonic_mul_pow (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(PaperLib.Harmonic.hyperharmonic p n : ℂ) * z ^ n‖) := by
  induction p with
  | zero =>
    refine (summable_geometric_of_norm_lt_one hz).norm.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hyperharmonic_zero_mul_pow_eq, norm_div, norm_pow]
    cases n with
    | zero => simp
    | succ k =>
      rw [norm_natCast]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)
  | succ q ih =>
    have hg : Summable (fun n : ℕ ↦ ‖z ^ n‖) := (summable_geometric_of_norm_lt_one hz).norm
    have hcauchy := summable_norm_sum_mul_range_of_summable_norm ih hg
    simpa only [sum_range_hyperharmonic_mul_pow_sub] using hcauchy

/-- Convergent complex hyperharmonic generating series
$\sum_{n=0}^{\infty} H_n^{(p)} z^n = \frac{-\log(1 - z)}{(1 - z)^p}$ on the open unit disk
$\lVert z \rVert < 1$ for every $p \in \mathbb{N}$. -/
theorem hasSum_hyperharmonic (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (PaperLib.Harmonic.hyperharmonic p n : ℂ) * z ^ n)
      (-_root_.Complex.log (1 - z) / (1 - z) ^ p) := by
  induction p with
  | zero =>
    simpa only [hyperharmonic_zero_mul_pow_eq, pow_zero, div_one] using
      hasSum_taylorSeries_neg_log hz
  | succ q ih =>
    have hf_norm := summable_norm_hyperharmonic_mul_pow q hz
    have hg_norm : Summable (fun n : ℕ ↦ ‖z ^ n‖) := (summable_geometric_of_norm_lt_one hz).norm
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, (hasSum_geometric_of_norm_lt_one hz).tsum_eq] at hcauchy
    have hlim : (-_root_.Complex.log (1 - z) / (1 - z) ^ q) * (1 - z)⁻¹ =
        -_root_.Complex.log (1 - z) / (1 - z) ^ (q + 1) := by
      rw [pow_succ, div_mul_eq_div_div_swap, div_eq_mul_inv]
      ring
    rw [hlim] at hcauchy
    simpa only [sum_range_hyperharmonic_mul_pow_sub] using hcauchy

/-- Convergent complex hyperharmonic generating series
$\sum_{n=0}^{\infty} H_n^{(p+1)} z^n = \frac{-\log(1 - z)}{(1 - z)^{p+1}}$ on the open unit disk
$\lVert z \rVert < 1$. -/
theorem hasSum_hyperharmonic_succ (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (PaperLib.Harmonic.hyperharmonic (p + 1) n : ℂ) * z ^ n)
      (-_root_.Complex.log (1 - z) / (1 - z) ^ (p + 1)) :=
  hasSum_hyperharmonic (p + 1) hz

end PaperLib.Complex

/-! ### Shifted half-integer binomial coefficient identities -/

namespace PaperLib.Ring

private lemma succ_mul_centralBinom_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at h2
  have hfac_pos : 0 < (m + 1) * m.factorial * m.factorial := by
    positivity
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have h2m2 : (2 * (m + 1)).factorial = 2 * (m + 1) * ((2 * m + 1) * (2 * m).factorial) := by
    have hf : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
        Nat.factorial_succ (2 * m)]
    linarith [hf]
  calc
    (m + 1) * (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial * m.factorial)
      = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by
        ring
    _ = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
      rw [← Nat.factorial_succ m]
    _ = (2 * (m + 1)).factorial := h1
    _ = 2 * (m + 1) * ((2 * m + 1) * (2 * m).factorial) := h2m2
    _ = 2 * (m + 1) * ((2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial)) := by
      rw [h2]
    _ = 2 * (2 * m + 1) * (2 * m).choose m * ((m + 1) * m.factorial * m.factorial) := by ring

private lemma choose_succ_succ_field {K : Type*} [Field K] [CharZero K] (a : K) (r : ℕ) :
    _root_.Ring.choose (a + 1) (r + 1) =
      ((a + 1) / ((r + 1 : ℕ) : K)) * _root_.Ring.choose a r := by
  have h := _root_.Ring.choose_smul_choose (a + 1) (show 1 ≤ r + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, _root_.Ring.choose_one_right, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel] at h
  have hr : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hr]
  linear_combination -h

private lemma choose_succ_right_field {K : Type*} [Field K] [CharZero K] (x : K) (k : ℕ) :
    _root_.Ring.choose x (k + 1) =
      ((x - (k : K)) / ((k + 1 : ℕ) : K)) * _root_.Ring.choose x k := by
  have h := _root_.Ring.choose_smul_choose x (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    _root_.Ring.choose_one_right] at h
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hk]
  linear_combination -h

/-- Shifted half-integer binomial formula over $\mathbb{Q}$:
$\binom{r + p - 1/2}{r} = \frac{1}{4^r} \binom{2p}{p}^{-1} \binom{2(r + p)}{r + p} \binom{r + p}{r}$
for all $r, p \in \mathbb{N}$. -/
theorem choose_add_sub_half_rat (r p : ℕ) :
    _root_.Ring.choose ((r : ℚ) + (p : ℚ) - 1 / 2) r =
      (1 / (4 : ℚ) ^ r) * ((2 * p).choose p : ℚ)⁻¹ *
        ((2 * (r + p)).choose (r + p) : ℚ) * ((r + p).choose r : ℚ) := by
  induction r with
  | zero =>
    have hcb : ((2 * p).choose p : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    simp [hcb]
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℚ) + (p : ℚ) - 1 / 2 = ((k : ℚ) + (p : ℚ) - 1 / 2) + 1 := by
      push_cast; ring
    rw [harg, choose_succ_succ_field, ih]
    set m := k + p
    have hm_succ : k + 1 + p = m + 1 := by omega
    rw [hm_succ]
    have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h4_ne : (4 : ℚ) ^ k ≠ 0 := by positivity
    have hcb_eq : ((2 * (m + 1)).choose (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) / ((m + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hm_ne, mul_comm]
      exact_mod_cast succ_mul_centralBinom_succ m
    have hch_eq : ((m + 1).choose (k + 1) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hk_ne]
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    have hnum : ((k : ℚ) + (p : ℚ) - 1 / 2 + 1) = (2 * (m : ℚ) + 1) / 2 := by
      simp only [m, Nat.cast_add]; ring
    rw [hnum, hcb_eq, hch_eq, pow_succ]
    field_simp [hk_ne, hm_ne, h4_ne]
    ring

/-- Shifted half-integer binomial formula over $\mathbb{R}$:
$\binom{r + p - 1/2}{r} = \frac{1}{4^r} \binom{2p}{p}^{-1} \binom{2(r + p)}{r + p} \binom{r + p}{r}$
for all $r, p \in \mathbb{N}$. -/
theorem choose_add_sub_half_real (r p : ℕ) :
    _root_.Ring.choose ((r : ℝ) + (p : ℝ) - 1 / 2) r =
      (1 / (4 : ℝ) ^ r) * ((2 * p).choose p : ℝ)⁻¹ *
        ((2 * (r + p)).choose (r + p) : ℝ) * ((r + p).choose r : ℝ) := by
  have h := congrArg (algebraMap ℚ ℝ) (choose_add_sub_half_rat r p)
  rw [_root_.Ring.map_choose] at h
  simpa using h

/-- Shifted half-integer binomial formula over $\mathbb{C}$:
$\binom{r + p - 1/2}{r} = \frac{1}{4^r} \binom{2p}{p}^{-1} \binom{2(r + p)}{r + p} \binom{r + p}{r}$
for all $r, p \in \mathbb{N}$. -/
theorem choose_add_sub_half_complex (r p : ℕ) :
    _root_.Ring.choose ((r : ℂ) + (p : ℂ) - 1 / 2) r =
      (1 / (4 : ℂ) ^ r) * ((2 * p).choose p : ℂ)⁻¹ *
        ((2 * (r + p)).choose (r + p) : ℂ) * ((r + p).choose r : ℂ) := by
  have h := congrArg (algebraMap ℚ ℂ) (choose_add_sub_half_rat r p)
  rw [_root_.Ring.map_choose] at h
  simpa using h

end PaperLib.Ring

namespace PaperLib.Real

open _root_.Real

/-- Compatibility between `Real.gammaChoose` and `Ring.choose` at natural lower indices whenever
$x - r + 1$ avoids the nonpositive integer poles of $\Gamma$. -/
theorem gammaChoose_natCast_right {x : ℝ} (r : ℕ) (hx : ∀ m : ℕ, x - (r : ℝ) + 1 ≠ -(m : ℝ)) :
    gammaChoose x (r : ℝ) = _root_.Ring.choose x r := by
  induction r with
  | zero =>
    have hx0 : ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := by simpa using hx
    rw [Nat.cast_zero, gammaChoose_zero_right (Gamma_ne_zero hx0), _root_.Ring.choose_zero_right]
  | succ k ih =>
    have hxk : ∀ m : ℕ, x - (k : ℝ) + 1 ≠ -(m : ℝ) := fun m hm ↦
      hx (m + 1) (by push_cast at hm ⊢; linarith)
    have hsub_ne : x - (k : ℝ) ≠ 0 := fun h0 ↦
      hx 0 (by push_cast; linarith)
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_succ, gammaChoose_add_one_right hk_ne hsub_ne, ih hxk,
      PaperLib.Ring.choose_succ_right_field, Nat.cast_succ]

/-- Shifted half-integer Gamma-binomial formula:
$\binom{r + p - 1/2}{r}_\Gamma =
\frac{1}{4^r} \binom{2p}{p}^{-1} \binom{2(r + p)}{r + p} \binom{r + p}{r}$ for all
$r, p \in \mathbb{N}$. -/
theorem gammaChoose_add_sub_half (r p : ℕ) :
    gammaChoose ((r : ℝ) + (p : ℝ) - 1 / 2) (r : ℝ) =
      (1 / (4 : ℝ) ^ r) * ((2 * p).choose p : ℝ)⁻¹ *
        ((2 * (r + p)).choose (r + p) : ℝ) * ((r + p).choose r : ℝ) := by
  rw [gammaChoose_natCast_right r]
  · exact PaperLib.Ring.choose_add_sub_half_real r p
  · intro m
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]

end PaperLib.Real
