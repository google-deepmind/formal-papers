module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential Generating Series and Difference Identities for Rencontres

This module develops the formal and real-analytic exponential generating series of the subfactorial
(derangement) numbers $d_n$ (`numDerangements n`) and the rencontre numbers $e_r(n)$
(`Nat.rencontreNumber n r`), together with linear difference identities between adjacent rencontre
numbers and the parity-split alternating binomial convolution of subfactorials:

1. **Formal exponential generating series over $\mathbb{Q}$-algebras**: Over any commutative
   $\mathbb{Q}$-algebra $R$, we define `PowerSeries.derangementSeries R`
   ($D_R(X) = \sum_{n=0}^\infty \frac{d_n}{n!} X^n$) and `PowerSeries.rencontreSeries R r`
   ($E_{R,r}(X) = \sum_{n=0}^\infty \frac{e_r(n)}{n!} X^n$), establish coefficient, constant-term,
   $r = 0$, and ring-homomorphism functoriality lemmas, and prove the formal power series
   identities
   \[
     (1 - X) D_R(X) = \exp_R(-X), \qquad
     (1 + X) D_R(-X) = \exp_R(X), \qquad
     (1 - X^2) D_R(X) D_R(-X) = 1,
   \]
   \[
     E_{R,r}(X) = \frac{1}{r!} X^r D_R(X), \qquad
     (1 - X) E_{R,r}(X) = \frac{1}{r!} X^r \exp_R(-X), \qquad
     r! \cdot (1 - X) E_{R,r}(X) = X^r \exp_R(-X).
   \]
2. **Convergent real analytic exponential generating series on $|t| < 1$**: In `namespace Real`,
   using absolute Cauchy multiplication of the exponential and geometric series, we prove `HasSum`
   and `tsum` identities for $\sum_{n=0}^\infty d_n t^n / n! = e^{-t} / (1 - t)$ and for both the
   shifted and unshifted rencontre series $\sum_{n=0}^\infty e_r(n) t^n / n! =
   \frac{t^r}{r!} \frac{e^{-t}}{1 - t}$ when $|t| < 1$, establish the Poisson fixed-point limit
   $\lim_{m \to \infty} e_r(m + r) / (m + r)! = e^{-1} / r!$, and deduce boundary divergence at
   $t = 1$.
3. **Linear difference identities and alternating subfactorial convolution**: In `namespace Nat`,
   we prove $e_r(j) - (r + 1) e_{r+1}(j) = (-1)^{j-r} \binom{j}{r}$ for $r \le j$ (and its
   index-shifted form for $1 \le r$ and $r - 1 \le j$), and extract $[X^k]$ from
   $(1 - X^2) D_{\mathbb{Q}}(X) D_{\mathbb{Q}}(-X) = 1$ to prove
   $\sum_{r=0}^k (-1)^r \binom{k}{r} d_r d_{k-r} = k!$ for even $k$ and $0$ for odd $k$.

## Main declarations

- `PowerSeries.derangementSeries`, `PowerSeries.derangementSeries_def`,
  `PowerSeries.rencontreSeries`, `PowerSeries.rencontreSeries_def`,
  `PowerSeries.coeff_derangementSeries`, `PowerSeries.coeff_rencontreSeries`,
  `PowerSeries.constantCoeff_derangementSeries`, `PowerSeries.constantCoeff_rencontreSeries`,
  `PowerSeries.rencontreSeries_zero`, `PowerSeries.map_derangementSeries`,
  `PowerSeries.map_rencontreSeries`: formal exponential generating series for derangement and
  rencontre numbers over commutative $\mathbb{Q}$-algebras and their basic API.
- `PowerSeries.one_sub_X_mul_derangementSeries`,
  `PowerSeries.one_add_X_mul_rescale_neg_one_derangementSeries`,
  `PowerSeries.one_sub_X_sq_mul_derangementSeries_mul_rescale_neg_one`,
  `PowerSeries.rencontreSeries_eq_mul_derangementSeries`,
  `PowerSeries.one_sub_X_mul_rencontreSeries`,
  `PowerSeries.factorial_smul_one_sub_X_mul_rencontreSeries`: formal algebraic identities in
  $R⟦X⟧$.
- `Real.hasSum_numDerangements_div_factorial`, `Real.tsum_numDerangements_div_factorial`,
  `Real.hasSum_rencontreNumber_add_div_factorial`, `Real.hasSum_rencontreNumber_div_factorial`,
  `Real.tsum_rencontreNumber_div_factorial`, `Real.tendsto_rencontreNumber_add_div_factorial`,
  `Real.tendsto_rencontreNumber_div_factorial`,
  `Real.not_summable_rencontreNumber_div_factorial_one`: convergent real analytic generating
  functions on $|t| < 1$, Poisson limit, and unit-boundary divergence at $t = 1$.
- `Nat.rencontreNumber_sub_succ_mul`, `Nat.rencontreNumber_pred_sub_mul`,
  `Nat.rencontreNumber_pred_sub_mul_of_le`, `Nat.sum_alternating_choose_mul_numDerangements`:
  integer linear difference identities for adjacent rencontre numbers and parity-split alternating
  binomial convolution of subfactorials.

## References

* Yahia Djemmada, Levent Kargın, Mümün Can, *Partial Deranged Bell Numbers and Their
  Combinatorial Properties*, arXiv:2507.21643 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries Topology

/-! ### Formal exponential generating series over `ℚ`-algebras -/

namespace PowerSeries

section AlgebraRat

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series $\sum_{n=0}^\infty \frac{d_n}{n!} X^n \in R⟦X⟧$ of the
derangement (subfactorial) numbers $d_n$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def derangementSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((numDerangements n : ℚ) / (n.factorial : ℚ))

/-- Definitional unfolding of `PowerSeries.derangementSeries`. -/
theorem derangementSeries_def :
    derangementSeries R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((numDerangements n : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- The formal exponential generating series $\sum_{n=0}^\infty \frac{e_r(n)}{n!} X^n \in R⟦X⟧$ of
the $r$-rencontre numbers $e_r(n)$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def rencontreSeries (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.rencontreNumber r : ℚ) / (n.factorial : ℚ))

/-- Definitional unfolding of `PowerSeries.rencontreSeries`. -/
theorem rencontreSeries_def (r : ℕ) :
    rencontreSeries R r =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.rencontreNumber r : ℚ) / (n.factorial : ℚ)) :=
  rfl

variable {R} in
/-- The $n$-th coefficient of `derangementSeries R` is the image of $d_n / n!$ in $R$. -/
@[simp, grind =]
theorem coeff_derangementSeries (n : ℕ) :
    coeff n (derangementSeries R) =
      algebraMap ℚ R ((numDerangements n : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk n _

variable {R} in
/-- The $n$-th coefficient of `rencontreSeries R r` is the image of $e_r(n) / n!$ in $R$. -/
@[simp, grind =]
theorem coeff_rencontreSeries (r n : ℕ) :
    coeff n (rencontreSeries R r) =
      algebraMap ℚ R ((n.rencontreNumber r : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk n _

variable {R} in
/-- The constant coefficient of `derangementSeries R` is $1$. -/
@[simp]
theorem constantCoeff_derangementSeries : constantCoeff (derangementSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derangementSeries]
  simp

variable {R} in
/-- The constant coefficient of `rencontreSeries R r` equals $1$ when $r = 0$ and $0$ otherwise. -/
@[simp]
theorem constantCoeff_rencontreSeries (r : ℕ) :
    constantCoeff (rencontreSeries R r) = if r = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rencontreSeries]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [ite_eq_right hr, Nat.rencontreNumber_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]
    simp

/-- At $r = 0$, the rencontre exponential generating series coincides with `derangementSeries R`. -/
@[simp]
theorem rencontreSeries_zero : rencontreSeries R 0 = derangementSeries R := by
  ext n
  simp

/-- Formal generating-series identity $(1 - X) D_R(X) = \exp_R(-X)$ in $R⟦X⟧$. -/
theorem one_sub_X_mul_derangementSeries :
    (1 - PowerSeries.X) * derangementSeries R = PowerSeries.rescale (-1) (PowerSeries.exp R) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_rescale, coeff_exp]
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derangementSeries, coeff_derangementSeries, ← map_sub]
    have hrec : (numDerangements (m + 1) : ℚ) - (m + 1 : ℚ) * (numDerangements m : ℚ) =
        (-1 : ℚ) ^ (m + 1) := by
      have hz := numDerangements_succ m
      have hq : ((numDerangements (m + 1) : ℤ) : ℚ) =
          (((m + 1 : ℤ) * (numDerangements m : ℤ) - (-1 : ℤ) ^ m : ℤ) : ℚ) := by
        exact_mod_cast hz
      push_cast at hq
      rw [hq, pow_succ]
      ring
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hms0 : ((m + 1 : ℚ)) ≠ 0 := by positivity
    have hrat : (numDerangements (m + 1) : ℚ) / ((m + 1).factorial : ℚ) -
          (numDerangements m : ℚ) / (m.factorial : ℚ) =
        (-1 : ℚ) ^ (m + 1) * (1 / ((m + 1).factorial : ℚ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        (numDerangements (m + 1) : ℚ) / (((m : ℚ) + 1) * (m.factorial : ℚ)) -
            (numDerangements m : ℚ) / (m.factorial : ℚ)
          = ((numDerangements (m + 1) : ℚ) - ((m : ℚ) + 1) * (numDerangements m : ℚ)) /
              (((m : ℚ) + 1) * (m.factorial : ℚ)) := by
            field_simp
        _ = (-1 : ℚ) ^ (m + 1) * (1 / (((m : ℚ) + 1) * (m.factorial : ℚ))) := by
            rw [hrec, mul_one_div]
    rw [hrat, map_mul, map_pow, map_neg, map_one]

/-- Rescaled formal generating-series identity $(1 + X) D_R(-X) = \exp_R(X)$ in $R⟦X⟧$. -/
theorem one_add_X_mul_rescale_neg_one_derangementSeries :
    (1 + PowerSeries.X) * PowerSeries.rescale (-1) (derangementSeries R) = PowerSeries.exp R := by
  have h := congrArg (PowerSeries.rescale (-1 : R)) (one_sub_X_mul_derangementSeries R)
  rw [map_mul, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add, rescale_rescale,
    neg_one_mul, neg_neg, rescale_one, RingHom.id_apply] at h
  exact h

/-- Quadratic parity relation $(1 - X^2) D_R(X) D_R(-X) = 1$ in $R⟦X⟧$. -/
theorem one_sub_X_sq_mul_derangementSeries_mul_rescale_neg_one :
    (1 - PowerSeries.X ^ 2) * (derangementSeries R *
        PowerSeries.rescale (-1) (derangementSeries R)) = 1 := by
  calc
    (1 - PowerSeries.X ^ 2) *
        (derangementSeries R * PowerSeries.rescale (-1) (derangementSeries R))
      = ((1 - PowerSeries.X) * derangementSeries R) *
          ((1 + PowerSeries.X) * PowerSeries.rescale (-1) (derangementSeries R)) := by ring
    _ = PowerSeries.rescale (-1) (PowerSeries.exp R) * PowerSeries.exp R := by
          rw [one_sub_X_mul_derangementSeries, one_add_X_mul_rescale_neg_one_derangementSeries]
    _ = PowerSeries.rescale (-1) (PowerSeries.exp R) *
          PowerSeries.rescale 1 (PowerSeries.exp R) := by
          rw [rescale_one, RingHom.id_apply]
    _ = PowerSeries.rescale (-1 + 1) (PowerSeries.exp R) := exp_mul_exp_eq_exp_add (-1) 1
    _ = 1 := by simp

/-- Monomial factorization of the rencontre exponential generating series:
$E_{R,r}(X) = \frac{1}{r!} X^r D_R(X)$ in $R⟦X⟧$. -/
theorem rencontreSeries_eq_mul_derangementSeries (r : ℕ) :
    rencontreSeries R r =
      PowerSeries.C (algebraMap ℚ R ((r.factorial : ℚ)⁻¹)) * PowerSeries.X ^ r *
        derangementSeries R := by
  ext n
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_rencontreSeries]
  split_ifs with hrn
  · rw [coeff_derangementSeries, ← map_mul, Nat.rencontreNumber_eq_choose_mul_numDerangements]
    congr 1
    have hchoose : ((n.choose r : ℚ)) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
    have hc0 : (n.choose r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
    have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hnr0 : ((n - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    push_cast
    rw [← hchoose]
    field_simp
  · rw [mul_zero, Nat.rencontreNumber_eq_zero_of_lt (Nat.lt_of_not_ge hrn)]
    simp

/-- Linearized formal generating-series identity for rencontres:
$(1 - X) E_{R,r}(X) = \frac{1}{r!} X^r \exp_R(-X)$ in $R⟦X⟧$. -/
theorem one_sub_X_mul_rencontreSeries (r : ℕ) :
    (1 - PowerSeries.X) * rencontreSeries R r =
      PowerSeries.C (algebraMap ℚ R ((r.factorial : ℚ)⁻¹)) * PowerSeries.X ^ r *
        PowerSeries.rescale (-1) (PowerSeries.exp R) := by
  calc
    (1 - PowerSeries.X) * rencontreSeries R r
      = PowerSeries.C (algebraMap ℚ R ((r.factorial : ℚ)⁻¹)) * PowerSeries.X ^ r *
          ((1 - PowerSeries.X) * derangementSeries R) := by
        rw [rencontreSeries_eq_mul_derangementSeries]
        ring
    _ = PowerSeries.C (algebraMap ℚ R ((r.factorial : ℚ)⁻¹)) * PowerSeries.X ^ r *
          PowerSeries.rescale (-1) (PowerSeries.exp R) := by
        rw [one_sub_X_mul_derangementSeries]

/-- Factorial-cleared formal generating-series identity for rencontres:
$r! \cdot ((1 - X) E_{R,r}(X)) = X^r \exp_R(-X)$ in $R⟦X⟧$. -/
theorem factorial_smul_one_sub_X_mul_rencontreSeries (r : ℕ) :
    (r.factorial : R) • ((1 - PowerSeries.X) * rencontreSeries R r) =
      PowerSeries.X ^ r * PowerSeries.rescale (-1) (PowerSeries.exp R) := by
  rw [one_sub_X_mul_rencontreSeries]
  ext n
  rw [coeff_smul, smul_eq_mul, mul_assoc, coeff_C_mul, ← mul_assoc]
  have hcast : (r.factorial : R) = algebraMap ℚ R (r.factorial : ℚ) := by simp
  have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hcast, ← map_mul, mul_inv_cancel₀ hr0, map_one, one_mul]

end AlgebraRat

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `derangementSeries`. -/
@[simp]
theorem map_derangementSeries (f : R →+* S) :
    map f (derangementSeries R) = derangementSeries S := by
  ext n
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `rencontreSeries`. -/
@[simp]
theorem map_rencontreSeries (f : R →+* S) (r : ℕ) :
    map f (rencontreSeries R r) = rencontreSeries S r := by
  ext n
  simp

end Map

end PowerSeries

/-! ### Convergent real analytic exponential generating series on `|t| < 1` -/

namespace Real

/-- For every $t \in \mathbb{R}$ with $|t| < 1$, the exponential generating series
$\sum_{n=0}^\infty d_n t^n / n!$ of the derangement numbers converges to $e^{-t} / (1 - t)$. -/
theorem hasSum_numDerangements_div_factorial {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (-t) / (1 - t)) := by
  have hexp : HasSum (fun k : ℕ ↦ (-t) ^ k / (k.factorial : ℝ)) (Real.exp (-t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-t)
  have hexp_norm : Summable (fun k : ℕ ↦ ‖(-t) ^ k / (k.factorial : ℝ)‖) := by
    have hpos : HasSum (fun k : ℕ ↦ |t| ^ k / (k.factorial : ℝ)) (Real.exp |t|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp |t|
    refine hpos.summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
  have hgeom : HasSum (fun m : ℕ ↦ t ^ m) (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
  have hgeom_norm : Summable (fun m : ℕ ↦ ‖t ^ m‖) := by
    refine (hasSum_geometric_of_lt_one (abs_nonneg t) ht).summable.congr fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hexp_norm hgeom_norm
  rw [hexp.tsum_eq, hgeom.tsum_eq, ← div_eq_mul_inv] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hsum :
      ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / (k.factorial : ℝ)) * t ^ (n - k) =
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hpow : (-t) ^ k * t ^ (n - k) = (-1 : ℝ) ^ k * t ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
    calc
      ((-t) ^ k / (k.factorial : ℝ)) * t ^ (n - k)
        = ((-t) ^ k * t ^ (n - k)) / (k.factorial : ℝ) := div_mul_eq_mul_div _ _ _
      _ = ((-1 : ℝ) ^ k * t ^ n) / (k.factorial : ℝ) := by rw [hpow]
      _ = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ n := (div_mul_eq_mul_div _ _ _).symm
  rw [hsum]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.numDerangements_eq_factorial_mul_altSum_real n]
  field_simp

/-- For every $t \in \mathbb{R}$ with $|t| < 1$,
$\sum_{n=0}^\infty d_n t^n / n! = e^{-t} / (1 - t)$. -/
theorem tsum_numDerangements_div_factorial {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, (numDerangements n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      Real.exp (-t) / (1 - t) :=
  (hasSum_numDerangements_div_factorial ht).tsum_eq

private lemma rencontreNumber_add_mul_pow_div_factorial_eq (r m : ℕ) (t : ℝ) :
    ((m + r).rencontreNumber r : ℝ) * t ^ (m + r) / ((m + r).factorial : ℝ) =
      t ^ r / (r.factorial : ℝ) * ((numDerangements m : ℝ) * t ^ m / (m.factorial : ℝ)) := by
  rw [Nat.rencontreNumber_eq_choose_mul_numDerangements, Nat.add_sub_cancel, Nat.cast_mul,
    pow_add]
  have hfac : (((m + r).choose r : ℝ)) * (r.factorial : ℝ) * (m.factorial : ℝ) =
      ((m + r).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hc0 : (((m + r).choose r : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left r m)).ne'
  have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← hfac]
  field_simp

/-- For every $r \in \mathbb{N}$ and $t \in \mathbb{R}$ with $|t| < 1$, the shifted $r$-rencontre
exponential generating series $\sum_{m=0}^\infty e_r(m + r) t^{m + r} / (m + r)!$ converges to
$\frac{t^r}{r!} \frac{e^{-t}}{1 - t}$. -/
theorem hasSum_rencontreNumber_add_div_factorial (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ ((m + r).rencontreNumber r : ℝ) * t ^ (m + r) / ((m + r).factorial : ℝ))
      (t ^ r / (r.factorial : ℝ) * (Real.exp (-t) / (1 - t))) := by
  refine ((hasSum_numDerangements_div_factorial ht).mul_left (t ^ r / (r.factorial : ℝ))).congr_fun
    fun m ↦ ?_
  exact rencontreNumber_add_mul_pow_div_factorial_eq r m t

/-- For every $r \in \mathbb{N}$ and $t \in \mathbb{R}$ with $|t| < 1$, the $r$-rencontre
exponential generating series $\sum_{n=0}^\infty e_r(n) t^n / n!$ converges to
$\frac{t^r}{r!} \frac{e^{-t}}{1 - t}$. -/
theorem hasSum_rencontreNumber_div_factorial (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (n.rencontreNumber r : ℝ) * t ^ n / (n.factorial : ℝ))
      (t ^ r / (r.factorial : ℝ) * (Real.exp (-t) / (1 - t))) := by
  have hshift := (hasSum_nat_add_iff r
    (f := fun n : ℕ ↦ (n.rencontreNumber r : ℝ) * t ^ n / (n.factorial : ℝ))).mp
    (hasSum_rencontreNumber_add_div_factorial r ht)
  have hinit : ∑ i ∈ Finset.range r, (i.rencontreNumber r : ℝ) * t ^ i / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.rencontreNumber_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rwa [hinit, add_zero] at hshift

/-- For every $r \in \mathbb{N}$ and $t \in \mathbb{R}$ with $|t| < 1$,
$\sum_{n=0}^\infty e_r(n) t^n / n! = \frac{t^r}{r!} \frac{e^{-t}}{1 - t}$. -/
theorem tsum_rencontreNumber_div_factorial (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, (n.rencontreNumber r : ℝ) * t ^ n / (n.factorial : ℝ)) =
      t ^ r / (r.factorial : ℝ) * (Real.exp (-t) / (1 - t)) :=
  (hasSum_rencontreNumber_div_factorial r ht).tsum_eq

/-- Poisson fixed-point limit: for every $r \in \mathbb{N}$, the normalized rencontre ratio
$e_r(m + r) / (m + r)!$ tends to $e^{-1} / r!$ as $m \to \infty$. -/
theorem tendsto_rencontreNumber_add_div_factorial (r : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m + r).rencontreNumber r : ℝ) / ((m + r).factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-1) / (r.factorial : ℝ))) := by
  have hexp : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1)
  have hpart : Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-1))) :=
    hexp.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hmul : Filter.Tendsto
      (fun m : ℕ ↦
        (1 / (r.factorial : ℝ)) * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds ((1 / (r.factorial : ℝ)) * Real.exp (-1))) :=
    hpart.const_mul (1 / (r.factorial : ℝ))
  rw [one_div_mul_eq_div] at hmul
  refine hmul.congr fun m ↦ ?_
  have h1 := rencontreNumber_add_mul_pow_div_factorial_eq r m 1
  simp only [one_pow, mul_one] at h1
  rw [h1, Nat.numDerangements_eq_factorial_mul_altSum_real m]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mul_div_cancel_left₀ _ hm0]

/-- Unshifted Poisson fixed-point limit: for every $r \in \mathbb{N}$, the normalized rencontre
ratio $e_r(n) / n!$ tends to $e^{-1} / r!$ as $n \to \infty$. -/
theorem tendsto_rencontreNumber_div_factorial (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.rencontreNumber r : ℝ) / (n.factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-1) / (r.factorial : ℝ))) :=
  (Filter.tendsto_add_atTop_iff_nat r).mp (tendsto_rencontreNumber_add_div_factorial r)

/-- Boundary sharpness at $t = 1$: for every $r \in \mathbb{N}$, the rencontre exponential
generating series $\sum_{n=0}^\infty e_r(n) \cdot 1^n / n!$ is not summable in $\mathbb{R}$. -/
theorem not_summable_rencontreNumber_div_factorial_one (r : ℕ) :
    ¬ Summable (fun n : ℕ ↦ (n.rencontreNumber r : ℝ) * (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  intro hsum
  have hshift : Summable
      (fun m : ℕ ↦ ((m + r).rencontreNumber r : ℝ) / ((m + r).factorial : ℝ)) := by
    have hs := (summable_nat_add_iff r).mpr hsum
    simpa only [one_pow, mul_one] using hs
  have hzero := hshift.tendsto_atTop_zero
  have heq := tendsto_nhds_unique (tendsto_rencontreNumber_add_div_factorial r) hzero
  have hpos : 0 < Real.exp (-1) / (r.factorial : ℝ) :=
    div_pos (Real.exp_pos (-1)) (Nat.cast_pos.mpr (Nat.factorial_pos r))
  exact hpos.ne' heq

end Real

/-! ### Rencontre linear difference identities & alternating subfactorial convolution -/

namespace Nat

/-- Linear difference identity between adjacent rencontre numbers: for $r \le j$,
$e_r(j) - (r + 1) e_{r + 1}(j) = (-1)^{j - r} \binom{j}{r}$ in $\mathbb{Z}$. -/
theorem rencontreNumber_sub_succ_mul {j r : ℕ} (hr : r ≤ j) :
    (j.rencontreNumber r : ℤ) - (r + 1 : ℤ) * (j.rencontreNumber (r + 1) : ℤ) =
      (-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [rencontreNumber_self, rencontreNumber_eq_zero_of_lt (Nat.lt_succ_self r),
      Nat.sub_self, Nat.choose_self]
    simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = r + 1 + m := ⟨j - (r + 1), by omega⟩
    have hjr : j - r = m + 1 := by omega
    have hjr1 : j - (r + 1) = m := by omega
    have habsorb : (r + 1) * j.choose (r + 1) = j.choose r * (m + 1) := by
      have h := Nat.add_one_mul_choose_eq j r
      have hsub : j.choose r * (j - r) = (r + 1) * j.choose (r + 1) := by
        have hle : r + 1 ≤ j := by omega
        have h1 : (j + 1) * j.choose r = (r + 1) * (j + 1).choose (r + 1) := by
          simpa [mul_comm] using h
        have h2 : (r + 1) * (j.choose r + j.choose (r + 1)) = (j + 1) * j.choose r := by
          rw [← Nat.choose_succ_succ, h1]
        have h3 : (r + 1) * j.choose (r + 1) + (r + 1) * j.choose r =
            j.choose r * (j - r) + (r + 1) * j.choose r := by
          have hsplit : j + 1 = (j - r) + (r + 1) := by omega
          calc
            (r + 1) * j.choose (r + 1) + (r + 1) * j.choose r
              = (r + 1) * (j.choose r + j.choose (r + 1)) := by ring
            _ = (j + 1) * j.choose r := h2
            _ = ((j - r) + (r + 1)) * j.choose r := by rw [hsplit]
            _ = j.choose r * (j - r) + (r + 1) * j.choose r := by ring
        exact (Nat.add_right_cancel h3).symm
      rw [← hsub, hjr]
    rw [rencontreNumber_eq_choose_mul_numDerangements j r,
      rencontreNumber_eq_choose_mul_numDerangements j (r + 1), hjr, hjr1]
    have hmul : (r + 1 : ℤ) * ((j.choose (r + 1) * numDerangements m : ℕ) : ℤ) =
        (j.choose r : ℤ) * ((m + 1 : ℤ) * (numDerangements m : ℤ)) := by
      have hnat : (r + 1) * (j.choose (r + 1) * numDerangements m) =
          j.choose r * ((m + 1) * numDerangements m) := by
        rw [← mul_assoc, habsorb, mul_assoc]
      exact_mod_cast hnat
    rw [Nat.cast_mul (j.choose r), hmul, ← mul_sub, numDerangements_succ, pow_succ]
    ring

/-- Index-shifted linear difference identity between adjacent rencontre numbers: for $1 \le r$ and
$r - 1 \le j$, $e_{r - 1}(j) - r \, e_r(j) = (-1)^{j + 1 - r} \binom{j}{r - 1}$ in $\mathbb{Z}$. -/
theorem rencontreNumber_pred_sub_mul {j r : ℕ} (hr1 : 1 ≤ r) (hj : r - 1 ≤ j) :
    (j.rencontreNumber (r - 1) : ℤ) - (r : ℤ) * (j.rencontreNumber r : ℤ) =
      (-1 : ℤ) ^ (j + 1 - r) * (j.choose (r - 1) : ℤ) := by
  have h := rencontreNumber_sub_succ_mul hj
  have hr : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  have hrcast : ((r - 1 : ℕ) + 1 : ℤ) = (r : ℤ) := by exact_mod_cast hr
  have hexp : j - (r - 1) = j + 1 - r := by omega
  rwa [hr, hrcast, hexp] at h

/-- Specialization of `Nat.rencontreNumber_pred_sub_mul` when $r \le j$, written with exponent
$j - r + 1$. -/
theorem rencontreNumber_pred_sub_mul_of_le {j r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) :
    (j.rencontreNumber (r - 1) : ℤ) - (r : ℤ) * (j.rencontreNumber r : ℤ) =
      (-1 : ℤ) ^ (j - r + 1) * (j.choose (r - 1) : ℤ) := by
  rw [rencontreNumber_pred_sub_mul hr1 (by omega), show j + 1 - r = j - r + 1 by omega]

private lemma coeff_derangementSeries_mul_rescale_neg_one_rat (k : ℕ) :
    PowerSeries.coeff k
        (PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ) *
          PowerSeries.derangementSeries ℚ) =
      if Even k then 1 else 0 := by
  let F : ℚ⟦X⟧ :=
    PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ) *
      PowerSeries.derangementSeries ℚ
  have hprod : (1 - PowerSeries.X ^ 2) * F = 1 := by
    dsimp only [F]
    rw [mul_comm (PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ))]
    exact PowerSeries.one_sub_X_sq_mul_derangementSeries_mul_rescale_neg_one ℚ
  have hrec_ps : F = 1 + PowerSeries.X ^ 2 * F := by
    linear_combination hprod
  have hpair : ∀ n : ℕ,
      PowerSeries.coeff n F = (if Even n then 1 else 0) ∧
        PowerSeries.coeff (n + 1) F = (if Even (n + 1) then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h0 := congrArg (PowerSeries.coeff 0) hrec_ps
        rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul'] at h0
        simpa using h0
      · have h1 := congrArg (PowerSeries.coeff 1) hrec_ps
        rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul'] at h1
        simpa using h1
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hm2 := congrArg (PowerSeries.coeff (m + 2)) hrec_ps
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul'] at hm2
      simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, show 2 ≤ m + 2 by omega,
        Nat.add_sub_cancel, zero_add] at hm2
      have heven : Even (m + 2) ↔ Even m := by
        simp [Nat.even_add]
      rw [hm2, ih.1]
      simp [heven]
  exact (hpair k).1

/-- Alternating binomial convolution of subfactorials: for every $k \in \mathbb{N}$,
$\sum_{r=0}^k (-1)^r \binom{k}{r} d_r d_{k - r}$ equals $k!$ if $k$ is even and $0$ if $k$ is
odd. -/
theorem sum_alternating_choose_mul_numDerangements (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ r * (k.choose r : ℤ) * (numDerangements r : ℤ) *
          (numDerangements (k - r) : ℤ) =
      if Even k then (k.factorial : ℤ) else 0 := by
  have hcoeff := coeff_derangementSeries_mul_rescale_neg_one_rat k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s ↦ PowerSeries.coeff r
      (PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ)) *
      PowerSeries.coeff s (PowerSeries.derangementSeries ℚ))] at hcoeff
  have hmul : (k.factorial : ℚ) *
      (∑ r ∈ Finset.range (k + 1),
        PowerSeries.coeff r (PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ)) *
          PowerSeries.coeff (k - r) (PowerSeries.derangementSeries ℚ)) =
      (k.factorial : ℚ) * (if Even k then (1 : ℚ) else 0) :=
    congrArg ((k.factorial : ℚ) * ·) hcoeff
  rw [Finset.mul_sum] at hmul
  have hsum_eq :
      ∑ r ∈ Finset.range (k + 1),
        (k.factorial : ℚ) *
          (PowerSeries.coeff r (PowerSeries.rescale (-1 : ℚ) (PowerSeries.derangementSeries ℚ)) *
            PowerSeries.coeff (k - r) (PowerSeries.derangementSeries ℚ)) =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ r * (k.choose r : ℚ) * (numDerangements r : ℚ) *
          (numDerangements (k - r) : ℚ) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Finset.mem_range_succ_iff.mp hr
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_derangementSeries,
      PowerSeries.coeff_derangementSeries]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hchoose : ((k.choose r : ℚ)) * (r.factorial : ℚ) * ((k - r).factorial : ℚ) =
        (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
    have hc0 : (k.choose r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrk).ne'
    have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hkr0 : ((k - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
    rw [← hchoose]
    field_simp
  rw [hsum_eq] at hmul
  have hrhs : (k.factorial : ℚ) * (if Even k then (1 : ℚ) else 0) =
      ((if Even k then (k.factorial : ℤ) else 0 : ℤ) : ℚ) := by
    split_ifs <;> simp
  rw [hrhs] at hmul
  exact_mod_cast hmul

end Nat
