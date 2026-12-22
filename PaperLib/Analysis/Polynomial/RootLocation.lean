module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Irreducible.Basic
import TauCeti.Analysis.Polynomial.Irreducible.Complex
import TauCeti.Analysis.Polynomial.Order

/-!
# Polynomial Root Location: Eneström–Kakeya, Fujiwara–Kojima, Pellet, and Perron

Explicit coefficient-driven root enclosures, Rouché disk/annulus root counts, and Perron
irreducibility criteria for univariate polynomials:

1. **Eneström–Kakeya monotone bounds and ratio annulus**: nondecreasing nonnegative coefficients
   with $a_n > 0$ confine complex roots of $p \in \mathbb{R}[X]$ to $\|z\| \le 1$
   (`Polynomial.norm_le_one_of_monotone_coeff`), dual nonincreasing coefficients exclude
   $\{|z| < 1\}$ (`Polynomial.one_le_norm_of_antitone_coeff`), and strictly positive coefficients
   enclose roots in $\alpha_n(p) \le \|z\| \le \beta_n(p)$ between `Polynomial.enestromLower` and
   `Polynomial.enestromUpper` (`Polynomial.enestromLower_le_norm_and_norm_le_enestromUpper`).
2. **Fujiwara and Kojima root-bound radii**: over any normed division ring $K$,
   `Polynomial.fujiwaraBound` bounds all roots of nonzero $p \in K[X]$
   (`Polynomial.IsRoot.norm_le_fujiwaraBound`), and when $a_k \neq 0$ for $1 \le k \le \deg^+ p$,
   `Polynomial.fujiwaraBound_le_kojimaBound` yields `Polynomial.IsRoot.norm_le_kojimaBound`.
3. **Pellet's root-separation theorem and Perron's irreducibility criterion**: bridging
   `TauCeti.rouche_add` with `Polynomial.finsum_analyticOrderNatAt_eval_ball`, strict single-term
   dominance at $r > 0$ yields circle nonvanishing (`Polynomial.eval_ne_zero_of_pellet`), exact
   open-disk root count $k$ (`Polynomial.card_roots_lt_eq_of_pellet`), and closed-annulus
   zero-freeness (`Polynomial.eval_ne_zero_annulus_of_pellet`). Specializing to monic
   $p \in \mathbb{Z}[X]$ at $r = 1$, $k = \deg p - 1$ proves irreducibility in $\mathbb{Z}[X]$
   (`Polynomial.Monic.irreducible_of_perron`) and $\mathbb{Q}[X]$
   (`Polynomial.Monic.irreducible_map_rat_of_perron`).

## Main declarations

- `Polynomial.enestromLower`, `Polynomial.enestromUpper`,
  `Polynomial.enestromLower_le_norm_and_norm_le_enestromUpper`
- `Polynomial.fujiwaraBound`, `Polynomial.kojimaBound`, `Polynomial.IsRoot.norm_le_fujiwaraBound`,
  `Polynomial.fujiwaraBound_le_kojimaBound`, `Polynomial.IsRoot.norm_le_kojimaBound`
- `Polynomial.analyticOrderNatAt_eval`, `Polynomial.finsum_analyticOrderNatAt_eval_ball`,
  `Polynomial.card_roots_lt_eq_of_pellet`, `Polynomial.eval_ne_zero_annulus_of_pellet`
- `Polynomial.Monic.irreducible_of_perron`, `Polynomial.Monic.irreducible_map_rat_of_perron`,
  `Polynomial.exists_root_mem_enestrom_annulus_quadratic`,
  `Polynomial.irreducible_X_cube_add_four_X_sq_add_X_sub_one`,
  `Polynomial.irreducible_rat_X_cube_add_four_X_sq_add_X_sub_one`

## References

* Ziqi Liu, *Examples on the sharpness of an inequality about multiplicities over hyperfields*,
  arXiv:2010.09492 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace Polynomial

/-! ### Eneström–Kakeya monotone coefficient bounds and ratio annulus -/

section EnestromKakeya

private lemma one_sub_mul_sum_range_succ {R : Type*} [CommRing R] (a : ℕ → R) (z : R) (n : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (n + 1), a k * z ^ k =
      a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k) * z ^ (k + 1)) - a n * z ^ (n + 1) := by
  induction n with
  | zero => rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (fun k ↦ (a (k + 1) - a k) * _)]
    ring

private lemma add_sum_range_sub_eq (a : ℕ → ℝ) (n : ℕ) :
    a 0 + (∑ k ∈ Finset.range n, (a (k + 1) - a k)) = a n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma sum_range_sub_add_eq (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k - a (k + 1))) + a n = a 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; linarith

private lemma aeval_complex_eq_sum_range_succ {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (z : ℂ) :
    aeval z p = ∑ k ∈ Finset.range (n + 1), (p.coeff k : ℂ) * z ^ k := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hdeg))]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.real_smul

private lemma aeval_coe_real (p : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) p = ((Polynomial.eval x p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial m a => simp

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    rcases eq_or_ne m k with rfl | hmk <;> simp_all [ne_comm]

/-- **Eneström–Kakeya monotone coefficient theorem (nondecreasing case).** If $p \in \mathbb{R}[X]$
vanishes above formal degree $n$ and satisfies $0 \le a_0 \le a_1 \le \dots \le a_n$ with
$a_n > 0$, then every complex root $z \in \mathbb{C}$ of $p$ satisfies $\|z\| \le 1$. -/
theorem norm_le_one_of_monotone_coeff {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (h0 : 0 ≤ p.coeff 0)
    (hmono : ∀ k < n, p.coeff k ≤ p.coeff (k + 1)) (hn : 0 < p.coeff n)
    {z : ℂ} (hz : aeval z p = 0) : ‖z‖ ≤ 1 := by
  by_contra! hgt
  let s : ℂ := ∑ k ∈ Finset.range n, ((p.coeff (k + 1) - p.coeff k : ℝ) : ℂ) * z ^ (k + 1)
  have htel : (p.coeff 0 : ℂ) + s = (p.coeff n : ℂ) * z ^ (n + 1) := by
    have hsum := one_sub_mul_sum_range_succ (fun k ↦ (p.coeff k : ℂ)) z n
    rw [← aeval_complex_eq_sum_range_succ hdeg z, hz, mul_zero] at hsum
    dsimp [s]; push_cast; linear_combination -hsum
  have hlhs : ‖(p.coeff 0 : ℂ) + s‖ ≤ p.coeff n * ‖z‖ ^ n := by
    calc ‖(p.coeff 0 : ℂ) + s‖ ≤ ‖(p.coeff 0 : ℂ)‖ + ‖s‖ := norm_add_le _ _
      _ ≤ p.coeff 0 + ∑ k ∈ Finset.range n, (p.coeff (k + 1) - p.coeff k) * ‖z‖ ^ (k + 1) := by
          gcongr
          · rw [Complex.norm_real, Real.norm_of_nonneg h0]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
            have hdiff := sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff, norm_pow]
      _ ≤ p.coeff 0 * ‖z‖ ^ n + ∑ k ∈ Finset.range n, (p.coeff (k + 1) - p.coeff k) * ‖z‖ ^ n :=
          add_le_add (le_mul_of_one_le_right h0 (one_le_pow₀ hgt.le))
            (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hgt.le (Finset.mem_range.mp hk))
              (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk))))
      _ = p.coeff n * ‖z‖ ^ n := by rw [← Finset.sum_mul, ← add_mul, add_sum_range_sub_eq p.coeff n]
  have hrhs : ‖(p.coeff n : ℂ) * z ^ (n + 1)‖ = p.coeff n * ‖z‖ ^ (n + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le, norm_pow]
  rw [htel, hrhs] at hlhs
  have hlt : p.coeff n * ‖z‖ ^ n < p.coeff n * ‖z‖ ^ (n + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (mul_pos hn (pow_pos (by linarith) n)) hgt
  linarith

/-- Real-root specialization of `Polynomial.norm_le_one_of_monotone_coeff`. -/
theorem IsRoot.abs_le_one_of_monotone_coeff {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (h0 : 0 ≤ p.coeff 0)
    (hmono : ∀ k < n, p.coeff k ≤ p.coeff (k + 1)) (hn : 0 < p.coeff n)
    {x : ℝ} (hx : p.IsRoot x) : |x| ≤ 1 := by
  have hz : aeval (x : ℂ) p = 0 := by rw [aeval_coe_real, hx.eq_zero, Complex.ofReal_zero]
  simpa [Complex.norm_real] using norm_le_one_of_monotone_coeff hdeg h0 hmono hn hz

/-- **Eneström–Kakeya monotone coefficient theorem (nonincreasing dual).** If $p \in \mathbb{R}[X]$
vanishes above formal degree $n$ and satisfies $a_0 \ge a_1 \ge \dots \ge a_n \ge 0$ with
$a_0 > 0$, then every complex root $z \in \mathbb{C}$ of $p$ satisfies $1 \le \|z\|$. -/
theorem one_le_norm_of_antitone_coeff {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (h0 : 0 < p.coeff 0)
    (hanti : ∀ k < n, p.coeff (k + 1) ≤ p.coeff k) (hn : 0 ≤ p.coeff n)
    {z : ℂ} (hz : aeval z p = 0) : 1 ≤ ‖z‖ := by
  by_contra! hlt
  let s : ℂ := ∑ k ∈ Finset.range n, ((p.coeff k - p.coeff (k + 1) : ℝ) : ℂ) * z ^ (k + 1)
  have htel : (p.coeff 0 : ℂ) = s + (p.coeff n : ℂ) * z ^ (n + 1) := by
    have hsum := one_sub_mul_sum_range_succ (fun k ↦ (p.coeff k : ℂ)) z n
    rw [← aeval_complex_eq_sum_range_succ hdeg z, hz, mul_zero] at hsum
    have hneg : ∑ k ∈ Finset.range n, ((p.coeff (k + 1) : ℂ) - p.coeff k) * z ^ (k + 1) = -s := by
      dsimp [s]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; ring
    rw [hneg] at hsum; linear_combination -hsum
  have hpow_le : ∀ m : ℕ, ‖z‖ ^ (m + 1) ≤ ‖z‖ := fun m ↦ by
    rw [pow_succ']
    exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hlt.le)
  have hbound : p.coeff 0 ≤ p.coeff 0 * ‖z‖ := by
    calc p.coeff 0 = ‖s + (p.coeff n : ℂ) * z ^ (n + 1)‖ := by
            rw [← htel, Complex.norm_real, Real.norm_of_nonneg h0.le]
      _ ≤ (∑ k ∈ Finset.range n, (p.coeff k - p.coeff (k + 1)) * ‖z‖ ^ (k + 1)) +
            p.coeff n * ‖z‖ ^ (n + 1) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
            have hdiff := sub_nonneg.mpr (hanti k (Finset.mem_range.mp hk))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff, norm_pow]
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn, norm_pow]
      _ ≤ (∑ k ∈ Finset.range n, (p.coeff k - p.coeff (k + 1)) * ‖z‖) + p.coeff n * ‖z‖ :=
          add_le_add (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpow_le k)
            (sub_nonneg.mpr (hanti k (Finset.mem_range.mp hk))))
            (mul_le_mul_of_nonneg_left (hpow_le n) hn)
      _ = p.coeff 0 * ‖z‖ := by rw [← Finset.sum_mul, ← add_mul, sum_range_sub_add_eq p.coeff n]
  linarith [show p.coeff 0 * ‖z‖ < p.coeff 0 by simpa using mul_lt_mul_of_pos_left hlt h0]

/-- Open-unit-disk zero-freeness form of `Polynomial.one_le_norm_of_antitone_coeff`. -/
theorem aeval_ne_zero_of_antitone_coeff_of_norm_lt_one {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (h0 : 0 < p.coeff 0)
    (hanti : ∀ k < n, p.coeff (k + 1) ≤ p.coeff k) (hn : 0 ≤ p.coeff n)
    {z : ℂ} (hz : ‖z‖ < 1) : aeval z p ≠ 0 :=
  fun hroot ↦ (one_le_norm_of_antitone_coeff hdeg h0 hanti hn hroot).not_gt hz

/-- Real-root specialization of `Polynomial.one_le_norm_of_antitone_coeff`. -/
theorem IsRoot.one_le_abs_of_antitone_coeff {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ k > n, p.coeff k = 0) (h0 : 0 < p.coeff 0)
    (hanti : ∀ k < n, p.coeff (k + 1) ≤ p.coeff k) (hn : 0 ≤ p.coeff n)
    {x : ℝ} (hx : p.IsRoot x) : 1 ≤ |x| := by
  have hz : aeval (x : ℂ) p = 0 := by rw [aeval_coe_real, hx.eq_zero, Complex.ofReal_zero]
  simpa [Complex.norm_real] using one_le_norm_of_antitone_coeff hdeg h0 hanti hn hz

/-- Lower Eneström–Kakeya ratio bound $\alpha_n(p) = \min_{0 \le k < n} \frac{a_k}{a_{k+1}}$ of
$p \in \mathbb{R}[X]$ at formal degree $n \ge 1$, defaulting to $0$ when $n = 0$. -/
noncomputable def enestromLower (n : ℕ) (p : ℝ[X]) : ℝ :=
  if h : 1 ≤ n then
    (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun k ↦
      p.coeff k / p.coeff (k + 1)
  else 0

/-- Upper Eneström–Kakeya ratio bound $\beta_n(p) = \max_{0 \le k < n} \frac{a_k}{a_{k+1}}$ of
$p \in \mathbb{R}[X]$ at formal degree $n \ge 1$, defaulting to $0$ when $n = 0$. -/
noncomputable def enestromUpper (n : ℕ) (p : ℝ[X]) : ℝ :=
  if h : 1 ≤ n then
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) fun k ↦
      p.coeff k / p.coeff (k + 1)
  else 0

/-- Definitional unfolding of `Polynomial.enestromLower`. -/
theorem enestromLower_def (n : ℕ) (p : ℝ[X]) :
    enestromLower n p = if h : 1 ≤ n then
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun k ↦
        p.coeff k / p.coeff (k + 1)
    else 0 := by rfl

/-- Definitional unfolding of `Polynomial.enestromUpper`. -/
theorem enestromUpper_def (n : ℕ) (p : ℝ[X]) :
    enestromUpper n p = if h : 1 ≤ n then
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) fun k ↦
        p.coeff k / p.coeff (k + 1)
    else 0 := by rfl

/-- At degree bound `0`, `Polynomial.enestromLower 0 p` vanishes. -/
@[simp, grind =] theorem enestromLower_zero (p : ℝ[X]) : enestromLower 0 p = 0 := by
  simp [enestromLower]

/-- At degree bound `0`, `Polynomial.enestromUpper 0 p` vanishes. -/
@[simp, grind =] theorem enestromUpper_zero (p : ℝ[X]) : enestromUpper 0 p = 0 := by
  simp [enestromUpper]

/-- At degree bound `1`, `Polynomial.enestromLower 1 p` equals `p.coeff 0 / p.coeff 1`. -/
@[simp, grind =] theorem enestromLower_one (p : ℝ[X]) :
    enestromLower 1 p = p.coeff 0 / p.coeff 1 := by simp [enestromLower]

/-- At degree bound `1`, `Polynomial.enestromUpper 1 p` equals `p.coeff 0 / p.coeff 1`. -/
@[simp, grind =] theorem enestromUpper_one (p : ℝ[X]) :
    enestromUpper 1 p = p.coeff 0 / p.coeff 1 := by simp [enestromUpper]

/-- Every ratio $a_k / a_{k+1}$ ($k < n$) is at least `enestromLower n p`. -/
theorem enestromLower_le_div {n k : ℕ} (hk : k < n) (p : ℝ[X]) :
    enestromLower n p ≤ p.coeff k / p.coeff (k + 1) := by
  simp only [enestromLower_def, show 1 ≤ n by omega, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hk)

/-- Characterization of lower bounds on `enestromLower n p` when $1 \le n$. -/
theorem le_enestromLower_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} {c : ℝ} :
    c ≤ enestromLower n p ↔ ∀ k < n, c ≤ p.coeff k / p.coeff (k + 1) := by
  simp only [enestromLower_def, hn, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_range]

/-- Every ratio $a_k / a_{k+1}$ ($k < n$) is at most `enestromUpper n p`. -/
theorem div_le_enestromUpper {n k : ℕ} (hk : k < n) (p : ℝ[X]) :
    p.coeff k / p.coeff (k + 1) ≤ enestromUpper n p := by
  simp only [enestromUpper_def, show 1 ≤ n by omega, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ p.coeff j / p.coeff (j + 1)) (Finset.mem_range.mpr hk)

/-- Characterization of upper bounds on `enestromUpper n p` when $1 \le n$. -/
theorem enestromUpper_le_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} {c : ℝ} :
    enestromUpper n p ≤ c ↔ ∀ k < n, p.coeff k / p.coeff (k + 1) ≤ c := by
  simp only [enestromUpper_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_range]

/-- `enestromLower n p` never exceeds `enestromUpper n p`. -/
theorem enestromLower_le_enestromUpper (n : ℕ) (p : ℝ[X]) :
    enestromLower n p ≤ enestromUpper n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact (enestromLower_le_div hn p).trans (div_le_enestromUpper hn p)

/-- Strict positivity of `enestromLower n p` for positive coefficients. -/
theorem enestromLower_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    0 < enestromLower n p := by
  simp only [enestromLower_def, hn, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_range]
  exact fun k hk ↦ div_pos (hpos k (by omega)) (hpos (k + 1) (by omega))

/-- Strict positivity of `enestromUpper n p` for positive coefficients. -/
theorem enestromUpper_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hpos : ∀ k ≤ n, 0 < p.coeff k) :
    0 < enestromUpper n p :=
  (enestromLower_pos hn hpos).trans_le (enestromLower_le_enestromUpper n p)

private lemma aeval_div_comp_C_mul_X {p : ℝ[X]} {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : aeval z p = 0) : aeval (z / (c : ℂ)) (p.comp (C c * X)) = 0 := by
  rw [aeval_comp]; simpa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')] using hz

/-- **Eneström–Kakeya lower ratio bound**: if $1 \le n$, $p \in \mathbb{R}[X]$ vanishes above $n$,
and $a_k > 0$ for $0 \le k \le n$, then every complex root $z$ satisfies $\alpha_n(p) \le \|z\|$. -/
theorem enestromLower_le_norm {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : aeval z p = 0) : enestromLower n p ≤ ‖z‖ := by
  set α := enestromLower n p; have hα : 0 < α := enestromLower_pos hn hpos
  set r := p.comp (C α * X)
  have hr_deg : ∀ k > n, r.coeff k = 0 := fun k hk ↦ by
    rw [coeff_comp_C_mul_X, hdeg k hk, zero_mul]
  have hr0 : 0 < r.coeff 0 := by simpa [r, coeff_comp_C_mul_X] using hpos 0 (Nat.zero_le n)
  have hr_anti : ∀ k < n, r.coeff (k + 1) ≤ r.coeff k := fun k hk ↦ by
    rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X, pow_succ]
    have hmul := (le_div_iff₀ (hpos (k + 1) (by omega))).mp (enestromLower_le_div hk p)
    calc p.coeff (k + 1) * (α ^ k * α) = (α * p.coeff (k + 1)) * α ^ k := by ring
      _ ≤ p.coeff k * α ^ k := mul_le_mul_of_nonneg_right hmul (pow_nonneg hα.le k)
  have hrn : 0 ≤ r.coeff n := by
    rw [coeff_comp_C_mul_X]; exact mul_nonneg (hpos n le_rfl).le (pow_nonneg hα.le n)
  have h1 := one_le_norm_of_antitone_coeff hr_deg hr0 hr_anti hrn (aeval_div_comp_C_mul_X hα hz)
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, one_le_div hα] at h1

/-- **Eneström–Kakeya upper ratio bound**: if $1 \le n$, $p \in \mathbb{R}[X]$ vanishes above $n$,
and $a_k > 0$ for $0 \le k \le n$, then every complex root $z$ satisfies $\|z\| \le \beta_n(p)$. -/
theorem norm_le_enestromUpper {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : aeval z p = 0) : ‖z‖ ≤ enestromUpper n p := by
  set β := enestromUpper n p; have hβ : 0 < β := enestromUpper_pos hn hpos
  set q := p.comp (C β * X)
  have hq_deg : ∀ k > n, q.coeff k = 0 := fun k hk ↦ by
    rw [coeff_comp_C_mul_X, hdeg k hk, zero_mul]
  have hq0 : 0 ≤ q.coeff 0 := by simpa [q, coeff_comp_C_mul_X] using (hpos 0 (Nat.zero_le n)).le
  have hq_mono : ∀ k < n, q.coeff k ≤ q.coeff (k + 1) := fun k hk ↦ by
    rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X, pow_succ]
    have hmul := (div_le_iff₀ (hpos (k + 1) (by omega))).mp (div_le_enestromUpper hk p)
    calc p.coeff k * β ^ k ≤ (β * p.coeff (k + 1)) * β ^ k :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hβ.le k)
      _ = p.coeff (k + 1) * (β ^ k * β) := by ring
  have hqn : 0 < q.coeff n := by
    rw [coeff_comp_C_mul_X]; exact mul_pos (hpos n le_rfl) (pow_pos hβ n)
  have h1 := norm_le_one_of_monotone_coeff hq_deg hq0 hq_mono hqn (aeval_div_comp_C_mul_X hβ hz)
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ.le, div_le_one hβ] at h1

/-- **Eneström–Kakeya two-sided ratio annulus**: if $1 \le n$, $p \in \mathbb{R}[X]$ vanishes above
$n$, and $a_k > 0$ for $0 \le k \le n$, then every complex root $z$ satisfies
$\alpha_n(p) \le \|z\| \le \beta_n(p)$. -/
theorem enestromLower_le_norm_and_norm_le_enestromUpper {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : aeval z p = 0) : enestromLower n p ≤ ‖z‖ ∧ ‖z‖ ≤ enestromUpper n p :=
  ⟨enestromLower_le_norm hn hdeg hpos hz, norm_le_enestromUpper hn hdeg hpos hz⟩

end EnestromKakeya

/-! ### Fujiwara and Kojima root-bound radii -/

section FujiwaraKojima

variable {K : Type*} [NormedDivisionRing K]

/-- **Fujiwara's root-bound radius** $B_{\mathrm{Fuj}}(p) \in \mathbb{R}$ over a normed division
ring $K$: $0$ when $\deg^+ p = 0$, and for $n = \deg^+ p \ge 1$ equal to
$2 \max((\|a_0\| / (2 \|a_n\|))^{1/n}, \max_{1 \le k < n} (\|a_k\| / \|a_n\|)^{1/(n - k)})$. -/
noncomputable def fujiwaraBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    2 * max ((‖p.coeff 0‖ / (2 * ‖p.leadingCoeff‖)) ^ (1 / (p.natDegree : ℝ)))
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦
        (‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊) ^ (1 / ((p.natDegree - k : ℕ) : ℝ)))

/-- **Kojima's root-bound radius** $B_{\mathrm{Koj}}(p) \in \mathbb{R}$ over a normed division
ring $K$: $0$ when $\deg^+ p = 0$, and for $n = \deg^+ p \ge 1$ equal to
$\max(\|a_0\| / \|a_1\|, \max_{1 \le k < n} (2 \|a_k\| / \|a_{k+1}\|))$. -/
noncomputable def kojimaBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    max (‖p.coeff 0‖ / ‖p.coeff 1‖)
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ 2 * ‖p.coeff k‖₊ / ‖p.coeff (k + 1)‖₊)

/-- Definitional unfolding of `Polynomial.fujiwaraBound`. -/
theorem fujiwaraBound_def (p : K[X]) :
    p.fujiwaraBound = if p.natDegree = 0 then 0 else
      2 * max ((‖p.coeff 0‖ / (2 * ‖p.leadingCoeff‖)) ^ (1 / (p.natDegree : ℝ)))
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦
          (‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊) ^ (1 / ((p.natDegree - k : ℕ) : ℝ))) := by rfl

/-- Definitional unfolding of `Polynomial.kojimaBound`. -/
theorem kojimaBound_def (p : K[X]) :
    p.kojimaBound = if p.natDegree = 0 then 0 else
      max (‖p.coeff 0‖ / ‖p.coeff 1‖)
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ 2 * ‖p.coeff k‖₊ / ‖p.coeff (k + 1)‖₊) := by rfl

/-- Positive-degree formula for `fujiwaraBound`. -/
theorem fujiwaraBound_of_natDegree_ne_zero {p : K[X]} (hne : p.natDegree ≠ 0) :
    p.fujiwaraBound = 2 * max ((‖p.coeff 0‖ / (2 * ‖p.leadingCoeff‖)) ^ (1 / (p.natDegree : ℝ)))
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦
        (‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊) ^ (1 / ((p.natDegree - k : ℕ) : ℝ))) := by
  simp only [fujiwaraBound_def, hne, ↓reduceIte]

/-- Positive-degree formula for `kojimaBound`. -/
theorem kojimaBound_of_natDegree_ne_zero {p : K[X]} (hne : p.natDegree ≠ 0) :
    p.kojimaBound = max (‖p.coeff 0‖ / ‖p.coeff 1‖)
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ 2 * ‖p.coeff k‖₊ / ‖p.coeff (k + 1)‖₊) := by
  simp only [kojimaBound_def, hne, ↓reduceIte]

/-- The Fujiwara root bound of the zero polynomial is `0`. -/
@[simp, grind =] theorem fujiwaraBound_zero : (0 : K[X]).fujiwaraBound = 0 := by
  simp [fujiwaraBound]

/-- The Fujiwara root bound of a constant polynomial `C a` is `0`. -/
@[simp, grind =] theorem fujiwaraBound_C (a : K) : (C a).fujiwaraBound = 0 := by
  simp [fujiwaraBound]

/-- The Fujiwara root bound of the unit polynomial `1` is `0`. -/
@[simp, grind =] theorem fujiwaraBound_one : (1 : K[X]).fujiwaraBound = 0 := fujiwaraBound_C 1

/-- The Fujiwara root bound is nonnegative. -/
@[simp] theorem fujiwaraBound_nonneg (p : K[X]) : 0 ≤ p.fujiwaraBound := by
  rw [fujiwaraBound_def]; split_ifs <;> positivity

/-- The Fujiwara root bound of a linear monic polynomial `X - C a` is `‖a‖`. -/
@[simp, grind =] theorem fujiwaraBound_X_sub_C (a : K) : (X - C a).fujiwaraBound = ‖a‖ := by
  have hdeg : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  rw [fujiwaraBound_of_natDegree_ne_zero (hdeg ▸ one_ne_zero), hdeg, (monic_X_sub_C a).leadingCoeff]
  simp only [Nat.cast_one, div_one, Real.rpow_one, coeff_sub, coeff_X_zero, coeff_C_zero,
    zero_sub, norm_neg, norm_one, mul_one, Finset.Ico_self, Finset.sup_empty]
  change 2 * max (‖a‖ / 2) 0 = ‖a‖; rw [max_eq_left (by positivity)]; ring

/-- The Fujiwara root bound of a linear monic polynomial `X + C a` is `‖a‖`. -/
@[simp, grind =] theorem fujiwaraBound_X_add_C (a : K) : (X + C a).fujiwaraBound = ‖a‖ := by
  simpa [sub_neg_eq_add] using fujiwaraBound_X_sub_C (-a)

/-- The Fujiwara root bound of the indeterminate `X` is `0`. -/
@[simp, grind =] theorem fujiwaraBound_X : (X : K[X]).fujiwaraBound = 0 := by
  simpa using fujiwaraBound_X_sub_C (0 : K)

/-- The Kojima root bound of the zero polynomial is `0`. -/
@[simp, grind =] theorem kojimaBound_zero : (0 : K[X]).kojimaBound = 0 := by simp [kojimaBound]

/-- The Kojima root bound of a constant polynomial `C a` is `0`. -/
@[simp, grind =] theorem kojimaBound_C (a : K) : (C a).kojimaBound = 0 := by simp [kojimaBound]

/-- The Kojima root bound of the unit polynomial `1` is `0`. -/
@[simp, grind =] theorem kojimaBound_one : (1 : K[X]).kojimaBound = 0 := kojimaBound_C 1

/-- The Kojima root bound is nonnegative. -/
@[simp] theorem kojimaBound_nonneg (p : K[X]) : 0 ≤ p.kojimaBound := by
  rw [kojimaBound_def]; split_ifs <;> positivity

/-- The Kojima root bound of a linear monic polynomial `X - C a` is `‖a‖`. -/
@[simp, grind =] theorem kojimaBound_X_sub_C (a : K) : (X - C a).kojimaBound = ‖a‖ := by
  have hdeg : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  rw [kojimaBound_of_natDegree_ne_zero (hdeg ▸ one_ne_zero), hdeg]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_neg, coeff_X_one,
    coeff_C_of_ne_zero one_ne_zero, sub_zero, norm_one, div_one, Finset.Ico_self, Finset.sup_empty]
  exact max_eq_left (norm_nonneg a)

/-- The Kojima root bound of a linear monic polynomial `X + C a` is `‖a‖`. -/
@[simp, grind =] theorem kojimaBound_X_add_C (a : K) : (X + C a).kojimaBound = ‖a‖ := by
  simpa [sub_neg_eq_add] using kojimaBound_X_sub_C (-a)

/-- The Kojima root bound of the indeterminate `X` is `0`. -/
@[simp, grind =] theorem kojimaBound_X : (X : K[X]).kojimaBound = 0 := by
  simpa using kojimaBound_X_sub_C (0 : K)

private lemma norm_coeff_zero_le_of_fujiwaraBound {p : K[X]} (hn : 1 ≤ p.natDegree) :
    ‖p.coeff 0‖ ≤ 2 * ‖p.leadingCoeff‖ * (p.fujiwaraBound / 2) ^ p.natDegree := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  have hc0 : 0 ≤ p.fujiwaraBound / 2 := div_nonneg (fujiwaraBound_nonneg p) zero_le_two
  have hle : (‖p.coeff 0‖ / (2 * ‖p.leadingCoeff‖)) ^ (1 / (p.natDegree : ℝ)) ≤
      p.fujiwaraBound / 2 := by
    rw [fujiwaraBound_of_natDegree_ne_zero (by omega), mul_div_cancel_left₀ _ two_ne_zero]
    exact le_max_left _ _
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hc0 (by positivity),
    Real.rpow_natCast] at hle
  linarith [(div_le_iff₀ (mul_pos zero_lt_two (norm_pos_iff.mpr hlc))).mp hle]

private lemma norm_coeff_le_of_fujiwaraBound {p : K[X]} {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < p.natDegree) :
    ‖p.coeff k‖ ≤ ‖p.leadingCoeff‖ * (p.fujiwaraBound / 2) ^ (p.natDegree - k) := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega))
  have hsub_pos : 0 < p.natDegree - k := by omega
  have hc0 : 0 ≤ p.fujiwaraBound / 2 := div_nonneg (fujiwaraBound_nonneg p) zero_le_two
  let term : ℕ → ℝ≥0 := fun j ↦
    (‖p.coeff j‖₊ / ‖p.leadingCoeff‖₊) ^ (1 / ((p.natDegree - j : ℕ) : ℝ))
  have hsup : term k ≤ (Finset.Ico 1 p.natDegree).sup term :=
    Finset.le_sup (Finset.mem_Ico.mpr ⟨hk1, hkn⟩)
  have hcoe : (‖p.coeff k‖ / ‖p.leadingCoeff‖) ^ (1 / ((p.natDegree - k : ℕ) : ℝ)) ≤
      ↑((Finset.Ico 1 p.natDegree).sup term) := by exact_mod_cast hsup
  have hle : (‖p.coeff k‖ / ‖p.leadingCoeff‖) ^ (1 / ((p.natDegree - k : ℕ) : ℝ)) ≤
      p.fujiwaraBound / 2 := by
    rw [fujiwaraBound_of_natDegree_ne_zero (by omega), mul_div_cancel_left₀ _ two_ne_zero]
    exact hcoe.trans (le_max_right _ _)
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hc0 (by positivity),
    Real.rpow_natCast] at hle
  linarith [(div_le_iff₀ (norm_pos_iff.mpr hlc)).mp hle]

private lemma two_mul_pow_add_sum_Ico_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) : 2 * q ^ n + (∑ k ∈ Finset.Ico 1 n, q ^ (n - k)) < 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp only [pow_one, Finset.Ico_self, Finset.sum_empty, add_zero]; linarith
  | succ m hm ih =>
    have hsum : ∑ k ∈ Finset.Ico 1 m, q ^ (m + 1 - k) = q * ∑ k ∈ Finset.Ico 1 m, q ^ (m - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := (Finset.mem_Ico.mp hk).2
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    calc 2 * q ^ (m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), q ^ (m + 1 - k)
        = 2 * q ^ (m + 1) + ((∑ k ∈ Finset.Ico 1 m, q ^ (m + 1 - k)) + q) := by
          rw [Finset.sum_Ico_succ_top hm, show m + 1 - m = 1 by omega, pow_one]
      _ = q * (2 * q ^ m + ∑ k ∈ Finset.Ico 1 m, q ^ (m - k)) + q := by rw [hsum, pow_succ']; ring
      _ < 1 := by nlinarith

/-- **Fujiwara's root-bound theorem.** For any nonzero polynomial $p \in K[X]$ over a normed
division ring $K$, every root $z \in K$ of $p$ satisfies $\|z\| \le B_{\mathrm{Fuj}}(p)$. -/
theorem IsRoot.norm_le_fujiwaraBound {p : K[X]} (hp : p ≠ 0) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ p.fujiwaraBound := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hn
  · rw [eq_C_of_natDegree_eq_zero hdeg0] at hp hz
    exact absurd (C_eq_zero.mpr (by simpa using hz.eq_zero)) hp
  · by_contra! hgt
    set n := p.natDegree; set c := p.fujiwaraBound / 2
    have hc0 : 0 ≤ c := div_nonneg (fujiwaraBound_nonneg p) zero_le_two
    have hz_pos : 0 < ‖z‖ := by linarith [show 2 * c = p.fujiwaraBound by ring]
    have hlc_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
    set q := c / ‖z‖
    have hq_half : q < 1 / 2 := by
      rw [div_lt_iff₀ hz_pos]; linarith [show 2 * c = p.fujiwaraBound by ring]
    have hqz : q * ‖z‖ = c := div_mul_cancel₀ c hz_pos.ne'
    have heval : p.leadingCoeff * z ^ n = -∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
      have h := hz.eq_zero; rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at h
      exact eq_neg_of_add_eq_zero_right h
    have hrange_split : ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k =
        ‖p.coeff 0‖ + ∑ k ∈ Finset.Ico 1 n, ‖p.coeff k‖ * ‖z‖ ^ k := by
      have hins : insert 0 (Finset.Ico 1 n) = Finset.range n := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [← hins, Finset.sum_insert (by simp), pow_zero, mul_one]
    have hmain : ‖p.leadingCoeff‖ * ‖z‖ ^ n ≤
        ‖p.leadingCoeff‖ * ‖z‖ ^ n * (2 * q ^ n + ∑ k ∈ Finset.Ico 1 n, q ^ (n - k)) := by
      calc ‖p.leadingCoeff‖ * ‖z‖ ^ n = ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by
              rw [← norm_pow, ← norm_mul, heval, norm_neg]
        _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow])
        _ = ‖p.coeff 0‖ + ∑ k ∈ Finset.Ico 1 n, ‖p.coeff k‖ * ‖z‖ ^ k := hrange_split
        _ ≤ ‖p.leadingCoeff‖ * ‖z‖ ^ n * (2 * q ^ n) +
            ∑ k ∈ Finset.Ico 1 n, ‖p.leadingCoeff‖ * ‖z‖ ^ n * q ^ (n - k) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
            · calc ‖p.coeff 0‖ ≤ 2 * ‖p.leadingCoeff‖ * (q * ‖z‖) ^ n :=
                    hqz.symm ▸ norm_coeff_zero_le_of_fujiwaraBound hn
                _ = ‖p.leadingCoeff‖ * ‖z‖ ^ n * (2 * q ^ n) := by rw [mul_pow]; ring
            · obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
              have hpow : ‖z‖ ^ (n - k) * ‖z‖ ^ k = ‖z‖ ^ n := by
                rw [← pow_add, Nat.sub_add_cancel hkn.le]
              calc ‖p.coeff k‖ * ‖z‖ ^ k ≤ ‖p.leadingCoeff‖ * (q * ‖z‖) ^ (n - k) * ‖z‖ ^ k :=
                    hqz.symm ▸ mul_le_mul_of_nonneg_right
                      (norm_coeff_le_of_fujiwaraBound hk1 hkn) (pow_nonneg hz_pos.le k)
                _ = ‖p.leadingCoeff‖ * ‖z‖ ^ n * q ^ (n - k) := by
                    rw [mul_pow]; linear_combination ‖p.leadingCoeff‖ * q ^ (n - k) * hpow
        _ = ‖p.leadingCoeff‖ * ‖z‖ ^ n * (2 * q ^ n + ∑ k ∈ Finset.Ico 1 n, q ^ (n - k)) := by
            rw [← Finset.mul_sum, mul_add]
    linarith [mul_lt_mul_of_pos_left
      (two_mul_pow_add_sum_Ico_lt_one (div_nonneg hc0 hz_pos.le) hq_half hn)
      (mul_pos hlc_pos (pow_pos hz_pos n))]

/-- Algebra-evaluation form of `Polynomial.IsRoot.norm_le_fujiwaraBound`. -/
theorem norm_le_fujiwaraBound_of_aeval_eq_zero {R : Type*} [CommSemiring R] [Algebra R K]
    {p : R[X]} (hp : p.map (algebraMap R K) ≠ 0) {z : K} (hz : aeval z p = 0) :
    ‖z‖ ≤ (p.map (algebraMap R K)).fujiwaraBound := by
  have hroot : (p.map (algebraMap R K)).IsRoot z := by rwa [IsRoot.def, eval_map_algebraMap]
  exact hroot.norm_le_fujiwaraBound hp

/-- **Comparison between Fujiwara's and Kojima's bounds.** For any $p \in K[X]$ whose coefficients
$a_k$ for $1 \le k \le \deg^+ p$ are nonzero, $B_{\mathrm{Fuj}}(p) \le B_{\mathrm{Koj}}(p)$. -/
theorem fujiwaraBound_le_kojimaBound {p : K[X]}
    (hcoeff : ∀ k, 1 ≤ k → k ≤ p.natDegree → p.coeff k ≠ 0) :
    p.fujiwaraBound ≤ p.kojimaBound := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hn
  · simp [fujiwaraBound_def, kojimaBound_def, hdeg0]
  · have hne : p.natDegree ≠ 0 := by omega
    have hkoj := kojimaBound_of_natDegree_ne_zero hne
    have hfuj := fujiwaraBound_of_natDegree_ne_zero hne
    set n := p.natDegree; set M := p.kojimaBound
    have hM0 : 0 ≤ M := kojimaBound_nonneg p
    have ha0 : ‖p.coeff 0‖ ≤ M * ‖p.coeff 1‖ :=
      (div_le_iff₀ (norm_pos_iff.mpr (hcoeff 1 le_rfl hn))).mp (hkoj ▸ le_max_left _ _)
    have hstep : ∀ k, 1 ≤ k → k < n → ‖p.coeff k‖ ≤ (M / 2) * ‖p.coeff (k + 1)‖ := by
      intro k hk1 hkn
      let kterm : ℕ → ℝ≥0 := fun j ↦ 2 * ‖p.coeff j‖₊ / ‖p.coeff (j + 1)‖₊
      have hsup : kterm k ≤ (Finset.Ico 1 n).sup kterm :=
        Finset.le_sup (Finset.mem_Ico.mpr ⟨hk1, hkn⟩)
      have hcoe : 2 * ‖p.coeff k‖ / ‖p.coeff (k + 1)‖ ≤ ↑((Finset.Ico 1 n).sup kterm) := by
        exact_mod_cast hsup
      have hdiv : 2 * ‖p.coeff k‖ / ‖p.coeff (k + 1)‖ ≤ M := hkoj ▸ hcoe.trans (le_max_right _ _)
      linarith [(div_le_iff₀ (norm_pos_iff.mpr (hcoeff (k + 1) (by omega) hkn))).mp hdiv]
    have hdesc : ∀ d, d < n → ‖p.coeff (n - d)‖ ≤ (M / 2) ^ d * ‖p.coeff n‖ := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hs : n - (d + 1) + 1 = n - d := by omega
        calc ‖p.coeff (n - (d + 1))‖
            ≤ (M / 2) * ‖p.coeff (n - (d + 1) + 1)‖ := hstep _ (by omega) (by omega)
          _ = (M / 2) * ‖p.coeff (n - d)‖ := by rw [hs]
          _ ≤ (M / 2) * ((M / 2) ^ d * ‖p.coeff n‖) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
          _ = (M / 2) ^ (d + 1) * ‖p.coeff n‖ := by rw [pow_succ']; ring
    have hlc_eq : p.coeff n = p.leadingCoeff := coeff_natDegree
    have hlc_pos : 0 < ‖p.leadingCoeff‖ := hlc_eq ▸ norm_pos_iff.mpr (hcoeff n hn le_rfl)
    have hbound0 : (‖p.coeff 0‖ / (2 * ‖p.leadingCoeff‖)) ^ (1 / (n : ℝ)) ≤ M / 2 := by
      rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
        Real.rpow_natCast, div_le_iff₀ (by positivity)]
      have hc1 : ‖p.coeff 1‖ ≤ (M / 2) ^ (n - 1) * ‖p.leadingCoeff‖ := by
        have h := hdesc (n - 1) (by omega)
        rwa [show n - (n - 1) = 1 by omega, hlc_eq] at h
      have hpow : M * (M / 2) ^ (n - 1) = 2 * (M / 2) ^ n := by
        have hn1 : (n - 1) + 1 = n := by omega
        conv_rhs => rw [← hn1, pow_succ]
        ring
      calc ‖p.coeff 0‖ ≤ M * ((M / 2) ^ (n - 1) * ‖p.leadingCoeff‖) :=
            ha0.trans (mul_le_mul_of_nonneg_left hc1 hM0)
        _ = (M / 2) ^ n * (2 * ‖p.leadingCoeff‖) := by linear_combination ‖p.leadingCoeff‖ * hpow
    let fterm : ℕ → ℝ≥0 := fun k ↦
      (‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊) ^ (1 / ((n - k : ℕ) : ℝ))
    have hbound_sup : ↑((Finset.Ico 1 n).sup fterm) ≤ M / 2 := by
      have hsup_nn : (Finset.Ico 1 n).sup fterm ≤ (⟨M / 2, by positivity⟩ : ℝ≥0) := by
        refine Finset.sup_le fun k hk ↦ ?_
        obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
        have hsub_pos : 0 < n - k := by omega
        have hck : ‖p.coeff k‖ ≤ (M / 2) ^ (n - k) * ‖p.leadingCoeff‖ := by
          have h := hdesc (n - k) (by omega)
          rwa [show n - (n - k) = k by omega, hlc_eq] at h
        have hreal : (‖p.coeff k‖ / ‖p.leadingCoeff‖) ^ (1 / ((n - k : ℕ) : ℝ)) ≤ M / 2 := by
          rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
            Real.rpow_natCast, div_le_iff₀ hlc_pos]
          exact hck
        exact_mod_cast hreal
      exact_mod_cast hsup_nn
    rw [hfuj]; linarith [max_le hbound0 hbound_sup]

/-- **Kojima's root-bound theorem.** For any nonzero $p \in K[X]$ over a normed division ring $K$
with $a_k \neq 0$ for all $1 \le k \le \deg^+ p$, every root $z \in K$ of $p$ satisfies
$\|z\| \le B_{\mathrm{Koj}}(p)$. -/
theorem IsRoot.norm_le_kojimaBound {p : K[X]} (hp : p ≠ 0)
    (hcoeff : ∀ k, 1 ≤ k → k ≤ p.natDegree → p.coeff k ≠ 0) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ p.kojimaBound :=
  (hz.norm_le_fujiwaraBound hp).trans (fujiwaraBound_le_kojimaBound hcoeff)

/-- Over a normed field $F$, every $z \in p.\mathrm{roots}$ satisfies
$\|z\| \le B_{\mathrm{Fuj}}(p)$. -/
theorem norm_le_fujiwaraBound_of_mem_roots {F : Type*} [NormedField F] {p : F[X]} {z : F}
    (hz : z ∈ p.roots) : ‖z‖ ≤ p.fujiwaraBound :=
  (isRoot_of_mem_roots hz).norm_le_fujiwaraBound (ne_zero_of_mem_roots hz)

/-- Over a normed field $F$, if $a_k \neq 0$ for $1 \le k \le \deg^+ p$, every
$z \in p.\mathrm{roots}$ satisfies $\|z\| \le B_{\mathrm{Koj}}(p)$. -/
theorem norm_le_kojimaBound_of_mem_roots {F : Type*} [NormedField F] {p : F[X]}
    (hcoeff : ∀ k, 1 ≤ k → k ≤ p.natDegree → p.coeff k ≠ 0) {z : F} (hz : z ∈ p.roots) :
    ‖z‖ ≤ p.kojimaBound :=
  (isRoot_of_mem_roots hz).norm_le_kojimaBound (ne_zero_of_mem_roots hz) hcoeff

end FujiwaraKojima

/-! ### Pellet's root-separation theorem and Perron's irreducibility criterion -/

section PelletPerron

/-- Over any nontrivially normed field, the natural analytic order of `z ↦ p.eval z` at `a`
equals `p.rootMultiplicity a` whenever `p ≠ 0`. -/
theorem analyticOrderNatAt_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : 𝕜[X]}
    (hp : p ≠ 0) (a : 𝕜) : analyticOrderNatAt (fun z ↦ p.eval z) a = p.rootMultiplicity a := by
  rw [analyticOrderNatAt, analyticOrderAt_eval hp a]; rfl

/-- For nonzero $p \in \mathbb{C}[X]$, the finitely supported sum of analytic zero orders of
`p.eval` on `Metric.ball c r` equals `(p.roots.filter fun z ↦ dist z c < r).card`. -/
theorem finsum_analyticOrderNatAt_eval_ball {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) (r : ℝ) :
    (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter fun z ↦ dist z c < r).card := by
  set m := p.roots.filter fun z ↦ dist z c < r
  classical
  have hsub : (m.toFinset : Set ℂ) ⊆ Metric.ball c r := fun z hz ↦
    Metric.mem_ball.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have hsupp : ∀ z ∈ Metric.ball c r ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ p.eval w) z), z ∈ m.toFinset := by
    rintro z ⟨hzb, hzs⟩
    rw [Function.mem_support, analyticOrderNatAt_eval hp z, ← count_roots,
      ne_eq, Multiset.count_eq_zero, not_not] at hzs
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzs, Metric.mem_ball.mp hzb⟩)
  rw [finsum_mem_eq_sum_of_subset _ hsupp hsub, ← Multiset.toFinset_sum_count_eq m]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzf : dist z c < r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  rw [analyticOrderNatAt_eval hp z, ← count_roots]
  exact (Multiset.count_filter_of_pos (p := fun w ↦ dist w c < r) hzf).symm

private lemma finsum_analyticOrderNatAt_eval_ball_zero {p : ℂ[X]} (hp : p ≠ 0) (r : ℝ) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter fun z ↦ ‖z‖ < r).card := by
  rw [finsum_analyticOrderNatAt_eval_ball hp 0 r]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ by simp [dist_zero_right])

private lemma eval_eq_pellet_split {p : ℂ[X]} {n k : ℕ} (hdeg : ∀ j > n, p.coeff j = 0)
    (hk : k ≤ n) (z : ℂ) :
    p.eval z = p.coeff k * z ^ k + ∑ j ∈ (Finset.range (n + 1)).erase k, p.coeff j * z ^ j := by
  have hle : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hdeg
  have heval : p.eval z = ∑ j ∈ Finset.range (n + 1), p.coeff j * z ^ j := by
    simpa using aeval_eq_sum_range' (R := ℂ) (S := ℂ) (Nat.lt_succ_of_le hle) z
  rw [heval, ← Finset.add_sum_erase _ _ (show k ∈ Finset.range (n + 1) by simp; omega)]

private lemma norm_sum_erase_lt_of_pellet {p : ℂ[X]} {n k : ℕ} {r : ℝ}
    (hdom : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j < ‖p.coeff k‖ * r ^ k)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖∑ j ∈ (Finset.range (n + 1)).erase k, p.coeff j * z ^ j‖ < ‖p.coeff k * z ^ k‖ := by
  calc ‖∑ j ∈ (Finset.range (n + 1)).erase k, p.coeff j * z ^ j‖
      ≤ ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j * z ^ j‖ := norm_sum_le _ _
    _ = ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow, hz]
    _ < ‖p.coeff k‖ * r ^ k := hdom
    _ = ‖p.coeff k * z ^ k‖ := by rw [norm_mul, norm_pow, hz]

/-- Under Pellet's strict dominance inequality at $r \ge 0$, the dominant coefficient $a_k$ is
nonzero. -/
theorem coeff_ne_zero_of_pellet {p : ℂ[X]} {n k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hdom : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j < ‖p.coeff k‖ * r ^ k) :
    p.coeff k ≠ 0 := by
  intro hk0
  have h0 : 0 ≤ ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr j)
  simp only [hk0, norm_zero, zero_mul] at hdom; linarith

/-- Under Pellet's strict dominance inequality at $r \ge 0$, the polynomial $p$ is nonzero. -/
theorem ne_zero_of_pellet {p : ℂ[X]} {n k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hdom : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j < ‖p.coeff k‖ * r ^ k) :
    p ≠ 0 :=
  fun hp0 ↦ coeff_ne_zero_of_pellet hr hdom (by simp [hp0])

/-- **Pellet's theorem (circle zero-freeness).** If $p \in \mathbb{C}[X]$ vanishes above $n$,
$k \le n$, and $\sum_{j \neq k} \|a_j\| r^j < \|a_k\| r^k$, then $p(z) \neq 0$ whenever
$\|z\| = r$. -/
theorem eval_ne_zero_of_pellet {p : ℂ[X]} {n k : ℕ} (hdeg : ∀ j > n, p.coeff j = 0) (hk : k ≤ n)
    {r : ℝ} (hdom : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j < ‖p.coeff k‖ * r ^ k)
    {z : ℂ} (hz : ‖z‖ = r) : p.eval z ≠ 0 := by
  intro hpz; rw [eval_eq_pellet_split hdeg hk z] at hpz
  have heq : ‖p.coeff k * z ^ k‖ = ‖∑ j ∈ (Finset.range (n + 1)).erase k, p.coeff j * z ^ j‖ := by
    rw [eq_neg_of_add_eq_zero_left hpz, norm_neg]
  linarith [norm_sum_erase_lt_of_pellet hdom hz]

/-- **Pellet's root-separation theorem (open disk root count).** If $p \in \mathbb{C}[X]$ vanishes
above $n$, $k \le n$, $r > 0$, and $\sum_{j \neq k} \|a_j\| r^j < \|a_k\| r^k$, then $p$ has
exactly $k$ complex roots (counted with multiplicity) in $\{z \in \mathbb{C} \mid \|z\| < r\}$. -/
theorem card_roots_lt_eq_of_pellet {p : ℂ[X]} {n k : ℕ} (hdeg : ∀ j > n, p.coeff j = 0)
    (hk : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hdom : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r ^ j < ‖p.coeff k‖ * r ^ k) :
    (p.roots.filter fun z ↦ ‖z‖ < r).card = k := by
  have hck := coeff_ne_zero_of_pellet hr.le hdom
  have hp0 := ne_zero_of_pellet hr.le hdom
  let q : ℂ[X] := C (p.coeff k) * X ^ k
  let gPoly : ℂ[X] := ∑ j ∈ (Finset.range (n + 1)).erase k, C (p.coeff j) * X ^ j
  have hq0 : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hck) (pow_ne_zero k X_ne_zero)
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (Metric.closedBall 0 r) :=
    (AnalyticOnNhd.eval_polynomial q).mono (Set.subset_univ _)
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ gPoly.eval z) (Metric.closedBall 0 r) :=
    (AnalyticOnNhd.eval_polynomial gPoly).mono (Set.subset_univ _)
  have hg_eval : ∀ z : ℂ, gPoly.eval z =
      ∑ j ∈ (Finset.range (n + 1)).erase k, p.coeff j * z ^ j := fun z ↦ by
    change aeval z gPoly = _; simp [gPoly, map_sum]
  have hfg_eq : (fun w ↦ q.eval w + gPoly.eval w) = fun w ↦ p.eval w := by
    funext w; rw [hg_eval w, eval_eq_pellet_split hdeg hk w]; simp [q]
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖gPoly.eval z‖ < ‖q.eval z‖ := fun z hz ↦ by
    rw [hg_eval z]
    simpa [q] using norm_sum_erase_lt_of_pellet hdom (mem_sphere_zero_iff_norm.mp hz)
  have hrouche := TauCeti.rouche_add hf_an hg_an hsphere
  rw [hfg_eq, finsum_analyticOrderNatAt_eval_ball_zero hq0 r,
    finsum_analyticOrderNatAt_eval_ball_zero hp0 r] at hrouche
  have hq_roots : q.roots = k • ({0} : Multiset ℂ) := by simp [q, roots_C_mul _ hck]
  have hcard_nsmul : ∀ m : ℕ, ((m • ({0} : Multiset ℂ)).filter fun z ↦ ‖z‖ < r).card = m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, Multiset.filter_add, Multiset.card_add, ih]
      simp [Multiset.filter_singleton, hr]
  rw [← hrouche, hq_roots, hcard_nsmul]

/-- **Pellet's theorem (closed annulus zero-freeness).** If $0 < r_1$ and both $r_1$ and $r_2$
satisfy Pellet's dominance inequality at the same index $k \le n$, then $p(z) \neq 0$ throughout
$r_1 \le \|z\| \le r_2$. -/
theorem eval_ne_zero_annulus_of_pellet {p : ℂ[X]} {n k : ℕ} (hdeg : ∀ j > n, p.coeff j = 0)
    (hk : k ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hdom₁ : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r₁ ^ j < ‖p.coeff k‖ * r₁ ^ k)
    (hdom₂ : ∑ j ∈ (Finset.range (n + 1)).erase k, ‖p.coeff j‖ * r₂ ^ j < ‖p.coeff k‖ * r₂ ^ k)
    {z : ℂ} (hz₁ : r₁ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ r₂) : p.eval z ≠ 0 := by
  rcases eq_or_lt_of_le hz₂ with hz_eq | hz_lt
  · exact eval_ne_zero_of_pellet hdeg hk hdom₂ hz_eq
  · intro hpz
    have hmem : z ∈ p.roots := (mem_roots (ne_zero_of_pellet hr₁.le hdom₁)).mpr hpz
    have hc₁ := card_roots_lt_eq_of_pellet hdeg hk hr₁ hdom₁
    have hc₂ := card_roots_lt_eq_of_pellet hdeg hk (hr₁.trans_le (hz₁.trans hz₂)) hdom₂
    set m₂ := p.roots.filter fun w ↦ ‖w‖ < r₂
    have hsplit : m₂.card =
        (m₂.filter fun w ↦ ‖w‖ < r₁).card + (m₂.filter fun w ↦ ¬ ‖w‖ < r₁).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hfilter₁ : (m₂.filter fun w ↦ ‖w‖ < r₁) = p.roots.filter fun w ↦ ‖w‖ < r₁ := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun _ _ ↦ ⟨And.left, fun h ↦ ⟨h, h.trans (hz₁.trans_lt hz_lt)⟩⟩
    have hz_in : z ∈ m₂.filter fun w ↦ ¬ ‖w‖ < r₁ :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hmem, hz_lt⟩, not_lt.mpr hz₁⟩
    have hpos : 0 < (m₂.filter fun w ↦ ¬ ‖w‖ < r₁).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz_in⟩
    rw [hfilter₁, hc₁, hc₂] at hsplit; omega

private lemma pellet_at_one_of_perron {p : ℤ[X]} (hp : p.Monic)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) :
    1 ≤ p.natDegree ∧ (∀ j > p.natDegree, (p.map (Int.castRingHom ℂ)).coeff j = 0) ∧
      ∑ j ∈ (Finset.range (p.natDegree + 1)).erase (p.natDegree - 1),
        ‖(p.map (Int.castRingHom ℂ)).coeff j‖ * (1 : ℝ) ^ j <
      ‖(p.map (Int.castRingHom ℂ)).coeff (p.natDegree - 1)‖ * (1 : ℝ) ^ (p.natDegree - 1) := by
  have hn : 1 ≤ p.natDegree := by
    by_contra! h0; simp [hp.natDegree_eq_zero.mp (by omega)] at hperron
  refine ⟨hn, fun j hj ↦ coeff_eq_zero_of_natDegree_lt
    ((hp.natDegree_map (Int.castRingHom ℂ)).le.trans_lt hj), ?_⟩
  set n := p.natDegree; set P := p.map (Int.castRingHom ℂ)
  have hnorm : ∀ j : ℕ, ‖P.coeff j‖ = ((|p.coeff j| : ℤ) : ℝ) := fun j ↦ by
    simp [P, Complex.norm_intCast]
  have herase : (Finset.range (n + 1)).erase (n - 1) = insert n (Finset.range (n - 1)) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
  rw [herase, Finset.sum_insert (by simp)]
  simp only [one_pow, mul_one, hnorm]
  rw [show |p.coeff n| = 1 by rw [coeff_natDegree, hp.leadingCoeff, abs_one]]
  exact_mod_cast hperron

/-- **Perron's criterion (unit-circle zero-freeness).** A monic $p \in \mathbb{Z}[X]$ satisfying
$|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$ has no complex roots on $\{|z| = 1\}$. -/
theorem Monic.eval_map_complex_ne_zero_of_perron {p : ℤ[X]} (hp : p.Monic)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|)
    {z : ℂ} (hz : ‖z‖ = 1) : (p.map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  obtain ⟨_, hdeg, hdom⟩ := pellet_at_one_of_perron hp hperron
  exact eval_ne_zero_of_pellet hdeg (Nat.sub_le _ _) hdom hz

/-- **Perron's criterion (open unit disk root count).** A monic $p \in \mathbb{Z}[X]$ satisfying
$|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$ has $\deg p - 1$ complex roots in $\{|z| < 1\}$. -/
theorem Monic.card_roots_lt_one_of_perron {p : ℤ[X]} (hp : p.Monic)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) :
    ((p.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ < 1).card = p.natDegree - 1 := by
  obtain ⟨_, hdeg, hdom⟩ := pellet_at_one_of_perron hp hperron
  exact card_roots_lt_eq_of_pellet hdeg (Nat.sub_le _ _) one_pos hdom

/-- **Perron's criterion (closed exterior root count).** A monic $p \in \mathbb{Z}[X]$ satisfying
$|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$ has exactly one complex root with $1 \le \|z\|$. -/
theorem Monic.card_roots_one_le_of_perron {p : ℤ[X]} (hp : p.Monic)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) :
    ((p.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  obtain ⟨hn, _, _⟩ := pellet_at_one_of_perron hp hperron
  set P := p.map (Int.castRingHom ℂ)
  have hcard : P.roots.card = p.natDegree := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hp.natDegree_map]
  have hpart : P.roots.card =
      (P.roots.filter fun z ↦ ‖z‖ < 1).card + (P.roots.filter fun z ↦ ¬ ‖z‖ < 1).card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hcongr : (P.roots.filter fun z ↦ ¬ ‖z‖ < 1) = P.roots.filter fun z ↦ 1 ≤ ‖z‖ :=
    Multiset.filter_congr fun _ _ ↦ not_lt
  rw [hcard, hp.card_roots_lt_one_of_perron hperron, hcongr] at hpart; omega

/-- **Perron's criterion (strict exterior root count).** A monic $p \in \mathbb{Z}[X]$ satisfying
$|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$ has exactly one complex root in $\{1 < \|z\|\}$. -/
theorem Monic.card_roots_one_lt_of_perron {p : ℤ[X]} (hp : p.Monic)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) :
    ((p.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 < ‖z‖).card = 1 := by
  set P := p.map (Int.castRingHom ℂ)
  have hP0 : P ≠ 0 := (hp.map (Int.castRingHom ℂ)).ne_zero
  have hcongr : (P.roots.filter fun z ↦ 1 < ‖z‖) = P.roots.filter fun z ↦ 1 ≤ ‖z‖ :=
    Multiset.filter_congr fun z hz ↦ ⟨le_of_lt, fun hle ↦ hle.lt_of_ne fun heq ↦
      hp.eval_map_complex_ne_zero_of_perron hperron heq.symm ((mem_roots hP0).mp hz)⟩
  rw [hcongr]; exact hp.card_roots_one_le_of_perron hperron

/-- **Perron's irreducibility theorem in $\mathbb{Z}[X]$.** If $p \in \mathbb{Z}[X]$ is monic with
$p(0) \neq 0$ and $|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$, then $p$ is irreducible in
$\mathbb{Z}[X]$. -/
theorem Monic.irreducible_of_perron {p : ℤ[X]} (hp : p.Monic) (h0 : p.coeff 0 ≠ 0)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) : Irreducible p :=
  hp.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one h0
    (hp.card_roots_one_le_of_perron hperron)

/-- **Perron's irreducibility theorem in $\mathbb{Q}[X]$.** If $p \in \mathbb{Z}[X]$ is monic with
$p(0) \neq 0$ and $|a_{n-1}| > 1 + \sum_{j=0}^{n-2} |a_j|$, then its rational cast in
$\mathbb{Q}[X]$ is irreducible. -/
theorem Monic.irreducible_map_rat_of_perron {p : ℤ[X]} (hp : p.Monic) (h0 : p.coeff 0 ≠ 0)
    (hperron : (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
      |p.coeff (p.natDegree - 1)|) : Irreducible (p.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
    (hp.irreducible_of_perron h0 hperron)

end PelletPerron

/-! ### Concrete non-vacuity and irreducibility witnesses -/

section Witnesses

/-- Active Eneström–Kakeya witness: $1 + 2 X + 3 X^2 \in \mathbb{R}[X]$ has exact ratio bounds
$\alpha_2 = 1/2$ and $\beta_2 = 2/3$, and admits a complex root in $1/2 \le \|z\| \le 2/3$. -/
theorem exists_root_mem_enestrom_annulus_quadratic :
    let p : ℝ[X] := 1 + C 2 * X + C 3 * X ^ 2
    enestromLower 2 p = 1 / 2 ∧ enestromUpper 2 p = 2 / 3 ∧
      ∃ z : ℂ, aeval z p = 0 ∧ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / 3 := by
  intro p
  have hp_c0 : p.coeff 0 = 1 := by simp [p]
  have hp_c1 : p.coeff 1 = 2 := by simp [p, coeff_one]
  have hp_c2 : p.coeff 2 = 3 := by simp [p, coeff_one]
  have hp_deg : ∀ k > 2, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega]
  have hp_pos : ∀ k ≤ 2, 0 < p.coeff k := fun k hk ↦ by interval_cases k <;> linarith
  have hlow : enestromLower 2 p = 1 / 2 := le_antisymm
    (by simpa [hp_c0, hp_c1] using enestromLower_le_div (n := 2) (k := 0) (by decide) p)
    ((le_enestromLower_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hp_c0, hp_c1, hp_c2])
  have hupp : enestromUpper 2 p = 2 / 3 := le_antisymm
    ((enestromUpper_le_iff (by decide)).mpr fun k hk ↦ by
      interval_cases k <;> norm_num [hp_c0, hp_c1, hp_c2])
    (by simpa [hp_c1, hp_c2] using div_le_enestromUpper (n := 2) (k := 1) (by decide) p)
  have hnd : p.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hp_deg) (by linarith)
  have hdeg_pos : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      degree_eq_natDegree (fun h0 ↦ by simp [h0] at hp_c0), hnd]; decide
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
  have haeval : aeval z p = 0 := by rwa [IsRoot.def, eval_map_algebraMap] at hz
  obtain ⟨hl, hu⟩ :=
    enestromLower_le_norm_and_norm_le_enestromUpper (by decide) hp_deg hp_pos haeval
  exact ⟨hlow, hupp, z, haeval, hlow ▸ hl, hupp ▸ hu⟩

private lemma perron_cubic_props :
    let p : ℤ[X] := X ^ 3 + 4 * X ^ 2 + X - 1
    p.Monic ∧ p.coeff 0 ≠ 0 ∧
      (1 : ℤ) + ∑ j ∈ Finset.range (p.natDegree - 1), |p.coeff j| <
        |p.coeff (p.natDegree - 1)| := by
  intro p
  have hp_c0 : p.coeff 0 = -1 := by simp [p]
  have hp_c1 : p.coeff 1 = 1 := by simp [p, coeff_one]
  have hp_c2 : p.coeff 2 = 4 := by simp [p, coeff_one, coeff_X]
  have hp_c3 : p.coeff 3 = 1 := by simp [p, coeff_one, coeff_X]
  have hp_above : ∀ k > 3, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega]
  have hp_deg : p.natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hp_above) (by omega)
  refine ⟨by rw [Monic, leadingCoeff, hp_deg, hp_c3], by omega, ?_⟩
  rw [hp_deg, show Finset.range (3 - 1) = {0, 1} from rfl, Finset.sum_pair zero_ne_one,
    hp_c0, hp_c1, hp_c2]; decide

/-- Non-vacuity witness for Perron's criterion: $X^3 + 4 X^2 + X - 1 \in \mathbb{Z}[X]$ is
irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_X_cube_add_four_X_sq_add_X_sub_one :
    Irreducible (X ^ 3 + 4 * X ^ 2 + X - 1 : ℤ[X]) :=
  let ⟨hm, h0, hperron⟩ := perron_cubic_props; hm.irreducible_of_perron h0 hperron

/-- Non-vacuity witness for Perron's rational irreducibility criterion:
$X^3 + 4 X^2 + X - 1 \in \mathbb{Q}[X]$ is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_rat_X_cube_add_four_X_sq_add_X_sub_one :
    Irreducible (X ^ 3 + 4 * X ^ 2 + X - 1 : ℚ[X]) := by
  obtain ⟨hm, h0, hperron⟩ := perron_cubic_props
  simpa using hm.irreducible_map_rat_of_perron h0 hperron

end Witnesses

end Polynomial
