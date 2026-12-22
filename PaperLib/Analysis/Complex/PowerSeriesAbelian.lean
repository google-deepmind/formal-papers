module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Binomial
public import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.ZetaValues

/-!
# Chu--Vandermonde Identities, Real Gamma Ratio Asymptotics, and Abelian Power Series Limits

This module establishes algebraic Chu--Vandermonde identities for Pochhammer polynomials and
binomial rings, derives real Gamma and factorial ratio asymptotics from uniform complex
Stirling bounds, and proves Abelian boundary limits and uniform negative-exponent bounds for
power series with regularly varying coefficients $u_n (n + 1)^{\delta - 1} x^n$.

## Main declarations

* `Polynomial.ascPochhammer_eval_add`: ascending Pochhammer Chu--Vandermonde identity over any
  commutative ring.
* `Ring.multichoose_add_eq_sum_antidiagonal`, `Real.sum_antidiagonal_gamma_div_mul`:
  antidiagonal convolution identities for `Ring.multichoose` and rising-factorial Gamma ratios.
* `Field.sum_neg_nat_ascPochhammer_div_eq`, `Complex.sum_neg_nat_ascPochhammer_div_eq`:
  terminating Chu--Vandermonde ${}_2F_1(-n, a; c; 1)$ summation formula in characteristic zero.
* `Real.tendsto_gamma_add_div_gamma_add_rpow`,
  `Real.tendsto_gamma_add_div_gamma_add_succ_rpow`,
  `Real.tendsto_gamma_add_div_factorial_div_rpow`,
  `Real.tendsto_factorial_div_gamma_add_mul_rpow`: real Gamma and factorial ratio asymptotics.
* `Real.summable_mul_add_one_rpow_mul_pow_of_bddAbove`,
  `Real.summable_mul_add_one_rpow_mul_pow_of_tendsto`: summability of
  $u_n (n + 1)^{p - 1} x^n$ on $(-1, 1)$.
* `Real.tendsto_one_sub_rpow_mul_tsum_of_tendsto`: Abelian asymptotic limit
  $(1 - x)^\delta \sum_{n=0}^{\infty} u_n (n + 1)^{\delta - 1} x^n \to L\,\Gamma(\delta)$ as
  $x \to 1^-$ for $\delta > 0$.
* `Real.exists_tsum_le_of_bddAbove_of_lt_zero`,
  `Real.exists_tsum_le_of_tendsto_of_lt_zero`: uniform bound on $[0, 1)$ for $p < 0$.
* `Real.one_sub_mul_tsum_pow_eq_one`, `Real.one_sub_sq_mul_tsum_add_one_mul_pow_eq_one`,
  `Real.tsum_add_one_rpow_neg_two_mul_pow_le_zeta_two`, `Real.not_exists_tsum_le_zero`:
  concrete evaluation witnesses at $\delta = 1, 2$ and $p = -1$, plus sharpness at $p = 0$.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Nat Topology

section AlgebraicChuVandermonde

open Polynomial

private lemma descPochhammer_smeval_eq_eval {R : Type*} [Ring R] (r : R) (n : ℕ) :
    (descPochhammer ℤ n).smeval r = (descPochhammer R n).eval r := by
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval,
    ← _root_.descPochhammer_eval_eq_ascPochhammer]

private lemma descPochhammer_eval_neg_eq_ascPochhammer {R : Type*} [Ring R] (r : R) (k : ℕ) :
    (descPochhammer R k).eval (-r) = (-1 : R) ^ k * (ascPochhammer R k).eval r := by
  have h := _root_.ascPochhammer_eval_neg_eq_descPochhammer (R := R) (-r) k
  rw [neg_neg] at h
  calc
    (descPochhammer R k).eval (-r)
        = ((-1 : R) ^ k * (-1 : R) ^ k) * (descPochhammer R k).eval (-r) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R) ^ k * ((-1 : R) ^ k * (descPochhammer R k).eval (-r)) := mul_assoc _ _ _
    _ = (-1 : R) ^ k * (ascPochhammer R k).eval r := by rw [← h]

namespace Polynomial

/-- **Ascending Pochhammer Chu--Vandermonde identity**: over any commutative ring `R`,
`(ascPochhammer R k).eval (r + s)` equals
`∑ ij ∈ Finset.antidiagonal k, (k.choose ij.1 : R) *
  ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s)`. -/
theorem ascPochhammer_eval_add {R : Type*} [CommRing R] (r s : R) (k : ℕ) :
    (ascPochhammer R k).eval (r + s) =
      ∑ ij ∈ Finset.antidiagonal k,
        (k.choose ij.1 : R) *
          ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s) := by
  have hneg : r + s = -((-r) + (-s)) := by ring
  rw [hneg, _root_.ascPochhammer_eval_neg_eq_descPochhammer, ← descPochhammer_smeval_eq_eval,
    Ring.descPochhammer_smeval_add k (Commute.all (-r) (-s)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [descPochhammer_smeval_eq_eval, descPochhammer_smeval_eq_eval,
    descPochhammer_eval_neg_eq_ascPochhammer, descPochhammer_eval_neg_eq_ascPochhammer]
  have hpow : (-1 : R) ^ k * ((-1 : R) ^ ij.1 * (-1 : R) ^ ij.2) = 1 := by
    rw [← pow_add, hij_sum, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ k *
        ((k.choose ij.1 : R) *
          (((-1 : R) ^ ij.1 * (ascPochhammer R ij.1).eval r) *
            ((-1 : R) ^ ij.2 * (ascPochhammer R ij.2).eval s)))
        = (k.choose ij.1 : R) *
            ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s) *
            ((-1 : R) ^ k * ((-1 : R) ^ ij.1 * (-1 : R) ^ ij.2)) := by ring
    _ = (k.choose ij.1 : R) *
          ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s) := by
            rw [hpow, mul_one]

end Polynomial

namespace Ring

/-- **Antidiagonal convolution identity for `Ring.multichoose`**: in any commutative binomial
ring `R`, `Ring.multichoose (r + s) k = ∑ ij ∈ Finset.antidiagonal k, multichoose r ij.1 *
multichoose s ij.2`. -/
theorem multichoose_add_eq_sum_antidiagonal {R : Type*} [CommRing R] [BinomialRing R]
    (r s : R) (k : ℕ) :
    Ring.multichoose (r + s) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose r ij.1 * Ring.multichoose s ij.2 := by
  have hdiv : HasUniqueDiv R := BinomialRing.toHasUniqueDiv
  apply nsmul_right_injective (Nat.factorial_ne_zero k)
  change k ! • Ring.multichoose (r + s) k =
    k ! • ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose r ij.1 * Ring.multichoose s ij.2
  rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    Polynomial.ascPochhammer_eval_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  have hij_le : ij.1 ≤ k := hij_sum ▸ Nat.le_add_right ij.1 ij.2
  have hij_sub : k - ij.1 = ij.2 := by omega
  have hfac : k ! = k.choose ij.1 * (ij.1 ! * ij.2 !) := by
    have h := Nat.choose_mul_factorial_mul_factorial hij_le
    rw [hij_sub] at h
    linarith
  rw [nsmul_eq_mul, hfac, Nat.cast_mul, Nat.cast_mul]
  calc
    (k.choose ij.1 : R) *
        ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s)
        = (k.choose ij.1 : R) *
            (((ij.1 ! • Ring.multichoose r ij.1)) *
              ((ij.2 ! • Ring.multichoose s ij.2))) := by
            rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
              Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
              Polynomial.ascPochhammer_smeval_eq_eval, Polynomial.ascPochhammer_smeval_eq_eval]
    _ = (k.choose ij.1 : R) * ((ij.1 ! : R) * (ij.2 ! : R)) *
          (Ring.multichoose r ij.1 * Ring.multichoose s ij.2) := by
            simp only [nsmul_eq_mul]; ring

end Ring

namespace Real

private lemma ascPochhammer_eval_eq_prod_range (a : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval a = ∏ i ∈ Finset.range m, (a + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma gamma_div_mul_factorial_eq_multichoose {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ)) = Ring.multichoose a m := by
  have hpoch := Real.Gamma_add_nat_div ha m
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
    ascPochhammer_eval_eq_prod_range, ← hpoch] at hmc
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  calc
    Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))
        = (Real.Gamma (a + m) / Real.Gamma a) / (m ! : ℝ) := by ring
    _ = ((m ! : ℝ) * Ring.multichoose a m) / (m ! : ℝ) := by rw [← hmc]
    _ = Ring.multichoose a m := mul_div_cancel_left₀ _ hm_ne

/-- **Antidiagonal Gamma-ratio convolution identity**: for `a, b > 0` and `k : ℕ`,
`∑ ij ∈ Finset.antidiagonal k,
  (Γ(a + ij.1) / (Γ(a) * ij.1 !)) * (Γ(b + ij.2) / (Γ(b) * ij.2 !)) =
  Γ(a + b + k) / (Γ(a + b) * k !)`. -/
theorem sum_antidiagonal_gamma_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ∑ ij ∈ Finset.antidiagonal k,
        (Real.Gamma (a + ij.1) / (Real.Gamma a * (ij.1 ! : ℝ))) *
          (Real.Gamma (b + ij.2) / (Real.Gamma b * (ij.2 ! : ℝ))) =
      Real.Gamma (a + b + k) / (Real.Gamma (a + b) * (k ! : ℝ)) := by
  have h1 :
      ∑ ij ∈ Finset.antidiagonal k,
          (Real.Gamma (a + ij.1) / (Real.Gamma a * (ij.1 ! : ℝ))) *
            (Real.Gamma (b + ij.2) / (Real.Gamma b * (ij.2 ! : ℝ))) =
        ∑ ij ∈ Finset.antidiagonal k,
          Ring.multichoose a ij.1 * Ring.multichoose b ij.2 := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [gamma_div_mul_factorial_eq_multichoose ha ij.1,
      gamma_div_mul_factorial_eq_multichoose hb ij.2]
  rw [h1, ← Ring.multichoose_add_eq_sum_antidiagonal,
    ← gamma_div_mul_factorial_eq_multichoose (add_pos ha hb) k, add_assoc]

end Real

namespace Field

/-- **Terminating Chu--Vandermonde ${}_2F_1(-n, a; c; 1)$ summation formula**: for any
characteristic-zero field `K`, `n : ℕ`, and `a, c : K` with `(ascPochhammer K n).eval c ≠ 0`,
`∑ m ∈ range (n + 1), (ascPochhammer K m).eval (-n) * (ascPochhammer K m).eval a /
  (m! * (ascPochhammer K m).eval c) = (ascPochhammer K n).eval (c - a) /
  (ascPochhammer K n).eval c`. -/
theorem sum_neg_nat_ascPochhammer_div_eq {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a c : K) (hc : (ascPochhammer K n).eval c ≠ 0) :
    ∑ m ∈ Finset.range (n + 1),
        (ascPochhammer K m).eval (-(n : K)) * (ascPochhammer K m).eval a /
          ((m ! : K) * (ascPochhammer K m).eval c) =
      (ascPochhammer K n).eval (c - a) / (ascPochhammer K n).eval c := by
  have hmul : ∀ m ≤ n,
      (ascPochhammer K n).eval c =
        (ascPochhammer K m).eval c * (ascPochhammer K (n - m)).eval (c + (m : K)) := by
    intro m hm
    have hpoly := _root_.ascPochhammer_mul K m (n - m)
    rw [Nat.add_sub_cancel' hm] at hpoly
    have hev := congrArg (Polynomial.eval c) hpoly
    simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast] using hev.symm
  have hm_ne : ∀ m ≤ n, (ascPochhammer K m).eval c ≠ 0 := fun m hm h0 ↦ by
    apply hc
    rw [hmul m hm, h0, zero_mul]
  have hnm_ne : ∀ m ≤ n, (ascPochhammer K (n - m)).eval (c + (m : K)) ≠ 0 := fun m hm h0 ↦ by
    apply hc
    rw [hmul m hm, h0, mul_zero]
  have hshift :
      (ascPochhammer K n).eval (c - a) =
        (descPochhammer K n).eval ((-a) + (c + ((n : K) - 1))) := by
    rw [_root_.descPochhammer_eval_eq_ascPochhammer]
    congr 1
    ring
  rw [hshift, ← descPochhammer_smeval_eq_eval,
    Ring.descPochhammer_smeval_add n (Commute.all (-a) (c + ((n : K) - 1))),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_fac_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hcm_ne : (ascPochhammer K m).eval c ≠ 0 := hm_ne m hm_le
  have hcnm_ne : (ascPochhammer K (n - m)).eval (c + (m : K)) ≠ 0 := hnm_ne m hm_le
  have h1 : (descPochhammer K m).eval (-a) = (-1 : K) ^ m * (ascPochhammer K m).eval a :=
    descPochhammer_eval_neg_eq_ascPochhammer a m
  have h2 :
      (descPochhammer K (n - m)).eval (c + ((n : K) - 1)) =
        (ascPochhammer K (n - m)).eval (c + (m : K)) := by
    rw [_root_.descPochhammer_eval_eq_ascPochhammer]
    congr 1
    rw [Nat.cast_sub hm_le]
    ring
  have h3 :
      (ascPochhammer K m).eval (-(n : K)) =
        (-1 : K) ^ m * (m ! : K) * (n.choose m : K) := by
    rw [_root_.ascPochhammer_eval_neg_eq_descPochhammer]
    have hch := Nat.cast_choose_eq_descPochhammer_div K n m
    have hdesc : (descPochhammer K m).eval (n : K) = (m ! : K) * (n.choose m : K) := by
      rw [hch]
      field_simp [hm_fac_ne]
    rw [hdesc]
    ring
  rw [descPochhammer_smeval_eq_eval, descPochhammer_smeval_eq_eval, h1, h2, h3, hmul m hm_le]
  field_simp [hm_fac_ne, hcm_ne, hcnm_ne]

end Field

namespace Complex

/-- **Complex terminating Chu--Vandermonde ${}_2F_1(-n, a; c; 1)$ summation formula**: for
`n : ℕ` and `a, c : ℂ` with `(ascPochhammer ℂ n).eval c ≠ 0`,
`∑ m ∈ range (n + 1), (ascPochhammer ℂ m).eval (-n) * (ascPochhammer ℂ m).eval a /
  (m! * (ascPochhammer ℂ m).eval c) = (ascPochhammer ℂ n).eval (c - a) /
  (ascPochhammer ℂ n).eval c`. -/
theorem sum_neg_nat_ascPochhammer_div_eq (n : ℕ) (a c : ℂ)
    (hc : (ascPochhammer ℂ n).eval c ≠ 0) :
    ∑ m ∈ Finset.range (n + 1),
        (ascPochhammer ℂ m).eval (-(n : ℂ)) * (ascPochhammer ℂ m).eval a /
          ((m ! : ℂ) * (ascPochhammer ℂ m).eval c) =
      (ascPochhammer ℂ n).eval (c - a) / (ascPochhammer ℂ n).eval c :=
  Field.sum_neg_nat_ascPochhammer_div_eq n a c hc

end Complex

end AlgebraicChuVandermonde

/-! ### Real Gamma and factorial ratio asymptotics -/

namespace Real

/-- **Real Gamma ratio asymptotic**: for any `a, b : ℝ`,
`Γ(n + a) / Γ(n + b) / n ^ (a - b) → 1` as `n → ∞`. -/
theorem tendsto_gamma_add_div_gamma_add_rpow (a b : ℝ) :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) / (n : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  set R : ℝ := max |a| |b|
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  set N₀ : ℕ := max ⌈8 + 6 * R ^ 2 + 2 * R⌉₊ 1
  set C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖(Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) / (n : ℝ) ^ (a - b) - 1‖ ≤
          C / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn_ceil : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ 1).trans hn))
    have ha_norm : ‖(a : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_max_left |a| |b|
    have hb_norm : ‖(b : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_max_right |a| |b|
    have hcomplex :=
      PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hn_ceil ha_norm hb_norm
    have heq :
        Complex.Gamma ((n : ℂ) + (a : ℂ)) / Complex.Gamma ((n : ℂ) + (b : ℂ)) /
            ((n : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 =
          (((Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) /
            (n : ℝ) ^ (a - b) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      ring
    rw [heq, Complex.norm_real] at hcomplex
    exact hcomplex
  have hzero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero

/-- **Shifted-denominator real Gamma ratio asymptotic**: for any `a, b : ℝ`,
`Γ(n + a) / Γ(n + b) / (n + 1) ^ (a - b) → 1` as `n → ∞`. -/
theorem tendsto_gamma_add_div_gamma_add_succ_rpow (a b : ℝ) :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) / ((n : ℝ) + 1) ^ (a - b))
      atTop (𝓝 1) := by
  have h1 := tendsto_gamma_add_div_gamma_add_rpow a b
  have hfrac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ 1 / (1 + (n : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
    rw [add_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (a - b)) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using hfrac.rpow_const (Or.inl one_ne_zero)
  have hmul :
      Tendsto (fun n : ℕ ↦
          ((Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) / (n : ℝ) ^ (a - b)) *
            ((n : ℝ) / ((n : ℝ) + 1)) ^ (a - b))
        atTop (𝓝 (1 * 1)) :=
    h1.mul hpow
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_ne : (n : ℝ) ^ (a - b) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [Real.div_rpow hn_pos.le (by positivity)]
  field_simp [hrpow_ne]

/-- **Gamma-over-factorial ratio asymptotic**: for any `a : ℝ`,
`(Γ(n + a) / n!) / (n + 1) ^ (a - 1) → 1` as `n → ∞`. -/
theorem tendsto_gamma_add_div_factorial_div_rpow (a : ℝ) :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) + a) / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (a - 1))
      atTop (𝓝 1) := by
  simpa only [← Real.Gamma_nat_eq_factorial] using
    tendsto_gamma_add_div_gamma_add_succ_rpow a 1

/-- **Even-parity factorial-over-Gamma ratio asymptotic**: for any `Θ : ℕ` and `α : ℝ`,
`((2 * n + Θ)! / Γ((2 * n + Θ : ℕ) + α + 2)) * (n + 1) ^ (α + 1) → 2 ^ (-(α + 1))`
as `n → ∞`. -/
theorem tendsto_factorial_div_gamma_add_mul_rpow {Θ : ℕ} {α : ℝ} :
    Tendsto (fun n : ℕ ↦
        (((2 * n + Θ)! : ℝ) / Real.Gamma ((2 * n + Θ : ℕ) + α + 2)) *
          ((n : ℝ) + 1) ^ (α + 1))
      atTop (𝓝 (2 ^ (-(α + 1)))) := by
  have hm_top : Tendsto (fun n : ℕ ↦ 2 * n + Θ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + Θ by omega) tendsto_id
  have h1 := (tendsto_gamma_add_div_gamma_add_rpow 1 (α + 2)).comp hm_top
  have hfrac :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((2 * n + Θ : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hden : Tendsto (fun n : ℕ ↦ 2 + (Θ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hlim : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) / (2 + (Θ : ℝ) * (n : ℝ)⁻¹))
        atTop (𝓝 (1 / 2)) := hnum.div hden two_ne_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_eq : (2 + (Θ : ℝ) * (n : ℝ)⁻¹) * (n : ℝ) = ((2 * n + Θ : ℕ) : ℝ) := by
      push_cast
      field_simp [hn_pos.ne']
    have hnum_eq : (1 + (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) + 1 := by
      field_simp [hn_pos.ne']
    rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hn_pos.ne']
  have hpow :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / ((2 * n + Θ : ℕ) : ℝ)) ^ (α + 1))
        atTop (𝓝 (2 ^ (-(α + 1)))) := by
    have hlim :
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / ((2 * n + Θ : ℕ) : ℝ)) ^ (α + 1))
          atTop (𝓝 ((1 / 2 : ℝ) ^ (α + 1))) :=
      hfrac.rpow_const (Or.inl (by norm_num))
    have heq : (1 / 2 : ℝ) ^ (α + 1) = (2 : ℝ) ^ (-(α + 1)) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    rwa [heq] at hlim
  have hmul := h1.mul hpow
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm_pos : (0 : ℝ) < ((2 * n + Θ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_eq :
      ((2 * n + Θ : ℕ) : ℝ) ^ ((1 : ℝ) - (α + 2)) =
        (((2 * n + Θ : ℕ) : ℝ) ^ (α + 1))⁻¹ := by
    rw [show (1 : ℝ) - (α + 2) = -(α + 1) by ring, Real.rpow_neg hm_pos.le]
  dsimp only [Function.comp_apply]
  rw [Real.Gamma_nat_eq_factorial, ← add_assoc, Real.div_rpow (by positivity) hm_pos.le,
    hrpow_eq]
  have hp_ne : ((2 * n + Θ : ℕ) : ℝ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hp_ne]

/-! ### Abelian power series asymptotics and uniform negative-exponent bounds -/

private lemma bddAbove_abs_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    BddAbove (Set.range fun n : ℕ ↦ |u n|) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu.norm 1 zero_lt_one
  refine ⟨(|L| + 1) + ∑ i ∈ Finset.range N, |u i|, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · have h1 := hN n hn
    rw [Real.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : |u n| < |L| + 1 := by linarith [(abs_sub_lt_iff.mp h1).1]
    have hsum : 0 ≤ ∑ i ∈ Finset.range N, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · have hlt : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : |u n| ≤ ∑ i ∈ Finset.range N, |u i| :=
      Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _) hlt
    linarith [abs_nonneg L]

/-- **Summability of regularly varying power series on `(-1, 1)` (bounded weights)**: if
`(|u n|)` is bounded above and `|x| < 1`, then `∑' n, u n * (n + 1) ^ (p - 1) * x ^ n` is
summable for every `p : ℝ`. -/
theorem summable_mul_add_one_rpow_mul_pow_of_bddAbove {p : ℝ} {u : ℕ → ℝ}
    (hu : BddAbove (Set.range fun n : ℕ ↦ |u n|)) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n) := by
  obtain ⟨B₀, hB₀⟩ := hu
  set B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hu_le : ∀ n : ℕ, |u n| ≤ B := fun n ↦
    (hB₀ (Set.mem_range_self n)).trans (le_max_left B₀ 0)
  set a : ℝ := max p 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right p 1)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hratio := Metric.tendsto_atTop.mp (tendsto_gamma_add_div_factorial_div_rpow a)
    (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := hratio
  have hnb := (Real.hasSum_negBinom_of_abs_lt_one ha (by rwa [abs_abs] : abs |x| < 1)).summable
  have hdom : Summable
      (fun n : ℕ ↦ (2 * B * Real.Gamma a) *
        ((Real.Gamma (a + n) / (Real.Gamma a * (n ! : ℝ))) * |x| ^ n)) :=
    hnb.mul_left (2 * B * Real.Gamma a)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow_le : ((n : ℝ) + 1) ^ (p - 1) ≤ ((n : ℝ) + 1) ^ (a - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_max_left p 1])
  have hdist := hN n hn
  rw [Real.dist_eq] at hdist
  have hhalf : 1 / 2 ≤ (Real.Gamma ((n : ℝ) + a) / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (a - 1) := by
    linarith [(abs_sub_lt_iff.mp hdist).2]
  have hrpow_pos : 0 < ((n : ℝ) + 1) ^ (a - 1) := Real.rpow_pos_of_pos (by positivity) _
  have hgamma_ge : ((n : ℝ) + 1) ^ (a - 1) ≤ 2 * (Real.Gamma ((n : ℝ) + a) / (n ! : ℝ)) := by
    have := (le_div_iff₀ hrpow_pos).mp hhalf
    linarith
  have hterm_le :
      ((n : ℝ) + 1) ^ (p - 1) ≤
        2 * Real.Gamma a * (Real.Gamma (a + n) / (Real.Gamma a * (n ! : ℝ))) := by
    refine hpow_le.trans (hgamma_ge.trans_eq ?_)
    rw [add_comm a (n : ℝ)]
    field_simp [hGa.ne']
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    abs_pow]
  calc
    |u n| * ((n : ℝ) + 1) ^ (p - 1) * |x| ^ n
        ≤ B * (2 * Real.Gamma a * (Real.Gamma (a + n) / (Real.Gamma a * (n ! : ℝ)))) *
            |x| ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg x) n)
          exact mul_le_mul (hu_le n) hterm_le (Real.rpow_nonneg (by positivity) _) hB_nn
    _ = (2 * B * Real.Gamma a) *
          ((Real.Gamma (a + n) / (Real.Gamma a * (n ! : ℝ))) * |x| ^ n) := by ring

/-- **Summability of regularly varying power series on `(-1, 1)` (convergent weights)**:
if `u n → L` and `|x| < 1`, then `∑' n, u n * (n + 1) ^ (p - 1) * x ^ n` is summable for
every `p : ℝ`. -/
theorem summable_mul_add_one_rpow_mul_pow_of_tendsto {p L : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 L)) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n) :=
  summable_mul_add_one_rpow_mul_pow_of_bddAbove (bddAbove_abs_of_tendsto hu) hx

/-- **Abelian asymptotic for regularly varying power series**: for `δ > 0` and `u n → L`,
`(1 - x) ^ δ * ∑' n, u n * (n + 1) ^ (δ - 1) * x ^ n → L * Γ(δ)` as `x → 1⁻`. -/
theorem tendsto_one_sub_rpow_mul_tsum_of_tendsto {δ L : ℝ} (hδ : 0 < δ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦
        (1 - x) ^ δ * ∑' n : ℕ, u n * ((n : ℝ) + 1) ^ (δ - 1) * x ^ n)
      (𝓝[<] 1) (𝓝 (L * Real.Gamma δ)) := by
  let c : ℕ → ℝ := fun n ↦ u n * ((n : ℝ) + 1) ^ (δ - 1)
  let d : ℕ → ℝ := fun n ↦ Real.Gamma (δ + n) / (Real.Gamma δ * (n ! : ℝ))
  have hGδ : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos hGδ (Nat.cast_pos.mpr n.factorial_pos))
  have hratio_eq :
      (fun n : ℕ ↦ c n / d n) =
        fun n : ℕ ↦ (u n * Real.Gamma δ) /
          ((Real.Gamma ((n : ℝ) + δ) / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (δ - 1)) := by
    ext n
    have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hGn : Real.Gamma ((n : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hrpow : ((n : ℝ) + 1) ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    dsimp only [c, d]
    rw [add_comm δ (n : ℝ)]
    field_simp [hGδ.ne', hn_fac, hGn, hrpow]
  have hratio : Tendsto (fun n : ℕ ↦ c n / d n) atTop (𝓝 (L * Real.Gamma δ)) := by
    rw [hratio_eq]
    have hnum : Tendsto (fun n : ℕ ↦ u n * Real.Gamma δ) atTop (𝓝 (L * Real.Gamma δ)) :=
      hu.mul tendsto_const_nhds
    have hden := tendsto_gamma_add_div_factorial_div_rpow δ
    have hdiv := hnum.mul (hden.inv₀ one_ne_zero)
    simpa only [div_eq_mul_inv, inv_one, mul_one] using hdiv
  set A : ℝ := L * Real.Gamma δ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hratio (ε / 2) (half_pos hε)
  have htail_bound : ∀ n ≥ N, |c n - A * d n| ≤ (ε / 2) * d n := by
    intro n hn
    have hdist := hN n hn
    rw [Real.dist_eq] at hdist
    have hsub : (c n / d n - A) * d n = c n - A * d n := by
      field_simp [(hd_pos n).ne']
    calc
      |c n - A * d n| = |(c n / d n - A) * d n| := by rw [hsub]
      _ = |c n / d n - A| * |d n| := abs_mul _ _
      _ = |c n / d n - A| * d n := by rw [abs_of_pos (hd_pos n)]
      _ ≤ (ε / 2) * d n := mul_le_mul_of_nonneg_right hdist.le (hd_pos n).le
  set C : ℝ := ∑ n ∈ Finset.range N, |c n - A * d n|
  have h1x_zero : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [sub_self] using h
  have hrpow_zero : Tendsto (fun x : ℝ ↦ (1 - x) ^ δ * C) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_mul] using (h1x_zero.rpow_const_nhds_zero hδ).mul tendsto_const_nhds
  have hsmall : ∀ᶠ x in 𝓝[<] (1 : ℝ), (1 - x) ^ δ * C < ε / 2 :=
    hrpow_zero.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, Ioo_mem_nhdsLT zero_lt_one] with x hx_small hx_ioo
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx_ioo.1.le]; exact hx_ioo.2
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_ioo.2
  have hc_sum : Summable (fun n : ℕ ↦ c n * x ^ n) :=
    summable_mul_add_one_rpow_mul_pow_of_tendsto hu hx_abs
  have hd_has : HasSum (fun n : ℕ ↦ d n * x ^ n) ((1 - x) ^ (-δ)) :=
    Real.hasSum_negBinom hδ hx_ioo.1.le hx_ioo.2
  have hd_sum : Summable (fun n : ℕ ↦ d n * x ^ n) := hd_has.summable
  have hAd_sum : Summable (fun n : ℕ ↦ (A * d n) * x ^ n) := by
    have h1 := hd_sum.mul_left A
    simpa only [mul_assoc] using h1
  have hdiff_sum : Summable (fun n : ℕ ↦ (c n - A * d n) * x ^ n) := by
    have h1 := hc_sum.sub hAd_sum
    simpa only [sub_mul] using h1
  have hA_eq : A = (1 - x) ^ δ * ∑' n : ℕ, (A * d n) * x ^ n := by
    simp_rw [mul_assoc, tsum_mul_left, hd_has.tsum_eq]
    rw [mul_left_comm, ← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hdiff_eq :
      (1 - x) ^ δ * (∑' n : ℕ, c n * x ^ n) - A =
        (1 - x) ^ δ * ∑' n : ℕ, (c n - A * d n) * x ^ n := by
    nth_rw 1 [hA_eq]
    rw [← mul_sub, ← hc_sum.tsum_sub hAd_sum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    ring
  have hsplit := hdiff_sum.sum_add_tsum_nat_add N
  have hpref :
      |∑ n ∈ Finset.range N, (c n - A * d n) * x ^ n| ≤ C := by
    calc
      |∑ n ∈ Finset.range N, (c n - A * d n) * x ^ n|
          ≤ ∑ n ∈ Finset.range N, |(c n - A * d n) * x ^ n| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.range N, |c n - A * d n| * x ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx_ioo.1.le n)]
      _ ≤ ∑ n ∈ Finset.range N, |c n - A * d n| := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx_ioo.1.le hx_ioo.2.le)
  have htail_sum : Summable (fun k : ℕ ↦ (ε / 2) * (d (k + N) * x ^ (k + N))) :=
    (hd_sum.comp_injective (add_left_injective N)).mul_left (ε / 2)
  have htail_diff : Summable (fun k : ℕ ↦ (c (k + N) - A * d (k + N)) * x ^ (k + N)) :=
    hdiff_sum.comp_injective (add_left_injective N)
  have htail_bnd : ∀ k : ℕ,
      ‖(c (k + N) - A * d (k + N)) * x ^ (k + N)‖ ≤ (ε / 2) * (d (k + N) * x ^ (k + N)) := by
    intro k
    have hxpow_nn : 0 ≤ x ^ (k + N) := pow_nonneg hx_ioo.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxpow_nn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (htail_bound (k + N) (Nat.le_add_left N k)) hxpow_nn
  have htail_le :
      |∑' k : ℕ, (c (k + N) - A * d (k + N)) * x ^ (k + N)| ≤ (ε / 2) * (1 - x) ^ (-δ) := by
    calc
      |∑' k : ℕ, (c (k + N) - A * d (k + N)) * x ^ (k + N)|
          = ‖∑' k : ℕ, (c (k + N) - A * d (k + N)) * x ^ (k + N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, (ε / 2) * (d (k + N) * x ^ (k + N)) :=
          htail_diff.hasSum.norm_le_of_bounded htail_sum.hasSum htail_bnd
      _ = (ε / 2) * ∑' k : ℕ, d (k + N) * x ^ (k + N) := tsum_mul_left
      _ ≤ (ε / 2) * ∑' n : ℕ, d n * x ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
          have hs := hd_sum.sum_add_tsum_nat_add N
          have hpref_nn : 0 ≤ ∑ n ∈ Finset.range N, d n * x ^ n :=
            Finset.sum_nonneg fun n _ ↦ mul_nonneg (hd_pos n).le (pow_nonneg hx_ioo.1.le n)
          linarith
      _ = (ε / 2) * (1 - x) ^ (-δ) := by rw [hd_has.tsum_eq]
  have htotal :
      |(1 - x) ^ δ * (∑' n : ℕ, c n * x ^ n) - A| ≤ (1 - x) ^ δ * C + ε / 2 := by
    rw [hdiff_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1x_pos δ), ← hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add hpref htail_le)
    have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_pos_of_pos h1x_pos δ).le
    refine hmul.trans_eq ?_
    rw [mul_add, mul_left_comm ((1 - x) ^ δ) (ε / 2), ← Real.rpow_add h1x_pos, add_neg_cancel,
      Real.rpow_zero, mul_one]
  rw [Real.dist_eq]
  exact htotal.trans_lt (by linarith)

/-- **Uniform negative-exponent bound (bounded weights)**: if `p < 0` and `(|u n|)` is
bounded above, there exists `M ≥ 0` such that `∑' n, u n * (n + 1) ^ (p - 1) * x ^ n` is
summable and bounded in absolute value by `M` uniformly for `x ∈ [0, 1)`. -/
theorem exists_tsum_le_of_bddAbove_of_lt_zero {p : ℝ} (hp : p < 0) {u : ℕ → ℝ}
    (hu : BddAbove (Set.range (fun n : ℕ ↦ |u n|))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n) ∧
        |∑' n : ℕ, u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n| ≤ M := by
  obtain ⟨B₀, hB₀⟩ := hu
  set B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hu_le : ∀ n : ℕ, |u n| ≤ B := fun n ↦
    (hB₀ (Set.mem_range_self n)).trans (le_max_left B₀ 0)
  have hp_summable : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (p - 1)) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 - p))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have h2 := (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (1 - p))⁻¹) 1).mpr h1
    have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 - p))⁻¹) =
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ (p - 1) := by
      ext n
      rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity), neg_sub]
    rwa [heq] at h2
  set M : ℝ := B * ∑' n : ℕ, ((n : ℝ) + 1) ^ (p - 1)
  have hM_nn : 0 ≤ M :=
    mul_nonneg hB_nn (tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨M, hM_nn, fun x hx ↦ ?_⟩
  have hdom : Summable (fun n : ℕ ↦ B * ((n : ℝ) + 1) ^ (p - 1)) := hp_summable.mul_left B
  have hbound : ∀ n : ℕ,
      ‖u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n‖ ≤ B * ((n : ℝ) + 1) ^ (p - 1) := by
    intro n
    have hrpow_nn : 0 ≤ ((n : ℝ) + 1) ^ (p - 1) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrpow_nn,
      abs_of_nonneg (pow_nonneg hx.1 n)]
    calc
      |u n| * ((n : ℝ) + 1) ^ (p - 1) * x ^ n
          ≤ (B * ((n : ℝ) + 1) ^ (p - 1)) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hu_le n) hrpow_nn)
              (pow_le_one₀ hx.1 hx.2.le) (pow_nonneg hx.1 n) (mul_nonneg hB_nn hrpow_nn)
      _ = B * ((n : ℝ) + 1) ^ (p - 1) := mul_one _
  have hs := Summable.of_norm_bounded hdom hbound
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hs.hasSum.norm_le_of_bounded hdom.hasSum hbound).trans_eq tsum_mul_left

/-- **Uniform negative-exponent bound (convergent weights)**: if `p < 0` and `u n → L`, there
exists `M ≥ 0` such that `∑' n, u n * (n + 1) ^ (p - 1) * x ^ n` is summable and bounded in
absolute value by `M` uniformly for `x ∈ [0, 1)`. -/
theorem exists_tsum_le_of_tendsto_of_lt_zero {p L : ℝ} (hp : p < 0) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n) ∧
        |∑' n : ℕ, u n * ((n : ℝ) + 1) ^ (p - 1) * x ^ n| ≤ M :=
  exists_tsum_le_of_bddAbove_of_lt_zero hp (bddAbove_abs_of_tendsto hu)

/-! ### Concrete evaluation witnesses and exponent sharpness -/

/-- **Concrete Abelian evaluation at `δ = 1`**: for every `x ∈ [0, 1)`,
`(1 - x) ^ (1 : ℝ) * ∑' n, 1 * (n + 1) ^ (1 - 1) * x ^ n = 1 = 1 * Γ(1)`. -/
theorem one_sub_mul_tsum_pow_eq_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x) ^ (1 : ℝ) *
        ∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) - 1) * x ^ n = 1 := by
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have hgeom := hasSum_geometric_of_lt_one hx.1 hx.2
  have htsum :
      (∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) - 1) * x ^ n) = (1 - x)⁻¹ := by
    refine HasSum.tsum_eq ?_
    simpa [sub_self, Real.rpow_zero] using hgeom
  rw [htsum, Real.rpow_one, mul_inv_cancel₀ h1x]

/-- **Concrete Abelian evaluation at `δ = 2`**: for every `x ∈ [0, 1)`,
`(1 - x) ^ (2 : ℝ) * ∑' n, 1 * (n + 1) ^ (2 - 1) * x ^ n = 1 = 1 * Γ(2)`. -/
theorem one_sub_sq_mul_tsum_add_one_mul_pow_eq_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x) ^ (2 : ℝ) *
        ∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((2 : ℝ) - 1) * x ^ n = 1 := by
  have hnb := Real.hasSum_negBinom (a := 2) (by norm_num) hx.1 hx.2
  have hterm :
      (fun n : ℕ ↦ (1 : ℝ) * ((n : ℝ) + 1) ^ ((2 : ℝ) - 1) * x ^ n) =
        (fun n : ℕ ↦ (Real.Gamma (2 + (n : ℝ)) / (Real.Gamma 2 * (n ! : ℝ))) * x ^ n) := by
    ext n
    have hn_fac : Real.Gamma (2 + (n : ℝ)) = ((n + 1)! : ℝ) := by
      rw [show (2 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have hcoeff : Real.Gamma (2 + (n : ℝ)) / (Real.Gamma 2 * (n ! : ℝ)) = (n : ℝ) + 1 := by
      rw [hn_fac, Real.Gamma_two, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hm_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hm_ne]
    rw [hcoeff, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, one_mul]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  rw [hterm, hnb.tsum_eq, ← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero]

/-- **Explicit Basel bound witness at `p = -1`**: for every `x ∈ [0, 1)`,
`∑' n, (n + 1) ^ (-2) * x ^ n` is summable and bounded in absolute value by `π ^ 2 / 6`. -/
theorem tsum_add_one_rpow_neg_two_mul_pow_le_zeta_two {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (1 : ℝ) * ((n : ℝ) + 1) ^ ((-1 : ℝ) - 1) * x ^ n) ∧
      |∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((-1 : ℝ) - 1) * x ^ n| ≤ Real.pi ^ 2 / 6 := by
  have hzeta : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) (Real.pi ^ 2 / 6) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr
      hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  have hbound : ∀ n : ℕ,
      ‖(1 : ℝ) * ((n : ℝ) + 1) ^ ((-1 : ℝ) - 1) * x ^ n‖ ≤ ((n : ℝ) + 1) ^ (-2 : ℝ) := by
    intro n
    have hpow : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2.le
    have hpow_nn : 0 ≤ x ^ n := pow_nonneg hx.1 n
    have hrpow_nn : 0 ≤ ((n : ℝ) + 1) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, one_mul, show (-1 : ℝ) - 1 = (-2 : ℝ) by ring,
      abs_of_nonneg (mul_nonneg hrpow_nn hpow_nn)]
    exact mul_le_of_le_one_right hrpow_nn hpow
  have hs : Summable (fun n : ℕ ↦ (1 : ℝ) * ((n : ℝ) + 1) ^ ((-1 : ℝ) - 1) * x ^ n) :=
    Summable.of_norm_bounded hzeta.summable hbound
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  exact hs.hasSum.norm_le_of_bounded hzeta hbound

/-- **Sharpness of `p < 0` in `Real.exists_tsum_le_of_tendsto_of_lt_zero`**: at `p = 0` and
constant `u ≡ 1`, the power series `∑' n, (n + 1)⁻¹ * x ^ n` is unbounded on `[0, 1)`. -/
theorem not_exists_tsum_le_zero :
    ¬ ∃ M : ℝ, ∀ x ∈ Set.Ico (0 : ℝ) 1,
      |∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n| ≤ M := by
  rintro ⟨M, hM⟩
  have hnot : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    intro hs
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) = fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      ext n; rw [Nat.cast_add, Nat.cast_one, one_div]
    rw [heq] at hs
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hs)
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦
    inv_nonneg.mpr (by positivity)).mp hnot
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (M + 1)
  have hN' : M + 1 ≤ ∑ i ∈ Finset.range N, ((i : ℝ) + 1)⁻¹ := hN N le_rfl
  have hcont : ContinuousAt (fun x : ℝ ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * x ^ n) 1 := by
    fun_prop
  have hval : (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * (1 : ℝ) ^ n) =
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by simp
  have hlt : M < ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * (1 : ℝ) ^ n := by
    rw [hval]; linarith
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), M < ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * x ^ n :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
  obtain ⟨x, hx_gt, hx_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_mem.1.le, hx_mem.2⟩
  have hsum := summable_mul_add_one_rpow_mul_pow_of_tendsto
    (p := 0) (u := fun _ ↦ (1 : ℝ)) (L := 1) tendsto_const_nhds
    (by rw [abs_of_nonneg hx_ico.1]; exact hx_ico.2)
  have hterm : ∀ n : ℕ,
      (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n = ((n : ℝ) + 1)⁻¹ * x ^ n := fun n ↦ by
    rw [one_mul, zero_sub, Real.rpow_neg_one]
  have hnn : ∀ n : ℕ, 0 ≤ (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n := fun n ↦ by
    rw [hterm]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg hx_ico.1 n)
  have hle_tsum :
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * x ^ n ≤
        ∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n := by
    have h1 := hsum.sum_le_tsum (Finset.range N) fun n _ ↦ hnn n
    refine le_trans ?_ h1
    exact le_of_eq (Finset.sum_congr rfl fun n _ ↦ (hterm n).symm)
  have hle_abs :
      ∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n ≤
        |∑' n : ℕ, (1 : ℝ) * ((n : ℝ) + 1) ^ ((0 : ℝ) - 1) * x ^ n| :=
    le_abs_self _
  exact lt_irrefl M (hx_gt.trans_le (hle_tsum.trans (hle_abs.trans (hM x hx_ico))))

end Real
