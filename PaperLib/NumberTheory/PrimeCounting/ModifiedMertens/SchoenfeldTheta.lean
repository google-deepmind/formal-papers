module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unconditional Chebyshev Error Bounds and Schoenfeld's Equivalences with the Riemann Hypothesis

This module establishes unconditional logarithmic-saving bounds for Chebyshev's first function
$\theta(x)$ and consecutive prime gaps $p_{k+1} - p_k$, together with Schoenfeld's two classical
characterizations of `RiemannHypothesis` in terms of the prime-counting error $|\theta(x) - x|$:

1. **Unconditional Chebyshev and prime-gap bounds**:
   - $|\theta(x) - x| < C_0 x / \log x$ for all $x > 1$;
   - $p_{k+1} - p_k < C_1 p_k / \log p_k$ for all $k \in \mathbb{N}$.
2. **Schoenfeld's characterizations of the Riemann Hypothesis**:
   - `RiemannHypothesis` holds if and only if for every $\varepsilon > 0$ there exists $C > 0$ such
     that $|\theta(x) - x| < C x^{1/2 + \varepsilon}$ for all $x > 1$;
   - `RiemannHypothesis` holds if and only if there exists $X_0 > 0$ such that
     $|\theta(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ for all $x > X_0$.

## Main declarations

- `PaperLib.Chebyshev.exists_abs_theta_sub_self_lt_div_log`
- `PaperLib.Nat.exists_nth_prime_succ_sub_lt_div_log`
- `PaperLib.Chebyshev.exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh`
- `PaperLib.Chebyshev.exists_abs_theta_sub_lt_rpow_of_rh`
- `PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow`
- `PaperLib.Chebyshev.riemannHypothesis_iff_exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi`

## References

* Gennadiy Kalyabin, *Remainder in the Modified Mertens Formula and Ramanujan Inequality*,
  arXiv:2201.02663 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology ArithmeticFunction.vonMangoldt

/-! ### 1. Unconditional Chebyshev Error and Prime-Gap Bounds -/

namespace PaperLib.Chebyshev

/-- Unconditional logarithmic-saving bound on Chebyshev's first function across $(1, \infty)$:
there exists $C_0 > 0$ such that $|\theta(x) - x| < C_0 x / \log x$ for every real $x > 1$. -/
theorem exists_abs_theta_sub_self_lt_div_log :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 1 < x → |Chebyshev.theta x - x| < C₀ * x / Real.log x := by
  obtain ⟨C, hC_pos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  set C₀ : ℝ := max (C + 1) 2
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  rcases le_or_gt 2 x with hx2 | hx2
  · have hle := hC x hx2
    rw [pow_one] at hle
    have hlt_C : C < C₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    calc |Chebyshev.theta x - x|
        ≤ C * x / Real.log x := hle
      _ < C₀ * x / Real.log x := by
          rw [div_lt_div_iff_of_pos_right hlogx_pos]
          exact mul_lt_mul_of_pos_right hlt_C hx_pos
  · rw [Chebyshev.theta_eq_zero_of_lt_two hx2, zero_sub, abs_neg, abs_of_pos hx_pos]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogx_lt1 : Real.log x < 1 := (Real.log_le_log hx_pos hx2.le).trans_lt hlog2_lt1
    have h2_le : (2 : ℝ) ≤ C₀ := le_max_right _ _
    rw [lt_div_iff₀ hlogx_pos]
    nlinarith

/-- On any half-open interval $[p_k, p_{k+1})$ between consecutive primes, Chebyshev's first
function $\theta(y)$ coincides with $\theta(p_k)$. -/
private lemma theta_eq_of_mem_nth_prime_Ico {k : ℕ} {y : ℝ}
    (hlo : (Nat.nth Nat.Prime k : ℝ) ≤ y) (hhi : y < (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    Chebyshev.theta y = Chebyshev.theta (Nat.nth Nat.Prime k) := by
  have hy_nn : 0 ≤ y := le_trans (Nat.cast_nonneg _) hlo
  have hfl_ge : Nat.nth Nat.Prime k ≤ ⌊y⌋₊ := Nat.le_floor hlo
  have hfl_lt : ⌊y⌋₊ < Nat.nth Nat.Prime (k + 1) := by
    exact_mod_cast (Nat.floor_le hy_nn).trans_lt hhi
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
  congr 1
  ext q
  simp only [Nat.mem_primesLE]
  refine ⟨fun ⟨hq_le, hq_prime⟩ ↦ ⟨?_, hq_prime⟩,
    fun ⟨hq_le, hq_prime⟩ ↦ ⟨hq_le.trans hfl_ge, hq_prime⟩⟩
  have hq_lt : q < Nat.nth Nat.Prime (k + 1) := lt_of_le_of_lt hq_le hfl_lt
  have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq_prime
  rw [← hq_eq] at hq_lt ⊢
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact hmono.monotone (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hq_lt))

end PaperLib.Chebyshev

namespace PaperLib.Nat

/-- Unconditional logarithmic-saving bound on consecutive prime gaps: there exists $C_1 > 0$ such
that $p_{k+1} - p_k < C_1 p_k / \log p_k$ for every $k \in \mathbb{N}$, where $p_k$ denotes the
$k$-th prime (`Nat.nth Nat.Prime k`). -/
theorem exists_nth_prime_succ_sub_lt_div_log :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ,
      (Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ) <
        C₁ * (Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ) := by
  obtain ⟨C₀, hC₀_pos, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_lt_div_log
  set K : ℕ := Nat.ceil (Real.exp (6 * C₀)) + 1
  set r : ℕ → ℝ := fun j ↦
    ((Nat.nth Nat.Prime (j + 1) : ℝ) - (Nat.nth Nat.Prime j : ℝ)) *
      Real.log (Nat.nth Nat.Prime j : ℝ) / (Nat.nth Nat.Prime j : ℝ)
  have hr_nonneg : ∀ j : ℕ, 0 ≤ r j := fun j ↦ by
    have hp_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ j + 2).trans (Nat.add_two_le_nth_prime j)
    have hp_lt : (Nat.nth Nat.Prime j : ℝ) < (Nat.nth Nat.Prime (j + 1) : ℝ) := by
      exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime j : ℝ) := Real.log_pos (by linarith)
    exact div_nonneg (mul_nonneg (by linarith) hlog_pos.le) (by linarith)
  set M : ℝ := ∑ j ∈ Finset.range K, r j
  set C₁ : ℝ := max (4 * C₀) (M + 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun k ↦ ?_⟩
  set p : ℝ := (Nat.nth Nat.Prime k : ℝ)
  set q : ℝ := (Nat.nth Nat.Prime (k + 1) : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ p :=
    (by exact_mod_cast (by omega : 2 ≤ k + 2).trans (Nat.add_two_le_nth_prime k) :
      (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ))
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  rcases le_or_gt (Real.exp (6 * C₀)) p with hp_big | hp_small
  · have hlogp_ge : 6 * C₀ ≤ Real.log p := (Real.le_log_iff_exp_le hp_pos).mpr hp_big
    set y : ℝ := p * (1 + 3 * C₀ / Real.log p)
    have hfrac_pos : 0 < 3 * C₀ / Real.log p := by positivity
    have hfrac_le : 3 * C₀ / Real.log p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlogp_pos (by norm_num)]; linarith
    have hp_lt_y : p < y := by dsimp only [y]; nlinarith
    have hy_le : y ≤ (3 / 2 : ℝ) * p := by dsimp only [y]; nlinarith
    have hlogy_ge : Real.log p ≤ Real.log y := Real.log_le_log hp_pos hp_lt_y.le
    have hq_le_y : q ≤ y := by
      by_contra hlt
      push Not at hlt
      have hth_eq : Chebyshev.theta y = Chebyshev.theta p :=
        Chebyshev.theta_eq_of_mem_nth_prime_Ico hp_lt_y.le hlt
      have herr_p := htheta p (by linarith)
      have herr_y := htheta y (by linarith)
      have hy_div : C₀ * y / Real.log y ≤ (3 / 2 : ℝ) * (C₀ * p / Real.log p) := by
        calc C₀ * y / Real.log y
            ≤ C₀ * ((3 / 2 : ℝ) * p) / Real.log p :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy_le hC₀_pos.le)
                hlogp_pos hlogy_ge
          _ = (3 / 2 : ℝ) * (C₀ * p / Real.log p) := by ring
      have hdiff_eq : y - p = (Chebyshev.theta p - p) - (Chebyshev.theta y - y) := by
        rw [hth_eq]; ring
      have htri : |y - p| ≤ |Chebyshev.theta p - p| + |Chebyshev.theta y - y| := by
        rw [hdiff_eq]; exact abs_sub _ _
      have hyp_val : y - p = 3 * (C₀ * p / Real.log p) := by dsimp only [y]; ring
      rw [abs_of_pos (by linarith : 0 < y - p), hyp_val] at htri
      linarith [show 0 < C₀ * p / Real.log p by positivity]
    have h3_lt_4 : 3 * C₀ < C₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    calc q - p ≤ y - p := by linarith
      _ = 3 * C₀ * p / Real.log p := by dsimp only [y]; ring
      _ < C₁ * p / Real.log p := by
          rw [div_lt_div_iff_of_pos_right hlogp_pos]
          exact mul_lt_mul_of_pos_right h3_lt_4 hp_pos
  · have hk_lt : k < K := by
      have hk_le_p : (k : ℝ) ≤ p :=
        (by exact_mod_cast (by omega : k ≤ k + 2).trans (Nat.add_two_le_nth_prime k) :
          (k : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ))
      have hk_le_ceil : k ≤ Nat.ceil (Real.exp (6 * C₀)) := by
        exact_mod_cast (hk_le_p.trans_lt hp_small).le.trans (Nat.le_ceil _)
      dsimp only [K]; omega
    have hrk_le : r k ≤ M :=
      Finset.single_le_sum (fun j _ ↦ hr_nonneg j) (Finset.mem_range.mpr hk_lt)
    have hrk_lt : r k < C₁ :=
      lt_of_lt_of_le (by linarith : r k < M + 1) (le_max_right _ _)
    dsimp only [r] at hrk_lt
    rw [div_lt_iff₀ hp_pos] at hrk_lt
    rw [lt_div_iff₀ hlogp_pos]
    linarith

end PaperLib.Nat

/-! ### 2. Schoenfeld's Explicit $1 / (8\pi)$ Bound Under `RiemannHypothesis` -/

namespace PaperLib.Chebyshev

/-- Elementary exponential upper bound $\exp(t) \le 1 + 2t$ on $[0, 1/2]$. -/
private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Dual Hann-smoothing inequality: $\psi(x) \le \int_0^L \psi(x e^L e^{-u}) w_L(u)\,du$ for
$L > 0$ and $x > 0$. -/
private lemma le_hann_chebyshevPsi_mul_exp {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Chebyshev.psi x ≤
      ∫ u in (0 : ℝ)..L,
        Chebyshev.psi ((x * Real.exp L) * Real.exp (-u)) *
          ExplicitPrimeAbundancy.hannWeight L u := by
  have hy_pos : 0 < x * Real.exp L := mul_pos hx (Real.exp_pos L)
  rw [ExplicitPrimeAbundancy.hann_chebyshevPsi_eq_sum hL hy_pos,
    Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊),
    ArithmeticFunction.map_zero, zero_add]
  have hfl_le : ⌊x⌋₊ ≤ ⌊x * Real.exp L⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_right hx.le (Real.one_le_exp hL.le))
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x * Real.exp L⌋₊ :=
    Finset.Ioc_subset_Ioc_right hfl_le
  have hnonneg : ∀ n ∈ Finset.Ioc 0 ⌊x * Real.exp L⌋₊,
      n ∉ Finset.Ioc 0 ⌊x⌋₊ →
      0 ≤ Λ n * ExplicitPrimeAbundancy.hannRamp L (Real.log (x * Real.exp L / (n : ℝ))) :=
    fun n _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (ExplicitPrimeAbundancy.hannRamp_nonneg hL)
  refine (Finset.sum_le_sum (fun n hn ↦ ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
  rw [Finset.mem_Ioc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
  have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
  have hlog_ge : L ≤ Real.log (x * Real.exp L / (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr hn_le_x)
    have hrew : x * Real.exp L / (n : ℝ) = (x / (n : ℝ)) * Real.exp L := by ring
    rw [hrew, Real.log_mul (by positivity) (Real.exp_pos L).ne', Real.log_exp]
    linarith
  rw [ExplicitPrimeAbundancy.hannRamp_of_ge hL hlog_ge, mul_one]

/-- Combined Abel-summation upper bound on the low-height (`13 < γ ≤ √x`) and high-height
(`√x < γ ≤ T'`) reciprocal zero-ordinate sums for $x \ge 750000$. -/
private lemma zetaZeroPowSum_combined_le {x T' : ℝ} (hx : 750000 ≤ x)
    (hT' : Real.sqrt x ≤ T') :
    ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 (Real.sqrt x) +
        ((Real.sqrt x) ^ 3 / (6 * Real.pi)) *
          ExplicitPrimeAbundancy.zetaZeroPowSum 4 (Real.sqrt x) T' ≤
      (Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9 := by
  set c : ℝ := Real.sqrt x
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hpow1 : ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c ≤
      (Real.log x) ^ 2 / (16 * Real.pi) -
        (Real.log (2 * Real.pi) / (4 * Real.pi)) * Real.log x + 7 := by
    have h1 := ExplicitPrimeAbundancy.zetaZeroPowSum_one_le (a := 13) (b := c)
      (by norm_num) (by linarith)
    have hlog_c : Real.log (c / (2 * Real.pi)) = Real.log x / 2 - Real.log (2 * Real.pi) := by
      rw [Real.log_div hc_pos.ne' (by positivity), show c = Real.sqrt x from rfl,
        Real.log_sqrt hx_pos.le]
    have hsq_exp : (Real.log (c / (2 * Real.pi))) ^ 2 / (4 * Real.pi) =
        (Real.log x) ^ 2 / (16 * Real.pi) -
          (Real.log (2 * Real.pi) / (4 * Real.pi)) * Real.log x +
          (Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi) := by
      rw [hlog_c]; field_simp [Real.pi_pos.ne']; ring
    have hdrop1 : 0 ≤ (Real.log (13 / (2 * Real.pi))) ^ 2 / (4 * Real.pi) := by positivity
    have hdrop2 : 0 ≤ 4 / c := by positivity
    have hconst1 : (Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi) ≤ 1 := by
      have hl2p_nn : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.pi_gt_three])
      have hl2p_lt2 : Real.log (2 * Real.pi) < 2 :=
        ExplicitPrimeAbundancy.log_two_pi_lt.trans (by norm_num)
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hconst2 : 2 * (4 * Real.log 13 + 21) / 13 + 4 / 13 ≤ 6 := by
      linarith [ExplicitPrimeAbundancy.log_13_lt]
    have h4sub : 4 * (1 / (13 : ℝ) - 1 / c) = 4 / 13 - 4 / c := by ring
    rw [sub_div, hsq_exp, h4sub] at h1
    linarith
  have hpow4 : (c ^ 3 / (6 * Real.pi)) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T' ≤
      (1 / (72 * Real.pi ^ 2)) * Real.log x + 2 := by
    have htail := ExplicitPrimeAbundancy.zetaZeroPowSum_four_tail_le (a := c) (b := T')
      (by linarith) hT'
    have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ c ^ 3 / (6 * Real.pi))
    have hrew : (c ^ 3 / (6 * Real.pi)) *
        ((3 * Real.log (c / (2 * Real.pi)) + 1) / (18 * Real.pi * c ^ 3) +
          (8 * Real.log c + 43) / c ^ 4) =
        (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) +
          (8 * Real.log c + 43) / (6 * Real.pi * c) := by
      field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
    rw [hrew] at hmul
    have hlog_c_le : Real.log (c / (2 * Real.pi)) ≤ Real.log x / 2 := by
      rw [Real.log_div hc_pos.ne' (by positivity), show c = Real.sqrt x from rfl,
        Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)]
    have ht1 : (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) ≤
        (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 := by
      have hden : (0 : ℝ) < 108 * Real.pi ^ 2 := by positivity
      have hsub : (3 * Real.log (c / (2 * Real.pi)) + 1) / (108 * Real.pi ^ 2) ≤
          (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      have heq : (3 * (Real.log x / 2) + 1) / (108 * Real.pi ^ 2) =
          (1 / (72 * Real.pi ^ 2)) * Real.log x + 1 / (108 * Real.pi ^ 2) := by
        field_simp [Real.pi_pos.ne']; ring
      have hsmall : 1 / (108 * Real.pi ^ 2) ≤ 1 := by
        rw [div_le_one hden]; nlinarith [Real.pi_gt_three]
      linarith
    have ht2 : (8 * Real.log c + 43) / (6 * Real.pi * c) ≤ 1 := by
      have hlogc_lin : Real.log c ≤ c := by linarith [Real.log_le_sub_one_of_pos hc_pos]
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcoeff_neg :
      -(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2) ≤ -(1 / 8 : ℝ) := by
    have h1 : (1 / 7 : ℝ) ≤ Real.log (2 * Real.pi) / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [ExplicitPrimeAbundancy.log_two_pi_gt, Real.pi_lt_d2]
    have h2 : 1 / (72 * Real.pi ^ 2) ≤ 1 / 648 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [Real.pi_gt_three])
    linarith
  have hmul_log :
      (-(Real.log (2 * Real.pi) / (4 * Real.pi)) + 1 / (72 * Real.pi ^ 2)) * Real.log x ≤
        -(1 / 8 : ℝ) * Real.log x :=
    mul_le_mul_of_nonneg_right hcoeff_neg hlog_pos.le
  linarith

/-- Under `RiemannHypothesis`, for $x \ge 750000$, $L = 4\pi / \sqrt{x}$, $y > 0$, and any $T$,
the Hann-smoothed zero sum satisfies
`zetaZeroSum L y T ≤ √y * ((log x)^2 / (16π) - (1 / 8) * log x + 9)`. -/
private lemma zetaZeroSum_le_of_rh (hRH : RiemannHypothesis) (T : ℝ) {x y : ℝ}
    (hx : 750000 ≤ x) (hy : 0 < y) :
    ExplicitPrimeAbundancy.zetaZeroSum (4 * Real.pi / Real.sqrt x) y T ≤
      Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9) := by
  set c : ℝ := Real.sqrt x
  set L : ℝ := 4 * Real.pi / c
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hL_pos : 0 < L := by positivity
  set T' : ℝ := max c T
  have hstep0 : ExplicitPrimeAbundancy.zetaZeroSum L y T ≤
      ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 T' :=
    ExplicitPrimeAbundancy.zetaZeroSum_le_bandSum hy (le_max_right c T)
      (le_trans (by linarith : (13 : ℝ) ≤ c) (le_max_left c T))
  have hsplit : ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 T' =
      ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c +
        ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' :=
    ExplicitPrimeAbundancy.zetaZeroBandSum_add (by norm_num) (by linarith) (le_max_left c T)
  have hband1 : ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c ≤
      Real.sqrt y * ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c := by
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ h13 _ ↦ ?_
    obtain ⟨hre0, hre1, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rw [riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ0, ← Real.sqrt_eq_rpow]
    have hdiv := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_one_div_im hL_pos
      (by linarith) (by linarith)
    calc Real.sqrt y * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ Real.sqrt y * (1 / ρ.im) := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg y)
      _ = Real.sqrt y / ρ.im ^ 1 := by rw [pow_one]; ring
  have hband2 : ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' ≤
      (Real.sqrt y * (c ^ 3 / (6 * Real.pi))) *
        ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T' := by
    have hω : 2 * Real.pi / L < c := by
      have heq : 2 * Real.pi / L = c / 2 := by
        dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
      linarith
    have hcoeff : (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * c)) ^ 2) =
        c ^ 3 / (6 * Real.pi) := by
      have hLc : L * c = 4 * Real.pi := by dsimp only [L]; field_simp [hc_pos.ne']
      rw [hLc, show 2 * Real.pi / (4 * Real.pi) = (1 / 2 : ℝ) by
        field_simp [Real.pi_pos.ne']; ring]
      dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']; ring
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum hc_pos.le fun ρ hρ h_im _ ↦ ?_
    obtain ⟨hre0, hre1, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rw [riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ0, ← Real.sqrt_eq_rpow]
    have hdec := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL_pos hω
      (by linarith) h_im
    rw [hcoeff] at hdec
    calc Real.sqrt y * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ Real.sqrt y * ((c ^ 3 / (6 * Real.pi)) / ρ.im ^ 4) :=
          mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg y)
      _ = (Real.sqrt y * (c ^ 3 / (6 * Real.pi))) / ρ.im ^ 4 := by ring
  calc ExplicitPrimeAbundancy.zetaZeroSum L y T
      ≤ ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 c +
          ExplicitPrimeAbundancy.zetaZeroBandSum L y c T' := hstep0.trans_eq hsplit
    _ ≤ Real.sqrt y * ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c +
          Real.sqrt y * ((c ^ 3 / (6 * Real.pi)) *
            ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T') := by linarith [hband1, hband2]
    _ = Real.sqrt y * (ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 c +
          (c ^ 3 / (6 * Real.pi)) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 c T') := by ring
    _ ≤ Real.sqrt y * ((Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9) :=
        mul_le_mul_of_nonneg_left (zetaZeroPowSum_combined_le hx (le_max_left c T))
          (Real.sqrt_nonneg y)

/-- Bound on `hannLeftLineBound (4π / √x) y` for $x \ge 750000$ and $y \ge x$. -/
private lemma hannLeftLineBound_le_log_poly {x y : ℝ} (hx : 750000 ≤ x) (hxy : x ≤ y) :
    ExplicitPrimeAbundancy.hannLeftLineBound (4 * Real.pi / Real.sqrt x) y ≤
      (Real.log x) ^ 2 + 28 * Real.log x + 41 := by
  set c : ℝ := Real.sqrt x
  set L : ℝ := 4 * Real.pi / c
  have hc_ge : 866 ≤ c := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  rw [ExplicitPrimeAbundancy.hannLeftLineBound_eq]
  have h4piL : 4 * Real.pi / L = c := by
    dsimp only [L]; field_simp [Real.pi_pos.ne', hc_pos.ne']
  have hinvL_nn : 0 ≤ 1 / L := by dsimp only [L]; positivity
  have hinvL : 1 / L ≤ c := by
    dsimp only [L]; rw [one_div_div]
    exact div_le_self hc_pos.le (by linarith [Real.pi_gt_three])
  rw [h4piL]
  have hc2_le_x : c + 2 ≤ x := by nlinarith [Real.sq_sqrt hx_pos.le]
  have hlog_c2 : Real.log (c + 2) ≤ Real.log x := Real.log_le_log (by linarith) hc2_le_x
  have hlog_c2_nn : 0 ≤ Real.log (c + 2) := Real.log_nonneg (by linarith)
  have hlog_c : Real.log c ≤ Real.log x := Real.log_le_log hc_pos (by linarith)
  have hlog_c_nn : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hy_rpow_le : y ^ (-(1 / 2 : ℝ)) ≤ c⁻¹ := by
    rw [Real.rpow_neg hy_pos.le]
    refine inv_anti₀ hc_pos ?_
    rw [show c = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x]
    exact Real.rpow_le_rpow hx_pos.le hxy (by norm_num)
  have hcinv_le1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hprod_log : (Real.log (c + 2) + 28) * Real.log c ≤ (Real.log x + 28) * Real.log x :=
    mul_le_mul (by linarith) hlog_c hlog_c_nn (by linarith)
  have hinner_nn : 0 ≤ 40 + (Real.log (c + 2) + 28) * Real.log c + 1 / L :=
    add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by linarith) hlog_c_nn)) hinvL_nn
  calc y ^ (-(1 / 2 : ℝ)) * (40 + (Real.log (c + 2) + 28) * Real.log c + 1 / L)
      ≤ c⁻¹ * (40 + (Real.log x + 28) * Real.log x + c) :=
        mul_le_mul hy_rpow_le (by linarith) hinner_nn (by positivity)
    _ = c⁻¹ * (40 + (Real.log x + 28) * Real.log x) + 1 := by field_simp [hc_pos.ne']
    _ ≤ 1 * (40 + (Real.log x + 28) * Real.log x) + 1 := by gcongr
    _ = (Real.log x) ^ 2 + 28 * Real.log x + 41 := by ring

/-- Pure real-algebra domination of lower-order error terms for $u > 200$ and $c = \exp(u/2)$. -/
private lemma lower_order_error_lt_zero {u c : ℝ} (hu : 200 < u) (hc : Real.exp (u / 2) = c) :
    -(1 / 4 : ℝ) * c * u + 44 * c + 2 * u ^ 2 + 28 * u + 405 < 0 := by
  have hu_pos : 0 < u / 2 := by linarith
  have hpow3 := Real.pow_div_factorial_le_exp (u / 2) hu_pos.le 3
  rw [hc, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hpow3
  have hc_pos : 0 < c := hc ▸ Real.exp_pos (u / 2)
  have hu3_le : u ^ 3 ≤ 48 * c := by
    have : (u / 2) ^ 3 = u ^ 3 / 8 := by ring
    rw [this] at hpow3
    linarith
  have hpoly_lt : 2 * u ^ 2 + 28 * u + 405 < 6 * c := by
    have hu2_pos : 0 < u ^ 2 := by positivity
    have h1 : 2 * u ^ 2 + 28 * u + 405 < 4 * u ^ 2 := by nlinarith only [hu]
    have h2 : 4 * u ^ 2 < 25 * u ^ 2 := by linarith
    have h3 : 25 * u ^ 2 < u ^ 3 / 8 := by
      have : u ^ 3 = u * u ^ 2 := by ring
      rw [this]
      nlinarith only [hu, hu2_pos]
    linarith
  have h50c : 50 * c < (1 / 4 : ℝ) * c * u := by nlinarith only [hu, hc_pos]
  linarith

/-- Under `RiemannHypothesis`, there exists $X_0 > 0$ such that
$|\theta(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ for all real $x > X_0$. -/
theorem exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh (h : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  refine ⟨Real.exp 200, Real.exp_pos 200, fun x hx_gt ↦ ?_⟩
  have hx_750 : 750000 ≤ x := by
    have h15 : (3600000 : ℝ) < Real.exp (152 / 10 : ℝ) := ExplicitPrimeAbundancy.exp_15_2_gt
    have hexp_le : Real.exp (152 / 10 : ℝ) ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hu_gt200 : 200 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt
  have hc_ge : 866 ≤ Real.sqrt x := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (866 : ℝ) ^ 2 ≤ x)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hc_pos : 0 < Real.sqrt x := by linarith
  set L : ℝ := 4 * Real.pi / Real.sqrt x
  have hL_pos : 0 < L := by positivity
  have hL_le_half : L ≤ 1 / 2 := by
    dsimp only [L]; rw [div_le_iff₀ hc_pos]; linarith [Real.pi_lt_d2]
  have hL_le1 : L ≤ 1 := by linarith
  set Qx : ℝ := (Real.log x) ^ 2 / (16 * Real.pi) - (1 / 8 : ℝ) * Real.log x + 9
  have hQx_nn : 0 ≤ Qx := by
    dsimp only [Qx]
    have h1 : (Real.log x) ^ 2 / 64 ≤ (Real.log x) ^ 2 / (16 * Real.pi) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.pi_lt_d2])
    have h2 : 0 ≤ (Real.log x) ^ 2 / 64 - (1 / 8 : ℝ) * Real.log x + 9 := by
      have : 0 ≤ (Real.log x / 8 - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    linarith
  -- Step 1: Upper bound on `x - Chebyshev.theta x`.
  have hpsi_lo := ExplicitPrimeAbundancy.hann_psi_lower_bound (L := L) (x := x)
    (B := Real.sqrt x * Qx) (B₁ := 1 / 2) hL_pos hL_le1 hx_ge1
    (fun T _ ↦ zetaZeroSum_le_of_rh h T hx_750 hx_pos)
    (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T)
  have hxL_eq : x * L = 4 * Real.pi * Real.sqrt x := by
    have hx_sq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
    calc x * L = (Real.sqrt x * Real.sqrt x) * (4 * Real.pi / Real.sqrt x) := by rw [← hx_sq]
      _ = 4 * Real.pi * Real.sqrt x := by field_simp [hc_pos.ne']
  have hleft_x := hannLeftLineBound_le_log_poly hx_750 le_rfl
  have hpsi_theta_hi := ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hx_750
  have hlo_err : x - Chebyshev.theta x ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
        28 * Real.sqrt x + (Real.log x) ^ 2 + 28 * Real.log x + 177 := by
    have hhalf_xL : x * (L / 2) ≤ 7 * Real.sqrt x := by
      have : x * (L / 2) = (2 * Real.pi) * Real.sqrt x := by linarith [hxL_eq]
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hc_pos.le
    have h2B : 2 * (Real.sqrt x * Qx) =
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
          (1 / 4 : ℝ) * Real.sqrt x * Real.log x + 18 * Real.sqrt x := by
      dsimp only [Qx]; field_simp [Real.pi_pos.ne']; ring
    linarith [hpsi_lo, hleft_x, hpsi_theta_hi, hhalf_xL, h2B]
  -- Step 2: Upper bound on `Chebyshev.theta x - x`.
  set y : ℝ := x * Real.exp L
  have hy_ge_x : x ≤ y := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hL_pos.le)
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hy_ge_x
  have hpsi_le_int := le_hann_chebyshevPsi_mul_exp hL_pos hx_pos
  have hexp_y := (abs_le.mp (ExplicitPrimeAbundancy.hann_explicit_formula_abs_le
    (L := L) (x := y) (B := Real.sqrt y * Qx) hL_pos hL_le1 (hx_ge1.trans hy_ge_x)
    (fun T _ ↦ zetaZeroSum_le_of_rh h T hx_750 hy_pos))).2
  have hΦ1_le1 : (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL_pos (by simp)))
  have hld0_le : -(logDeriv riemannZeta 0).re ≤ 136 := by
    have h0 := (abs_le.mp (ExplicitPrimeAbundancy.abs_logDeriv_riemannZeta_zero_re_le
      (B₁ := 1 / 2) (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T))).1
    linarith
  have hy_sub_x : y - x ≤ 26 * Real.sqrt x := by
    have hexpL : Real.exp L ≤ 1 + 2 * L := exp_le_one_add_two_mul hL_pos.le hL_le_half
    have h1 : y - x ≤ 2 * (x * L) := by
      dsimp only [y]; linarith [mul_le_mul_of_nonneg_left hexpL hx_pos.le]
    rw [hxL_eq] at h1
    have h8pi : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
    have h2 : 2 * (4 * Real.pi * Real.sqrt x) = (8 * Real.pi) * Real.sqrt x := by ring
    linarith [mul_le_mul_of_nonneg_right h8pi hc_pos.le]
  have hsqrty_le : Real.sqrt y ≤ Real.sqrt x + 4 * Real.pi := by
    have hsq_exp : Real.sqrt (Real.exp L) = Real.exp (L / 2) := by
      rw [show Real.exp L = (Real.exp (L / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le]
    have hexp_half : Real.exp (L / 2) ≤ 1 + L := by
      linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ L / 2) (by linarith : L / 2 ≤ 1 / 2)]
    calc Real.sqrt y = Real.sqrt x * Real.sqrt (Real.exp L) := Real.sqrt_mul hx_pos.le _
      _ = Real.sqrt x * Real.exp (L / 2) := by rw [hsq_exp]
      _ ≤ Real.sqrt x * (1 + L) := mul_le_mul_of_nonneg_left hexp_half hc_pos.le
      _ = Real.sqrt x + 4 * Real.pi := by dsimp only [L]; field_simp [hc_pos.ne']
  have hleft_y := hannLeftLineBound_le_log_poly hx_750 hy_ge_x
  have hhi_err : Chebyshev.theta x - x ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
        44 * Real.sqrt x + 2 * (Real.log x) ^ 2 + 28 * Real.log x + 405 := by
    have hyΦ : y * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ y :=
      mul_le_of_le_one_right hy_pos.le hΦ1_le1
    have h2By : 2 * (Real.sqrt y * Qx) ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
          (1 / 4 : ℝ) * Real.sqrt x * Real.log x +
          18 * Real.sqrt x + (Real.log x) ^ 2 + 228 := by
      have hstep : 2 * (Real.sqrt y * Qx) ≤ 2 * ((Real.sqrt x + 4 * Real.pi) * Qx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrty_le hQx_nn) (by norm_num)
      have hexp_alg : 2 * ((Real.sqrt x + 4 * Real.pi) * Qx) =
          Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
            (1 / 4 : ℝ) * Real.sqrt x * Real.log x + 18 * Real.sqrt x +
            (Real.log x) ^ 2 / 2 - Real.pi * Real.log x + 72 * Real.pi := by
        dsimp only [Qx]; field_simp [Real.pi_pos.ne']; ring
      have h72pi : 72 * Real.pi ≤ 228 := by linarith [Real.pi_lt_d2]
      have hpi_u : 0 ≤ Real.pi * Real.log x := mul_nonneg Real.pi_pos.le (by linarith)
      have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      linarith
    linarith [Chebyshev.theta_le_psi x, hpsi_le_int, hexp_y, hyΦ, hld0_le, hy_sub_x, hleft_y, h2By]
  have hdom := lower_order_error_lt_zero (c := Real.sqrt x) hu_gt200 (by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring)
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Deduction of the $\varepsilon$-power error bound from the $1 / (8\pi)$ bound. -/
private lemma forall_abs_theta_sub_lt_rpow_of_exists_eight_pi
    (h : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨X₀, hX₀_pos, hX₀⟩ := h
  intro ε hε
  set X₁ : ℝ := max X₀ 1
  set C : ℝ := max (1 / (2 * Real.pi * ε ^ 2)) (Chebyshev.theta X₁ + X₁ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hX₀ x (lt_of_le_of_lt (le_max_left _ _) hbig)
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlog_rpow : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
      calc Real.log x ≤ x ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hx_pos.le (half_pos hε)
        _ = (2 / ε) * x ^ (ε / 2) := by field_simp [hε.ne']
    have hlog_sq : (Real.log x) ^ 2 ≤ (4 / ε ^ 2) * x ^ ε := by
      have hsq : (Real.log x) ^ 2 ≤ ((2 / ε) * x ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_rpow 2
      have hrp : (x ^ (ε / 2)) ^ 2 = x ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
      calc (Real.log x) ^ 2 ≤ (2 / ε) ^ 2 * (x ^ (ε / 2)) ^ 2 := by linarith
        _ = (4 / ε ^ 2) * x ^ ε := by rw [hrp]; ring
    have hsqrt_rpow : Real.sqrt x * x ^ ε = x ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    calc |Chebyshev.theta x - x|
        < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := hmain
      _ ≤ Real.sqrt x * ((4 / ε ^ 2) * x ^ ε) / (8 * Real.pi) := by gcongr
      _ = (1 / (2 * Real.pi * ε ^ 2)) * (Real.sqrt x * x ^ ε) := by
          field_simp [Real.pi_pos.ne', hε.ne']; ring
      _ = (1 / (2 * Real.pi * ε ^ 2)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [hsqrt_rpow]
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hth_nn : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
    have hth_le : Chebyshev.theta x ≤ Chebyshev.theta X₁ := Chebyshev.theta_mono hsmall
    have habs_le : |Chebyshev.theta x - x| ≤ Chebyshev.theta X₁ + X₁ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow hx1.le (by positivity)
    calc |Chebyshev.theta x - x|
        ≤ Chebyshev.theta X₁ + X₁ := habs_le
      _ < Chebyshev.theta X₁ + X₁ + 1 := by linarith
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Under `RiemannHypothesis`, for every $\varepsilon > 0$ there exists $C > 0$ such that
$|\theta(x) - x| < C x^{1/2 + \varepsilon}$ for all real $x > 1$. -/
theorem exists_abs_theta_sub_lt_rpow_of_rh (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  forall_abs_theta_sub_lt_rpow_of_exists_eight_pi
    (exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh h) ε hε

/-! ### 3. Analytic Continuation Proof that the Power Bound Implies `RiemannHypothesis` -/

/-- If `¬ RiemannHypothesis`, there exists a zero $\rho_0$ of $\zeta(s)$ in the upper-right half of
the open critical strip: $1/2 < \mathrm{Re}(\rho_0) < 1$ and $\mathrm{Im}(\rho_0) > 0$. -/
private lemma exists_zero_upper_right_strip_of_not_rh (hnot : ¬ RiemannHypothesis) :
    ∃ ρ₀ : ℂ, 1 / 2 < ρ₀.re ∧ ρ₀.re < 1 ∧ 0 < ρ₀.im ∧ riemannZeta ρ₀ = 0 := by
  rw [riemannHypothesis_iff_strip] at hnot
  push Not at hnot
  obtain ⟨s₁, hs₁_pos, hs₁_lt1, hs₁_zero, hs₁_ne⟩ := hnot
  obtain ⟨s₂, hs₂_gt, hs₂_lt1, hs₂_zero⟩ :
      ∃ s₂ : ℂ, 1 / 2 < s₂.re ∧ s₂.re < 1 ∧ riemannZeta s₂ = 0 := by
    rcases lt_or_gt_of_ne hs₁_ne with hlt | hgt
    · refine ⟨1 - s₁, by simp; linarith, by simp; linarith, ?_⟩
      exact (riemannZeta_one_sub_eq_zero_iff hs₁_pos hs₁_lt1).mpr hs₁_zero
    · exact ⟨s₁, hgt, hs₁_lt1, hs₁_zero⟩
  have hs₂_im_ne : s₂.im ≠ 0 := fun him0 ↦ by
    have hreal : s₂ = (s₂.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hreal] at hs₂_zero
    exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) hs₂_lt1 hs₂_zero
  rcases lt_or_gt_of_ne hs₂_im_ne with him_neg | him_pos
  · refine ⟨starRingEnd ℂ s₂, by simpa using hs₂_gt, by simpa using hs₂_lt1,
      by simp; linarith, ?_⟩
    have hs₂_pos : 0 < s₂.re := by linarith
    have h1 := (riemannZeta_one_sub_conj_eq_zero_iff hs₂_pos hs₂_lt1).mpr hs₂_zero
    exact (riemannZeta_one_sub_eq_zero_iff (by simpa using hs₂_pos)
      (by simpa using hs₂_lt1)).mp h1
  · exact ⟨s₂, hs₂_gt, hs₂_lt1, him_pos, hs₂_zero⟩

/-- Transferring $|\theta(t) - t| < C t^{(1/2 + \sigma_0)/2}$ on $(1, \infty)$ to a uniform bound
$|\psi(t) - t| \le M t^{\sigma_0}$ on $[1, \infty)$ for $\sigma_0 > 1/2$. -/
private lemma exists_abs_psi_sub_le_rpow_of_theta {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → |Chebyshev.psi t - t| ≤ M * t ^ σ₀ := by
  set δ : ℝ := (σ₀ - 1 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := hth δ hδ_pos
  set M : ℝ := max (C + 2 / δ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_gt1
  · rw [Chebyshev.psi_one, zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one]
    exact le_max_right _ _
  · have ht_pos : 0 < t := by linarith
    have htri : |Chebyshev.psi t - t| ≤
        |Chebyshev.theta t - t| + |Chebyshev.psi t - Chebyshev.theta t| := by
      rw [show Chebyshev.psi t - t =
        (Chebyshev.theta t - t) + (Chebyshev.psi t - Chebyshev.theta t) by ring]
      exact abs_add_le _ _
    have hrpow_le : t ^ ((1 / 2 : ℝ) + δ) ≤ t ^ σ₀ :=
      Real.rpow_le_rpow_of_exponent_le ht (by dsimp only [δ]; linarith)
    have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
      calc Real.log t ≤ t ^ δ / δ := Real.log_le_rpow_div ht_pos.le hδ_pos
        _ = (1 / δ) * t ^ δ := by ring
    have hsqrt_log : 2 * Real.sqrt t * Real.log t ≤ (2 / δ) * t ^ σ₀ := by
      calc 2 * Real.sqrt t * Real.log t
          ≤ 2 * Real.sqrt t * ((1 / δ) * t ^ δ) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (2 / δ) * (t ^ (1 / 2 : ℝ) * t ^ δ) := by rw [Real.sqrt_eq_rpow]; ring
        _ = (2 / δ) * t ^ ((1 / 2 : ℝ) + δ) := by rw [← Real.rpow_add ht_pos]
        _ ≤ (2 / δ) * t ^ σ₀ := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    calc |Chebyshev.psi t - t|
        ≤ C * t ^ ((1 / 2 : ℝ) + δ) + 2 * Real.sqrt t * Real.log t :=
          htri.trans (add_le_add (hC t ht_gt1).le (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log ht))
      _ ≤ C * t ^ σ₀ + (2 / δ) * t ^ σ₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le) hsqrt_log
      _ = (C + 2 / δ) * t ^ σ₀ := by ring
      _ ≤ M * t ^ σ₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Integrability and holomorphicity of the Mellin-type error integral
$G(s) = \int_1^\infty (\psi(t) - t) t^{-s - 1}\,dt$ on the half-plane
$\{s : \sigma_0 < \mathrm{Re}(s)\}$ when $|\psi(t) - t| \le M t^{\sigma_0}$ on $[1, \infty)$. -/
private lemma integrableOn_and_differentiableOn_psi_mellin {σ₀ M : ℝ}
    (hpsi : ∀ t : ℝ, 1 ≤ t → |Chebyshev.psi t - t| ≤ M * t ^ σ₀) (hM : 0 < M) :
    (∀ s : ℂ, σ₀ < s.re →
      IntegrableOn (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) volume) ∧
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ),
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      {s : ℂ | σ₀ < s.re} := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  set F : ℂ → ℝ → ℂ := fun s t ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
  have hmeas_psi : AEStronglyMeasurable (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp
      (Chebyshev.psi_mono.measurable.sub measurable_id)).aestronglyMeasurable
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
        (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact hmeas_psi.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  have hF_int : ∀ s : ℂ, σ₀ < s.re → Integrable (F s) μ := fun s hs ↦ by
    have hdom : Integrable (fun t : ℝ ↦ M * t ^ (σ₀ - s.re - 1)) μ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M
    refine hdom.mono' (hF_meas s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, show (-s - 1).re = -s.re - 1 by simp]
    calc |Chebyshev.psi t - t| * t ^ (-s.re - 1)
        ≤ (M * t ^ σ₀) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hpsi t ht.le) (by positivity)
      _ = M * t ^ (σ₀ - s.re - 1) := by rw [mul_assoc, ← Real.rpow_add ht_pos]; ring_nf
  refine ⟨hF_int, fun s₀ hs₀ ↦ ?_⟩
  have hs₀_re : σ₀ < s₀.re := hs₀
  set δ : ℝ := (s₀.re - σ₀) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set V : Set ℂ := {s : ℂ | σ₀ + 2 * δ < s.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_V : s₀ ∈ V := by change σ₀ + 2 * δ < s₀.re; dsimp only [δ]; linarith
  set F' : ℂ → ℝ → ℂ := fun s t ↦
    ((Chebyshev.psi t - t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ -(Real.log t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) (Set.Ioi (1 : ℝ)) := fun t ht ↦ by
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log ht0)).neg.mul
        (Complex.continuousAt_ofReal_cpow_const t (-s₀ - 1) (Or.inr ht0))).continuousWithinAt
    exact hmeas_psi.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := fun t : ℝ ↦ (M / δ) * t ^ (-1 - δ))
    (hV_open.mem_nhds hs₀_V) (Filter.Eventually.of_forall hF_meas) (hF_int s₀ hs₀_re) hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hs_re : σ₀ + 2 * δ < s.re := hs
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
        show (-s - 1).re = -s.re - 1 by simp]
      have hb1 : |Chebyshev.psi t - t| ≤ M * t ^ σ₀ := hpsi t ht.le
      have hb2 : Real.log t ≤ t ^ δ / δ := Real.log_le_rpow_div ht_pos.le hδ_pos
      have hb3 : t ^ (-s.re - 1) ≤ t ^ (-(σ₀ + 2 * δ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      calc |Chebyshev.psi t - t| * (Real.log t * t ^ (-s.re - 1))
          ≤ (M * t ^ σ₀) * ((t ^ δ / δ) * t ^ (-(σ₀ + 2 * δ) - 1)) :=
            mul_le_mul hb1 (mul_le_mul hb2 hb3 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (M / δ) * (t ^ σ₀ * t ^ δ * t ^ (-(σ₀ + 2 * δ) - 1)) := by ring
        _ = (M / δ) * t ^ (-1 - δ) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring)
    ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (M / δ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hcpow_eq : ∀ z : ℂ, (t : ℂ) ^ (-z - 1) =
          Complex.exp ((Real.log t : ℂ) * (-z - 1)) := fun z ↦ by
        rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht_pos.le]
      have hd1 : HasDerivAt (fun z : ℂ ↦ (Real.log t : ℂ) * (-z - 1))
          (-(Real.log t : ℂ)) s :=
        (((hasDerivAt_id s).neg.sub_const (1 : ℂ)).const_mul (Real.log t : ℂ)).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-z - 1))
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)) s := by
        have hc : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-z - 1))
            ((t : ℂ) ^ (-s - 1) * -(Real.log t : ℂ)) s := by
          simpa only [← hcpow_eq] using hd1.cexp
        exact hc.congr_deriv (by ring)
      exact hd2.const_mul ((Chebyshev.psi t - t : ℝ) : ℂ))
  exact hderiv.2.differentiableAt.differentiableWithinAt

/-- Abel-summation identity on $\{s : 1 < \mathrm{Re}(s)\}$:
$\zeta'(s) + \zeta(s) (s / (s - 1) + s G(s)) = 0$. -/
private lemma deriv_riemannZeta_add_mul_eq_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re)
    (hint : IntegrableOn (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) volume) :
    deriv riemannZeta s + riemannZeta s *
      (s / (s - 1) + s * ∫ t in Set.Ioi (1 : ℝ),
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) = 0 := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards with n
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, Λ k = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
        ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), ArithmeticFunction.map_zero, zero_add,
        show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg),
      Real.norm_of_nonneg (by positivity), Real.rpow_one, hsum_eq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL_int := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hs hO
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_congr : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
      ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) = (Chebyshev.psi t : ℂ) := by
      rw [Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊t⌋₊),
        ArithmeticFunction.map_zero, zero_add, show (1 : ℕ) = 0 + 1 from rfl,
        Finset.Icc_add_one_left_eq_Ioc, Complex.ofReal_sum]
    rw [hsum, show -(s + 1) = -s - 1 by ring]
  rw [hpsi_congr] at hL_int
  have hcpow_congr : EqOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-s - 1))
      (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := fun t ht ↦ by
    dsimp only
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    nth_rw 1 [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) zero_lt_one).congr_fun
      hcpow_congr.symm measurableSet_Ioi
  have hval_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcpow_congr,
      integral_Ioi_cpow_of_lt (a := -s) (by simp; linarith) zero_lt_one]
    have hs1 : s - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hns1 : -s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp [hs1, hns1]; ring
  have hsplit_int : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) +
        1 / (s - 1) := by
    rw [← hval_t, ← MeasureTheory.integral_add hint hint_t]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast; ring
  rw [hsplit_int] at hL_int
  have hvon := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [hL_int] at hvon
  have hmul := congrArg (fun z : ℂ ↦ riemannZeta s * z) hvon
  rw [mul_div_cancel₀ _ hζ_ne] at hmul
  linear_combination hmul

/-- The $\varepsilon$-power bound on $|\theta(x) - x|$ implies `RiemannHypothesis`. -/
private lemma riemannHypothesis_of_forall_abs_theta_sub_lt_rpow
    (hth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε)) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨ρ₀, hρ₀_half, hρ₀_lt1, hρ₀_im, hρ₀_zero⟩ :=
    exists_zero_upper_right_strip_of_not_rh hnot
  set σ₀ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₀_half : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lt_ρ : σ₀ < ρ₀.re := by dsimp only [σ₀]; linarith
  obtain ⟨M, hM_pos, hpsi⟩ := exists_abs_psi_sub_le_rpow_of_theta hσ₀_half hth
  obtain ⟨hG_int, hG_diff⟩ := integrableOn_and_differentiableOn_psi_mellin hpsi hM_pos
  set G : ℂ → ℂ := fun s ↦
    ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
  set H : ℂ → ℂ := fun s ↦ s / (s - 1) + s * G s
  set Q : Set ℂ := {s : ℂ | σ₀ < s.re ∧ 0 < s.im}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hQ_conv : Convex ℝ Q :=
    (convex_halfSpace_gt (.mk Complex.add_re Complex.smul_re) σ₀).inter
      (convex_halfSpace_gt (.mk Complex.add_im Complex.smul_im) 0)
  have hQ_pre : IsPreconnected Q := hQ_conv.isPreconnected
  have hQ_ne1 : ∀ s ∈ Q, s ≠ 1 := fun s hs h1 ↦ by
    have := hs.2; rw [h1, Complex.one_im] at this; exact lt_irrefl 0 this
  have hζ_anal : AnalyticOnNhd ℂ riemannZeta Q :=
    (show DifferentiableOn ℂ riemannZeta Q from
      fun s hs ↦ (differentiableAt_riemannZeta (hQ_ne1 s hs)).differentiableWithinAt).analyticOnNhd
      hQ_open
  have hH_anal : AnalyticOnNhd ℂ H Q := by
    refine DifferentiableOn.analyticOnNhd ?_ hQ_open
    refine DifferentiableOn.add ?_ (differentiableOn_id.mul (hG_diff.mono fun s hs ↦ hs.1))
    exact differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1))
      fun s hs ↦ sub_ne_zero.mpr (hQ_ne1 s hs)
  set Φ : ℂ → ℂ := fun s ↦ deriv riemannZeta s + riemannZeta s * H s
  have hΦ_anal : AnalyticOnNhd ℂ Φ Q := fun s hs ↦
    (hζ_anal s hs).deriv.add ((hζ_anal s hs).mul (hH_anal s hs))
  set z₀ : ℂ := 2 + Complex.I
  have hz₀_Q : z₀ ∈ Q := ⟨by simp [z₀]; linarith, by simp [z₀]⟩
  have hΦ_ev : Φ =ᶠ[𝓝 z₀] 0 := by
    set U : Set ℂ := Q ∩ {s : ℂ | 1 < s.re}
    have hU_open : IsOpen U := hQ_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hz₀_U : z₀ ∈ U := ⟨hz₀_Q, by simp [z₀]⟩
    filter_upwards [hU_open.mem_nhds hz₀_U] with s hs
    exact deriv_riemannZeta_add_mul_eq_zero_of_one_lt_re hs.2 (hG_int s hs.1.1)
  have hΦ_zero : EqOn Φ 0 Q :=
    hΦ_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hQ_pre hz₀_Q hΦ_ev
  have hρ₀_Q : ρ₀ ∈ Q := ⟨hσ₀_lt_ρ, hρ₀_im⟩
  have hζ_ρ₀ : AnalyticAt ℂ riemannZeta ρ₀ := hζ_anal ρ₀ hρ₀_Q
  have hH_ρ₀ : AnalyticAt ℂ H ρ₀ := hH_anal ρ₀ hρ₀_Q
  have hderiv_ev : deriv riemannZeta =ᶠ[𝓝 ρ₀] (-H) • riemannZeta := by
    filter_upwards [hQ_open.mem_nhds hρ₀_Q] with s hs
    have h0 : deriv riemannZeta s + riemannZeta s * H s = 0 := hΦ_zero hs
    change deriv riemannZeta s = -H s * riemannZeta s
    linear_combination h0
  have hord_deriv := hζ_ρ₀.analyticOrderAt_deriv_add_one
  simp only [hρ₀_zero, sub_zero] at hord_deriv
  have hord_smul : analyticOrderAt (deriv riemannZeta) ρ₀ =
      analyticOrderAt (-H) ρ₀ + analyticOrderAt riemannZeta ρ₀ := by
    rw [analyticOrderAt_congr hderiv_ev]
    exact analyticOrderAt_smul hH_ρ₀.neg hζ_ρ₀
  have hord_top : analyticOrderAt riemannZeta ρ₀ = ⊤ := by
    rw [hord_smul] at hord_deriv
    generalize analyticOrderAt riemannZeta ρ₀ = r at hord_deriv
    generalize analyticOrderAt (-H) ρ₀ = m at hord_deriv
    cases r with
    | top => rfl
    | coe n =>
      cases m with
      | top => simp at hord_deriv
      | coe k => norm_cast at hord_deriv; omega
  have hζ_ev : riemannZeta =ᶠ[𝓝 ρ₀] 0 := analyticOrderAt_eq_top.mp hord_top
  have hζ_zero_Q : EqOn riemannZeta 0 Q :=
    hζ_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hQ_pre hρ₀_Q hζ_ev
  exact riemannZeta_ne_zero_of_one_le_re (by simp [z₀]) (hζ_zero_Q hz₀_Q)

/-- **Schoenfeld's first Chebyshev characterization of the Riemann Hypothesis**:
`RiemannHypothesis` holds if and only if for every $\varepsilon > 0$ there exists $C > 0$ such that
$|\theta(x) - x| < C x^{1/2 + \varepsilon}$ for all real $x > 1$. -/
theorem riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
        |Chebyshev.theta x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  ⟨fun h ε hε ↦ exists_abs_theta_sub_lt_rpow_of_rh h (ε := ε) hε,
    riemannHypothesis_of_forall_abs_theta_sub_lt_rpow⟩

/-- **Schoenfeld's second Chebyshev characterization of the Riemann Hypothesis**:
`RiemannHypothesis` holds if and only if there exists $X_0 > 0$ such that
$|\theta(x) - x| < \sqrt{x} (\log x)^2 / (8\pi)$ for all real $x > X_0$. -/
theorem riemannHypothesis_iff_exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  ⟨exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh, fun h ↦
    riemannHypothesis_of_forall_abs_theta_sub_lt_rpow
      (forall_abs_theta_sub_lt_rpow_of_exists_eight_pi h)⟩

end PaperLib.Chebyshev

end
