module

public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import PaperLib.NumberTheory.SmoothNumbers.Rankin

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Smooth Counting Asymptotic via Logarithmic Prime-Power Identities

This module establishes Tenenbaum's unconditional uniform Dickman--de Bruijn smooth counting
estimate $|\mathcal{S}(x, y)| = x\,\rho(\log x / \log y) + O(x / \log y)$ for all real numbers
$x \ge y \ge 2$, following:
* exact evaluation of `Nat.smoothUpToReal x y` when $x \le y$ (`Nat.smoothUpToReal_eq_Icc_of_le`,
  `Nat.card_smoothUpToReal_of_le`, `Nat.abs_card_smoothUpToReal_sub_mul_dickmanRho_le_one_of_le`),
  together with the benchmark evaluation `(Nat.smoothUpToReal 10 3).card = 7`;
* the $p$-adic valuation sum identity `Nat.sum_smoothUpToReal_factorization_eq` and Chebyshev's
  logarithmic prime-power identity `Nat.sum_smoothUpToReal_log_eq` on `Nat.smoothUpToReal x y`;
* Tenenbaum's uniform smooth counting theorem
  `Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log`, proved unconditionally under
  standard Lean axioms by combining the compact-$u$ estimate on $[1, 2]$ with discrete Abel
  summation, Mertens' first inequality `ArithmeticFunction.mertensFirstSum_le_log`, the classical
  Prime Number Theorem error bound for `Chebyshev.theta`, and strong induction on
  $\lfloor x \rfloor_+$.

## Main declarations

- `Nat.smoothUpToReal_eq_Icc_of_le`, `Nat.card_smoothUpToReal_of_le`,
  `Nat.abs_card_smoothUpToReal_sub_mul_dickmanRho_le_one_of_le`,
  `Nat.card_smoothUpToReal_ten_three`: trivial-smoothness regime $x \le y$ and concrete benchmark
- `Nat.sum_smoothUpToReal_factorization_eq`, `Nat.sum_smoothUpToReal_log_eq`: $p$-adic valuation
  and logarithmic prime-power identities over $y$-smooth integers up to $x$
- `Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log`: Tenenbaum's unconditional
  uniform bound $\bigl||\mathcal{S}(x, y)| - x\,\rho(\log x / \log y)\bigr| \le C (x / \log y)$
  for all $x \ge y \ge 2$

## References

* Qiyu Yang, Shengbo Zhao, *An Omega result for partial sums of the Riemann zeta function*,
  arXiv:2609.18938 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory intervalIntegral
open scoped Topology

namespace Nat

/-! ### Trivial-Smoothness Regime `x ≤ y` and Concrete Benchmark -/

section TrivialRegime

/-- When $x \le y$, every positive integer at most $x$ has all prime factors at most $y$, so
`Nat.smoothUpToReal x y` equals `Finset.Icc 1 ⌊x⌋₊`. -/
theorem smoothUpToReal_eq_Icc_of_le {x y : ℝ} (hxy : x ≤ y) :
    smoothUpToReal x y = Finset.Icc 1 ⌊x⌋₊ := by
  rw [smoothUpToReal_def, Finset.filter_eq_self]
  intro d hd p hp
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hdx⟩
  have hx0 : 0 ≤ x := by
    by_contra! hlt
    rw [Nat.floor_of_nonpos hlt.le] at hdx
    omega
  have hpd : p ≤ d := Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)
  have hdx_real : (d : ℝ) ≤ x := (Nat.cast_le.mpr hdx).trans (Nat.floor_le hx0)
  exact ((Nat.cast_le.mpr hpd).trans hdx_real).trans hxy

/-- When $x \le y$, the count of $y$-smooth positive integers up to $x$ is
$\lfloor x \rfloor_+$. -/
theorem card_smoothUpToReal_of_le {x y : ℝ} (hxy : x ≤ y) :
    (smoothUpToReal x y).card = ⌊x⌋₊ := by
  rw [smoothUpToReal_eq_Icc_of_le hxy, Nat.card_Icc]; omega

/-- For $0 < x \le y$ and $1 < y$, $\rho(\log x / \log y) = 1$ and
$\bigl||\mathcal{S}(x, y)| - x\,\rho(\log x / \log y)\bigr| \le 1$. -/
theorem abs_card_smoothUpToReal_sub_mul_dickmanRho_le_one_of_le {x y : ℝ}
    (hx : 0 < x) (hy : 1 < y) (hxy : x ≤ y) :
    |((smoothUpToReal x y).card : ℝ) - x * dickmanRho (Real.log x / Real.log y)| ≤ 1 := by
  rw [card_smoothUpToReal_of_le hxy,
    dickmanRho_of_le_one ((div_le_one (Real.log_pos hy)).mpr (Real.log_le_log hx hxy)), mul_one]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx.le]⟩

/-- Concrete benchmark evaluation: the $3$-smooth positive integers up to $10$ are
$\{1, 2, 3, 4, 6, 8, 9\}$, so `(Nat.smoothUpToReal 10 3).card = 7`. -/
theorem card_smoothUpToReal_ten_three : (smoothUpToReal 10 3).card = 7 := by
  have heq : smoothUpToReal 10 3 =
      (Finset.Icc 1 10).filter (fun d ↦ ∀ p ∈ Finset.Icc 1 10, p.Prime → p ∣ d → p ≤ 3) := by
    ext d
    simp only [mem_smoothUpToReal_iff_prime_dvd, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hd1, hd10, hp⟩ ↦ ⟨⟨hd1, by exact_mod_cast hd10⟩, fun p _ hpr hpd ↦ ?_⟩,
      fun ⟨⟨hd1, hd10⟩, hp⟩ ↦ ⟨hd1, by exact_mod_cast hd10, fun p hpr hpd ↦ ?_⟩⟩
    · exact_mod_cast hp p hpr hpd
    · exact_mod_cast hp p ⟨hpr.one_le, (Nat.le_of_dvd hd1 hpd).trans hd10⟩ hpr hpd
  rw [heq]
  decide

end TrivialRegime

/-! ### Valuation and Logarithmic Prime-Power Identities for Smooth Integers -/

section LogarithmicIdentity

private lemma card_filter_prime_pow_dvd_smoothUpToReal {x y : ℝ} (hy : 1 ≤ y) {p : ℕ}
    (hp : p ∈ Nat.primesLE ⌊y⌋₊) (k : ℕ) :
    ((smoothUpToReal x y).filter (fun n ↦ p ^ k ∣ n)).card =
      (smoothUpToReal (x / (p : ℝ) ^ k) y).card := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hpy : (p : ℝ) ≤ y :=
    (Nat.le_floor_iff (zero_le_one.trans hy)).mp (Nat.le_of_mem_primesLE hp)
  have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
  have hpk_rpos : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk_pos
  symm
  refine Finset.card_bij (fun m _ ↦ p ^ k * m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ hmul ↦ ?_)
    (fun n hn ↦ ?_)
  · rw [Finset.mem_filter, mem_smoothUpToReal_iff_prime_dvd]
    rw [mem_smoothUpToReal_iff_prime_dvd] at hm
    rcases hm with ⟨hm1, hmx, hmq⟩
    refine ⟨⟨Nat.mul_pos hpk_pos hm1, ?_, fun q hq hqdvd ↦ ?_⟩, dvd_mul_right _ _⟩
    · rw [Nat.cast_mul, Nat.cast_pow]
      exact (le_div_iff₀' hpk_rpos).mp hmx
    · rcases hq.dvd_mul.mp hqdvd with hqpk | hqm
      · have hqp : q = p :=
          (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hqpk)
        exact hqp ▸ hpy
      · exact hmq q hq hqm
  · exact Nat.mul_left_cancel hpk_pos hmul
  · rcases Finset.mem_filter.mp hn with ⟨hn_sm, m, rfl⟩
    rw [mem_smoothUpToReal_iff_prime_dvd] at hn_sm
    rcases hn_sm with ⟨hn1, hnx, hnq⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hn1
      · omega
    refine ⟨m, mem_smoothUpToReal_iff_prime_dvd.mpr ⟨hm1, ?_, fun q hq hqm ↦ ?_⟩, rfl⟩
    · rw [le_div_iff₀' hpk_rpos]
      simpa [Nat.cast_mul, Nat.cast_pow] using hnx
    · exact hnq q hq (dvd_mul_of_dvd_right hqm (p ^ k))

/-- Sum of $p$-adic valuations over $y$-smooth integers up to $x$: for $x \ge 1$, $y \ge 1$, and
every prime $p \le \lfloor y \rfloor_+$,
$$\sum_{n \in \mathcal{S}(x, y)} v_p(n)
  = \sum_{k = 1}^{\lfloor \log_2 \lfloor x \rfloor_+ \rfloor + 1} |\mathcal{S}(x / p^k, y)|.$$ -/
theorem sum_smoothUpToReal_factorization_eq {x y : ℝ} (hy : 1 ≤ y) (hx : 1 ≤ x) {p : ℕ}
    (hp : p ∈ Nat.primesLE ⌊y⌋₊) :
    ∑ n ∈ smoothUpToReal x y, n.factorization p =
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊ + 1), (smoothUpToReal (x / (p : ℝ) ^ k) y).card := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set K : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hval : ∀ n ∈ smoothUpToReal x y,
      n.factorization p = ∑ k ∈ Finset.Icc 1 K, if p ^ k ∣ n then 1 else 0 := by
    intro n hn
    rcases mem_smoothUpToReal_iff_prime_dvd.mp hn with ⟨hn1, hnx_r, _⟩
    have hnx : n ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hnx_r
    have hn0 : n ≠ 0 := by omega
    have he_le : n.factorization p ≤ K := by
      have h2pow : 2 ^ (n.factorization p) ≤ ⌊x⌋₊ :=
        ((Nat.pow_le_pow_left hp_prime.two_le _).trans
          (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))).trans hnx
      exact (Nat.le_log_of_pow_le one_lt_two h2pow).trans (Nat.le_succ _)
    have hcongr : (∑ k ∈ Finset.Icc 1 K, if p ^ k ∣ n then 1 else 0) =
        ∑ k ∈ Finset.Icc 1 K, if k ≤ n.factorization p then 1 else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [hp_prime.pow_dvd_iff_le_factorization hn0]
    rw [hcongr, ← Finset.card_filter]
    have hfilt : (Finset.Icc 1 K).filter (fun k ↦ k ≤ n.factorization p) =
        Finset.Icc 1 (n.factorization p) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl hval, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.card_filter, card_filter_prime_pow_dvd_smoothUpToReal hy hp k]

/-- **Chebyshev's logarithmic prime-power identity for smooth integers**: for all $x \ge 1$ and
$y \ge 1$,
$$\sum_{n \in \mathcal{S}(x, y)} \log n
  = \sum_{p \in \mathrm{primesLE}\,\lfloor y \rfloor_+} (\log p)
      \sum_{k = 1}^{\lfloor \log_2 \lfloor x \rfloor_+ \rfloor + 1}
        |\mathcal{S}(x / p^k, y)|.$$ -/
theorem sum_smoothUpToReal_log_eq {x y : ℝ} (hy : 1 ≤ y) (hx : 1 ≤ x) :
    ∑ n ∈ smoothUpToReal x y, Real.log (n : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) *
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊ + 1),
          ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ) := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hlog_n : ∀ n ∈ smoothUpToReal x y,
      Real.log (n : ℝ) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * (n.factorization p : ℝ) := by
    intro n hn
    rcases mem_smoothUpToReal.mp hn with ⟨⟨hn1, _⟩, hpf⟩
    have hn0 : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff hy0).mpr (hpf p hp), Nat.prime_of_mem_primeFactors hp⟩
    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hnat : (∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) = n := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0
      conv_lhs => rw [← hnat]
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hprod, Real.log_prod fun p hp ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    have hsum_pf : (∑ p ∈ n.primeFactors, Real.log ((p : ℝ) ^ (n.factorization p))) =
        ∑ p ∈ n.primeFactors, Real.log (p : ℝ) * (n.factorization p : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Real.log_pow, mul_comm]
    rw [hsum_pf]
    refine Finset.sum_subset hsub fun p _ hpnot ↦ ?_
    have hfz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
    simp [hfz]
  rw [Finset.sum_congr rfl hlog_n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact_mod_cast sum_smoothUpToReal_factorization_eq hy hx hp

end LogarithmicIdentity

/-! ### Analytic Error Bounds and Tenenbaum's Uniform Smooth Counting Theorem -/

section UniformAsymptotic

private lemma sum_Icc_log_sub_log_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (Real.log (M : ℝ) - Real.log (n : ℝ)) ≤ (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hins, Finset.sum_insert hnotmem, sub_self, zero_add]
      have hsplit : (∑ n ∈ Finset.Icc 1 k, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) =
          ∑ n ∈ Finset.Icc 1 k,
            ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) +
              (Real.log (k : ℝ) - Real.log (n : ℝ))) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, nsmul_eq_mul]
      have hstep : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have hlog := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (_root_.div_pos hk1_pos hk_pos)) hk_pos.le
        have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith
      push_cast at hstep ⊢
      linarith

private lemma abs_card_mul_log_sub_sum_log_le {x y : ℝ} (hx : 1 ≤ x) :
    |((smoothUpToReal x y).card : ℝ) * Real.log x -
        ∑ n ∈ smoothUpToReal x y, Real.log (n : ℝ)| ≤ x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hrew : ((smoothUpToReal x y).card : ℝ) * Real.log x -
      ∑ n ∈ smoothUpToReal x y, Real.log (n : ℝ) =
      ∑ n ∈ smoothUpToReal x y, (Real.log x - Real.log (n : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hrew]
  have hterm_nn : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ Real.log x - Real.log (n : ℝ) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnx_r : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx0)
    exact sub_nonneg.mpr (Real.log_le_log hn_pos hnx_r)
  have hsub : smoothUpToReal x y ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    rw [smoothUpToReal_def]
    exact Finset.filter_subset _ _
  have hnn : 0 ≤ ∑ n ∈ smoothUpToReal x y, (Real.log x - Real.log (n : ℝ)) :=
    Finset.sum_nonneg fun n hn ↦ hterm_nn n (hsub hn)
  rw [abs_of_nonneg hnn]
  calc
    ∑ n ∈ smoothUpToReal x y, (Real.log x - Real.log (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log x - Real.log (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ hterm_nn n hn
    _ = (⌊x⌋₊ : ℝ) * (Real.log x - Real.log (⌊x⌋₊ : ℝ)) +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log (⌊x⌋₊ : ℝ) - Real.log (n : ℝ)) := by
        have hsp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log x - Real.log (n : ℝ))) =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ((Real.log x - Real.log (⌊x⌋₊ : ℝ)) +
                (Real.log (⌊x⌋₊ : ℝ) - Real.log (n : ℝ))) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ by omega, nsmul_eq_mul]
    _ ≤ (x - (⌊x⌋₊ : ℝ)) + (⌊x⌋₊ : ℝ) := by
        have hM1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
        have hM_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr hM1
        have h1 : (⌊x⌋₊ : ℝ) * (Real.log x - Real.log (⌊x⌋₊ : ℝ)) ≤ x - (⌊x⌋₊ : ℝ) := by
          rw [← Real.log_div hx_pos.ne' hM_pos.ne']
          have hlog := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (_root_.div_pos hx_pos hM_pos)) hM_pos.le
          have hrhs : (⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ) - 1) = x - (⌊x⌋₊ : ℝ) := by
            field_simp [hM_pos.ne']
          linarith
        linarith [sum_Icc_log_sub_log_le ⌊x⌋₊]
    _ = x := by ring

private lemma sum_Icc_two_inv_pow_le {p : ℝ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, ((p ^ k)⁻¹ : ℝ) ≤ 1 / (p * (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  rcases K with _ | _ | r
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 2), Finset.sum_empty]; positivity
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.sum_empty]; positivity
  · have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 (m + 2), ((p ^ k)⁻¹ : ℝ) =
        1 / (p * (p - 1)) - 1 / ((p - 1) * p ^ (m + 2)) := by
      intro m; induction m with
      | zero =>
        rw [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]
        field_simp [hp0.ne', hp1.ne']; ring
      | succ m ihm =>
        have hins : Finset.Icc 2 (m + 3) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ihm, pow_succ p (m + 2)]
        have hpm : p ^ (m + 2) ≠ 0 := pow_ne_zero _ hp0.ne'
        field_simp [hp0.ne', hp1.ne', hpm]; ring
    rw [htel r]
    linarith [show 0 ≤ 1 / ((p - 1) * p ^ (r + 2)) by positivity]

private lemma sum_primesLE_prime_power_tail_le {x y : ℝ} (hx : 0 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) *
        ∑ k ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊ + 1),
          ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ)| ≤ x := by
  set K : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hnn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) *
      ∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ) :=
    Finset.sum_nonneg fun p hp ↦ mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  rw [abs_of_nonneg hnn]
  have hcard_le : ∀ z : ℝ, 0 ≤ z → ((smoothUpToReal z y).card : ℝ) ≤ z := fun z hz ↦ by
    calc
      ((smoothUpToReal z y).card : ℝ) ≤ ((Finset.Icc 1 ⌊z⌋₊).card : ℝ) := by
        rw [smoothUpToReal_def]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (⌊z⌋₊ : ℝ) := by simp
      _ ≤ z := Nat.floor_le hz
  have hp_bound : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      Real.log (p : ℝ) *
          (∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ)) ≤
        x * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hinner : (∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ)) ≤
        x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      calc
        (∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ))
          ≤ ∑ k ∈ Finset.Icc 2 K, x * ((p : ℝ) ^ k)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [← div_eq_mul_inv]
              exact hcard_le _ (div_nonneg hx (by positivity))
        _ = x * ∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_two_inv_pow_le hp2 K) hx
    calc
      Real.log (p : ℝ) *
          (∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ))
        ≤ Real.log (p : ℝ) * (x * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left hinner hlogp_nn
      _ = x * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
  let g : ℕ → ℝ :=
    fun p ↦ if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp [g]
    split_ifs with hpr
    · have hp2 : (2 : ℝ) ≤ n := by exact_mod_cast hpr.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    · exact le_rfl
  have hg_summable : Summable g := by
    have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
    refine (hinj.summable_iff fun n hn ↦ ?_).mp ?_
    · exact ite_eq_right_iff.mpr fun hpr ↦ False.elim (hn ⟨⟨n, hpr⟩, rfl⟩)
    · exact ArithmeticFunction.summable_primePowerLogDefect.congr fun p ↦
        (ite_eq_left p.property).symm
  have hsum_le_one :
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
    have hcongr : (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p :=
      Finset.sum_congr rfl fun p hp ↦ by simp [g, Nat.prime_of_mem_primesLE hp]
    rw [hcongr]
    calc
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p ≤ ∑' p : ℕ, g p :=
        hg_summable.sum_le_tsum (Nat.primesLE ⌊y⌋₊) fun n _ ↦ hg_nn n
      _ = ArithmeticFunction.primePowerLogDefect :=
          ArithmeticFunction.primePowerLogDefect_eq_tsum_nat.symm
      _ ≤ 1 := ArithmeticFunction.primePowerLogDefect_lt.le.trans (by norm_num)
  calc
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) *
        ∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ))
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, x * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.sum_le_sum hp_bound
    _ = x * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hsum_le_one hx
    _ = x := mul_one x

private noncomputable def dickmanTestFn (u y t : ℝ) : ℝ :=
  dickmanRho (u - Real.log t / Real.log y) / t

private noncomputable def dickmanTestDeriv (u y t : ℝ) : ℝ :=
  (-dickmanRho (u - Real.log t / Real.log y) +
      dickmanRho (u - Real.log t / Real.log y - 1) /
        ((u - Real.log t / Real.log y) * Real.log y)) /
    t ^ 2

private lemma hasDerivAt_dickmanTestFn {u y t : ℝ} (hy : 2 ≤ y) (hu : 2 < u)
    (ht : t ∈ Set.Icc 1 y) :
    HasDerivAt (dickmanTestFn u y) (dickmanTestDeriv u y t) t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hrat_le : Real.log t / Real.log y ≤ 1 :=
    (div_le_one hlogy_pos).mpr (Real.log_le_log ht_pos ht.2)
  set v : ℝ := u - Real.log t / Real.log y
  have hv_gt1 : 1 < v := by dsimp [v]; linarith
  have hv_pos : 0 < v := zero_lt_one.trans hv_gt1
  have hinner : HasDerivAt (fun s : ℝ ↦ u - Real.log s / Real.log y) (-(t⁻¹ / Real.log y)) t := by
    simpa using ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log y)).const_sub u
  have hnum := (hasDerivAt_dickmanRho hv_gt1).comp t hinner
  convert hnum.div (hasDerivAt_id' t) ht_pos.ne' using 1
  · rfl
  · dsimp [dickmanTestDeriv, v]; field_simp [ht_pos.ne', hv_pos.ne', hlogy_pos.ne']; ring

private lemma continuousOn_dickmanTestDeriv {u y : ℝ} (hy : 2 ≤ y) (hu : 2 < u) :
    ContinuousOn (dickmanTestDeriv u y) (Set.Icc 1 y) := by
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hv_cont : ContinuousOn (fun t : ℝ ↦ u - Real.log t / Real.log y) (Set.Icc 1 y) :=
    continuousOn_const.sub ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 1 y) ↦
      (zero_lt_one.trans_le ht.1).ne').div_const _)
  have hrho1 : ContinuousOn (fun t : ℝ ↦ -dickmanRho (u - Real.log t / Real.log y))
      (Set.Icc 1 y) := (continuous_dickmanRho.comp_continuousOn hv_cont).neg
  have hrho2 : ContinuousOn (fun t : ℝ ↦ dickmanRho (u - Real.log t / Real.log y - 1))
      (Set.Icc 1 y) := continuous_dickmanRho.comp_continuousOn (hv_cont.sub continuousOn_const)
  have hden1_ne : ∀ t ∈ Set.Icc 1 y, (u - Real.log t / Real.log y) * Real.log y ≠ 0 := by
    intro t ht
    have hrat : Real.log t / Real.log y ≤ 1 :=
      (div_le_one hlogy_pos).mpr (Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2)
    exact mul_ne_zero (by linarith : 0 < u - Real.log t / Real.log y).ne' hlogy_pos.ne'
  exact (hrho1.add (hrho2.div (hv_cont.mul continuousOn_const) hden1_ne)).div
    (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'

private lemma abs_dickmanTestDeriv_le {u y t : ℝ} (hy : 2 ≤ y) (hu : 2 < u)
    (ht : t ∈ Set.Icc 1 y) :
    |dickmanTestDeriv u y t| ≤ 3 / t ^ 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogy_pos : 0 < Real.log y := by linarith
  have hrat_le : Real.log t / Real.log y ≤ 1 :=
    (div_le_one hlogy_pos).mpr (Real.log_le_log ht_pos ht.2)
  set v : ℝ := u - Real.log t / Real.log y
  have hv_gt1 : 1 < v := by dsimp [v]; linarith
  have hden_gt : (1 / 2 : ℝ) ≤ v * Real.log y := by nlinarith
  have hfrac_le : dickmanRho (v - 1) / (v * Real.log y) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [dickmanRho_le_one (v - 1)]
  have hfrac_nn : 0 ≤ dickmanRho (v - 1) / (v * Real.log y) :=
    div_nonneg (dickmanRho_nonneg _) (by linarith)
  have hnum_abs : |-dickmanRho v + dickmanRho (v - 1) / (v * Real.log y)| ≤ 3 :=
    abs_le.mpr ⟨by linarith [dickmanRho_le_one v], by linarith [dickmanRho_nonneg v]⟩
  dsimp [dickmanTestDeriv]
  rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
  exact div_le_div_of_nonneg_right hnum_abs (sq_nonneg t)

private lemma integral_dickmanTestFn_eq {u y : ℝ} (hy : 2 ≤ y) (hu : 1 ≤ u) :
    ∫ t in (1 : ℝ)..y, dickmanTestFn u y t = u * dickmanRho u * Real.log y := by
  have hy1 : 1 ≤ y := one_le_two.trans hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  let R : ℝ → ℝ := fun z ↦ ∫ w in (0 : ℝ)..z, dickmanRho w
  have hR_deriv : ∀ z : ℝ, HasDerivAt R (dickmanRho z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_dickmanRho.intervalIntegrable 0 z)
      (continuous_dickmanRho.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 z))
      continuous_dickmanRho.continuousAt
  let Φ : ℝ → ℝ := fun t ↦ -Real.log y * R (u - Real.log t / Real.log y)
  have hΦ_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) y, HasDerivAt Φ (dickmanTestFn u y t) t := by
    intro t ht; rw [Set.uIcc_of_le hy1] at ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hinner : HasDerivAt (fun s : ℝ ↦ u - Real.log s / Real.log y) (-(t⁻¹ / Real.log y)) t :=
      by simpa using ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log y)).const_sub u
    refine (((hR_deriv _).comp t hinner).const_mul (-Real.log y)).congr_deriv ?_
    dsimp [dickmanTestFn]; field_simp [ht_pos.ne', hlogy_pos.ne']
  have hg_cont : ContinuousOn (dickmanTestFn u y) (Set.uIcc 1 y) := by
    rw [Set.uIcc_of_le hy1]
    refine (continuous_dickmanRho.comp_continuousOn ?_).div continuousOn_id
      fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
    exact continuousOn_const.sub ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 1 y) ↦
      (zero_lt_one.trans_le ht.1).ne').div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hg_cont.intervalIntegrable]
  have hΦy : Φ y = -Real.log y * R (u - 1) := by dsimp [Φ]; rw [div_self hlogy_pos.ne']
  have hΦ1 : Φ 1 = -Real.log y * R u := by dsimp [Φ]; simp
  have hdiffR : R u - R (u - 1) = u * dickmanRho u := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (continuous_dickmanRho.intervalIntegrable (μ := volume) 0 (u - 1))
      (continuous_dickmanRho.intervalIntegrable (μ := volume) (u - 1) u)
    dsimp [R]; linarith [mul_dickmanRho_eq_integral hu]
  rw [hΦy, hΦ1, show -Real.log y * R (u - 1) - -Real.log y * R u =
      (R u - R (u - 1)) * Real.log y by ring, hdiffR]

private lemma integral_ite_mul_deriv_eq {g g' : ℝ → ℝ} {a y c : ℝ} (ha : 1 ≤ a) (hay : a ≤ y)
    (hg' : ContinuousOn g' (Set.Icc 1 y))
    (hg : ∀ t ∈ Set.Icc 1 y, HasDerivAt g (g' t) t) :
    IntervalIntegrable (fun t : ℝ ↦ (if a ≤ t then c else 0) * g' t) volume 1 y ∧
      (∫ t in (1 : ℝ)..y, (if a ≤ t then c else 0) * g' t) = c * (g y - g a) := by
  let f : ℝ → ℝ := fun t ↦ (if a ≤ t then c else 0) * g' t
  have hf_left : IntervalIntegrable f volume 1 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_zero.congr_fun (fun t ht ↦ by simp [f, not_le.mpr ht.2]) measurableSet_Ioo
  have hc_int : IntervalIntegrable (fun t : ℝ ↦ c * g' t) volume a y :=
    ((hg'.mono (Set.Icc_subset_Icc ha le_rfl)).const_mul c).intervalIntegrable_of_Icc hay
  have hf_right : IntervalIntegrable f volume a y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hay] at hc_int ⊢
    exact hc_int.congr_fun (fun t ht ↦ by simp [f, ht.1.le]) measurableSet_Ioc
  refine ⟨hf_left.trans hf_right, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_left hf_right]
  have hleft : (∫ t in (1 : ℝ)..a, f t) = 0 := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ by simp [f, not_le.mpr ht.2] : Set.EqOn f (fun _ ↦ 0) (Set.Ioo 1 a)),
      MeasureTheory.integral_zero]
  have hright : (∫ t in a..y, f t) = c * (g y - g a) := by
    have hcongr : (∫ t in a..y, f t) = ∫ t in a..y, c * g' t :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [Set.uIcc_of_le hay] at ht; simp [f, ht.1]
    have hg'_sub : IntervalIntegrable g' volume a y :=
      (hg'.mono (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hay
    have hftc : (∫ t in a..y, g' t) = g y - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by rw [Set.uIcc_of_le hay] at ht; exact hg t ⟨ha.trans ht.1, ht.2⟩) hg'_sub
    rw [hcongr, intervalIntegral.integral_const_mul, hftc]
  rw [hleft, hright, zero_add]

private lemma theta_eq_sum_primesLE (t : ℝ) :
    Chebyshev.theta t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, ← Nat.primesLE_eq_filter_Icc_zero]

private lemma sum_primesLE_log_mul_eq_theta_sub_integral {g g' : ℝ → ℝ} {y : ℝ} (hy : 1 ≤ y)
    (hg' : ContinuousOn g' (Set.Icc 1 y))
    (hg : ∀ t ∈ Set.Icc 1 y, HasDerivAt g (g' t) t) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * g' t) volume 1 y ∧
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * g (p : ℝ)) =
        Chebyshev.theta y * g y - ∫ t in (1 : ℝ)..y, Chebyshev.theta t * g' t := by
  set S : Finset ℕ := Nat.primesLE ⌊y⌋₊
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hsum_int : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ S) →
      IntervalIntegrable
          (fun t : ℝ ↦ (∑ p ∈ T, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0) * g' t)
          volume 1 y ∧
        (∫ t in (1 : ℝ)..y,
            (∑ p ∈ T, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0) * g' t) =
          ∑ p ∈ T, Real.log (p : ℝ) * (g y - g (p : ℝ)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul, intervalIntegral.integral_zero, and_true]
      exact intervalIntegrable_const
    | @insert a T ha ih =>
      have haS : a ∈ S := hT a (Finset.mem_insert_self a T)
      obtain ⟨hT_int, hT_eq⟩ := ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.prime_of_mem_primesLE haS).one_le
      have hay : (a : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp (Nat.le_of_mem_primesLE haS)
      obtain ⟨ha_int, ha_eq⟩ := integral_ite_mul_deriv_eq ha1 hay hg' hg
      have hfn : (fun t : ℝ ↦
            (∑ p ∈ insert a T, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0) * g' t) =
          fun t : ℝ ↦ (if (a : ℝ) ≤ t then Real.log (a : ℝ) else 0) * g' t +
            (∑ p ∈ T, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0) * g' t := by
        ext t; rw [Finset.sum_insert ha, add_mul]
      rw [hfn]
      exact ⟨ha_int.add hT_int, by
        rw [intervalIntegral.integral_add ha_int hT_int, ha_eq, hT_eq, Finset.sum_insert ha]⟩
  obtain ⟨hS_int, hS_eq⟩ := hsum_int S fun _ h ↦ h
  have htheta_eq : ∀ t ∈ Set.Ioc (1 : ℝ) y,
      Chebyshev.theta t = ∑ p ∈ S, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0 := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [theta_eq_sum_primesLE t]
    have hfilt : Nat.primesLE ⌊t⌋₊ = S.filter (fun p : ℕ ↦ (p : ℝ) ≤ t) := by
      ext p
      simp only [S, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun ⟨hpt, hp⟩ ↦
          ⟨⟨hpt.trans (Nat.floor_mono ht.2), hp⟩, (Nat.le_floor_iff ht0).mp hpt⟩,
        fun ⟨⟨_, hp⟩, hpt⟩ ↦ ⟨(Nat.le_floor_iff ht0).mpr hpt, hp⟩⟩
    rw [hfilt, Finset.sum_filter]
  have htheta_int : IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * g' t) volume 1 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy] at hS_int ⊢
    exact hS_int.congr_fun (fun t ht ↦ by rw [htheta_eq t ht]) measurableSet_Ioc
  have hint_eq : (∫ t in (1 : ℝ)..y, Chebyshev.theta t * g' t) =
      ∫ t in (1 : ℝ)..y, (∑ p ∈ S, if (p : ℝ) ≤ t then Real.log (p : ℝ) else 0) * g' t := by
    rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [htheta_eq t ht]
  refine ⟨htheta_int, ?_⟩
  rw [hint_eq, hS_eq, theta_eq_sum_primesLE y, Finset.sum_mul]
  symm
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_exp_neg_sqrt_log_div_le {c y : ℝ} (hc : 0 < c) (hy : 2 ≤ y) :
    ∫ t in (2 : ℝ)..y, Real.exp (-c * Real.sqrt (Real.log t)) / t ≤ 2 / c ^ 2 := by
  let H : ℝ → ℝ := fun t ↦
    (-2 / c ^ 2) * (1 + c * Real.sqrt (Real.log t)) * Real.exp (-c * Real.sqrt (Real.log t))
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) y,
      HasDerivAt H (Real.exp (-c * Real.sqrt (Real.log t)) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht.1)
    have hsqrt_pos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hlog_pos
    have hs : HasDerivAt (fun x : ℝ ↦ Real.sqrt (Real.log x))
        ((1 / (2 * Real.sqrt (Real.log t))) * t⁻¹) t :=
      (Real.hasDerivAt_sqrt hlog_pos.ne').comp t (Real.hasDerivAt_log ht_pos.ne')
    let K : ℝ → ℝ := fun s ↦ (-2 / c ^ 2) * (1 + c * s) * Real.exp (-c * s)
    have hK : ∀ s : ℝ, HasDerivAt K (2 * s * Real.exp (-c * s)) s := fun s ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ (-2 / c ^ 2) * (1 + c * z)) ((-2 / c ^ 2) * c) s := by
        convert (((hasDerivAt_id' s).const_mul c).const_add 1).const_mul (-2 / c ^ 2) using 1
        ring
      have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-c * z)) (-c * Real.exp (-c * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-c)).exp using 1
        ring
      convert h1.mul h2 using 1
      field_simp [hc.ne']
      ring
    convert (hK (Real.sqrt (Real.log t))).comp t hs using 1
    · rfl
    · field_simp [ht_pos.ne', hsqrt_pos.ne']
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log t)) / t) volume 2 y := by
    refine (ContinuousOn.div ?_ continuousOn_id fun t ht ↦ ?_).intervalIntegrable
    · refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      refine Real.continuous_sqrt.comp_continuousOn
        (Real.continuousOn_log.mono fun t (ht : t ∈ Set.uIcc 2 y) ↦ ?_)
      rw [Set.uIcc_of_le hy] at ht
      exact (zero_lt_two.trans_le ht.1).ne'
    · rw [Set.uIcc_of_le hy] at ht
      exact (zero_lt_two.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hHy_nonpos : H y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg c)) (by positivity))
      (Real.exp_pos _).le
  have hH2_bound : -H 2 ≤ 2 / c ^ 2 := by
    dsimp [H]
    have hprod_le : (1 + c * Real.sqrt (Real.log 2)) * Real.exp (-c * Real.sqrt (Real.log 2)) ≤
        1 := by
      calc
        (1 + c * Real.sqrt (Real.log 2)) * Real.exp (-c * Real.sqrt (Real.log 2))
          = (c * Real.sqrt (Real.log 2) + 1) * Real.exp (-(c * Real.sqrt (Real.log 2))) := by
            rw [neg_mul, add_comm]
        _ ≤ Real.exp (c * Real.sqrt (Real.log 2)) * Real.exp (-(c * Real.sqrt (Real.log 2))) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrew : -((-2 / c ^ 2) * (1 + c * Real.sqrt (Real.log 2)) *
          Real.exp (-c * Real.sqrt (Real.log 2))) =
        (2 / c ^ 2) * ((1 + c * Real.sqrt (Real.log 2)) *
          Real.exp (-c * Real.sqrt (Real.log 2))) := by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (mul_one _)
  linarith

private lemma exists_abs_sum_primesLE_dickmanTestFn_sub_le :
    ∃ K₀ > 0, ∀ y u : ℝ, 2 ≤ y → 2 < u →
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * dickmanTestFn u y (p : ℝ)) -
          u * dickmanRho u * Real.log y| ≤ K₀ := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set K₀ : ℝ := C + 13 + 6 * C / c ^ 2
  refine ⟨K₀, by positivity, fun y u hy hu ↦ ?_⟩
  have hy1 : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := zero_lt_two.trans_le hy
  let g : ℝ → ℝ := dickmanTestFn u y
  let g' : ℝ → ℝ := dickmanTestDeriv u y
  have hg' : ContinuousOn g' (Set.Icc 1 y) := continuousOn_dickmanTestDeriv hy hu
  have hg : ∀ t ∈ Set.Icc 1 y, HasDerivAt g (g' t) t :=
    fun t ht ↦ hasDerivAt_dickmanTestFn hy hu ht
  have hg_cont : ContinuousOn g (Set.Icc 1 y) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨htheta_int, hsum_eq⟩ := sum_primesLE_log_mul_eq_theta_sub_integral hy1 hg' hg
  have htg_int : IntervalIntegrable (fun t : ℝ ↦ t * g' t) volume 1 y :=
    (continuousOn_id.mul hg').intervalIntegrable_of_Icc hy1
  have hg_int : IntervalIntegrable g volume 1 y := hg_cont.intervalIntegrable_of_Icc hy1
  have hibp : ∫ t in (1 : ℝ)..y, g t = y * g y - g 1 - ∫ t in (1 : ℝ)..y, t * g' t := by
    have hprod : ∫ t in (1 : ℝ)..y, (g t + t * g' t) = y * g y - 1 * g 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * g t)
        (fun t ht ↦ ?_) (hg_int.add htg_int)
      rw [Set.uIcc_of_le hy1] at ht
      convert (hasDerivAt_id' t).mul (hg t ht) using 1
      ring
    rw [intervalIntegral.integral_add hg_int htg_int, one_mul] at hprod
    linarith
  have hint_g : ∫ t in (1 : ℝ)..y, g t = u * dickmanRho u * Real.log y :=
    integral_dickmanTestFn_eq hy (by linarith)
  have hdiff_int :
      IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.theta t - t) * g' t) volume 1 y := by
    have hfn : (fun t : ℝ ↦ (Chebyshev.theta t - t) * g' t) =
        fun t : ℝ ↦ Chebyshev.theta t * g' t - t * g' t := by ext t; ring
    rw [hfn]
    exact htheta_int.sub htg_int
  have hdiff_eq : (∫ t in (1 : ℝ)..y, Chebyshev.theta t * g' t) - ∫ t in (1 : ℝ)..y, t * g' t =
      ∫ t in (1 : ℝ)..y, (Chebyshev.theta t - t) * g' t := by
    rw [← intervalIntegral.integral_sub htheta_int htg_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hident : (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * g (p : ℝ)) -
        u * dickmanRho u * Real.log y =
      (Chebyshev.theta y - y) * g y + g 1 -
        ∫ t in (1 : ℝ)..y, (Chebyshev.theta t - t) * g' t := by
    rw [hsum_eq, ← hint_g, hibp, ← hdiff_eq]
    ring
  have hbnd_y : |(Chebyshev.theta y - y) * g y| ≤ C := by
    have hgy_le : |g y| ≤ 1 / y := by
      dsimp [g, dickmanTestFn]
      rw [abs_div, abs_of_nonneg (dickmanRho_nonneg _), abs_of_pos hy_pos]
      exact div_le_div_of_nonneg_right (dickmanRho_le_one _) hy_pos.le
    have hth_y : |Chebyshev.theta y - y| ≤ C * y := by
      have hexp1 : Real.exp (-c * Real.sqrt (Real.log y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log y)])
      calc
        |Chebyshev.theta y - y|
          ≤ C * y * Real.exp (-c * Real.sqrt (Real.log y)) := htheta y hy
        _ ≤ C * y * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = C * y := mul_one _
    rw [abs_mul]
    calc
      |Chebyshev.theta y - y| * |g y|
        ≤ (C * y) * (1 / y) := mul_le_mul hth_y hgy_le (abs_nonneg _) (by positivity)
      _ = C := by field_simp [hy_pos.ne']
  have hbnd_1 : |g 1| ≤ 1 := by
    dsimp [g, dickmanTestFn]
    simp only [Real.log_one, zero_div, sub_zero, div_one, abs_of_nonneg (dickmanRho_nonneg u)]
    exact dickmanRho_le_one u
  have hint_12 : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.theta t - t) * g' t) volume 1 2 :=
    hdiff_int.mono_set
      (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hy1]; exact ⟨one_le_two, hy⟩))
  have hint_2y : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.theta t - t) * g' t) volume 2 y :=
    hdiff_int.mono_set
      (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hy1]; exact ⟨one_le_two, hy⟩))
  have hbnd_int12 : |∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) * g' t| ≤ 12 := by
    calc
      |∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) * g' t|
        ≤ ∫ t in (1 : ℝ)..2, |(Chebyshev.theta t - t) * g' t| :=
          intervalIntegral.abs_integral_le_integral_abs one_le_two
      _ ≤ ∫ _t in (1 : ℝ)..2, (12 : ℝ) := by
          refine intervalIntegral.integral_mono_on one_le_two hint_12.abs intervalIntegrable_const
            fun t ht ↦ ?_
          have hth_nn : 0 ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
          have hth_le : Chebyshev.theta t ≤ 4 := by
            have hl4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            calc
              Chebyshev.theta t ≤ Chebyshev.theta 2 := Chebyshev.theta_mono ht.2
              _ ≤ Real.log 4 * 2 := Chebyshev.theta_le_log4_mul_x zero_le_two
              _ ≤ 4 := by linarith [Real.log_two_lt_d9]
          have hth_abs : |Chebyshev.theta t - t| ≤ 4 :=
            abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hg'_abs : |g' t| ≤ 3 :=
            (abs_dickmanTestDeriv_le hy hu ⟨ht.1, ht.2.trans hy⟩).trans
              (_root_.div_le_self (by norm_num) (by nlinarith [ht.1]))
          rw [abs_mul]
          calc
            |Chebyshev.theta t - t| * |g' t| ≤ 4 * 3 :=
              mul_le_mul hth_abs hg'_abs (abs_nonneg _) (by norm_num)
            _ = 12 := by norm_num
      _ = 12 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hbnd_int2y : |∫ t in (2 : ℝ)..y, (Chebyshev.theta t - t) * g' t| ≤ 6 * C / c ^ 2 := by
    have hexp_int : IntervalIntegrable
        (fun t : ℝ ↦ 3 * C * (Real.exp (-c * Real.sqrt (Real.log t)) / t)) volume 2 y := by
      refine (ContinuousOn.const_mul (ContinuousOn.div ?_ continuousOn_id fun t ht ↦ ?_) _
        ).intervalIntegrable
      · refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
        refine Real.continuous_sqrt.comp_continuousOn
          (Real.continuousOn_log.mono fun t (ht : t ∈ Set.uIcc 2 y) ↦ ?_)
        rw [Set.uIcc_of_le hy] at ht
        exact (zero_lt_two.trans_le ht.1).ne'
      · rw [Set.uIcc_of_le hy] at ht
        exact (zero_lt_two.trans_le ht.1).ne'
    calc
      |∫ t in (2 : ℝ)..y, (Chebyshev.theta t - t) * g' t|
        ≤ ∫ t in (2 : ℝ)..y, |(Chebyshev.theta t - t) * g' t| :=
          intervalIntegral.abs_integral_le_integral_abs hy
      _ ≤ ∫ t in (2 : ℝ)..y, 3 * C * (Real.exp (-c * Real.sqrt (Real.log t)) / t) := by
          refine intervalIntegral.integral_mono_on hy hint_2y.abs hexp_int fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [abs_mul]
          calc
            |Chebyshev.theta t - t| * |g' t|
              ≤ (C * t * Real.exp (-c * Real.sqrt (Real.log t))) * (3 / t ^ 2) :=
                mul_le_mul (htheta t ht.1)
                  (abs_dickmanTestDeriv_le hy hu ⟨one_le_two.trans ht.1, ht.2⟩)
                  (abs_nonneg _) (by positivity)
            _ = 3 * C * (Real.exp (-c * Real.sqrt (Real.log t)) / t) := by
                field_simp [ht_pos.ne']
      _ = (3 * C) * ∫ t in (2 : ℝ)..y, Real.exp (-c * Real.sqrt (Real.log t)) / t :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (3 * C) * (2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sqrt_log_div_le hc hy) (by positivity)
      _ = 6 * C / c ^ 2 := by ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_12 hint_2y
  rw [hident, ← hadj]
  have htri1 : |(Chebyshev.theta y - y) * g y + g 1 -
      ((∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) * g' t) +
        ∫ t in (2 : ℝ)..y, (Chebyshev.theta t - t) * g' t)| ≤
      |(Chebyshev.theta y - y) * g y + g 1| +
        |(∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) * g' t) +
          ∫ t in (2 : ℝ)..y, (Chebyshev.theta t - t) * g' t| :=
    abs_sub _ _
  have htri2 := abs_add_le ((Chebyshev.theta y - y) * g y) (g 1)
  have htri3 := abs_add_le (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) * g' t)
    (∫ t in (2 : ℝ)..y, (Chebyshev.theta t - t) * g' t)
  dsimp [K₀]
  linarith

private lemma abs_card_smoothUpToReal_sub_le_of_two_lt {x y C K₀ : ℝ}
    (hy : 2 ≤ y) (hyx : y ≤ x) (hu2 : 2 < Real.log x / Real.log y) (hC_pos : 0 < C)
    (hC_ge : 2 + K₀ ≤ C)
    (hPNT : |(∑ p ∈ Nat.primesLE ⌊y⌋₊,
        Real.log (p : ℝ) * dickmanTestFn (Real.log x / Real.log y) y (p : ℝ)) -
      (Real.log x / Real.log y) * dickmanRho (Real.log x / Real.log y) * Real.log y| ≤ K₀)
    (hp_step : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      |((smoothUpToReal (x / (p : ℝ)) y).card : ℝ) -
          (x / (p : ℝ)) * dickmanRho (Real.log x / Real.log y - Real.log (p : ℝ) / Real.log y)| ≤
        C * ((x / (p : ℝ)) / Real.log y)) :
    |((smoothUpToReal x y).card : ℝ) - x * dickmanRho (Real.log x / Real.log y)| ≤
      C * (x / Real.log y) := by
  have hy1 : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := zero_lt_two.trans_le hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hx2 : 2 ≤ x := hy.trans hyx
  have hx1 : 1 ≤ x := one_le_two.trans hx2
  have hx_pos : 0 < x := zero_lt_two.trans_le hx2
  set u : ℝ := Real.log x / Real.log y
  have hlogx_gt : 2 * Real.log y < Real.log x := by
    have h := (lt_div_iff₀ hlogy_pos).mp hu2; linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  set P : Finset ℕ := Nat.primesLE ⌊y⌋₊
  set K : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hsum_log : ∑ n ∈ smoothUpToReal x y, Real.log (n : ℝ) =
      (∑ p ∈ P, Real.log (p : ℝ) * ((smoothUpToReal (x / (p : ℝ)) y).card : ℝ)) +
        ∑ p ∈ P, Real.log (p : ℝ) *
          ∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ) := by
    rw [sum_smoothUpToReal_log_eq hy1 hx1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hins : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), pow_one, mul_add]
  have hmertens : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log y := by
    have hfy2 : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy_pos.le).mpr (by exact_mod_cast hy)
    have heq_m : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) = ArithmeticFunction.mertensFirstSum ⌊y⌋₊ :=
      by rw [ArithmeticFunction.mertensFirstSum_def, ← Nat.primesLE_eq_filter_Icc_one]
    rw [heq_m]
    exact (ArithmeticFunction.mertensFirstSum_le_log hfy2).trans
      (Real.log_le_log (by positivity) (Nat.floor_le hy_pos.le))
  set E_abel : ℝ := ((smoothUpToReal x y).card : ℝ) * Real.log x -
    ∑ n ∈ smoothUpToReal x y, Real.log (n : ℝ)
  set E_pow : ℝ := ∑ p ∈ P, Real.log (p : ℝ) *
    ∑ k ∈ Finset.Icc 2 K, ((smoothUpToReal (x / (p : ℝ) ^ k) y).card : ℝ)
  set E_ih : ℝ := ∑ p ∈ P, Real.log (p : ℝ) *
    (((smoothUpToReal (x / (p : ℝ)) y).card : ℝ) -
      (x / (p : ℝ)) * dickmanRho (u - Real.log (p : ℝ) / Real.log y))
  set E_pnt : ℝ := (∑ p ∈ P, Real.log (p : ℝ) *
      ((x / (p : ℝ)) * dickmanRho (u - Real.log (p : ℝ) / Real.log y))) -
    x * dickmanRho u * Real.log x
  have hE_abel : |E_abel| ≤ x := abs_card_mul_log_sub_sum_log_le hx1
  have hE_pow : |E_pow| ≤ x := sum_primesLE_prime_power_tail_le hx_pos.le
  have hE_ih : |E_ih| ≤ C * x := by
    calc
      |E_ih| ≤ ∑ p ∈ P, |Real.log (p : ℝ) *
          (((smoothUpToReal (x / (p : ℝ)) y).card : ℝ) -
            (x / (p : ℝ)) * dickmanRho (u - Real.log (p : ℝ) / Real.log y))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) * (C * ((x / (p : ℝ)) / Real.log y)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
          rw [abs_mul, abs_of_nonneg hlogp_nn]
          exact mul_le_mul_of_nonneg_left (hp_step p hp) hlogp_nn
      _ = (C * x / Real.log y) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C * x / Real.log y) * Real.log y := mul_le_mul_of_nonneg_left hmertens (by positivity)
      _ = C * x := div_mul_cancel₀ _ hlogy_pos.ne'
  have hE_pnt : |E_pnt| ≤ K₀ * x := by
    have hrew : E_pnt = x * ((∑ p ∈ P, Real.log (p : ℝ) * dickmanTestFn u y (p : ℝ)) -
        u * dickmanRho u * Real.log y) := by
      have hux : Real.log x = u * Real.log y := (div_mul_cancel₀ _ hlogy_pos.ne').symm
      dsimp [E_pnt, dickmanTestFn]; rw [hux, mul_sub, Finset.mul_sum]
      congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · ring
    rw [hrew, abs_mul, abs_of_pos hx_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hPNT hx_pos.le
  have htel : (((smoothUpToReal x y).card : ℝ) - x * dickmanRho u) * Real.log x =
      E_abel + E_pow + E_ih + E_pnt := by
    have hsub : E_ih = (∑ p ∈ P, Real.log (p : ℝ) * ((smoothUpToReal (x / (p : ℝ)) y).card : ℝ)) -
        ∑ p ∈ P, Real.log (p : ℝ) *
          ((x / (p : ℝ)) * dickmanRho (u - Real.log (p : ℝ) / Real.log y)) := by
      dsimp [E_ih]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    dsimp [E_abel, E_pnt]; rw [hsum_log, hsub]; ring
  have hprod_le : |((smoothUpToReal x y).card : ℝ) - x * dickmanRho u| * Real.log x ≤ 2 * C * x :=
    by
    have habs : |(((smoothUpToReal x y).card : ℝ) - x * dickmanRho u) * Real.log x| ≤
        (C + 2 + K₀) * x := by
      rw [htel]
      linarith [abs_add_le (E_abel + E_pow + E_ih) E_pnt,
        abs_add_le (E_abel + E_pow) E_ih, abs_add_le E_abel E_pow]
    rw [abs_mul, abs_of_pos hlogx_pos] at habs
    nlinarith
  calc
    |((smoothUpToReal x y).card : ℝ) - x * dickmanRho u|
      ≤ (2 * C * x) / Real.log x := (le_div_iff₀ hlogx_pos).mpr hprod_le
    _ ≤ (2 * C * x) / (2 * Real.log y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogx_gt.le
    _ = C * (x / Real.log y) := by field_simp [hlogy_pos.ne']

/-- **Tenenbaum's uniform smooth counting theorem**: there exists an absolute constant $C > 0$
such that uniformly for all real numbers $x \ge y \ge 2$,
$$\left|\,|\mathcal{S}(x, y)| - x\,\rho\!\left(\frac{\log x}{\log y}\right)\right|
  \le C \cdot \frac{x}{\log y}.$$ -/
theorem exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log :
    ∃ C > 0, ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      |((smoothUpToReal x y).card : ℝ) - x * dickmanRho (Real.log x / Real.log y)| ≤
        C * (x / Real.log y) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le 2
  obtain ⟨K₀, _, hPNT⟩ := exists_abs_sum_primesLE_dickmanTestFn_sub_le
  set C : ℝ := max C₂ (2 + K₀)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₂_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun x₀ y hy hyx₀ ↦ ?_⟩
  have hy_pos : 0 < y := zero_lt_two.trans_le hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  suffices hstrong : ∀ M : ℕ, ∀ x : ℝ, y ≤ x → ⌊x⌋₊ = M →
      |((smoothUpToReal x y).card : ℝ) - x * dickmanRho (Real.log x / Real.log y)| ≤
        C * (x / Real.log y) from hstrong ⌊x₀⌋₊ x₀ hyx₀ rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x hyx hfl
    have hx2 : 2 ≤ x := hy.trans hyx
    have hx_pos : 0 < x := zero_lt_two.trans_le hx2
    have hlogx_pos : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx2)
    set u : ℝ := Real.log x / Real.log y
    have hu1 : 1 ≤ u := (one_le_div hlogy_pos).mpr (Real.log_le_log hy_pos hyx)
    by_cases hu2 : u ≤ 2
    · have hrpow : x ^ (1 / u) = y := by
        rw [Real.rpow_def_of_pos hx_pos]
        have hexp_eq : Real.log x * (1 / u) = Real.log y := by
          dsimp [u]; field_simp [hlogx_pos.ne', hlogy_pos.ne']
        rw [hexp_eq, Real.exp_log hy_pos]
      have hbase := hC₂ u ⟨hu1, hu2⟩ x hx2
      rw [hrpow] at hbase
      calc
        |((smoothUpToReal x y).card : ℝ) - x * dickmanRho u|
          ≤ C₂ * x / Real.log x := hbase
        _ ≤ C₂ * x / Real.log y :=
            div_le_div_of_nonneg_left (by positivity) hlogy_pos (Real.log_le_log hy_pos hyx)
        _ = C₂ * (x / Real.log y) := mul_div_assoc _ _ _
        _ ≤ C * (x / Real.log y) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hu2
      have hlogx_gt : 2 * Real.log y < Real.log x := by
        have h := (lt_div_iff₀ hlogy_pos).mp hu2; linarith
      have hy2_lt_x : y ^ 2 < x := by
        have hlog_sq : Real.log (y ^ 2) < Real.log x := by
          rw [Real.log_pow]; push_cast; exact hlogx_gt
        exact (Real.log_lt_log_iff (pow_pos hy_pos 2) hx_pos).mp hlog_sq
      have hx_gt4 : 4 < x := by nlinarith
      refine abs_card_smoothUpToReal_sub_le_of_two_lt hy hyx hu2 hC_pos (le_max_right _ _)
        (hPNT y u hy hu2) fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp (Nat.le_of_mem_primesLE hp)
      have hy_le_xp : y ≤ x / (p : ℝ) := by rw [le_div_iff₀ hp_pos]; nlinarith
      have hfl_lt : ⌊x / (p : ℝ)⌋₊ < M := by
        rw [← hfl]
        have hxp_le : x / (p : ℝ) ≤ x / 2 := div_le_div_of_nonneg_left hx_pos.le two_pos hp2
        exact (Nat.floor_lt (by positivity)).mpr
          (hxp_le.trans_lt (by linarith [Nat.lt_floor_add_one x]))
      have hrat : Real.log (x / (p : ℝ)) / Real.log y = u - Real.log (p : ℝ) / Real.log y := by
        rw [Real.log_div hx_pos.ne' hp_pos.ne', sub_div]
      simpa [hrat] using ih ⌊x / (p : ℝ)⌋₊ hfl_lt (x / (p : ℝ)) hy_le_xp rfl

end UniformAsymptotic

end Nat
