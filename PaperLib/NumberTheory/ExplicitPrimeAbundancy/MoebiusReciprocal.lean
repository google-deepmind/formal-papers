module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.ArithmeticFunction.Misc

/-!
# Reciprocal Sums and Logarithmic Decay for Möbius and Liouville Functions

This module establishes elementary and Prime-Number-Theorem-assisted bounds for reciprocal partial
sums of the Möbius function $\mu$ and the Liouville function $\lambda$:

- **Harmonic and dyadic reciprocal bounds**: logarithmic upper bounds on partial harmonic sums over
  `Finset.Ico`, uniform dyadic reciprocal sums on $(\lfloor A/2 \rfloor_+, \lfloor A \rfloor_+]$,
  and the $O(1 / M)$ bound on $\sum_{q < z / e^M} q^{-1} \max(1, \log(z / q))^{-2}$.
- **Elementary Möbius reciprocal bounds**: $\bigl|\sum_{1 \le d \le x} \mu(d)/d\bigr| \le 1$ from
  the Meissel–Möbius identity $\sum_{1 \le d \le N} \mu(d) \lfloor N/d \rfloor = 1$, and
  $\bigl|\sum_{1 \le d \le x} \frac{\mu(d)}{d} \log(x/d)\bigr| \le 4$ via $\mu * \zeta = 1$ and
  the harmonic Euler–Mascheroni discrepancy.
- **Abel summation for $\Lambda(m)/m$**: combining the $O(x / (\log x)^3)$ Prime Number Theorem
  error bound for Chebyshev's $\psi(x)$ with Abel summation yields
  $\sum_{1 \le m \le u} \Lambda(m)/m = \log u + B + O((\max(1, \log u))^{-2})$.
- **Logarithmic decay for Möbius and Liouville reciprocal sums**: deducing
  $\bigl|\sum_{1 \le n \le x} \mu(n) \log n / n\bigr| \le C$ from $-\mu \cdot_{\mathrm{pt}} \log
  = \mu * \Lambda$, and deriving $O((\max(1, \log x))^{-1})$ bounds and convergence to $0$ for both
  $\sum \mu(n)/n$ and $\sum \lambda(n)/n$ over inclusive (`Finset.Icc`) and strict (`Finset.Ico`)
  intervals.

## Main declarations

- `Real.sum_Ico_one_div_le`, `Real.sum_Ioc_natFloor_half_one_div_le_one`,
  `Real.sum_Ico_one_div_mul_max_one_log_sq_le`, `Real.sum_Icc_one_div_mul_max_one_log_sq_le`:
  harmonic and dyadic logarithmic-reciprocal bounds.
- `ArithmeticFunction.sum_Icc_mul_div_eq`: reciprocal convolution regrouping for arithmetic
  functions.
- `ArithmeticFunction.abs_sum_Icc_moebius_div_le_one`,
  `ArithmeticFunction.abs_sum_Icc_moebius_div_mul_log_div_le`: elementary Möbius reciprocal and
  $\log(x/d)$-weighted bounds.
- `ArithmeticFunction.exists_abs_sum_Icc_vonMangoldt_div_sub_le`,
  `ArithmeticFunction.neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt`,
  `ArithmeticFunction.exists_abs_sum_Icc_moebius_mul_log_div_le`: von Mangoldt asymptotic and
  boundedness of $\sum_{1 \le n \le x} \mu(n)\log n / n$.
- `ArithmeticFunction.exists_abs_sum_Icc_moebius_div_le_div_log`,
  `ArithmeticFunction.exists_abs_sum_Ico_moebius_div_le_div_log`,
  `ArithmeticFunction.exists_abs_sum_Icc_liouville_div_le_div_log`,
  `ArithmeticFunction.exists_abs_sum_Ico_liouville_div_le_div_log`,
  `ArithmeticFunction.tendsto_sum_Icc_moebius_div_atTop`,
  `ArithmeticFunction.tendsto_sum_Ico_moebius_div_atTop`,
  `ArithmeticFunction.tendsto_sum_Icc_liouville_div_atTop`,
  `ArithmeticFunction.tendsto_sum_Ico_liouville_div_atTop`: quantitative $(\max(1, \log x))^{-1}$
  bounds and limits for Möbius and Liouville reciprocal partial sums.

## References

* Milo Moses, *Partial Liouville sums over divisors*, arXiv:2211.13215 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

private lemma sum_Ico_sub_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction hab with
  | refl => simp
  | @step b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := f i) (s₂ := s.biUnion f) (f := g)
    have hinter : 0 ≤ ∑ x ∈ f i ∩ s.biUnion f, g x :=
      Finset.sum_nonneg fun x _ ↦ hg x
    linarith

namespace Real

/-! ### Harmonic and Dyadic Logarithmic-Reciprocal Bounds -/

/-- Logarithmic upper bound for a harmonic sum over `Finset.Ico ⌈a⌉₊ ⌈b⌉₊`: for real numbers
$1 \le a \le b$, $\sum_{q \in [\lceil a \rceil_+, \lceil b \rceil_+)} \frac{1}{q} \le 1 +
\log(b / a)$. -/
theorem sum_Ico_one_div_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, (1 : ℝ) / q ≤ 1 + Real.log (b / a) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha_pos).mpr hab)
  set m := ⌈a⌉₊
  set n := ⌈b⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_cast.mp (ha.trans (Nat.le_ceil a))
  rcases le_or_gt n m with hnm | hmn
  · rw [Finset.Ico_eq_empty (not_lt.mpr hnm), Finset.sum_empty]
    linarith
  · rw [Finset.sum_eq_sum_Ico_succ_bot hmn]
    have hfirst : (1 : ℝ) / m ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hm1)]
      exact_mod_cast hm1
    have hstep : ∀ q ∈ Finset.Ico (m + 1) n,
        (1 : ℝ) / q ≤ Real.log q - Real.log (q - 1 : ℕ) := by
      intro q hq
      have hq2 : 2 ≤ q := by
        have := (Finset.mem_Ico.mp hq).1
        omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
        have : 1 ≤ q - 1 := by omega
        exact_mod_cast this
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqm1_pos hq_pos)
      rw [Real.log_div hqm1_pos.ne' hq_pos.ne'] at hlog
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hlog
      have hdiv : ((q : ℝ) - 1) / (q : ℝ) - 1 = -((1 : ℝ) / (q : ℝ)) := by
        field_simp
        ring
      rw [hdiv] at hlog
      rw [hcast]
      linarith
    have htail : ∑ q ∈ Finset.Ico (m + 1) n, (1 : ℝ) / q ≤
        Real.log ((n - 1 : ℕ) : ℝ) - Real.log m := by
      calc ∑ q ∈ Finset.Ico (m + 1) n, (1 : ℝ) / q
          ≤ ∑ q ∈ Finset.Ico (m + 1) n, (Real.log q - Real.log (q - 1 : ℕ)) :=
            Finset.sum_le_sum hstep
        _ = ∑ q ∈ Finset.Ico m (n - 1), (Real.log ((q + 1 : ℕ) : ℝ) - Real.log q) := by
            refine Finset.sum_bij (fun q _ ↦ q - 1) ?_ ?_ ?_ ?_
            · intro q hq
              rw [Finset.mem_Ico] at hq ⊢
              omega
            · intro q₁ hq₁ q₂ hq₂ h
              rw [Finset.mem_Ico] at hq₁ hq₂
              omega
            · intro k hk
              rw [Finset.mem_Ico] at hk
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
            · intro q hq
              rw [Finset.mem_Ico] at hq
              have hq1 : q - 1 + 1 = q := by omega
              rw [hq1]
        _ = Real.log (((n - 1 : ℕ) : ℝ)) - Real.log m := by
            have hmn1 : m ≤ n - 1 := by omega
            have htel := sum_Ico_sub_real (fun k : ℕ ↦ Real.log (k : ℝ)) hmn1
            have hcongr : ∑ q ∈ Finset.Ico m (n - 1),
                  (Real.log ((q + 1 : ℕ) : ℝ) - Real.log q) =
                -(∑ q ∈ Finset.Ico m (n - 1),
                  (Real.log q - Real.log ((q + 1 : ℕ) : ℝ))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hcongr, htel]
            ring
    have hm_ge : a ≤ m := Nat.le_ceil a
    have hn1_lt : ((n - 1 : ℕ) : ℝ) < b := by
      have : n - 1 < ⌈b⌉₊ := by omega
      exact Nat.lt_ceil.mp this
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hlog_bnd : Real.log ((n - 1 : ℕ) : ℝ) - Real.log m ≤ Real.log (b / a) := by
      rw [Real.log_div hb_pos.ne' ha_pos.ne']
      exact sub_le_sub (Real.log_le_log hn1_pos hn1_lt.le) (Real.log_le_log ha_pos hm_ge)
    linarith

/-- Uniform harmonic bound on dyadic intervals: for every $A \ge 0$,
$\sum_{q \in (\lfloor A / 2 \rfloor_+, \lfloor A \rfloor_+]} \frac{1}{q} \le 1$. -/
theorem sum_Ioc_natFloor_half_one_div_le_one {A : ℝ} (hA : 0 ≤ A) :
    ∑ q ∈ Finset.Ioc ⌊A / 2⌋₊ ⌊A⌋₊, (1 : ℝ) / q ≤ 1 := by
  set u := ⌊A / 2⌋₊
  set v := ⌊A⌋₊
  have hv_lt : (v : ℝ) < 2 * (u + 1 : ℝ) := by
    have h1 : (v : ℝ) ≤ A := Nat.floor_le hA
    have h2 : A / 2 < (u : ℝ) + 1 := Nat.lt_floor_add_one (A / 2)
    linarith
  have hv_nat : v ≤ 2 * u + 1 := by
    have hv_lt_real : (v : ℝ) < ((2 * u + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hv_lt' : v < 2 * u + 2 := by exact_mod_cast hv_lt_real
    omega
  have hcard : (Finset.Ioc u v).card ≤ u + 1 := by
    rw [Nat.card_Ioc]
    omega
  calc ∑ q ∈ Finset.Ioc u v, (1 : ℝ) / q
      ≤ ∑ _q ∈ Finset.Ioc u v, (1 : ℝ) / (u + 1 : ℕ) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqu : u + 1 ≤ q := (Finset.mem_Ioc.mp hq).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hqu)
    _ = ((Finset.Ioc u v).card : ℝ) / (u + 1 : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((u + 1 : ℕ) : ℝ) / (u + 1 : ℕ) := by gcongr
    _ = 1 := div_self (by positivity)

private lemma sum_Ioc_dyadic_inv_mul_log_sq_le {z M : ℝ} (hz : 0 < z) (hM : 1 ≤ M) (k : ℕ) :
    ∑ q ∈ Finset.Ioc ⌊(z / Real.exp M) / (2 : ℝ) ^ (k + 1)⌋₊ ⌊(z / Real.exp M) / (2 : ℝ) ^ k⌋₊,
      (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤
      4 * (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + (k : ℝ))) := by
  set T := Real.exp M
  have hT_pos : 0 < T := Real.exp_pos M
  set A := z / T
  have hAk_nn : 0 ≤ A / (2 : ℝ) ^ k := by positivity
  have hlog2_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h2 := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h2
    linarith
  have hterm : ∀ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
      (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤
        (4 / (2 * M + (k : ℝ)) ^ 2) * ((1 : ℝ) / q) := by
    intro q hq
    have hq_mem := Finset.mem_Ioc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hq_mem.1)
    have hq_le : (q : ℝ) ≤ A / (2 : ℝ) ^ k :=
      (Nat.cast_le.mpr hq_mem.2).trans (Nat.floor_le hAk_nn)
    have hzq_ge : T * (2 : ℝ) ^ k ≤ z / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      have hmul : (q : ℝ) * (T * (2 : ℝ) ^ k) ≤ (A / (2 : ℝ) ^ k) * (T * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hq_le (by positivity)
      have hsimp : (A / (2 : ℝ) ^ k) * (T * (2 : ℝ) ^ k) = z := by
        dsimp only [A]; field_simp [hT_pos.ne']
      linarith
    have hlog_ge : M + (k : ℝ) / 2 ≤ Real.log (z / (q : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hzq_ge
      rw [Real.log_mul hT_pos.ne' (by positivity), Real.log_exp, Real.log_pow] at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : (2 * M + (k : ℝ)) / 2 ≤ max 1 (Real.log (z / (q : ℝ))) :=
      le_max_of_le_right (by linarith)
    have hden_pos : 0 < (2 * M + (k : ℝ)) / 2 := by positivity
    have hsq : ((2 * M + (k : ℝ)) / 2) ^ 2 ≤ max 1 (Real.log (z / (q : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden 2
    calc (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2)
        = (1 / max 1 (Real.log (z / q)) ^ 2) * ((1 : ℝ) / q) := by ring
      _ ≤ (1 / ((2 * M + (k : ℝ)) / 2) ^ 2) * ((1 : ℝ) / q) := by gcongr
      _ = (4 / (2 * M + (k : ℝ)) ^ 2) * ((1 : ℝ) / q) := by
          field_simp [hden_pos.ne']; ring
  have hharm : ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
      (1 : ℝ) / q ≤ 1 := by
    rw [show A / (2 : ℝ) ^ (k + 1) = (A / (2 : ℝ) ^ k) / 2 by rw [pow_succ]; ring]
    exact sum_Ioc_natFloor_half_one_div_le_one hAk_nn
  have hsum_le : ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
        (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤ 4 / (2 * M + (k : ℝ)) ^ 2 := by
    calc ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
          (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2)
        ≤ ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
            (4 / (2 * M + (k : ℝ)) ^ 2) * ((1 : ℝ) / q) := Finset.sum_le_sum hterm
      _ = (4 / (2 * M + (k : ℝ)) ^ 2) *
            ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊, (1 : ℝ) / q :=
          (Finset.mul_sum ..).symm
      _ ≤ (4 / (2 * M + (k : ℝ)) ^ 2) * 1 := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 4 / (2 * M + (k : ℝ)) ^ 2 := mul_one _
  have h1 : 0 < 2 * M + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : 0 < 2 * M + (k : ℝ) := by linarith
  have htel_step : 4 / (2 * M + (k : ℝ)) ^ 2 ≤
      4 * (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + (k : ℝ))) := by
    rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one,
      show 2 * M + (k : ℝ) - (2 * M + (k : ℝ) - 1) = 1 by ring]
    have hmul : (2 * M + (k : ℝ) - 1) * (2 * M + (k : ℝ)) ≤ (2 * M + (k : ℝ)) ^ 2 := by nlinarith
    have hdiv := one_div_le_one_div_of_le (mul_pos h1 h2) hmul
    calc 4 / (2 * M + (k : ℝ)) ^ 2 = 4 * (1 / (2 * M + (k : ℝ)) ^ 2) := by ring
      _ ≤ 4 * (1 / ((2 * M + (k : ℝ) - 1) * (2 * M + (k : ℝ)))) := by gcongr
  exact hsum_le.trans htel_step

/-- Dyadic logarithmic-reciprocal bound: for $z > 0$ and $M \ge 1$ with $T = e^M$,
$\sum_{1 \le q < \lceil z / T \rceil_+} \frac{1}{q \max(1, \log(z / q))^2} \le \frac{4}{M}$. -/
theorem sum_Ico_one_div_mul_max_one_log_sq_le {z M : ℝ} (hz : 0 < z) (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Ico 1 ⌈z / Real.exp M⌉₊,
        (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤ 4 / M := by
  have hM_pos : 0 < M := by linarith
  set T := Real.exp M
  set A := z / T
  have hA_pos : 0 < A := div_pos hz (Real.exp_pos M)
  rcases le_or_gt ⌈A⌉₊ 1 with hA1 | hA1
  · rw [Finset.Ico_eq_empty (not_lt.mpr hA1), Finset.sum_empty]
    positivity
  · set N := ⌈A⌉₊ - 1
    have hN_le_fl : N ≤ ⌊A⌋₊ := Nat.le_floor (Nat.lt_ceil.mp (by omega)).le
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
    have hdiv_zero : ⌊A / (2 : ℝ) ^ K⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr hK)
    have hIco_sub : Finset.Ico 1 ⌈A⌉₊ ⊆
        (Finset.range K).biUnion
          (fun k ↦ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊) := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      have hq_le : q ≤ ⌊A⌋₊ := (show q ≤ N by omega).trans hN_le_fl
      have hq_gt : ⌊A / (2 : ℝ) ^ K⌋₊ < q := by rw [hdiv_zero]; exact hq.1
      have hex : ∀ m : ℕ, ⌊A / (2 : ℝ) ^ m⌋₊ < q → q ≤ ⌊A⌋₊ →
          ∃ k < m, ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ < q ∧ q ≤ ⌊A / (2 : ℝ) ^ k⌋₊ := by
        intro m
        induction m with
        | zero => intro h0 _; simp only [pow_zero, div_one] at h0; omega
        | succ m ih =>
          intro hm1 hA0
          rcases le_or_gt q ⌊A / (2 : ℝ) ^ m⌋₊ with hm | hm
          · exact ⟨m, Nat.lt_succ_self m, hm1, hm⟩
          · obtain ⟨k, hk, hlo, hhi⟩ := ih hm hA0
            exact ⟨k, Nat.lt_succ_of_lt hk, hlo, hhi⟩
      obtain ⟨k, hk, hlo, hhi⟩ := hex K hq_gt hq_le
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩
    have hnonneg : ∀ q : ℕ, 0 ≤ (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) := fun q ↦ by
      positivity
    have hsplit : ∑ q ∈ Finset.Ico 1 ⌈A⌉₊,
          (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤
        ∑ k ∈ Finset.range K,
          ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
            (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) := by
      calc ∑ q ∈ Finset.Ico 1 ⌈A⌉₊,
            (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2)
          ≤ ∑ q ∈ (Finset.range K).biUnion
              (fun k ↦ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊),
              (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun q _ _ ↦ hnonneg q
        _ ≤ ∑ k ∈ Finset.range K,
              ∑ q ∈ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊,
                (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) :=
            sum_biUnion_le_sum (Finset.range K)
              (fun k ↦ Finset.Ioc ⌊A / (2 : ℝ) ^ (k + 1)⌋₊ ⌊A / (2 : ℝ) ^ k⌋₊) hnonneg
    have htel : ∑ k ∈ Finset.range K,
          4 * (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + (k : ℝ))) ≤ 4 / M := by
      rw [← Finset.mul_sum]
      have hsub : ∑ k ∈ Finset.range K,
            (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + (k : ℝ))) =
          1 / (2 * M - 1) - 1 / (2 * M + (K : ℝ) - 1) := by
        have hsum_tel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (2 * M + (k : ℝ) - 1)) K
        have hcongr : ∑ k ∈ Finset.range K,
              (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + (k : ℝ))) =
            ∑ k ∈ Finset.range K,
              (1 / (2 * M + (k : ℝ) - 1) - 1 / (2 * M + ((k + 1 : ℕ) : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
        rw [hcongr, hsum_tel, Nat.cast_zero, add_zero]
      rw [hsub]
      have h2m1_pos : 0 < 2 * M - 1 := by linarith
      have hle_m : 1 / (2 * M - 1) ≤ 1 / M := one_div_le_one_div_of_le hM_pos (by linarith)
      have htail_nn : 0 ≤ 1 / (2 * M + (K : ℝ) - 1) :=
        div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) K])
      calc 4 * (1 / (2 * M - 1) - 1 / (2 * M + (K : ℝ) - 1))
          ≤ 4 * (1 / M - 0) := by linarith
        _ = 4 / M := by ring
    exact hsplit.trans
      ((Finset.sum_le_sum fun k _ ↦ sum_Ioc_dyadic_inv_mul_log_sq_le hz hM k).trans htel)

/-- Uniform logarithmic-reciprocal sum bound: for every real $x \ge 1$,
$\sum_{d=1}^{\lfloor x \rfloor_+} \frac{1}{d \max(1, \log(x / d))^2} \le 7$. -/
theorem sum_Icc_one_div_mul_max_one_log_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) ≤ 7 := by
  have hx_pos : 0 < x := by linarith
  set c := ⌈x / Real.exp 1⌉₊
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by positivity)
  rcases lt_or_ge (⌊x⌋₊ + 1) c with hsplit | hsplit
  · have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Ico 1 c := fun d hd ↦ by
      rw [Finset.mem_Icc] at hd
      exact Finset.mem_Ico.mpr ⟨hd.1, lt_of_le_of_lt hd.2 (by omega)⟩
    have hsum1 :
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) ≤
          ∑ d ∈ Finset.Ico 1 c, (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum2 := sum_Ico_one_div_mul_max_one_log_sq_le hx_pos le_rfl
    linarith
  · have hpart : Finset.Icc 1 ⌊x⌋₊ = Finset.Ico 1 c ∪ Finset.Ico c (⌊x⌋₊ + 1) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 c) (Finset.Ico c (⌊x⌋₊ + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 c (⌊x⌋₊ + 1)
    rw [hpart, Finset.sum_union hdisj]
    have hhead : ∑ d ∈ Finset.Ico 1 c, (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) ≤ 4 := by
      simpa using sum_Ico_one_div_mul_max_one_log_sq_le hx_pos le_rfl
    have htail_1div : ∑ d ∈ Finset.Ico c (⌊x⌋₊ + 1),
          (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) ≤
        ∑ d ∈ Finset.Ico c (⌊x⌋₊ + 1), (1 : ℝ) / d := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : 1 ≤ d := hc1.trans (Finset.mem_Ico.mp hd).1
        exact_mod_cast this
      have hmax1 : 1 ≤ max 1 (Real.log (x / d)) ^ 2 := by
        have := le_max_left (1 : ℝ) (Real.log (x / d))
        nlinarith
      calc (1 : ℝ) / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2)
          ≤ (1 : ℝ) / ((d : ℝ) * 1) := by gcongr
        _ = (1 : ℝ) / d := by rw [mul_one]
    have hharm : ∑ d ∈ Finset.Ico c (⌊x⌋₊ + 1), (1 : ℝ) / d ≤ 3 := by
      rcases lt_or_ge x (Real.exp 1) with hx_lt | hx_ge
      · have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hx3 : x < ((Nat.succ 2 : ℕ) : ℝ) := by norm_num; linarith
        have hfl_le2 : ⌊x⌋₊ ≤ 2 := Nat.le_of_lt_succ ((Nat.floor_lt hx_pos.le).mpr hx3)
        have hc_eq1 : c = 1 := by
          refine (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).mpr ⟨?_, ?_⟩
          · rw [Nat.sub_self, Nat.cast_zero]; positivity
          · simpa using (div_le_one (Real.exp_pos 1)).mpr hx_lt.le
        have hsub : Finset.Ico c (⌊x⌋₊ + 1) ⊆ ({1, 2} : Finset ℕ) := by
          intro d hd
          rw [Finset.mem_Ico, hc_eq1] at hd
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc ∑ d ∈ Finset.Ico c (⌊x⌋₊ + 1), (1 : ℝ) / d
            ≤ ∑ d ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ 3 := by norm_num
      · have hxa : 1 ≤ x / Real.exp 1 := (one_le_div (Real.exp_pos 1)).mpr hx_ge
        have hsub : Finset.Ico c (⌊x⌋₊ + 1) ⊆ insert ⌊x⌋₊ (Finset.Ico c ⌈x⌉₊) := by
          intro d hd
          rw [Finset.mem_Ico] at hd
          rw [Finset.mem_insert, Finset.mem_Ico]
          have hle_ceil : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hd.2) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hd.1, lt_of_lt_of_le hlt hle_ceil⟩
        have hIco_le : ∑ d ∈ Finset.Ico c ⌈x⌉₊, (1 : ℝ) / d ≤ 2 := by
          have he1 : 1 ≤ Real.exp 1 := (Real.add_one_le_exp 1).trans' (by norm_num)
          have h1 := sum_Ico_one_div_le hxa (div_le_self hx_pos.le he1)
          have hdiv : x / (x / Real.exp 1) = Real.exp 1 := by
            field_simp [hx_pos.ne']
          rw [hdiv, Real.log_exp] at h1
          linarith
        have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
        have hfl_inv : (1 : ℝ) / ⌊x⌋₊ ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hfl_pos)]
          exact_mod_cast hfl_pos
        calc ∑ d ∈ Finset.Ico c (⌊x⌋₊ + 1), (1 : ℝ) / d
            ≤ ∑ d ∈ insert ⌊x⌋₊ (Finset.Ico c ⌈x⌉₊), (1 : ℝ) / d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ (1 : ℝ) / ⌊x⌋₊ + ∑ d ∈ Finset.Ico c ⌈x⌉₊, (1 : ℝ) / d := by
              by_cases hmem : ⌊x⌋₊ ∈ Finset.Ico c ⌈x⌉₊
              · rw [Finset.insert_eq_of_mem hmem]
                linarith [show (0 : ℝ) ≤ (1 : ℝ) / ⌊x⌋₊ by positivity]
              · rw [Finset.sum_insert hmem]
          _ ≤ 1 + 2 := add_le_add hfl_inv hIco_le
          _ = 3 := by norm_num
    linarith

end Real

namespace ArithmeticFunction

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Reciprocal Convolution Regrouping and Elementary Möbius Bounds -/

/-- Reciprocal convolution regrouping: for any $f, g : \mathrm{ArithmeticFunction}\ \mathbb{R}$ and
any real cutoff $x \in \mathbb{R}$,
$\sum_{1 \le n \le \lfloor x \rfloor_+} \frac{(f * g)(n)}{n} =
\sum_{1 \le d \le \lfloor x \rfloor_+} \frac{f(d)}{d}
\sum_{1 \le m \le \lfloor x / d \rfloor_+} \frac{g(m)}{m}$. -/
theorem sum_Icc_mul_div_eq (f g : ArithmeticFunction ℝ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f * g) n / (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (f d / (d : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, g m / (m : ℝ) := by
  have h := ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum f g (fun n ↦ (n : ℝ)⁻¹) ⌊x⌋₊
  simp only [smul_eq_mul, ← div_eq_mul_inv, ← Finset.Icc_add_one_left_eq_Ioc, zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.floor_div_natCast, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- Elementary uniform bound on Möbius reciprocal sums: for every real $x \ge 1$,
$\bigl|\sum_{1 \le d \le \lfloor x \rfloor_+} \frac{\mu(d)}{d}\bigr| \le 1$. -/
theorem abs_sum_Icc_moebius_div_le_one {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d| ≤ 1 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hmei : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
    simpa only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] using
      sum_Ioc_moebius_mul_div_eq_one (R := ℝ) (Nat.pos_iff_ne_zero.mp hN1)
  have hdiff : 1 - (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d =
      -∑ d ∈ Finset.Icc 2 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
    have hid_sum : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) -
          ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * ((μ d : ℝ) / d) =
        -∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : (d : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hd).1)
      field_simp [hd0]
      ring
    have hrhs : -∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) =
        -∑ d ∈ Finset.Icc 2 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1_not : 1 ∉ Finset.Icc 2 N := by simp
      rw [hsplit, Finset.sum_insert h1_not]
      simp only [moebius_apply_one, Int.cast_one, Nat.div_one, Nat.cast_one, div_one, sub_self,
        mul_zero, zero_add]
    rw [← hmei, Finset.mul_sum, hid_sum, hrhs]
  have herr_le : |1 - (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| ≤ (N - 1 : ℝ) := by
    rw [hdiff, abs_neg]
    calc |∑ d ∈ Finset.Icc 2 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 2 N, |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 2 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hμ : |(μ d : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast abs_moebius_le_one (n := d)
          have hfl : ((N / d : ℕ) : ℝ) = (⌊(N : ℝ) / d⌋₊ : ℝ) := by
            rw [Nat.floor_div_natCast, Nat.floor_natCast]
          have hfrac_nn : 0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) := by
            rw [hfl]
            exact sub_nonneg.mpr (Nat.floor_le (by positivity))
          have hfrac_le : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
            rw [hfl]
            have hlt := Nat.lt_floor_add_one ((N : ℝ) / d)
            linarith
          rw [abs_mul, abs_of_nonneg hfrac_nn]
          exact (mul_le_mul hμ hfrac_le hfrac_nn zero_le_one).trans_eq (one_mul 1)
      _ = ((Finset.Icc 2 N).card : ℝ) := by simp
      _ = (N - 1 : ℝ) := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          ring
  have hN_mul : (N : ℝ) * |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| ≤ (N : ℝ) := by
    rw [← abs_of_pos hN_pos, ← abs_mul]
    have htri : |(N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| ≤
        |1 - (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub ((N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d) 1
      rw [abs_sub_comm] at h1
      linarith [(abs_one : |(1 : ℝ)| = 1)]
    have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_pos hN_pos
    linarith
  exact (le_div_iff₀' hN_pos).mpr hN_mul |>.trans_eq (div_self hN_pos.ne')

/-- Elementary uniform bound on log-weighted Möbius reciprocal sums: for every real $x \ge 1$,
$\bigl|\sum_{1 \le d \le \lfloor x \rfloor_+} \frac{\mu(d)}{d} \log(x / d)\bigr| \le 4$. -/
theorem abs_sum_Icc_moebius_div_mul_log_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d * Real.log (x / d)| ≤ 4 := by
  have hx_pos : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have hconv :
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m = 1 := by
    have h1 := sum_Icc_mul_div_eq (μ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ) x
    have hμζ : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
      coe_moebius_mul_coe_zeta
    rw [hμζ] at h1
    have h_one : ∑ n ∈ Finset.Icc 1 N, ((1 : ArithmeticFunction ℝ) n) / (n : ℝ) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1
        simp [hn1]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) hnot
    have h_rhs : ∑ d ∈ Finset.Icc 1 N, ((μ : ArithmeticFunction ℝ) d / (d : ℝ)) *
          ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ζ : ArithmeticFunction ℝ) m / (m : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
      simp [hm0]
    rw [← h_rhs, ← h1]
    exact h_one
  set γ := Real.eulerMascheroniConstant
  have hγ_nn : 0 ≤ γ := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hγ_lt : γ < 1 := Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have herr_term : ∀ d ∈ Finset.Icc 1 N,
      |(∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ| ≤
        2 * (d : ℝ) / x := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd_le_x : (d : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hx_pos.le)
    have hxd1 : 1 ≤ x / d := (one_le_div hd_real_pos).mpr hd_le_x
    have hxd_pos : 0 < x / d := div_pos hx_pos hd_real_pos
    set K := ⌊x / d⌋₊
    have hK1 : 1 ≤ K := Nat.floor_pos.mpr hxd1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hH_sum : ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m = (harmonic K : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    have hH_nn : 0 ≤ (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m) - Real.log K - γ := by
      have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' K
      simp only [Real.eulerMascheroniSeq', Nat.pos_iff_ne_zero.mp hK1, ↓reduceIte] at hlt
      linarith
    have hH_le : (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m) - Real.log K - γ ≤ 1 / (K : ℝ) := by
      have hK_pred : K - 1 + 1 = K := Nat.sub_add_cancel hK1
      have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (K - 1)
      simp only [Real.eulerMascheroniSeq] at hlt
      have hsucc : (harmonic K : ℝ) = (harmonic (K - 1) : ℝ) + 1 / (K : ℝ) := by
        conv_lhs => rw [← hK_pred, harmonic_succ]
        rw [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div, hK_pred]
      have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        exact_mod_cast hK_pred
      rw [hcast] at hlt
      linarith
    have hK_le_xd : (K : ℝ) ≤ x / d := Nat.floor_le (by positivity)
    have hxd_lt_K1 : x / d < (K : ℝ) + 1 := Nat.lt_floor_add_one (x / d)
    have hlog_sub_nn : 0 ≤ Real.log (x / d) - Real.log K :=
      sub_nonneg.mpr (Real.log_le_log hK_pos hK_le_xd)
    have hlog_sub_le : Real.log (x / d) - Real.log K ≤ 1 / (K : ℝ) := by
      have hdiv := Real.log_le_sub_one_of_pos (div_pos hxd_pos hK_pos)
      rw [Real.log_div hxd_pos.ne' hK_pos.ne'] at hdiv
      have hsub1 : (x / d) / (K : ℝ) - 1 ≤ 1 / (K : ℝ) := by
        rw [div_sub_one hK_pos.ne']
        exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
      exact hdiv.trans hsub1
    have hdiff_abs : |(∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m) - Real.log (x / d) - γ| ≤
        1 / (K : ℝ) := by
      have hid : (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m) - Real.log (x / d) - γ =
          ((∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / m) - Real.log K - γ) -
            (Real.log (x / d) - Real.log K) := by ring
      rw [hid, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hinvK : 1 / (K : ℝ) ≤ 2 * (d : ℝ) / x := by
      have hx_le_2Kd : x / d ≤ 2 * (K : ℝ) := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith
      rw [one_div, le_div_iff₀ hx_pos, inv_mul_le_iff₀ hK_pos]
      have hmul := mul_le_mul_of_nonneg_left hx_le_2Kd (by positivity : (0 : ℝ) ≤ d)
      have hcancel : (d : ℝ) * (x / d) = x := mul_div_cancel₀ x (by positivity)
      linarith
    exact hdiff_abs.trans hinvK
  have hdecomp : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * Real.log (x / d) =
      1 - γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d -
        ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d *
          ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ) := by
    have hid : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * Real.log (x / d) =
        (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) -
          γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d -
          ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d *
            ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hconv] at hid
    exact hid
  have hsum_err : |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d *
      ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ)| ≤ 2 := by
    calc |∑ d ∈ Finset.Icc 1 N, _|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(μ d : ℝ) / d *
            ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * (2 * (d : ℝ) / x) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          rw [abs_mul, abs_div, abs_of_pos hd_pos]
          have hμ : |(μ d : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast abs_moebius_le_one (n := d)
          exact mul_le_mul (div_le_div_of_nonneg_right hμ hd_pos.le) (herr_term d hd)
            (abs_nonneg _) (by positivity)
      _ = ∑ _d ∈ Finset.Icc 1 N, (2 / x) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          field_simp [hd_pos.ne']
      _ = (N : ℝ) * (2 / x) := by simp
      _ ≤ x * (2 / x) := mul_le_mul_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity)
      _ = 2 := mul_div_cancel₀ 2 hx_pos.ne'
  have hγ_bnd : |γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hγ_nn]
    calc γ * |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d|
        ≤ 1 * 1 :=
          mul_le_mul hγ_lt.le (abs_sum_Icc_moebius_div_le_one hx) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [hdecomp]
  calc |1 - γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d -
          ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d *
            ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ)|
      ≤ |1 - γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| +
          |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d *
            ((∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (1 : ℝ) / m) - Real.log (x / d) - γ)| :=
        abs_sub _ _
    _ ≤ (|1| + |γ * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d|) + 2 :=
        add_le_add (abs_sub _ _) hsum_err
    _ ≤ (1 + 1) + 2 := by rw [abs_one]; gcongr
    _ = 4 := by norm_num

/-! ### Abel Summation for `Λ(m) / m` and Boundedness of `∑ μ(n) log n / n` -/

private lemma hasDerivAt_neg_inv_two_mul_log_sq {c x : ℝ} (hc : 1 < c) (hx : x ∈ Set.Ici c) :
    HasDerivAt (fun t : ℝ ↦ -(2 * (Real.log t) ^ 2)⁻¹) (x⁻¹ / (Real.log x) ^ 3) x := by
  have hx_gt1 : 1 < x := hc.trans_le hx
  have hx0 : x ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have h1 := ((Real.hasDerivAt_log hx0).fun_pow 2).const_mul 2
  have h2 := (h1.inv (by positivity : 2 * (Real.log x) ^ 2 ≠ 0)).neg
  refine h2.congr_deriv ?_
  field_simp [hx0, hlog_pos.ne']
  ring

private lemma tendsto_neg_inv_two_mul_log_sq_atTop :
    Tendsto (fun t : ℝ ↦ -(2 * (Real.log t) ^ 2)⁻¹) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ 2 * (Real.log t) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop two_pos
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop)
  have h1 : Tendsto (fun t : ℝ ↦ -(2 * (Real.log t) ^ 2)⁻¹) atTop (𝓝 (-0)) :=
    (tendsto_inv_atTop_zero.comp hpow).neg
  rwa [neg_zero] at h1

private lemma integrableOn_inv_div_log_cube_Ioi {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ / (Real.log t) ^ 3) (Set.Ioi c) volume := by
  have hnonneg : ∀ t ∈ Set.Ioi c, 0 ≤ t⁻¹ / (Real.log t) ^ 3 := fun t ht ↦ by
    have ht_gt1 : 1 < t := hc.trans ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht_gt1
    positivity
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x hx ↦ hasDerivAt_neg_inv_two_mul_log_sq hc hx)
    hnonneg tendsto_neg_inv_two_mul_log_sq_atTop

private lemma integral_inv_div_log_cube_Ioi {c : ℝ} (hc : 1 < c) :
    ∫ t : ℝ in Set.Ioi c, t⁻¹ / (Real.log t) ^ 3 = (2 * (Real.log c) ^ 2)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx ↦ hasDerivAt_neg_inv_two_mul_log_sq hc hx)
    (integrableOn_inv_div_log_cube_Ioi hc) tendsto_neg_inv_two_mul_log_sq_atTop,
    zero_sub, neg_neg]

private lemma psi_mono : Monotone Chebyshev.psi := by
  intro x y hxy
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [Nat.floor_of_nonpos hx.le]
      exact Nat.zero_le _
    · exact Nat.floor_le_floor hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
    fun _ _ _ ↦ vonMangoldt_nonneg

private lemma integrableOn_psi_sub_self_div_sq {C₃ : ℝ}
    (hpsi_err : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C₃ * x / (Real.log x) ^ 3) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 1) := by
  let E : ℝ → ℝ := fun t ↦ (Chebyshev.psi t - t) / t ^ 2
  have hE_meas : Measurable E :=
    (psi_mono.measurable.sub measurable_id).div (measurable_id.pow_const 2)
  have hE_int_12 : IntegrableOn E (Set.Ioc 1 2) := by
    have hpsi_loc := TauCeti.locallyIntegrableOn_sum_Icc_natFloor (fun m ↦ vonMangoldt m) 1
    have hpsi_Icc : IntegrableOn Chebyshev.psi (Set.Icc 1 2) := by
      have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici 0 := fun _ ht ↦ le_trans zero_le_one ht.1
      refine ((hpsi_loc.mono_set hsub).integrableOn_isCompact isCompact_Icc).congr_fun
        (fun t _ ↦ ?_) measurableSet_Icc
      rw [Chebyshev.psi_eq_sum_Icc, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
        ArithmeticFunction.map_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    have hterm1 : IntegrableOn (fun t : ℝ ↦ Chebyshev.psi t / t ^ 2) (Set.Icc 1 2) := by
      have hinv : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc 1 2) :=
        (continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one ht.1).ne'
      exact (hpsi_Icc.mul_continuousOn hinv isCompact_Icc).congr_fun
        (fun t _ ↦ (div_eq_mul_inv _ _).symm) measurableSet_Icc
    have hterm2 : IntegrableOn (fun t : ℝ ↦ t / t ^ 2) (Set.Icc 1 2) :=
      (ContinuousOn.div continuousOn_id (continuousOn_pow 2)
        fun t ht ↦ by have : (1 : ℝ) ≤ t := ht.1; positivity).integrableOn_Icc
    exact ((hterm1.sub hterm2).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by dsimp [E]; ring) measurableSet_Ioc
  have hE_int_2inf : IntegrableOn E (Set.Ioi 2) := by
    refine ((integrableOn_inv_div_log_cube_Ioi (by norm_num : (1 : ℝ) < 2)).const_mul C₃).mono'
      hE_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := by linarith [le_of_lt ht]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [le_of_lt ht])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos 2)]
    calc |Chebyshev.psi t - t| / t ^ 2
        ≤ (C₃ * t / (Real.log t) ^ 3) / t ^ 2 := by gcongr; exact hpsi_err t (le_of_lt ht)
      _ = C₃ * (t⁻¹ / (Real.log t) ^ 3) := by field_simp [ht_pos.ne', hlog_pos.ne']
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact hE_int_12.union hE_int_2inf

private lemma sum_Icc_vonMangoldt_div_sub_eq
    (hE_int : IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi 1))
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m -
        (Real.log u + (1 + ∫ t : ℝ in Set.Ioi 1, (Chebyshev.psi t - t) / t ^ 2)) =
      (Chebyshev.psi u - u) / u - ∫ t : ℝ in Set.Ioi u, (Chebyshev.psi t - t) / t ^ 2 := by
  let E : ℝ → ℝ := fun t ↦ (Chebyshev.psi t - t) / t ^ 2
  have hu_pos : 0 < u := by linarith
  have hsum_cast : ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m =
      ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (m : ℝ) ^ (-1 : ℝ) * vonMangoldt m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hpsi_sum : ∀ t : ℝ, ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, vonMangoldt m = Chebyshev.psi t := fun t ↦ by
    rw [Chebyshev.psi_eq_sum_Icc, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
      ArithmeticFunction.map_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have habel := TauCeti.sum_Icc_rpow_mul_eq vonMangoldt (-1) u
  simp_rw [hpsi_sum] at habel
  rw [hsum_cast, habel, Real.rpow_neg_one, show (-1 : ℝ) - 1 = -2 by norm_num, neg_mul,
    sub_neg_eq_add, one_mul]
  have hint_inv : ∫ t in (1 : ℝ)..u, t⁻¹ = Real.log u := by
    rw [integral_inv_of_pos zero_lt_one hu_pos, div_one]
  have hint_E_int : IntervalIntegrable E volume 1 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
      (hE_int.mono_set Set.Ioc_subset_Ioi_self)
  have hint_inv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 u :=
    intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
      rw [Set.uIcc_of_le hu] at ht; linarith [ht.1]) continuousOn_id
  have hint_split : ∫ t in (1 : ℝ)..u, t ^ (-2 : ℝ) * Chebyshev.psi t =
      Real.log u + ∫ t in (1 : ℝ)..u, E t := by
    rw [← hint_inv, ← intervalIntegral.integral_add hint_inv_int hint_E_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hu] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    rw [Real.rpow_neg ht_pos.le, show (t ^ (2 : ℝ))⁻¹ = (t ^ 2)⁻¹ by norm_cast]
    dsimp only [E]; field_simp [ht_pos.ne']; ring
  have hIoi_split : ∫ t in Set.Ioi (1 : ℝ), E t =
      (∫ t in (1 : ℝ)..u, E t) + ∫ t in Set.Ioi u, E t := by
    have h1 := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hE_int.mono_set Set.Ioc_subset_Ioi_self) (hE_int.mono_set (Set.Ioi_subset_Ioi hu))
    rw [Set.Ioc_union_Ioi_eq_Ioi hu, ← intervalIntegral.integral_of_le hu] at h1
    exact h1
  have hpsi_u : u⁻¹ * Chebyshev.psi u = 1 + (Chebyshev.psi u - u) / u := by
    field_simp [hu_pos.ne']; ring
  rw [hint_split, hpsi_u, hIoi_split]
  ring

/-- Prime Number Theorem asymptotic for $\sum_{m \le u} \Lambda(m) / m$: there exist a constant
$B \in \mathbb{R}$ and $C > 0$ such that for all real $u \ge 1$,
$\bigl|\sum_{1 \le m \le \lfloor u \rfloor_+} \frac{\Lambda(m)}{m} - (\log u + B)\bigr| \le
\frac{C}{\max(1, \log u)^2}$. -/
theorem exists_abs_sum_Icc_vonMangoldt_div_sub_le :
    ∃ B : ℝ, ∃ C > 0, ∀ u : ℝ, 1 ≤ u →
      |∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m - (Real.log u + B)| ≤
        C / max 1 (Real.log u) ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hpsi_err⟩ := Chebyshev.exists_abs_psi_sub_self_le 3
  let E : ℝ → ℝ := fun t ↦ (Chebyshev.psi t - t) / t ^ 2
  have hE_int_1inf : IntegrableOn E (Set.Ioi 1) := integrableOn_psi_sub_self_div_sq hpsi_err
  set B : ℝ := 1 + ∫ t : ℝ in Set.Ioi 1, E t
  set C : ℝ := max (2 + |B|) (2 * C₃)
  refine ⟨B, C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun u hu ↦ ?_⟩
  rcases lt_or_ge u (Real.exp 1) with hu_lt | hu_ge
  · have hmax1 : max 1 (Real.log u) = 1 :=
      max_eq_left ((Real.log_le_log (by linarith) hu_lt.le).trans_eq (Real.log_exp 1))
    rw [hmax1, one_pow, div_one]
    have hfl_le2 : ⌊u⌋₊ ≤ 2 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      exact Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hsum_le : |∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m| ≤ 1 := by
      have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ ({1, 2} : Finset ℕ) := fun m hm ↦ by
        have := Finset.mem_Icc.mp hm
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hnn : ∀ m : ℕ, 0 ≤ vonMangoldt m / m :=
        fun m ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg m)
      rw [abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ hnn m)]
      calc ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m
          ≤ ∑ m ∈ ({1, 2} : Finset ℕ), vonMangoldt m / m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hnn m
        _ = vonMangoldt 2 / 2 := by
            rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), vonMangoldt_apply_one, zero_div,
              zero_add]; rfl
        _ ≤ Real.log 2 / 2 := by gcongr; exact vonMangoldt_le_log
        _ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
    have hlog_le1 : Real.log u ≤ 1 :=
      (Real.log_le_log (by linarith) hu_lt.le).trans_eq (Real.log_exp 1)
    have htri : |∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m - (Real.log u + B)| ≤
        |∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m| + |Real.log u| + |B| := by
      have h1 := abs_sub (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m) (Real.log u + B)
      have h2 := abs_add_le (Real.log u) B
      linarith
    rw [abs_of_nonneg hlog_nn] at htri
    calc |∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m - (Real.log u + B)|
        ≤ 2 + |B| := by linarith
      _ ≤ C := le_max_left _ _
  · have hu2 : 2 ≤ u := by have := Real.add_one_le_exp 1; linarith
    have hu1 : 1 < u := by linarith
    have hlog_ge1 : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hu_ge
    rw [max_eq_right hlog_ge1, sum_Icc_vonMangoldt_div_sub_eq hE_int_1inf hu]
    have hterm1 : |(Chebyshev.psi u - u) / u| ≤ C₃ / (Real.log u) ^ 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < u)]
      calc |Chebyshev.psi u - u| / u
          ≤ (C₃ * u / (Real.log u) ^ 3) / u := by gcongr; exact hpsi_err u hu2
        _ = C₃ / (Real.log u) ^ 3 := by field_simp [(by linarith : u ≠ 0)]
        _ ≤ C₃ / (Real.log u) ^ 2 :=
            div_le_div_of_nonneg_left hC₃_pos.le (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by norm_num))
    have hterm2 : |∫ t in Set.Ioi u, E t| ≤ C₃ / (2 * (Real.log u) ^ 2) := by
      have hEu_int : IntegrableOn E (Set.Ioi u) := hE_int_1inf.mono_set (Set.Ioi_subset_Ioi hu)
      have hmaj_int : IntegrableOn (fun t : ℝ ↦ C₃ * (t⁻¹ / (Real.log t) ^ 3)) (Set.Ioi u) :=
        (integrableOn_inv_div_log_cube_Ioi hu1).const_mul C₃
      calc |∫ t in Set.Ioi u, E t|
          ≤ ∫ t in Set.Ioi u, |E t| := by
            simpa only [← Real.norm_eq_abs] using norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi u, C₃ * (t⁻¹ / (Real.log t) ^ 3) := by
            refine setIntegral_mono_on hEu_int.norm hmaj_int measurableSet_Ioi fun t ht ↦ ?_
            have ht_pos : 0 < t := by linarith [hu2.trans (le_of_lt ht)]
            have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [hu2.trans (le_of_lt ht)])
            dsimp only [E]
            rw [abs_div, abs_of_pos (pow_pos ht_pos 2)]
            calc |Chebyshev.psi t - t| / t ^ 2
                ≤ (C₃ * t / (Real.log t) ^ 3) / t ^ 2 := by
                  gcongr; exact hpsi_err t (hu2.trans (le_of_lt ht))
              _ = C₃ * (t⁻¹ / (Real.log t) ^ 3) := by field_simp [ht_pos.ne', hlog_pos.ne']
        _ = C₃ * ∫ t in Set.Ioi u, t⁻¹ / (Real.log t) ^ 3 := MeasureTheory.integral_const_mul _ _
        _ = C₃ / (2 * (Real.log u) ^ 2) := by
            rw [integral_inv_div_log_cube_Ioi hu1, div_eq_mul_inv]
    calc |(Chebyshev.psi u - u) / u - ∫ t in Set.Ioi u, E t|
        ≤ |(Chebyshev.psi u - u) / u| + |∫ t in Set.Ioi u, E t| := abs_sub _ _
      _ ≤ C₃ / (Real.log u) ^ 2 + C₃ / (2 * (Real.log u) ^ 2) := add_le_add hterm1 hterm2
      _ ≤ 2 * C₃ / (Real.log u) ^ 2 := by
          have : 0 ≤ C₃ / (Real.log u) ^ 2 := by positivity
          rw [show C₃ / (2 * (Real.log u) ^ 2) = (C₃ / (Real.log u) ^ 2) / 2 by ring,
            show 2 * C₃ / (Real.log u) ^ 2 = 2 * (C₃ / (Real.log u) ^ 2) by ring]
          linarith
      _ ≤ C / (Real.log u) ^ 2 := by gcongr; exact le_max_right _ _

/-- Pointwise-logarithmic Möbius identity in `ArithmeticFunction ℝ`:
$-(\mu \cdot_{\mathrm{pt}} \log) = \mu * \Lambda$. -/
theorem neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt :
    -((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) =
      (μ : ArithmeticFunction ℝ) * vonMangoldt := by
  have hmul_zeta : ((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * ζ = -vonMangoldt := by
    ext n
    rw [coe_mul_zeta_apply]
    simp only [pmul_apply, intCoe_apply, ArithmeticFunction.log_apply, neg_apply]
    exact sum_moebius_mul_log_eq
  calc -((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log)
      = -(((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * 1) := by rw [mul_one]
    _ = -(((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) *
          ((ζ : ArithmeticFunction ℝ) * μ)) := by rw [coe_zeta_mul_coe_moebius]
    _ = -((((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * ζ) * μ) := by rw [mul_assoc]
    _ = -((-vonMangoldt) * (μ : ArithmeticFunction ℝ)) := by rw [hmul_zeta]
    _ = (μ : ArithmeticFunction ℝ) * vonMangoldt := by
        rw [mul_comm (-vonMangoldt)]; ext n; simp [ArithmeticFunction.mul_apply]

/-- Uniform boundedness of $\sum_{n \le x} \frac{\mu(n) \log n}{n}$: there exists $C > 0$ such
that for every real $x \ge 1$,
$\bigl|\sum_{1 \le n \le \lfloor x \rfloor_+} \frac{\mu(n) \log n}{n}\bigr| \le C$. -/
theorem exists_abs_sum_Icc_moebius_mul_log_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * Real.log n / n| ≤ C := by
  obtain ⟨B, C_Λ, hC_Λ, hΛ⟩ := exists_abs_sum_Icc_vonMangoldt_div_sub_le
  set C := 4 + |B| + 7 * C_Λ
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hid_neg : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log n / n =
      -∑ n ∈ Finset.Icc 1 N, ((μ : ArithmeticFunction ℝ) * vonMangoldt) n / (n : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpt := DFunLike.congr_fun neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt n
    simp only [neg_apply, pmul_apply, intCoe_apply, ArithmeticFunction.log_apply] at hpt
    rw [← hpt, neg_div, neg_neg]
  rw [hid_neg, abs_neg, sum_Icc_mul_div_eq]
  let R : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, vonMangoldt m / m - (Real.log u + B)
  have hdecomp : ∑ d ∈ Finset.Icc 1 N, ((μ : ArithmeticFunction ℝ) d / (d : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, vonMangoldt m / m =
      (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * Real.log (x / d)) +
        B * (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d) +
        ∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / d) * R (x / d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [R]
    simp only [intCoe_apply]
    ring
  rw [hdecomp]
  have h1 := abs_sum_Icc_moebius_div_mul_log_div_le hx
  have h2 : |B * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| ≤ |B| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_sum_Icc_moebius_div_le_one hx) (abs_nonneg B)
  have h3 : |∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / d) * R (x / d)| ≤ 7 * C_Λ := by
    calc |∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / d) * R (x / d)|
        ≤ ∑ d ∈ Finset.Icc 1 N, |((μ d : ℝ) / d) * R (x / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, C_Λ * (1 / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hd_le_x : (d : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hx_pos.le)
          have hxd1 : 1 ≤ x / d := (one_le_div hd_pos).mpr hd_le_x
          have hμ : |(μ d : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast abs_moebius_le_one (n := d)
          rw [abs_mul, abs_div, abs_of_pos hd_pos]
          calc |(μ d : ℝ)| / d * |R (x / d)|
              ≤ (1 / d) * (C_Λ / max 1 (Real.log (x / d)) ^ 2) :=
                mul_le_mul (div_le_div_of_nonneg_right hμ hd_pos.le) (hΛ (x / d) hxd1)
                  (abs_nonneg _) (by positivity)
            _ = C_Λ * (1 / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2)) := by ring
      _ = C_Λ * ∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * max 1 (Real.log (x / d)) ^ 2) :=
          (Finset.mul_sum ..).symm
      _ ≤ C_Λ * 7 := mul_le_mul_of_nonneg_left (Real.sum_Icc_one_div_mul_max_one_log_sq_le hx)
          hC_Λ.le
      _ = 7 * C_Λ := mul_comm _ _
  have htri : |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * Real.log (x / d) +
        B * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d +
        ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * R (x / d)| ≤
      |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * Real.log (x / d)| +
        |B * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d| +
        |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / d * R (x / d)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-! ### Logarithmic Decay and Convergence for Möbius and Liouville Reciprocal Sums -/

/-- Prime-Number-Theorem logarithmic decay for Möbius reciprocal partial sums over
`Finset.Icc 1 ⌊x⌋₊`: there exists $C > 0$ such that for all real $x \ge 1$,
$\bigl|\sum_{1 \le d \le \lfloor x \rfloor_+} \frac{\mu(d)}{d}\bigr| \le
\frac{C}{\max(1, \log x)}$. -/
theorem exists_abs_sum_Icc_moebius_div_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d| ≤ C / max 1 (Real.log x) := by
  obtain ⟨C₁, hC₁, hlog_bd⟩ := exists_abs_sum_Icc_moebius_mul_log_div_le
  set C := 4 + C₁
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  rcases lt_or_ge x (Real.exp 1) with hx_lt | hx_ge
  · have hmax1 : max 1 (Real.log x) = 1 :=
      max_eq_left ((Real.log_le_log (by linarith) hx_lt.le).trans_eq (Real.log_exp 1))
    rw [hmax1, div_one]
    exact (abs_sum_Icc_moebius_div_le_one hx).trans (by linarith)
  · have hx_pos : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx_ge
    have hmax : max 1 (Real.log x) = Real.log x := max_eq_right hlog1
    rw [hmax, le_div_iff₀ (by linarith)]
    have hid : Real.log x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d =
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d * Real.log (x / d) +
          ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) * Real.log d / d := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      rw [Real.log_div hx_pos.ne' hd_pos.ne']
      ring
    rw [mul_comm, ← abs_of_pos (by linarith : 0 < Real.log x), ← abs_mul, hid]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_Icc_moebius_div_mul_log_div_le hx)
      (hlog_bd x hx))

private lemma sum_Ico_div_log_of_Icc {f : ℕ → ℝ}
    (hIcc : ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)| ≤ C / max 1 (Real.log x)) :
    ∃ C > 0, ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Ico 1 ⌈y⌉₊, f n / (n : ℝ)| ≤ C / max 1 (Real.log y) := by
  obtain ⟨C₀, hC₀, hbd⟩ := hIcc
  refine ⟨max 2 (2 * C₀), by positivity, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · simp
  · have hy2 : 2 ≤ ⌈y⌉₊ := by
      have hy_cast : ((1 : ℕ) : ℝ) < y := by simpa using hy_gt
      have hceil : 1 < ⌈y⌉₊ := Nat.lt_ceil.mpr hy_cast
      omega
    set M := ⌈y⌉₊ - 1
    have hM1 : 1 ≤ M := by omega
    have hIco_eq : Finset.Ico 1 ⌈y⌉₊ = Finset.Icc 1 M := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco_eq, show M = ⌊(M : ℝ)⌋₊ from (Nat.floor_natCast M).symm]
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hy_le_2M : y ≤ 2 * (M : ℝ) := by
      have hy_le_ceil : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
      have hceil_eq : (⌈y⌉₊ : ℝ) = (M : ℝ) + 1 := by
        rw [show ⌈y⌉₊ = M + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith
    have hmax_le : max 1 (Real.log y) ≤ 2 * max 1 (Real.log (M : ℝ)) := by
      rcases lt_or_ge y 4 with hy4 | hy4
      · have hlog4 : Real.log y < 2 := by
          have h4e : (4 : ℝ) < Real.exp 2 := by
            have := Real.exp_one_gt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith
          have hlt := Real.log_lt_log (by linarith) (hy4.trans h4e)
          rwa [Real.log_exp] at hlt
        have h1 : max 1 (Real.log y) ≤ 2 := max_le (by norm_num) hlog4.le
        have h2 : (1 : ℝ) ≤ max 1 (Real.log (M : ℝ)) := le_max_left _ _
        linarith
      · have hlog2_le : Real.log 2 ≤ Real.log y / 2 := by
          have h1 := Real.log_le_log (by norm_num) hy4
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
          linarith
        have hy_div_2 : Real.log y / 2 ≤ Real.log (M : ℝ) := by
          have hdiv_le : y / 2 ≤ (M : ℝ) := by linarith
          calc Real.log y / 2 = Real.log y - Real.log y / 2 := by ring
            _ ≤ Real.log y - Real.log 2 := by linarith
            _ = Real.log (y / 2) := (Real.log_div (by linarith) two_ne_zero).symm
            _ ≤ Real.log (M : ℝ) := Real.log_le_log (by linarith) hdiv_le
        exact max_le (by linarith [le_max_left (1 : ℝ) (Real.log (M : ℝ))])
          (by linarith [le_max_right (1 : ℝ) (Real.log (M : ℝ))])
    have hdiv_le : (2 * C₀) / (2 * max 1 (Real.log (M : ℝ))) ≤
        (2 * C₀) / max 1 (Real.log y) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    calc |∑ n ∈ Finset.Icc 1 ⌊(M : ℝ)⌋₊, f n / (n : ℝ)|
        ≤ C₀ / max 1 (Real.log (M : ℝ)) := hbd (M : ℝ) hM_real
      _ = (2 * C₀) / (2 * max 1 (Real.log (M : ℝ))) := by ring
      _ ≤ (2 * C₀) / max 1 (Real.log y) := hdiv_le
      _ ≤ max 2 (2 * C₀) / max 1 (Real.log y) := by
          gcongr
          exact le_max_right _ _

/-- Prime-Number-Theorem logarithmic decay for Möbius reciprocal partial sums over strict
`Finset.Ico 1 ⌈y⌉₊`: there exists $C > 0$ such that for all real $y \ge 1$,
$\bigl|\sum_{1 \le d < y} \frac{\mu(d)}{d}\bigr| \le \frac{C}{\max(1, \log y)}$. -/
theorem exists_abs_sum_Ico_moebius_div_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |∑ d ∈ Finset.Ico 1 ⌈y⌉₊, (μ d : ℝ) / d| ≤ C / max 1 (Real.log y) :=
  sum_Ico_div_log_of_Icc exists_abs_sum_Icc_moebius_div_le_div_log

private lemma sum_Icc_one_div_sq_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hK1, Finset.sum_insert (by simp)]
    have htail : ∑ m ∈ Finset.Icc 2 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 - 1 / (K : ℝ) := by
      have hstep : ∀ m ∈ Finset.Icc 2 K,
          (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
          have : 1 ≤ m - 1 := by omega
          exact_mod_cast this
        have hmul_pos : 0 < ((m : ℝ) - 1) * (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hmm1_pos
          exact mul_pos hmm1_pos hm_pos
        rw [div_sub_div _ _ hmm1_pos.ne' hm_pos.ne', one_mul, mul_one,
          Nat.cast_sub (by omega), Nat.cast_one, sub_sub_cancel]
        exact one_div_le_one_div_of_le hmul_pos (by nlinarith)
      calc ∑ m ∈ Finset.Icc 2 K, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Icc 2 K, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = ∑ k ∈ Finset.Ico 1 K, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
            · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
            · intro k hk
              rw [Finset.mem_Ico] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
            · intro m hm; rw [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by omega]
        _ = 1 / ((1 : ℕ) : ℝ) - 1 / (K : ℝ) :=
            sum_Ico_sub_real (fun k : ℕ ↦ 1 / (k : ℝ)) hK1
        _ = 1 - 1 / (K : ℝ) := by simp
    have hK_nn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    simp only [Nat.cast_one, one_pow, div_one]
    linarith

private lemma sum_Icc_liouville_div_eq_sum_sq {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ) / n =
      ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (1 / (m : ℝ) ^ 2) *
        ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d := by
  have hliou_conv : (liouville : ArithmeticFunction ℝ) =
      (isSquareIndicator : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ) := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f : ArithmeticFunction ℝ))
      isSquareIndicator_mul_moebius
    simpa only [intCoe_mul, natCoe_apply, coe_coe] using h.symm
  have hsum_cast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ) / n =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((isSquareIndicator k : ℝ) / k) *
        ∑ d ∈ Finset.Icc 1 ⌊x / k⌋₊, (μ d : ℝ) / d := by
    have h1 := sum_Icc_mul_div_eq (isSquareIndicator : ArithmeticFunction ℝ)
      (μ : ArithmeticFunction ℝ) x
    rw [← hliou_conv] at h1
    simpa [intCoe_apply, natCoe_apply] using h1
  rw [hsum_cast]
  have hfilter : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((isSquareIndicator k : ℝ) / k) *
        ∑ d ∈ Finset.Icc 1 ⌊x / k⌋₊, (μ d : ℝ) / d =
      ∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsSquare, (1 / (k : ℝ)) *
        ∑ d ∈ Finset.Icc 1 ⌊x / k⌋₊, (μ d : ℝ) / d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [isSquareIndicator_apply_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)]
    split_ifs <;> simp
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun m _ ↦ m ^ 2) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hm_mem := Finset.mem_Icc.mp hm
    have hm2_le : (m : ℝ) ^ 2 ≤ x := by
      have hm_le : (m : ℝ) ≤ Real.sqrt x :=
        (Nat.cast_le.mpr hm_mem.2).trans (Nat.floor_le (Real.sqrt_nonneg x))
      calc (m : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
        _ = x := Real.sq_sqrt hx.le
    exact ⟨⟨one_le_pow₀ hm_mem.1, Nat.le_floor (by exact_mod_cast hm2_le)⟩, ⟨m, by ring⟩⟩
  · exact fun m₁ _ m₂ _ h ↦ (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkx⟩, ⟨m, rfl⟩⟩ := hk
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hk1
      · exact Nat.one_le_iff_ne_zero.mpr hm0
    have hm_le : (m : ℝ) ≤ Real.sqrt x := by
      have hm2_le : ((m * m : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hkx).trans (Nat.floor_le hx.le)
      rw [Nat.cast_mul, ← sq] at hm2_le
      exact Real.le_sqrt_of_sq_le hm2_le
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_le⟩, by ring⟩
  · intro m _; push_cast; rfl

private lemma sum_Ioc_one_div_sq_le_inv {K S : ℕ} (hK1 : 1 ≤ K) (hKS : K ≤ S) :
    ∑ m ∈ Finset.Ioc K S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hstep : ∀ m ∈ Finset.Ioc K S,
      (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : 2 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt hK1 (Finset.mem_Ioc.mp hm).1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      exact_mod_cast this
    have hmul_pos : 0 < ((m : ℝ) - 1) * (m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hmm1_pos
      exact mul_pos hmm1_pos hm_pos
    rw [div_sub_div _ _ hmm1_pos.ne' hm_pos.ne', one_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one, sub_sub_cancel]
    exact one_div_le_one_div_of_le hmul_pos (by nlinarith)
  calc ∑ m ∈ Finset.Ioc K S, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ioc K S, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := Finset.sum_le_sum hstep
    _ = ∑ k ∈ Finset.Ico K S, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Ico]; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ioc] at hm₁ hm₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro m hm; rw [Finset.mem_Ioc] at hm; rw [show m - 1 + 1 = m by omega]
    _ = 1 / (K : ℝ) - 1 / (S : ℝ) := sum_Ico_sub_real (fun k : ℕ ↦ 1 / (k : ℝ)) hKS
    _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]

/-- Prime-Number-Theorem logarithmic decay for Liouville reciprocal partial sums over
`Finset.Icc 1 ⌊x⌋₊`: there exists $C > 0$ such that for all real $x \ge 1$,
$\bigl|\sum_{1 \le n \le \lfloor x \rfloor_+} \frac{\lambda(n)}{n}\bigr| \le
\frac{C}{\max(1, \log x)}$. -/
theorem exists_abs_sum_Icc_liouville_div_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ) / n| ≤ C / max 1 (Real.log x) := by
  obtain ⟨C_μ, hC_μ, hμ_bd⟩ := exists_abs_sum_Icc_moebius_div_le_div_log
  set C := max 2 (4 * C_μ + 8)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set S_rt := ⌊Real.sqrt x⌋₊
  rw [sum_Icc_liouville_div_eq_sum_sq hx_pos]
  rcases lt_or_ge x (Real.exp 1) with hx_lt | hx_ge
  · have hmax1 : max 1 (Real.log x) = 1 :=
      max_eq_left ((Real.log_le_log hx_pos hx_lt.le).trans_eq (Real.log_exp 1))
    rw [hmax1, div_one]
    calc |∑ m ∈ Finset.Icc 1 S_rt, (1 / (m : ℝ) ^ 2) *
            ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d|
        ≤ ∑ m ∈ Finset.Icc 1 S_rt, |(1 / (m : ℝ) ^ 2) *
            ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 S_rt, (1 / (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_mem := Finset.mem_Icc.mp hm
          have hm2_le : (m : ℝ) ^ 2 ≤ x := by
            have := (Nat.cast_le.mpr hm_mem.2).trans (Nat.floor_le (Real.sqrt_nonneg x))
            calc (m : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg m) this 2
              _ = x := Real.sq_sqrt hx_pos.le
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_mem.1
          have hxm1 : 1 ≤ x / (m : ℝ) ^ 2 := (one_le_div (pow_pos hm_pos 2)).mpr hm2_le
          rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hm_pos 2))]
          simpa using
            mul_le_mul_of_nonneg_left (abs_sum_Icc_moebius_div_le_one hxm1) (by positivity)
      _ ≤ 2 := sum_Icc_one_div_sq_le_two S_rt
      _ ≤ C := le_max_left _ _
  · have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx_ge
    rw [max_eq_right hlog1]
    set u := Real.sqrt (Real.sqrt x)
    have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)
    have hu_pos : 0 < u := by linarith
    set K := ⌊u⌋₊
    have hK1 : 1 ≤ K := Nat.floor_pos.mpr hu1
    have hK_le_rt : K ≤ S_rt := Nat.floor_mono <| by
      have hrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
      exact Real.sqrt_le_sqrt (by nlinarith [Real.mul_self_sqrt hx_pos.le])
    have hpart : Finset.Icc 1 S_rt = Finset.Icc 1 K ∪ Finset.Ioc K S_rt := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K S_rt) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁; rw [Finset.mem_Ioc] at hm₂; omega
    rw [hpart, Finset.sum_union hdisj]
    have hhead : |∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ) ^ 2) *
          ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d| ≤
        (4 * C_μ) / Real.log x := by
      calc |∑ m ∈ Finset.Icc 1 K, _|
          ≤ ∑ m ∈ Finset.Icc 1 K, |(1 / (m : ℝ) ^ 2) *
              ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 K, ((2 * C_μ) / Real.log x) * (1 / (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_mem := Finset.mem_Icc.mp hm
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_mem.1
            have hm_le_u : (m : ℝ) ≤ u := (Nat.cast_le.mpr hm_mem.2).trans (Nat.floor_le hu_pos.le)
            have hm2_le_rt : (m : ℝ) ^ 2 ≤ Real.sqrt x := by
              calc (m : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hm_pos.le hm_le_u 2
                _ = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
            have hxm_ge : Real.sqrt x ≤ x / (m : ℝ) ^ 2 := by
              rw [le_div_iff₀ (pow_pos hm_pos 2)]
              calc Real.sqrt x * (m : ℝ) ^ 2 ≤ Real.sqrt x * Real.sqrt x :=
                    mul_le_mul_of_nonneg_left hm2_le_rt (Real.sqrt_nonneg x)
                _ = x := Real.mul_self_sqrt hx_pos.le
            have hlog_ge : Real.log x / 2 ≤ Real.log (x / (m : ℝ) ^ 2) := by
              rw [← Real.log_sqrt hx_pos.le]
              exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hxm_ge
            rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hm_pos 2))]
            have hbd_m := (hμ_bd (x / (m : ℝ) ^ 2) ((Real.one_le_sqrt.mpr hx).trans hxm_ge)).trans
              (div_le_div_of_nonneg_left hC_μ.le (by linarith) (le_max_of_le_right hlog_ge))
            rw [show C_μ / (Real.log x / 2) = (2 * C_μ) / Real.log x by ring] at hbd_m
            rw [mul_comm ((2 * C_μ) / Real.log x)]
            exact mul_le_mul_of_nonneg_left hbd_m (by positivity)
        _ = ((2 * C_μ) / Real.log x) * ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ) ^ 2) :=
            (Finset.mul_sum ..).symm
        _ ≤ ((2 * C_μ) / Real.log x) * 2 :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two K) (by positivity)
        _ = (4 * C_μ) / Real.log x := by ring
    have htail : |∑ m ∈ Finset.Ioc K S_rt, (1 / (m : ℝ) ^ 2) *
          ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d| ≤ 8 / Real.log x := by
      have hlog_u : Real.log x ≤ 4 * u := by
        have hsq2 : u ^ 4 = x := by
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
            _ = x := Real.sq_sqrt hx_pos.le
        have h1 : Real.log x = 4 * Real.log u := by rw [← hsq2, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hK_ge : u ≤ 2 * (K : ℝ) := by
        have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith [Nat.lt_floor_add_one u]
      have h1K_le : 1 / (K : ℝ) ≤ 8 / Real.log x := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
        calc 1 / (K : ℝ) ≤ 2 / u := by rw [div_le_div_iff₀ hK_pos hu_pos]; nlinarith
          _ ≤ 8 / Real.log x := by rw [div_le_div_iff₀ hu_pos (by linarith)]; linarith
      calc |∑ m ∈ Finset.Ioc K S_rt, _|
          ≤ ∑ m ∈ Finset.Ioc K S_rt, |(1 / (m : ℝ) ^ 2) *
              ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ) ^ 2⌋₊, (μ d : ℝ) / d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc K S_rt, (1 / (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_mem := Finset.mem_Ioc.mp hm
            have hm2_le : (m : ℝ) ^ 2 ≤ x := by
              have := (Nat.cast_le.mpr hm_mem.2).trans (Nat.floor_le (Real.sqrt_nonneg x))
              calc (m : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg m) this 2
                _ = x := Real.sq_sqrt hx_pos.le
            have hm_pos : (0 : ℝ) < (m : ℝ) := by
              exact_mod_cast hK1.trans hm_mem.1.le
            have hxm1 : 1 ≤ x / (m : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hm2_le
            rw [abs_mul, abs_of_pos (by positivity)]
            simpa using
              mul_le_mul_of_nonneg_left (abs_sum_Icc_moebius_div_le_one hxm1) (by positivity)
        _ ≤ 1 / (K : ℝ) := sum_Ioc_one_div_sq_le_inv hK1 hK_le_rt
        _ ≤ 8 / Real.log x := h1K_le
    calc |∑ m ∈ Finset.Icc 1 K, _ + ∑ m ∈ Finset.Ioc K S_rt, _|
        ≤ |∑ m ∈ Finset.Icc 1 K, _| + |∑ m ∈ Finset.Ioc K S_rt, _| := abs_add_le _ _
      _ ≤ (4 * C_μ) / Real.log x + 8 / Real.log x := add_le_add hhead htail
      _ = (4 * C_μ + 8) / Real.log x := by ring
      _ ≤ C / Real.log x := by gcongr; exact le_max_right _ _

/-- Prime-Number-Theorem logarithmic decay for Liouville reciprocal partial sums over strict
`Finset.Ico 1 ⌈y⌉₊`: there exists $C > 0$ such that for all real $y \ge 1$,
$\bigl|\sum_{1 \le d < y} \frac{\lambda(d)}{d}\bigr| \le \frac{C}{\max(1, \log y)}$. -/
theorem exists_abs_sum_Ico_liouville_div_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |∑ d ∈ Finset.Ico 1 ⌈y⌉₊, (liouville d : ℝ) / d| ≤ C / max 1 (Real.log y) :=
  sum_Ico_div_log_of_Icc exists_abs_sum_Icc_liouville_div_le_div_log

private lemma tendsto_zero_of_abs_le_const_div_log {F : ℝ → ℝ}
    (hF : ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |F x| ≤ C / max 1 (Real.log x)) :
    Tendsto F atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := hF
  have hlim : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 ≤ x :=
    (le_of_lt (by linarith [Real.add_one_le_exp 1] : (1 : ℝ) < Real.exp 1)).trans hx
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  rw [Real.norm_eq_abs]
  simpa only [max_eq_right hlog1] using hbd x hx1

/-- Convergence of the Möbius reciprocal partial sums to $0$:
$\lim_{x \to \infty} \sum_{1 \le d \le \lfloor x \rfloor_+} \frac{\mu(d)}{d} = 0$. -/
theorem tendsto_sum_Icc_moebius_div_atTop :
    Tendsto (fun x : ℝ ↦ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / d) atTop (𝓝 0) :=
  tendsto_zero_of_abs_le_const_div_log exists_abs_sum_Icc_moebius_div_le_div_log

/-- Convergence of the strict Möbius reciprocal partial sums to $0$:
$\lim_{y \to \infty} \sum_{1 \le d < y} \frac{\mu(d)}{d} = 0$. -/
theorem tendsto_sum_Ico_moebius_div_atTop :
    Tendsto (fun y : ℝ ↦ ∑ d ∈ Finset.Ico 1 ⌈y⌉₊, (μ d : ℝ) / d) atTop (𝓝 0) :=
  tendsto_zero_of_abs_le_const_div_log exists_abs_sum_Ico_moebius_div_le_div_log

/-- Convergence of the Liouville reciprocal partial sums to $0$:
$\lim_{x \to \infty} \sum_{1 \le n \le \lfloor x \rfloor_+} \frac{\lambda(n)}{n} = 0$. -/
theorem tendsto_sum_Icc_liouville_div_atTop :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ) / n) atTop (𝓝 0) :=
  tendsto_zero_of_abs_le_const_div_log exists_abs_sum_Icc_liouville_div_le_div_log

/-- Convergence of the strict Liouville reciprocal partial sums to $0$:
$\lim_{y \to \infty} \sum_{1 \le d < y} \frac{\lambda(d)}{d} = 0$. -/
theorem tendsto_sum_Ico_liouville_div_atTop :
    Tendsto (fun y : ℝ ↦ ∑ d ∈ Finset.Ico 1 ⌈y⌉₊, (liouville d : ℝ) / d) atTop (𝓝 0) :=
  tendsto_zero_of_abs_le_const_div_log exists_abs_sum_Ico_liouville_div_le_div_log

end ArithmeticFunction
