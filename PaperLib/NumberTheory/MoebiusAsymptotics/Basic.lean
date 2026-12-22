module

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Mertens Asymptotics and Euler's Conditional Reciprocal Möbius Series

This module establishes the classical de la Vallée Poussin asymptotic bounds for the canonical
Mertens summatory function `PaperLib.ArithmeticFunction.mertens`
($M(x) = \sum_{1 \le n \le x} \mu(n)$) and deduces Euler's conditional series convergence
$\sum_{n=1}^{\infty} \mu(n)/n = 0$ with arbitrary polylogarithmic tail decay:

1. **Reciprocal Möbius partial sums**: defines `ArithmeticFunction.moebiusRecipPartialSum`
   together with unfolding, base values, and successor recursion (`moebiusRecipPartialSum 1 = 1`),
   reusing `PaperLib.ArithmeticFunction.mertens` from
   `PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic`.
2. **Bounded-function truncated Perron error**: proves `exists_perron_bounded_error_log`, giving an
   $O(y \log y / T)$ truncation bound at $y = N + 1 / 2$ and $c = 1 + 1 / \log y$ for any
   sequence $f : \mathbb{N} \to \mathbb{C}$ with $\lVert f(n) \rVert \le 1$.
3. **Logarithmic upper bound for $\zeta(s)^{-1}$ on the zero-free strip**: proves
   `exists_inv_riemannZeta_zeroFree_bound` via Landau's local log-derivative decomposition on a
   constant-radius disk of radius $1 / 2$ centered at $(1 + 1/16) + i t$, yielding
   $\lVert \zeta(s)^{-1} \rVert \ll \log(\lvert \mathrm{Im}(s) \rvert + 4) + 2$ inside the
   zero-free region (away from $s = 1$).
4. **Mertens asymptotic bounds**: shifts the truncated Perron contour into the zero-free strip
   to prove `exists_mertens_exp_bound`
   ($\lvert M(x) \rvert \le C\,x\,\exp(-c\sqrt{\log x})$) and `exists_mertens_poly_bound`
   ($\lvert M(x) \rvert \le C\,x / (\log x)^A$).
5. **Euler / PNT conditional series and tail decay**: uses the Cauchy condensation test for
   $\sum (n (\log n)^2)^{-1}$, discrete Abel summation for $\sum_{n \le N} \mu(n) n^{-\sigma}$
   on $\sigma \in [1, 2]$, dominated convergence as $\sigma \to 1^+$, and tail estimation to prove
   `tendsto_moebiusRecipPartialSum` ($\sum_{n=1}^{\infty} \mu(n) / n = 0$) and
   `exists_moebiusRecipPartialSum_poly_bound`
   ($\lvert \sum_{n=1}^N \mu(n) / n \rvert \le C / (\log N)^A$).

## Main declarations

- `ArithmeticFunction.moebiusRecipPartialSum`, `ArithmeticFunction.moebiusRecipPartialSum_def`,
  `ArithmeticFunction.moebiusRecipPartialSum_zero`,
  `ArithmeticFunction.moebiusRecipPartialSum_one`,
  `ArithmeticFunction.moebiusRecipPartialSum_succ`: partial sums of $\sum \mu(n) / n$.
- `ArithmeticFunction.exists_perron_bounded_error_log`: truncated Perron error $O(y \log y / T)$
  for uniformly bounded sequences.
- `ArithmeticFunction.exists_inv_riemannZeta_zeroFree_bound`,
  `ArithmeticFunction.exists_norm_inv_riemannZeta_zeroFree_bound`: $O(\log(\lvert t \rvert + 4))$
  bound for $\lVert (s - 1)\,\zeta_1(s)^{-1} \rVert$ and $\lVert \zeta(s)^{-1} \rVert$ in the
  zero-free region.
- `ArithmeticFunction.exists_mertens_exp_bound`,
  `ArithmeticFunction.exists_mertens_poly_bound`: de la Vallée Poussin exponential and
  polylogarithmic Mertens bounds on canonical `PaperLib.ArithmeticFunction.mertens`.
- `ArithmeticFunction.summable_one_div_mul_log_sq`,
  `ArithmeticFunction.exists_moebiusRecipPartialSum_poly_bound`,
  `ArithmeticFunction.tendsto_moebiusRecipPartialSum`,
  `ArithmeticFunction.tendsto_sum_Icc_moebius_div`: Euler's conditional series limit
  $\sum_{n=1}^{\infty} \mu(n) / n = 0$ and polylogarithmic tail decay.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

open PaperLib.ArithmeticFunction

/-! ### Section 1: Reciprocal Möbius Partial Sums -/

/-- Partial sums $\sum_{n=1}^{N} \mu(n) / n$ of the reciprocal Möbius series. -/
noncomputable def moebiusRecipPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) / (n : ℝ)

/-- Definitional unfolding of `ArithmeticFunction.moebiusRecipPartialSum`. -/
theorem moebiusRecipPartialSum_def (N : ℕ) :
    moebiusRecipPartialSum N = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) / (n : ℝ) := rfl

/-- At $N = 0$, `moebiusRecipPartialSum 0 = 0`. -/
@[simp, grind =]
theorem moebiusRecipPartialSum_zero : moebiusRecipPartialSum 0 = 0 := by
  rw [moebiusRecipPartialSum_def]; simp

/-- Concrete witness: `moebiusRecipPartialSum 1 = 1`. -/
@[simp, grind =]
theorem moebiusRecipPartialSum_one : moebiusRecipPartialSum 1 = 1 := by
  rw [moebiusRecipPartialSum_def, Finset.Icc_self, Finset.sum_singleton, moebius_apply_one]
  norm_num

/-- Step recurrence for `moebiusRecipPartialSum`. -/
@[grind =]
theorem moebiusRecipPartialSum_succ (N : ℕ) :
    moebiusRecipPartialSum (N + 1) =
      moebiusRecipPartialSum N + (moebius (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [moebiusRecipPartialSum_def, moebiusRecipPartialSum_def,
    Finset.sum_Icc_succ_top (Nat.succ_pos N)]

/-! ### Section 2: Bounded-Function Truncated Perron Error -/

private lemma abs_log_div_ge_of_near {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht_hi : t < 2 * y) :
    |t - y| / (2 * y) ≤ |Real.log (y / t)| := by
  by_cases hty : t ≤ y
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy ht)
    rw [inv_div] at h1
    rw [abs_of_nonneg (Real.log_nonneg ((one_le_div ht).mpr hty)),
      abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    have h2 : (y - t) / (2 * y) ≤ (y - t) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    rw [show (y - t) / y = 1 - t / y by field_simp] at h2; linarith
  · push Not at hty
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht hy)
    rw [inv_div] at h1
    have hlog_neg : Real.log (y / t) = -Real.log (t / y) := by
      rw [Real.log_div hy.ne' ht.ne', Real.log_div ht.ne' hy.ne']; ring
    rw [hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hty.le)),
      abs_of_pos (sub_pos.mpr hty)]
    have h2 : (t - y) / (2 * y) ≤ (t - y) / t :=
      div_le_div_of_nonneg_left (by linarith) ht ht_hi.le
    rw [show (t - y) / t = 1 - y / t by field_simp] at h2; linarith

private lemma sum_near_inv_sub_half_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hunion : Finset.Icc 1 (2 * N + 1) =
      Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤ 2 * (harmonic N : ℝ) :=
    calc ∑ n ∈ Finset.Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
            rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hn).2; omega),
              Nat.cast_add, Nat.cast_one]
          have hnle : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
          rw [abs_of_neg (by linarith), neg_sub, hcast,
            show (2 : ℝ) * ((N : ℝ) + 1 - n)⁻¹ = (((N : ℝ) + 1 - n) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, ((N + 1 - n : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
          congr 1; refine Finset.sum_nbij (fun n ↦ N + 1 - n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro a ha b hb heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨N + 1 - k,
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hright : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      2 * (harmonic (N + 1) : ℝ) :=
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (2 : ℝ) * ((n - N : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) :=
            Nat.cast_sub (by have := (Finset.mem_Icc.mp hn).1; omega)
          have hnge : (N : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [abs_of_pos (by linarith), hcast,
            show (2 : ℝ) * ((n : ℝ) - N)⁻¹ = (((n : ℝ) - N) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), ((n - N : ℕ) : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ)⁻¹ := by
          congr 1; refine Finset.sum_nbij (fun n ↦ n - N) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro a ha b hb heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨N + k,
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic (N + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hh1 : (harmonic N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < N) (by linarith : (N : ℝ) ≤ N + 1)
    linarith [harmonic_le_one_add_log N]
  have hh2 : (harmonic (N + 1) : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (N + 1)
  linarith

/-- Truncated Perron error bound at `y = N + 1 / 2` and `c = 1 + 1 / log y` for any uniformly
bounded sequence `f : ℕ → ℂ` (`∀ n, ‖f n‖ ≤ 1`), saving a factor of `log y` over the von
Mangoldt bound. -/
theorem exists_perron_bounded_error_log :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ),
      3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Finset.Icc 1 N, f n‖ ≤
        C_p * y * Real.log y / T := by
  refine ⟨50, by norm_num, fun N T f hN hT hf ↦ ?_⟩
  dsimp only
  let y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    have h2 : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  let c : ℝ := 1 + 1 / Real.log y
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogy_pos]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogy_gt1.le
    dsimp only [c]; linarith
  have hy_ne_nat : ∀ n : ℕ, y ≠ (n : ℝ) := fun n hyn ↦ by
    have : (2 * N + 1 : ℕ) = 2 * n := by
      exact_mod_cast (by push_cast; dsimp only [y] at hyn; linarith :
        ((2 * N + 1 : ℕ) : ℝ) = (2 * n : ℕ))
    omega
  have hceil : ⌈y⌉₊ = N + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N)]; push_cast; dsimp only [y]; constructor <;> linarith
  have hIco_eq : Finset.Ico 1 ⌈y⌉₊ = Finset.Icc 1 N := by
    rw [hceil]; ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) (c : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hc_gt1)
  have hsumf : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) (by simpa using hc_gt1)
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (T := T) hy_pos hc_pos
    (by linarith) (fun n _ ↦ hy_ne_nat n) hsumf
  rw [hIco_eq] at hperron
  refine hperron.trans ?_
  let near : Finset ℕ :=
    (Finset.Icc 1 (2 * N + 1)).filter (fun n ↦ y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y)
  let gFar : ℕ → ℝ := fun n ↦
    (y ^ c / (π * T * Real.log 2)) * ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖
  let gNear : ℕ → ℝ := fun n ↦
    if n ∈ near then (8 * y / (π * T)) * |(n : ℝ) - y|⁻¹ else 0
  have hsum_gFar : Summable gFar := (summable_norm_iff.mpr hsum1).mul_left _
  have hsum_gNear : Summable gNear :=
    summable_of_ne_finset_zero (s := near) fun n hn ↦ by simp [gNear, hn]
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) ≤ gFar n + gNear n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, div_zero, Real.log_zero, abs_zero, mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (by dsimp only [gNear]; split_ifs <;> positivity)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      by_cases hmem : n ∈ near
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_
        simp only [gNear, hmem, ↓reduceIte]
        have ⟨_, _, hhi⟩ := Finset.mem_filter.mp hmem
        have hratio_le : (y / (n : ℝ)) ^ c ≤ 4 :=
          calc (y / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith)) hc_pos.le
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
            _ = 4 := by norm_num
        have hlog_ge := abs_log_div_ge_of_near hy_pos hn_pos hhi
        have habs_pos : 0 < |(n : ℝ) - y| := abs_pos.mpr (sub_ne_zero.mpr (hy_ne_nat n).symm)
        have hden_le : (π * T * |Real.log (y / (n : ℝ))|)⁻¹ ≤
            (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        calc ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|))
            ≤ 1 * (4 * (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul (hf n) (mul_le_mul hratio_le hden_le (by positivity) (by norm_num))
                (by positivity) zero_le_one
          _ = (8 * y / (π * T)) * |(n : ℝ) - y|⁻¹ := by field_simp; ring
      · refine le_add_of_le_of_nonneg ?_ (by simp [gNear, hmem])
        have hfar : (n : ℝ) ≤ y / 2 ∨ 2 * y ≤ (n : ℝ) := by
          by_contra hcon; push Not at hcon; apply hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩, hcon⟩
          have h2y : 2 * y = (2 * N + 1 : ℕ) := by dsimp only [y]; push_cast; ring
          exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (n : ℝ) < (2 * N + 1 : ℕ)))
        have hlog_ge : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
              (le_abs_self _)
          · rw [show Real.log (y / (n : ℝ)) = -Real.log ((n : ℝ) / y) by
              rw [Real.log_div hy_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hy_pos.ne']; ring,
              abs_neg]
            exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hy_pos).mpr (by linarith))).trans
              (le_abs_self _)
        have hnorm_term : ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ = 1 / (n : ℝ) ^ c := by
          rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, norm_div, norm_one,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        dsimp only [gFar]; rw [hnorm_term, Real.div_rpow hy_pos.le hn_pos.le]
        exact (mul_le_mul (hf n) (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlog_ge (by positivity))) (by positivity) zero_le_one).trans_eq
            (by ring)
  have htsum_orig : Summable fun n : ℕ ↦
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_gFar.add hsum_gNear)
  have hsplit_le := (htsum_orig.tsum_le_tsum hterm_le (hsum_gFar.add hsum_gNear)).trans_eq
    (hsum_gFar.tsum_add hsum_gNear)
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]; rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne']; nlinarith [Real.exp_one_lt_d9]
  have hL1_le : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ ≤ 3 * Real.log y := by
    have hnorm_eq : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ = (n : ℝ) ^ (-c) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Real.zero_rpow (by linarith : -c ≠ 0)]
      · rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, norm_div, norm_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re,
          Real.rpow_neg (Nat.cast_nonneg n), one_div]
    simp_rw [hnorm_eq]
    rw [(TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hc_gt1).tsum_eq,
      riemannZeta_eq_inv_sub_add (by exact_mod_cast hc_gt1.ne' : (c : ℂ) ≠ 1), Complex.add_re]
    have hinv_re : (((c : ℂ) - 1)⁻¹).re = Real.log y := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
      simp [c]
    have hζ0 : (riemannZeta₀ (c : ℂ)).re ≤ 2 := by
      have h0 := (Complex.abs_re_le_norm (riemannZeta₀ (c : ℂ))).trans
        (MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le (by simpa using hc_pos))
      have hre : ‖(c : ℂ)‖ / (c : ℂ).re = 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Complex.ofReal_re,
          div_self hc_pos.ne']
      rw [hre] at h0; linarith [le_abs_self (riemannZeta₀ (c : ℂ)).re]
    linarith
  have hpi_log2 : (2 : ℝ) ≤ π * Real.log 2 := by
    have h1 := Real.pi_gt_three; have h2 := Real.log_two_gt_d9; nlinarith
  have hfar_bd : ∑' n : ℕ, gFar n ≤ 5 * y * Real.log y / T := by
    dsimp only [gFar]; rw [tsum_mul_left]
    have h1 : y ^ c / (π * T * Real.log 2) ≤ (3 * y) / (2 * T) :=
      div_le_div₀ (by positivity) hyc_le (by positivity) (by nlinarith)
    have h2 : y ^ c / (π * T * Real.log 2) *
        ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ ≤ (9 / 2 : ℝ) * y * Real.log y / T :=
      (mul_le_mul h1 hL1_le (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact h2.trans (div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg hy_pos.le hlogy_pos.le]) (by positivity))
  have hnear_bd : ∑' n : ℕ, gNear n ≤ 45 * y * Real.log y / T := by
    rw [tsum_eq_sum (s := near) (fun n hn ↦ by simp [gNear, hn]),
      show ∑ n ∈ near, gNear n = (8 * y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by simp [gNear, hn]]
    have hsub_le : ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤ 4 * (1 + Real.log ((N : ℝ) + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans (sum_near_inv_sub_half_le N hN)
    have hlogN1 : 1 + Real.log ((N : ℝ) + 1) ≤ 3 * Real.log y := by
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by dsimp only [y]; linarith : (N : ℝ) + 1 ≤ 2 * y)
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
      linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ y)]
    have hsub_le' : ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤ 12 * Real.log y := by linarith
    have hpi3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    have h1 : (8 * y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤
        (8 * y / (3 * T)) * (12 * Real.log y) :=
      mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
        hsub_le' (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    have h2 : (8 * y / (3 * T)) * (12 * Real.log y) = 32 * y * Real.log y / T := by ring
    exact (h1.trans_eq h2).trans (div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg hy_pos.le hlogy_pos.le]) (by positivity))
  exact hsplit_le.trans ((add_le_add hfar_bd hnear_bd).trans_eq (by dsimp only [y]; ring))

/-! ### Section 3: Logarithmic Bound for `ζ(s)⁻¹` on the Zero-Free Strip -/

private lemma riemannZeta₁_ne_zero_of_riemannZeta_ne_zero {z : ℂ} (hz : riemannZeta z ≠ 0) :
    riemannZeta₁ z ≠ 0 := fun h0 ↦ by
  by_cases hz1 : z = 1
  · rw [hz1, riemannZeta₁_one] at h0; exact one_ne_zero h0
  · have := riemannZeta_eq_inv_sub_mul hz1; rw [h0, mul_zero] at this; exact hz this

private lemma norm_inv_riemannZeta₁_center_le (t : ℝ) :
    let s₀ : ℂ := ((1 + 1 / 16 : ℝ) : ℂ) + (t : ℂ) * I
    riemannZeta₁ s₀ ≠ 0 ∧ ‖(riemannZeta₁ s₀)⁻¹‖ ≤ 288 := by
  intro s₀
  have hs₀_re : s₀.re = 1 + 1 / 16 := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
  refine ⟨riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    (riemannZeta_ne_zero_of_one_lt_re hs₀_gt1), ?_⟩
  have heq : (riemannZeta₁ s₀)⁻¹ = (s₀ - 1)⁻¹ * (riemannZeta s₀)⁻¹ := by
    have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
      rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul]
    rw [h1, mul_inv]
  rw [heq, norm_mul, norm_inv]
  have hsub1 : (1 / 16 : ℝ) ≤ ‖s₀ - 1‖ := by
    have h := Complex.abs_re_le_norm (s₀ - 1)
    rw [Complex.sub_re, hs₀_re, one_re] at h; linarith [le_abs_self (1 + 1 / 16 - 1 : ℝ)]
  have h1 : ‖s₀ - 1‖⁻¹ ≤ 16 := (inv_anti₀ (by norm_num) hsub1).trans_eq (by norm_num)
  have h2 : ‖(riemannZeta s₀)⁻¹‖ ≤ 18 := by
    have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd; linarith [show (1 / 16 : ℝ)⁻¹ = 16 by norm_num]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by norm_num)

private lemma norm_riemannZeta₁_ball_le {t : ℝ} {w : ℂ}
    (hw : w ∈ closedBall (((1 + 1 / 16 : ℝ) : ℂ) + (t : ℂ) * I) (1 / 2)) :
    ‖riemannZeta₁ w‖ ≤ 18 * (|t| + 4) ^ 2 := by
  let s₀ : ℂ := ((1 + 1 / 16 : ℝ) : ℂ) + (t : ℂ) * I
  have hdw : ‖w - s₀‖ ≤ 1 / 2 := by rw [mem_closedBall, dist_eq_norm] at hw; exact hw
  have hre_bd := (Complex.abs_re_le_norm (w - s₀)).trans hdw
  rw [Complex.sub_re, show s₀.re = 1 + 1 / 16 by simp [s₀]] at hre_bd
  have hw_re : 1 / 2 ≤ w.re := by linarith [(abs_le.mp hre_bd).1]
  have hw_re_hi : w.re ≤ 2 := by linarith [(abs_le.mp hre_bd).2]
  have hw_im : |w.im| ≤ |t| + 1 / 2 := by
    have him := (Complex.abs_im_le_norm (w - s₀)).trans hdw
    rw [Complex.sub_im, show s₀.im = t by simp [s₀]] at him
    linarith [abs_sub_abs_le_abs_sub w.im t]
  have hwn : ‖w‖ ≤ |t| + 3 :=
    (Complex.norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hw1n : ‖w - 1‖ ≤ |t| + 2 := by
    have hre1 : |w.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖w - 1‖ ≤ |w.re - 1| + |w.im| := by
          simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (w - 1)
      _ ≤ |t| + 2 := by linarith
  have h0 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le (by linarith : 0 < w.re)
  have hdiv : ‖w‖ / w.re ≤ 2 * (|t| + 3) := by
    rw [div_le_iff₀ (by linarith : 0 < w.re)]; nlinarith [abs_nonneg t]
  have h2 : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ (|t| + 2) * (2 * |t| + 7) :=
    mul_le_mul hw1n (by linarith) (by positivity) (by positivity)
  nlinarith [abs_nonneg t]

private lemma re_inv_sub_le_three_mul {a a₁ b : ℝ}
    (ha : 0 < a) (haa₁ : a ≤ a₁) (ha₁3 : a₁ ≤ 3 * a) :
    a / (a ^ 2 + b ^ 2) ≤ 3 * (a₁ / (a₁ ^ 2 + b ^ 2)) := by
  have ha₁ : 0 < a₁ := lt_of_lt_of_le ha haa₁
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3a : 0 ≤ a * a₁ * (3 * a - a₁) := mul_nonneg (mul_pos ha ha₁).le (by linarith)
  have h3b : 0 ≤ (3 * a₁ - a) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
  linarith

private lemma hasDerivAt_half_log_normSq_riemannZeta₁ {t u : ℝ}
    (hne : riemannZeta₁ ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta₁ ((x : ℂ) + t * I))))
      (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re u := by
  let f : ℝ → ℂ := fun x ↦ riemannZeta₁ ((x : ℂ) + (t : ℂ) * I)
  have hf_shift : HasDerivAt (fun z : ℂ ↦ riemannZeta₁ (z + (t : ℂ) * I))
      (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)) (u : ℂ) := by
    simpa [Function.comp_def] using
      ((differentiable_riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).hasDerivAt.comp (u : ℂ)
        ((hasDerivAt_id' (u : ℂ)).add_const _)).congr_deriv (mul_one _)
  have hf_d : HasDerivAt f (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)) u := hf_shift.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ ↦ (f x).re)
      (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re u := by
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf_d <;> simp
  have him : HasDerivAt (fun x : ℝ ↦ (f x).im)
      (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).im u := by
    convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf_d <;> simp
  have hnsq_eq : (fun x : ℝ ↦ Complex.normSq (f x)) = fun x : ℝ ↦ (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x; simp [Complex.normSq_apply, sq]
  have hnsq_d : HasDerivAt (fun x : ℝ ↦ Complex.normSq (f x))
      (2 * (f u).re * (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re +
        2 * (f u).im * (deriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).im) u := by
    rw [hnsq_eq]; exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
  refine ((hnsq_d.log (mt Complex.normSq_eq_zero.mp hne)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [_root_.logDeriv_apply, Complex.div_re]; dsimp only [f]; ring

private lemma log_seventyTwo_le_five : Real.log 72 ≤ 5 := by
  have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [show (72 : ℝ) ≤ (2.7 : ℝ) ^ 5 by norm_num])

private lemma riemannZeta₁_ne_zero_of_zeroFree {c_zf : ℝ} (hc_zf : 0 < c_zf)
    (hzf : ∀ s : ℂ, 1 - c_zf / (Real.log (|s.im| + 3) + 2) ≤ s.re → riemannZeta s ≠ 0)
    {δ_const t₀ : ℝ} (hδc_zf : δ_const ≤ c_zf) {s : ℂ}
    (hs_im : |s.im| + 3 ≤ t₀) (hs_re : 1 - δ_const / (Real.log t₀ + 2) ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  have hlg_s : 0 < Real.log (|s.im| + 3) + 2 := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 3)]
  have hlg_le : Real.log (|s.im| + 3) + 2 ≤ Real.log t₀ + 2 := by
    have hlog_le := Real.log_le_log (by linarith [abs_nonneg s.im] : (0 : ℝ) < |s.im| + 3) hs_im
    linarith
  have hdiv : δ_const / (Real.log t₀ + 2) ≤ c_zf / (Real.log (|s.im| + 3) + 2) :=
    div_le_div₀ hc_zf.le hδc_zf hlg_s hlg_le
  exact riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (hzf s (by linarith))

private lemma norm_inv_riemannZeta₁_zeroFree_strip_le {c_zf : ℝ} (hc_zf : 0 < c_zf)
    (hzf : ∀ s : ℂ, 1 - c_zf / (Real.log (|s.im| + 3) + 2) ≤ s.re → riemannZeta s ≠ 0) :
    ∃ C_exp C₁ : ℝ, 0 < C_exp ∧ 0 < C₁ ∧
      ∀ (t σ : ℝ),
        let δ_const : ℝ := min c_zf (1 / 16)
        let δ : ℝ := δ_const / (2 * (Real.log (|t| + 4) + 2))
        1 - δ ≤ σ → σ ≤ 1 + δ →
          ‖(riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
            C_exp * ‖(riemannZeta₁ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ∧
          ‖((1 + δ : ℝ) : ℂ) + (t : ℂ) * I - 1‖ *
              ‖(riemannZeta₁ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
            C₁ * (Real.log (|t| + 4) + 2) := by
  obtain ⟨C_ld1, hC_ld1_nn, hC_ld1⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let δ_const : ℝ := min c_zf (1 / 16)
  have hδc_pos : 0 < δ_const := lt_min hc_zf (by norm_num)
  have hδc_le : δ_const ≤ 1 / 16 := min_le_right _ _
  have hδc_zf : δ_const ≤ c_zf := min_le_left _ _
  let C_ld : ℝ := 2000 + 12 / δ_const + (3 / 2) * C_ld1
  let C_exp : ℝ := Real.exp (δ_const * C_ld); let C₁ : ℝ := 2 / δ_const + 1
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C_exp, C₁, Real.exp_pos _, hC₁_pos, fun t σ hσ_lo hσ_hi ↦ ?_⟩
  let lg : ℝ := Real.log (|t| + 4) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 4)
    dsimp only [lg]; linarith
  let δ : ℝ := δ_const / (2 * lg)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 64 := by dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith
  let s₀ : ℂ := ((1 + 1 / 16 : ℝ) : ℂ) + (t : ℂ) * I
  let z₁ : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
  have ⟨hζ₁_s₀_ne, hinv_s₀⟩ := norm_inv_riemannZeta₁_center_le t
  let M : ℝ := 2 * Real.log (72 * (|t| + 4))
  have hM_pos : 0 < M := mul_pos two_pos (Real.log_pos (by linarith [abs_nonneg t]))
  have hM_le : M ≤ 5 * lg := by
    dsimp only [M, lg]; rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg t])]
    linarith [log_seventyTwo_le_five]
  have hbd : ∀ w ∈ closedBall s₀ (1 / 2), ‖riemannZeta₁ w‖ ≤ Real.exp M * ‖riemannZeta₁ s₀‖ := by
    intro w hw
    have hM_exp : Real.exp M = (72 * (|t| + 4)) ^ 2 := by
      dsimp only [M]
      rw [show (2 : ℝ) * Real.log (72 * (|t| + 4)) =
          ((2 : ℕ) : ℝ) * Real.log (72 * (|t| + 4)) by norm_num,
        Real.exp_natCast_mul, Real.exp_log (by linarith [abs_nonneg t])]
    rw [hM_exp, ← div_le_iff₀ (norm_pos_iff.mpr hζ₁_s₀_ne), div_eq_mul_inv, ← norm_inv]
    exact (mul_le_mul (norm_riemannZeta₁_ball_le hw) hinv_s₀ (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hζ₁_an : AnalyticOnNhd ℂ riemannZeta₁ (closedBall s₀ (1 / 2)) :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hζ₁_half : AnalyticOnNhd ℂ riemannZeta₁ (closedBall s₀ (1 / 4)) :=
    hζ₁_an.mono (closedBall_subset_closedBall (by norm_num))
  let D := MeromorphicOn.divisor riemannZeta₁ (closedBall s₀ (1 / 4))
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (1 / 4))
  let S : Finset ℂ := hD_fin.toFinset
  have h2δ_eq : 2 * δ = δ_const / lg := by dsimp only [δ]; field_simp
  have hS_prop : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (1 / 4) ∧ 0 < D ρ ∧ ρ.re < 1 - 2 * δ := by
    intro ρ hρS
    have hρB : ρ ∈ closedBall s₀ (1 / 4) :=
      D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρS)
    have hDpos : 0 < D ρ := lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hζ₁_half ρ)
      (Ne.symm ((Set.Finite.mem_toFinset hD_fin).mp hρS))
    have hρ0 : riemannZeta₁ ρ = 0 := by
      by_contra hne
      exact hDpos.ne' (by rw [hζ₁_half.meromorphicOn.divisor_apply hρB,
        (hζ₁_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]; rfl)
    have hρ_im : |ρ.im| + 3 ≤ |t| + 4 := by
      have him := (Complex.abs_im_le_norm (ρ - s₀)).trans (by simpa [mem_closedBall, dist_eq_norm]
        using hρB : ‖ρ - s₀‖ ≤ 1 / 4)
      rw [Complex.sub_im, show s₀.im = t by simp [s₀]] at him
      linarith [abs_sub_abs_le_abs_sub ρ.im t]
    refine ⟨hρB, hDpos, ?_⟩
    by_contra hge; push Not at hge
    exact absurd hρ0 (riemannZeta₁_ne_zero_of_zeroFree hc_zf hzf hδc_zf hρ_im
      (by dsimp only [lg] at h2δ_eq; linarith))
  have hmem_ball : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
      ((u : ℂ) + (t : ℂ) * I) ∈ closedBall s₀ ((1 / 2 : ℝ) / 4) := fun u hu ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have heq : ((u : ℂ) + (t : ℂ) * I) - s₀ = (((u - (1 + 1 / 16) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [s₀]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |u - (1 + 1 / 16)| ≤ 1 / 16 + δ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have hne_strip : ∀ u ∈ Set.Icc (1 - δ) (1 + δ), riemannZeta₁ ((u : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro u hu
    refine riemannZeta₁_ne_zero_of_zeroFree hc_zf hzf hδc_zf (t₀ := |t| + 4)
      (by simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; linarith) ?_
    have h1 : δ ≤ δ_const / (Real.log (|t| + 4) + 2) :=
      div_le_div_of_nonneg_left hδc_pos.le (by linarith) (by dsimp only [lg]; linarith)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero]; linarith [hu.1]
  have hz₁_ne : riemannZeta₁ z₁ ≠ 0 := hne_strip (1 + δ) ⟨by linarith, le_rfl⟩
  have hz₁_re : z₁.re = 1 + δ := by simp [z₁]
  have hz₁_gt1 : 1 < z₁.re := by linarith
  have hz₁_ne1 : z₁ ≠ 1 := fun h ↦ by simp [h] at hz₁_gt1
  have hld_z₁_bd : ‖_root_.logDeriv riemannZeta₁ z₁‖ ≤ (4 / δ_const + C_ld1 / 2) * lg := by
    have hev : riemannZeta₁ =ᶠ[𝓝 z₁] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hz₁_ne1] with w hw
      rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
    have hrel : _root_.logDeriv riemannZeta₁ z₁ = _root_.logDeriv riemannZeta z₁ + (z₁ - 1)⁻¹ := by
      rw [_root_.logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← _root_.logDeriv_apply,
        _root_.logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) (g := riemannZeta) z₁
          (sub_ne_zero.mpr hz₁_ne1) (riemannZeta_ne_zero_of_one_lt_re hz₁_gt1)
          ((hasDerivAt_id z₁).sub_const 1).differentiableAt
          (differentiableAt_riemannZeta hz₁_ne1)]
      have h1 : _root_.logDeriv (fun w : ℂ ↦ w - 1) z₁ = (z₁ - 1)⁻¹ := by
        rw [_root_.logDeriv_apply, show deriv (fun w : ℂ ↦ w - 1) z₁ = 1 from
          ((hasDerivAt_id z₁).sub_const 1).deriv, one_div]
      rw [h1, add_comm]
    have hbd1 : ‖_root_.logDeriv riemannZeta z₁‖ ≤ δ⁻¹ + C_ld1 := by
      simpa [DirichletCharacter.LFunction_modOne_eq, hz₁_re, add_sub_cancel_left] using
        hC_ld1 1 1 z₁ hz₁_gt1
    have hbd2 : ‖(z₁ - 1)⁻¹‖ ≤ δ⁻¹ := by
      rw [norm_inv]; refine inv_anti₀ hδ_pos ?_
      have := Complex.abs_re_le_norm (z₁ - 1)
      rw [Complex.sub_re, hz₁_re, one_re, add_sub_cancel_left] at this
      exact (le_abs_self δ).trans this
    have hδ_inv : δ⁻¹ = (2 / δ_const) * lg := by dsimp only [δ]; field_simp
    have hC1_le : C_ld1 ≤ (C_ld1 / 2) * lg := by nlinarith
    rw [hrel]
    calc ‖_root_.logDeriv riemannZeta z₁ + (z₁ - 1)⁻¹‖
        ≤ ‖_root_.logDeriv riemannZeta z₁‖ + ‖(z₁ - 1)⁻¹‖ := norm_add_le _ _
      _ ≤ 2 * δ⁻¹ + C_ld1 := by linarith
      _ ≤ 2 * ((2 / δ_const) * lg) + (C_ld1 / 2) * lg := by rw [hδ_inv]; linarith
      _ = (4 / δ_const + C_ld1 / 2) * lg := by ring
  have hfinsum_eq : ∀ w : ℂ,
      ∑ᶠ ρ, (MeromorphicOn.divisor riemannZeta₁ (closedBall s₀ ((1 / 2 : ℝ) / 2)) ρ : ℂ) /
          (w - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (w - ρ) := fun w ↦ by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ ?_
    rw [Function.mem_support] at hρ
    exact (Set.Finite.mem_toFinset hD_fin).mpr fun h0 ↦
      hρ (by rw [show (MeromorphicOn.divisor riemannZeta₁ (closedBall s₀ (1 / 4)) ρ : ℂ) =
        (D ρ : ℂ) from rfl, h0]; simp)
  have h50M : 50 * M / (1 / 2) = 100 * M := by ring
  have hsum_re_eq : ∀ w : ℂ, (∑ ρ ∈ S, (D ρ : ℂ) / (w - ρ)).re =
      ∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re := fun w ↦ by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
  have hlandau_z₁ := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
    (by norm_num) hM_pos hζ₁_an hζ₁_s₀_ne hbd z₁ (hmem_ball (1 + δ) ⟨by linarith, le_rfl⟩) hz₁_ne
  rw [hfinsum_eq z₁, h50M] at hlandau_z₁
  have hsum_z₁_le : ∑ ρ ∈ S, (D ρ : ℝ) * ((z₁ - ρ)⁻¹).re ≤
      ‖_root_.logDeriv riemannZeta₁ z₁‖ + 100 * M := by
    have h := (Complex.abs_re_le_norm _).trans hlandau_z₁; rw [Complex.sub_re, hsum_re_eq] at h
    have hre2 := (le_abs_self (_root_.logDeriv riemannZeta₁ z₁).re).trans (Complex.abs_re_le_norm _)
    linarith [(abs_le.mp h).1]
  have hre_ld_le : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
      (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re ≤ C_ld * lg := fun u hu ↦ by
    let w : ℂ := (u : ℂ) + (t : ℂ) * I
    have hlandau_w := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
      (by norm_num) hM_pos hζ₁_an hζ₁_s₀_ne hbd w (hmem_ball u hu) (hne_strip u hu)
    rw [hfinsum_eq w, h50M] at hlandau_w
    have hre_w : (_root_.logDeriv riemannZeta₁ w).re ≤
        (∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re) + 100 * M := by
      have h := (Complex.abs_re_le_norm _).trans hlandau_w; rw [Complex.sub_re, hsum_re_eq] at h
      linarith [(abs_le.mp h).2]
    have hsum_w_le : ∑ ρ ∈ S, (D ρ : ℝ) * ((w - ρ)⁻¹).re ≤
        3 * ∑ ρ ∈ S, (D ρ : ℝ) * ((z₁ - ρ)⁻¹).re := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρS ↦ ?_
      obtain ⟨_, hDpos, hρ_re⟩ := hS_prop ρ hρS
      rw [← mul_assoc, mul_comm (3 : ℝ) (D ρ : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hDpos.le)
      rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        show w.re = u by simp [w], show w.im = t by simp [w],
        Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hz₁_re,
        show z₁.im = t by simp [z₁]]
      simp only [← sq]
      exact re_inv_sub_le_three_mul (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hu.1])
    have h3ld : 3 * ‖_root_.logDeriv riemannZeta₁ z₁‖ ≤ (12 / δ_const + (3 / 2) * C_ld1) * lg :=
      (mul_le_mul_of_nonneg_left hld_z₁_bd (by norm_num)).trans_eq (by ring)
    dsimp only [C_ld] at *; linarith
  have hcont_ld : ContinuousOn
      (fun u : ℝ ↦ (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re)
      (Set.Icc σ (1 + δ)) := by
    have hline_on : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (Set.Icc σ (1 + δ)) :=
      (Complex.continuous_ofReal.add continuous_const).continuousOn
    refine Complex.continuous_re.comp_continuousOn ?_; simp_rw [_root_.logDeriv_apply]
    exact (differentiable_riemannZeta₁.deriv.continuous.comp_continuousOn hline_on).div
      (differentiable_riemannZeta₁.continuous.comp_continuousOn hline_on)
      fun u hu ↦ hne_strip u ⟨hσ_lo.trans hu.1, hu.2⟩
  have hftc : (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta₁ z₁)) -
      (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I))) =
      ∫ u in σ..(1 + δ), (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re := by
    have hderiv : ∀ u ∈ Set.uIcc σ (1 + δ),
        HasDerivAt (fun x : ℝ ↦
            (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta₁ ((x : ℂ) + t * I))))
          (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re u := fun u hu ↦ by
      rw [Set.uIcc_of_le hσ_hi] at hu
      exact hasDerivAt_half_log_normSq_riemannZeta₁ (hne_strip u ⟨hσ_lo.trans hu.1, hu.2⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_ld.mono (by rw [Set.uIcc_of_le hσ_hi])).intervalIntegrable)).symm
  have hint_le : ∫ u in σ..(1 + δ), (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re ≤
      δ_const * C_ld := by
    have hcancel : (2 * δ) * (C_ld * lg) = δ_const * C_ld := by dsimp only [δ]; field_simp
    calc ∫ u in σ..(1 + δ), (_root_.logDeriv riemannZeta₁ ((u : ℂ) + (t : ℂ) * I)).re
        ≤ ∫ _u in σ..(1 + δ), C_ld * lg :=
          intervalIntegral.integral_mono_on hσ_hi
            ((hcont_ld.mono (by rw [Set.uIcc_of_le hσ_hi])).intervalIntegrable)
            intervalIntegrable_const fun u hu ↦ hre_ld_le u ⟨hσ_lo.trans hu.1, hu.2⟩
      _ = (1 + δ - σ) * (C_ld * lg) := by simp [smul_eq_mul]; ring
      _ ≤ (2 * δ) * (C_ld * lg) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ_const * C_ld := hcancel
  have hlog_norm : ∀ w : ℂ, w ≠ 0 →
      (1 / 2 : ℝ) * Real.log (Complex.normSq w) = Real.log ‖w‖ := fun w _ ↦ by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]; ring
  have hσ_ne : riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := hne_strip σ ⟨hσ_lo, hσ_hi⟩
  rw [hlog_norm (riemannZeta₁ z₁) hz₁_ne, hlog_norm _ hσ_ne] at hftc
  have hlog_diff : Real.log (‖riemannZeta₁ z₁‖ / ‖riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I)‖) ≤
      δ_const * C_ld := by
    rw [Real.log_div (norm_ne_zero_iff.mpr hz₁_ne) (norm_ne_zero_iff.mpr hσ_ne)]; linarith
  have hratio_exp : ‖riemannZeta₁ z₁‖ / ‖riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_exp := by
    have := Real.exp_le_exp.mpr hlog_diff
    rwa [Real.exp_log (div_pos (norm_pos_iff.mpr hz₁_ne) (norm_pos_iff.mpr hσ_ne))] at this
  have hinv_exp : ‖(riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      C_exp * ‖(riemannZeta₁ z₁)⁻¹‖ := by
    rw [norm_inv, norm_inv, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      le_div_iff₀ (norm_pos_iff.mpr hz₁_ne)]
    exact (by ring : (1 / ‖riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I)‖) * ‖riemannZeta₁ z₁‖ =
      ‖riemannZeta₁ z₁‖ / ‖riemannZeta₁ ((σ : ℂ) + (t : ℂ) * I)‖).symm ▸ hratio_exp
  refine ⟨hinv_exp, ?_⟩
  have hzz : ‖z₁ - 1‖ * ‖(riemannZeta₁ z₁)⁻¹‖ = ‖(riemannZeta z₁)⁻¹‖ := by
    rw [← norm_mul, ← inv_riemannZeta_eq_sub_mul_of_ne_one hz₁_ne1]
  have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hz₁_gt1
  rw [hz₁_re, add_sub_cancel_left] at hbd
  have hδ_inv : δ⁻¹ = (2 / δ_const) * lg := by dsimp only [δ]; field_simp
  calc ‖z₁ - 1‖ * ‖(riemannZeta₁ z₁)⁻¹‖ = ‖(riemannZeta z₁)⁻¹‖ := hzz
    _ ≤ δ⁻¹ + 2 := hbd
    _ ≤ (2 / δ_const) * lg + 1 * lg := by rw [hδ_inv]; linarith
    _ = C₁ * lg := by dsimp only [C₁]; ring

/-- Logarithmic upper bound for `‖(z - 1) * (riemannZeta₁ z)⁻¹‖` on the classical de la Vallée
Poussin zero-free strip `1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re ≤ 2`. -/
theorem exists_inv_riemannZeta_zeroFree_bound :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ z : ℂ,
      1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re → z.re ≤ 2 →
        riemannZeta₁ z ≠ 0 ∧
          ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ C₀ * (Real.log (|z.im| + 4) + 2) := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  obtain ⟨C_exp, C₁, hC_exp_pos, hC₁_pos, hstrip⟩ :=
    norm_inv_riemannZeta₁_zeroFree_strip_le hc_zf_pos hzf
  let δ_const : ℝ := min c_zf (1 / 16)
  have hδc_pos : 0 < δ_const := lt_min hc_zf_pos (by norm_num)
  have hδc_zf : δ_const ≤ c_zf := min_le_left _ _
  let c₀ : ℝ := δ_const / 2; let δ0 : ℝ := δ_const / (2 * (Real.log 4 + 2))
  let K_rect : Set ℂ := Set.Icc (1 - δ0) 2 ×ℂ Set.Icc (-1) 1
  have hK_ne0 : ∀ w ∈ K_rect, riemannZeta₁ w ≠ 0 := fun w hw ↦ by
    refine riemannZeta₁_ne_zero_of_zeroFree hc_zf_pos hzf hδc_zf
      (by linarith [abs_le.mpr hw.2] : |w.im| + 3 ≤ 4) ?_
    have hlog0 : 0 < Real.log 4 + 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hle : δ0 ≤ δ_const / (Real.log 4 + 2) :=
      div_le_div_of_nonneg_left hδc_pos.le hlog0 (by linarith)
    linarith [hw.1.1]
  have hK_cont : ContinuousOn (fun w : ℂ ↦ (w - 1) * (riemannZeta₁ w)⁻¹) K_rect := fun w hw ↦
    ((continuous_id.sub continuous_const).continuousAt.mul
      ((differentiable_riemannZeta₁.continuous.continuousAt).inv₀
        (hK_ne0 w hw))).continuousWithinAt
  obtain ⟨C_rect, hC_rect⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hK_cont
  let C₀ : ℝ := max (max C_rect 1 / 2) (max (2 / δ_const + 1) (2 * C_exp * C₁))
  refine ⟨c₀, C₀, by positivity, by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  let t : ℝ := z.im; let σ : ℝ := z.re
  have hz_eq : z = (σ : ℂ) + (t : ℂ) * I := by simp [σ, t, Complex.re_add_im]
  let lg : ℝ := Real.log (|t| + 4) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 4)
    dsimp only [lg]; linarith
  let δ : ℝ := δ_const / (2 * lg)
  have hδ_pos : 0 < δ := by positivity
  have hδ_eq : c₀ / lg = δ := by dsimp only [c₀, δ]; field_simp
  have hσ_lo : 1 - δ ≤ σ := by rw [← hδ_eq]; exact hz_lo
  have hne0 : riemannZeta₁ z ≠ 0 := by
    refine riemannZeta₁_ne_zero_of_zeroFree hc_zf_pos hzf hδc_zf
      (by dsimp only [t]; linarith : |z.im| + 3 ≤ |t| + 4) ?_
    have h1 : δ ≤ δ_const / lg := div_le_div_of_nonneg_left hδc_pos.le (by positivity) (by linarith)
    change _ ≤ σ; dsimp only [lg] at h1; linarith
  refine ⟨hne0, ?_⟩
  by_cases ht1 : |t| ≤ 1
  · have hδ_le0 : δ ≤ δ0 := by
      dsimp only [δ, δ0, lg]
      have hlog4_pos : 0 < 2 * (Real.log 4 + 2) := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      refine div_le_div_of_nonneg_left hδc_pos.le hlog4_pos ?_
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (by linarith [abs_nonneg t] : 4 ≤ |t| + 4)]
    have hzK : z ∈ K_rect := ⟨⟨by linarith, hz_hi⟩, abs_le.mp ht1⟩
    calc ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ C_rect := hC_rect z hzK
      _ ≤ max C_rect 1 := le_max_left _ _
      _ = (max C_rect 1 / 2) * 2 := by ring
      _ ≤ C₀ * lg := mul_le_mul (le_max_left _ _) hlg_ge2 (by positivity) (by positivity)
  · push Not at ht1
    by_cases hσ_gt : 1 + δ ≤ σ
    · have hz_gt1 : 1 < z.re := by linarith
      have hz_ne1 : z ≠ 1 := fun h ↦ by simp [h] at hz_gt1
      have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hz_gt1
      have hinv_le : (z.re - 1)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos (by linarith)
      have hδ_inv : δ⁻¹ = (2 / δ_const) * lg := by dsimp only [δ]; field_simp
      rw [← inv_riemannZeta_eq_sub_mul_of_ne_one hz_ne1]
      calc ‖(riemannZeta z)⁻¹‖ ≤ (z.re - 1)⁻¹ + 2 := hbd
        _ ≤ (2 / δ_const) * lg + 1 * lg := by rw [← hδ_inv]; linarith
        _ = (2 / δ_const + 1) * lg := by ring
        _ ≤ C₀ * lg := mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
    · push Not at hσ_gt
      obtain ⟨hinv_exp, hbd_z₁⟩ := hstrip t σ hσ_lo hσ_gt.le
      let z₁ : ℂ := ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
      have hz_sub_le : ‖z - 1‖ ≤ 2 * ‖z₁ - 1‖ := by
        have hδ_le : δ ≤ 1 / 64 := by
          dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith [min_le_right c_zf (1 / 16)]
        have h1 : ‖z - 1‖ ≤ |σ - 1| + |t| := by
          simpa [Complex.sub_re, Complex.sub_im, σ, t] using
            Complex.norm_le_abs_re_add_abs_im (z - 1)
        have h2 : |σ - 1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
        have h3 : |t| ≤ ‖z₁ - 1‖ := by simpa [z₁] using Complex.abs_im_le_norm (z₁ - 1)
        linarith
      rw [← hz_eq] at hinv_exp
      calc ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ = ‖z - 1‖ * ‖(riemannZeta₁ z)⁻¹‖ := norm_mul _ _
        _ ≤ (2 * ‖z₁ - 1‖) * (C_exp * ‖(riemannZeta₁ z₁)⁻¹‖) :=
            mul_le_mul hz_sub_le hinv_exp (norm_nonneg _) (by positivity)
        _ = (2 * C_exp) * (‖z₁ - 1‖ * ‖(riemannZeta₁ z₁)⁻¹‖) := by ring
        _ ≤ (2 * C_exp) * (C₁ * lg) := mul_le_mul_of_nonneg_left hbd_z₁ (by positivity)
        _ = (2 * C_exp * C₁) * lg := by ring
        _ ≤ C₀ * lg := mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)

/-- Corollary for `riemannZeta`: away from `z = 1`, `riemannZeta z ≠ 0` and
`‖(riemannZeta z)⁻¹‖ ≤ C₀ * (Real.log (|z.im| + 4) + 2)` on the zero-free strip
`1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re ≤ 2`. -/
theorem exists_norm_inv_riemannZeta_zeroFree_bound :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ z : ℂ,
      1 - c₀ / (Real.log (|z.im| + 4) + 2) ≤ z.re → z.re ≤ 2 → z ≠ 1 →
        riemannZeta z ≠ 0 ∧ ‖(riemannZeta z)⁻¹‖ ≤ C₀ * (Real.log (|z.im| + 4) + 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := exists_inv_riemannZeta_zeroFree_bound
  refine ⟨c₀, C₀, hc₀, hC₀, fun z hz_lo hz_hi hz1 ↦ ?_⟩
  obtain ⟨hne1, hle⟩ := hbd z hz_lo hz_hi
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_eq_inv_sub_mul hz1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz1)) hne1
  · rwa [inv_riemannZeta_eq_sub_mul_of_ne_one hz1]

/-! ### Section 4: Mertens Asymptotic Bounds -/

private lemma norm_inv_le_two_div_one_add_abs {z : ℂ} (hz : 3 / 4 ≤ z.re) :
    ‖z‖⁻¹ ≤ 2 / (1 + |z.im|) := by
  have hz_pos : 0 < ‖z‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4)
      (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  have hsq : (1 + |z.im|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hre2 : (3 / 4 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|z.im| - 1 / 3), sq_abs z.im]
  have hle : 1 + |z.im| ≤ 2 * ‖z‖ := by
    by_contra hlt; push Not at hlt; nlinarith [abs_nonneg z.im]
  rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]
  linarith

/-- De la Vallée Poussin exponential bound for the Mertens function:
there exist `C, c > 0` such that `|mertens x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))`
for all `3 ≤ x`. -/
theorem exists_mertens_exp_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℝ,
      3 ≤ x → |mertens x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hζ_inv⟩ := exists_inv_riemannZeta_zeroFree_bound
  obtain ⟨C_p, hC_p, hperron⟩ := exists_perron_bounded_error_log
  let c_z : ℝ := min (c₀ / 4) (1 / 20)
  have hc_z_pos : 0 < c_z := lt_min (by positivity) (by norm_num)
  have hc_z_le20 : c_z ≤ 1 / 20 := min_le_right _ _
  have hc_z_c₀ : c_z ≤ c₀ / 4 := min_le_left _ _
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 4 / c_z) ^ 2 + 1))
    (2 * (((Real.log 2 + 2) / c_z) ^ 2 + 1)))
  obtain ⟨K_abs, hK_abs, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c_z / 2) 2 (by positivity)
  let C_big : ℝ := 2 * (C_p + 8 * C₀) * K_abs
  let C_small : ℝ := Real.exp (c_z / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c_z / 4, by positivity, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : Real.log x ≤ u₀
  · have hexp_ge : 1 ≤ C_small * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
      dsimp only [C_small]; rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc |mertens x| ≤ x := abs_mertens_le (by linarith)
      _ ≤ x * (C_small * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by linarith) hexp_ge
      _ = C_small * (x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x))) := by ring
      _ ≤ max C_big C_small * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) := by
          have := mul_le_mul_of_nonneg_right (le_max_right C_big C_small)
            (show 0 ≤ x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) by positivity)
          linarith
  · push Not at hsmall
    let N : ℕ := ⌊x⌋₊
    have hN3_nat : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3_nat
    let y : ℝ := (N : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith); dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x; dsimp only [y]; linarith
    let u : ℝ := Real.log y
    have hlogx_le_2u : Real.log x ≤ 2 * u := by
      have h1 := Real.log_le_log (by linarith) hx_le_2y
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      have h2 : Real.log 2 ≤ u := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hu4 : 4 ≤ u := by have : 8 ≤ u₀ := le_max_left _ _; linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := hsqrt4 ▸ Real.sqrt_le_sqrt hu4
    have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
    have hsqrt_u_le : Real.sqrt u ≤ u := by
      simpa [Real.sqrt_sq (by linarith : 0 ≤ u)] using Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2)
    have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
      have h2 := Real.sqrt_le_sqrt (by linarith : Real.log x / 4 ≤ u)
      rwa [Real.sqrt_div (by linarith), hsqrt4] at h2
    let r : ℝ := c_z / Real.sqrt u; let T : ℝ := Real.exp (c_z * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hr_pos : 0 < r := by positivity
    have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
    have hc2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith : 0 < u)).mpr (by linarith)
      dsimp only [c]; linarith
    have hr4 : r ≤ 1 / 4 := (div_le_self hc_z_pos.le (by linarith)).trans (by linarith)
    have hT4 : 4 ≤ T := by
      have huT : (Real.log 4 / c_z) ^ 2 ≤ u := by
        have h1 : 2 * ((Real.log 4 / c_z) ^ 2 + 1) ≤ u₀ :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hsq : Real.log 4 / c_z ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg (by norm_num)) hc_z_pos.le)]
        exact Real.sqrt_le_sqrt huT
      have hlog4 : Real.log 4 ≤ c_z * Real.sqrt u := by rwa [div_le_iff₀ hc_z_pos, mul_comm] at hsq
      exact (Real.exp_log (by norm_num)).symm.le.trans (Real.exp_le_exp.mpr hlog4)
    have hlogT4 : Real.log (T + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
      have hu2 : ((Real.log 2 + 2) / c_z) ^ 2 ≤ u := by
        have h1 : 2 * (((Real.log 2 + 2) / c_z) ^ 2 + 1) ≤ u₀ :=
          (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have hsq : (Real.log 2 + 2) / c_z ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (by linarith [Real.log_nonneg one_le_two]) hc_z_pos.le)]
        exact Real.sqrt_le_sqrt hu2
      have hlog2 : Real.log 2 + 2 ≤ c_z * Real.sqrt u := by
        rwa [div_le_iff₀ hc_z_pos, mul_comm] at hsq
      have h1 := Real.log_le_log (by linarith : 0 < T + 4) (by linarith : T + 4 ≤ 2 * T)
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hlog1T_le : Real.log (1 + T) ≤ u := by
      have h1 := Real.log_le_log (by linarith : 0 < 1 + T) (by linarith : 1 + T ≤ T + 4)
      nlinarith
    let f : ℕ → ℂ := fun n ↦ (moebius n : ℂ)
    have hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ by
      dsimp only [f]; rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := n)
    have hper := hperron N T f hN3_nat (by linarith) hf1
    dsimp only at hper
    let H : ℂ → ℂ := fun s ↦ ((s - 1) * (riemannZeta₁ s)⁻¹) * ((y : ℂ) ^ s / s)
    let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
    have hrect_zf : ∀ s ∈ rect, 1 - r ≤ s.re ∧ s.re ≤ c ∧ riemannZeta₁ s ≠ 0 ∧
        ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C₀ * u := fun s hs ↦ by
      have hsre : s.re ∈ Set.Icc (1 - r) c := by
        have h1 := hs.1; rwa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] at h1
      have hsim : |s.im| ≤ T := by
        have h2 := hs.2; rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2; exact abs_le.mpr h2
      have hlg_le : Real.log (|s.im| + 4) + 2 ≤ 2 * c_z * Real.sqrt u := by
        linarith [Real.log_le_log (by linarith [abs_nonneg s.im])
          (by linarith : |s.im| + 4 ≤ T + 4)]
      have hr_le : r ≤ c₀ / (Real.log (|s.im| + 4) + 2) := by
        have hlg_pos : 0 < Real.log (|s.im| + 4) + 2 := by
          linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 4)]
        have hc_div : c_z ≤ c₀ / (2 * c_z) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        calc r ≤ (c₀ / (2 * c_z)) / Real.sqrt u := div_le_div_of_nonneg_right hc_div hsqrt_u_pos.le
          _ = c₀ / (2 * c_z * Real.sqrt u) := by ring
          _ ≤ c₀ / (Real.log (|s.im| + 4) + 2) := div_le_div_of_nonneg_left hc₀.le hlg_pos hlg_le
      obtain ⟨hne, hbd⟩ := hζ_inv s (by linarith [hsre.1]) (by linarith [hsre.2])
      exact ⟨hsre.1, hsre.2, hne, hbd.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le)⟩
    have hH_diff : DifferentiableOn ℂ H rect := fun s hs ↦ by
      obtain ⟨hlo, _, hne1, _⟩ := hrect_zf s hs
      have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hlo; linarith
      have hyc0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiable_riemannZeta₁.differentiableAt.inv hne1)).mul
          ((differentiableAt_id.const_cpow (Or.inl hyc0)).div
            differentiableAt_id hs0)).differentiableWithinAt
    have hyc_le : y ^ c ≤ 3 * y := by
      dsimp only [c]
      rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
        mul_one_div_cancel (by linarith : Real.log y ≠ 0)]
      nlinarith [Real.exp_one_lt_d9]
    have hy_mr : y ^ (1 - r) = y * Real.exp (-c_z * Real.sqrt u) := by
      rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos]
      congr 2
      have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
      dsimp only [r, u]
      rw [mul_neg, neg_mul, neg_inj]
      calc Real.log y * (c_z / Real.sqrt (Real.log y))
          = (c_z / Real.sqrt (Real.log y)) * (Real.sqrt u * Real.sqrt u) := by rw [hmul]; ring
        _ = c_z * Real.sqrt (Real.log y) := by dsimp only [u]; field_simp
    let M_v : ℝ := 2 * C₀ * u * y * Real.exp (-c_z * Real.sqrt u)
    let M_h : ℝ := 3 * C₀ * u * y * Real.exp (-c_z * Real.sqrt u)
    have hhoriz : ∀ (s_im : ℝ), |s_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
        ‖H ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤ M_h := fun s_im hsim σ hσ ↦ by
      let z : ℂ := (σ : ℂ) + (s_im : ℂ) * I
      have hz_mem : z ∈ rect :=
        ⟨by simpa [z, Set.uIcc_of_le (by linarith : 1 - r ≤ c)] using hσ,
         by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using abs_le.mp hsim.le⟩
      obtain ⟨_, _, _, hF⟩ := hrect_zf z hz_mem
      have hcpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans hyc_le
      have hinv : ‖z‖⁻¹ ≤ Real.exp (-c_z * Real.sqrt u) := by
        have h1 : T ≤ ‖z‖ := by simpa [z, hsim] using Complex.abs_im_le_norm z
        rw [show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring, Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      calc ‖H z‖ = ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
            simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
        _ ≤ (C₀ * u) * ((3 * y) * Real.exp (-c_z * Real.sqrt u)) :=
            mul_le_mul hF (mul_le_mul hcpow hinv (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = M_h := by dsimp only [M_h]; ring
    have hshift :=
      MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
        (H := H) (G := H) (R := 0) hr_pos hc1 (by linarith : 0 < T) hH_diff
        (fun _ _ _ ↦ by simp)
        (fun t ht ↦ by
          let z : ℂ := ((1 - r : ℝ) : ℂ) + (t : ℂ) * I
          have hz_mem : z ∈ rect := ⟨by simp [z],
            by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using ht⟩
          obtain ⟨_, _, _, hF⟩ := hrect_zf z hz_mem
          have hz_re : z.re = 1 - r := by simp [z]
          have hcpow : ‖(y : ℂ) ^ z‖ = y * Real.exp (-c_z * Real.sqrt u) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re, hy_mr]
          have hinv : ‖z‖⁻¹ ≤ 2 / (1 + |t|) := by
            have h0 := norm_inv_le_two_div_one_add_abs (z := z) (by rw [hz_re]; linarith)
            simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using h0
          calc ‖H z‖ = ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
                simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
            _ ≤ (C₀ * u) * ((y * Real.exp (-c_z * Real.sqrt u)) * (2 / (1 + |t|))) := by
                refine mul_le_mul hF ?_ (by positivity) (by positivity)
                rw [hcpow]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = M_v / (1 + |t|) := by dsimp only [M_v]; ring)
        (hhoriz T (abs_of_pos (by linarith)))
        (hhoriz (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
    have hint_eq : (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) =
        ∫ t in (-T)..T, H ((c : ℂ) + t * I) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hs_gt1 : 1 < ((c : ℂ) + t * I).re := by simp [hc1]
      have hs_ne1 : (c : ℂ) + t * I ≠ 1 := fun h ↦ by simp [h] at hs_gt1
      have hLμ : LSeries f ((c : ℂ) + t * I) = (riemannZeta ((c : ℂ) + t * I))⁻¹ := by
        simpa [f] using PaperLib.ArithmeticFunction.LSeries_moebius hs_gt1
      rw [hLμ, inv_riemannZeta_eq_sub_mul_of_ne_one hs_ne1, TauCeti.perronIntegrand_def]
    rw [hint_eq] at hper; rw [sub_zero] at hshift
    have hsum_norm : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
        (C_p + 8 * C₀) * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) := by
      have htri : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
          ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I))‖ +
            ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
              ∑ n ∈ Finset.Icc 1 N, f n‖ := by
        have h1 := norm_sub_le (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)))
          (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
            ∑ n ∈ Finset.Icc 1 N, f n)
        have heq : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
            (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
              ∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by abel
        rwa [heq] at h1
      have hpi1 : 1 ≤ π := by linarith only [Real.pi_gt_three]
      have hu1 : 1 ≤ u := by linarith only [hu4]
      have huu2 : u ≤ u ^ 2 := by
        conv_lhs => rw [← mul_one u]
        rw [sq]; exact mul_le_mul_of_nonneg_left hu1 (zero_le_one.trans hu1)
      have h1_le : M_v * Real.log (1 + T) / π ≤
          2 * C₀ * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) :=
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog1T_le (by positivity))
          one_pos hpi1).trans_eq (by dsimp only [M_v]; ring)
      have h2_le : M_h * (c - (1 - r)) / π ≤
          6 * C₀ * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) :=
        ((div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith only [hc2, hr4] : c - (1 - r) ≤ 2)
            (by positivity)) one_pos hpi1).trans_eq (by dsimp only [M_h]; ring)).trans
            (by gcongr : 6 * C₀ * y * u * Real.exp (-c_z * Real.sqrt u) ≤ _)
      have hper_le : C_p * y * Real.log y / T ≤
          C_p * y * u ^ 2 * Real.exp (-c_z * Real.sqrt u) := by
        rw [div_eq_mul_inv, show (-c_z * Real.sqrt u) = -(c_z * Real.sqrt u) by ring,
          Real.exp_neg]
        change C_p * y * u * T⁻¹ ≤ C_p * y * u ^ 2 * T⁻¹; gcongr
      exact htri.trans ((add_le_add (hshift.trans (add_le_add h1_le h2_le))
        (hper.trans hper_le)).trans_eq (by ring))
    have hM_eq : |mertens x| = ‖∑ n ∈ Finset.Icc 1 N, f n‖ := by
      rw [mertens_def, ← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; simp [f, N]
    have hK_bd : u ^ 2 * Real.exp (-(c_z / 2) * Real.sqrt u) ≤ K_abs := by
      simpa only [Real.rpow_two, u] using hK y hy3
    have hexp_split : Real.exp (-c_z * Real.sqrt u) =
        Real.exp (-(c_z / 2) * Real.sqrt u) * Real.exp (-(c_z / 2) * Real.sqrt u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x := Real.exp_le_exp.mpr
      (by nlinarith only [hc_z_pos, hsqrt_rel] :
        -(c_z / 2) * Real.sqrt u ≤ -(c_z / 4) * Real.sqrt (Real.log x))
    rw [hM_eq]
    have h1 := (hsum_norm.trans_eq (by rw [hexp_split]; ring)).trans
      (by gcongr : (C_p + 8 * C₀) * y * (u ^ 2 * Real.exp (-(c_z / 2) * Real.sqrt u)) *
        Real.exp (-(c_z / 2) * Real.sqrt u) ≤
        (C_p + 8 * C₀) * (2 * x) * K_abs * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)))
    have hmax := le_max_left C_big C_small
    have hle_big : C_big * (x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x))) ≤
        max C_big C_small * x * Real.exp (-(c_z / 4) * Real.sqrt (Real.log x)) :=
      (mul_le_mul_of_nonneg_right hmax (by positivity)).trans_eq (by ring)
    exact (h1.trans_eq (by dsimp only [C_big]; ring)).trans hle_big

/-- Polylogarithmic bound for the Mertens function: for every `A : ℝ`, there exists `C > 0`
such that `|mertens x| ≤ C * x / (Real.log x) ^ A` for all `3 ≤ x`. -/
theorem exists_mertens_poly_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → |mertens x| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, c, hC₀, hc, hexp⟩ := exists_mertens_exp_bound
  obtain ⟨K, hK, hK_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c A hc
  refine ⟨C₀ * K, mul_pos hC₀ hK, fun x hx ↦ ?_⟩
  have hexp_le := (le_div_iff₀' (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A)).mpr
    (hK_bd x hx)
  exact ((hexp x hx).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq
    (by ring)

/-! ### Section 5: Euler's Conditional Reciprocal Möbius Series and Tail Decay -/

/-- The series `∑' n : ℕ, 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)` converges by Cauchy
condensation. -/
theorem summable_one_div_mul_log_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
  have h_nn : 0 ≤ᶠ[Filter.atTop] f := Eventually.of_forall fun _ ↦ by positivity
  have h_mono : ∀ᶠ k in Filter.atTop, f (k + 1) ≤ f k := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by push_cast; linarith) (by gcongr) (by positivity) (by positivity))
  refine (summable_condensed_iff_of_eventually_nonneg h_nn h_mono).mp ?_
  have h_p2 : Summable (fun k : ℕ ↦ ((Real.log 2) ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine (summable_congr_atTop ?_).mpr h_p2
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  dsimp only [f]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; field_simp

private lemma abel_sum_Icc (a w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  cases N with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]
      ring

private lemma rpow_neg_sub_succ_bounds {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) :
    0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-σ)) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx ↦ (Real.continuousAt_rpow_const x (-σ)
      (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (-σ)) (-σ * x ^ (-σ - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-σ))
    (fun x ↦ -σ * x ^ (-σ - 1)) (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsub_eq : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * c ^ (-(σ + 1)) := by
    rw [show (n : ℝ) + 1 - n = 1 by ring, div_one] at hslope
    rw [show -(σ + 1) = -σ - 1 by ring]; push_cast; linarith
  rw [hsub_eq]
  refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg hc_pos.le _), ?_⟩
  have hpow_ge : (n : ℝ) ^ 2 ≤ c ^ (σ + 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (2 : ℝ) ≤ σ + 1)
    simpa [Real.rpow_two] using h1.trans (Real.rpow_le_rpow hn_pos.le hc.1.le (by linarith))
  have hinv_le : c ^ (-(σ + 1)) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg hc_pos.le, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hpow_ge
  exact (mul_le_mul hσ2 hinv_le (Real.rpow_nonneg hc_pos.le _) zero_le_two).trans_eq (by ring)

private lemma tendsto_inv_riemannZeta_re_nhdsGT_one :
    Tendsto (fun σ : ℝ ↦ ((riemannZeta (σ : ℂ))⁻¹).re) (𝓝[>] 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - 1) * (riemannZeta₁ z)⁻¹) 1 :=
    (continuous_id.sub continuous_const).continuousAt.mul
      ((differentiable_riemannZeta₁.continuous.continuousAt).inv₀ (by simp))
  have ht0 : Tendsto (fun z : ℂ ↦ (z - 1) * (riemannZeta₁ z)⁻¹) (𝓝 1) (𝓝 0) := by
    simpa using hcont.tendsto
  have hc_tend : Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) * (riemannZeta₁ (σ : ℂ))⁻¹).re)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp
        (ht0.comp Complex.continuous_ofReal.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
  refine hc_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  rw [inv_riemannZeta_eq_sub_mul_of_ne_one (by exact_mod_cast hσ.ne')]

private lemma tsum_mertens_mul_inv_sub_succ_eq_zero :
    Summable (fun n : ℕ ↦ if 1 ≤ n then
        mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) else 0) ∧
      (∑' n : ℕ, if 1 ≤ n then
        mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) else 0) = 0 := by
  obtain ⟨C₂, hC₂, hM₂⟩ := exists_mertens_poly_bound 2
  let termAbel : ℝ → ℕ → ℝ := fun σ n ↦
    if 1 ≤ n then mertens n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) else 0
  let bound : ℕ → ℝ := fun n ↦
    if n < 3 then 4 else 2 * C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
  have hsum_bound : Summable bound := by
    refine (summable_congr_atTop ?_).mpr (summable_one_div_mul_log_sq.mul_left (2 * C₂))
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    simp only [bound, show ¬n < 3 by omega, ↓reduceIte]; ring
  have hbd_unif : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, ‖termAbel σ n‖ ≤ bound n := fun σ hσ n ↦ by
    by_cases hn1 : 1 ≤ n
    · obtain ⟨hsub_nn, hsub_le⟩ := rpow_neg_sub_succ_bounds hn1 hσ.1 hσ.2
      simp only [termAbel, bound, hn1, ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hsub_nn]
      by_cases hn3 : n < 3
      · simp only [hn3, ↓reduceIte]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have h1 : |mertens n| * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 2 / (n : ℝ) :=
          (mul_le_mul (abs_mertens_le (Nat.cast_nonneg n)) hsub_le hsub_nn
            (Nat.cast_nonneg n)).trans_eq (by field_simp)
        refine h1.trans ?_
        rw [div_le_iff₀ hn_pos]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
      · simp only [hn3, ↓reduceIte]
        have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have heq : (C₂ * (n : ℝ) / (Real.log (n : ℝ)) ^ (2 : ℝ)) * (2 / (n : ℝ) ^ 2) =
            2 * C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
          rw [Real.rpow_two]; field_simp
        exact (mul_le_mul (hM₂ (n : ℝ) hn3') hsub_le hsub_nn (by positivity)).trans_eq heq
    · rw [not_le, Nat.lt_one_iff] at hn1; subst hn1; simp [termAbel, bound]
  have hsum_one : Summable (termAbel 1) :=
    hsum_bound.of_norm_bounded (hbd_unif 1 ⟨le_rfl, one_le_two⟩)
  have hsum_eq : ∀ n : ℕ, termAbel 1 n =
      if 1 ≤ n then mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) else 0 := fun n ↦ by
    dsimp only [termAbel]; simp [Real.rpow_neg_one]
  refine ⟨hsum_one.congr hsum_eq, ?_⟩
  have h_id_gt1 : ∀ σ ∈ Set.Ioo (1 : ℝ) 2,
      ∑' n : ℕ, termAbel σ n = ((riemannZeta (σ : ℂ))⁻¹).re := fun σ hσ ↦ by
    have hσ1 : 1 < σ := hσ.1
    have hsum_L : LSeriesSummable (fun n ↦ (moebius n : ℂ)) (σ : ℂ) := by
      simpa using LSeriesSummable_moebius_iff.mpr (by simpa using hσ1)
    have hL_eq : LSeries (fun n ↦ (moebius n : ℂ)) (σ : ℂ) = (riemannZeta (σ : ℂ))⁻¹ := by
      simpa using PaperLib.ArithmeticFunction.LSeries_moebius (by simpa using hσ1)
    have htend_lhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * (n : ℝ) ^ (-σ))
        atTop (𝓝 ((riemannZeta (σ : ℂ))⁻¹).re) := by
      have hhas := hsum_L.LSeriesHasSum; rw [hL_eq] at hhas
      refine ((Complex.continuous_re.continuousAt.tendsto.comp hhas.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
      have hsum_range : ∑ n ∈ Finset.range (N + 1),
            LSeries.term (fun k ↦ (moebius k : ℂ)) (σ : ℂ) n =
          ∑ n ∈ Finset.Icc 1 N, (((moebius n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
          LSeries.term_zero, zero_add, show Nat.succ N = N + 1 from rfl,
          Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, Complex.ofReal_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_inv,
          Real.rpow_neg hn_pos.le]; simp
      have hre := congrArg Complex.re hsum_range; rw [Complex.re_sum] at hre
      simpa [Function.comp_def, Complex.ofReal_re] using hre
    have htend_bdry : Tendsto (fun N : ℕ ↦ mertens N * (N : ℝ) ^ (-σ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (N : ℝ) ^ (1 - σ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
        exact (mul_le_mul_of_nonneg_right (abs_mertens_le hN_pos.le)
          (Real.rpow_nonneg hN_pos.le _)).trans_eq (by
            rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add hN_pos, Real.rpow_one])
      · exact ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
          tendsto_natCast_atTop_atTop).congr fun N ↦ by
            simp only [Function.comp_def]; congr 1; ring
    have hsum_σ : Summable (termAbel σ) :=
      hsum_bound.of_norm_bounded (hbd_unif σ ⟨hσ.1.le, hσ.2.le⟩)
    have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, termAbel σ n) atTop
        (𝓝 (∑' n : ℕ, termAbel σ n)) := by
      refine hsum_σ.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
      cases N with
      | zero => simp
      | succ m =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]; simp [termAbel]
    have habel_eq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * (n : ℝ) ^ (-σ) =
        mertens N * (N : ℝ) ^ (-σ) + ∑ n ∈ Finset.Ico 1 N, termAbel σ n := fun N ↦ by
      rw [abel_sum_Icc (fun n ↦ (moebius n : ℝ)) (fun n ↦ (n : ℝ) ^ (-σ)) N]
      congr 1
      · simp [mertens_def]
      · exact Finset.sum_congr rfl fun n hn ↦ by
          simp [termAbel, (Finset.mem_Ico.mp hn).1, mertens_def]
    exact tendsto_nhds_unique (by simpa using htend_bdry.add htend_rhs) (htend_lhs.congr habel_eq)
  have htend_tsum : Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, termAbel σ n) (𝓝[>] 1)
      (𝓝 (∑' n : ℕ, termAbel 1 n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun k ↦ ?_) ?_
    · by_cases hk1 : 1 ≤ k
      · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hcont : Continuous (fun σ : ℝ ↦ termAbel σ k) := by
          simp only [termAbel, hk1, ↓reduceIte]
          exact continuous_const.mul ((continuous_const.rpow continuous_id.neg
            (fun _ ↦ Or.inl hk0)).sub (continuous_const.rpow continuous_id.neg
              (fun _ ↦ Or.inl (by positivity))))
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · simp [termAbel, hk1]
    · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ hσ
      exact hbd_unif σ ⟨hσ.1.le, hσ.2.le⟩
  have htend_zeta : Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, termAbel σ n) (𝓝[>] 1) (𝓝 0) :=
    tendsto_inv_riemannZeta_re_nhdsGT_one.congr' (by
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ hσ; exact (h_id_gt1 σ hσ).symm)
  simpa only [← hsum_eq] using tendsto_nhds_unique htend_tsum htend_zeta

/-- Polylogarithmic tail decay for `moebiusRecipPartialSum`: for every `A : ℝ`, there exists
`C > 0` such that `|moebiusRecipPartialSum N| ≤ C / (Real.log N) ^ A` for all `3 ≤ N`. -/
theorem exists_moebiusRecipPartialSum_poly_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      3 ≤ N → |moebiusRecipPartialSum N| ≤ C / (Real.log (N : ℝ)) ^ A := by
  let B : ℝ := max A 0; have hB0 : 0 ≤ B := le_max_right A 0
  obtain ⟨C₀, hC₀, hM₀⟩ := exists_mertens_poly_bound B
  obtain ⟨C₁, hC₁, hM₁⟩ := exists_mertens_poly_bound (B + 2)
  obtain ⟨hsum_h, htsum_h⟩ := tsum_mertens_mul_inv_sub_succ_eq_zero
  let h : ℕ → ℝ := fun n ↦
    if 1 ≤ n then mertens n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) else 0
  let S_log : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)
  have hS_nn : 0 ≤ S_log := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C₀ + C₁ * S_log, by positivity, fun N hN3 ↦ ?_⟩
  have hN3_r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < N)
  have habel : moebiusRecipPartialSum N = mertens N * (N : ℝ)⁻¹ + ∑ n ∈ Finset.range N, h n := by
    rw [moebiusRecipPartialSum_def]; simp_rw [div_eq_mul_inv]
    rw [abel_sum_Icc (fun n ↦ (moebius n : ℝ)) (fun n ↦ (n : ℝ)⁻¹) N]
    congr 1
    · simp [mertens_def]
    · have hsum_ico : ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ)) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) = ∑ n ∈ Finset.Ico 1 N, h n :=
        Finset.sum_congr rfl fun n hn ↦ by simp [h, (Finset.mem_Ico.mp hn).1, mertens_def]
      rw [hsum_ico, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp [h]
  have htail_eq : ∑ n ∈ Finset.range N, h n = - ∑' k : ℕ, h (k + N) := by
    have hadd := hsum_h.sum_add_tsum_nat_add N
    change ∑ i ∈ Finset.range N, h i + ∑' i : ℕ, h (i + N) = ∑' i : ℕ, h i at hadd
    rw [htsum_h] at hadd; linarith
  have htail_sum : Summable (fun k : ℕ ↦ h (k + N)) := (summable_nat_add_iff N).mpr hsum_h
  have hlog_tail : Summable (fun k : ℕ ↦
      1 / (((k + N : ℕ) : ℝ) * (Real.log ((k + N : ℕ) : ℝ)) ^ 2)) :=
    (summable_nat_add_iff N).mpr summable_one_div_mul_log_sq
  have htail_bd : ∀ k : ℕ, ‖h (k + N)‖ ≤ (C₁ / (Real.log (N : ℝ)) ^ B) *
      (1 / (((k + N : ℕ) : ℝ) * (Real.log ((k + N : ℕ) : ℝ)) ^ 2)) := fun k ↦ by
    have hkn1 : 1 ≤ k + N := by omega
    have hkn3 : (3 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + N)
    have hle_kn : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    have hpow_B := Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) hle_kn) hB0
    have hsub_nn : 0 ≤ (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) := by
      simpa only [Real.rpow_neg_one] using (rpow_neg_sub_succ_bounds hkn1 le_rfl one_le_two).1
    have hsub_le : (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) ≤
        1 / ((k + N : ℕ) : ℝ) ^ 2 := by
      have hpos1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by linarith
      rw [inv_sub_inv hpos1.ne' (by positivity), one_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    have hlog_kn_pos : 0 < Real.log ((k + N : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hpow_B2 : (Real.log ((k + N : ℕ) : ℝ)) ^ (B + 2) =
        (Real.log ((k + N : ℕ) : ℝ)) ^ B * (Real.log ((k + N : ℕ) : ℝ)) ^ 2 := by
      rw [Real.rpow_add hlog_kn_pos, Real.rpow_two]
    simp only [h, hkn1, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsub_nn]
    have h1 := (mul_le_mul (hM₁ ((k + N : ℕ) : ℝ) hkn3) hsub_le hsub_nn (by positivity)).trans_eq
      (by rw [hpow_B2]; field_simp : (C₁ * ((k + N : ℕ) : ℝ) /
        (Real.log ((k + N : ℕ) : ℝ)) ^ (B + 2)) * (1 / ((k + N : ℕ) : ℝ) ^ 2) =
        C₁ / (((k + N : ℕ) : ℝ) * (Real.log ((k + N : ℕ) : ℝ)) ^ B *
          (Real.log ((k + N : ℕ) : ℝ)) ^ 2))
    exact (h1.trans (by gcongr : _ ≤ C₁ / (((k + N : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ B *
      (Real.log ((k + N : ℕ) : ℝ)) ^ 2))).trans_eq (by ring)
  have hS_tail_le :
      ∑' k : ℕ, 1 / (((k + N : ℕ) : ℝ) * (Real.log ((k + N : ℕ) : ℝ)) ^ 2) ≤ S_log := by
    have hadd := summable_one_div_mul_log_sq.sum_add_tsum_nat_add N
    have hnn := Finset.sum_nonneg (s := Finset.range N)
      fun i _ ↦ (by positivity : 0 ≤ 1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ 2))
    dsimp only [S_log]; linarith
  have htail_norm : |∑ n ∈ Finset.range N, h n| ≤ C₁ * S_log / (Real.log (N : ℝ)) ^ B := by
    rw [htail_eq, abs_neg, ← Real.norm_eq_abs]
    have h1 := (norm_tsum_le_tsum_norm htail_sum.norm).trans
      (htail_sum.norm.tsum_le_tsum htail_bd (hlog_tail.mul_left _))
    rw [tsum_mul_left] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hS_tail_le (by positivity)).trans_eq (by ring))
  have hbdry_norm : |mertens N * (N : ℝ)⁻¹| ≤ C₀ / (Real.log (N : ℝ)) ^ B := by
    have hNinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [abs_mul, abs_of_nonneg hNinv_nn]
    exact (mul_le_mul_of_nonneg_right (hM₀ N hN3_r) hNinv_nn).trans_eq (by field_simp)
  have h1 : |moebiusRecipPartialSum N| ≤
      C₀ / (Real.log (N : ℝ)) ^ B + C₁ * S_log / (Real.log (N : ℝ)) ^ B := by
    rw [habel]; exact (abs_add_le _ _).trans (add_le_add hbdry_norm htail_norm)
  exact (h1.trans_eq (by ring)).trans (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hlogN_gt1) A)
    (Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (le_max_left A 0)))

/-- Euler's conditional series convergence: $\sum_{n=1}^{\infty} \mu(n) / n = 0$ in the sense of
partial sums `moebiusRecipPartialSum`. -/
theorem tendsto_moebiusRecipPartialSum :
    Tendsto moebiusRecipPartialSum Filter.atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_moebiusRecipPartialSum_poly_bound 1
  have h0 : Tendsto (fun N : ℕ ↦ C / Real.log (N : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  simpa only [Real.norm_eq_abs, Real.rpow_one] using hbd N hN

/-- Finset-interval form of Euler's conditional series convergence:
$\lim_{N \to \infty} \sum_{n=1}^{N} \mu(n) / n = 0$. -/
theorem tendsto_sum_Icc_moebius_div :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_moebiusRecipPartialSum

end ArithmeticFunction
