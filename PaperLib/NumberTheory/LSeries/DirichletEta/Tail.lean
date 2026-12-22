module

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic

import PaperLib.NumberTheory.LSeries.DirichletEta.Series

/-!
# Tails of the Dirichlet Eta Series, Paired Series Sign, and Reciprocal Floor Enclosures

This module develops the complex and real-axis tails of the alternating Dirichlet series for the
Dirichlet eta function
$\eta_n(s) = \lim_{N \to \infty} \sum_{k=n}^N \frac{(-1)^{k + 1}}{k^s}
\qquad (n \ge 1,\; \mathrm{Re}(s) > 0),$
their odd-even paired series representations and strict alternating signs along $(0, \infty)$, and
the strict telescoping comparison and reciprocal floor criteria used to determine
$\lfloor \eta_n(\sigma)^{-1} \rfloor$:

1. **Complex and real Dirichlet eta tails**: `dirichletEtaTail` and `dirichletEtaRealTail`,
   partial-sum convergence on $\mathrm{Re}(s) > 0$ and $(0, \infty)$, prefix-tail splitting
   $\eta(s) = \sum_{k=1}^{n-1} (-1)^{k + 1} k^{-s} + \eta_n(s)$, initial values
   $\eta_1(s) = \eta(s)$ and $\eta_1(\sigma) = \mathrm{Re}\,\eta(\sigma)$, one-step recurrence
   $\eta_n(s) = (-1)^{n + 1} n^{-s} + \eta_{n + 1}(s)$, real-axis compatibility
   `dirichletEtaTail_ofReal`, natural-exponent partial-sum formulas, and unconditional series
   representations on $\mathrm{Re}(s) > 1$.
2. **Paired series representations and strict alternating sign**: unconditional summability and
   `HasSum` / `tsum` identities expressing $\eta_{2m}(s)$ as the strictly negative paired series
   $\sum_{j=0}^\infty \bigl(-(2(m + j))^{-s} + (2(m + j) + 1)^{-s}\bigr)$ and $\eta_{2m - 1}(s)$ as
   the strictly positive paired series
   $\sum_{j=0}^\infty \bigl((2(m + j) - 1)^{-s} - (2(m + j))^{-s}\bigr)$ (together with their
   natural-exponent specializations), implying $\eta_n(s) < 0$ for even $n \ge 1$, $\eta_n(s) > 0$
   for odd $n$, and $\eta_n(s) \neq 0$ for all $n \ge 1$ and $s > 0$.
3. **Strict telescoping series bounds and reciprocal floor enclosures**: strict lower and upper
   telescoping comparisons `lt_tsum_of_tendsto_zero_of_sub_lt` and
   `tsum_lt_of_tendsto_zero_of_lt_sub`, exact reciprocal floor characterizations
   `floor_inv_eq_of_neg_bounds` ($m \le -2$) and `floor_inv_eq_of_pos_bounds` ($1 \le m$) from
   $\frac{1}{m + 1} < x < \frac{1}{m}$, and benchmark evaluations
   $\lfloor \eta_1(1)^{-1} \rfloor = 1$ and $\lfloor \eta_2(2)^{-1} \rfloor = -6$.

## Main declarations

- `dirichletEtaTail`, `dirichletEtaRealTail`: complex and real-axis $n$-th tails of the Dirichlet
  eta series.
- `tendsto_sum_Icc_dirichletEtaTail`, `dirichletEta_eq_sum_Ico_add_dirichletEtaTail`,
  `dirichletEtaTail_one_left`, `dirichletEtaTail_eq_add_succ`, `dirichletEtaTail_eq_tsum`:
  convergence, splitting, initial value, step recurrence, and $\mathrm{Re}(s) > 1$ series formula
  for `dirichletEtaTail`.
- `tendsto_sum_Icc_dirichletEtaRealTail`, `dirichletEtaTail_ofReal`, `dirichletEtaTail_ofReal_re`,
  `dirichletEtaTail_ofReal_im`, `dirichletEtaRealTail_one_left`,
  `dirichletEtaRealTail_eq_add_succ`, `dirichletEtaRealTail_natCast`,
  `tendsto_sum_Icc_nat_pow_dirichletEtaRealTail`, `dirichletEtaRealTail_eq_tsum`: real-axis
  convergence, complex compatibility, recurrence, and natural-exponent specialization.
- `summable_evenPair_dirichletEtaRealTail`, `hasSum_evenPair_dirichletEtaRealTail`,
  `dirichletEtaRealTail_two_mul_eq_tsum`, `summable_evenPair_nat_dirichletEtaRealTail`,
  `dirichletEtaRealTail_two_mul_natCast_eq_tsum`: paired series formulas for $\eta_{2m}(s)$.
- `summable_oddPair_dirichletEtaRealTail`, `hasSum_oddPair_dirichletEtaRealTail`,
  `dirichletEtaRealTail_two_mul_sub_one_eq_tsum`, `summable_oddPair_nat_dirichletEtaRealTail`,
  `dirichletEtaRealTail_two_mul_sub_one_natCast_eq_tsum`: paired series formulas for
  $\eta_{2m - 1}(s)$.
- `dirichletEtaRealTail_two_mul_neg`, `dirichletEtaRealTail_two_mul_sub_one_pos`,
  `dirichletEtaRealTail_neg_of_even`, `dirichletEtaRealTail_pos_of_odd`,
  `dirichletEtaRealTail_ne_zero`: strict alternating sign and nonvanishing on $(0, \infty)$.
- `lt_tsum_of_tendsto_zero_of_sub_lt`, `tsum_lt_of_tendsto_zero_of_lt_sub`,
  `floor_inv_eq_of_neg_bounds`, `floor_inv_eq_of_pos_bounds`, `floor_inv_eq_of_bounds`,
  `floor_inv_dirichletEtaRealTail_one_one`, `floor_inv_dirichletEtaRealTail_two_two`: strict
  telescoping comparisons, reciprocal floor enclosures, and benchmark evaluations.

## References

* Zhonghua Li, Lu Yan, *The reciprocals of tails of the alternating Riemann zeta function*,
  arXiv:2106.10001 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.DirichletEta

section ComplexAndRealTails

open Complex Filter Finset
open scoped Topology

/-- For $n \in \mathbb{N}$ and $s \in \mathbb{C}$, the $n$-th tail of the Dirichlet eta series,
$\eta_n(s) = \lim_{N \to \infty} \sum_{k=n}^N \frac{(-1)^{k + 1}}{k^s}$, defined via
`Filter.limUnder` along `Filter.atTop`. -/
noncomputable def dirichletEtaTail (n : ℕ) (s : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s)

/-- Explicit `Filter.limUnder` formula for `dirichletEtaTail`. -/
theorem dirichletEtaTail_def (n : ℕ) (s : ℂ) :
    dirichletEtaTail n s =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) := by
  rfl

/-- For $n \in \mathbb{N}$ and $s \in \mathbb{R}$, the real-axis $n$-th tail of the Dirichlet eta
series, $\eta_n(s) = \lim_{N \to \infty} \sum_{k=n}^N \frac{(-1)^{k + 1}}{k^s}$, defined via
`Filter.limUnder` along `Filter.atTop`. -/
noncomputable def dirichletEtaRealTail (n : ℕ) (s : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s)

/-- Explicit `Filter.limUnder` formula for `dirichletEtaRealTail`. -/
theorem dirichletEtaRealTail_def (n : ℕ) (s : ℝ) :
    dirichletEtaRealTail n s =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) := by
  rfl

private lemma sum_Icc_one_eq_sum_range_dirichletEtaTerm (s : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) =
      ∑ m ∈ Finset.range N, dirichletEtaTerm s m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hmem, ih, Finset.sum_range_succ, add_comm, dirichletEtaTerm_def]
    congr 1
    rw [show N + 1 + 1 = N + 2 by omega, pow_add, neg_one_sq, mul_one, Nat.cast_add, Nat.cast_one]

private lemma tendsto_sum_Icc_one_dirichletEta {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) atTop
      (𝓝 (dirichletEta s)) := by
  simp_rw [sum_Icc_one_eq_sum_range_dirichletEtaTerm]
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [dirichletEta_one]
    exact tendsto_sum_dirichletEtaTerm_one
  · rw [dirichletEta_eq_of_ne_one hs1]
    exact tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1

private lemma sum_Ico_add_sum_Icc_eq_sum_Icc {G : Type*} [AddCommMonoid G] (f : ℕ → G) {n N : ℕ}
    (hn : 1 ≤ n) (hN : n ≤ N) :
    (∑ k ∈ Finset.Ico 1 n, f k) + (∑ k ∈ Finset.Icc n N, f k) =
      ∑ k ∈ Finset.Icc 1 N, f k := by
  have h1 : Finset.Icc n N = Finset.Ico n (N + 1) := by ext k; simp
  have h2 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext k; simp
  rw [h1, h2]
  exact Finset.sum_Ico_consecutive f hn (by omega)

private lemma tendsto_sum_Icc_sub_prefix {n : ℕ} {s : ℂ} (hn : 1 ≤ n) (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) atTop
      (𝓝 (dirichletEta s - ∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s)) := by
  refine ((tendsto_sum_Icc_one_dirichletEta hs).sub_const
    (∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s)).congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  have hsplit := sum_Ico_add_sum_Icc_eq_sum_Icc
    (fun k ↦ (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) hn hN
  linear_combination -hsplit

/-- For every integer $n \ge 1$ and complex number $s$ with $\mathrm{Re}(s) > 0$, the truncated
alternating Dirichlet sums $\sum_{k=n}^N (-1)^{k + 1} / k^s$ converge as $N \to \infty$ to
`dirichletEtaTail n s`. -/
theorem tendsto_sum_Icc_dirichletEtaTail {n : ℕ} {s : ℂ} (hn : 1 ≤ n) (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) atTop
      (𝓝 (dirichletEtaTail n s)) := by
  have ht := tendsto_sum_Icc_sub_prefix hn hs
  rwa [dirichletEtaTail_def, ht.limUnder_eq]

/-- Prefix-tail splitting of the Dirichlet eta function on $\mathrm{Re}(s) > 0$: for every
$n \ge 1$, $\eta(s) = \sum_{k=1}^{n-1} (-1)^{k + 1} k^{-s} + \eta_n(s)$. -/
theorem dirichletEta_eq_sum_Ico_add_dirichletEtaTail {n : ℕ} {s : ℂ} (hn : 1 ≤ n)
    (hs : 0 < s.re) :
    dirichletEta s =
      (∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s) + dirichletEtaTail n s := by
  have hlim : dirichletEtaTail n s =
      dirichletEta s - ∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s := by
    rw [dirichletEtaTail_def, (tendsto_sum_Icc_sub_prefix hn hs).limUnder_eq]
  rw [hlim]
  ring

/-- At $n = 1$, the first tail `dirichletEtaTail 1 s` equals `dirichletEta s` whenever
$\mathrm{Re}(s) > 0$. -/
theorem dirichletEtaTail_one_left {s : ℂ} (hs : 0 < s.re) :
    dirichletEtaTail 1 s = dirichletEta s := by
  have h := dirichletEta_eq_sum_Ico_add_dirichletEtaTail le_rfl hs
  simpa using h.symm

/-- One-step recurrence for `dirichletEtaTail` on $\mathrm{Re}(s) > 0$: for $n \ge 1$,
$\eta_n(s) = (-1)^{n + 1} n^{-s} + \eta_{n + 1}(s)$. -/
theorem dirichletEtaTail_eq_add_succ {n : ℕ} {s : ℂ} (hn : 1 ≤ n) (hs : 0 < s.re) :
    dirichletEtaTail n s =
      (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ s + dirichletEtaTail (n + 1) s := by
  have h1 := dirichletEta_eq_sum_Ico_add_dirichletEtaTail hn hs
  have h2 := dirichletEta_eq_sum_Ico_add_dirichletEtaTail (by omega : 1 ≤ n + 1) hs
  rw [Finset.sum_Ico_succ_top hn] at h2
  linear_combination h2 - h1

/-- On the half-plane $\mathrm{Re}(s) > 1$, the shifted alternating series
$j \mapsto (-1)^{n + j + 1} / (n + j)^s$ ($n \ge 1$) converges absolutely. -/
theorem summable_dirichletEtaTail_term {n : ℕ} {s : ℂ} (hn : 1 ≤ n) (hs : 1 < s.re) :
    Summable (fun j : ℕ ↦ (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ s) := by
  have hsum : Summable (fun j : ℕ ↦ dirichletEtaTerm s (n - 1 + j)) :=
    (summable_dirichletEtaTerm_iff.mpr hs).comp_injective (add_right_injective (n - 1))
  refine hsum.congr fun j ↦ ?_
  rw [dirichletEtaTerm_def]
  have hnj : n - 1 + j + 1 = n + j := by omega
  have hexp : (-1 : ℂ) ^ (n + j + 1) = (-1 : ℂ) ^ (n - 1 + j) := by
    rw [show n + j + 1 = (n - 1 + j) + 2 by omega, pow_add, neg_one_sq, mul_one]
  rw [hexp, ← Nat.cast_add_one, hnj]

/-- On the half-plane $\mathrm{Re}(s) > 1$, `dirichletEtaTail n s` ($n \ge 1$) equals the
unconditional infinite sum $\sum_{j=0}^\infty (-1)^{n + j + 1} / (n + j)^s$. -/
theorem dirichletEtaTail_eq_tsum {n : ℕ} {s : ℂ} (hn : 1 ≤ n) (hs : 1 < s.re) :
    dirichletEtaTail n s =
      ∑' j : ℕ, (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hsum := summable_dirichletEtaTail_term hn hs
  have hpartial : ∀ M : ℕ,
      (∑ j ∈ Finset.range (M + 1), (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ s) =
        ∑ k ∈ Finset.Icc n (n + M), (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc n (n + (M + 1)) =
          insert (n + (M + 1)) (Finset.Icc n (n + M)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hmem : n + (M + 1) ∉ Finset.Icc n (n + M) := by simp
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert hmem, add_comm]
  have ht1 : Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1), (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ s)
      atTop (𝓝 (∑' j : ℕ, (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ s)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.Icc n (n + M), (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ s)
      atTop (𝓝 (dirichletEtaTail n s)) :=
    (tendsto_sum_Icc_dirichletEtaTail hn hs0).comp
      (tendsto_atTop_mono (fun M : ℕ ↦ Nat.le_add_left M n) tendsto_id)
  exact tendsto_nhds_unique (ht2.congr fun M ↦ (hpartial M).symm) ht1

private lemma ofReal_sum_Icc_dirichletEtaRealTail (n N : ℕ) (s : ℝ) :
    ((∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (s : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ofReal_cpow (Nat.cast_nonneg k), ofReal_natCast]

private lemma tendsto_sum_Icc_dirichletEtaTail_ofReal_re {n : ℕ} {s : ℝ} (hn : 1 ≤ n)
    (hs : 0 < s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) atTop
      (𝓝 (dirichletEtaTail n (s : ℂ)).re) := by
  have hc := (continuous_re.tendsto _).comp
    (tendsto_sum_Icc_dirichletEtaTail hn (by simpa using hs : 0 < (s : ℂ).re))
  refine hc.congr fun N ↦ ?_
  change ((∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (s : ℂ)).re) = _
  rw [← ofReal_sum_Icc_dirichletEtaRealTail, ofReal_re]

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the real truncated sums
$\sum_{k=n}^N (-1)^{k + 1} / k^s$ converge as $N \to \infty$ to `dirichletEtaRealTail n s`. -/
theorem tendsto_sum_Icc_dirichletEtaRealTail {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) atTop
      (𝓝 (dirichletEtaRealTail n s)) := by
  have ht := tendsto_sum_Icc_dirichletEtaTail_ofReal_re hn hs
  rwa [dirichletEtaRealTail_def, ht.limUnder_eq]

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the real part of the complex
tail `dirichletEtaTail n s` equals `dirichletEtaRealTail n s`. -/
theorem dirichletEtaTail_ofReal_re {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    (dirichletEtaTail n (s : ℂ)).re = dirichletEtaRealTail n s :=
  (tendsto_sum_Icc_dirichletEtaTail_ofReal_re hn hs).limUnder_eq.symm

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the imaginary part of
`dirichletEtaTail n s` vanishes. -/
theorem dirichletEtaTail_ofReal_im {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    (dirichletEtaTail n (s : ℂ)).im = 0 := by
  have hc := (continuous_im.tendsto _).comp
    (tendsto_sum_Icc_dirichletEtaTail hn (by simpa using hs : 0 < (s : ℂ).re))
  have h0 : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.Icc n N, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (s : ℂ)).im)
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    rw [← ofReal_sum_Icc_dirichletEtaRealTail, ofReal_im]
  exact tendsto_nhds_unique hc h0

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the complex tail
`dirichletEtaTail n s` coincides with the cast of `dirichletEtaRealTail n s`. -/
theorem dirichletEtaTail_ofReal {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    dirichletEtaTail n (s : ℂ) = (dirichletEtaRealTail n s : ℂ) := by
  apply Complex.ext
  · rw [dirichletEtaTail_ofReal_re hn hs, ofReal_re]
  · rw [dirichletEtaTail_ofReal_im hn hs, ofReal_im]

/-- Real-axis prefix-tail splitting on $(0, \infty)$: for $n \ge 1$ and $s > 0$,
$\mathrm{Re}\,\eta(s) = \sum_{k=1}^{n-1} (-1)^{k + 1} k^{-s} + \eta_n(s)$. -/
theorem dirichletEta_ofReal_re_eq_sum_Ico_add_dirichletEtaRealTail {n : ℕ} {s : ℝ} (hn : 1 ≤ n)
    (hs : 0 < s) :
    (dirichletEta (s : ℂ)).re =
      (∑ k ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) + dirichletEtaRealTail n s := by
  have h := congrArg Complex.re
    (dirichletEta_eq_sum_Ico_add_dirichletEtaTail hn (by simpa using hs : 0 < (s : ℂ).re))
  rw [add_re, dirichletEtaTail_ofReal_re hn hs] at h
  have hsum : ((∑ k ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (s : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofReal_cpow (Nat.cast_nonneg k), ofReal_natCast]
  rwa [← hsum, ofReal_re] at h

/-- At $n = 1$ and real $s > 0$, `dirichletEtaRealTail 1 s` equals `(dirichletEta s).re`. -/
theorem dirichletEtaRealTail_one_left {s : ℝ} (hs : 0 < s) :
    dirichletEtaRealTail 1 s = (dirichletEta (s : ℂ)).re := by
  rw [← dirichletEtaTail_ofReal_re le_rfl hs, dirichletEtaTail_one_left (by simpa using hs)]

/-- One-step recurrence for `dirichletEtaRealTail` on $(0, \infty)$: for $n \ge 1$ and $s > 0$,
$\eta_n(s) = (-1)^{n + 1} n^{-s} + \eta_{n + 1}(s)$. -/
theorem dirichletEtaRealTail_eq_add_succ {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    dirichletEtaRealTail n s =
      (-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ s + dirichletEtaRealTail (n + 1) s := by
  have h := congrArg Complex.re
    (dirichletEtaTail_eq_add_succ hn (by simpa using hs : 0 < (s : ℂ).re))
  have hterm : (((-1 : ℝ) ^ (n + 1) / (n : ℝ) ^ s : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ (s : ℂ) := by
    push_cast
    rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  rwa [dirichletEtaTail_ofReal_re hn hs, add_re,
    dirichletEtaTail_ofReal_re (by omega : 1 ≤ n + 1) hs, ← hterm, ofReal_re] at h

/-- For integers $n \ge 1$ and $s \ge 1$, the truncated sums with natural-number exponents
$\sum_{k=n}^N (-1)^{k + 1} / k^s$ converge as $N \to \infty$ to `dirichletEtaRealTail n s`. -/
theorem tendsto_sum_Icc_nat_pow_dirichletEtaRealTail {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) atTop
      (𝓝 (dirichletEtaRealTail n (s : ℝ))) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  simpa only [Real.rpow_natCast] using tendsto_sum_Icc_dirichletEtaRealTail hn hs'

/-- For integers $n \ge 1$ and $s \ge 1$, `dirichletEtaRealTail n s` equals the `Filter.limUnder`
limit of the natural-exponent partial sums $\sum_{k=n}^N (-1)^{k + 1} / k^s$. -/
theorem dirichletEtaRealTail_natCast {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    dirichletEtaRealTail n (s : ℝ) =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ ∑ k ∈ Finset.Icc n N, (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s) :=
  (tendsto_sum_Icc_nat_pow_dirichletEtaRealTail hn hs).limUnder_eq.symm

/-- For $n \ge 1$ and real $s > 1$, the shifted real alternating series
$j \mapsto (-1)^{n + j + 1} / (n + j)^s$ is summable. -/
theorem summable_dirichletEtaRealTail_term {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 1 < s) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ (n + j + 1) / ((n + j : ℕ) : ℝ) ^ s) := by
  have hc := Complex.reCLM.summable
    (summable_dirichletEtaTail_term hn (by simpa using hs : 1 < (s : ℂ).re))
  refine hc.congr fun j ↦ ?_
  have hterm : (((-1 : ℝ) ^ (n + j + 1) / ((n + j : ℕ) : ℝ) ^ s : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ (s : ℂ) := by
    rw [ofReal_div, ofReal_pow, ofReal_neg, ofReal_one,
      ofReal_cpow (Nat.cast_nonneg (n + j)), ofReal_natCast]
  change ((-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ (s : ℂ)).re = _
  rw [← hterm, ofReal_re]

/-- For $n \ge 1$ and real $s > 1$, `dirichletEtaRealTail n s` equals the unconditional infinite
sum $\sum_{j=0}^\infty (-1)^{n + j + 1} / (n + j)^s$. -/
theorem dirichletEtaRealTail_eq_tsum {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 1 < s) :
    dirichletEtaRealTail n s =
      ∑' j : ℕ, (-1 : ℝ) ^ (n + j + 1) / ((n + j : ℕ) : ℝ) ^ s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have h := congrArg Complex.re
    (dirichletEtaTail_eq_tsum hn (by simpa using hs : 1 < (s : ℂ).re))
  rw [dirichletEtaTail_ofReal_re hn hs0,
    Complex.re_tsum (summable_dirichletEtaTail_term hn (by simpa using hs))] at h
  rw [h]
  refine tsum_congr fun j ↦ ?_
  have hterm : (((-1 : ℝ) ^ (n + j + 1) / ((n + j : ℕ) : ℝ) ^ s : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n + j + 1) / ((n + j : ℕ) : ℂ) ^ (s : ℂ) := by
    rw [ofReal_div, ofReal_pow, ofReal_neg, ofReal_one,
      ofReal_cpow (Nat.cast_nonneg (n + j)), ofReal_natCast]
  rw [← hterm, ofReal_re]

end ComplexAndRealTails

section PairedSeriesAndSign

open Filter Finset
open scoped Topology

private lemma evenPair_term_neg {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (j : ℕ) :
    -(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s < 0 := by
  have hbase_pos : 0 < 2 * ((m + j : ℕ) : ℝ) := by
    have hmj : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + j)
    linarith
  have hlt : (2 * ((m + j : ℕ) : ℝ)) ^ s < (2 * ((m + j : ℕ) : ℝ) + 1) ^ s :=
    Real.rpow_lt_rpow hbase_pos.le (by linarith) hs
  have hdiv : 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s < 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hbase_pos s) hlt
  linarith

private lemma sum_range_evenPair_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K,
        (-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s)) =
      ∑ k ∈ Finset.Icc (2 * m) (2 * (m + K) - 1), (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ K ih =>
    have htop : 2 * (m + (K + 1)) - 1 = 2 * (m + K) + 1 := by omega
    have hIcc : Finset.Icc (2 * m) (2 * (m + K) + 1) =
        insert (2 * (m + K) + 1) (insert (2 * (m + K))
          (Finset.Icc (2 * m) (2 * (m + K) - 1))) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hm1 : 2 * (m + K) ∉ Finset.Icc (2 * m) (2 * (m + K) - 1) := by
      simp only [mem_Icc]; omega
    have hm2 : 2 * (m + K) + 1 ∉
        insert (2 * (m + K)) (Finset.Icc (2 * m) (2 * (m + K) - 1)) := by
      simp only [mem_insert, mem_Icc]; omega
    rw [Finset.sum_range_succ, ih, htop, hIcc, Finset.sum_insert hm2, Finset.sum_insert hm1]
    have hp1 : (-1 : ℝ) ^ (2 * (m + K) + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hp2 : (-1 : ℝ) ^ (2 * (m + K) + 1 + 1) = 1 := by
      rw [show 2 * (m + K) + 1 + 1 = 2 * (m + K + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hc1 : ((2 * (m + K) : ℕ) : ℝ) = 2 * ((m + K : ℕ) : ℝ) := by push_cast; ring
    have hc2 : ((2 * (m + K) + 1 : ℕ) : ℝ) = 2 * ((m + K : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hp1, hp2, hc1, hc2, neg_div]
    ring

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the paired series
$\sum_{j=0}^\infty \bigl(-(2(m + j))^{-s} + (2(m + j) + 1)^{-s}\bigr)$ converges unconditionally
in $\mathbb{R}$ to `dirichletEtaRealTail (2 * m) s`. -/
theorem hasSum_evenPair_dirichletEtaRealTail {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    HasSum
      (fun j : ℕ ↦ -(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s)
      (dirichletEtaRealTail (2 * m) s) := by
  have hsub : Tendsto (fun K : ℕ ↦ 2 * (m + K) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun K : ℕ ↦ ?_) tendsto_id
    change K ≤ 2 * (m + K) - 1
    omega
  have ht : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
        (-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s))
      atTop (𝓝 (dirichletEtaRealTail (2 * m) s)) := by
    simp_rw [sum_range_evenPair_eq_sum_Icc hm s]
    exact (tendsto_sum_Icc_dirichletEtaRealTail (by omega : 1 ≤ 2 * m) hs).comp hsub
  have ht_neg : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
        -(-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s))
      atTop (𝓝 (-dirichletEtaRealTail (2 * m) s)) :=
    ht.neg.congr fun _ ↦ by rw [Finset.sum_neg_distrib]
  have hhas_neg : HasSum
      (fun j : ℕ ↦ -(-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s))
      (-dirichletEtaRealTail (2 * m) s) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun j ↦ neg_nonneg.mpr (evenPair_term_neg hm hs j).le) _).mpr ht_neg
  convert hhas_neg.neg using 1
  · ext j; ring
  · ring

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the even-index paired series
$j \mapsto -(2(m + j))^{-s} + (2(m + j) + 1)^{-s}$ is summable in $\mathbb{R}$. -/
theorem summable_evenPair_dirichletEtaRealTail {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    Summable (fun j : ℕ ↦
      -(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s) :=
  (hasSum_evenPair_dirichletEtaRealTail hm hs).summable

/-- Even-index paired `tsum` formula for `dirichletEtaRealTail`: for $m \ge 1$ and $s > 0$,
$\eta_{2m}(s) = \sum_{j=0}^\infty \bigl(-(2(m + j))^{-s} + (2(m + j) + 1)^{-s}\bigr)$. -/
theorem dirichletEtaRealTail_two_mul_eq_tsum {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    dirichletEtaRealTail (2 * m) s =
      ∑' j : ℕ, (-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s) :=
  (hasSum_evenPair_dirichletEtaRealTail hm hs).tsum_eq.symm

/-- Natural-exponent `HasSum` formula for `dirichletEtaRealTail (2 * m) s` ($m \ge 1$,
$s \ge 1$). -/
theorem hasSum_evenPair_nat_dirichletEtaRealTail {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    HasSum
      (fun j : ℕ ↦ -(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s)
      (dirichletEtaRealTail (2 * m) (s : ℝ)) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  simpa only [Real.rpow_natCast] using hasSum_evenPair_dirichletEtaRealTail hm hs'

/-- For integers $m \ge 1$ and $s \ge 1$, the natural-exponent even-index paired series
$j \mapsto -(2(m + j))^{-s} + (2(m + j) + 1)^{-s}$ is summable in $\mathbb{R}$. -/
theorem summable_evenPair_nat_dirichletEtaRealTail {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    Summable (fun j : ℕ ↦
      -(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s) :=
  (hasSum_evenPair_nat_dirichletEtaRealTail hm hs).summable

/-- Natural-exponent even-index paired `tsum` formula for `dirichletEtaRealTail (2 * m) s`
($m \ge 1$, $s \ge 1$). -/
theorem dirichletEtaRealTail_two_mul_natCast_eq_tsum {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    dirichletEtaRealTail (2 * m) (s : ℝ) =
      ∑' j : ℕ, (-(1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + j : ℕ) : ℝ) + 1) ^ s) :=
  (hasSum_evenPair_nat_dirichletEtaRealTail hm hs).tsum_eq.symm

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the even-index real tail
`dirichletEtaRealTail (2 * m) s` is strictly negative. -/
theorem dirichletEtaRealTail_two_mul_neg {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    dirichletEtaRealTail (2 * m) s < 0 := by
  have hhas := (hasSum_evenPair_dirichletEtaRealTail hm hs).neg
  have h0 : 0 < -(-(1 / (2 * ((m + 0 : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + 0 : ℕ) : ℝ) + 1) ^ s) :=
    neg_pos.mpr (evenPair_term_neg hm hs 0)
  have hle : -(-(1 / (2 * ((m + 0 : ℕ) : ℝ)) ^ s) + 1 / (2 * ((m + 0 : ℕ) : ℝ) + 1) ^ s) ≤
      -dirichletEtaRealTail (2 * m) s := by
    simpa using le_hasSum hhas (0 : ℕ) fun j _ ↦ neg_nonneg.mpr (evenPair_term_neg hm hs j).le
  linarith

private lemma oddPair_term_pos {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (j : ℕ) :
    0 < 1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s := by
  have hmj : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + j)
  have hbase_pos : 0 < 2 * ((m + j : ℕ) : ℝ) - 1 := by linarith
  have hlt : (2 * ((m + j : ℕ) : ℝ) - 1) ^ s < (2 * ((m + j : ℕ) : ℝ)) ^ s :=
    Real.rpow_lt_rpow hbase_pos.le (by linarith) hs
  have hdiv : 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s < 1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hbase_pos s) hlt
  linarith

private lemma sum_range_oddPair_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K,
        (1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s)) =
      ∑ k ∈ Finset.Icc (2 * m - 1) (2 * (m + K) - 2), (-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ s := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ K ih =>
    have htop : 2 * (m + (K + 1)) - 2 = 2 * (m + K) := by omega
    have hIcc : Finset.Icc (2 * m - 1) (2 * (m + K)) =
        insert (2 * (m + K)) (insert (2 * (m + K) - 1)
          (Finset.Icc (2 * m - 1) (2 * (m + K) - 2))) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hm1 : 2 * (m + K) - 1 ∉ Finset.Icc (2 * m - 1) (2 * (m + K) - 2) := by
      simp only [mem_Icc]; omega
    have hm2 : 2 * (m + K) ∉
        insert (2 * (m + K) - 1) (Finset.Icc (2 * m - 1) (2 * (m + K) - 2)) := by
      simp only [mem_insert, mem_Icc]; omega
    rw [Finset.sum_range_succ, ih, htop, hIcc, Finset.sum_insert hm2, Finset.sum_insert hm1]
    have hp1 : (-1 : ℝ) ^ (2 * (m + K) - 1 + 1) = 1 := by
      rw [show 2 * (m + K) - 1 + 1 = 2 * (m + K) by omega, pow_mul, neg_one_sq, one_pow]
    have hp2 : (-1 : ℝ) ^ (2 * (m + K) + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hle : 1 ≤ 2 * (m + K) := by omega
    have hc1 : ((2 * (m + K) - 1 : ℕ) : ℝ) = 2 * ((m + K : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hc2 : ((2 * (m + K) : ℕ) : ℝ) = 2 * ((m + K : ℕ) : ℝ) := by push_cast; ring
    rw [hp1, hp2, hc1, hc2, neg_div]
    ring

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the odd-index paired series
$\sum_{j=0}^\infty \bigl((2(m + j) - 1)^{-s} - (2(m + j))^{-s}\bigr)$ converges unconditionally in
$\mathbb{R}$ to `dirichletEtaRealTail (2 * m - 1) s`. -/
theorem hasSum_oddPair_dirichletEtaRealTail {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    HasSum
      (fun j : ℕ ↦ 1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s)
      (dirichletEtaRealTail (2 * m - 1) s) := by
  have hsub : Tendsto (fun K : ℕ ↦ 2 * (m + K) - 2) atTop atTop := by
    refine tendsto_atTop_mono (fun K : ℕ ↦ ?_) tendsto_id
    change K ≤ 2 * (m + K) - 2
    omega
  have ht : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
        (1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s))
      atTop (𝓝 (dirichletEtaRealTail (2 * m - 1) s)) := by
    simp_rw [sum_range_oddPair_eq_sum_Icc hm s]
    exact (tendsto_sum_Icc_dirichletEtaRealTail (by omega : 1 ≤ 2 * m - 1) hs).comp hsub
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (oddPair_term_pos hm hs j).le) _).mpr ht

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the odd-index paired series
$j \mapsto (2(m + j) - 1)^{-s} - (2(m + j))^{-s}$ is summable in $\mathbb{R}$. -/
theorem summable_oddPair_dirichletEtaRealTail {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    Summable (fun j : ℕ ↦
      1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) :=
  (hasSum_oddPair_dirichletEtaRealTail hm hs).summable

/-- Odd-index paired `tsum` formula for `dirichletEtaRealTail`: for $m \ge 1$ and $s > 0$,
$\eta_{2m - 1}(s) = \sum_{j=0}^\infty \bigl((2(m + j) - 1)^{-s} - (2(m + j))^{-s}\bigr)$. -/
theorem dirichletEtaRealTail_two_mul_sub_one_eq_tsum {m : ℕ} {s : ℝ} (hm : 1 ≤ m)
    (hs : 0 < s) :
    dirichletEtaRealTail (2 * m - 1) s =
      ∑' j : ℕ, (1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) :=
  (hasSum_oddPair_dirichletEtaRealTail hm hs).tsum_eq.symm

/-- Natural-exponent `HasSum` formula for `dirichletEtaRealTail (2 * m - 1) s` ($m \ge 1$,
$s \ge 1$). -/
theorem hasSum_oddPair_nat_dirichletEtaRealTail {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    HasSum
      (fun j : ℕ ↦ 1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s)
      (dirichletEtaRealTail (2 * m - 1) (s : ℝ)) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  simpa only [Real.rpow_natCast] using hasSum_oddPair_dirichletEtaRealTail hm hs'

/-- For integers $m \ge 1$ and $s \ge 1$, the natural-exponent odd-index paired series
$j \mapsto (2(m + j) - 1)^{-s} - (2(m + j))^{-s}$ is summable in $\mathbb{R}$. -/
theorem summable_oddPair_nat_dirichletEtaRealTail {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    Summable (fun j : ℕ ↦
      1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) :=
  (hasSum_oddPair_nat_dirichletEtaRealTail hm hs).summable

/-- Natural-exponent odd-index paired `tsum` formula for `dirichletEtaRealTail (2 * m - 1) s`
($m \ge 1$, $s \ge 1$). -/
theorem dirichletEtaRealTail_two_mul_sub_one_natCast_eq_tsum {m s : ℕ} (hm : 1 ≤ m)
    (hs : 1 ≤ s) :
    dirichletEtaRealTail (2 * m - 1) (s : ℝ) =
      ∑' j : ℕ, (1 / (2 * ((m + j : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + j : ℕ) : ℝ)) ^ s) :=
  (hasSum_oddPair_nat_dirichletEtaRealTail hm hs).tsum_eq.symm

/-- For every integer $m \ge 1$ and positive real number $s > 0$, the odd-index real tail
`dirichletEtaRealTail (2 * m - 1) s` is strictly positive. -/
theorem dirichletEtaRealTail_two_mul_sub_one_pos {m : ℕ} {s : ℝ} (hm : 1 ≤ m) (hs : 0 < s) :
    0 < dirichletEtaRealTail (2 * m - 1) s := by
  have hhas := hasSum_oddPair_dirichletEtaRealTail hm hs
  have h0 : 0 < 1 / (2 * ((m + 0 : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + 0 : ℕ) : ℝ)) ^ s :=
    oddPair_term_pos hm hs 0
  have hle : 1 / (2 * ((m + 0 : ℕ) : ℝ) - 1) ^ s - 1 / (2 * ((m + 0 : ℕ) : ℝ)) ^ s ≤
      dirichletEtaRealTail (2 * m - 1) s := by
    simpa using le_hasSum hhas (0 : ℕ) fun j _ ↦ (oddPair_term_pos hm hs j).le
  linarith

/-- For every positive even integer $n \ge 1$ and positive real number $s > 0$,
`dirichletEtaRealTail n s < 0`. -/
theorem dirichletEtaRealTail_neg_of_even {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (heven : Even n)
    (hs : 0 < s) :
    dirichletEtaRealTail n s < 0 := by
  obtain ⟨m, rfl⟩ := heven
  rw [← two_mul]
  exact dirichletEtaRealTail_two_mul_neg (by omega : 1 ≤ m) hs

/-- For every odd natural number $n$ and positive real number $s > 0$,
`0 < dirichletEtaRealTail n s`. -/
theorem dirichletEtaRealTail_pos_of_odd {n : ℕ} {s : ℝ} (hodd : Odd n) (hs : 0 < s) :
    0 < dirichletEtaRealTail n s := by
  obtain ⟨k, rfl⟩ := hodd
  have heq : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
  rw [heq]
  exact dirichletEtaRealTail_two_mul_sub_one_pos (by omega : 1 ≤ k + 1) hs

/-- For every integer $n \ge 1$ and positive real number $s > 0$, `dirichletEtaRealTail n s ≠ 0`. -/
theorem dirichletEtaRealTail_ne_zero {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    dirichletEtaRealTail n s ≠ 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact (dirichletEtaRealTail_neg_of_even hn heven hs).ne
  · exact (dirichletEtaRealTail_pos_of_odd hodd hs).ne'

end PairedSeriesAndSign

section TelescopingAndReciprocalFloor

open Filter Finset
open scoped Topology

/-- Strict lower telescoping comparison: if $\sum_{j=0}^\infty a_j$ is summable, $b_j \to 0$ as
$j \to \infty$, and $b_j - b_{j + 1} < a_j$ for every $j \in \mathbb{N}$, then
$b_0 < \sum_{j=0}^\infty a_j$. -/
theorem lt_tsum_of_tendsto_zero_of_sub_lt {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j : ℕ, b j - b (j + 1) < a j) :
    b 0 < ∑' j : ℕ, a j := by
  have ha_shift : Summable (fun j : ℕ ↦ a (j + 1)) :=
    ha.comp_injective (add_left_injective 1)
  have hb_shift : Tendsto (fun N : ℕ ↦ b 1 - b (N + 1)) atTop (𝓝 (b 1)) := by
    simpa using tendsto_const_nhds.sub (hb.comp (tendsto_add_atTop_nat 1))
  have hpartial : ∀ N : ℕ, b 1 - b (N + 1) ≤ ∑ j ∈ Finset.range N, a (j + 1) := by
    intro N
    have htel : ∑ j ∈ Finset.range N, (b (j + 1) - b (j + 2)) = b 1 - b (N + 1) :=
      Finset.sum_range_sub' (fun j : ℕ ↦ b (j + 1)) N
    rw [← htel]
    exact Finset.sum_le_sum fun j _ ↦ (h (j + 1)).le
  have htail : b 1 ≤ ∑' j : ℕ, a (j + 1) :=
    le_of_tendsto_of_tendsto hb_shift ha_shift.hasSum.tendsto_sum_nat
      (Eventually.of_forall hpartial)
  rw [ha.tsum_eq_zero_add]
  linarith [h 0]

/-- Strict upper telescoping comparison: if $\sum_{j=0}^\infty a_j$ is summable, $b_j \to 0$ as
$j \to \infty$, and $a_j < b_j - b_{j + 1}$ for every $j \in \mathbb{N}$, then
$\sum_{j=0}^\infty a_j < b_0$. -/
theorem tsum_lt_of_tendsto_zero_of_lt_sub {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j : ℕ, a j < b j - b (j + 1)) :
    (∑' j : ℕ, a j) < b 0 := by
  have hneg := lt_tsum_of_tendsto_zero_of_sub_lt (a := fun j ↦ -a j) (b := fun j ↦ -b j)
    ha.neg (by simpa using hb.neg) (fun j ↦ by linarith [h j])
  rw [tsum_neg] at hneg
  linarith

/-- Reciprocal integer-part enclosure on the negative branch: if $m \in \mathbb{Z}$ satisfies
$m \le -2$ and $\frac{1}{m + 1} < x < \frac{1}{m}$, then $\lfloor x^{-1} \rfloor = m$. -/
theorem floor_inv_eq_of_neg_bounds {x : ℝ} {m : ℤ} (hm : m ≤ -2)
    (hlo : 1 / ((m : ℝ) + 1) < x) (hhi : x < 1 / (m : ℝ)) :
    ⌊x⁻¹⌋ = m := by
  have hm_le : (m : ℝ) ≤ -2 := by exact_mod_cast hm
  have hm_neg : (m : ℝ) < 0 := by linarith
  have hm1_neg : (m : ℝ) + 1 < 0 := by linarith
  have hx_neg : x < 0 := hhi.trans (div_neg_of_pos_of_neg one_pos hm_neg)
  have hx_inv_neg : x⁻¹ < 0 := inv_lt_zero.mpr hx_neg
  have h1 : (m : ℝ) < x⁻¹ := by
    have hmul : 1 < (m : ℝ) * x := by
      have := mul_lt_mul_of_neg_left hhi hm_neg
      rwa [mul_one_div_cancel hm_neg.ne] at this
    have := mul_lt_mul_of_neg_right hmul hx_inv_neg
    rwa [mul_inv_cancel_right₀ hx_neg.ne, one_mul] at this
  have h2 : x⁻¹ < (m : ℝ) + 1 := by
    have hmul : x * ((m : ℝ) + 1) < 1 := by
      have := mul_lt_mul_of_neg_right hlo hm1_neg
      rwa [one_div_mul_cancel hm1_neg.ne] at this
    have := mul_lt_mul_of_neg_left hmul hx_inv_neg
    rwa [mul_one, inv_mul_cancel_left₀ hx_neg.ne] at this
  exact Int.floor_eq_iff.mpr ⟨h1.le, h2⟩

/-- Reciprocal integer-part enclosure on the positive branch: if $m \in \mathbb{Z}$ satisfies
$1 \le m$ and $\frac{1}{m + 1} < x < \frac{1}{m}$, then $\lfloor x^{-1} \rfloor = m$. -/
theorem floor_inv_eq_of_pos_bounds {x : ℝ} {m : ℤ} (hm : 1 ≤ m)
    (hlo : 1 / ((m : ℝ) + 1) < x) (hhi : x < 1 / (m : ℝ)) :
    ⌊x⁻¹⌋ = m := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
  have hx_pos : 0 < x := (one_div_pos.mpr hm1_pos).trans hlo
  have h1 : (m : ℝ) < x⁻¹ := by
    have hmul : (m : ℝ) * x < 1 := by
      have := mul_lt_mul_of_pos_left hhi hm_pos
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    have := div_lt_div_of_pos_right hmul hx_pos
    rwa [mul_div_cancel_right₀ _ hx_pos.ne', one_div] at this
  have h2 : x⁻¹ < (m : ℝ) + 1 := by
    have hmul : 1 < x * ((m : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_right hlo hm1_pos
      rwa [one_div_mul_cancel hm1_pos.ne'] at this
    have := div_lt_div_of_pos_right hmul hx_pos
    rwa [mul_comm, mul_div_cancel_right₀ _ hx_pos.ne', one_div] at this
  exact Int.floor_eq_iff.mpr ⟨h1.le, h2⟩

/-- Combined reciprocal integer-part enclosure: if $m \in \mathbb{Z}$ satisfies either $m \le -2$
or $1 \le m$, and $\frac{1}{m + 1} < x < \frac{1}{m}$, then $\lfloor x^{-1} \rfloor = m$. -/
theorem floor_inv_eq_of_bounds {x : ℝ} {m : ℤ} (hm : m ≤ -2 ∨ 1 ≤ m)
    (hlo : 1 / ((m : ℝ) + 1) < x) (hhi : x < 1 / (m : ℝ)) :
    ⌊x⁻¹⌋ = m :=
  hm.elim (fun h ↦ floor_inv_eq_of_neg_bounds h hlo hhi)
    (fun h ↦ floor_inv_eq_of_pos_bounds h hlo hhi)

/-- Positive-branch benchmark check: at $n = 1$ and $s = 1$ (where $\eta_1(1) = \log 2$), the
reciprocal floor satisfies $\lfloor \eta_1(1)^{-1} \rfloor = 1$. -/
@[simp, grind =]
theorem floor_inv_dirichletEtaRealTail_one_one :
    ⌊(dirichletEtaRealTail 1 1)⁻¹⌋ = 1 := by
  have hstep1 := dirichletEtaRealTail_eq_add_succ (n := 1) (s := 1) le_rfl one_pos
  have hstep2 := dirichletEtaRealTail_eq_add_succ (n := 2) (s := 1) (by omega) one_pos
  have hneg2 : dirichletEtaRealTail 2 1 < 0 :=
    dirichletEtaRealTail_neg_of_even (by omega) ⟨1, rfl⟩ one_pos
  have hpos3 : 0 < dirichletEtaRealTail 3 1 :=
    dirichletEtaRealTail_pos_of_odd ⟨1, rfl⟩ one_pos
  norm_num at hstep1 hstep2
  exact floor_inv_eq_of_pos_bounds le_rfl (by norm_num; linarith) (by norm_num; linarith)

/-- Negative-branch benchmark check: at $n = 2$ and $s = 2$, the reciprocal floor satisfies
$\lfloor \eta_2(2)^{-1} \rfloor = -6$. -/
@[simp, grind =]
theorem floor_inv_dirichletEtaRealTail_two_two :
    ⌊(dirichletEtaRealTail 2 2)⁻¹⌋ = -6 := by
  have hs : (0 : ℝ) < 2 := two_pos
  have h2 := dirichletEtaRealTail_eq_add_succ (n := 2) (s := 2) (by omega) hs
  have h3 := dirichletEtaRealTail_eq_add_succ (n := 3) (s := 2) (by omega) hs
  have h4 := dirichletEtaRealTail_eq_add_succ (n := 4) (s := 2) (by omega) hs
  have h5 := dirichletEtaRealTail_eq_add_succ (n := 5) (s := 2) (by omega) hs
  have h6 := dirichletEtaRealTail_eq_add_succ (n := 6) (s := 2) (by omega) hs
  have h7 := dirichletEtaRealTail_eq_add_succ (n := 7) (s := 2) (by omega) hs
  have hpos7 : 0 < dirichletEtaRealTail 7 2 :=
    dirichletEtaRealTail_pos_of_odd ⟨3, rfl⟩ hs
  have hneg8 : dirichletEtaRealTail 8 2 < 0 :=
    dirichletEtaRealTail_neg_of_even (by omega) ⟨4, rfl⟩ hs
  norm_num at h2 h3 h4 h5 h6 h7
  exact floor_inv_eq_of_neg_bounds (by omega) (by norm_num; linarith) (by norm_num; linarith)

end TelescopingAndReciprocalFloor

end PaperLib.DirichletEta
