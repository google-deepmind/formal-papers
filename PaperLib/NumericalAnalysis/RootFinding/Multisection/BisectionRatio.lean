module

public import PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Error-Bound Linear Convergence and Cheng--Lu Bisection Ratio Analysis

This module develops two complementary convergence aspects of bisection ($N = 2$) and general
$N$-section root-finding under standard Lean axioms, built on
`PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic`:

1. **Geometric error-bound sequence $B_i = (b - a) / N^i$**
   (`PaperLib.NumericalAnalysis.multisectionBound`): exact recurrence $B_{i+1} = B_i / N$
   (specializing to $B_{i+1} = \frac{1}{2} B_i$ for bisection $N = 2$), linear convergence of the
   upper bound $B_i \to 0$, and arbitrary prescribed precision
   $\forall 0 < \varepsilon, \exists i, B_i \le \varepsilon$.
2. **Cheng--Lu (1985) sparse dyadic counterexample** (`PaperLib.NumericalAnalysis.chengLuRoot`):
   the root $p = \sum_{k=1}^{\infty} 2^{-k^2} \in (0, 1)$, for which every continuous function
   $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $f(0)\,f(1) < 0$ and unique root $p$ produces
   exact bisection brackets matching binary truncations of $p$. Along $i = (n + 1)^2 - 1$, the
   actual error ratio $|p_{i+1} - p| / |p_i - p|$ exceeds $2^{2n + 1}$ while dropping below $1/2$ at
   the very next step, refuting eventual monotonicity of error ratios, eventual error decrease,
   and quotient-linear convergence, contrasted with exact constant ratio $1/2$ on $x - 1/3$ over
   $[0, 1]$.

## Main definitions

- `PaperLib.NumericalAnalysis.multisectionBound`: worst-case $N$-section bracket error bound
  $B_i = (b - a) / N^i$.
- `PaperLib.NumericalAnalysis.chengLuTerm`: $k$-th term $2^{-(k+1)^2}$ of the sparse dyadic series.
- `PaperLib.NumericalAnalysis.chengLuRoot`: sparse dyadic root $p = \sum_{k=0}^\infty 2^{-(k+1)^2}$.
- `PaperLib.NumericalAnalysis.chengLuTrunc`: dyadic prefix sum $\sum_{k < \lfloor \sqrt{i} \rfloor}
  2^{-(k+1)^2}$.

## Main results

- **Worst-case error bound**: `PaperLib.NumericalAnalysis.multisectionBound_zero`,
  `PaperLib.NumericalAnalysis.multisectionBound_succ`,
  `PaperLib.NumericalAnalysis.multisectionBound_succ_two`,
  `PaperLib.NumericalAnalysis.multisectionBound_succ_le_half`,
  `PaperLib.NumericalAnalysis.multisectionBound_pos`,
  `PaperLib.NumericalAnalysis.multisectionBound_succ_div`,
  `PaperLib.NumericalAnalysis.exists_multisectionBound_le`,
  `PaperLib.NumericalAnalysis.tendsto_multisectionBound_zero`,
  `PaperLib.NumericalAnalysis.abs_multisectionMidpoint_sub_le_multisectionBound`,
  `PaperLib.NumericalAnalysis.exists_root_forall_abs_multisectionMidpoint_sub_le_multisectionBound`.
- **Cheng--Lu counterexample**: `PaperLib.NumericalAnalysis.summable_chengLuTerm`,
  `PaperLib.NumericalAnalysis.chengLuRoot_mem_Ioo`,
  `PaperLib.NumericalAnalysis.chengLuRoot_approx`,
  `PaperLib.NumericalAnalysis.multisectionBracket_chengLu_eq`,
  `PaperLib.NumericalAnalysis.multisectionMidpoint_chengLu_eq`,
  `PaperLib.NumericalAnalysis.multisectionMidpoint_chengLu_ne`,
  `PaperLib.NumericalAnalysis.abs_multisectionMidpoint_chengLu_sq_pred_lt`,
  `PaperLib.NumericalAnalysis.abs_multisectionMidpoint_chengLu_sq_gt`,
  `PaperLib.NumericalAnalysis.chengLu_error_ratio_gt`,
  `PaperLib.NumericalAnalysis.chengLu_error_ratio_succ_sq_lt`,
  `PaperLib.NumericalAnalysis.chengLu_not_eventually_antitone_ratio`,
  `PaperLib.NumericalAnalysis.chengLu_not_eventually_antitone_error`,
  `PaperLib.NumericalAnalysis.chengLu_not_quotient_linear`.
- **Linear-convergence contrast**: `PaperLib.NumericalAnalysis.bisection_sub_one_third_error_eq`,
  `PaperLib.NumericalAnalysis.bisection_sub_one_third_ratio_eq`.

## References

- E. H. Kaufman and T. D. Lenker, *Linear Convergence and the Bisection Algorithm*, The American
  Mathematical Monthly 93 (1986), DOI `10.1080/00029890.1986.11971744`.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, DOI `10.1017/cbo9780511801181`.
* J. S. C. Prentice, *Efficiency of the Multisection Method*, arXiv:2303.03314 (2023) (source
  licensed under CC BY 4.0).

## Tags

root finding, bisection, linear convergence, error ratio, sparse dyadic counterexample
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter Topology

section ErrorBound

/-- Worst-case $N$-section bracket error bound $B_i = (b - a) / N^i$ after $i$ iterations on
$[a, b]$. -/
noncomputable def multisectionBound (a b : ℝ) (N i : ℕ) : ℝ :=
  (b - a) / (N : ℝ) ^ i

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.multisectionBound`. -/
lemma multisectionBound_def (a b : ℝ) (N i : ℕ) :
    multisectionBound a b N i = (b - a) / (N : ℝ) ^ i := by rfl

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.multisectionBound`. -/
lemma multisectionBound_apply (a b : ℝ) (N i : ℕ) :
    multisectionBound a b N i = (b - a) / (N : ℝ) ^ i := by rfl

/-- Initial error bound $B_0 = b - a$. -/
theorem multisectionBound_zero (a b : ℝ) (N : ℕ) :
    multisectionBound a b N 0 = b - a := by
  simp [multisectionBound_def]

/-- Exact single-step recurrence $B_{i+1} = B_i / N$. -/
theorem multisectionBound_succ (a b : ℝ) (N i : ℕ) :
    multisectionBound a b N (i + 1) = multisectionBound a b N i / (N : ℝ) := by
  simp only [multisectionBound_def, pow_succ, div_div]

/-- Bisection ($N = 2$) bound recurrence $B_{i+1} = \frac{1}{2} B_i$. -/
theorem multisectionBound_succ_two (a b : ℝ) (i : ℕ) :
    multisectionBound a b 2 (i + 1) = (1 / 2 : ℝ) * multisectionBound a b 2 i := by
  rw [multisectionBound_succ]
  norm_num [div_eq_mul_inv, mul_comm]

/-- Bisection bound inequality $B_{i+1} \le \frac{1}{2} B_i$ for all $i \in \mathbb{N}$. -/
theorem multisectionBound_succ_le_half (a b : ℝ) (i : ℕ) :
    multisectionBound a b 2 (i + 1) ≤ (1 / 2 : ℝ) * multisectionBound a b 2 i :=
  (multisectionBound_succ_two a b i).le

/-- Strict positivity of $B_i$ over $\mathbb{R}$ when $a < b$ and $0 < N$. -/
theorem multisectionBound_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    0 < multisectionBound a b N i := by
  rw [multisectionBound_def]
  exact div_pos (sub_pos.mpr hab) (pow_pos (Nat.cast_pos.mpr hN) i)

/-- Constant error-bound ratio $B_{i+1} / B_i = 1 / N$ when $a < b$ and $0 < N$. -/
theorem multisectionBound_succ_div {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    multisectionBound a b N (i + 1) / multisectionBound a b N i = (1 : ℝ) / (N : ℝ) := by
  have hB : multisectionBound a b N i ≠ 0 := (multisectionBound_pos hab hN i).ne'
  rw [multisectionBound_succ, div_div, mul_comm (N : ℝ) (multisectionBound a b N i),
    ← div_div, div_self hB]

/-- Arbitrary tolerance achievement for the error bound: for any $a < b$, $\varepsilon > 0$, and
$N \ge 2$, there exists an iteration count $i$ with $B_i \le \varepsilon$. -/
theorem exists_multisectionBound_le {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ i : ℕ, multisectionBound a b N i ≤ ε :=
  ⟨Nat.ceil (Real.log ((b - a) / ε) / Real.log (N : ℝ)),
    (div_pow_le_iff_natCeil_le hab hε hN _).mpr le_rfl⟩

/-- Linear convergence of the upper bound sequence $B_i \to 0$ as $i \to \infty$ for $N \ge 2$. -/
theorem tendsto_multisectionBound_zero (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (multisectionBound a b N) atTop (𝓝 0) :=
  (tendsto_width_div_pow_zero a b hN).congr fun i ↦ (multisectionBound_def a b N i).symm

/-- Root error bounded by `multisectionBound`: under continuity and $f(a) f(b) \le 0$ on
$[a, b]$ with $0 < N$, every step $i$ admits a root $p \in [a, b]$ with
$|p_i - p| \le \frac{1}{2} B_i$ and $|p_i - p| \le B_i$. -/
theorem abs_multisectionMidpoint_sub_le_multisectionBound {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (hsign : f a * f b ≤ 0) (i : ℕ) :
    ∃ p ∈ Set.Icc a b, f p = 0 ∧
      |multisectionMidpoint f N a b i - p| ≤ multisectionBound a b N i / 2 ∧
      |multisectionMidpoint f N a b i - p| ≤ multisectionBound a b N i := by
  obtain ⟨p, hp_mem, hp_root, hp_half, hp_full⟩ :=
    exists_root_abs_multisectionMidpoint_sub_le hf hab hN hsign i
  refine ⟨p, hp_mem, hp_root, ?_, ?_⟩
  · simpa only [multisectionBound_def, div_div, mul_comm ((N : ℝ) ^ i) 2] using hp_half
  · simpa only [multisectionBound_def] using hp_full

/-- Fixed-root error bounded by `multisectionBound`: under continuity and $f(a) f(b) \le 0$ on
$[a, b]$ with $2 \le N$, there exists a single fixed root $p \in [a, b]$ satisfying
$|p_i - p| \le \frac{1}{2} B_i$ and $|p_i - p| \le B_i$ for every $i \in \mathbb{N}$, with
$p_i \to p$. -/
theorem exists_root_forall_abs_multisectionMidpoint_sub_le_multisectionBound
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b)
    {N : ℕ} (hN : 2 ≤ N) (hsign : f a * f b ≤ 0) :
    ∃ p ∈ Set.Icc a b, f p = 0 ∧
      (∀ i : ℕ,
        |multisectionMidpoint f N a b i - p| ≤ multisectionBound a b N i / 2 ∧
        |multisectionMidpoint f N a b i - p| ≤ multisectionBound a b N i) ∧
      Tendsto (multisectionMidpoint f N a b) atTop (𝓝 p) := by
  obtain ⟨p, hp_mem, hp_root, hbounds, htend⟩ :=
    exists_root_forall_abs_multisectionMidpoint_sub_le hf hab hN hsign
  refine ⟨p, hp_mem, hp_root, fun i ↦ ?_, htend⟩
  obtain ⟨hhalf, hfull⟩ := hbounds i
  refine ⟨?_, ?_⟩
  · simpa only [multisectionBound_def, div_div, mul_comm ((N : ℝ) ^ i) 2] using hhalf
  · simpa only [multisectionBound_def] using hfull

end ErrorBound

section ChengLu

/-- $k$-th term $2^{-(k+1)^2}$ of the Cheng--Lu sparse dyadic series ($k \in \mathbb{N}$). -/
noncomputable def chengLuTerm (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℤ))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.chengLuTerm`. -/
lemma chengLuTerm_def (k : ℕ) :
    chengLuTerm k = (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℤ)) := by rfl

private lemma chengLuTerm_pos (k : ℕ) : 0 < chengLuTerm k := by
  rw [chengLuTerm_def]
  positivity

private lemma chengLuTerm_shift_le (m r : ℕ) :
    chengLuTerm (m + r) ≤ (2 : ℝ) ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) * (1 / 8 : ℝ) ^ r := by
  have hr : r ≤ r ^ 2 := by
    rcases r with _ | r <;> nlinarith
  have hsq : (m + r + 1) ^ 2 = (m + 1) ^ 2 + 2 * m * r + 2 * r + r ^ 2 := by ring
  have hexp : (m + 1) ^ 2 + 3 * r ≤ (m + r + 1) ^ 2 := by omega
  have hz : (2 : ℝ) ^ (-(((m + r + 1) ^ 2 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-(((m + 1) ^ 2 + 3 * r : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hsplit : (2 : ℝ) ^ (-(((m + 1) ^ 2 + 3 * r : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) * (1 / 8 : ℝ) ^ r := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [show -((3 : ℤ) * (r : ℤ)) = (-3 : ℤ) * (r : ℤ) by ring, zpow_mul, zpow_natCast]
    norm_num
  simpa only [chengLuTerm_def, hsplit] using hz

/-- Summability of `PaperLib.NumericalAnalysis.chengLuTerm`. -/
theorem summable_chengLuTerm : Summable chengLuTerm := by
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
  refine Summable.of_nonneg_of_le (fun k ↦ (chengLuTerm_pos k).le) (fun k ↦ ?_) hgeom
  simpa using chengLuTerm_shift_le 0 k

/-- The Cheng--Lu root $p = \sum_{k=0}^{\infty} 2^{-(k+1)^2} = \sum_{k=1}^{\infty} 2^{-k^2}$. -/
noncomputable def chengLuRoot : ℝ :=
  ∑' k : ℕ, chengLuTerm k

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.chengLuRoot`. -/
lemma chengLuRoot_def : chengLuRoot = ∑' k : ℕ, chengLuTerm k := by rfl

/-- Dyadic prefix sum $\sum_{(k+1)^2 \le i} 2^{-(k+1)^2} = \sum_{k < \lfloor \sqrt{i} \rfloor}
2^{-(k+1)^2}$. -/
noncomputable def chengLuTrunc (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (Nat.sqrt i), chengLuTerm k

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.chengLuTrunc`. -/
lemma chengLuTrunc_def (i : ℕ) :
    chengLuTrunc i = ∑ k ∈ Finset.range (Nat.sqrt i), chengLuTerm k := by rfl

/-- Initial dyadic prefix sum $S_0 = 0$. -/
@[simp, grind =]
lemma chengLuTrunc_zero : chengLuTrunc 0 = 0 := by
  simp [chengLuTrunc_def]

private lemma natSqrt_sq (n : ℕ) : Nat.sqrt (n ^ 2) = n := by
  simp [sq]

private lemma chengLuTrunc_nonneg (i : ℕ) : 0 ≤ chengLuTrunc i :=
  Finset.sum_nonneg fun k _ ↦ (chengLuTerm_pos k).le

private lemma chengLu_tail_eq (i : ℕ) :
    chengLuRoot - chengLuTrunc i = ∑' r : ℕ, chengLuTerm (Nat.sqrt i + r) := by
  have hsplit := summable_chengLuTerm.sum_add_tsum_nat_add (Nat.sqrt i)
  simp_rw [Nat.add_comm _ (Nat.sqrt i)] at hsplit
  rw [chengLuRoot_def, chengLuTrunc_def]
  linarith [hsplit]

private lemma summable_chengLuTerm_shift (m : ℕ) :
    Summable (fun r : ℕ ↦ chengLuTerm (m + r)) :=
  summable_chengLuTerm.comp_injective (add_right_injective m)

private lemma chengLu_tail_gt (i : ℕ) :
    chengLuTerm (Nat.sqrt i) < chengLuRoot - chengLuTrunc i := by
  have hs := summable_chengLuTerm_shift (Nat.sqrt i)
  have htsum : ∑' r : ℕ, chengLuTerm (Nat.sqrt i + r) =
      chengLuTerm (Nat.sqrt i) + ∑' r : ℕ, chengLuTerm (Nat.sqrt i + (r + 1)) := by
    simpa [add_assoc] using hs.tsum_eq_zero_add
  have hrem_pos : 0 < ∑' r : ℕ, chengLuTerm (Nat.sqrt i + (r + 1)) :=
    (hs.comp_injective (add_left_injective 1)).tsum_pos
      (fun r ↦ (chengLuTerm_pos _).le) 0 (chengLuTerm_pos _)
  linarith [chengLu_tail_eq i, htsum]

private lemma chengLu_tail_le (i : ℕ) :
    chengLuRoot - chengLuTrunc i ≤
      (8 / 7 : ℝ) * (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) := by
  have hs := summable_chengLuTerm_shift (Nat.sqrt i)
  have hgeom : Summable (fun r : ℕ ↦
      (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) * (1 / 8 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∑' r : ℕ, chengLuTerm (Nat.sqrt i + r) ≤
      ∑' r : ℕ, (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) * (1 / 8 : ℝ) ^ r :=
    hs.tsum_le_tsum (fun r ↦ chengLuTerm_shift_le (Nat.sqrt i) r) hgeom
  have hcalc : ∑' r : ℕ,
      (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) * (1 / 8 : ℝ) ^ r =
      (8 / 7 : ℝ) * (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [chengLu_tail_eq i]
  exact hle.trans_eq hcalc

/-- The Cheng--Lu root lies strictly in $(0, 1)$, and in fact in $(1/2, 1)$. -/
theorem chengLuRoot_mem_Ioo : chengLuRoot ∈ Set.Ioo (0 : ℝ) 1 := by
  have hgt : (1 / 2 : ℝ) < chengLuRoot := by
    have h := chengLu_tail_gt 0
    rw [chengLuTrunc_zero, Nat.sqrt_zero, sub_zero, chengLuTerm_def] at h
    simpa using h
  have hlt : chengLuRoot < 1 := by
    have h := chengLu_tail_le 0
    rw [chengLuTrunc_zero, Nat.sqrt_zero, sub_zero] at h
    have hnum : (8 / 7 : ℝ) * (2 : ℝ) ^ (-(((0 + 1) ^ 2 : ℕ) : ℤ)) < 1 := by norm_num
    exact h.trans_lt hnum
  exact ⟨by linarith, hlt⟩

/-- Numerical enclosure $|p - 0.564468413605939| < 10^{-11}$ for
`PaperLib.NumericalAnalysis.chengLuRoot` (comparing with the truncated binary expansion
`0.564468413605939`). -/
theorem chengLuRoot_approx :
    |chengLuRoot - (564468413605939 : ℝ) / 10 ^ 15| < (10 : ℝ) ^ (-(11 : ℤ)) := by
  have hsq : Nat.sqrt 49 = 7 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num, natSqrt_sq]
  have hsum : chengLuTrunc 49 =
      (2 : ℝ) ^ (-(1 : ℤ)) + (2 : ℝ) ^ (-(4 : ℤ)) + (2 : ℝ) ^ (-(9 : ℤ)) +
      (2 : ℝ) ^ (-(16 : ℤ)) + (2 : ℝ) ^ (-(25 : ℤ)) + (2 : ℝ) ^ (-(36 : ℤ)) +
      (2 : ℝ) ^ (-(49 : ℤ)) := by
    rw [chengLuTrunc_def, hsq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      chengLuTerm_def]
    norm_num
  have hgt := chengLu_tail_gt 49
  have hle := chengLu_tail_le 49
  rw [hsq] at hgt hle
  have hlow : (0 : ℝ) < chengLuRoot - chengLuTrunc 49 :=
    (chengLuTerm_pos 7).trans hgt
  have hhigh : chengLuRoot - chengLuTrunc 49 ≤ (8 / 7 : ℝ) * (2 : ℝ) ^ (-(64 : ℤ)) := by
    simpa using hle
  rw [abs_lt]
  norm_num [hsum] at hlow hhigh ⊢
  constructor <;> linarith

private lemma sqrt_succ_dichotomy (i : ℕ) :
    (i + 1 = (Nat.sqrt i + 1) ^ 2 ∧ Nat.sqrt (i + 1) = Nat.sqrt i + 1) ∨
      (i + 2 ≤ (Nat.sqrt i + 1) ^ 2 ∧ Nat.sqrt (i + 1) = Nat.sqrt i) := by
  set m := Nat.sqrt i
  have hm_lt : i < (m + 1) ^ 2 := Nat.lt_succ_sqrt' i
  rcases lt_or_ge (i + 1) ((m + 1) ^ 2) with hlt | hge
  · right
    refine ⟨hlt, ?_⟩
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hlt))
      (Nat.sqrt_le_sqrt (Nat.le_succ i))
  · left
    have heq : i + 1 = (m + 1) ^ 2 := by omega
    refine ⟨heq, ?_⟩
    rw [heq, natSqrt_sq]

private lemma chengLuRoot_mem_step_bracket (i : ℕ) :
    chengLuTrunc i < chengLuRoot ∧
      chengLuRoot < chengLuTrunc i + (2 : ℝ) ^ (-(i : ℤ)) := by
  have hlow : chengLuTrunc i < chengLuRoot := by
    linarith [chengLuTerm_pos (Nat.sqrt i), chengLu_tail_gt i]
  have hsq_ge : i + 1 ≤ (Nat.sqrt i + 1) ^ 2 := Nat.lt_succ_sqrt' i
  have hpow : (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have htail := (chengLu_tail_le i).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hhalf : (8 / 7 : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(i : ℤ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℤ)) := by positivity
    rw [show -((i + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(i : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (8 / 7 : ℝ) * ((2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-(i : ℤ))) =
        (4 / 7 : ℝ) * (2 : ℝ) ^ (-(i : ℤ)) by norm_num; ring]
    linarith
  exact ⟨hlow, by linarith⟩

private lemma chengLuRoot_midpoint_dichotomy (i : ℕ) :
    (i + 1 = (Nat.sqrt i + 1) ^ 2 ∧
      chengLuTrunc (i + 1) = chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) ∧
      chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < chengLuRoot) ∨
    (i + 2 ≤ (Nat.sqrt i + 1) ^ 2 ∧
      chengLuTrunc (i + 1) = chengLuTrunc i ∧
      chengLuRoot < chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) := by
  rcases sqrt_succ_dichotomy i with ⟨heq, hsq⟩ | ⟨hle, hsq⟩
  · left
    have htr : chengLuTrunc (i + 1) =
        chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      rw [chengLuTrunc_def, hsq, Finset.sum_range_succ, ← chengLuTrunc_def, chengLuTerm_def, ← heq]
    have hgt : chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < chengLuRoot := by
      rw [← htr]
      exact (chengLuRoot_mem_step_bracket (i + 1)).1
    exact ⟨heq, htr, hgt⟩
  · right
    have htr : chengLuTrunc (i + 1) = chengLuTrunc i := by
      rw [chengLuTrunc_def, hsq, chengLuTrunc_def]
    have hpow : (2 : ℝ) ^ (-(((Nat.sqrt i + 1) ^ 2 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have htail := (chengLu_tail_le i).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    have hhalf : (8 / 7 : ℝ) * (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) <
        (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by positivity
      rw [show -((i + 2 : ℕ) : ℤ) = (-1 : ℤ) + -((i + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (8 / 7 : ℝ) * ((2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) =
          (4 / 7 : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) by norm_num; ring]
      linarith
    exact ⟨hle, htr, by linarith⟩

private lemma sign_change_same_side_left {f : ℝ → ℝ} {a b p x : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hp : p ∈ Set.Icc a b) (huniq : ∀ q ∈ Set.Icc a b, f q = 0 → q = p)
    (hax : a ≤ x) (hxp : x < p) :
    0 < f a * f x := by
  by_contra hle
  push Not at hle
  have hf_sub : ContinuousOn f (Set.Icc a x) :=
    hf.mono (Set.Icc_subset_Icc_right (hxp.le.trans hp.2))
  obtain ⟨q, hq_mem, hq_root⟩ : ∃ q ∈ Set.Icc a x, f q = 0 := by
    rcases mul_nonpos_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hax hf_sub ⟨h2, h1⟩
    · exact intermediate_value_Icc hax hf_sub ⟨h1, h2⟩
  have hqp := huniq q ⟨hq_mem.1, hq_mem.2.trans (hxp.le.trans hp.2)⟩ hq_root
  linarith [hq_mem.2, hqp]

private lemma sign_change_same_side_right {f : ℝ → ℝ} {a b p y : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hp : p ∈ Set.Icc a b) (huniq : ∀ q ∈ Set.Icc a b, f q = 0 → q = p)
    (hpy : p < y) (hyb : y ≤ b) :
    0 < f y * f b := by
  by_contra hle
  push Not at hle
  have hf_sub : ContinuousOn f (Set.Icc y b) :=
    hf.mono (Set.Icc_subset_Icc_left (hp.1.trans hpy.le))
  obtain ⟨q, hq_mem, hq_root⟩ : ∃ q ∈ Set.Icc y b, f q = 0 := by
    rcases mul_nonpos_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hyb hf_sub ⟨h2, h1⟩
    · exact intermediate_value_Icc hyb hf_sub ⟨h1, h2⟩
  have hqp := huniq q ⟨(hp.1.trans hpy.le).trans hq_mem.1, hq_mem.2⟩ hq_root
  linarith [hq_mem.1, hqp]

private lemma mul_pos_on_sub_left {f : ℝ → ℝ} {a b p u m : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hp : p ∈ Set.Icc a b) (huniq : ∀ q ∈ Set.Icc a b, f q = 0 → q = p)
    (hau : a ≤ u) (hup : u < p) (hum : u ≤ m) (hmp : m < p) :
    0 < f u * f m := by
  have hu := sign_change_same_side_left hf hp huniq hau hup
  have hm := sign_change_same_side_left hf hp huniq (hau.trans hum) hmp
  have hprod : 0 < f a ^ 2 * (f u * f m) := by
    have heq : f a ^ 2 * (f u * f m) = (f a * f u) * (f a * f m) := by ring
    rw [heq]
    exact mul_pos hu hm
  exact pos_of_mul_pos_right hprod (sq_nonneg (f a))

private lemma mul_neg_on_sub_cross {f : ℝ → ℝ} {a b p u m : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0)
    (hp : p ∈ Set.Icc a b) (huniq : ∀ q ∈ Set.Icc a b, f q = 0 → q = p)
    (hau : a ≤ u) (hup : u < p) (hpm : p < m) (hmb : m ≤ b) :
    f u * f m < 0 := by
  have hu := sign_change_same_side_left hf hp huniq hau hup
  have hm := sign_change_same_side_right hf hp huniq hpm hmb
  have hprod : 0 < (f a * f b) * (f u * f m) := by
    have heq : (f a * f b) * (f u * f m) = (f a * f u) * (f m * f b) := by ring
    rw [heq]
    exact mul_pos hu hm
  exact neg_of_mul_pos_right hprod hsign.le

/-- Exact bisection brackets on `[0, 1]` for any continuous function `f` with `f 0 * f 1 < 0`
and unique root `chengLuRoot`: at every step `i`, the bracket equals
`(chengLuTrunc i, chengLuTrunc i + 2 ^ (-i))`. -/
theorem multisectionBracket_chengLu_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (i : ℕ) :
    multisectionBracket f 2 0 1 i =
      (chengLuTrunc i, chengLuTrunc i + (2 : ℝ) ^ (-(i : ℤ))) := by
  have hp_mem : chengLuRoot ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨chengLuRoot_mem_Ioo.1.le, chengLuRoot_mem_Ioo.2.le⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hsub := multisectionBracket_two_succ (by norm_num : (0 : ℝ) ≤ 1) hsign.le i
    have hinv := multisectionBracket_invariants (by norm_num : 0 < 2)
      (by norm_num : (0 : ℝ) ≤ 1) hsign.le i
    rw [ih] at hsub hinv
    have hmid_eq : (chengLuTrunc i + (chengLuTrunc i + (2 : ℝ) ^ (-(i : ℤ)))) / 2 =
        chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      rw [show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) + (-1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    have hpow_split : (2 : ℝ) ^ (-(i : ℤ)) =
        (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
      rw [show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) + (-1) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    have hau : 0 ≤ chengLuTrunc i := chengLuTrunc_nonneg i
    have hup : chengLuTrunc i < chengLuRoot := (chengLuRoot_mem_step_bracket i).1
    have hmb : chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) ≤ 1 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by positivity
      linarith [hinv.2.2.1, hpow_split]
    rw [hsub]
    dsimp only
    rw [hmid_eq]
    rcases chengLuRoot_midpoint_dichotomy i with ⟨_, htr, hgt⟩ | ⟨_, htr, hlt⟩
    · have hum : chengLuTrunc i ≤ chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) by positivity]
      have hpos_mul := mul_pos_on_sub_left hf hp_mem huniq hau hup hum hgt
      simp only [hpos_mul.not_ge, ↓reduceIte]
      ext <;> simp [htr, hpow_split, add_assoc]
    · have hneg_mul := mul_neg_on_sub_cross hf hsign hp_mem huniq hau hup hlt hmb
      simp only [hneg_mul.le, ↓reduceIte]
      ext <;> simp [htr]

/-- Exact bisection midpoint formula on `[0, 1]` for any continuous function `f` with
`f 0 * f 1 < 0` and unique root `chengLuRoot`. -/
theorem multisectionMidpoint_chengLu_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (i : ℕ) :
    multisectionMidpoint f 2 0 1 i =
      chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
  rw [multisectionMidpoint_apply, multisectionBracket_chengLu_eq hf hsign huniq i,
    show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) + (-1) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

/-- Every bisection midpoint differs strictly from `chengLuRoot` (so consecutive error ratios
never vanish in the denominator). -/
theorem multisectionMidpoint_chengLu_ne {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (i : ℕ) :
    multisectionMidpoint f 2 0 1 i ≠ chengLuRoot := by
  rw [multisectionMidpoint_chengLu_eq hf hsign huniq i]
  rcases chengLuRoot_midpoint_dichotomy i with ⟨_, _, hgt⟩ | ⟨_, _, hlt⟩
  · exact hgt.ne
  · exact hlt.ne'

private lemma sq_succ_pos (n : ℕ) : 1 ≤ (n + 1) ^ 2 := by
  have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  omega

private lemma le_sq_succ_pred (k : ℕ) : k ≤ (k + 1) ^ 2 - 1 := by
  have : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
  omega

private lemma sq_succ_le_sq_succ2_pred (k : ℕ) : (k + 1) ^ 2 ≤ (k + 2) ^ 2 - 1 := by
  have h1 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
  have h2 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
  omega

private lemma sqrt_sq_succ_pred (n : ℕ) : Nat.sqrt ((n + 1) ^ 2 - 1) = n := by
  refine le_antisymm ?_ ?_
  · have hlt : (n + 1) ^ 2 - 1 < (n + 1) ^ 2 := Nat.sub_lt (by positivity) Nat.one_pos
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hlt)
  · rw [Nat.le_sqrt]
    have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    omega

private lemma chengLu_sq_pred_midpoint_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (n : ℕ) :
    multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 - 1) = chengLuTrunc ((n + 1) ^ 2) := by
  have hi : (n + 1) ^ 2 - 1 + 1 = (n + 1) ^ 2 := Nat.sub_add_cancel (sq_succ_pos n)
  rw [multisectionMidpoint_chengLu_eq hf hsign huniq, hi, chengLuTrunc_def, chengLuTrunc_def,
    sqrt_sq_succ_pred n, natSqrt_sq, Finset.sum_range_succ, chengLuTerm_def]

/-- At `i = (n + 1)^2 - 1`, the bisection midpoint error is bounded above by
`(8 / 7) * 2 ^ (-(n + 2)^2)`. -/
theorem abs_multisectionMidpoint_chengLu_sq_pred_lt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (n : ℕ) :
    |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 - 1) - chengLuRoot| ≤
      (8 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)) := by
  rw [chengLu_sq_pred_midpoint_eq hf hsign huniq n]
  have hgt : chengLuTrunc ((n + 1) ^ 2) < chengLuRoot :=
    (chengLuRoot_mem_step_bracket ((n + 1) ^ 2)).1
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
  have hle := chengLu_tail_le ((n + 1) ^ 2)
  rwa [natSqrt_sq] at hle

/-- At `i = (n + 1)^2` (`n ≥ 1`), the bisection midpoint error exceeds
`(13 / 14) * 2 ^ (-((n + 1)^2 + 1))`. -/
theorem abs_multisectionMidpoint_chengLu_sq_gt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot)
    {n : ℕ} (hn : 1 ≤ n) :
    (13 / 14 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) ≤
      |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot| := by
  rw [multisectionMidpoint_chengLu_eq hf hsign huniq ((n + 1) ^ 2)]
  have htail := chengLu_tail_le ((n + 1) ^ 2)
  rw [natSqrt_sq] at htail
  have hexp : (n + 1) ^ 2 + 5 ≤ (n + 2) ^ 2 := by nlinarith
  have hpow : (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-(((n + 1) ^ 2 + 5 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hsixteen : (2 : ℝ) ^ (-(((n + 1) ^ 2 + 5 : ℕ) : ℤ)) =
      (1 / 16 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by
    push_cast
    rw [show -((n + 1 : ℤ) ^ 2 + 5) = -((n + 1 : ℤ) ^ 2 + 1) + (-4) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [mul_comm]
  have htail_small : chengLuRoot - chengLuTrunc ((n + 1) ^ 2) ≤
      (1 / 14 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by
    have h1 : (8 / 7 : ℝ) * ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ))) =
        (1 / 14 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by ring
    linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8 / 7)]
  have hpos_diff : 0 < chengLuTrunc ((n + 1) ^ 2) +
      (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) - chengLuRoot := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by positivity
    linarith
  rw [abs_of_pos hpos_diff]
  linarith

/-- Exponential spike of consecutive bisection error ratios: at `i = (n + 1)^2 - 1` (`n ≥ 1`),
`|p_{i+1} - p| / |p_i - p| > 2 ^ (2 * n + 1)`. -/
theorem chengLu_error_ratio_gt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot)
    {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * n + 1) <
      |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot| /
        |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 - 1) - chengLuRoot| := by
  have hden_pos : 0 < |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 - 1) - chengLuRoot| :=
    abs_sub_pos.mpr (multisectionMidpoint_chengLu_ne hf hsign huniq _)
  have hnum := abs_multisectionMidpoint_chengLu_sq_gt hf hsign huniq hn
  have hden := abs_multisectionMidpoint_chengLu_sq_pred_lt hf hsign huniq n
  have hden_le : (2 : ℝ) ^ (2 * n + 1) *
      |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 - 1) - chengLuRoot| ≤
      (2 : ℝ) ^ (2 * n + 1) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ))) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have hpow_rel : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast]
    have h1 : (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(1 : ℤ)) * (2 : ℝ) ^ (-(((n + 1) ^ 2 : ℕ) : ℤ)) := by
      push_cast
      rw [neg_add, add_comm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((2 * n + 1 : ℕ) : ℤ) + -(((n + 2) ^ 2 : ℕ) : ℤ) =
        (-1 : ℤ) + -(((n + 1) ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hmul_strict : (2 : ℝ) ^ (2 * n + 1) *
      ((8 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ))) <
      (13 / 14 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by positivity
    calc
      (2 : ℝ) ^ (2 * n + 1) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)))
        = (8 / 7 : ℝ) * ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ))) := by ring
      _ = (4 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by rw [hpow_rel]; ring
      _ < (13 / 14 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) := by linarith
  exact (lt_div_iff₀ hden_pos).mpr (lt_of_le_of_lt hden_le (hmul_strict.trans_le hnum))

/-- Drop of the error ratio at step `i = (n + 1)^2`:
`|p_{i+1} - p| / |p_i - p| < 1 / 2`. -/
theorem chengLu_error_ratio_succ_sq_lt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) (n : ℕ) :
    |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 + 1) - chengLuRoot| /
        |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot| < 1 / 2 := by
  have hsq1 : Nat.sqrt ((n + 1) ^ 2 + 1) = n + 1 := by
    refine le_antisymm ?_ ?_
    · have hlt : (n + 1) ^ 2 + 1 < (n + 2) ^ 2 := by
        have h1 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
        have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
        omega
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hlt)
    · rw [Nat.le_sqrt, ← sq]
      exact Nat.le_succ _
  have htr : chengLuTrunc ((n + 1) ^ 2 + 1) = chengLuTrunc ((n + 1) ^ 2) := by
    rw [chengLuTrunc_def, hsq1, chengLuTrunc_def, natSqrt_sq]
  have hden_pos : 0 < |multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot| :=
    abs_sub_pos.mpr (multisectionMidpoint_chengLu_ne hf hsign huniq _)
  have h1 : multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) =
      chengLuTrunc ((n + 1) ^ 2) + (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) :=
    multisectionMidpoint_chengLu_eq hf hsign huniq ((n + 1) ^ 2)
  have h2 : multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 + 1) =
      chengLuTrunc ((n + 1) ^ 2) + (2 : ℝ) ^ (-(((n + 1) ^ 2 + 2 : ℕ) : ℤ)) := by
    rw [multisectionMidpoint_chengLu_eq hf hsign huniq ((n + 1) ^ 2 + 1), htr]
  have htail_pos : 0 < chengLuRoot - chengLuTrunc ((n + 1) ^ 2) :=
    sub_pos.mpr (chengLuRoot_mem_step_bracket ((n + 1) ^ 2)).1
  have hsplit : (2 : ℝ) ^ (-(((n + 1) ^ 2 + 1 : ℕ) : ℤ)) =
      2 * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 2 : ℕ) : ℤ)) := by
    push_cast
    rw [show -((n + 1 : ℤ) ^ 2 + 1) = -((n + 1 : ℤ) ^ 2 + 2) + 1 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [mul_comm]
  have hnext_pos : 0 < multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 + 1) - chengLuRoot := by
    have hsq_lt : (n + 1) ^ 2 + 3 ≤ (n + 2) ^ 2 := by nlinarith
    have htail_le : chengLuRoot - chengLuTrunc ((n + 1) ^ 2) ≤
        (8 / 7 : ℝ) * (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)) := by
      have h := chengLu_tail_le ((n + 1) ^ 2)
      rwa [natSqrt_sq] at h
    have hpow : (2 : ℝ) ^ (-(((n + 2) ^ 2 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(((n + 1) ^ 2 + 3 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have heig : (2 : ℝ) ^ (-(((n + 1) ^ 2 + 3 : ℕ) : ℤ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(((n + 1) ^ 2 + 2 : ℕ) : ℤ)) := by
      push_cast
      rw [show -((n + 1 : ℤ) ^ 2 + 3) = -((n + 1 : ℤ) ^ 2 + 2) + (-1) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [mul_comm]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(((n + 1) ^ 2 + 2 : ℕ) : ℤ)) := by positivity
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 8 / 7)]
  have hcur_pos : 0 < multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot := by
    linarith [h1, h2]
  have hstrict : 2 * (multisectionMidpoint f 2 0 1 ((n + 1) ^ 2 + 1) - chengLuRoot) <
      multisectionMidpoint f 2 0 1 ((n + 1) ^ 2) - chengLuRoot := by
    linarith [h1, h2, htail_pos]
  rw [div_lt_iff₀ hden_pos, abs_of_pos hnext_pos, abs_of_pos hcur_pos]
  linarith

/-- Non-monotonicity of consecutive error ratios (Cheng--Lu 1985): for every continuous `f` on
`[0, 1]` with `f 0 * f 1 < 0` and unique root `chengLuRoot`, there is no integer `n` such that the
error ratio `|p_{i+1} - p| / |p_i - p|` is monotonically nonincreasing for `i ≥ n`. -/
theorem chengLu_not_eventually_antitone_ratio {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) :
    ¬ ∃ n : ℕ, AntitoneOn
      (fun i : ℕ ↦
        |multisectionMidpoint f 2 0 1 (i + 1) - chengLuRoot| /
          |multisectionMidpoint f 2 0 1 i - chengLuRoot|)
      (Set.Ici n) := by
  rintro ⟨n, hanti⟩
  set k := max n 1
  have hle_k : n ≤ (k + 1) ^ 2 :=
    (le_max_left n 1).trans ((le_sq_succ_pred k).trans (Nat.sub_le _ _))
  have hord : (k + 1) ^ 2 ≤ (k + 2) ^ 2 - 1 := sq_succ_le_sq_succ2_pred k
  have hle_next : n ≤ (k + 2) ^ 2 - 1 := hle_k.trans hord
  have hdrop := chengLu_error_ratio_succ_sq_lt hf hsign huniq k
  have hspike := chengLu_error_ratio_gt hf hsign huniq (n := k + 1) (by omega)
  have hge_one : (1 : ℝ) < (2 : ℝ) ^ (2 * (k + 1) + 1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hdec := hanti hle_k hle_next hord
  have hidx_eq : (k + 2) ^ 2 - 1 + 1 = (k + 2) ^ 2 := Nat.sub_add_cancel (sq_succ_pos (k + 1))
  dsimp only at hdec
  rw [hidx_eq] at hdec
  linarith

/-- Non-monotonicity of the actual error sequence: for every continuous `f` on `[0, 1]` with
`f 0 * f 1 < 0` and unique root `chengLuRoot`, the error `|p_i - p|` is not eventually
monotonically nonincreasing (it strictly increases from step `(n + 1)^2 - 1` to `(n + 1)^2`). -/
theorem chengLu_not_eventually_antitone_error {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) :
    ¬ ∃ n : ℕ, AntitoneOn (fun i : ℕ ↦ |multisectionMidpoint f 2 0 1 i - chengLuRoot|)
      (Set.Ici n) := by
  rintro ⟨n, hanti⟩
  set k := max n 1
  have hk1 : 1 ≤ k := le_max_right n 1
  have hle_pred : n ≤ (k + 1) ^ 2 - 1 := (le_max_left n 1).trans (le_sq_succ_pred k)
  have hord : (k + 1) ^ 2 - 1 ≤ (k + 1) ^ 2 := Nat.sub_le _ _
  have hle_sq : n ≤ (k + 1) ^ 2 := hle_pred.trans hord
  have hspike := chengLu_error_ratio_gt hf hsign huniq hk1
  have hge_one : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hden_pos : 0 < |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2 - 1) - chengLuRoot| :=
    abs_sub_pos.mpr (multisectionMidpoint_chengLu_ne hf hsign huniq _)
  have hlt : |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2 - 1) - chengLuRoot| <
      |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2) - chengLuRoot| := by
    have := (lt_div_iff₀ hden_pos).mp (hge_one.trans hspike)
    linarith
  have hdec := hanti hle_pred hle_sq hord
  linarith

/-- Failure of quotient-linear convergence (and even boundedness of consecutive error ratios) for
the Cheng--Lu root: no constant `C : ℝ` (in particular no `ρ < 1`) bounds
`|p_{i+1} - p| ≤ C * |p_i - p|` for all sufficiently large `i`. -/
theorem chengLu_not_quotient_linear {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsign : f 0 * f 1 < 0)
    (huniq : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q = 0 → q = chengLuRoot) :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ i ≥ N,
      |multisectionMidpoint f 2 0 1 (i + 1) - chengLuRoot| ≤
        C * |multisectionMidpoint f 2 0 1 i - chengLuRoot| := by
  rintro ⟨C, N, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  set k := max N (max m 1)
  have hk_N : N ≤ (k + 1) ^ 2 - 1 := (le_max_left N _).trans (le_sq_succ_pred k)
  have hstep := hbound ((k + 1) ^ 2 - 1) hk_N
  have hidx_eq : (k + 1) ^ 2 - 1 + 1 = (k + 1) ^ 2 := Nat.sub_add_cancel (sq_succ_pos k)
  rw [hidx_eq] at hstep
  have hden_pos : 0 < |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2 - 1) - chengLuRoot| :=
    abs_sub_pos.mpr (multisectionMidpoint_chengLu_ne hf hsign huniq _)
  have hspike := chengLu_error_ratio_gt hf hsign huniq
    ((le_max_right m 1).trans (le_max_right N _))
  have hpow_gt_m : (m : ℝ) < (2 : ℝ) ^ (2 * k + 1) := by
    have hk_m : m ≤ k := (le_max_left m 1).trans (le_max_right N _)
    have hlt : m < 2 ^ (2 * k + 1) := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      have hmono : 2 ^ m ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast hlt
  have hratio_le : |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2) - chengLuRoot| /
      |multisectionMidpoint f 2 0 1 ((k + 1) ^ 2 - 1) - chengLuRoot| ≤ C :=
    (div_le_iff₀ hden_pos).mpr hstep
  linarith

end ChengLu

section Witnesses

private lemma sub_one_third_sign :
    (fun x : ℝ ↦ x - 1 / 3) 0 * (fun x : ℝ ↦ x - 1 / 3) 1 ≤ 0 := by
  norm_num

private lemma sub_one_third_bracket_midpoint (i : ℕ) :
    multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i =
      (multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - (2 : ℝ) ^ (-(i : ℤ)) / 2,
        multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i + (2 : ℝ) ^ (-(i : ℤ)) / 2) ∧
      (-1 : ℝ) ^ i * (multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - 1 / 3) =
        1 / (6 * (2 : ℝ) ^ i) := by
  have hlen : ∀ j : ℕ,
      (multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 j).2 -
        (multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 j).1 =
        (2 : ℝ) ^ (-(j : ℤ)) := by
    intro j
    simp [multisectionBracket_length, zpow_neg, zpow_natCast, one_div]
  have hbr_of_mid : ∀ j : ℕ,
      multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 j =
        (multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 j - (2 : ℝ) ^ (-(j : ℤ)) / 2,
          multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 j + (2 : ℝ) ^ (-(j : ℤ)) / 2) := by
    intro j
    have hj := hlen j
    rw [multisectionMidpoint_apply]
    ext <;> linarith
  refine ⟨hbr_of_mid i, ?_⟩
  induction i with
  | zero =>
    rw [multisectionMidpoint_apply, multisectionBracket_zero]
    norm_num
  | succ i ih =>
    have hsucc := multisectionBracket_two_succ (f := fun x : ℝ ↦ x - 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 1) sub_one_third_sign i
    dsimp only at hsucc
    set a_i := (multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i).1
    set b_i := (multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i).2
    set p_i := multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i
    have hp_def : (a_i + b_i) / 2 = p_i :=
      (multisectionMidpoint_apply (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i).symm
    have hab_i := hbr_of_mid i
    have ha_eq : a_i = p_i - (2 : ℝ) ^ (-(i : ℤ)) / 2 := congrArg Prod.fst hab_i
    have hb_eq : b_i = p_i + (2 : ℝ) ^ (-(i : ℤ)) / 2 := congrArg Prod.snd hab_i
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℤ)) := by positivity
    have hpow_zpow : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ) ^ i)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hsign_pow : (-1 : ℝ) ^ (k + k) = 1 := by simp [← two_mul, pow_mul]
      rw [hsign_pow, one_mul] at ih
      have hp_val : p_i = 1 / 3 + 1 / (6 * (2 : ℝ) ^ (k + k)) := by linarith
      have ha_sub : a_i - 1 / 3 = -(1 / (3 * (2 : ℝ) ^ (k + k))) := by
        rw [ha_eq, hp_val, hpow_zpow]
        ring
      have hp_sub : p_i - 1 / 3 = 1 / (6 * (2 : ℝ) ^ (k + k)) := by linarith [hp_val]
      have hpos1 : (0 : ℝ) < 1 / (3 * (2 : ℝ) ^ (k + k)) := by positivity
      have hpos2 : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ (k + k)) := by positivity
      have ha_lt : a_i - 1 / 3 < 0 := by linarith
      have hp_gt : 0 < p_i - 1 / 3 := by linarith
      have hcond : (a_i - 1 / 3) * (p_i - 1 / 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha_lt.le hp_gt.le
      have hbr_succ :
          multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 (k + k + 1) = (a_i, p_i) := by
        rw [hp_def] at hsucc
        simp only [hcond, ↓reduceIte] at hsucc
        exact hsucc
      rw [multisectionMidpoint_apply, hbr_succ, ha_eq, hp_val, hpow_zpow]
      have hneg : (-1 : ℝ) ^ (k + k + 1) = -1 := by simp [pow_succ, ← two_mul, pow_mul]
      rw [hneg, pow_succ]
      ring
    · have hsign_pow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hsign_pow] at ih
      have hp_val : p_i = 1 / 3 - 1 / (6 * (2 : ℝ) ^ (2 * k + 1)) := by linarith
      have ha_sub : a_i - 1 / 3 = -(2 / (3 * (2 : ℝ) ^ (2 * k + 1))) := by
        rw [ha_eq, hp_val, hpow_zpow]
        ring
      have hp_sub : p_i - 1 / 3 = -(1 / (6 * (2 : ℝ) ^ (2 * k + 1))) := by linarith [hp_val]
      have hpos1 : (0 : ℝ) < 2 / (3 * (2 : ℝ) ^ (2 * k + 1)) := by positivity
      have hpos2 : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ (2 * k + 1)) := by positivity
      have ha_lt : a_i - 1 / 3 < 0 := by linarith
      have hp_lt : p_i - 1 / 3 < 0 := by linarith
      have hcond : 0 < (a_i - 1 / 3) * (p_i - 1 / 3) := mul_pos_of_neg_of_neg ha_lt hp_lt
      have hbr_succ :
          multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 (2 * k + 1 + 1) = (p_i, b_i) := by
        rw [hp_def] at hsucc
        simp only [hcond.not_ge, ↓reduceIte] at hsucc
        exact hsucc
      rw [multisectionMidpoint_apply, hbr_succ, hb_eq, hp_val, hpow_zpow]
      have hpos_pow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by simp [pow_succ, pow_mul]
      rw [hpos_pow, pow_succ]
      ring

/-- Positive linear-convergence contrast witness: on $f(x) = x - 1/3$ over $[0, 1]$, every
bisection midpoint satisfies $|p_i - 1/3| = 1 / (6 \cdot 2^i)$. -/
theorem bisection_sub_one_third_error_eq (i : ℕ) :
    |multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - 1 / 3| =
      1 / (6 * (2 : ℝ) ^ i) := by
  have h := (sub_one_third_bracket_midpoint i).2
  have habs := congrArg abs h
  have hpos : (0 : ℝ) ≤ 1 / (6 * (2 : ℝ) ^ i) := by positivity
  simpa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos] using habs

/-- Constant linear-convergence ratio $1/2$ for bisection on $f(x) = x - 1/3$ over $[0, 1]$. -/
theorem bisection_sub_one_third_ratio_eq (i : ℕ) :
    |multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 (i + 1) - 1 / 3| /
        |multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - 1 / 3| = 1 / 2 := by
  rw [bisection_sub_one_third_error_eq (i + 1), bisection_sub_one_third_error_eq i, pow_succ]
  have hpow_ne : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
  field_simp [hpow_ne]

end Witnesses

end PaperLib.NumericalAnalysis
