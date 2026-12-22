module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General $N$-Section Root-Finding on Compact Intervals

This module develops general $N$-section root-finding on compact real intervals $[a, b]$ under
standard Lean axioms: equispaced partition nodes `multisectionNode`, least sign-change subinterval
selection `multisectionIndex`, the single-step update `multisectionStep`, the iterative bracket
sequence `multisectionBracket`, and the midpoint sequence `multisectionMidpoint`, together with
invariant preservation, bisection ($N = 2$) specialization, intermediate-value root containment,
geometric error estimates, unique-root convergence, exact logarithmic and integer-ceiling step
counts, and concrete witnesses on $f(x) = x^2 - 2$ over $[1, 2]$.

## Main definitions

- `PaperLib.NumericalAnalysis.multisectionNode`: equispaced $N$-section partition node
  $x_j = a + j (b - a) / N$.
- `PaperLib.NumericalAnalysis.multisectionIndex`: least subinterval index $j < N$ with
  $f(x_j) f(x_{j+1}) \le 0$.
- `PaperLib.NumericalAnalysis.multisectionStep`: single-step $N$-section bracket update.
- `PaperLib.NumericalAnalysis.multisectionBracket`: iterative $N$-section bracket sequence
  $(a_k, b_k)$.
- `PaperLib.NumericalAnalysis.multisectionMidpoint`: bracket midpoint sequence
  $p_k = (a_k + b_k) / 2$.

## Main results

- **Partition nodes**: `PaperLib.NumericalAnalysis.multisectionNode_zero`,
  `PaperLib.NumericalAnalysis.multisectionNode_self`,
  `PaperLib.NumericalAnalysis.multisectionNode_sub`,
  `PaperLib.NumericalAnalysis.multisectionNode_succ_sub`,
  `PaperLib.NumericalAnalysis.multisectionNode_mono`,
  `PaperLib.NumericalAnalysis.multisectionNode_mem_Icc`.
- **Sign-change selection**: `PaperLib.NumericalAnalysis.exists_fin_mul_le_zero_of_mul_le_zero`,
  `PaperLib.NumericalAnalysis.multisectionIndex_lt`,
  `PaperLib.NumericalAnalysis.mul_multisectionNode_multisectionIndex_nonpos`,
  `PaperLib.NumericalAnalysis.multisectionIndex_le_of_nonpos`,
  `PaperLib.NumericalAnalysis.multisectionIndex_eq_iff`,
  `PaperLib.NumericalAnalysis.multisectionIndex_two_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.multisectionIndex_two_eq_one_iff`.
- **Bracket and midpoint sequences**: `PaperLib.NumericalAnalysis.multisectionStep_of_pos`,
  `PaperLib.NumericalAnalysis.multisectionStep_length`,
  `PaperLib.NumericalAnalysis.multisectionStep_two_eq`,
  `PaperLib.NumericalAnalysis.multisectionBracket_zero`,
  `PaperLib.NumericalAnalysis.multisectionBracket_succ`,
  `PaperLib.NumericalAnalysis.multisectionBracket_length`,
  `PaperLib.NumericalAnalysis.multisectionBracket_invariants`,
  `PaperLib.NumericalAnalysis.multisectionBracket_nested`,
  `PaperLib.NumericalAnalysis.multisectionBracket_two_succ`,
  `PaperLib.NumericalAnalysis.multisectionMidpoint_mem_multisectionBracket`.
- **Convergence and step-count bounds**:
  `PaperLib.NumericalAnalysis.exists_root_mem_multisectionBracket`,
  `PaperLib.NumericalAnalysis.exists_root_forall_mem_multisectionBracket`,
  `PaperLib.NumericalAnalysis.abs_sub_le_width_of_mem_multisectionBracket`,
  `PaperLib.NumericalAnalysis.abs_multisectionMidpoint_sub_le_of_mem`,
  `PaperLib.NumericalAnalysis.exists_root_abs_multisectionMidpoint_sub_le`,
  `PaperLib.NumericalAnalysis.tendsto_width_div_pow_zero`,
  `PaperLib.NumericalAnalysis.exists_root_forall_abs_multisectionMidpoint_sub_le`,
  `PaperLib.NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root`,
  `PaperLib.NumericalAnalysis.div_rpow_le_iff_log_div_le`,
  `PaperLib.NumericalAnalysis.div_pow_le_iff_log_div_le`,
  `PaperLib.NumericalAnalysis.div_pow_le_iff_natCeil_le_real`,
  `PaperLib.NumericalAnalysis.isLeast_div_pow_le_real`,
  `PaperLib.NumericalAnalysis.natCeil_log_div_lt_add_one_real`,
  `PaperLib.NumericalAnalysis.div_pow_le_iff_natCeil_le`,
  `PaperLib.NumericalAnalysis.natCeil_log_div_lt_add_one`,
  `PaperLib.NumericalAnalysis.lt_div_pow_natCeil_sub_one`,
  `PaperLib.NumericalAnalysis.multisectionBracket_length_le_iff_natCeil_le`,
  `PaperLib.NumericalAnalysis.isLeast_multisectionBracket_length_le`.
- **Witnesses**: `PaperLib.NumericalAnalysis.multisectionBracket_sq_sub_two_two_one`,
  `PaperLib.NumericalAnalysis.multisectionBracket_sq_sub_two_three_one`,
  `PaperLib.NumericalAnalysis.tendsto_multisectionMidpoint_sq_sub_two`,
  `PaperLib.NumericalAnalysis.not_tendsto_multisectionMidpoint_sq_sub_two_one`.

## References

- E. Isaacson and H. B. Keller, *Analysis of Numerical Methods*, Dover Publications, New York,
  1994, ISBN `978-0-486-66029-5`.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, DOI `10.1017/cbo9780511801181`.
* J. S. C. Prentice, *Efficiency of the Multisection Method*, arXiv:2303.03314 (2023) (source
  licensed under CC BY 4.0).

## Tags

root finding, bisection, multisection, bracketing method, intermediate value theorem
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter Topology

section PartitionNodes

/-- Equispaced $N$-section partition node $x_j = a + j (b - a) / N$ on $[a, b]$. -/
noncomputable def multisectionNode (a b : ℝ) (N j : ℕ) : ℝ :=
  a + (j : ℝ) * (b - a) / (N : ℝ)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.multisectionNode`. -/
lemma multisectionNode_def (a b : ℝ) (N j : ℕ) :
    multisectionNode a b N j = a + (j : ℝ) * (b - a) / (N : ℝ) := by rfl

/-- Left endpoint identity $x_0 = a$. -/
@[simp, grind =]
theorem multisectionNode_zero (a b : ℝ) (N : ℕ) : multisectionNode a b N 0 = a := by
  simp [multisectionNode_def]

/-- Right endpoint identity $x_N = b$ whenever $0 < N$. -/
theorem multisectionNode_self (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    multisectionNode a b N N = b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [multisectionNode_def, mul_div_cancel_left₀ _ hN_ne]
  ring

/-- Difference between two partition nodes $x_i - x_j = (i - j)(b - a) / N$. -/
theorem multisectionNode_sub (a b : ℝ) (N i j : ℕ) :
    multisectionNode a b N i - multisectionNode a b N j =
      ((i : ℝ) - (j : ℝ)) * (b - a) / (N : ℝ) := by
  simp only [multisectionNode_def]
  ring

/-- Width of a single partition subinterval $x_{j+1} - x_j = (b - a) / N$. -/
theorem multisectionNode_succ_sub (a b : ℝ) (N j : ℕ) :
    multisectionNode a b N (j + 1) - multisectionNode a b N j = (b - a) / (N : ℝ) := by
  rw [multisectionNode_sub]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- Monotonicity of equispaced partition nodes in the node index when $a \le b$. -/
theorem multisectionNode_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    multisectionNode a b N i ≤ multisectionNode a b N j := by
  rw [← sub_nonneg, multisectionNode_sub]
  have hsub_ij : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hsub_ab : 0 ≤ b - a := sub_nonneg.mpr hab
  exact div_nonneg (mul_nonneg hsub_ij hsub_ab) (Nat.cast_nonneg N)

/-- Every partition node $x_j$ with $j \le N$ belongs to $[a, b]$ when $a \le b$ and $0 < N$. -/
theorem multisectionNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    multisectionNode a b N j ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa only [multisectionNode_zero] using multisectionNode_mono hab N (Nat.zero_le j)
  · simpa only [multisectionNode_self a b hN] using multisectionNode_mono hab N hj

end PartitionNodes

section SignChangeSelection

/-- Discrete sign-change pigeonhole principle: if $0 < N$ and $g(0) g(N) \le 0$, then some
adjacent index $j \in \{0, \dots, N - 1\}$ satisfies $g(j) g(j + 1) \le 0$. -/
theorem exists_fin_mul_le_zero_of_mul_le_zero {g : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hg : g 0 * g N ≤ 0) :
    ∃ j : Fin N, g j.val * g (j.val + 1) ≤ 0 := by
  by_contra hnone
  push Not at hnone
  have hpos : ∀ k : ℕ, 1 ≤ k → k ≤ N → 0 < g 0 * g k := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hnone ⟨0, hN⟩
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have ih_m := ih hm1 (Nat.le_of_succ_le hkN)
        have hstep := hnone ⟨m, hkN⟩
        have hsq : 0 ≤ (g m) ^ 2 := sq_nonneg (g m)
        have hprod : 0 < (g 0 * g (m + 1)) * (g m) ^ 2 := by
          have heq : (g 0 * g (m + 1)) * (g m) ^ 2 = (g 0 * g m) * (g m * g (m + 1)) := by ring
          rw [heq]
          exact mul_pos ih_m hstep
        exact pos_of_mul_pos_left hprod hsq
  exact not_lt_of_ge hg (hpos N hN le_rfl)

/-- Least subinterval index $j < N$ satisfying $f(x_j) f(x_{j+1}) \le 0$ on $[a, b]$, defaulting
to $0$ when no such index exists. -/
noncomputable def multisectionIndex (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) : ℕ :=
  sInf {j : ℕ | j < N ∧ f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0}

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.multisectionIndex`. -/
lemma multisectionIndex_def (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    multisectionIndex f N a b =
      sInf {j : ℕ |
        j < N ∧ f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0} := by rfl

private lemma multisectionIndex_set_nonempty {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hsign : f a * f b ≤ 0) :
    ({j : ℕ |
      j < N ∧ f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0}).Nonempty := by
  have hg : f (multisectionNode a b N 0) * f (multisectionNode a b N N) ≤ 0 := by
    rwa [multisectionNode_zero, multisectionNode_self a b hN]
  obtain ⟨j, hj⟩ := exists_fin_mul_le_zero_of_mul_le_zero
    (g := fun j ↦ f (multisectionNode a b N j)) hN hg
  exact ⟨j.val, j.isLt, hj⟩

/-- Whenever $0 < N$, `multisectionIndex f N a b` is strictly less than $N$. -/
theorem multisectionIndex_lt (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    multisectionIndex f N a b < N := by
  rw [multisectionIndex_def]
  set S : Set ℕ :=
    {j : ℕ | j < N ∧ f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · simpa [hemp] using hN
  · exact (Nat.sInf_mem hne).1

/-- Under $0 < N$ and $f(a) f(b) \le 0$, the chosen subinterval preserves the sign-change condition
$f(x_j) f(x_{j+1}) \le 0$. -/
theorem mul_multisectionNode_multisectionIndex_nonpos {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hsign : f a * f b ≤ 0) :
    f (multisectionNode a b N (multisectionIndex f N a b)) *
      f (multisectionNode a b N (multisectionIndex f N a b + 1)) ≤ 0 := by
  rw [multisectionIndex_def]
  exact (Nat.sInf_mem (multisectionIndex_set_nonempty hN hsign)).2

/-- Minimality upper bound: any $j < N$ with $f(x_j) f(x_{j+1}) \le 0$ bounds
`multisectionIndex f N a b` from above. -/
theorem multisectionIndex_le_of_nonpos {f : ℝ → ℝ} {N j : ℕ} (hj : j < N) {a b : ℝ}
    (hsub : f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0) :
    multisectionIndex f N a b ≤ j := by
  rw [multisectionIndex_def]
  exact Nat.sInf_le ⟨hj, hsub⟩

/-- Characterization of `multisectionIndex f N a b = j` under $0 < N$, $f(a) f(b) \le 0$, and
$j < N$. -/
theorem multisectionIndex_eq_iff {f : ℝ → ℝ} {N j : ℕ} (hN : 0 < N) (hj : j < N)
    {a b : ℝ} (hsign : f a * f b ≤ 0) :
    multisectionIndex f N a b = j ↔
      (∀ i < j, 0 < f (multisectionNode a b N i) * f (multisectionNode a b N (i + 1))) ∧
        f (multisectionNode a b N j) * f (multisectionNode a b N (j + 1)) ≤ 0 := by
  constructor
  · rintro rfl
    refine ⟨fun i hi ↦ ?_, mul_multisectionNode_multisectionIndex_nonpos hN hsign⟩
    rw [multisectionIndex_def] at hi
    have hnot := Nat.notMem_of_lt_sInf hi
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
    exact hnot (hi.trans hj)
  · rintro ⟨hlt, hle⟩
    refine le_antisymm (multisectionIndex_le_of_nonpos hj hle) ?_
    by_contra! hlt_idx
    exact absurd (mul_multisectionNode_multisectionIndex_nonpos hN hsign)
      (not_le_of_gt (hlt _ hlt_idx))

/-- For $N = 2$ and $f(a) f(b) \le 0$, `multisectionIndex f 2 a b = 0` holds if and only if
$f(a) f((a + b)/2) \le 0$. -/
theorem multisectionIndex_two_eq_zero_iff {f : ℝ → ℝ} {a b : ℝ} (hsign : f a * f b ≤ 0) :
    multisectionIndex f 2 a b = 0 ↔ f a * f ((a + b) / 2) ≤ 0 := by
  have hm : multisectionNode a b 2 1 = (a + b) / 2 := by
    rw [multisectionNode_def]
    norm_num
    ring
  rw [multisectionIndex_eq_iff (by norm_num) (by norm_num) hsign, multisectionNode_zero, hm]
  simp

/-- For $N = 2$ and $f(a) f(b) \le 0$, `multisectionIndex f 2 a b = 1` holds if and only if
$0 < f(a) f((a + b)/2)$. -/
theorem multisectionIndex_two_eq_one_iff {f : ℝ → ℝ} {a b : ℝ} (hsign : f a * f b ≤ 0) :
    multisectionIndex f 2 a b = 1 ↔ 0 < f a * f ((a + b) / 2) := by
  have hlt : multisectionIndex f 2 a b < 2 := multisectionIndex_lt f (by norm_num) a b
  have hne : multisectionIndex f 2 a b = 1 ↔ multisectionIndex f 2 a b ≠ 0 := by omega
  rw [hne, ne_eq, multisectionIndex_two_eq_zero_iff hsign, not_le]

end SignChangeSelection

section BracketAndMidpoint

/-- Single $N$-section bracket update selecting $[x_j, x_{j+1}]$ at $j = \mathrm{multisectionIndex}$
when $N > 0$, and keeping the input bracket unchanged when $N = 0$. -/
noncomputable def multisectionStep (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  if N = 0 then ab else
    (multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2),
      multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2 + 1))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.multisectionStep`. -/
lemma multisectionStep_def (f : ℝ → ℝ) (N : ℕ) :
    multisectionStep f N = fun ab ↦
      if N = 0 then ab else
        (multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2),
          multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2 + 1)) := by rfl

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.multisectionStep`. -/
lemma multisectionStep_apply (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ) :
    multisectionStep f N ab =
      if N = 0 then ab else
        (multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2),
          multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2 + 1)) := by rfl

/-- Evaluation of `PaperLib.NumericalAnalysis.multisectionStep` for $0 < N$. -/
lemma multisectionStep_of_pos (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (ab : ℝ × ℝ) :
    multisectionStep f N ab =
      (multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2),
        multisectionNode ab.1 ab.2 N (multisectionIndex f N ab.1 ab.2 + 1)) := by
  simp [multisectionStep_apply, hN.ne']

/-- Single-step width scaling $(b' - a') = (b - a) / N$ for $0 < N$. -/
theorem multisectionStep_length (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (ab : ℝ × ℝ) :
    (multisectionStep f N ab).2 - (multisectionStep f N ab).1 = (ab.2 - ab.1) / (N : ℝ) := by
  rw [multisectionStep_of_pos f hN, multisectionNode_succ_sub]

/-- Bisection specialization ($N = 2$): when $f(a) f(b) \le 0$, one step chooses $[a, (a+b)/2]$ if
$f(a) f((a+b)/2) \le 0$ and $[(a+b)/2, b]$ otherwise. -/
theorem multisectionStep_two_eq (f : ℝ → ℝ) {a b : ℝ} (hsign : f a * f b ≤ 0) :
    multisectionStep f 2 (a, b) =
      if f a * f ((a + b) / 2) ≤ 0 then (a, (a + b) / 2) else ((a + b) / 2, b) := by
  have hm : multisectionNode a b 2 1 = (a + b) / 2 := by
    rw [multisectionNode_def]
    norm_num
    ring
  rw [multisectionStep_of_pos f (by norm_num)]
  split_ifs with hleft
  · have hidx : multisectionIndex f 2 a b = 0 :=
      (multisectionIndex_two_eq_zero_iff hsign).mpr hleft
    rw [hidx, zero_add, multisectionNode_zero, hm]
  · have hidx : multisectionIndex f 2 a b = 1 :=
      (multisectionIndex_two_eq_one_iff hsign).mpr (lt_of_not_ge hleft)
    rw [hidx, one_add_one_eq_two, hm, multisectionNode_self a b (by norm_num)]

/-- Iterative $N$-section bracket sequence $(a_k, b_k)$ starting from $(a, b)$. -/
noncomputable def multisectionBracket (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => multisectionStep f N (multisectionBracket f N a b k)

/-- Initial bracket $(a_0, b_0) = (a, b)$. -/
@[simp, grind =]
lemma multisectionBracket_zero (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    multisectionBracket f N a b 0 = (a, b) := by rfl

/-- Recursive step relation for `PaperLib.NumericalAnalysis.multisectionBracket`. -/
lemma multisectionBracket_succ (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) :
    multisectionBracket f N a b (k + 1) =
      multisectionStep f N (multisectionBracket f N a b k) := by rfl

/-- Exact $k$-th bracket width $b_k - a_k = (b - a) / N^k$ for $0 < N$. -/
theorem multisectionBracket_length (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (a b : ℝ) (k : ℕ) :
    (multisectionBracket f N a b k).2 - (multisectionBracket f N a b k).1 =
      (b - a) / (N : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multisectionBracket_succ, multisectionStep_length f hN, ih, pow_succ, div_div]

private lemma multisectionBracket_fst_le_snd (f : ℝ → ℝ) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    (multisectionBracket f N a b k).1 ≤ (multisectionBracket f N a b k).2 := by
  induction k with
  | zero => exact hab
  | succ k ih =>
    rw [multisectionBracket_succ, multisectionStep_apply]
    split_ifs
    · exact ih
    · exact multisectionNode_mono ih N (Nat.le_succ _)

/-- Bracket invariants for $0 < N$, $a \le b$, and $f(a) f(b) \le 0$: at every step $k$,
$a \le a_k \le b_k \le b$ and $f(a_k) f(b_k) \le 0$. -/
theorem multisectionBracket_invariants {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a ≤ b) (hsign : f a * f b ≤ 0) (k : ℕ) :
    a ≤ (multisectionBracket f N a b k).1 ∧
      (multisectionBracket f N a b k).1 ≤ (multisectionBracket f N a b k).2 ∧
      (multisectionBracket f N a b k).2 ≤ b ∧
      f (multisectionBracket f N a b k).1 * f (multisectionBracket f N a b k).2 ≤ 0 := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl, hsign⟩
  | succ k ih =>
    obtain ⟨ha_k, hab_k, hb_k, hsign_k⟩ := ih
    rw [multisectionBracket_succ, multisectionStep_of_pos f hN]
    set x := (multisectionBracket f N a b k).1
    set y := (multisectionBracket f N a b k).2
    set j := multisectionIndex f N x y
    have hj_lt : j < N := multisectionIndex_lt f hN x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ha_k.trans ?_
      simpa only [multisectionNode_zero] using multisectionNode_mono hab_k N (Nat.zero_le j)
    · exact multisectionNode_mono hab_k N (Nat.le_succ j)
    · refine le_trans ?_ hb_k
      simpa only [multisectionNode_self x y hN] using multisectionNode_mono hab_k N hj_lt
    · exact mul_multisectionNode_multisectionIndex_nonpos hN hsign_k

/-- Nestedness of $N$-section brackets: $[a_{k+1}, b_{k+1}] \subseteq [a_k, b_k]$ when $0 < N$
and $a \le b$. -/
theorem multisectionBracket_nested (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    (multisectionBracket f N a b k).1 ≤ (multisectionBracket f N a b (k + 1)).1 ∧
      (multisectionBracket f N a b (k + 1)).2 ≤ (multisectionBracket f N a b k).2 := by
  have hab_k := multisectionBracket_fst_le_snd f N hab k
  rw [multisectionBracket_succ, multisectionStep_of_pos f hN]
  set x := (multisectionBracket f N a b k).1
  set y := (multisectionBracket f N a b k).2
  have hj_lt : multisectionIndex f N x y < N := multisectionIndex_lt f hN x y
  refine ⟨?_, ?_⟩
  · simpa only [multisectionNode_zero] using multisectionNode_mono hab_k N (Nat.zero_le _)
  · simpa only [multisectionNode_self x y hN] using multisectionNode_mono hab_k N hj_lt

/-- Bisection bracket specialization ($N = 2$): under $a \le b$ and $f(a) f(b) \le 0$, the
$(k+1)$-th bracket specializes to standard midpoint bisection. -/
theorem multisectionBracket_two_succ {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsign : f a * f b ≤ 0) (k : ℕ) :
    let ab := multisectionBracket f 2 a b k
    multisectionBracket f 2 a b (k + 1) =
      if f ab.1 * f ((ab.1 + ab.2) / 2) ≤ 0 then (ab.1, (ab.1 + ab.2) / 2)
      else ((ab.1 + ab.2) / 2, ab.2) := by
  have hinv := multisectionBracket_invariants (by norm_num : 0 < 2) hab hsign k
  rw [multisectionBracket_succ]
  simpa using multisectionStep_two_eq f hinv.2.2.2

/-- Midpoint sequence $p_k = (a_k + b_k) / 2$ of the $k$-th $N$-section bracket. -/
noncomputable def multisectionMidpoint (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  ((multisectionBracket f N a b k).1 + (multisectionBracket f N a b k).2) / 2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.multisectionMidpoint`. -/
lemma multisectionMidpoint_def (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    multisectionMidpoint f N a b = fun k ↦
      ((multisectionBracket f N a b k).1 + (multisectionBracket f N a b k).2) / 2 := by rfl

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.multisectionMidpoint`. -/
lemma multisectionMidpoint_apply (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) (k : ℕ) :
    multisectionMidpoint f N a b k =
      ((multisectionBracket f N a b k).1 + (multisectionBracket f N a b k).2) / 2 := by rfl

/-- Membership of the $k$-th midpoint $p_k$ in the $k$-th bracket $[a_k, b_k]$. -/
theorem multisectionMidpoint_mem_multisectionBracket (f : ℝ → ℝ) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    multisectionMidpoint f N a b k ∈
      Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2 := by
  have hab_k := multisectionBracket_fst_le_snd f N hab k
  rw [multisectionMidpoint_apply]
  exact ⟨by linarith, by linarith⟩

end BracketAndMidpoint

section ConvergenceAndStepCounts

/-- Intermediate-value root containment: for $f$ continuous on $[a, b]$ with $a \le b$, $0 < N$,
and $f(a) f(b) \le 0$, every $N$-section bracket $[a_k, b_k]$ contains a root $p$ of $f$. -/
theorem exists_root_mem_multisectionBracket {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (hsign : f a * f b ≤ 0) (k : ℕ) :
    ∃ p ∈ Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2,
      f p = 0 := by
  obtain ⟨ha_k, hab_k, hb_k, hsign_k⟩ := multisectionBracket_invariants hN hab hsign k
  have hf_sub : ContinuousOn f
      (Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2) :=
    hf.mono (Set.Icc_subset_Icc ha_k hb_k)
  rcases mul_nonpos_iff.mp hsign_k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc' hab_k hf_sub ⟨h2, h1⟩
  · exact intermediate_value_Icc hab_k hf_sub ⟨h1, h2⟩

/-- Any two points $q, p \in [a_k, b_k]$ satisfy $|q - p| \le (b - a) / N^k$ for $0 < N$. -/
theorem abs_sub_le_width_of_mem_multisectionBracket {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b : ℝ} {k : ℕ} {q p : ℝ}
    (hq : q ∈ Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2)
    (hp : p ∈ Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2) :
    |q - p| ≤ (b - a) / (N : ℝ) ^ k := by
  have hlen := multisectionBracket_length f hN a b k
  rw [abs_le]
  constructor <;> linarith [hq.1, hq.2, hp.1, hp.2, hlen]

/-- Midpoint proximity to any point $p \in [a_k, b_k]$: $|p_k - p| \le (b - a) / (2 N^k)$ for
$0 < N$. -/
theorem abs_multisectionMidpoint_sub_le_of_mem {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b : ℝ} {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (multisectionBracket f N a b k).1 (multisectionBracket f N a b k).2) :
    |multisectionMidpoint f N a b k - p| ≤ (b - a) / (2 * (N : ℝ) ^ k) := by
  have hlen := multisectionBracket_length f hN a b k
  have hhalf : ((multisectionBracket f N a b k).2 - (multisectionBracket f N a b k).1) / 2 =
      (b - a) / (2 * (N : ℝ) ^ k) := by
    rw [hlen, div_div, mul_comm ((N : ℝ) ^ k) 2]
  rw [multisectionMidpoint_apply, abs_le]
  constructor <;> linarith [hp.1, hp.2, hhalf]

/-- Quantitative midpoint error bound: at every step $k$, there exists a root $p \in [a, b]$
satisfying both $|p_k - p| \le (b - a) / (2 N^k)$ and $|p_k - p| \le (b - a) / N^k$. -/
theorem exists_root_abs_multisectionMidpoint_sub_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (hsign : f a * f b ≤ 0) (k : ℕ) :
    ∃ p ∈ Set.Icc a b, f p = 0 ∧
      |multisectionMidpoint f N a b k - p| ≤ (b - a) / (2 * (N : ℝ) ^ k) ∧
      |multisectionMidpoint f N a b k - p| ≤ (b - a) / (N : ℝ) ^ k := by
  obtain ⟨ha_k, _, hb_k, _⟩ := multisectionBracket_invariants hN hab hsign k
  obtain ⟨p, hp_mem, hp_root⟩ := exists_root_mem_multisectionBracket hf hab hN hsign k
  refine ⟨p, Set.Icc_subset_Icc ha_k hb_k hp_mem, hp_root,
    abs_multisectionMidpoint_sub_le_of_mem hN hp_mem,
    abs_sub_le_width_of_mem_multisectionBracket hN
      (multisectionMidpoint_mem_multisectionBracket f N hab k) hp_mem⟩

/-- Width vanishing: for $2 \le N$, $(b - a) / N^k \to 0$ as $k \to \infty$. -/
theorem tendsto_width_div_pow_zero (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun k ↦ (b - a) / (N : ℝ) ^ k) atTop (𝓝 0) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hinv : Tendsto (fun k : ℕ ↦ ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ hN1)
  have hmul : Tendsto (fun k : ℕ ↦ (b - a) * ((N : ℝ)⁻¹) ^ k) atTop (𝓝 ((b - a) * 0)) :=
    hinv.const_mul (b - a)
  simpa [div_eq_mul_inv, inv_pow, mul_zero] using hmul

/-- Nested-interval limit root: for $f$ continuous on $[a, b]$ with $a \le b$, $2 \le N$, and
$f(a) f(b) \le 0$, there exists a single fixed root $p \in [a, b]$ belonging to every $N$-section
bracket $[a_k, b_k]$. -/
theorem exists_root_forall_mem_multisectionBracket {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N)
    (hsign : f a * f b ≤ 0) :
    ∃ p ∈ Set.Icc a b, f p = 0 ∧
      ∀ k : ℕ, p ∈ Set.Icc (multisectionBracket f N a b k).1
        (multisectionBracket f N a b k).2 := by
  have hN_pos : 0 < N := by omega
  let lhs : ℕ → ℝ := fun k ↦ (multisectionBracket f N a b k).1
  let rhs : ℕ → ℝ := fun k ↦ (multisectionBracket f N a b k).2
  have hlhs_mono : Monotone lhs := monotone_nat_of_le_succ fun k ↦
    (multisectionBracket_nested f hN_pos hab k).1
  have hrhs_anti : Antitone rhs := antitone_nat_of_succ_le fun k ↦
    (multisectionBracket_nested f hN_pos hab k).2
  have hbdd : BddAbove (Set.range lhs) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, hab_k, hb_k, _⟩ := multisectionBracket_invariants hN_pos hab hsign k
    exact hab_k.trans hb_k
  let p : ℝ := ⨆ k : ℕ, lhs k
  have hp_mem_all : ∀ k : ℕ, p ∈ Set.Icc (lhs k) (rhs k) := by
    intro k
    refine ⟨le_ciSup hbdd k, ciSup_le fun i ↦ ?_⟩
    have hinv_max := multisectionBracket_invariants hN_pos hab hsign (max i k)
    exact (hlhs_mono (le_max_left i k)).trans
      (hinv_max.2.1.trans (hrhs_anti (le_max_right i k)))
  have hp_mem : p ∈ Set.Icc a b := by simpa [lhs, rhs] using hp_mem_all 0
  have hroots : ∀ k : ℕ, ∃ q ∈ Set.Icc (lhs k) (rhs k), f q = 0 := fun k ↦
    exists_root_mem_multisectionBracket hf hab hN_pos hsign k
  choose q hq_mem hq_root using hroots
  have hq_sub : ∀ k : ℕ, q k ∈ Set.Icc a b := by
    intro k
    obtain ⟨ha_k, _, hb_k, _⟩ := multisectionBracket_invariants hN_pos hab hsign k
    exact Set.Icc_subset_Icc ha_k hb_k (hq_mem k)
  have hq_norm : ∀ k : ℕ, ‖q k - p‖ ≤ (b - a) / (N : ℝ) ^ k := by
    intro k
    simpa [Real.norm_eq_abs] using
      abs_sub_le_width_of_mem_multisectionBracket hN_pos (hq_mem k) (hp_mem_all k)
  have hq_tend : Tendsto q atTop (𝓝 p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hq_norm (tendsto_width_div_pow_zero a b hN))
  have hq_within : Tendsto q atTop (𝓝[Set.Icc a b] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q hq_tend
      (Eventually.of_forall hq_sub)
  have hf_tend : Tendsto (fun k ↦ f (q k)) atTop (𝓝 (f p)) :=
    (hf p hp_mem).tendsto.comp hq_within
  have hf_zero : Tendsto (fun k ↦ f (q k)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hq_root k).symm)
  exact ⟨p, hp_mem, tendsto_nhds_unique hf_tend hf_zero, hp_mem_all⟩

/-- Fixed-root quantitative error bounds and unconditional convergence: for $f$ continuous on
$[a, b]$ with $a \le b$, $2 \le N$, and $f(a) f(b) \le 0$, there exists a single fixed root
$p \in [a, b]$ such that $|p_k - p| \le (b - a) / (2 N^k)$ and $|p_k - p| \le (b - a) / N^k$
for every step $k \in \mathbb{N}$, and hence $p_k \to p$ as $k \to \infty$. -/
theorem exists_root_forall_abs_multisectionMidpoint_sub_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N)
    (hsign : f a * f b ≤ 0) :
    ∃ p ∈ Set.Icc a b, f p = 0 ∧
      (∀ k : ℕ,
        |multisectionMidpoint f N a b k - p| ≤ (b - a) / (2 * (N : ℝ) ^ k) ∧
        |multisectionMidpoint f N a b k - p| ≤ (b - a) / (N : ℝ) ^ k) ∧
      Tendsto (multisectionMidpoint f N a b) atTop (𝓝 p) := by
  have hN_pos : 0 < N := by omega
  obtain ⟨p, hp_mem, hp_root, hp_all⟩ :=
    exists_root_forall_mem_multisectionBracket hf hab hN hsign
  have hbounds : ∀ k : ℕ,
      |multisectionMidpoint f N a b k - p| ≤ (b - a) / (2 * (N : ℝ) ^ k) ∧
      |multisectionMidpoint f N a b k - p| ≤ (b - a) / (N : ℝ) ^ k := fun k ↦
    ⟨abs_multisectionMidpoint_sub_le_of_mem hN_pos (hp_all k),
      abs_sub_le_width_of_mem_multisectionBracket hN_pos
        (multisectionMidpoint_mem_multisectionBracket f N hab k) (hp_all k)⟩
  have hnorm : ∀ k : ℕ, ‖multisectionMidpoint f N a b k - p‖ ≤ (b - a) / (N : ℝ) ^ k := by
    intro k
    simpa [Real.norm_eq_abs] using (hbounds k).2
  have htend : Tendsto (multisectionMidpoint f N a b) atTop (𝓝 p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm (tendsto_width_div_pow_zero a b hN))
  exact ⟨p, hp_mem, hp_root, hbounds, htend⟩

/-- Convergence of the $N$-section midpoint sequence $p_k \to p$ when $2 \le N$ and $p$ is the
unique root of $f$ in $[a, b]$. -/
theorem tendsto_multisectionMidpoint_of_unique_root {f : ℝ → ℝ} {a b p : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N)
    (hsign : f a * f b ≤ 0) (huniq : ∀ q ∈ Set.Icc a b, f q = 0 → q = p) :
    Tendsto (multisectionMidpoint f N a b) atTop (𝓝 p) := by
  obtain ⟨q, hq_mem, hq_root, _, hqtend⟩ :=
    exists_root_forall_abs_multisectionMidpoint_sub_le hf hab hN hsign
  simpa only [huniq q hq_mem hq_root] using hqtend

/-- Exact real step-count equivalence: for $a < b$, $\mu > 0$, and $1 < N$,
$(b - a) / N^M \le \mu \iff \ln((b - a)/\mu) / \ln N \le M$. -/
theorem div_rpow_le_iff_log_div_le {a b μ N : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hN : 1 < N) (M : ℝ) :
    (b - a) / N ^ M ≤ μ ↔ Real.log ((b - a) / μ) / Real.log N ≤ M := by
  have hN_pos : 0 < N := by linarith
  have hpow_pos : 0 < N ^ M := Real.rpow_pos_of_pos hN_pos M
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN
  have hratio_pos : 0 < (b - a) / μ := div_pos (sub_pos.mpr hab) hμ
  rw [div_le_iff₀ hpow_pos, ← div_le_iff₀' hμ, ← Real.log_le_log_iff hratio_pos hpow_pos,
    Real.log_rpow hN_pos, div_le_iff₀ hlogN_pos]

/-- Exact step-count equivalence for natural exponents and real base $1 < N$:
$(b - a) / N^M \le \mu \iff \ln((b - a)/\mu) / \ln N \le M$. -/
theorem div_pow_le_iff_log_div_le {a b μ N : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hN : 1 < N) (M : ℕ) :
    (b - a) / N ^ M ≤ μ ↔ Real.log ((b - a) / μ) / Real.log N ≤ M := by
  simpa [Real.rpow_natCast] using div_rpow_le_iff_log_div_le hab hμ hN (M : ℝ)

/-- Exact ceiling characterization for natural exponents and real base $1 < N$:
$(b - a) / N^M \le \mu \iff \lceil \ln((b - a)/\mu) / \ln N \rceil \le M$. -/
theorem div_pow_le_iff_natCeil_le_real {a b μ N : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hN : 1 < N) (M : ℕ) :
    (b - a) / N ^ M ≤ μ ↔ Nat.ceil (Real.log ((b - a) / μ) / Real.log N) ≤ M :=
  (div_pow_le_iff_log_div_le hab hμ hN M).trans Nat.ceil_le.symm

/-- Minimal integer step count for real base $1 < N$: $\lceil \ln((b - a)/\mu) / \ln N \rceil$ is
the least $M \in \mathbb{N}$ satisfying $(b - a) / N^M \le \mu$. -/
theorem isLeast_div_pow_le_real {a b μ N : ℝ} (hab : a < b) (hμ : 0 < μ) (hN : 1 < N) :
    IsLeast {M : ℕ | (b - a) / N ^ M ≤ μ}
      (Nat.ceil (Real.log ((b - a) / μ) / Real.log N)) :=
  ⟨(div_pow_le_iff_natCeil_le_real hab hμ hN _).mpr le_rfl,
    fun _ hM ↦ (div_pow_le_iff_natCeil_le_real hab hμ hN _).mp hM⟩

/-- Non-clamping ceiling upper bound for real base $1 < N$: when $0 < \mu \le b - a$, the exact
ceiling step count is strictly less than $\ln((b - a)/\mu) / \ln N + 1$. -/
theorem natCeil_log_div_lt_add_one_real {a b μ N : ℝ} (hμ : 0 < μ) (hμb : μ ≤ b - a)
    (hN : 1 < N) :
    (Nat.ceil (Real.log ((b - a) / μ) / Real.log N) : ℝ) <
      Real.log ((b - a) / μ) / Real.log N + 1 := by
  have hratio_ge : 1 ≤ (b - a) / μ := (one_le_div hμ).mpr hμb
  have hx_nonneg : 0 ≤ Real.log ((b - a) / μ) / Real.log N :=
    div_nonneg (Real.log_nonneg hratio_ge) (Real.log_pos hN).le
  exact Nat.ceil_lt_add_one hx_nonneg

/-- Exact natural step-count equivalence via ceiling: for $a < b$, $\mu > 0$, and $2 \le N$,
$(b - a) / N^M \le \mu \iff \lceil \ln((b - a)/\mu) / \ln N \rceil \le M$. -/
theorem div_pow_le_iff_natCeil_le {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ)
    {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (b - a) / (N : ℝ) ^ M ≤ μ ↔
      Nat.ceil (Real.log ((b - a) / μ) / Real.log (N : ℝ)) ≤ M := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact div_pow_le_iff_natCeil_le_real hab hμ hN1 M

/-- Non-clamping ceiling upper bound: when $0 < \mu \le b - a$ and $2 \le N$, the exact
ceiling step count is strictly less than $\ln((b - a)/\mu) / \ln N + 1$. -/
theorem natCeil_log_div_lt_add_one {a b μ : ℝ} (hμ : 0 < μ) (hμb : μ ≤ b - a)
    {N : ℕ} (hN : 2 ≤ N) :
    (Nat.ceil (Real.log ((b - a) / μ) / Real.log (N : ℝ)) : ℝ) <
      Real.log ((b - a) / μ) / Real.log (N : ℝ) + 1 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact natCeil_log_div_lt_add_one_real hμ hμb hN1

/-- Sharpness of the ceiling step count: when $a < b$, $0 < \mu < b - a$, and $2 \le N$, setting
$M_0 = \lceil \ln((b - a)/\mu) / \ln N \rceil$ gives $M_0 > 0$ and $(b - a) / N^{M_0 - 1} > \mu$. -/
theorem lt_div_pow_natCeil_sub_one {a b μ : ℝ} (hab : a < b) (hμ : 0 < μ) (hμb : μ < b - a)
    {N : ℕ} (hN : 2 ≤ N) :
    let M₀ := Nat.ceil (Real.log ((b - a) / μ) / Real.log (N : ℝ))
    0 < M₀ ∧ μ < (b - a) / (N : ℝ) ^ (M₀ - 1) := by
  intro M₀
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hratio_gt : 1 < (b - a) / μ := (one_lt_div hμ).mpr hμb
  have hM₀_pos : 0 < M₀ :=
    Nat.ceil_pos.mpr (div_pos (Real.log_pos hratio_gt) (Real.log_pos hN1))
  have hnot : ¬ (b - a) / (N : ℝ) ^ (M₀ - 1) ≤ μ := by
    rw [div_pow_le_iff_natCeil_le hab hμ hN (M₀ - 1)]
    omega
  exact ⟨hM₀_pos, lt_of_not_ge hnot⟩

/-- Direct bracket-width step-count equivalence: for $a < b$, $\mu > 0$, and $2 \le N$,
$b_M - a_M \le \mu$ holds if and only if $\lceil \ln((b - a)/\mu) / \ln N \rceil \le M$. -/
theorem multisectionBracket_length_le_iff_natCeil_le (f : ℝ → ℝ) {a b μ : ℝ}
    (hab : a < b) (hμ : 0 < μ) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (multisectionBracket f N a b M).2 - (multisectionBracket f N a b M).1 ≤ μ ↔
      Nat.ceil (Real.log ((b - a) / μ) / Real.log (N : ℝ)) ≤ M := by
  rw [multisectionBracket_length f (by omega) a b M, div_pow_le_iff_natCeil_le hab hμ hN M]

/-- Minimal integer iteration count achieving bracket width $b_M - a_M \le \mu$ for $N$-section
with $a < b$, $\mu > 0$, and $2 \le N$. -/
theorem isLeast_multisectionBracket_length_le (f : ℝ → ℝ) {a b μ : ℝ}
    (hab : a < b) (hμ : 0 < μ) {N : ℕ} (hN : 2 ≤ N) :
    IsLeast
      {M : ℕ | (multisectionBracket f N a b M).2 - (multisectionBracket f N a b M).1 ≤ μ}
      (Nat.ceil (Real.log ((b - a) / μ) / Real.log (N : ℝ))) :=
  ⟨(multisectionBracket_length_le_iff_natCeil_le f hab hμ hN _).mpr le_rfl,
    fun _ hM ↦ (multisectionBracket_length_le_iff_natCeil_le f hab hμ hN _).mp hM⟩

end ConvergenceAndStepCounts

section Witnesses

private lemma sq_sub_two_sign_Icc :
    (fun x : ℝ ↦ x ^ 2 - 2) 1 * (fun x : ℝ ↦ x ^ 2 - 2) 2 ≤ 0 := by
  norm_num

private lemma sq_sub_two_unique_root :
    ∀ q ∈ Set.Icc (1 : ℝ) 2, (fun x : ℝ ↦ x ^ 2 - 2) q = 0 → q = Real.sqrt 2 := by
  intro q hq hroot
  have hq_sq : q ^ 2 = 2 := by linarith
  have hq_nonneg : 0 ≤ q := by linarith [hq.1]
  rw [← hq_sq, Real.sqrt_sq hq_nonneg]

/-- Step-1 bisection ($N = 2$) witness on $f(x) = x^2 - 2$ over $[1, 2]$: the bracket narrows to
$[1, 3 / 2]$. -/
theorem multisectionBracket_sq_sub_two_two_one :
    multisectionBracket (fun x : ℝ ↦ x ^ 2 - 2) 2 1 2 1 = (1, 3 / 2) := by
  rw [multisectionBracket_succ, multisectionBracket_zero,
    multisectionStep_two_eq _ sq_sub_two_sign_Icc]
  norm_num

/-- Step-1 trisection ($N = 3$) witness on $f(x) = x^2 - 2$ over $[1, 2]$: since $f(1) f(4/3) > 0$
and $f(4/3) f(5/3) \le 0$, the bracket narrows to $[4 / 3, 5 / 3]$. -/
theorem multisectionBracket_sq_sub_two_three_one :
    multisectionBracket (fun x : ℝ ↦ x ^ 2 - 2) 3 1 2 1 = (4 / 3, 5 / 3) := by
  have hidx : multisectionIndex (fun x : ℝ ↦ x ^ 2 - 2) 3 1 2 = 1 := by
    rw [multisectionIndex_eq_iff (by norm_num) (by norm_num) sq_sub_two_sign_Icc]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [multisectionNode_def]
      norm_num
    · simp only [multisectionNode_def]
      norm_num
  rw [multisectionBracket_succ, multisectionBracket_zero,
    multisectionStep_of_pos _ (by norm_num), hidx]
  simp only [multisectionNode_def]
  ext <;> norm_num

/-- Convergence witness on $f(x) = x^2 - 2$ over $[1, 2]$: for every $N \ge 2$ (including $N = 2$
and $N = 3$), the $N$-section midpoints converge to $\sqrt{2}$. -/
theorem tendsto_multisectionMidpoint_sq_sub_two {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (multisectionMidpoint (fun x : ℝ ↦ x ^ 2 - 2) N 1 2) atTop (𝓝 (Real.sqrt 2)) :=
  tendsto_multisectionMidpoint_of_unique_root (by fun_prop) (by norm_num) hN
    sq_sub_two_sign_Icc sq_sub_two_unique_root

/-- Sharpness witness for $2 \le N$: at $N = 1$ on $f(x) = x^2 - 2$ over $[1, 2]$, the brackets
stagnate at $(1, 2)$ and the midpoints remain constant at $3 / 2$, failing to converge to
$\sqrt{2}$. -/
theorem not_tendsto_multisectionMidpoint_sq_sub_two_one :
    ¬ Tendsto (multisectionMidpoint (fun x : ℝ ↦ x ^ 2 - 2) 1 1 2) atTop (𝓝 (Real.sqrt 2)) := by
  have hconst : ∀ k : ℕ, multisectionBracket (fun x : ℝ ↦ x ^ 2 - 2) 1 1 2 k = (1, 2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hidx : multisectionIndex (fun x : ℝ ↦ x ^ 2 - 2) 1 1 2 = 0 := by
        have hlt := multisectionIndex_lt (fun x : ℝ ↦ x ^ 2 - 2) (by norm_num : 0 < 1) 1 2
        omega
      rw [multisectionBracket_succ, ih, multisectionStep_of_pos _ (by norm_num), hidx, zero_add,
        multisectionNode_zero, multisectionNode_self 1 2 (by norm_num)]
  have hmid : ∀ k : ℕ, multisectionMidpoint (fun x : ℝ ↦ x ^ 2 - 2) 1 1 2 k = 3 / 2 := by
    intro k
    rw [multisectionMidpoint_apply, hconst k]
    norm_num
  intro htend
  have htend' : Tendsto (fun _ : ℕ ↦ (3 / 2 : ℝ)) atTop (𝓝 (Real.sqrt 2)) :=
    htend.congr fun k ↦ hmid k
  have hlim : (3 / 2 : ℝ) = Real.sqrt 2 :=
    tendsto_nhds_unique tendsto_const_nhds htend'
  have hsq : (3 / 2 : ℝ) ^ 2 = 2 := by
    calc
      (3 / 2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [hlim]
      _ = 2 := Real.sq_sqrt (by norm_num)
  norm_num at hsq

end Witnesses

end PaperLib.NumericalAnalysis
