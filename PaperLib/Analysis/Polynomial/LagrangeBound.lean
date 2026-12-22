module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lagrange Polynomial Root Bounds

Explicit coefficient-driven upper bounds on roots of univariate polynomials and coefficient-power
inequalities via Lagrange's geometric-series domination method:

1. **Core Lagrange bound (`Polynomial.lagrangeRootBound`)**: for $n \ge 1$ and
   $a : \mathbb{N} \to \mathbb{R}$,
   $$L(n, a) = 2 \max_{0 \le i < n} \bigl(\max(a_i / a_n, 0)\bigr)^{1/(n - i)},$$
   dominates every $x \ge 0$ satisfying $a_n x^n \le \sum_{i = 0}^{n - 1} a_i x^i$ when $a_n > 0$
   (`Polynomial.le_lagrangeRootBound_of_le_sum`, and without lower-coefficient nonnegativity in
   `Polynomial.le_lagrangeRootBound_of_le_sum_signed`).
2. **Normed-ring and complex Cauchy–Lagrange root bounds**: for any nonzero $p \in K[X]$ over a
   normed division ring $K$, every root $z \in K$ satisfies
   $\|z\| \le L(\deg^+ p,\, i \mapsto \|a_i\|)$ (`Polynomial.IsRoot.norm_le_lagrangeRootBound`);
   specializing to $p \in \mathbb{R}[X]$ bounds every complex root
   (`Polynomial.norm_le_lagrangeRootBound_of_aeval_eq_zero`) and real root
   (`Polynomial.IsRoot.abs_le_lagrangeRootBound`).
3. **Real positive-root Lagrange bound**: for $p \in \mathbb{R}[X]$ with positive leading
   coefficient $a_n > 0$, every root $x \ge 0$ (and more generally every $x \ge 0$ with
   $p(x) \le 0$) satisfies
   $x \le L(\deg^+ p,\, i \mapsto \mathbf{1}_{i < n}(-a_i) + \mathbf{1}_{i \ge n} a_i)$
   (`Polynomial.IsRoot.le_lagrangeRootBound`, `Polynomial.le_lagrangeRootBound_of_eval_le_zero`),
   forcing $p(x) > 0$ strictly above the bound (`Polynomial.eval_pos_of_lagrangeRootBound_lt`).
4. **Concrete and sharpness witnesses**: exact evaluation on $X^2 - 2X - 1$ (root $1 + \sqrt{2}$)
   and $X^2 - X - 1$ (golden-ratio root $(1 + \sqrt{5})/2 > 1$), asymptotic sharpness of the
   factor $2$ across $X^n - \sum_{i < n} X^i$ for every $c < 2$, and counterexamples showing
   failure when $a_n > 0$, $x \ge 0$, or lower-coefficient sign adjustment is omitted.

## Main declarations

- `Polynomial.lagrangeRootBound`, `Polynomial.lagrangeRootBound_def`,
  `Polynomial.lagrangeRootBound_of_one_le`, `Polynomial.lagrangeRootBound_zero`,
  `Polynomial.lagrangeRootBound_one`, `Polynomial.lagrangeRootBound_nonneg`,
  `Polynomial.lagrangeRootBound_le_iff`, `Polynomial.le_lagrangeRootBound_iff`,
  `Polynomial.max_div_rpow_le_half_lagrangeRootBound`,
  `Polynomial.div_rpow_le_half_lagrangeRootBound`, `Polynomial.lagrangeRootBound_congr`
- `Polynomial.le_lagrangeRootBound_of_le_sum`, `Polynomial.le_lagrangeRootBound_of_le_sum_signed`
- `Polynomial.lagrangeRootBound_norm_coeff`, `Polynomial.IsRoot.norm_le_lagrangeRootBound`,
  `Polynomial.norm_le_lagrangeRootBound_of_mem_roots`,
  `Polynomial.norm_le_lagrangeRootBound_of_aeval_eq_zero`,
  `Polynomial.IsRoot.abs_le_lagrangeRootBound`, `Polynomial.le_lagrangeRootBound_of_eval_le_zero`,
  `Polynomial.IsRoot.le_lagrangeRootBound`, `Polynomial.eval_pos_of_lagrangeRootBound_lt`,
  `Polynomial.le_lagrangeRootBound_of_sub_sum_isRoot`
- `Polynomial.lagrangeRootBound_X_sq_sub_two_X_sub_one`,
  `Polynomial.lagrangeRootBound_golden_ratio_witness`,
  `Polynomial.lagrangeRootBound_factor_two_sharp`,
  `Polynomial.lagrangeRootBound_X_sq_add_one`,
  `Polynomial.not_le_lagrangeRootBound_without_pos_leading`,
  `Polynomial.not_abs_le_lagrangeRootBound_without_nonneg_x`,
  `Polynomial.not_isRoot_le_lagrangeRootBound_raw_coeff`

## References

* Coralia Cartis, Sadok Jerad, Karl Welzel, *On Global Rates for Regularization Methods based on
  Secant Derivative Approximations*, arXiv:2509.07580 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section DefinitionAndAPI

/-- **Lagrange's polynomial root bound** for formal degree $n \ge 1$ and coefficient sequence
$a : \mathbb{N} \to \mathbb{R}$, given by
$2 \max_{0 \le i < n} (\max(a_i / a_n, 0))^{1 / (n - i)}$, and defaulting to $0$ when $n = 0$. -/
noncomputable def lagrangeRootBound (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  if h : 1 ≤ n then
    2 * (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
      fun i ↦ (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹)
  else 0

/-- Definitional unfolding of `Polynomial.lagrangeRootBound`. -/
theorem lagrangeRootBound_def (n : ℕ) (a : ℕ → ℝ) :
    lagrangeRootBound n a =
      if h : 1 ≤ n then
        2 * (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
          fun i ↦ (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹)
      else 0 := by rfl

/-- Positive-degree formula for `Polynomial.lagrangeRootBound`. -/
theorem lagrangeRootBound_of_one_le {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) :
    lagrangeRootBound n a =
      2 * (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
        fun i ↦ (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹) := by
  simp only [lagrangeRootBound_def, hn, ↓reduceDIte]

/-- At degree `0`, `Polynomial.lagrangeRootBound 0 a` equals `0`. -/
@[simp, grind =] theorem lagrangeRootBound_zero (a : ℕ → ℝ) : lagrangeRootBound 0 a = 0 := by
  simp [lagrangeRootBound]

/-- At degree `1`, `Polynomial.lagrangeRootBound 1 a` equals `2 * max (a 0 / a 1) 0`. -/
@[simp, grind =] theorem lagrangeRootBound_one (a : ℕ → ℝ) :
    lagrangeRootBound 1 a = 2 * max (a 0 / a 1) 0 := by
  simp [lagrangeRootBound]

/-- `Polynomial.lagrangeRootBound` is always nonnegative. -/
@[simp] theorem lagrangeRootBound_nonneg (n : ℕ) (a : ℕ → ℝ) : 0 ≤ lagrangeRootBound n a := by
  rw [lagrangeRootBound_def]
  split_ifs with hn
  · refine mul_nonneg zero_le_two ?_
    obtain ⟨i, hi⟩ := Finset.nonempty_range_iff.mpr (by omega)
    exact (Real.rpow_nonneg (le_max_right _ _) _).trans
      (Finset.le_sup' (fun j ↦ (max (a j / a n) 0) ^ (((n - j : ℕ) : ℝ)⁻¹)) hi)
  · exact le_rfl

/-- Characterization of upper bounds on `Polynomial.lagrangeRootBound n a` when $1 \le n$. -/
theorem lagrangeRootBound_le_iff {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} {M : ℝ} :
    lagrangeRootBound n a ≤ M ↔
      ∀ i < n, 2 * (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹) ≤ M := by
  rw [lagrangeRootBound_of_one_le hn, ← le_div_iff₀' two_pos, Finset.sup'_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_range, le_div_iff₀' two_pos]

/-- Characterization of lower bounds on `Polynomial.lagrangeRootBound n a` when $1 \le n$. -/
theorem le_lagrangeRootBound_iff {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} {c : ℝ} :
    c ≤ lagrangeRootBound n a ↔
      ∃ i < n, c ≤ 2 * (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹) := by
  rw [lagrangeRootBound_of_one_le hn, ← div_le_iff₀' two_pos, Finset.le_sup'_iff]
  refine exists_congr fun i ↦ ?_
  rw [Finset.mem_range, div_le_iff₀' two_pos]

/-- For every $i < n$, $(\max(a_i / a_n, 0))^{1/(n - i)}$ is at most half of
`Polynomial.lagrangeRootBound n a`. -/
theorem max_div_rpow_le_half_lagrangeRootBound {n i : ℕ} (hi : i < n) (a : ℕ → ℝ) :
    (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹) ≤ lagrangeRootBound n a / 2 := by
  rw [lagrangeRootBound_of_one_le (by omega), mul_div_cancel_left₀ _ two_ne_zero]
  exact Finset.le_sup'
    (fun j ↦ (max (a j / a n) 0) ^ (((n - j : ℕ) : ℝ)⁻¹)) (Finset.mem_range.mpr hi)

/-- For every $i < n$ with $a_i / a_n \ge 0$, $(a_i / a_n)^{1/(n - i)}$ is at most half of
`Polynomial.lagrangeRootBound n a`. -/
theorem div_rpow_le_half_lagrangeRootBound {n i : ℕ} (hi : i < n) {a : ℕ → ℝ}
    (ha : 0 ≤ a i / a n) :
    (a i / a n) ^ (((n - i : ℕ) : ℝ)⁻¹) ≤ lagrangeRootBound n a / 2 := by
  simpa [max_eq_left ha] using max_div_rpow_le_half_lagrangeRootBound hi a

/-- Congruence of `Polynomial.lagrangeRootBound` under agreement on indices $\le n$. -/
theorem lagrangeRootBound_congr {n : ℕ} {a b : ℕ → ℝ} (hi : ∀ i < n, a i = b i)
    (hn : a n = b n) : lagrangeRootBound n a = lagrangeRootBound n b := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [lagrangeRootBound_of_one_le hpos, lagrangeRootBound_of_one_le hpos]
    congr 1
    refine Finset.sup'_congr _ rfl fun i hi' ↦ ?_
    rw [hi i (Finset.mem_range.mp hi'), hn]

end DefinitionAndAPI

section CoreBound

private lemma sum_range_half_pow_sub (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - i) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have hshift : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (m + 1 - i) =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him := Finset.mem_range.mp hi
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ']
    rw [hshift, ih, pow_succ]
    ring

/-- **Lagrange's polynomial inequality bound (nonnegative lower coefficients)**: for $n \ge 1$,
if $a_n > 0$, $a_i \ge 0$ for all $i < n$, and $x \ge 0$ satisfies
$a_n x^n \le \sum_{i = 0}^{n - 1} a_i x^i$, then $x \le \mathrm{lagrangeRootBound}\; n\; a$. -/
theorem le_lagrangeRootBound_of_le_sum {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} (han : 0 < a n)
    (ha : ∀ i < n, 0 ≤ a i) {x : ℝ} (hx : 0 ≤ x)
    (hsum : a n * x ^ n ≤ ∑ i ∈ Finset.range n, a i * x ^ i) :
    x ≤ lagrangeRootBound n a := by
  by_contra! hlt
  have hx_pos : 0 < x := (lagrangeRootBound_nonneg n a).trans_lt hlt
  set M := (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
    fun i ↦ (max (a i / a n) 0) ^ (((n - i : ℕ) : ℝ)⁻¹)
  have hM_lt : M < x / 2 := by
    have hdef : lagrangeRootBound n a = 2 * M := lagrangeRootBound_of_one_le hn a
    linarith
  have hterm : ∀ i ∈ Finset.range n, a i * x ^ i ≤ a n * x ^ n * (1 / 2 : ℝ) ^ (n - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hdiv_nonneg : 0 ≤ a i / a n := div_nonneg (ha i hi) han.le
    have hle_M : (a i / a n) ^ (((n - i : ℕ) : ℝ)⁻¹) ≤ M := by
      simpa [max_eq_left hdiv_nonneg] using
        Finset.le_sup' (fun j ↦ (max (a j / a n) 0) ^ (((n - j : ℕ) : ℝ)⁻¹))
          (Finset.mem_range.mpr hi)
    have hrpow : (a i / a n) ^ (((n - i : ℕ) : ℝ)⁻¹) ≤ x / 2 := hle_M.trans hM_lt.le
    have hk_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : a i / a n ≤ (x / 2) ^ (n - i) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nonneg _) hrpow hk_pos.le
      rwa [← Real.rpow_mul hdiv_nonneg, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hr
    have hai_le : a i ≤ a n * (x / 2) ^ (n - i) := by
      linarith [(div_le_iff₀ han).mp hpow_le]
    have hpow_x : x ^ (n - i) * x ^ i = x ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hi.le]
    calc a i * x ^ i
        ≤ a n * (x / 2) ^ (n - i) * x ^ i := mul_le_mul_of_nonneg_right hai_le (pow_nonneg hx i)
      _ = a n * (x ^ (n - i) * x ^ i) * (1 / 2 : ℝ) ^ (n - i) := by
          rw [div_eq_mul_one_div, mul_pow]; ring
      _ = a n * x ^ n * (1 / 2 : ℝ) ^ (n - i) := by rw [hpow_x]
  have hle_sum : ∑ i ∈ Finset.range n, a i * x ^ i ≤ a n * x ^ n * (1 - (1 / 2 : ℝ) ^ n) := by
    calc ∑ i ∈ Finset.range n, a i * x ^ i
        ≤ ∑ i ∈ Finset.range n, a n * x ^ n * (1 / 2 : ℝ) ^ (n - i) := Finset.sum_le_sum hterm
      _ = a n * x ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - i) := (Finset.mul_sum _ _ _).symm
      _ = a n * x ^ n * (1 - (1 / 2 : ℝ) ^ n) := by rw [sum_range_half_pow_sub]
  have hlt_one : 1 - (1 / 2 : ℝ) ^ n < 1 := by
    linarith [pow_pos (by positivity : (0 : ℝ) < 1 / 2) n]
  have hanx_pos : 0 < a n * x ^ n := mul_pos han (pow_pos hx_pos n)
  linarith [mul_lt_of_lt_one_right hanx_pos hlt_one]

/-- **Lagrange's polynomial inequality bound (arbitrary lower-coefficient signs)**: for $n \ge 1$,
if $a_n > 0$ and $x \ge 0$ satisfies $a_n x^n \le \sum_{i = 0}^{n - 1} a_i x^i$, then
$x \le \mathrm{lagrangeRootBound}\; n\; a$. -/
theorem le_lagrangeRootBound_of_le_sum_signed {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} (han : 0 < a n)
    {x : ℝ} (hx : 0 ≤ x) (hsum : a n * x ^ n ≤ ∑ i ∈ Finset.range n, a i * x ^ i) :
    x ≤ lagrangeRootBound n a := by
  let a' : ℕ → ℝ := fun i ↦ if i < n then max (a i) 0 else a n
  have ha'n : 0 < a' n := by simp [a', han]
  have ha'i : ∀ i < n, 0 ≤ a' i := fun i hi ↦ by simp [a', hi]
  have hsum' : a' n * x ^ n ≤ ∑ i ∈ Finset.range n, a' i * x ^ i := by
    have ha'n_eq : a' n = a n := by simp [a']
    rw [ha'n_eq]
    refine hsum.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hin : i < n := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (by simp [a', hin]) (pow_nonneg hx i)
  have hle := le_lagrangeRootBound_of_le_sum hn ha'n ha'i hx hsum'
  have hcongr : lagrangeRootBound n a' = lagrangeRootBound n a := by
    rw [lagrangeRootBound_of_one_le hn, lagrangeRootBound_of_one_le hn]
    congr 1
    refine Finset.sup'_congr _ rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    simp only [a', hin, ↓reduceIte, lt_self_iff_false]
    rcases le_total (a i) 0 with hle0 | hge0
    · rw [max_eq_right hle0, zero_div, max_eq_right le_rfl,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg hle0 han.le)]
    · rw [max_eq_left hge0, max_eq_left (div_nonneg hge0 han.le)]
  exact hcongr ▸ hle

end CoreBound

section PolynomialSpecializations

/-- Explicit form of `Polynomial.lagrangeRootBound` for the coefficient norms of $p \in K[X]$
over a normed division ring $K$. -/
theorem lagrangeRootBound_norm_coeff {K : Type*} [NormedDivisionRing K] (p : K[X]) :
    lagrangeRootBound p.natDegree (fun i ↦ ‖p.coeff i‖) =
      if h : 1 ≤ p.natDegree then
        2 * (Finset.range p.natDegree).sup' (Finset.nonempty_range_iff.mpr (by omega))
          fun i ↦ (‖p.coeff i‖ / ‖p.leadingCoeff‖) ^ (((p.natDegree - i : ℕ) : ℝ)⁻¹)
      else 0 := by
  rw [lagrangeRootBound_def]
  split_ifs with hn
  · congr 1
    refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
    rw [coeff_natDegree, max_eq_left (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  · rfl

/-- **Cauchy–Lagrange root bound over normed division rings**: every root $z \in K$ of a nonzero
polynomial $p \in K[X]$ satisfies $\|z\| \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;
(\mathrm{fun}\; i \mapsto \|a_i\|)$. -/
theorem IsRoot.norm_le_lagrangeRootBound {K : Type*} [NormedDivisionRing K]
    {p : K[X]} (hp : p ≠ 0) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ lagrangeRootBound p.natDegree (fun i ↦ ‖p.coeff i‖) := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hn
  · rw [eq_C_of_natDegree_eq_zero hdeg0] at hp hz
    exact absurd (C_eq_zero.mpr (by simpa using hz.eq_zero)) hp
  · set n := p.natDegree
    have hlead : 0 < ‖p.coeff n‖ := by
      rw [show p.coeff n = p.leadingCoeff from coeff_natDegree]
      exact norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
    have heval : p.coeff n * z ^ n = -∑ i ∈ Finset.range n, p.coeff i * z ^ i := by
      have h := hz.eq_zero
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      exact eq_neg_of_add_eq_zero_right h
    have hsum : ‖p.coeff n‖ * ‖z‖ ^ n ≤ ∑ i ∈ Finset.range n, ‖p.coeff i‖ * ‖z‖ ^ i := by
      calc ‖p.coeff n‖ * ‖z‖ ^ n
          = ‖p.coeff n * z ^ n‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ i ∈ Finset.range n, p.coeff i * z ^ i‖ := by rw [heval, norm_neg]
        _ ≤ ∑ i ∈ Finset.range n, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range n, ‖p.coeff i‖ * ‖z‖ ^ i :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow]
    exact le_lagrangeRootBound_of_le_sum hn hlead (fun _ _ ↦ norm_nonneg _) (norm_nonneg z) hsum

/-- Over a normed field $F$, every $z \in p.\mathrm{roots}$ satisfies
$\|z\| \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;(\mathrm{fun}\; i \mapsto \|a_i\|)$. -/
theorem norm_le_lagrangeRootBound_of_mem_roots {F : Type*} [NormedField F] {p : F[X]} {z : F}
    (hz : z ∈ p.roots) :
    ‖z‖ ≤ lagrangeRootBound p.natDegree (fun i ↦ ‖p.coeff i‖) :=
  (isRoot_of_mem_roots hz).norm_le_lagrangeRootBound (ne_zero_of_mem_roots hz)

/-- **Cauchy–Lagrange complex root bound**: every complex root $z \in \mathbb{C}$ of a nonzero
real polynomial $p \in \mathbb{R}[X]$ satisfies
$\|z\| \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;(\mathrm{fun}\; i \mapsto \|a_i\|)$. -/
theorem norm_le_lagrangeRootBound_of_aeval_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) :
    ‖z‖ ≤ lagrangeRootBound p.natDegree (fun i ↦ ‖p.coeff i‖) := by
  have hp_map : p.map (algebraMap ℝ ℂ) ≠ 0 :=
    mt (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hp
  have hroot : (p.map (algebraMap ℝ ℂ)).IsRoot z := by rwa [IsRoot.def, eval_map_algebraMap]
  have h := hroot.norm_le_lagrangeRootBound hp_map
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  rw [hdeg] at h
  refine h.trans_eq (lagrangeRootBound_congr (fun i _ ↦ ?_) ?_)
  · rw [coeff_map]; exact Complex.norm_real (p.coeff i)
  · rw [coeff_map]; exact Complex.norm_real (p.coeff p.natDegree)

/-- **Cauchy–Lagrange real root bound**: every real root $x \in \mathbb{R}$ of a nonzero real
polynomial $p \in \mathbb{R}[X]$ satisfies
$|x| \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;(\mathrm{fun}\; i \mapsto \|a_i\|)$. -/
theorem IsRoot.abs_le_lagrangeRootBound {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.IsRoot x) :
    |x| ≤ lagrangeRootBound p.natDegree (fun i ↦ ‖p.coeff i‖) :=
  Real.norm_eq_abs x ▸ hx.norm_le_lagrangeRootBound hp

/-- **Lagrange's positive-root bound (evaluation form)**: if $p \in \mathbb{R}[X]$ has positive
leading coefficient, then every $x \ge 0$ with $p(x) \le 0$ satisfies
$x \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;
(\mathrm{fun}\; i \mapsto \text{if } i < \deg^+ p \text{ then } -a_i \text{ else } a_i)$. -/
theorem le_lagrangeRootBound_of_eval_le_zero {p : ℝ[X]} (hlead : 0 < p.leadingCoeff)
    {x : ℝ} (hx : 0 ≤ x) (hpx : p.eval x ≤ 0) :
    x ≤ lagrangeRootBound p.natDegree
      (fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i) := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hn
  · rw [eq_C_of_natDegree_eq_zero hdeg0, eval_C] at hpx
    rw [← coeff_natDegree, hdeg0] at hlead
    linarith
  · set n := p.natDegree
    let a : ℕ → ℝ := fun i ↦ if i < n then -p.coeff i else p.coeff i
    have han : 0 < a n := by simpa [a, n, coeff_natDegree] using hlead
    have heval : p.eval x = (∑ i ∈ Finset.range n, p.coeff i * x ^ i) + p.leadingCoeff * x ^ n := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
    have hsum : a n * x ^ n ≤ ∑ i ∈ Finset.range n, a i * x ^ i := by
      have hneg_sum : ∑ i ∈ Finset.range n, a i * x ^ i =
          -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [a, Finset.mem_range.mp hi]
      rw [hneg_sum, show a n = p.leadingCoeff by simp [a, n, coeff_natDegree]]
      linarith
    exact le_lagrangeRootBound_of_le_sum_signed hn han hx hsum

/-- **Lagrange's positive-root bound**: if $p \in \mathbb{R}[X]$ has positive leading
coefficient, then every nonnegative root $x \ge 0$ of $p$ satisfies
$x \le \mathrm{lagrangeRootBound}\;(\deg^+ p)\;
(\mathrm{fun}\; i \mapsto \text{if } i < \deg^+ p \text{ then } -a_i \text{ else } a_i)$. -/
theorem IsRoot.le_lagrangeRootBound {p : ℝ[X]} (hlead : 0 < p.leadingCoeff)
    {x : ℝ} (hx : 0 ≤ x) (hroot : p.IsRoot x) :
    x ≤ lagrangeRootBound p.natDegree
      (fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i) :=
  le_lagrangeRootBound_of_eval_le_zero hlead hx hroot.eq_zero.le

/-- Above Lagrange's positive-root bound, a real polynomial with positive leading coefficient
is strictly positive. -/
theorem eval_pos_of_lagrangeRootBound_lt {p : ℝ[X]} (hlead : 0 < p.leadingCoeff) {x : ℝ}
    (hx : lagrangeRootBound p.natDegree
      (fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i) < x) :
    0 < p.eval x := by
  by_contra! hle
  have hx0 : 0 ≤ x := (lagrangeRootBound_nonneg _ _).trans hx.le
  exact hx.not_ge (le_lagrangeRootBound_of_eval_le_zero hlead hx0 hle)

/-- **Sign-split polynomial form of Lagrange's bound**: for $n \ge 1$, $b_n > 0$, and $b_i \ge 0$
for $i < n$, any root $x \ge 0$ of $b_n X^n - \sum_{i = 0}^{n - 1} b_i X^i$ satisfies
$x \le \mathrm{lagrangeRootBound}\; n\; b$. -/
theorem le_lagrangeRootBound_of_sub_sum_isRoot {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℝ} (hbn : 0 < b n)
    (hb : ∀ i < n, 0 ≤ b i) {x : ℝ} (hx : 0 ≤ x)
    (hroot : (C (b n) * X ^ n - ∑ i ∈ Finset.range n, C (b i) * X ^ i).IsRoot x) :
    x ≤ lagrangeRootBound n b := by
  have heval : b n * x ^ n ≤ ∑ i ∈ Finset.range n, b i * x ^ i := by
    have h := hroot.eq_zero
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
    linarith
  exact le_lagrangeRootBound_of_le_sum hn hbn hb hx heval

end PolynomialSpecializations

section Witnesses

/-- Active positive witness: $p(X) = X^2 - 2X - 1$ has positive root $1 + \sqrt{2}$, positive-root
Lagrange bound equal to $4$, and $0 < 1 + \sqrt{2} \le 4$. -/
theorem lagrangeRootBound_X_sq_sub_two_X_sub_one :
    let p : ℝ[X] := X ^ 2 - C 2 * X - 1
    let a : ℕ → ℝ := fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i
    p.natDegree = 2 ∧ 0 < p.leadingCoeff ∧ lagrangeRootBound p.natDegree a = 4 ∧
      0 < 1 + Real.sqrt 2 ∧ p.IsRoot (1 + Real.sqrt 2) ∧
      1 + Real.sqrt 2 ≤ lagrangeRootBound p.natDegree a := by
  intro p a
  have hc0 : p.coeff 0 = -1 := by simp [p]
  have hc1 : p.coeff 1 = -2 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 1 := by simp [p, coeff_one]
  have habove : ∀ k > 2, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega]
  have hdeg : p.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr habove) (by linarith)
  have hlead : 0 < p.leadingCoeff := by
    rw [← coeff_natDegree, hdeg, hc2]; exact one_pos
  have ha_eq : lagrangeRootBound p.natDegree a = 4 := by
    rw [hdeg]
    refine le_antisymm ?_ ?_
    · rw [lagrangeRootBound_le_iff (by decide)]
      intro i hi
      interval_cases i
      · simp [a, hdeg, hc0, hc2]; norm_num
      · simp [a, hdeg, hc1, hc2]; norm_num
    · rw [le_lagrangeRootBound_iff (by decide)]
      refine ⟨1, by decide, ?_⟩
      simp [a, hdeg, hc1, hc2]; norm_num
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hroot : p.IsRoot (1 + Real.sqrt 2) := by
    rw [IsRoot.def]
    simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    linear_combination hsqrt
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  refine ⟨hdeg, hlead, ha_eq, hpos, hroot, ?_⟩
  exact ha_eq ▸ hroot.le_lagrangeRootBound hlead hpos.le

/-- Golden-ratio sharpness witness for factor $2$: for $p(X) = X^2 - X - 1$, the half-bound
$\mathrm{lagrangeRootBound} / 2$ equals $1$, while the golden ratio $\varphi = (1 + \sqrt{5})/2$
is a positive root satisfying $1 < \varphi \le 2 = \mathrm{lagrangeRootBound}$. Thus the factor $2$
cannot be replaced by $1$. -/
theorem lagrangeRootBound_golden_ratio_witness :
    let p : ℝ[X] := X ^ 2 - X - 1
    let a : ℕ → ℝ := fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    p.natDegree = 2 ∧ 0 < p.leadingCoeff ∧ lagrangeRootBound p.natDegree a = 2 ∧
      lagrangeRootBound p.natDegree a / 2 < φ ∧ p.IsRoot φ ∧
      φ ≤ lagrangeRootBound p.natDegree a := by
  intro p a φ
  have hc0 : p.coeff 0 = -1 := by simp [p]
  have hc1 : p.coeff 1 = -1 := by simp [p, coeff_X_pow, coeff_one]
  have hc2 : p.coeff 2 = 1 := by simp [p, coeff_X_pow, coeff_one, coeff_X]
  have habove : ∀ k > 2, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_X_pow, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega]
  have hdeg : p.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr habove) (by linarith)
  have hlead : 0 < p.leadingCoeff := by
    rw [← coeff_natDegree, hdeg, hc2]; exact one_pos
  have ha_eq : lagrangeRootBound p.natDegree a = 2 := by
    rw [hdeg]
    refine le_antisymm ?_ ?_
    · rw [lagrangeRootBound_le_iff (by decide)]
      intro i hi
      interval_cases i <;> simp [a, hdeg, hc0, hc1, hc2]
    · rw [le_lagrangeRootBound_iff (by decide)]
      refine ⟨1, by decide, ?_⟩
      simp [a, hdeg, hc1, hc2]
  have hsqrt5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hone_lt_sqrt5 : 1 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hphi_gt : 1 < φ := by dsimp only [φ]; linarith
  have hroot : p.IsRoot φ := by
    rw [IsRoot.def]
    simp only [p, eval_sub, eval_pow, eval_X, eval_one]
    dsimp only [φ]
    linear_combination (1 / 4 : ℝ) * hsqrt5
  refine ⟨hdeg, hlead, ha_eq, ?_, hroot, ?_⟩
  · rw [ha_eq]; linarith
  · exact ha_eq ▸ hroot.le_lagrangeRootBound hlead (by linarith)

/-- Asymptotic sharpness of the factor $2$: for every $c < 2$, there exist $n \ge 1$ and a monic
polynomial $p = X^n - \sum_{i < n} X^i \in \mathbb{R}[X]$ whose positive-root Lagrange bound is
$2$, yet $p$ admits a real root $x \in (c, 2)$. -/
theorem lagrangeRootBound_factor_two_sharp {c : ℝ} (hc : c < 2) :
    ∃ n : ℕ, 1 ≤ n ∧
      let p : ℝ[X] := X ^ n - ∑ i ∈ Finset.range n, X ^ i
      let a : ℕ → ℝ := fun i ↦ if i < n then -p.coeff i else p.coeff i
      p.natDegree = n ∧ lagrangeRootBound n a = 2 ∧
        ∃ x : ℝ, c < x ∧ x < 2 ∧ p.IsRoot x := by
  have hc₀_bounds : 1 < max ((c + 2) / 2) (3 / 2) ∧ max ((c + 2) / 2) (3 / 2) < 2 := by
    refine ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩
  set c₀ : ℝ := max ((c + 2) / 2) (3 / 2)
  have hc_lt : c < c₀ := (by linarith : c < (c + 2) / 2).trans_le (le_max_left _ _)
  have hc₀_gt1 : 1 < c₀ := hc₀_bounds.1
  have hc₀_lt2 : c₀ < 2 := hc₀_bounds.2
  have h2c₀ : 0 < 2 - c₀ := sub_pos.mpr hc₀_lt2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((2 - c₀)⁻¹) hc₀_gt1
  set n : ℕ := max m 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hc₀n : (2 - c₀)⁻¹ < c₀ ^ n :=
    hm.trans_le (pow_le_pow_right₀ hc₀_gt1.le (le_max_left m 1))
  let p : ℝ[X] := X ^ n - ∑ i ∈ Finset.range n, X ^ i
  let a : ℕ → ℝ := fun i ↦ if i < n then -p.coeff i else p.coeff i
  have hsum_coeff : ∀ k : ℕ, (∑ i ∈ Finset.range n, (X ^ i : ℝ[X])).coeff k =
      if k < n then 1 else 0 := fun k ↦ by
    rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hp_coeff_lt : ∀ i < n, p.coeff i = -1 := fun i hi ↦ by
    simp [p, coeff_X_pow, hi, hi.ne]
  have hp_coeff_n : p.coeff n = 1 := by
    simp [p, coeff_X_pow]
  have hp_above : ∀ k > n, p.coeff k = 0 := fun k hk ↦ by
    have hk' : ¬ k < n := by omega
    simp [p, coeff_X_pow, hk', hk.ne']
  have hdeg : p.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hp_above)
      (by rw [hp_coeff_n]; exact one_ne_zero)
  have hbound : lagrangeRootBound n a = 2 := by
    refine le_antisymm ?_ ?_
    · rw [lagrangeRootBound_le_iff hn1]
      intro i hi
      simp [a, hi, hp_coeff_lt i hi, hp_coeff_n]
    · rw [le_lagrangeRootBound_iff hn1]
      refine ⟨0, hn1, ?_⟩
      simp [a, show 0 < n from hn1, hp_coeff_lt 0 hn1, hp_coeff_n]
  have heval_c₀ : p.eval c₀ < 0 := by
    have hgeom : (c₀ - 1) * ∑ i ∈ Finset.range n, c₀ ^ i = c₀ ^ n - 1 := by
      rw [mul_comm]; exact geom_sum_mul c₀ n
    have hmul : (c₀ - 1) * p.eval c₀ = 1 - (2 - c₀) * c₀ ^ n := by
      simp only [p, eval_sub, eval_pow, eval_X, eval_finsetSum]
      linear_combination -hgeom
    have hneg : 1 - (2 - c₀) * c₀ ^ n < 0 := by
      have h1 : 1 < c₀ ^ n * (2 - c₀) := (inv_lt_iff_one_lt_mul₀ h2c₀).mp hc₀n
      linarith
    have hc₀1 : 0 < c₀ - 1 := sub_pos.mpr hc₀_gt1
    nlinarith
  have heval_two : 0 < p.eval 2 := by
    have hgeom : (2 - 1 : ℝ) * ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = (2 : ℝ) ^ n - 1 := by
      rw [mul_comm]; exact geom_sum_mul (2 : ℝ) n
    simp only [p, eval_sub, eval_pow, eval_X, eval_finsetSum]
    linarith
  have hivt : (0 : ℝ) ∈ Set.Ioo (p.eval c₀) (p.eval 2) := ⟨heval_c₀, heval_two⟩
  obtain ⟨x, hxIoo, hxroot⟩ := intermediate_value_Ioo hc₀_lt2.le p.continuous.continuousOn hivt
  exact ⟨n, hn1, hdeg, hbound, x, hc_lt.trans hxIoo.1, hxIoo.2, hxroot⟩

/-- Complex vs. positive-root bound witness on $p(X) = X^2 + 1$: the positive-root Lagrange
bound is $0$ (forcing $p(x) > 0$ for all $x > 0$), whereas the complex Cauchy–Lagrange bound
is $2$ and encloses the imaginary root $i$ with $\|i\| = 1 \le 2$. -/
theorem lagrangeRootBound_X_sq_add_one :
    let p : ℝ[X] := X ^ 2 + 1
    let aPos : ℕ → ℝ := fun i ↦ if i < p.natDegree then -p.coeff i else p.coeff i
    let aAbs : ℕ → ℝ := fun i ↦ ‖p.coeff i‖
    p.natDegree = 2 ∧ lagrangeRootBound p.natDegree aPos = 0 ∧
      lagrangeRootBound p.natDegree aAbs = 2 ∧
      aeval Complex.I p = 0 ∧ ‖Complex.I‖ ≤ lagrangeRootBound p.natDegree aAbs := by
  intro p aPos aAbs
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 0 := by simp [p, coeff_X_pow, coeff_one]
  have hc2 : p.coeff 2 = 1 := by simp [p, coeff_X_pow, coeff_one]
  have habove : ∀ k > 2, p.coeff k = 0 := fun k hk ↦ by
    simp [p, coeff_X_pow, coeff_one, show k ≠ 0 by omega, show k ≠ 2 by omega]
  have hdeg : p.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr habove) (by linarith)
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hc0
  have hpos_eq : lagrangeRootBound p.natDegree aPos = 0 := by
    rw [hdeg]
    refine le_antisymm ?_ (lagrangeRootBound_nonneg _ _)
    rw [lagrangeRootBound_le_iff (by decide)]
    intro i hi
    interval_cases i <;> simp [aPos, hdeg, hc0, hc1, hc2]
  have habs_eq : lagrangeRootBound p.natDegree aAbs = 2 := by
    rw [hdeg]
    refine le_antisymm ?_ ?_
    · rw [lagrangeRootBound_le_iff (by decide)]
      intro i hi
      interval_cases i <;> simp [aAbs, hc0, hc1, hc2]
    · rw [le_lagrangeRootBound_iff (by decide)]
      refine ⟨0, by decide, ?_⟩
      simp [aAbs, hc0, hc2]
  have hroot : aeval Complex.I p = 0 := by
    simp [p, Complex.I_sq]
  exact ⟨hdeg, hpos_eq, habs_eq, hroot, norm_le_lagrangeRootBound_of_aeval_eq_zero hp0 hroot⟩

/-- Counterexample showing $0 < a_n$ cannot be omitted from
`Polynomial.le_lagrangeRootBound_of_le_sum` (even under $0 \le a_n$ at $a_n = 0$, or at
$a_n < 0$). -/
theorem not_le_lagrangeRootBound_without_pos_leading :
    (let a : ℕ → ℝ := fun _ ↦ 0
     1 ≤ (1 : ℕ) ∧ (∀ i < 1, 0 ≤ a i) ∧ (0 : ℝ) ≤ 1 ∧
       a 1 * (1 : ℝ) ^ 1 ≤ ∑ i ∈ Finset.range 1, a i * (1 : ℝ) ^ i ∧
       lagrangeRootBound 1 a < 1) ∧
    (let a : ℕ → ℝ := fun i ↦ if i = 0 then 1 else -1
     1 ≤ (1 : ℕ) ∧ (∀ i < 1, 0 ≤ a i) ∧ (0 : ℝ) ≤ 2 ∧
       a 1 * (2 : ℝ) ^ 1 ≤ ∑ i ∈ Finset.range 1, a i * (2 : ℝ) ^ i ∧
       lagrangeRootBound 1 a < 2) := by
  constructor
  · refine ⟨le_rfl, fun _ _ ↦ le_rfl, zero_le_one, by simp, ?_⟩
    simp
  · refine ⟨le_rfl, fun i hi ↦ by interval_cases i; norm_num, by norm_num, ?_, ?_⟩
    · norm_num
    · simp

/-- Counterexample showing $0 \le x$ cannot be omitted from `|x| ≤ lagrangeRootBound n a` when
lower coefficients are negative. -/
theorem not_abs_le_lagrangeRootBound_without_nonneg_x :
    let a : ℕ → ℝ := fun i ↦ if i = 1 then -4 else if i = 2 then 1 else 0
    1 ≤ (2 : ℕ) ∧ 0 < a 2 ∧
      a 2 * (-3 : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range 2, a i * (-3 : ℝ) ^ i ∧
      lagrangeRootBound 2 a < |(-3 : ℝ)| := by
  intro a
  refine ⟨by decide, by norm_num [a], ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [a]
  · have hb0 : lagrangeRootBound 2 a ≤ 0 := by
      rw [lagrangeRootBound_le_iff (by decide)]
      intro i hi
      interval_cases i <;> norm_num [a]
    linarith [show (0 : ℝ) < |(-3 : ℝ)| by norm_num]

/-- Counterexample showing that applying `Polynomial.lagrangeRootBound` directly to signed
coefficients `p.coeff` without negating or taking norms fails for `p = X - C 2` at root `2`. -/
theorem not_isRoot_le_lagrangeRootBound_raw_coeff :
    let p : ℝ[X] := X - C 2
    0 < p.leadingCoeff ∧ (0 : ℝ) ≤ 2 ∧ p.IsRoot 2 ∧
      lagrangeRootBound p.natDegree p.coeff < 2 := by
  intro p
  have hdeg : p.natDegree = 1 := natDegree_X_sub_C 2
  have hlead : 0 < p.leadingCoeff := by
    rw [(monic_X_sub_C (2 : ℝ)).leadingCoeff]; exact one_pos
  have hc0 : p.coeff 0 = -2 := by simp [p]
  have hc1 : p.coeff 1 = 1 := by simp [p]
  refine ⟨hlead, by norm_num, by simp [p], ?_⟩
  rw [hdeg, lagrangeRootBound_one, hc0, hc1]
  norm_num

end Witnesses

end Polynomial
