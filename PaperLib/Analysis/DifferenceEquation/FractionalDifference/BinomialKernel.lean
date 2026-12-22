module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.PSeries

/-!
# Generalized Binomial Memory Kernel and Fractional Difference Convolutions

This module develops the generalized binomial memory kernel for Grünwald–Letnikov and
fractional difference operators on $\mathbb{N}$ and $\mathbb{Z}$:
$$k^\alpha(n) := (-1)^n \binom{-\alpha}{n} = \binom{n + \alpha - 1}{n}
  = \frac{\Gamma(n + \alpha)}{\Gamma(\alpha)\,\Gamma(n + 1)} \qquad (n \in \mathbb{N}),$$
extended causally by $0$ on negative integers via `PaperLib.FractionalDifference.binomKernel`.

We establish the three-way algebraic, rising-factorial product, and Euler Gamma equivalences;
positivity, monotonicity, and parameter comparison on $(0, 1]$; the Chu–Vandermonde additive
convolution semigroup law `(binomSeq α ⋆ᵣ₊ binomSeq β) = binomSeq (α + β)` (together with its
causal `ℤ` extension, finite-sum form, partial-sum identity, and complementary/inverse
identities); harmonic decay to $0$ for $\beta \in (0, 1)$; $\ell^1$ summability and
closed-unit-disk Abel–binomial series evaluation for negative-order kernels $-\gamma$
($0 \le \gamma \le 1$); the unit-disk teardrop real-part inequality for
$1 + \mu w (1 - w)^{-\alpha}$ via the maximum modulus principle on punctured disks; and concrete
benchmark and non-summability sharpness witnesses.

## Main declarations

* **Generalized binomial memory kernel**: `binomSeq`, `binomSeq_def`, `binomKernel`,
  `binomKernel_def`, `binomKernel_ofNat`, `binomKernel_of_neg`, `binomKernel_of_nonneg`,
  `binomKernel_zero`, `binomKernel_one_right`.
* **Equivalences, recurrence, Gamma representation, and order properties**:
  `binomSeq_eq_choose_add_sub_one`, `binomSeq_eq_multichoose`, `binomSeq_zero`,
  `binomSeq_one_right`, `binomSeq_succ`, `binomSeq_eq_prod`, `binomSeq_one_left`,
  `binomSeq_zero_succ`, `binomSeq_zero_left`, `binomSeq_eq_gamma_div`,
  `binomSeq_eq_gamma_div_factorial`, `binomKernel_eq_gamma_div`, `binomSeq_pos`,
  `binomSeq_nonneg`, `binomSeq_le_one`, `binomSeq_antitone`, `binomSeq_strictAnti`,
  `binomSeq_mono_left_of_nonneg`, `binomSeq_mono_left`, `binomSeq_lt_left_of_nonneg`,
  `binomSeq_lt_left`.
* **Chu–Vandermonde convolution semigroup and partial sums**:
  `binomSeq_addRingConvolution`, `addConvolutionExists_binomKernel`,
  `binomKernel_addRingConvolution`, `sum_range_binomSeq_mul_binomSeq`, `sum_range_binomSeq`,
  `sum_range_binomSeq_mul_binomSeq_one_sub`, `sum_range_binomSeq_mul_binomSeq_neg`.
* **Asymptotic decay, $\ell^1$ summability, and binomial series on open/closed unit disks**:
  `tendsto_binomSeq_zero`, `tendsto_binomSeq_zero_of_nonneg`,
  `binomSeq_neg_succ_nonpos_of_nonneg`, `binomSeq_neg_succ_nonpos`, `binomSeq_neg_succ_neg`,
  `sum_range_abs_binomSeq_neg`, `summable_abs_binomSeq_neg`, `summable_binomSeq_neg`,
  `summable_abs_binomKernel_neg`, `tsum_binomSeq_neg_eq_zero`, `tsum_abs_binomSeq_neg_eq_two`,
  `hasSum_binomSeq_mul_pow`, `hasSum_binomSeq_neg_mul_pow_closedBall`.
* **Unit-disk teardrop real-part inequalities**:
  `re_one_add_two_rpow_mul_cpow_neg_nonneg`, `re_one_add_mul_cpow_neg_ge`,
  `re_one_add_mul_cpow_neg_nonneg`, `re_one_add_mul_cpow_neg_pos`,
  `re_one_add_mul_tsum_binomSeq_neg_inv_ge`.
* **Concrete benchmark and sharpness witnesses**:
  `binomSeq_one_half_one`, `binomSeq_one_half_two`, `binomSeq_neg_one_half_two`,
  `div_succ_le_binomSeq_succ`, `not_summable_binomSeq_of_pos`, `not_summable_binomSeq_one_half`,
  `re_one_add_mul_cpow_neg_at_neg_one`.

## References

* Prashant M. Gade, Sachin Bhalekar, Janardhan Chevala, *Analysis of the maps with variable
  fractional order*, arXiv:2502.07290 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped DiscreteConvolution Nat Topology

namespace PaperLib.FractionalDifference

/-! ### Generalized binomial memory kernel on `ℕ` and `ℤ` -/

/-- The generalized binomial memory sequence $k^\alpha(n) := (-1)^n \binom{-\alpha}{n}$ on
$\mathbb{N}$ for real order $\alpha \in \mathbb{R}$. -/
noncomputable def binomSeq (α : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * Ring.choose (-α) n

/-- Definitional expansion of `PaperLib.FractionalDifference.binomSeq`. -/
theorem binomSeq_def (α : ℝ) (n : ℕ) : binomSeq α n = (-1) ^ n * Ring.choose (-α) n := (rfl)

/-- The causal generalized binomial memory kernel on $\mathbb{Z}$, vanishing on negative integers
and coinciding with `PaperLib.FractionalDifference.binomSeq` on nonnegative integers. -/
noncomputable def binomKernel (α : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0 else binomSeq α n.toNat

/-- Definitional expansion of `PaperLib.FractionalDifference.binomKernel`. -/
theorem binomKernel_def (α : ℝ) (n : ℤ) :
    binomKernel α n = if n < 0 then 0 else binomSeq α n.toNat := (rfl)

/-- On nonnegative integer casts `(n : ℤ)`, `binomKernel` agrees with `binomSeq`. -/
@[simp]
theorem binomKernel_ofNat (α : ℝ) (n : ℕ) : binomKernel α (n : ℤ) = binomSeq α n := by
  simp [binomKernel_def]

/-- Causality of `binomKernel`: `binomKernel α n = 0` for all $n < 0$. -/
@[simp]
theorem binomKernel_of_neg {α : ℝ} {n : ℤ} (hn : n < 0) : binomKernel α n = 0 := by
  simp [binomKernel_def, hn]

/-- For $n \ge 0$ in $\mathbb{Z}$, `binomKernel α n` equals `binomSeq α n.toNat`. -/
theorem binomKernel_of_nonneg {α : ℝ} {n : ℤ} (hn : 0 ≤ n) :
    binomKernel α n = binomSeq α n.toNat := by
  rw [binomKernel_def, ite_eq_right (not_lt.mpr hn)]

/-! ### Three-way formula equivalence, recurrence, and order properties -/

/-- Upper-negation equivalence: $(-1)^n \binom{-\alpha}{n} = \binom{n + \alpha - 1}{n}$ for all
$\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem binomSeq_eq_choose_add_sub_one (α : ℝ) (n : ℕ) :
    binomSeq α n = Ring.choose (n + α - 1) n := by
  rw [binomSeq_def, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]
  congr 1; ring

/-- Equivalence with `Ring.multichoose`: `binomSeq α n = Ring.multichoose α n`. -/
theorem binomSeq_eq_multichoose (α : ℝ) (n : ℕ) : binomSeq α n = Ring.multichoose α n := by
  rw [binomSeq_eq_choose_add_sub_one, Ring.multichoose_eq]; congr 1; ring

/-- Value of `binomSeq` at index $0$: $k^\alpha(0) = 1$. -/
@[simp]
theorem binomSeq_zero (α : ℝ) : binomSeq α 0 = 1 := by simp [binomSeq_def]

/-- Value of `binomSeq` at index $1$: $k^\alpha(1) = \alpha$. -/
@[simp]
theorem binomSeq_one_right (α : ℝ) : binomSeq α 1 = α := by simp [binomSeq_def]

/-- Value of `binomKernel` at $0$: `binomKernel α 0 = 1`. -/
@[simp]
theorem binomKernel_zero (α : ℝ) : binomKernel α 0 = 1 := by simp [binomKernel_def]

/-- Value of `binomKernel` at $1$: `binomKernel α 1 = α`. -/
@[simp]
theorem binomKernel_one_right (α : ℝ) : binomKernel α 1 = α := by simp [binomKernel_def]

/-- Multiplicative step recurrence for `binomSeq`:
$k^\alpha(n + 1) = \frac{n + \alpha}{n + 1} k^\alpha(n)$ for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem binomSeq_succ (α : ℝ) (n : ℕ) :
    binomSeq α (n + 1) = ((n : ℝ) + α) / ((n : ℝ) + 1) * binomSeq α n := by
  have hfac_succ : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpoch : ((n + 1)! : ℝ) * Ring.choose (-α) (n + 1) =
      (n ! : ℝ) * Ring.choose (-α) n * (-α - n) := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-α) (n + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-α) n
    rw [nsmul_eq_mul] at h1 h2
    rw [← h1, descPochhammer_succ_right, Polynomial.smeval_mul, h2, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp
  have hchoose : Ring.choose (-α) (n + 1) = ((-α - n) / ((n : ℝ) + 1)) * Ring.choose (-α) n := by
    apply mul_left_cancel₀ hfac_succ
    rw [hpoch, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hn1]
  rw [binomSeq_def, binomSeq_def, pow_succ, hchoose]; ring

/-- Rising-factorial product formula for `binomSeq`:
$k^\alpha(n) = \prod_{j=0}^{n-1} \frac{j + \alpha}{j + 1}$. -/
theorem binomSeq_eq_prod (α : ℝ) (n : ℕ) :
    binomSeq α n = ∏ k ∈ Finset.range n, (((k : ℝ) + α) / ((k : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomSeq_succ, ih, Finset.prod_range_succ, mul_comm]

/-- For order $\alpha = 1$, the binomial memory sequence is identically $1$. -/
@[simp]
theorem binomSeq_one_left (n : ℕ) : binomSeq 1 n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomSeq_succ, ih, mul_one, div_self (by positivity)]

/-- For order $\alpha = 0$ and $n \ge 0$, `binomSeq 0 (n + 1) = 0`. -/
@[simp]
theorem binomSeq_zero_succ (n : ℕ) : binomSeq 0 (n + 1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomSeq_succ, ih, mul_zero]

/-- For order $\alpha = 0$, $k^0(n)$ is the Kronecker delta at $n = 0$. -/
theorem binomSeq_zero_left (n : ℕ) : binomSeq 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp

/-- Euler Gamma representation of `binomSeq` for $\alpha > 0$:
$k^\alpha(n) = \frac{\Gamma(n + \alpha)}{\Gamma(\alpha)\,\Gamma(n + 1)}$. -/
theorem binomSeq_eq_gamma_div {α : ℝ} (hα : 0 < α) (n : ℕ) :
    binomSeq α n = Real.Gamma ((n : ℝ) + α) / (Real.Gamma α * Real.Gamma ((n : ℝ) + 1)) := by
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  induction n with
  | zero => simp [Real.Gamma_one, hΓα]
  | succ n ih =>
    have hnα : (n : ℝ) + α ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hΓn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [binomSeq_succ, ih, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 1 + α = ((n : ℝ) + α) + 1 by ring,
      Real.Gamma_add_one hnα, Real.Gamma_add_one hn1]
    field_simp [hΓα, hΓn1, hn1]

/-- Euler Gamma-and-factorial representation of `binomSeq` for $\alpha > 0$:
$k^\alpha(n) = \frac{\Gamma(n + \alpha)}{\Gamma(\alpha)\,n!}$. -/
theorem binomSeq_eq_gamma_div_factorial {α : ℝ} (hα : 0 < α) (n : ℕ) :
    binomSeq α n = Real.Gamma ((n : ℝ) + α) / (Real.Gamma α * (n ! : ℝ)) := by
  rw [binomSeq_eq_gamma_div hα, Real.Gamma_nat_eq_factorial]

/-- Euler Gamma representation of `binomKernel` on nonnegative integers $n \ge 0$ for $\alpha > 0$:
`binomKernel α n = Γ(n + α) / (Γ(α) * Γ(n + 1))`. -/
theorem binomKernel_eq_gamma_div {α : ℝ} (hα : 0 < α) {n : ℤ} (hn : 0 ≤ n) :
    binomKernel α n = Real.Gamma ((n : ℝ) + α) / (Real.Gamma α * Real.Gamma ((n : ℝ) + 1)) := by
  lift n to ℕ using hn
  simpa using binomSeq_eq_gamma_div hα n

/-- Strict positivity of `binomSeq α n` for all $\alpha > 0$ and $n \in \mathbb{N}$. -/
theorem binomSeq_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < binomSeq α n := by
  rw [binomSeq_eq_prod]
  exact Finset.prod_pos fun k _ ↦ div_pos (by positivity) (by positivity)

/-- Nonnegativity of `binomSeq α n` for all $\alpha \ge 0$ and $n \in \mathbb{N}$. -/
theorem binomSeq_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ binomSeq α n := by
  rw [binomSeq_eq_prod]
  exact Finset.prod_nonneg fun k _ ↦ div_nonneg (by positivity) (by positivity)

/-- Antitonicity of `n ↦ binomSeq α n` when $0 \le \alpha \le 1$. -/
theorem binomSeq_antitone {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Antitone (binomSeq α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [binomSeq_succ]
  have hdiv : ((n : ℝ) + α) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_right hdiv (binomSeq_nonneg hα₀ n)

/-- Uniform upper bound $k^\alpha(n) \le 1$ for $0 \le \alpha \le 1$ and all $n \in \mathbb{N}$. -/
theorem binomSeq_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (n : ℕ) :
    binomSeq α n ≤ 1 := by
  simpa only [binomSeq_zero] using binomSeq_antitone hα₀ hα₁ (Nat.zero_le n)

/-- Strict decreasing property of `n ↦ binomSeq α n` when $0 < \alpha < 1$. -/
theorem binomSeq_strictAnti {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictAnti (binomSeq α) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [binomSeq_succ]
  have hdiv : ((n : ℝ) + α) / ((n : ℝ) + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  simpa using mul_lt_mul_of_pos_right hdiv (binomSeq_pos hα₀ n)

/-- Parameter monotonicity of `binomSeq` on $[0, \infty)$: if $0 \le \alpha_1 \le \alpha_2$, then
$k^{\alpha_1}(n) \le k^{\alpha_2}(n)$ for every $n \in \mathbb{N}$. -/
theorem binomSeq_mono_left_of_nonneg {α₁ α₂ : ℝ} (h₀ : 0 ≤ α₁) (h₁₂ : α₁ ≤ α₂) (n : ℕ) :
    binomSeq α₁ n ≤ binomSeq α₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binomSeq_succ, binomSeq_succ]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) ih
      (binomSeq_nonneg h₀ n) (div_nonneg (by linarith) (by positivity))

/-- Parameter monotonicity of `binomSeq` on $(0, \infty)$: if $0 < \alpha_1 \le \alpha_2$, then
$k^{\alpha_1}(n) \le k^{\alpha_2}(n)$ for every $n \in \mathbb{N}$. -/
theorem binomSeq_mono_left {α₁ α₂ : ℝ} (h₀ : 0 < α₁) (h₁₂ : α₁ ≤ α₂) (n : ℕ) :
    binomSeq α₁ n ≤ binomSeq α₂ n :=
  binomSeq_mono_left_of_nonneg h₀.le h₁₂ n

/-- Strict parameter monotonicity of `binomSeq` for $n \ge 1$ and $0 \le \alpha_1 < \alpha_2$:
$k^{\alpha_1}(n) < k^{\alpha_2}(n)$. -/
theorem binomSeq_lt_left_of_nonneg {α₁ α₂ : ℝ} (h₀ : 0 ≤ α₁) (h₁₂ : α₁ < α₂)
    {n : ℕ} (hn : 1 ≤ n) :
    binomSeq α₁ n < binomSeq α₂ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hα₂ : 0 < α₂ := lt_of_le_of_lt h₀ h₁₂
  rw [binomSeq_succ, binomSeq_succ]
  have hle := binomSeq_mono_left_of_nonneg h₀ h₁₂.le m
  have hdiv_lt : ((m : ℝ) + α₁) / ((m : ℝ) + 1) < ((m : ℝ) + α₂) / ((m : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) (by positivity)))
    (mul_lt_mul_of_pos_right hdiv_lt (binomSeq_pos hα₂ m))

/-- Strict parameter monotonicity of `binomSeq` for $n \ge 1$ and $0 < \alpha_1 < \alpha_2$:
$k^{\alpha_1}(n) < k^{\alpha_2}(n)$. -/
theorem binomSeq_lt_left {α₁ α₂ : ℝ} (h₀ : 0 < α₁) (h₁₂ : α₁ < α₂) {n : ℕ} (hn : 1 ≤ n) :
    binomSeq α₁ n < binomSeq α₂ n :=
  binomSeq_lt_left_of_nonneg h₀.le h₁₂ hn

/-! ### Chu–Vandermonde convolution semigroup and partial-sum identities -/

/-- **Chu–Vandermonde convolution identity** on $\mathbb{N}$: the additive discrete convolution of
`binomSeq α` and `binomSeq β` equals `binomSeq (α + β)` for all $\alpha, \beta \in \mathbb{R}$. -/
theorem binomSeq_addRingConvolution (α β : ℝ) :
    (binomSeq α ⋆ᵣ₊ binomSeq β) = binomSeq (α + β) := by
  ext n
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal, binomSeq_def, neg_add_rev,
    add_comm (-β) (-α), Ring.add_choose_eq n (Commute.all (-α) (-β)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [binomSeq_def, binomSeq_def, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

private def natAntidiagonalFiber (n : ℕ) : Finset (DiscreteConvolution.addFiber (n : ℤ)) :=
  (Finset.antidiagonal n).attach.map
    ⟨fun ij ↦ ⟨((ij.val.1 : ℤ), (ij.val.2 : ℤ)), by
        rw [DiscreteConvolution.mem_addFiber]; dsimp only
        exact_mod_cast Finset.mem_antidiagonal.mp ij.property⟩,
      fun a b h ↦ by
        apply Subtype.ext
        have h' := congr_arg Subtype.val h
        simp only [Prod.mk.injEq, Nat.cast_inj] at h'
        exact Prod.ext h'.1 h'.2⟩

private lemma binomKernel_mul_eq_zero_of_notMem_fiber (α β : ℝ) (n : ℕ)
    {ab : DiscreteConvolution.addFiber (n : ℤ)} (hab : ab ∉ natAntidiagonalFiber n) :
    binomKernel α ab.val.1 * binomKernel β ab.val.2 = 0 := by
  by_contra hne
  apply hab
  have h1 : 0 ≤ ab.val.1 := by
    by_contra hlt; push Not at hlt; exact hne (by simp [binomKernel_of_neg hlt])
  have h2 : 0 ≤ ab.val.2 := by
    by_contra hlt; push Not at hlt; exact hne (by simp [binomKernel_of_neg hlt])
  have hadd : ab.val.1 + ab.val.2 = (n : ℤ) := DiscreteConvolution.mem_addFiber.mp ab.property
  have hmem : (ab.val.1.toNat, ab.val.2.toNat) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal]; omega
  simp only [natAntidiagonalFiber, Finset.mem_map, Finset.mem_attach, true_and]
  exact ⟨⟨(ab.val.1.toNat, ab.val.2.toNat), hmem⟩,
    Subtype.ext (Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2))⟩

private lemma binomKernel_mul_eq_zero_of_neg (α β : ℝ) {n : ℤ} (hn : n < 0)
    (ab : DiscreteConvolution.addFiber n) :
    binomKernel α ab.val.1 * binomKernel β ab.val.2 = 0 := by
  have hadd : ab.val.1 + ab.val.2 = n := DiscreteConvolution.mem_addFiber.mp ab.property
  have hlt : ab.val.1 < 0 ∨ ab.val.2 < 0 := by omega
  rcases hlt with h1 | h2 <;> simp [binomKernel_of_neg, *]

/-- Every pair of causal binomial kernels `binomKernel α` and `binomKernel β` is summable along
each additive fiber `DiscreteConvolution.addFiber n` in $\mathbb{Z}$, since the product has finite
support on `addFiber n`. -/
theorem addConvolutionExists_binomKernel (α β : ℝ) :
    DiscreteConvolution.AddConvolutionExists (.mul ℕ ℝ) (binomKernel α) (binomKernel β) := by
  intro n
  by_cases hn : n < 0
  · refine summable_of_ne_finset_zero (s := ∅) fun ab _ ↦ ?_
    simpa using binomKernel_mul_eq_zero_of_neg α β hn ab
  · push Not at hn; lift n to ℕ using hn
    refine summable_of_ne_finset_zero (s := natAntidiagonalFiber n) fun ab hab ↦ ?_
    simpa using binomKernel_mul_eq_zero_of_notMem_fiber α β n hab

/-- **Causal Chu–Vandermonde convolution identity** on $\mathbb{Z}$:
`(binomKernel α ⋆ᵣ₊ binomKernel β) = binomKernel (α + β)` for all $\alpha, \beta \in \mathbb{R}$. -/
theorem binomKernel_addRingConvolution (α β : ℝ) :
    (binomKernel α ⋆ᵣ₊ binomKernel β) = binomKernel (α + β) := by
  ext n
  rw [DiscreteConvolution.addRingConvolution_apply]
  by_cases hn : n < 0
  · rw [binomKernel_of_neg hn,
      tsum_eq_sum (s := ∅) (fun ab _ ↦ binomKernel_mul_eq_zero_of_neg α β hn ab)]
    simp
  · push Not at hn; lift n to ℕ using hn
    rw [binomKernel_ofNat, ← binomSeq_addRingConvolution α β,
      DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
      tsum_eq_sum (s := natAntidiagonalFiber n)
        (fun ab hab ↦ binomKernel_mul_eq_zero_of_notMem_fiber α β n hab)]
    simp only [natAntidiagonalFiber, Finset.sum_map]
    refine (Finset.sum_congr rfl fun ij _ ↦ ?_).trans
      (Finset.sum_attach (Finset.antidiagonal n) fun ij ↦ binomSeq α ij.1 * binomSeq β ij.2)
    change binomKernel α ij.val.1 * binomKernel β ij.val.2 =
      binomSeq α ij.val.1 * binomSeq β ij.val.2
    rw [binomKernel_ofNat, binomKernel_ofNat]

/-- Finite-range Chu–Vandermonde convolution identity:
$\sum_{s=0}^n k^\alpha(n - s)\,k^\beta(s) = k^{\alpha + \beta}(n)$. -/
theorem sum_range_binomSeq_mul_binomSeq (α β : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), binomSeq α (n - s) * binomSeq β s = binomSeq (α + β) n := by
  have h := congr_fun (binomSeq_addRingConvolution β α) n
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ binomSeq β i * binomSeq α j) n,
    add_comm β α] at h
  simpa only [mul_comm (binomSeq β _)] using h

/-- Partial-sum identity for `binomSeq`:
$\sum_{k=0}^n k^\alpha(k) = k^{\alpha + 1}(n)$ for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem sum_range_binomSeq (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomSeq α k = binomSeq (α + 1) n := by
  simpa [add_comm 1 α] using sum_range_binomSeq_mul_binomSeq 1 α n

/-- Complementary fractional-order convolution identity:
$\sum_{s=0}^n k^\alpha(n - s)\,k^{1 - \alpha}(s) = 1$ for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem sum_range_binomSeq_mul_binomSeq_one_sub (α : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), binomSeq α (n - s) * binomSeq (1 - α) s = 1 := by
  rw [sum_range_binomSeq_mul_binomSeq, add_sub_cancel, binomSeq_one_left]

/-- Inverse-order Kronecker delta convolution identity:
$\sum_{s=0}^n k^\alpha(n - s)\,k^{-\alpha}(s) = \delta_{n, 0}$ for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem sum_range_binomSeq_mul_binomSeq_neg (α : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), binomSeq α (n - s) * binomSeq (-α) s =
      if n = 0 then 1 else 0 := by
  rw [sum_range_binomSeq_mul_binomSeq, add_neg_cancel, binomSeq_zero_left]

/-! ### Asymptotic decay, $\ell^1$ summability, and closed-disk binomial series -/

/-- For $0 < \beta < 1$, the binomial memory sequence $k^\beta(n)$ converges to $0$ as
$n \to \infty$. -/
theorem tendsto_binomSeq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    Tendsto (binomSeq β) atTop (𝓝 0) := by
  set γ : ℝ := 1 - β
  have hγ₀ : 0 < γ := sub_pos.mpr hβ₁
  have hbound : ∀ n : ℕ, binomSeq β n ≤
      Real.exp (-γ * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [binomSeq_succ, Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm (Real.exp _)]
      refine mul_le_mul ?_ ih (binomSeq_nonneg hβ₀.le n) (Real.exp_nonneg _)
      have hrew : ((n : ℝ) + β) / ((n : ℝ) + 1) = -γ * (1 / ((n : ℝ) + 1)) + 1 := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [γ]; field_simp [hn1]; ring
      exact hrew ▸ Real.add_one_le_exp _
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-γ * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ₀)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (binomSeq_nonneg hβ₀.le) hbound

/-- For $0 \le \beta < 1$, `binomSeq β n` converges to $0$ as $n \to \infty$. -/
theorem tendsto_binomSeq_zero_of_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (binomSeq β) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hpos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [binomSeq_zero_left, ite_eq_right (by omega)]
  · exact tendsto_binomSeq_zero hpos hβ₁

/-- For $0 \le \gamma \le 1$ and every $n \in \mathbb{N}$, the negative-order binomial coefficient
satisfies `binomSeq (-γ) (n + 1) ≤ 0`. -/
theorem binomSeq_neg_succ_nonpos_of_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (n : ℕ) :
    binomSeq (-γ) (n + 1) ≤ 0 := by
  induction n with
  | zero => simpa using neg_nonpos.mpr hγ₀
  | succ n ih =>
    rw [binomSeq_succ]
    have hnum : 0 ≤ ((n + 1 : ℕ) : ℝ) + -γ := by push_cast; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hnum (by positivity)) ih

/-- Sign of negative-order binomial coefficients: for $0 < \gamma \le 1$ and all $n \in \mathbb{N}$,
`binomSeq (-γ) (n + 1) ≤ 0`. -/
theorem binomSeq_neg_succ_nonpos {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (n : ℕ) :
    binomSeq (-γ) (n + 1) ≤ 0 :=
  binomSeq_neg_succ_nonpos_of_nonneg hγ₀.le hγ₁ n

/-- Strict negativity of negative-order binomial coefficients when $0 < \gamma < 1$:
`binomSeq (-γ) (n + 1) < 0` for all $n \in \mathbb{N}$. -/
theorem binomSeq_neg_succ_neg {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (n : ℕ) :
    binomSeq (-γ) (n + 1) < 0 := by
  induction n with
  | zero => simpa using neg_lt_zero.mpr hγ₀
  | succ n ih =>
    rw [binomSeq_succ]
    have hnum : 0 < ((n + 1 : ℕ) : ℝ) + -γ := by push_cast; linarith
    exact mul_neg_of_pos_of_neg (div_pos hnum (by positivity)) ih

/-- Exact closed form for the partial sums of $|k^{-\gamma}(k)|$ when $0 \le \gamma \le 1$:
$\sum_{k=0}^n |k^{-\gamma}(k)| = 2 - k^{1 - \gamma}(n)$. -/
theorem sum_range_abs_binomSeq_neg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), |binomSeq (-γ) k| = 2 - binomSeq (1 - γ) n := by
  have hpart : (∑ k ∈ Finset.range n, binomSeq (-γ) (k + 1)) + 1 = binomSeq (1 - γ) n := by
    have h := sum_range_binomSeq (-γ) n
    rwa [Finset.sum_range_succ' (binomSeq (-γ)) n, binomSeq_zero,
      show -γ + 1 = 1 - γ by ring] at h
  rw [Finset.sum_range_succ' (fun k ↦ |binomSeq (-γ) k|) n, binomSeq_zero, abs_one]
  have habs : ∑ k ∈ Finset.range n, |binomSeq (-γ) (k + 1)| =
      -(∑ k ∈ Finset.range n, binomSeq (-γ) (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      abs_of_nonpos (binomSeq_neg_succ_nonpos_of_nonneg hγ₀ hγ₁ k)
  linarith

/-- Absolute $\ell^1(\mathbb{N})$ summability of the negative-order binomial kernel
$n \mapsto |k^{-\gamma}(n)|$ for $0 \le \gamma \le 1$. -/
theorem summable_abs_binomSeq_neg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Summable (fun n : ℕ ↦ |binomSeq (-γ) n|) := by
  refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := 2) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ n =>
    rw [sum_range_abs_binomSeq_neg hγ₀ hγ₁ n]
    linarith [binomSeq_nonneg (sub_nonneg.mpr hγ₁) n]

/-- Summability of `binomSeq (-γ)` on $\mathbb{N}$ for $0 \le \gamma \le 1$. -/
theorem summable_binomSeq_neg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Summable (binomSeq (-γ)) :=
  (summable_abs_binomSeq_neg hγ₀ hγ₁).of_abs

/-- Absolute $\ell^1(\mathbb{Z})$ summability of the causal negative-order kernel
`n ↦ |binomKernel (-γ) n|` for $0 \le \gamma \le 1$. -/
theorem summable_abs_binomKernel_neg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Summable (fun n : ℤ ↦ |binomKernel (-γ) n|) := by
  refine Nat.cast_injective.summable_iff ?_ |>.mp ?_
  · intro z hz
    have hlt : z < 0 := by
      by_contra hge; push Not at hge; lift z to ℕ using hge; exact hz ⟨z, rfl⟩
    simp [binomKernel_of_neg hlt]
  · simpa [Function.comp_def] using summable_abs_binomSeq_neg hγ₀ hγ₁

/-- Zero-sum conservation law for negative-order fractional difference weights:
$\sum_{n=0}^\infty k^{-\gamma}(n) = 0$ for all $0 < \gamma \le 1$. -/
theorem tsum_binomSeq_neg_eq_zero {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∑' n : ℕ, binomSeq (-γ) n) = 0 := by
  have hsum_succ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), binomSeq (-γ) k)
      atTop (𝓝 (∑' n : ℕ, binomSeq (-γ) n)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (summable_binomSeq_neg hγ₀.le hγ₁).hasSum.tendsto_sum_nat
  have hzero : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), binomSeq (-γ) k) atTop (𝓝 0) := by
    have hcongr : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), binomSeq (-γ) k) =
        binomSeq (1 - γ) := funext fun n ↦ by rw [sum_range_binomSeq, show -γ + 1 = 1 - γ by ring]
    rw [hcongr]
    exact tendsto_binomSeq_zero_of_nonneg (sub_nonneg.mpr hγ₁) (by linarith)
  exact tendsto_nhds_unique hsum_succ hzero

/-- Exact $\ell^1$ norm of negative-order fractional difference weights:
$\sum_{n=0}^\infty |k^{-\gamma}(n)| = 2$ for all $0 < \gamma \le 1$. -/
theorem tsum_abs_binomSeq_neg_eq_two {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∑' n : ℕ, |binomSeq (-γ) n|) = 2 := by
  have hsum_succ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), |binomSeq (-γ) k|)
      atTop (𝓝 (∑' n : ℕ, |binomSeq (-γ) n|)) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (summable_abs_binomSeq_neg hγ₀.le hγ₁).hasSum.tendsto_sum_nat
  have htwo : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), |binomSeq (-γ) k|) atTop (𝓝 2) := by
    rw [funext (sum_range_abs_binomSeq_neg hγ₀.le hγ₁)]
    simpa using tendsto_const_nhds.sub
      (tendsto_binomSeq_zero_of_nonneg (sub_nonneg.mpr hγ₁) (by linarith))
  exact tendsto_nhds_unique hsum_succ htwo

/-- Open-unit-disk general binomial series: for any $\alpha \in \mathbb{R}$ and $w \in \mathbb{C}$
with $\|w\| < 1$,
$$\sum_{n=0}^\infty k^\alpha(n)\,w^n = (1 - w)^{-\alpha}.$$ -/
theorem hasSum_binomSeq_mul_pow {α : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (binomSeq α n : ℂ) * w ^ n) ((1 - w) ^ (-(α : ℂ))) := by
  have hfp : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 + z) ^ (-(α : ℂ)))
      (binomialSeries ℂ (-(α : ℂ))) 0 1 :=
    Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
  have hmem : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have hhas := hfp.hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hhas
  refine hhas.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, binomSeq_def,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_choose, Complex.ofReal_neg, neg_pow]
  ring

/-- Closed-unit-disk binomial series for negative-order kernels: for $0 \le \gamma \le 1$ and every
$w \in \mathbb{C}$ with $\|w\| \le 1$,
$$\sum_{n=0}^\infty k^{-\gamma}(n)\,w^n = (1 - w)^\gamma.$$ -/
theorem hasSum_binomSeq_neg_mul_pow_closedBall {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (binomSeq (-γ) n : ℂ) * w ^ n) ((1 - w) ^ (γ : ℂ)) := by
  have hbound : ∀ (n : ℕ) {z : ℂ}, ‖z‖ ≤ 1 →
      ‖(binomSeq (-γ) n : ℂ) * z ^ n‖ ≤ |binomSeq (-γ) n| := by
    intro n z hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc
      |binomSeq (-γ) n| * ‖z‖ ^ n ≤ |binomSeq (-γ) n| * 1 ^ n := by gcongr
      _ = |binomSeq (-γ) n| := by simp
  have hsummable : Summable (fun n : ℕ ↦ (binomSeq (-γ) n : ℂ) * w ^ n) :=
    Summable.of_norm_bounded (summable_abs_binomSeq_neg hγ₀ hγ₁) fun n ↦ hbound n hw
  rw [hsummable.hasSum_iff]
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · rw [Complex.ofReal_zero, Complex.cpow_zero, neg_zero, tsum_eq_single 0]
    · simp
    · intro n hn; simp [binomSeq_zero_left, hn]
  · let F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (binomSeq (-γ) n : ℂ) * z ^ n
    let G : ℂ → ℂ := fun z ↦ (1 - z) ^ (γ : ℂ)
    have hcontF : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_tsum (fun _ ↦ by fun_prop) (summable_abs_binomSeq_neg hγ₀ hγ₁) fun n z hz ↦
        hbound n (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have hcontG : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) := by
      intro z hz
      have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hre : 0 ≤ (1 - z).re := by
        have hle := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hc : ContinuousAt (fun u : ℂ ↦ u ^ (γ : ℂ)) (1 - z) :=
        Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by simpa using hγ_pos)
      exact (hc.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have heq_ball : Set.EqOn F G (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      have hh := hasSum_binomSeq_mul_pow (α := -γ)
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      rw [Complex.ofReal_neg, neg_neg] at hh; exact hh.tsum_eq
    have heq_closed : Set.EqOn F G (Metric.closedBall (0 : ℂ) 1) := by
      rw [← closure_ball (0 : ℂ) one_ne_zero] at hcontF hcontG ⊢
      exact heq_ball.of_subset_closure hcontF hcontG subset_closure Subset.rfl
    exact heq_closed (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)

/-! ### Unit-disk teardrop real-part inequality -/

private lemma re_one_sub_pos_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    0 < (1 - w).re := by
  have hre_le : w.re ≤ 1 := ((le_abs_self w.re).trans (Complex.abs_re_le_norm w)).trans hw
  have hre_ne : w.re ≠ 1 := fun hre1 ↦ hw1 <| by
    have hns : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    have him0 : w.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hre1, him0]
  simp only [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr (lt_of_le_of_ne hre_le hre_ne)

private lemma mem_slitPlane_one_sub_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    1 - w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_pos_of_norm_le_one hw hw1))

private lemma re_one_add_two_rpow_mul_cpow_neg_exp_neg {α θ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi) :
    0 ≤ (1 + ((2 ^ α : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
      (1 - Complex.exp (-(θ : ℂ) * Complex.I)) ^ (-(α : ℂ))).re := by
  set ψ : ℝ := (Real.pi - θ) / 2
  have hψ₀ : 0 ≤ ψ := by simp only [ψ]; linarith
  have hψ₁ : ψ < Real.pi / 2 := by simp only [ψ]; linarith
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  set r : ℝ := 2 * Real.cos ψ
  have hr_pos : 0 < r := by positivity
  have h1sub : 1 - Complex.exp (-(θ : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    have hθ_eq : θ = Real.pi - 2 * ψ := by simp only [ψ]; ring
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero, r, Real.cos_neg, hθ_eq, Real.cos_pi_sub, Real.cos_two_mul]
      ring
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
        add_zero, zero_add, zero_sub, r, Real.sin_neg, neg_neg, hθ_eq, Real.sin_pi_sub,
        Real.sin_two_mul]
      ring
  have hlog_exp : Complex.log (Complex.exp ((ψ : ℂ) * Complex.I)) = (ψ : ℂ) * Complex.I := by
    apply Complex.log_exp <;>
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] <;>
      linarith [Real.pi_pos]
  have hcpow : ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) ^ (-(α : ℂ)) =
      ((r ^ (-α) : ℝ) : ℂ) * Complex.exp (((-(α * ψ) : ℝ) : ℂ) * Complex.I) := by
    have hne : (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    rw [Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hr_pos (Complex.exp_ne_zero _),
      hlog_exp, show (↑(Real.log r) + (ψ : ℂ) * Complex.I) * -(α : ℂ) =
        ((-α * Real.log r : ℝ) : ℂ) + ((-(α * ψ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr_pos, mul_comm (Real.log r)]
  have hr_rpow : (2 ^ α : ℝ) * r ^ (-α) = (Real.cos ψ) ^ (-α) := by
    simp only [r]
    rw [Real.mul_rpow two_pos.le hcos_pos.le, ← mul_assoc, ← Real.rpow_add two_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hprod : ((2 ^ α : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
      (1 - Complex.exp (-(θ : ℂ) * Complex.I)) ^ (-(α : ℂ)) =
      (((Real.cos ψ) ^ (-α) : ℝ) : ℂ) *
        Complex.exp (((-(θ + α * ψ) : ℝ) : ℂ) * Complex.I) := by
    rw [h1sub, hcpow]
    calc
      ((2 ^ α : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
          (((r ^ (-α) : ℝ) : ℂ) * Complex.exp (((-(α * ψ) : ℝ) : ℂ) * Complex.I))
          = (((2 ^ α : ℝ) * r ^ (-α) : ℝ) : ℂ) *
              (Complex.exp (-(θ : ℂ) * Complex.I) *
                Complex.exp (((-(α * ψ) : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = (((Real.cos ψ) ^ (-α) : ℝ) : ℂ) *
            Complex.exp (((-(θ + α * ψ) : ℝ) : ℂ) * Complex.I) := by
        rw [hr_rpow, ← Complex.exp_add]; congr 2; push_cast; ring
  have hre : (1 + ((2 ^ α : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
      (1 - Complex.exp (-(θ : ℂ) * Complex.I)) ^ (-(α : ℂ))).re =
      1 - (Real.cos ψ) ^ (-α) * Real.cos ((2 - α) * ψ) := by
    have hphase : θ + α * ψ = Real.pi - (2 - α) * ψ := by simp only [ψ]; ring
    rw [hprod, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, hphase, Real.cos_pi_sub]; ring
  rw [hre, sub_nonneg]
  have hcos_ineq : Real.cos ((2 - α) * ψ) ≤ (Real.cos ψ) ^ α :=
    (Real.antitoneOn_cos ⟨hψ₀, by linarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_ge hcos_pos (Real.cos_le_one ψ) hα₁)
  calc
    (Real.cos ψ) ^ (-α) * Real.cos ((2 - α) * ψ)
        ≤ (Real.cos ψ) ^ (-α) * (Real.cos ψ) ^ α :=
      mul_le_mul_of_nonneg_left hcos_ineq (Real.rpow_nonneg hcos_pos.le _)
    _ = 1 := by rw [← Real.rpow_add hcos_pos, neg_add_cancel, Real.rpow_zero]

private lemma re_one_add_two_rpow_mul_cpow_neg_sphere {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    0 ≤ (1 + ((2 ^ α : ℝ) : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re := by
  obtain ⟨θ, ⟨hθ_gt, hθ_le⟩, rfl⟩ := Complex.norm_eq_one_iff'.mp hw
  have hθ_ne : θ ≠ 0 := by rintro rfl; exact hw1 (by simp)
  rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
  · have hrew : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (-((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
    rw [hrew]
    exact re_one_add_two_rpow_mul_cpow_neg_exp_neg hα₀ hα₁ (by linarith) (by linarith)
  · set w₀ : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
    have hconj_w₀ : (starRingEnd ℂ) w₀ = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; simp
    have hw₀_norm : ‖w₀‖ ≤ 1 := by
      have : ‖w₀‖ = 1 := by
        simp only [w₀]
        rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-θ)
      exact this.le
    have hw₀_ne : w₀ ≠ 1 := by
      intro h1; have hconj := hconj_w₀; rw [h1, map_one] at hconj; exact hw1 hconj.symm
    have harg : (1 - w₀).arg ≠ Real.pi :=
      Complex.slitPlane_arg_ne_pi (mem_slitPlane_one_sub_of_norm_le_one hw₀_norm hw₀_ne)
    have hc := Complex.conj_cpow (1 - w₀) (-(α : ℂ)) harg
    simp only [map_sub, map_one, hconj_w₀, map_neg, Complex.conj_ofReal] at hc
    have hconj_eq : (starRingEnd ℂ) (1 + ((2 ^ α : ℝ) : ℂ) * w₀ * (1 - w₀) ^ (-(α : ℂ))) =
        1 + ((2 ^ α : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (-(α : ℂ)) := by
      simp only [map_add, map_one, map_mul, Complex.conj_ofReal, hconj_w₀, ← hc]
    rw [← hconj_eq, Complex.conj_re]
    exact re_one_add_two_rpow_mul_cpow_neg_exp_neg hα₀ hα₁ hθ_pos hθ_le

private lemma re_one_add_two_rpow_mul_cpow_neg_small_circle {α ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε_cos : ε ≤ Real.cos (α * (Real.pi / 2)))
    {z : ℂ} (hz_ball : ‖z‖ ≤ 1) (hz_eq : ‖1 - z‖ = ε) :
    0 ≤ (1 + ((2 ^ α : ℝ) : ℂ) * z * (1 - z) ^ (-(α : ℂ))).re := by
  set u : ℂ := 1 - z
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_eq; linarith
  have hu_re_pos : 0 < u.re := by
    have hsq : ‖1 - u‖ ^ 2 ≤ 1 := by
      have hz_eq' : z = 1 - u := by simp [u]
      rw [← hz_eq']; nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    have hu_sq : u.re ^ 2 + u.im ^ 2 = ε ^ 2 := by
      rw [← hz_eq, Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq
    nlinarith [sq_pos_of_pos hε₀]
  have harg_le : |u.arg| ≤ Real.pi / 2 := by
    rw [Complex.arg_of_re_nonneg hu_re_pos.le, abs_le]
    exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hu_cpow_norm : ‖u ^ (-(α : ℂ))‖ = ε ^ (-α) := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real, hz_eq]
  have hu_cpow_re : (u ^ (-(α : ℂ))).re = ε ^ (-α) * Real.cos (α * |u.arg|) := by
    rw [Complex.cpow_def_of_ne_zero hu_ne,
      show Complex.log u * -(α : ℂ) =
        ((-α * Real.log ε : ℝ) : ℂ) + ((-(α * u.arg) : ℝ) : ℂ) * Complex.I by
        rw [Complex.log, hz_eq]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.rpow_def_of_pos hε₀, mul_comm (Real.log ε), Real.cos_neg, ← Real.cos_abs (α * u.arg),
      abs_mul, abs_of_pos hα₀]
  have hcos_ge : Real.cos (α * (Real.pi / 2)) ≤ Real.cos (α * |u.arg|) :=
    Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left harg_le hα₀.le)
  have hprod_re : 0 ≤ (z * u ^ (-(α : ℂ))).re := by
    have hz_u : z * u ^ (-(α : ℂ)) = u ^ (-(α : ℂ)) - u * u ^ (-(α : ℂ)) := by simp only [u]; ring
    have hub : (u * u ^ (-(α : ℂ))).re ≤ ε * ε ^ (-α) :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_eq
        (by rw [norm_mul, hz_eq, hu_cpow_norm])
    rw [hz_u, Complex.sub_re, hu_cpow_re]
    have h1 : ε * ε ^ (-α) ≤ ε ^ (-α) * Real.cos (α * (Real.pi / 2)) :=
      mul_comm ε _ ▸ mul_le_mul_of_nonneg_left hε_cos (Real.rpow_nonneg hε₀.le _)
    have h2 := mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg hε₀.le (-α))
    linarith
  rw [mul_assoc, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  nlinarith [Real.rpow_nonneg two_pos.le α]

/-- Critical boundary-gain unit-disk teardrop inequality: for $0 < \alpha \le 1$ and every
$w \in \mathbb{C}$ with $\|w\| \le 1$ and $w \ne 1$,
$$0 \le \mathrm{Re}\!\left(1 + 2^\alpha w (1 - w)^{-\alpha}\right).$$ -/
theorem re_one_add_two_rpow_mul_cpow_neg_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    0 ≤ (1 + ((2 ^ α : ℝ) : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hrew : (1 : ℂ) + (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) * w * (1 - w) ^ (-((1 : ℝ) : ℂ)) =
        (1 + w) / (1 - w) := by
      rw [Real.rpow_one, Complex.ofReal_one, Complex.cpow_neg_one]
      push_cast; field_simp [h1w]; ring
    rw [hrew, Complex.div_re, ← add_div]
    have hnum : 0 ≤ (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im := by
      have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have h : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im, zero_add, zero_sub]
      nlinarith
    exact div_nonneg hnum (Complex.normSq_nonneg _)
  · rcases eq_or_lt_of_le hw with hw_eq | hw_lt
    · exact re_one_add_two_rpow_mul_cpow_neg_sphere hα₀ hα₁ hw_eq hw1
    · set c₀ : ℝ := Real.cos (α * (Real.pi / 2))
      have hc₀_pos : 0 < c₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hw1_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
      set ε : ℝ := min (‖1 - w‖ / 2) (c₀ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hw1_pos) (half_pos hc₀_pos)
      have hε_lt_w : ε < ‖1 - w‖ := (min_le_left _ _).trans_lt (half_lt_self hw1_pos)
      have hε_le_c₀ : ε ≤ c₀ := (min_le_right _ _).trans (half_le_self hc₀_pos.le)
      let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ (Metric.closedBall (1 : ℂ) ε)ᶜ
      let g : ℂ → ℂ := fun z ↦
        Complex.exp (-(1 + ((2 ^ α : ℝ) : ℂ) * z * (1 - z) ^ (-(α : ℂ))))
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_left
      have hclU : ∀ z ∈ closure U, ‖z‖ ≤ 1 ∧ z ≠ 1 := by
        intro z hz
        have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [← closure_ball (0 : ℂ) one_ne_zero]; exact closure_mono Set.inter_subset_left hz
        have hz2 : z ∈ (Metric.ball (1 : ℂ) ε)ᶜ := by
          have hsub : U ⊆ (Metric.ball (1 : ℂ) ε)ᶜ := fun x hx hxb ↦
            hx.2 (Metric.ball_subset_closedBall hxb)
          exact IsClosed.closure_subset_iff Metric.isOpen_ball.isClosed_compl |>.mpr hsub hz
        exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz1,
          fun hzeq ↦ hz2 (by simp [hzeq, hε_pos])⟩
      have hg_diff_cl : ∀ z ∈ closure U, DifferentiableAt ℂ g z := by
        intro z hz
        obtain ⟨hzn, hzne⟩ := hclU z hz
        have hcpow_d : DifferentiableAt ℂ (fun ζ : ℂ ↦ (1 - ζ) ^ (-(α : ℂ))) z :=
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
            (mem_slitPlane_one_sub_of_norm_le_one hzn hzne)
        exact Complex.differentiable_exp.differentiableAt.comp z
          ((differentiableAt_const _).add
            (((differentiableAt_const _).mul differentiableAt_id).mul hcpow_d)).neg
      have hg_dc : DiffContOnCl ℂ g U :=
        ⟨fun z hz ↦ (hg_diff_cl z (subset_closure hz)).differentiableWithinAt,
          fun z hz ↦ (hg_diff_cl z hz).continuousAt.continuousWithinAt⟩
      have hfront : ∀ z ∈ frontier U, ‖g z‖ ≤ 1 := by
        intro z hz
        obtain ⟨hzn, hzne⟩ := hclU z (frontier_subset_closure hz)
        have hre_ge : 0 ≤ (1 + ((2 ^ α : ℝ) : ℂ) * z * (1 - z) ^ (-(α : ℂ))).re := by
          rcases frontier_inter_subset (Metric.ball (0 : ℂ) 1)
            (Metric.closedBall (1 : ℂ) ε)ᶜ hz with ⟨hzf, _⟩ | ⟨_, hzf⟩
          · exact re_one_add_two_rpow_mul_cpow_neg_sphere hα₀ hα₁
              (by simpa [Metric.mem_sphere, dist_zero_right] using
                Metric.frontier_ball_subset_sphere hzf) hzne
          · rw [frontier_compl] at hzf
            have hsp := Metric.frontier_closedBall_subset_sphere hzf
            rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hsp
            exact re_one_add_two_rpow_mul_cpow_neg_small_circle hα₀ hα_lt hε_pos hε_le_c₀ hzn hsp
        simp only [g, Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hw_U : w ∈ U := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw_lt, by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
        rwa [norm_sub_rev]⟩
      have hw_le :=
        Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dc hfront (subset_closure hw_U)
      simp only [g, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at hw_le
      linarith

/-- **Unit-disk teardrop real-part inequality**: for $0 < \alpha \le 1$, $\mu \ge 0$, and every
$w \in \mathbb{C}$ with $\|w\| \le 1$ and $w \ne 1$,
$$1 - \frac{\mu}{2^\alpha} \le \mathrm{Re}\!\left(1 + \mu w (1 - w)^{-\alpha}\right).$$ -/
theorem re_one_add_mul_cpow_neg_ge {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 ≤ μ) {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    1 - μ / 2 ^ α ≤ (1 + (μ : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re := by
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  set t : ℝ := μ / 2 ^ α
  have hμ_eq : μ = t * 2 ^ α := (div_mul_cancel₀ μ h2pos.ne').symm
  have hscale : (1 : ℂ) + (μ : ℂ) * w * (1 - w) ^ (-(α : ℂ)) =
      ((1 - t : ℝ) : ℂ) +
        (t : ℂ) * (1 + ((2 ^ α : ℝ) : ℂ) * w * (1 - w) ^ (-(α : ℂ))) := by
    rw [hμ_eq]
    push_cast
    ring
  rw [hscale, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hμ₀ h2pos.le)
      (re_one_add_two_rpow_mul_cpow_neg_nonneg hα₀ hα₁ hw hw1))

/-- Nonnegative unit-disk teardrop real-part bound: for $0 < \alpha \le 1$,
$0 \le \mu \le 2^\alpha$, and every $w \in \mathbb{C}$ with $\|w\| \le 1$ and $w \ne 1$,
$$0 \le \mathrm{Re}\!\left(1 + \mu w (1 - w)^{-\alpha}\right).$$ -/
theorem re_one_add_mul_cpow_neg_nonneg {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 2 ^ α) {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    0 ≤ (1 + (μ : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re := by
  have hge := re_one_add_mul_cpow_neg_ge hα₀ hα₁ hμ₀ hw hw1
  have hdiv : μ / 2 ^ α ≤ 1 := (div_le_one (Real.rpow_pos_of_pos two_pos α)).mpr hμ₁
  linarith

/-- Strict unit-disk teardrop real-part positivity: for $0 < \alpha \le 1$,
$0 \le \mu < 2^\alpha$, and every $w \in \mathbb{C}$ with $\|w\| \le 1$ and $w \ne 1$,
$$0 < \mathrm{Re}\!\left(1 + \mu w (1 - w)^{-\alpha}\right).$$ -/
theorem re_one_add_mul_cpow_neg_pos {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 2 ^ α) {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    0 < (1 + (μ : ℂ) * w * (1 - w) ^ (-(α : ℂ))).re := by
  have hge := re_one_add_mul_cpow_neg_ge hα₀ hα₁ hμ₀ hw hw1
  have hdiv : μ / 2 ^ α < 1 := (div_lt_one (Real.rpow_pos_of_pos two_pos α)).mpr hμ₁
  linarith

/-- Closed-disk binomial-series form of the teardrop real-part inequality: for $0 < \alpha \le 1$,
$\mu \ge 0$, and every $w \in \mathbb{C}$ with $\|w\| \le 1$ and $w \ne 1$,
$$1 - \frac{\mu}{2^\alpha} \le
  \mathrm{Re}\!\left(1 + \mu w \left(\sum_{n=0}^\infty k^{-\alpha}(n)\,w^n\right)^{-1}\right).$$ -/
theorem re_one_add_mul_tsum_binomSeq_neg_inv_ge {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 ≤ μ) {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    1 - μ / 2 ^ α ≤
      (1 + (μ : ℂ) * w * (∑' n : ℕ, (binomSeq (-α) n : ℂ) * w ^ n)⁻¹).re := by
  rw [(hasSum_binomSeq_neg_mul_pow_closedBall hα₀.le hα₁ hw).tsum_eq, ← Complex.cpow_neg]
  exact re_one_add_mul_cpow_neg_ge hα₀ hα₁ hμ₀ hw hw1

/-! ### Concrete benchmark and sharpness witnesses -/

/-- Concrete evaluation $k^{1/2}(1) = 1 / 2$. -/
theorem binomSeq_one_half_one : binomSeq (1 / 2) 1 = 1 / 2 := by simp

/-- Concrete evaluation $k^{1/2}(2) = 3 / 8$. -/
theorem binomSeq_one_half_two : binomSeq (1 / 2) 2 = 3 / 8 := by
  change binomSeq (1 / 2) (1 + 1) = 3 / 8
  rw [binomSeq_succ, binomSeq_one_right]; norm_num

/-- Concrete negative-order evaluation $k^{-1/2}(2) = -1 / 8 < 0$. -/
theorem binomSeq_neg_one_half_two : binomSeq (-(1 / 2)) 2 = -(1 / 8) := by
  change binomSeq (-(1 / 2)) (1 + 1) = -(1 / 8)
  rw [binomSeq_succ, binomSeq_one_right]; norm_num

/-- Harmonic lower bound for positive-order binomial weights: for all $\alpha > 0$ and
$n \in \mathbb{N}$, $\frac{\alpha}{n + 1} \le k^\alpha(n + 1)$. -/
theorem div_succ_le_binomSeq_succ {α : ℝ} (hα : 0 < α) (n : ℕ) :
    α / ((n : ℝ) + 1) ≤ binomSeq α (n + 1) := by
  suffices hmul : α ≤ ((n : ℝ) + 1) * binomSeq α (n + 1) by
    exact (div_le_iff₀' (by positivity)).mpr hmul
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < binomSeq α (n + 1) := binomSeq_pos hα (n + 1)
    have hn2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [binomSeq_succ, ← mul_assoc, mul_div_cancel₀ _ hn2]
    refine ih.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    push_cast
    linarith

/-- Divergence of positive-order binomial memory kernels: for every $\alpha > 0$, `binomSeq α` is
not summable in $\ell^1(\mathbb{N})$. -/
theorem not_summable_binomSeq_of_pos {α : ℝ} (hα : 0 < α) :
    ¬ Summable (binomSeq α) := by
  intro hsum
  have hsum_shift : Summable (fun n : ℕ ↦ binomSeq α (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hharm : Summable (fun n : ℕ ↦ α * (1 / ((n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_shift
    rw [← div_eq_mul_one_div]
    exact div_succ_le_binomSeq_succ hα n
  have hharm1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    simpa [inv_mul_cancel_left₀ hα.ne'] using hharm.mul_left α⁻¹
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop _
    hharm1.hasSum.tendsto_sum_nat

/-- Concrete benchmark witness: `binomSeq (1 / 2)` is not summable on $\mathbb{N}$, even though
`binomSeq (1 / 2) n → 0`. -/
theorem not_summable_binomSeq_one_half : ¬ Summable (binomSeq (1 / 2)) :=
  not_summable_binomSeq_of_pos (by norm_num)

/-- Sharpness of the unit-disk teardrop bound at $w = -1$: for every $\alpha, \mu \in \mathbb{R}$,
$\mathrm{Re}(1 + \mu (-1) (1 - (-1))^{-\alpha}) = 1 - \mu / 2^\alpha$. -/
theorem re_one_add_mul_cpow_neg_at_neg_one (α μ : ℝ) :
    (1 + (μ : ℂ) * (-1 : ℂ) * (1 - (-1 : ℂ)) ^ (-(α : ℂ))).re = 1 - μ / 2 ^ α := by
  have htwo : (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [htwo, ← Complex.ofReal_neg, ← Complex.ofReal_cpow two_pos.le]
  have hrew : (1 : ℂ) + (μ : ℂ) * (-1 : ℂ) * (((2 : ℝ) ^ (-α) : ℝ) : ℂ) =
      ((1 - μ * (2 : ℝ) ^ (-α) : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, Complex.ofReal_re, Real.rpow_neg two_pos.le, div_eq_mul_inv]

end PaperLib.FractionalDifference
