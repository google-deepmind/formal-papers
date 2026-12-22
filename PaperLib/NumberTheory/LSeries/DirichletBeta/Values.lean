module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Series Convergence and Special Values of the Dirichlet Beta Function

This module develops the alternating series representation of the Dirichlet beta function on the
open right half-plane $\mathrm{Re}(s) > 0$, Leibniz's exact value $\beta(1) = \pi / 4$, Catalan's
constant $G = \beta(2)$, strict positivity $\beta(\sigma) > 0$ on $(0, \infty)$, and the general
Euler-number formula for $\beta(2k + 1)$ at all positive odd integers $2k + 1$:
1. **Terms, odd-even pairing, integral norm bounds, and convergence on $\mathrm{Re}(s) > 0$**:
   definitions of `dirichletBetaTerm` ($n \mapsto (-1)^n / (2n + 1)^s$) and `dirichletBetaPairTerm`
   ($k \mapsto (4k + 1)^{-s} - (4k + 3)^{-s}$), the consecutive integral representation
   $a^{-s} - b^{-s} = s \int_a^b x^{-(s+1)}\,dx$, absolute summability of the paired series on
   $\mathrm{Re}(s) > 0$, holomorphy and analyticity of the paired sum on
   $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$, identity-principle continuation from
   $\mathrm{Re}(s) > 1$ to $\mathrm{Re}(s) > 0$, and partial-sum convergence
   $\lim_{N \to \infty} \sum_{n=0}^{N-1} (-1)^n (2n + 1)^{-s} = \beta(s)$ on $\mathrm{Re}(s) > 0$.
2. **Leibniz evaluation, Catalan's constant, and positivity**: exact evaluations
   `dirichletBeta_one` ($\beta(1) = \pi / 4$), `tendsto_sum_alternating_inv_odd_eq_pi_div_four`,
   `hasSum_alternating_inv_odd`, and `hasSum_alternating_inv_odd_pair`; definition and properties
   of `catalanConstant` ($G = \mathrm{Re}\,\beta(2)$), including the dilogarithm identity
   $G = \mathrm{Im}\,\mathrm{Li}_2(i)$ (`catalanConstant_eq_polylog_two_I_im`); and strict
   positivity `dirichletBeta_pos_of_pos` for all real $\sigma > 0$.
3. **General positive odd-integer special values**: derivation of
   $$\beta(2k + 1) = \frac{(-1)^k E_{2k} \pi^{2k + 1}}{2^{2k + 2} (2k)!}$$
   for all $k \in \mathbb{N}$ via Fourier sine series (`hasSum_one_div_nat_pow_mul_sin` at
   $x = 1 / 4$) and the Euler-polynomial bridge (`eulerFun_eq_bernoulliFun`,
   `bernoulliFun_eval_half_eq_zero`, and `eulerNumber_cast_real`), together with the concrete
   specializations $\beta(3) = \pi^3 / 32$ and $\beta(5) = 5\pi^5 / 1536$.

## Main declarations

- `PaperLib.DirichletBeta.dirichletBetaTerm`, `PaperLib.DirichletBeta.dirichletBetaTerm_def`,
  `PaperLib.DirichletBeta.dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.dirichletBetaPairTerm_def`: alternating terms $(-1)^n / (2n + 1)^s$ and
  paired terms $(4k + 1)^{-s} - (4k + 3)^{-s}$.
- `PaperLib.DirichletBeta.one_div_ofReal_cpow_sub`,
  `PaperLib.DirichletBeta.one_div_natCast_cpow_sub`,
  `PaperLib.DirichletBeta.norm_dirichletBetaPairTerm_le`,
  `PaperLib.DirichletBeta.summable_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.differentiableOn_tsum_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.analyticOnNhd_tsum_dirichletBetaPairTerm`,
  `PaperLib.DirichletBeta.tsum_dirichletBetaPairTerm_eq_dirichletBeta`,
  `PaperLib.DirichletBeta.tendsto_sum_dirichletBetaTerm_of_re_pos`,
  `PaperLib.DirichletBeta.summable_dirichletBetaTerm_iff`: integral norm bounds, analyticity of the
  paired series on $\mathrm{Re}(s) > 0$, identity-principle continuation, and partial-sum
  convergence on $\mathrm{Re}(s) > 0$.
- `PaperLib.DirichletBeta.tendsto_sum_alternating_inv_odd_eq_pi_div_four`,
  `PaperLib.DirichletBeta.hasSum_alternating_inv_odd`,
  `PaperLib.DirichletBeta.hasSum_alternating_inv_odd_pair`,
  `PaperLib.DirichletBeta.tendsto_sum_dirichletBetaTerm_one`,
  `PaperLib.DirichletBeta.dirichletBeta_one`, `PaperLib.DirichletBeta.dirichletBeta_one_re`:
  Leibniz's formula and $\beta(1) = \pi / 4$.
- `PaperLib.DirichletBeta.catalanConstant`, `PaperLib.DirichletBeta.catalanConstant_def`,
  `PaperLib.DirichletBeta.catalanConstant_eq_tsum`,
  `PaperLib.DirichletBeta.catalanConstant_eq_polylog_two_I_im`,
  `PaperLib.DirichletBeta.catalanConstant_pos`, `PaperLib.DirichletBeta.dirichletBeta_two`,
  `PaperLib.DirichletBeta.dirichletBeta_pos_of_pos`,
  `PaperLib.DirichletBeta.dirichletBeta_pos_of_one_le`: Catalan's constant, dilogarithm bridge, and
  positivity on $(0, \infty)$.
- `PaperLib.DirichletBeta.bernoulliFun_two_mul_add_one_eval_quarter`,
  `PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one_re`,
  `PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one`,
  `PaperLib.DirichletBeta.dirichletBeta_three`, `PaperLib.DirichletBeta.dirichletBeta_three_re`,
  `PaperLib.DirichletBeta.dirichletBeta_five`, `PaperLib.DirichletBeta.dirichletBeta_five_re`:
  general odd-integer formula in terms of Euler numbers and explicit specializations at $s = 3, 5$.

## References

* Sarth Chavan, Masato Kobayashi, Jorge Layja, *Integral Evaluation of Odd Euler Sums, Multiple
  $t$-Value $t\left(3,2,\ldots,2\right)$ and Multiple Zeta Value $\zeta(3,2,\ldots,2)$*,
  arXiv:2111.07097 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.DirichletBeta

section TermsAndPairing

open Complex Filter intervalIntegral Set
open scoped Topology

/-- The $n$-th term ($0$-indexed) of the Dirichlet beta series, $(-1)^n / (2n + 1)^s$. -/
noncomputable def dirichletBetaTerm (s : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s

/-- Explicit unfolding formula for `dirichletBetaTerm`. -/
theorem dirichletBetaTerm_def (s : ℂ) (n : ℕ) :
    dirichletBetaTerm s n = (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s := by
  rfl

/-- The $k$-th odd-even paired term of the Dirichlet beta series,
$1 / (4k + 1)^s - 1 / (4k + 3)^s$. -/
noncomputable def dirichletBetaPairTerm (s : ℂ) (k : ℕ) : ℂ :=
  1 / (4 * k + 1 : ℂ) ^ s - 1 / (4 * k + 3 : ℂ) ^ s

/-- Explicit unfolding formula for `dirichletBetaPairTerm`. -/
theorem dirichletBetaPairTerm_def (s : ℂ) (k : ℕ) :
    dirichletBetaPairTerm s k = 1 / (4 * k + 1 : ℂ) ^ s - 1 / (4 * k + 3 : ℂ) ^ s := by
  rfl

/-- At index $0$, the initial Dirichlet beta term equals $1$. -/
@[simp, grind =]
theorem dirichletBetaTerm_zero (s : ℂ) : dirichletBetaTerm s 0 = 1 := by
  simp [dirichletBetaTerm]

/-- At an even index $2k$, the Dirichlet beta term equals $1 / (4k + 1)^s$. -/
@[simp, grind =]
theorem dirichletBetaTerm_two_mul (s : ℂ) (k : ℕ) :
    dirichletBetaTerm s (2 * k) = 1 / (4 * k + 1 : ℂ) ^ s := by
  rw [dirichletBetaTerm, pow_mul, neg_one_sq, one_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf

/-- At an odd index $2k + 1$, the Dirichlet beta term equals $-(1 / (4k + 3)^s)$. -/
@[simp, grind =]
theorem dirichletBetaTerm_two_mul_add_one (s : ℂ) (k : ℕ) :
    dirichletBetaTerm s (2 * k + 1) = -(1 / (4 * k + 3 : ℂ) ^ s) := by
  rw [dirichletBetaTerm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_div,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring_nf

/-- Each paired term equals the sum of consecutive even- and odd-indexed Dirichlet beta terms. -/
theorem dirichletBetaPairTerm_eq_add (s : ℂ) (k : ℕ) :
    dirichletBetaPairTerm s k =
      dirichletBetaTerm s (2 * k) + dirichletBetaTerm s (2 * k + 1) := by
  rw [dirichletBetaTerm_two_mul, dirichletBetaTerm_two_mul_add_one, dirichletBetaPairTerm,
    sub_eq_add_neg]

/-- At index $0$, the initial paired term of the Dirichlet beta series equals $1 - 1 / 3^s$. -/
theorem dirichletBetaPairTerm_zero (s : ℂ) :
    dirichletBetaPairTerm s 0 = 1 - 1 / (3 : ℂ) ^ s := by
  simp [dirichletBetaPairTerm]

/-- The norm of the $n$-th Dirichlet beta term is $1 / (2n + 1)^{\mathrm{Re}(s)}$. -/
theorem norm_dirichletBetaTerm (s : ℂ) (n : ℕ) :
    ‖dirichletBetaTerm s n‖ = 1 / (2 * n + 1 : ℝ) ^ s.re := by
  have hn : 0 < (2 * n + 1 : ℝ) := by positivity
  rw [dirichletBetaTerm, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    show (2 * n + 1 : ℂ) = ((2 * n + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hn]

/-- The norm of the $n$-th Dirichlet beta term written as $(2n + 1)^{-\mathrm{Re}(s)}$. -/
theorem norm_dirichletBetaTerm_eq_rpow (s : ℂ) (n : ℕ) :
    ‖dirichletBetaTerm s n‖ = (2 * n + 1 : ℝ) ^ (-s.re) := by
  have hn : 0 ≤ (2 * n + 1 : ℝ) := by positivity
  rw [norm_dirichletBetaTerm, one_div, Real.rpow_neg hn]

/-- When $\mathrm{Re}(s) > 0$, the $n$-th term of the Dirichlet beta series tends to $0$ as
$n \to \infty$. -/
theorem tendsto_dirichletBetaTerm_nhds_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (dirichletBetaTerm s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_dirichletBetaTerm_eq_rpow]
  have h1 : Tendsto (fun n : ℕ ↦ (2 * n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  exact (tendsto_rpow_neg_atTop hs).comp h1

/-- For positive reals $0 < a \le b$ and $s \in \mathbb{C}$,
$\frac{1}{a^s} - \frac{1}{b^s} = s \int_a^b \frac{dx}{x^{s+1}}$. -/
theorem one_div_ofReal_cpow_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    1 / (a : ℂ) ^ s - 1 / (b : ℂ) ^ s =
      s * ∫ x : ℝ in a..b, (1 / (x : ℂ) ^ (s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h0 : (0 : ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]
      intro hmem
      linarith [hmem.1]
    have hcongr : EqOn (fun x : ℝ ↦ 1 / (x : ℂ) ^ (s + 1))
        (fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1))) (uIcc a b) := by
      intro x _
      change 1 / (x : ℂ) ^ (s + 1) = (x : ℂ) ^ (-(s + 1))
      rw [one_div, cpow_neg]
    rw [integral_congr hcongr]
    have hr : -(s + 1) ≠ -1 := fun h ↦ hs (by linear_combination -h)
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    have hexp : -(s + 1) + 1 = -s := by ring
    rw [hexp, cpow_neg, cpow_neg]
    simp only [one_div]
    field_simp [hs]
    ring

/-- For natural numbers $0 < n \le m$ and $s \in \mathbb{C}$,
$\frac{1}{n^s} - \frac{1}{m^s} = s \int_n^m \frac{dx}{x^{s+1}}$. -/
theorem one_div_natCast_cpow_sub {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (s : ℂ) :
    1 / (n : ℂ) ^ s - 1 / (m : ℂ) ^ s =
      s * ∫ x : ℝ in (n : ℝ)..(m : ℝ), (1 / (x : ℂ) ^ (s + 1)) := by
  simpa using one_div_ofReal_cpow_sub (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm) s

/-- For $0 < a \le b$ and $s \in \mathbb{C}$, the norm of $\int_a^b x^{-(s+1)}\,dx$ is bounded
above by $\int_a^b x^{-(\mathrm{Re}(s)+1)}\,dx$. -/
theorem norm_integral_one_div_cpow_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    ‖∫ x : ℝ in a..b, (1 / (x : ℂ) ^ (s + 1))‖ ≤
      ∫ x : ℝ in a..b, 1 / x ^ (s.re + 1) := by
  refine (norm_integral_le_integral_norm hab).trans_eq ?_
  refine integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  rw [norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hx_pos, add_re, one_re]

/-- For $0 < a \le b$ and $\sigma > 0$,
$\int_a^b x^{-(\sigma+1)}\,dx \le (b - a) / a^{\sigma+1}$. -/
theorem integral_one_div_rpow_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {σ : ℝ}
    (hσ : 0 < σ) :
    (∫ x : ℝ in a..b, 1 / x ^ (σ + 1)) ≤ (b - a) / a ^ (σ + 1) := by
  have hσ1 : 0 < σ + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / x ^ (σ + 1)) (Icc a b) := by
    refine continuousOn_const.div ?_ fun x hx ↦ (Real.rpow_pos_of_pos (ha.trans_le hx.1) _).ne'
    exact continuousOn_id.rpow_const fun x _ ↦ Or.inr hσ1.le
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / x ^ (σ + 1)) MeasureTheory.volume a b :=
    (uIcc_of_le hab ▸ hcont).intervalIntegrable
  have hle : (∫ x : ℝ in a..b, 1 / x ^ (σ + 1)) ≤
      ∫ _ : ℝ in a..b, 1 / a ^ (σ + 1) := by
    refine integral_mono_on hab hint intervalIntegrable_const fun x hx ↦ ?_
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hx.1 hσ1.le)
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]

/-- For $\mathrm{Re}(s) > 0$ and $k \in \mathbb{N}$, the $k$-th paired term satisfies
$\|(4k + 1)^{-s} - (4k + 3)^{-s}\| \le 2\|s\| / (4k + 1)^{\mathrm{Re}(s) + 1}$. -/
theorem norm_dirichletBetaPairTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖dirichletBetaPairTerm s k‖ ≤ 2 * ‖s‖ * (1 / (4 * k + 1 : ℝ) ^ (s.re + 1)) := by
  have hk_pos : (0 : ℝ) < 4 * k + 1 := by positivity
  have hk_le : (4 * k + 1 : ℝ) ≤ 4 * k + 3 := by linarith
  have heq : dirichletBetaPairTerm s k =
      1 / ((4 * k + 1 : ℝ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℝ) : ℂ) ^ s := by
    simp only [dirichletBetaPairTerm]
    push_cast
    rfl
  rw [heq, one_div_ofReal_cpow_sub hk_pos hk_le s, norm_mul]
  have hint := (norm_integral_one_div_cpow_le_of_le hk_pos hk_le s).trans
    (integral_one_div_rpow_le_of_le hk_pos hk_le hs)
  have hsub : ((4 * (k : ℝ) + 3) - (4 * (k : ℝ) + 1)) / (4 * (k : ℝ) + 1) ^ (s.re + 1) =
      2 * (1 / (4 * k + 1 : ℝ) ^ (s.re + 1)) := by
    ring
  rw [hsub] at hint
  calc
    ‖s‖ * ‖∫ x : ℝ in (4 * k + 1 : ℝ)..(4 * k + 3 : ℝ), 1 / (x : ℂ) ^ (s + 1)‖
        ≤ ‖s‖ * (2 * (1 / (4 * k + 1 : ℝ) ^ (s.re + 1))) :=
          mul_le_mul_of_nonneg_left hint (norm_nonneg s)
    _ = 2 * ‖s‖ * (1 / (4 * k + 1 : ℝ) ^ (s.re + 1)) := by ring

private lemma summable_one_div_four_mul_add_one_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ 1 / (4 * k + 1 : ℝ) ^ (σ + 1)) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (σ + 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hinj : Function.Injective (fun k : ℕ ↦ 4 * k + 1) := fun a b hab ↦ by
    dsimp at hab
    omega
  exact (hsum.comp_injective hinj).congr fun k ↦ by simp

/-- When $\mathrm{Re}(s) > 0$, the series of paired terms
$\sum_{k=0}^\infty \bigl((4k + 1)^{-s} - (4k + 3)^{-s}\bigr)$ converges absolutely and hence is
summable. -/
theorem summable_dirichletBetaPairTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (dirichletBetaPairTerm s) :=
  Summable.of_norm_bounded
    ((summable_one_div_four_mul_add_one_rpow hs).mul_left (2 * ‖s‖))
    (norm_dirichletBetaPairTerm_le hs)

/-- The partial sum of the first $2K$ terms of the Dirichlet beta series equals the partial sum of
the first $K$ paired terms. -/
theorem sum_range_two_mul_dirichletBetaTerm (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K), dirichletBetaTerm s n) =
      ∑ k ∈ Finset.range K, dirichletBetaPairTerm s k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      dirichletBetaPairTerm_eq_add, add_assoc]

/-- The partial sum of the first $2K + 1$ terms of the Dirichlet beta series equals the partial sum
of the first $K$ paired terms plus the $2K$-th term. -/
theorem sum_range_two_mul_add_one_dirichletBetaTerm (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K + 1), dirichletBetaTerm s n) =
      (∑ k ∈ Finset.range K, dirichletBetaPairTerm s k) + dirichletBetaTerm s (2 * K) := by
  rw [Finset.sum_range_succ, sum_range_two_mul_dirichletBetaTerm]

/-- Every $N$-term partial sum of the Dirichlet beta series decomposes into the sum of the first
$N / 2$ paired terms plus an optional trailing term when $N$ is odd. -/
theorem sum_range_dirichletBetaTerm_eq (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, dirichletBetaTerm s n) =
      (∑ k ∈ Finset.range (N / 2), dirichletBetaPairTerm s k) +
        if N % 2 = 0 then 0 else dirichletBetaTerm s (2 * (N / 2)) := by
  have hN : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · conv_lhs => rw [hN, hmod, add_zero]
    simp [hmod, sum_range_two_mul_dirichletBetaTerm]
  · conv_lhs => rw [hN, hmod]
    simp [hmod, sum_range_two_mul_add_one_dirichletBetaTerm]

/-- When $\mathrm{Re}(s) > 0$, the partial sums of `dirichletBetaTerm` converge as $N \to \infty$ to
the sum of the paired series. -/
theorem tendsto_sum_dirichletBetaTerm_tsum_pair {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletBetaTerm s n) atTop
      (𝓝 (∑' k : ℕ, dirichletBetaPairTerm s k)) := by
  simp_rw [sum_range_dirichletBetaTerm_eq s]
  rw [← add_zero (∑' k : ℕ, dirichletBetaPairTerm s k)]
  refine Tendsto.add ?_ ?_
  · exact (summable_dirichletBetaPairTerm hs).hasSum.tendsto_sum_nat.comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrem : Tendsto (fun N : ℕ ↦ ‖dirichletBetaTerm s (2 * (N / 2))‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ 2 * (N / 2)) atTop atTop :=
        (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id).comp
          (Nat.tendsto_div_const_atTop two_ne_zero)
      exact (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_dirichletBetaTerm_nhds_zero hs)).comp
        hdiv
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrem
    split_ifs <;> simp

end TermsAndPairing

section RightHalfPlaneContinuation

open Complex Filter Set
open scoped Topology

/-- The Dirichlet beta series $\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$ is unconditionally summable
(converges absolutely) if and only if $\mathrm{Re}(s) > 1$. -/
theorem summable_dirichletBetaTerm_iff {s : ℂ} :
    Summable (dirichletBetaTerm s) ↔ 1 < s.re := by
  rw [← summable_norm_iff]
  simp_rw [norm_dirichletBetaTerm]
  constructor
  · intro hsum
    by_contra! hle
    have hnot : ¬ Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ s.re) := by
      simp_rw [← Nat.cast_add_one]
      rw [summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) 1,
        Real.summable_one_div_nat_rpow]
      linarith
    apply hnot
    by_cases hs0 : s.re ≤ 0
    · exfalso
      have hge : ∀ n : ℕ, (1 : ℝ) ≤ 1 / (2 * n + 1 : ℝ) ^ s.re := fun n ↦ by
        rw [one_div, ← Real.rpow_neg (by positivity)]
        exact Real.one_le_rpow (by linarith) (by linarith)
      have hzero : Tendsto (fun n : ℕ ↦ 1 / (2 * n + 1 : ℝ) ^ s.re) atTop (𝓝 0) :=
        hsum.tendsto_atTop_zero
      have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hzero (Eventually.of_forall hge)
      linarith
    · have hs_pos : 0 < s.re := not_le.mp hs0
      have hle_dom : ∀ n : ℕ,
          (2 : ℝ) ^ (-s.re) * (1 / (n + 1 : ℝ) ^ s.re) ≤ 1 / (2 * n + 1 : ℝ) ^ s.re := by
        intro n
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
        have hcmp : (2 * n + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
        have hrpow : (2 * n + 1 : ℝ) ^ s.re ≤ (2 : ℝ) ^ s.re * (n + 1 : ℝ) ^ s.re := by
          rw [← Real.mul_rpow zero_le_two hn1.le]
          exact Real.rpow_le_rpow h2n1.le hcmp hs_pos.le
        rw [Real.rpow_neg zero_le_two, one_div, one_div, ← mul_inv, mul_comm ((2 : ℝ) ^ s.re)]
        rw [inv_le_inv₀ (mul_pos (Real.rpow_pos_of_pos hn1 _) (Real.rpow_pos_of_pos zero_lt_two _))
          (Real.rpow_pos_of_pos h2n1 _)]
        linarith
      have hmul : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-s.re) * (1 / (n + 1 : ℝ) ^ s.re)) :=
        hsum.of_nonneg_of_le (fun n ↦ by positivity) hle_dom
      have h2ne : (2 : ℝ) ^ (-s.re) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      exact (summable_mul_left_iff h2ne).mp hmul
  · intro hs
    have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by
      dsimp at hab
      omega
    exact (hsum.comp_injective hinj).congr fun n ↦ by simp

/-- Each paired term $s \mapsto (4k + 1)^{-s} - (4k + 3)^{-s}$ is entire. -/
theorem differentiable_dirichletBetaPairTerm (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ dirichletBetaPairTerm s k) := by
  have h1 : (4 * k + 1 : ℂ) ≠ 0 := by
    have : (4 * k + 1 : ℂ) = ((4 * k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (4 * k))
  have h2 : (4 * k + 3 : ℂ) ≠ 0 := by
    have : (4 * k + 3 : ℂ) = ((4 * k + 3 : ℕ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (4 * k + 2))
  intro s
  refine DifferentiableAt.sub ?_ ?_
  · exact (differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h1))
      (cpow_ne_zero_iff.mpr (.inl h1))
  · exact (differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h2))
      (cpow_ne_zero_iff.mpr (.inl h2))

/-- The sum of the paired series $s \mapsto \sum_{k=0}^\infty \bigl((4k + 1)^{-s} -
(4k + 3)^{-s}\bigr)$ is complex differentiable on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem differentiableOn_tsum_dirichletBetaPairTerm :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm s k)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs₀
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < ‖s₀‖ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨half_lt_self hs₀, lt_add_one ‖s₀‖⟩
  have hdiffU : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm w k) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_one_div_four_mul_add_one_rpow hσ₀).mul_left (2 * (‖s₀‖ + 1)))
      (fun k ↦ (differentiable_dirichletBetaPairTerm k).differentiableOn) hU_open ?_
    intro k w hw
    have hw_re : 0 < w.re := hσ₀.trans hw.1
    refine (norm_dirichletBetaPairTerm_le hw_re k).trans ?_
    have hmul : 2 * ‖w‖ * (1 / (4 * k + 1 : ℝ) ^ (w.re + 1)) ≤
        2 * (‖s₀‖ + 1) * (1 / (4 * k + 1 : ℝ) ^ (σ₀ + 1)) := by
      gcongr
      · exact hw.2.le
      · exact (by norm_cast; linarith : (1 : ℝ) ≤ 4 * k + 1)
      · exact hw.1.le
    exact hmul
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

/-- The sum of the paired series is complex analytic on
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem analyticOnNhd_tsum_dirichletBetaPairTerm :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm s k) {s : ℂ | 0 < s.re} :=
  differentiableOn_tsum_dirichletBetaPairTerm.analyticOnNhd
    (isOpen_lt continuous_const continuous_re)

private lemma tsum_dirichletBetaPairTerm_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, dirichletBetaPairTerm s k) = dirichletBeta s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hsum := hasSum_dirichletBeta hs
  exact tendsto_nhds_unique (tendsto_sum_dirichletBetaTerm_tsum_pair hs0)
    (hsum.tendsto_sum_nat.congr fun N ↦ rfl)

/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, the paired series sums to
`dirichletBeta s`, proved by analytic continuation from $\mathrm{Re}(s) > 1$. -/
theorem tsum_dirichletBetaPairTerm_eq_dirichletBeta {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ, dirichletBetaPairTerm s k) = dirichletBeta s := by
  have hL : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm z k)
      {z : ℂ | 0 < z.re} := analyticOnNhd_tsum_dirichletBetaPairTerm
  have hR : AnalyticOnNhd ℂ dirichletBeta {z : ℂ | 0 < z.re} :=
    analyticOnNhd_dirichletBeta.mono (Set.subset_univ _)
  have heq : (fun z : ℂ ↦ ∑' k : ℕ, dirichletBetaPairTerm z k) =ᶠ[𝓝 (2 : ℂ)] dirichletBeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact tsum_dirichletBetaPairTerm_eq_of_one_lt_re hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs

/-- For every complex number $s$ with $\mathrm{Re}(s) > 0$ (including $s = 1$), the partial sums
of the Dirichlet beta series converge to `dirichletBeta s`:
$\lim_{N \to \infty} \sum_{n=0}^{N-1} \frac{(-1)^n}{(2n + 1)^s} = \beta(s)$. -/
theorem tendsto_sum_dirichletBetaTerm_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletBetaTerm s n) atTop
      (𝓝 (dirichletBeta s)) := by
  rw [← tsum_dirichletBetaPairTerm_eq_dirichletBeta hs]
  exact tendsto_sum_dirichletBetaTerm_tsum_pair hs

/-- For every real number $\sigma > 0$, the real alternating partial sums
$\sum_{n=0}^{N-1} \frac{(-1)^n}{(2n + 1)^\sigma}$ converge to $\mathrm{Re}\,\beta(\sigma)$. -/
theorem tendsto_sum_dirichletBetaTerm_real_of_pos {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ σ) atTop
      (𝓝 (dirichletBeta σ).re) := by
  have h1 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, dirichletBetaTerm σ n).re) atTop
      (𝓝 (dirichletBeta σ).re) :=
    (continuous_re.tendsto _).comp
      (tendsto_sum_dirichletBetaTerm_of_re_pos (by simpa using hσ : 0 < (σ : ℂ).re))
  refine h1.congr fun N ↦ ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hbase : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  have hcast : (((-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ σ : ℝ) : ℂ) = dirichletBetaTerm σ n := by
    rw [dirichletBetaTerm, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one, ofReal_cpow hbase]
    push_cast
    rfl
  rw [← hcast, ofReal_re]

end RightHalfPlaneContinuation

section LeibnizAndCatalan

open Complex Filter
open scoped Topology ComplexOrder

/-- Leibniz's alternating series for $\pi / 4$:
$\lim_{N \to \infty} \sum_{n=0}^{N-1} \frac{(-1)^n}{2n + 1} = \frac{\pi}{4}$. -/
theorem tendsto_sum_alternating_inv_odd_eq_pi_div_four :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) atTop
      (𝓝 (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- Conditional `HasSum` formulation of Leibniz's alternating series for $\pi / 4$. -/
theorem hasSum_alternating_inv_odd :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) (Real.pi / 4)
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  exact tendsto_sum_alternating_inv_odd_eq_pi_div_four

/-- Unconditional `HasSum` formulation of Leibniz's series after odd-even pairing:
$\sum_{k=0}^\infty \left(\frac{1}{4k + 1} - \frac{1}{4k + 3}\right) = \frac{\pi}{4}$. -/
theorem hasSum_alternating_inv_odd_pair :
    HasSum (fun k : ℕ ↦ 1 / (4 * k + 1 : ℝ) - 1 / (4 * k + 3 : ℝ)) (Real.pi / 4) := by
  have hre_pair : ∀ k : ℕ, (dirichletBetaPairTerm 1 k).re =
      1 / (4 * k + 1 : ℝ) - 1 / (4 * k + 3 : ℝ) := by
    intro k
    have hcast : (((1 / (4 * k + 1 : ℝ) - 1 / (4 * k + 3 : ℝ) : ℝ) : ℂ)) =
        dirichletBetaPairTerm 1 k := by
      rw [dirichletBetaPairTerm_def, cpow_one, cpow_one]
      push_cast
      rfl
    rw [← hcast, ofReal_re]
  have hs : Summable (fun k : ℕ ↦ 1 / (4 * k + 1 : ℝ) - 1 / (4 * k + 3 : ℝ)) := by
    have hpair := Complex.reCLM.summable (summable_dirichletBetaPairTerm (s := 1) (by simp))
    exact hpair.congr hre_pair
  refine hs.hasSum_iff_tendsto_nat.mpr ?_
  have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id
  have hlim := tendsto_sum_alternating_inv_odd_eq_pi_div_four.comp h2K
  refine hlim.congr fun K ↦ ?_
  dsimp only [Function.comp_apply]
  have hsum := congrArg Complex.re (sum_range_two_mul_dirichletBetaTerm 1 K)
  rw [re_sum, re_sum] at hsum
  have hL : (∑ n ∈ Finset.range (2 * K), (dirichletBetaTerm 1 n).re) =
      ∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcast : (((-1 : ℝ) ^ n / (2 * n + 1 : ℝ) : ℝ) : ℂ) = dirichletBetaTerm 1 n := by
      simp [dirichletBetaTerm]
    rw [← hcast, ofReal_re]
  have hR : (∑ k ∈ Finset.range K, (dirichletBetaPairTerm 1 k).re) =
      ∑ k ∈ Finset.range K, (1 / (4 * k + 1 : ℝ) - 1 / (4 * k + 3 : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦ hre_pair k
  rw [hL, hR] at hsum
  exact hsum

/-- At $s = 1$, the partial sums of the complex Dirichlet beta series converge to $\pi / 4$. -/
theorem tendsto_sum_dirichletBetaTerm_one :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletBetaTerm 1 n) atTop (𝓝 (Real.pi / 4)) := by
  have hlim : Tendsto (fun N ↦ (((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_sum_alternating_inv_odd_eq_pi_div_four
  have hlim' : Tendsto (fun N ↦ (((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 ((Real.pi : ℂ) / 4)) := by
    simpa only [ofReal_div, ofReal_ofNat] using hlim
  refine hlim'.congr fun N ↦ ?_
  rw [ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [dirichletBetaTerm]

/-- **Leibniz formula for $\beta(1)$**: $\beta(1) = \pi / 4$. -/
@[simp, grind =]
theorem dirichletBeta_one : dirichletBeta 1 = Real.pi / 4 :=
  tendsto_nhds_unique (tendsto_sum_dirichletBetaTerm_of_re_pos (by simp : 0 < (1 : ℂ).re))
    tendsto_sum_dirichletBetaTerm_one

/-- The real part of $\beta(1)$ equals $\pi / 4$. -/
theorem dirichletBeta_one_re : (dirichletBeta 1).re = Real.pi / 4 := by
  rw [dirichletBeta_one]
  norm_num

/-- The imaginary part of $\beta(1)$ is $0$. -/
theorem dirichletBeta_one_im : (dirichletBeta 1).im = 0 := by
  rw [dirichletBeta_one]
  norm_num

/-- The value $\beta(1) = \pi / 4$ is nonzero. -/
theorem dirichletBeta_one_ne_zero : dirichletBeta 1 ≠ 0 := by
  rw [dirichletBeta_one]
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

/-- The real part of $\beta(1)$ is strictly positive. -/
theorem dirichletBeta_one_pos : 0 < (dirichletBeta 1).re := by
  rw [dirichletBeta_one_re]
  positivity

/-- Catalan's constant $G = \beta(2) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$. -/
noncomputable def catalanConstant : ℝ :=
  (dirichletBeta 2).re

/-- Definitional formula for `catalanConstant` as `(dirichletBeta 2).re`. -/
theorem catalanConstant_def : catalanConstant = (dirichletBeta 2).re := by
  rfl

/-- Series expansion of Catalan's constant:
$G = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$. -/
theorem catalanConstant_eq_tsum :
    catalanConstant = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ 2 := by
  rw [catalanConstant_def, show (dirichletBeta 2).re = (dirichletBeta ((2 : ℝ) : ℂ)).re by norm_num,
    ← tsum_dirichletBeta_real (by norm_num : (1 : ℝ) < 2)]
  refine tsum_congr fun n ↦ ?_
  rw [Real.rpow_two]

/-- Dilogarithm identity for Catalan's constant: $G = \mathrm{Im}\,\mathrm{Li}_2(i)$. -/
theorem catalanConstant_eq_polylog_two_I_im :
    catalanConstant = (TauCeti.Polylog.polylog 2 Complex.I).im :=
  catalanConstant_eq_tsum.trans TauCeti.Polylog.polylog_two_I_im.symm

/-- At $s = 2$, the Dirichlet beta function takes the value `catalanConstant`. -/
theorem dirichletBeta_two : dirichletBeta 2 = catalanConstant := by
  apply Complex.ext
  · exact catalanConstant_def.symm
  · simpa using dirichletBeta_ofReal_im 2

/-- For every positive real number $\sigma > 0$, $\mathrm{Re}\,\beta(\sigma) > 0$. -/
theorem dirichletBeta_pos_of_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (dirichletBeta σ).re := by
  have hσC : 0 < (σ : ℂ).re := by simpa using hσ
  have hsum : HasSum (fun k : ℕ ↦ (dirichletBetaPairTerm σ k).re) (dirichletBeta σ).re := by
    rw [← tsum_dirichletBetaPairTerm_eq_dirichletBeta hσC]
    exact Complex.reCLM.hasSum (summable_dirichletBetaPairTerm hσC).hasSum
  have hpos_term : ∀ k : ℕ, 0 < (dirichletBetaPairTerm σ k).re := by
    intro k
    have h1 : (0 : ℝ) < 4 * k + 1 := by positivity
    have h2 : (4 * k + 1 : ℝ) < 4 * k + 3 := by linarith
    have hlt : (4 * k + 1 : ℝ) ^ σ < (4 * k + 3 : ℝ) ^ σ := Real.rpow_lt_rpow h1.le h2 hσ
    have hp1 : 0 < (4 * k + 1 : ℝ) ^ σ := Real.rpow_pos_of_pos h1 σ
    have hre : (dirichletBetaPairTerm σ k).re =
        1 / (4 * k + 1 : ℝ) ^ σ - 1 / (4 * k + 3 : ℝ) ^ σ := by
      have hcast1 : (4 * (k : ℂ) + 1) ^ (σ : ℂ) = (((4 * k + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [show (4 * (k : ℂ) + 1 : ℂ) = ((4 * k + 1 : ℝ) : ℂ) by push_cast; rfl,
          ofReal_cpow h1.le]
      have hcast2 : (4 * (k : ℂ) + 3) ^ (σ : ℂ) = (((4 * k + 3 : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [show (4 * (k : ℂ) + 3 : ℂ) = ((4 * k + 3 : ℝ) : ℂ) by push_cast; rfl,
          ofReal_cpow (by linarith : (0 : ℝ) ≤ 4 * k + 3)]
      have hcast_pair :
          (((1 / (4 * k + 1 : ℝ) ^ σ - 1 / (4 * k + 3 : ℝ) ^ σ : ℝ) : ℂ)) =
            dirichletBetaPairTerm σ k := by
        rw [dirichletBetaPairTerm_def, hcast1, hcast2]
        push_cast
        rfl
      rw [← hcast_pair, ofReal_re]
    rw [hre, sub_pos]
    exact one_div_lt_one_div_of_lt hp1 hlt
  have h0_le : (dirichletBetaPairTerm σ 0).re ≤ (dirichletBeta σ).re := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum 0 fun k _ ↦ (hpos_term k).le
  exact (hpos_term 0).trans_le h0_le

/-- For every real number $\sigma \ge 1$, $\mathrm{Re}\,\beta(\sigma) > 0$. -/
theorem dirichletBeta_pos_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) : 0 < (dirichletBeta σ).re :=
  dirichletBeta_pos_of_pos (lt_of_lt_of_le zero_lt_one hσ)

/-- For every positive real number $\sigma > 0$, `0 < dirichletBeta σ` in `ComplexOrder`. -/
theorem dirichletBeta_ofReal_pos {σ : ℝ} (hσ : 0 < σ) : 0 < dirichletBeta σ :=
  Complex.pos_iff.mpr ⟨dirichletBeta_pos_of_pos hσ, (dirichletBeta_ofReal_im σ).symm⟩

/-- Catalan's constant is strictly positive. -/
theorem catalanConstant_pos : 0 < catalanConstant :=
  dirichletBeta_pos_of_pos (by norm_num)

end LeibnizAndCatalan

section OddSpecialValues

open Complex
open scoped Nat

/-- Evaluation of the odd real Bernoulli polynomial $B_{2k+1}$ at $x = 1/4$ in terms of the even
Euler number $E_{2k}$:
$B_{2k+1}(1/4) = -\frac{2k + 1}{2^{4k + 2}} E_{2k}$ for every $k \in \mathbb{N}$. -/
theorem bernoulliFun_two_mul_add_one_eval_quarter (k : ℕ) :
    bernoulliFun (2 * k + 1) (1 / 4) =
      -((2 * k + 1 : ℝ) / (2 : ℝ) ^ (4 * k + 2)) * (eulerNumber (2 * k) : ℝ) := by
  have heuler := eulerFun_eq_bernoulliFun (2 * k) (1 / 2)
  have hhalf : bernoulliFun (2 * k + 1) (1 / 2) = 0 := by
    simpa [one_div] using bernoulliFun_eval_half_eq_zero k
  have hcast : (eulerNumber (2 * k) : ℝ) = 2 ^ (2 * k) * eulerFun (2 * k) (1 / 2) :=
    eulerNumber_cast_real (2 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat, hhalf, zero_sub,
    show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at heuler
  rw [heuler] at hcast
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * k) * (2 * (2 * (k : ℝ) + 1)⁻¹ * (-(2 ^ (2 * k + 1) *
      bernoulliFun (2 * k + 1) (1 / 4)))) =
      -((2 : ℝ) ^ (4 * k + 2)) / (2 * (k : ℝ) + 1) * bernoulliFun (2 * k + 1) (1 / 4) := by
    have h4k2 : (4 * k + 2 : ℕ) = 2 * k + (2 * k + 1) + 1 := by omega
    rw [h4k2, pow_add, pow_add, pow_one]
    field_simp [h2k1]
    ring
  rw [div_eq_mul_inv] at hcast
  rw [hpow] at hcast
  have hpow_ne : (2 : ℝ) ^ (4 * k + 2) ≠ 0 := by positivity
  rw [hcast]
  field_simp [h2k1, hpow_ne]

/-- **General positive odd-integer evaluation (real part)**: for every $k \in \mathbb{N}$,
$$\mathrm{Re}\,\beta(2k + 1) = \frac{(-1)^k\,E_{2k}\,\pi^{2k + 1}}{2^{2k + 2}\,(2k)!}.$$ -/
theorem dirichletBeta_two_mul_add_one_re (k : ℕ) :
    (dirichletBeta (2 * k + 1)).re =
      (-1 : ℝ) ^ k * (eulerNumber (2 * k) : ℝ) * Real.pi ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
    ring
  · have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsin := hasSum_one_div_nat_pow_mul_sin hk hmem
    have hsin_eq : (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k + 1) * Real.sin (2 * Real.pi * n * (1 / 4))) =
        fun n : ℕ ↦ if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n : ℝ) ^ (2 * k + 1) else 0 := by
      ext n
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hne : (m + m) % 2 ≠ 1 := by omega
        rw [ite_eq_right hne]
        have harg : 2 * Real.pi * ((m + m : ℕ) : ℝ) * (1 / 4) = (m : ℝ) * Real.pi := by
          push_cast; ring
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
      · have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [ite_eq_left hmod, hdiv]
        have harg : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * (1 / 4) =
            (m : ℝ) * Real.pi + Real.pi / 2 := by
          push_cast; ring
        rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
        ring
    rw [hsin_eq] at hsin
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b hab ↦ by
      dsimp at hab
      omega
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ 2 * m + 1) →
        (if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n : ℝ) ^ (2 * k + 1) else 0) = 0 := by
      intro n hn
      have heven : n % 2 ≠ 1 := by
        intro hodd
        refine hn ⟨n / 2, ?_⟩
        dsimp only
        omega
      simp [heven]
    have hodd_sum := (hinj.hasSum_iff hsupp).mpr hsin
    have hodd_clean : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * m + 1 : ℝ) ^ (2 * k + 1))
        ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 / (2 * k + 1)! *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k + 1))).eval (1 / 4)) := by
      refine hodd_sum.congr_fun fun m ↦ ?_
      dsimp only [Function.comp_apply]
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [hmod, hdiv]
    have hσ : (1 : ℝ) < (2 * k + 1 : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
      linarith
    have hbeta := hasSum_dirichletBeta_real hσ
    have hbeta' : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * m + 1 : ℝ) ^ (2 * k + 1))
        (dirichletBeta (2 * k + 1)).re := by
      refine hbeta.congr_fun ?_ |>.trans_eq ?_
      · intro m
        have hexp : ((2 * k + 1 : ℕ) : ℝ) = (2 * (k : ℝ) + 1) := by push_cast; rfl
        rw [← Real.rpow_natCast (2 * m + 1 : ℝ) (2 * k + 1), hexp]
      · push_cast; rfl
    have heq := hbeta'.unique hodd_clean
    have hb_eq :
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k + 1))).eval (1 / 4) =
          bernoulliFun (2 * k + 1) (1 / 4) := rfl
    rw [hb_eq, bernoulliFun_two_mul_add_one_eval_quarter] at heq
    rw [heq]
    have hfac : ((2 * k + 1)! : ℝ) = (2 * k + 1 : ℝ) * ((2 * k)! : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hfac_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (4 * k + 2) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have h2k2_ne : (2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
    rw [hfac, hpow2, mul_pow, pow_succ (-1 : ℝ) k, pow_succ (2 : ℝ) (2 * k)]
    field_simp [hfac_ne, h2k1_ne, h2k_ne, h2k2_ne]

/-- **General positive odd-integer evaluation**: for every $k \in \mathbb{N}$,
$$\beta(2k + 1) = \frac{(-1)^k\,E_{2k}\,\pi^{2k + 1}}{2^{2k + 2}\,(2k)!}.$$ -/
theorem dirichletBeta_two_mul_add_one (k : ℕ) :
    dirichletBeta (2 * k + 1) =
      (-1 : ℂ) ^ k * (eulerNumber (2 * k) : ℂ) * (Real.pi : ℂ) ^ (2 * k + 1) /
        (2 ^ (2 * k + 2) * ((2 * k).factorial : ℂ)) := by
  have hcast :
      ((-1 : ℂ) ^ k * (eulerNumber (2 * k) : ℂ) * (Real.pi : ℂ) ^ (2 * k + 1) /
          (2 ^ (2 * k + 2) * ((2 * k).factorial : ℂ))) =
        (((-1 : ℝ) ^ k * (eulerNumber (2 * k) : ℝ) * Real.pi ^ (2 * k + 1) /
          (2 ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  apply Complex.ext
  · rw [ofReal_re]
    exact dirichletBeta_two_mul_add_one_re k
  · rw [ofReal_im]
    have him := dirichletBeta_ofReal_im (2 * k + 1 : ℝ)
    push_cast at him
    exact him

/-- Concrete specialization at $s = 3$: $\beta(3) = \pi^3 / 32$. -/
theorem dirichletBeta_three : dirichletBeta 3 = (Real.pi : ℂ) ^ 3 / 32 := by
  have h := dirichletBeta_two_mul_add_one 1
  rw [Nat.cast_one, mul_one, show (2 + 1 : ℂ) = 3 by norm_num,
    show 2 * 1 = 2 by rfl, eulerNumber_two] at h
  rw [h]
  norm_num [Nat.factorial]

/-- Real part of $\beta(3)$: $\mathrm{Re}\,\beta(3) = \pi^3 / 32$. -/
theorem dirichletBeta_three_re : (dirichletBeta 3).re = Real.pi ^ 3 / 32 := by
  have h := congrArg Complex.re dirichletBeta_three
  rw [h]
  norm_cast

/-- Concrete specialization at $s = 5$: $\beta(5) = 5\pi^5 / 1536$. -/
theorem dirichletBeta_five : dirichletBeta 5 = 5 * (Real.pi : ℂ) ^ 5 / 1536 := by
  have h := dirichletBeta_two_mul_add_one 2
  rw [show (2 * ((2 : ℕ) : ℂ) + 1 : ℂ) = 5 by norm_num, show 2 * 2 = 4 by rfl,
    eulerNumber_four] at h
  rw [h]
  norm_num [Nat.factorial]

/-- Real part of $\beta(5)$: $\mathrm{Re}\,\beta(5) = 5\pi^5 / 1536$. -/
theorem dirichletBeta_five_re : (dirichletBeta 5).re = 5 * Real.pi ^ 5 / 1536 := by
  have h := congrArg Complex.re dirichletBeta_five
  rw [h]
  norm_cast

end OddSpecialValues

end PaperLib.DirichletBeta
