module

public import PaperLib.Analysis.PDE.HeatPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Widder Strip Majorants, Uniform Derivative Convergence, and Compactness

This module develops the strip convergence theory of infinite Appell–Rosenbloom–Widder
heat-polynomial expansions $\sum_{n=0}^\infty b_n v_n(x, t; a)$ (`PaperLib.PDE.heatPolySeries`) on
symmetric open time strips $\mathbb{R} \times (-t_0, t_0)$ under the sub-factorial Gaussian decay
condition (`PaperLib.PDE.IsWidderStripSeq`), following Rosenbloom–Widder (1959), Widder (1962,
1975), and Reemtsen–Kirsch (1984).

## Main declarations

- `PaperLib.PDE.IsWidderStripSeq`, `PaperLib.PDE.heatPolySeries`: Rosenbloom–Widder strip decay
  condition and infinite series (`isWidderStripSeq_def`, `isWidderStripSeq_iff`,
  `heatPolySeries_def`, `heatPolySeries_zero_coeff`, `heatPolySeries_zero_time`).
- `PaperLib.PDE.abs_heatPolynomial_div_factorial_mul_pow_le`,
  `PaperLib.PDE.factorial_le_exp_one_mul_pow`, `PaperLib.PDE.widderDerivMajorant`,
  `PaperLib.PDE.abs_mul_iteratedDeriv_heatPolynomial_le_widderDerivMajorant`,
  `PaperLib.PDE.summable_widderDerivMajorant`,
  `PaperLib.PDE.exists_summable_majorant_iteratedDeriv_heatPolynomial`: positive-ray Cauchy
  estimate, factorial bound, and summable Widder majorant on $[-R, R] \times [-T_1, T_1]$.
- `PaperLib.PDE.summable_heatPolySeries_iteratedDeriv`, `PaperLib.PDE.summable_heatPolySeries`,
  `PaperLib.PDE.iteratedDeriv_space_heatPolySeries`,
  `PaperLib.PDE.tendstoUniformlyOn_heatPolyCombo_iteratedDeriv`,
  `PaperLib.PDE.continuousOn_iteratedDeriv_heatPolySeries`,
  `PaperLib.PDE.contDiffOn_iteratedDeriv_heatPolySeries`, `PaperLib.PDE.contDiffOn_heatPolySeries`,
  `PaperLib.PDE.hasDerivAt_time_heatPolySeries`,
  `PaperLib.PDE.differentiableAt_time_heatPolySeries`,
  `PaperLib.PDE.contDiffAt_space_heatPolySeries`, `PaperLib.PDE.deriv_time_heatPolySeries_eq`:
  uniform derivative convergence, $C^\infty$ smoothness, and the 1D heat equation on the strip.
- `PaperLib.PDE.eq_of_isWidderStripSeq_of_eqOn_zero_time`,
  `PaperLib.PDE.tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff`,
  `PaperLib.PDE.exists_subseq_tendsto_of_isWidderStripSeq`,
  `PaperLib.PDE.tendsto_coeff_and_uniform_of_unique_limit`: initial-interval coefficient uniqueness,
  sequential compactness, and full-sequence convergence from subsequential uniqueness.

## References

- P. C. Rosenbloom and D. V. Widder, *Expansions in terms of heat polynomials and associated
  functions*, Trans. Amer. Math. Soc. **92** (1959), no. 2, 220–266,
  `doi:10.1090/s0002-9947-1959-0107118-2`.
- D. V. Widder, *The Heat Equation*, Academic Press, 1975.
- M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences, Springer, 2010,
  `doi:10.1007/978-1-4419-7055-8`, ISBN `9781441970541`.
- J. R. Cannon, *The One-Dimensional Heat Equation*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9781139086967`, ISBN `9780521302432`.
- R. Reemtsen and A. Kirsch, *A method for the numerical solution of the one-dimensional inverse
  Stefan problem*, Numer. Math. **45** (1984), 253–273.
* Orazbek Narbek, Samat A. Kassabek, Targyn Nauryz, *A collocation heat polynomials method for
  one-dimensional inverse Stefan problems*, arXiv:2410.19397 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.PDE

open scoped ContDiff

/-! ### 1. Widder Strip Growth Condition, Series, and Quantitative Cauchy Majorants -/

/-- Rosenbloom–Widder sub-factorial Gaussian decay condition for heat-polynomial coefficients on
the symmetric time strip $(-t_0, t_0)$:
$|b_n| \le C (e / (2 n a^2 t_0))^{n / 2}$ for all $n \ge 1$. -/
@[expose] def IsWidderStripSeq (a t₀ C : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |b n| ≤ C * (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2)

theorem isWidderStripSeq_def (a t₀ C : ℝ) (b : ℕ → ℝ) :
    IsWidderStripSeq a t₀ C b =
      (∀ n : ℕ, 1 ≤ n →
        |b n| ≤ C * (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2)) := rfl

@[grind =]
theorem isWidderStripSeq_iff (a t₀ C : ℝ) (b : ℕ → ℝ) :
    IsWidderStripSeq a t₀ C b ↔
      ∀ n : ℕ, 1 ≤ n →
        |b n| ≤ C * (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2) := Iff.rfl

/-- Infinite Appell–Rosenbloom–Widder heat-polynomial expansion
$U(x, t) = \sum_{n=0}^\infty b_n \, v_n(x, t; a)$. -/
@[expose] noncomputable def heatPolySeries (a : ℝ) (b : ℕ → ℝ) (x t : ℝ) : ℝ :=
  ∑' n : ℕ, b n * heatPolynomial a n x t

theorem heatPolySeries_def (a : ℝ) (b : ℕ → ℝ) (x t : ℝ) :
    heatPolySeries a b x t = ∑' n : ℕ, b n * heatPolynomial a n x t := rfl

@[simp, grind =]
theorem heatPolySeries_zero_coeff (a x t : ℝ) : heatPolySeries a 0 x t = 0 := by
  simp [heatPolySeries_def]

/-- At initial time $t = 0$, `heatPolySeries` reduces to $\sum_{n=0}^\infty b_n x^n$. -/
@[simp, grind =]
theorem heatPolySeries_zero_time (a : ℝ) (b : ℕ → ℝ) (x : ℝ) :
    heatPolySeries a b x 0 = ∑' n : ℕ, b n * x ^ n := by
  simp [heatPolySeries_def]

/-- **Positive-ray Cauchy estimate** for `heatPolynomial`: for every $z > 0$,
$\frac{|v_n(x, t; a)|}{n!} z^n \le \frac{v_n(|x|, |t|; a)}{n!} z^n
\le \exp(|x| z + |t| a^2 z^2)$. -/
theorem abs_heatPolynomial_div_factorial_mul_pow_le (a : ℝ) (n : ℕ) (x t : ℝ) {z : ℝ}
    (hz : 0 < z) :
    |heatPolynomial a n x t| / (n.factorial : ℝ) * z ^ n ≤
        heatPolynomial a n |x| |t| / (n.factorial : ℝ) * z ^ n ∧
      heatPolynomial a n |x| |t| / (n.factorial : ℝ) * z ^ n ≤
        Real.exp (|x| * z + |t| * a ^ 2 * z ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hle := abs_heatPolynomial_le a n x t
    gcongr
  · have hsum := hasSum_heatPolynomial_div_factorial a |x| |t| z
    rw [heatGenFun_def] at hsum
    refine le_hasSum hsum n fun j _ ↦ ?_
    have hv := heatPolynomial_nonneg a j (abs_nonneg x) (abs_nonneg t)
    positivity

/-- Elementary factorial upper bound: for $n \ge 1$, $n! \le e \, n \, (n / e)^n$. -/
theorem factorial_le_exp_one_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hratio : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ (Real.exp 1)⁻¹ := by
      have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((k + 1 : ℕ) : ℝ)) := by
        rw [show (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -1 / ((k + 1 : ℕ) : ℝ) + 1 by
          push_cast; field_simp [hk1_pos.ne']; ring]
        exact Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) h1 (k + 1)).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul, show ((k + 1 : ℕ) : ℝ) * (-1 / ((k + 1 : ℕ) : ℝ)) = -1 by
        field_simp [hk1_pos.ne'], Real.exp_neg]
    have hstep : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
        (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio
        (pow_nonneg (div_nonneg hk1_pos.le he_pos.le) (k + 1))) he_pos.le
      rwa [show Real.exp 1 * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) = (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k by
        rw [← mul_pow, show (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) =
          (k : ℝ) / Real.exp 1 by field_simp [hk1_pos.ne', he_pos.ne'], pow_succ]
        field_simp [he_pos.ne'], ← mul_assoc, mul_inv_cancel₀ he_pos.ne', one_mul] at hmul
    rw [show (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; rfl]
    exact (mul_le_mul_of_nonneg_left ih hk1_pos.le).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hstep (by positivity)))

/-- Quantitative Widder majorant on $[-R, R] \times [-T_1, T_1]$ for the $k$-th spatial derivative
of the $n$-th heat-polynomial term:
$M_{n, k}(a, t_0, T_1, R, C) = C e n (n / (2 a^2 t_0))^{k / 2} (T_1 / t_0)^{(n - k) / 2}
\exp(R \sqrt{(n - k) / (2 a^2 T_1)})$. -/
@[expose] noncomputable def widderDerivMajorant (a t₀ T₁ R C : ℝ) (k n : ℕ) : ℝ :=
  C * Real.exp 1 * (n : ℝ) * ((n : ℝ) / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) *
    (T₁ / t₀) ^ (((n - k : ℕ) : ℝ) / 2) *
    Real.exp (R * Real.sqrt (((n - k : ℕ) : ℝ) / (2 * a ^ 2 * T₁)))

theorem widderDerivMajorant_def (a t₀ T₁ R C : ℝ) (k n : ℕ) :
    widderDerivMajorant a t₀ T₁ R C k n =
      C * Real.exp 1 * (n : ℝ) * ((n : ℝ) / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) *
        (T₁ / t₀) ^ (((n - k : ℕ) : ℝ) / 2) *
        Real.exp (R * Real.sqrt (((n - k : ℕ) : ℝ) / (2 * a ^ 2 * T₁))) := rfl

@[simp]
theorem widderDerivMajorant_nonneg {a t₀ T₁ R C : ℝ} (hC : 0 ≤ C) (ha : 0 < a ^ 2)
    (hT₁ : 0 < T₁) (ht₀ : 0 < t₀) (k n : ℕ) :
    0 ≤ widderDerivMajorant a t₀ T₁ R C k n := by
  rw [widderDerivMajorant_def]
  positivity

private theorem heatPolynomial_mono_nonneg (a : ℝ) (n : ℕ) {x₁ x₂ t₁ t₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    heatPolynomial a n x₁ t₁ ≤ heatPolynomial a n x₂ t₂ := by
  have hx₂ : 0 ≤ x₂ := hx₁.trans hx
  rw [heatPolynomial_def, heatPolynomial_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hc : 0 ≤ a ^ (2 * m) * (n.factorial : ℝ) /
      ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) := by
    have ha2 : 0 ≤ a ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg a) m
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₁ hx _) hc)
    (pow_le_pow_left₀ ht₁ ht _) (pow_nonneg ht₁ m) (by positivity)

/-- **Quantitative Widder majorant bound** on $[-R, R] \times [-T_1, T_1]$: for $a \neq 0$,
$0 < T_1 < t_0$, $R \ge 0$, $C \ge 0$, `IsWidderStripSeq a t₀ C b`, and $n \ge k + 1$,
$|b_n \, \partial_x^k v_n(x, t; a)| \le M_{n, k}(a, t_0, T_1, R, C)$ whenever $|x| \le R$ and
$|t| \le T_1$. -/
theorem abs_mul_iteratedDeriv_heatPolynomial_le_widderDerivMajorant
    {a t₀ T₁ R C x t : ℝ} {b : ℕ → ℝ} {k n : ℕ}
    (ha : a ≠ 0) (hT₁ : 0 < T₁) (ht₀ : T₁ < t₀) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : IsWidderStripSeq a t₀ C b) (hn : k + 1 ≤ n) (hx : |x| ≤ R) (ht : |t| ≤ T₁) :
    |b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x| ≤
      widderDerivMajorant a t₀ T₁ R C k n := by
  set m : ℕ := n - k
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ht₀_pos : 0 < t₀ := hT₁.trans ht₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set z : ℝ := Real.sqrt ((m : ℝ) / (2 * a ^ 2 * T₁)) with hz_def
  have hz_arg_pos : 0 < (m : ℝ) / (2 * a ^ 2 * T₁) := by positivity
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hz_arg_pos
  have hcauchy : |heatPolynomial a m x t| / (m.factorial : ℝ) ≤
      (Real.exp 1 * (2 * a ^ 2 * T₁) / (m : ℝ)) ^ ((m : ℝ) / 2) * Real.exp (R * z) := by
    have hv_le : |heatPolynomial a m x t| ≤ heatPolynomial a m R T₁ :=
      (abs_heatPolynomial_le a m x t).trans
        (heatPolynomial_mono_nonneg a m (abs_nonneg x) hx (abs_nonneg t) ht)
    have hc := (abs_heatPolynomial_div_factorial_mul_pow_le a m R T₁ hz_pos).2
    rw [abs_of_nonneg hR, abs_of_nonneg hT₁.le] at hc
    have h_mul : |heatPolynomial a m x t| / (m.factorial : ℝ) * z ^ m ≤
        Real.exp ((m : ℝ) / 2) * Real.exp (R * z) := by
      have h1 : |heatPolynomial a m x t| / (m.factorial : ℝ) * z ^ m ≤
          heatPolynomial a m R T₁ / (m.factorial : ℝ) * z ^ m := by gcongr
      refine h1.trans (hc.trans (le_of_eq ?_))
      rw [Real.sq_sqrt hz_arg_pos.le, show T₁ * a ^ 2 * ((m : ℝ) / (2 * a ^ 2 * T₁)) = (m : ℝ) / 2
        by field_simp [ha2.ne', hT₁.ne'], add_comm, Real.exp_add]
    have hzm_pos : 0 < z ^ m := pow_pos hz_pos m
    have hzm_eq : (z ^ m)⁻¹ = ((2 * a ^ 2 * T₁) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
      have h1 : z ^ m = ((m : ℝ) / (2 * a ^ 2 * T₁)) ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_natCast z m, hz_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hz_arg_pos.le]
        ring_nf
      rw [h1, ← Real.inv_rpow hz_arg_pos.le, inv_div]
    have h_div := mul_le_mul_of_nonneg_right h_mul (inv_nonneg.mpr hzm_pos.le)
    rw [mul_inv_cancel_right₀ hzm_pos.ne'] at h_div
    refine h_div.trans (le_of_eq ?_)
    rw [hzm_eq, ← Real.exp_one_rpow ((m : ℝ) / 2)]
    have hcomb : (Real.exp 1) ^ ((m : ℝ) / 2) * ((2 * a ^ 2 * T₁) / (m : ℝ)) ^ ((m : ℝ) / 2) =
        (Real.exp 1 * (2 * a ^ 2 * T₁) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
      rw [← Real.mul_rpow he_pos.le (by positivity), ← mul_div_assoc]
    linear_combination Real.exp (R * z) * hcomb
  rw [iteratedDeriv_space_heatPolynomial_of_le a hkn x t, abs_mul, abs_mul, abs_div,
    Nat.abs_cast, Nat.abs_cast, show |b n| * ((n.factorial : ℝ) / (m.factorial : ℝ) *
      |heatPolynomial a m x t|) = |b n| * (n.factorial : ℝ) *
      (|heatPolynomial a m x t| / (m.factorial : ℝ)) by ring, widderDerivMajorant_def]
  let P₁ : ℝ := (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2)
  let P₂ : ℝ := ((n : ℝ) / Real.exp 1) ^ n
  let P₃ : ℝ := (Real.exp 1 * (2 * a ^ 2 * T₁) / (m : ℝ)) ^ ((m : ℝ) / 2)
  have hP₁_nn : 0 ≤ P₁ := Real.rpow_nonneg (by positivity) _
  have h12 : |b n| * (n.factorial : ℝ) ≤ (C * P₁) * (Real.exp 1 * (n : ℝ) * P₂) :=
    mul_le_mul ((isWidderStripSeq_iff a t₀ C b).mp hb n hn1) (factorial_le_exp_one_mul_pow hn1)
      (Nat.cast_nonneg _) (mul_nonneg hC hP₁_nn)
  have hprod1 : |b n| * (n.factorial : ℝ) * (|heatPolynomial a m x t| / (m.factorial : ℝ)) ≤
      (C * Real.exp 1 * (n : ℝ) * Real.exp (R * z)) * (P₁ * P₂ * P₃) := by
    refine (mul_le_mul h12 hcauchy (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hpow_n : P₂ = (((n : ℝ) / Real.exp 1) ^ 2) ^ ((n : ℝ) / 2) := by
    dsimp [P₂]; rw [← Real.rpow_natCast ((n : ℝ) / Real.exp 1) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]; congr 1; ring
  have hcomb_n : P₁ * P₂ = ((n : ℝ) / (2 * Real.exp 1 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) *
      ((n : ℝ) / (2 * Real.exp 1 * a ^ 2 * t₀)) ^ ((m : ℝ) / 2) := by
    dsimp [P₁]; rw [hpow_n, ← Real.mul_rpow (by positivity) (by positivity),
      show Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀) * ((n : ℝ) / Real.exp 1) ^ 2 =
        (n : ℝ) / (2 * Real.exp 1 * a ^ 2 * t₀) by
        field_simp [hn_pos.ne', he_pos.ne', ha2.ne', ht₀_pos.ne'],
      show (n : ℝ) / 2 = (k : ℝ) / 2 + (m : ℝ) / 2 by
        rw [show (n : ℝ) = (k : ℝ) + (m : ℝ) by exact_mod_cast (Nat.add_sub_of_le hkn).symm,
          add_div],
      Real.rpow_add (by positivity)]
  have hcomb_m : ((n : ℝ) / (2 * Real.exp 1 * a ^ 2 * t₀)) ^ ((m : ℝ) / 2) * P₃ =
      ((n : ℝ) / (m : ℝ)) ^ ((m : ℝ) / 2) * (T₁ / t₀) ^ ((m : ℝ) / 2) := by
    dsimp [P₃]; rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hm_pos.ne', he_pos.ne', ha2.ne', ht₀_pos.ne']
  have hnm_exp : ((n : ℝ) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ (Real.exp 1) ^ ((k : ℝ) / 2) := by
    have h1 : (n : ℝ) / (m : ℝ) ≤ Real.exp ((k : ℝ) / (m : ℝ)) := by
      rw [show (n : ℝ) = (k : ℝ) + (m : ℝ) by exact_mod_cast (Nat.add_sub_of_le hkn).symm,
        add_div, div_self hm_pos.ne']
      exact Real.add_one_le_exp _
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans (le_of_eq ?_)
    rw [← Real.exp_mul, show (k : ℝ) / (m : ℝ) * ((m : ℝ) / 2) = (k : ℝ) / 2 by
      field_simp [hm_pos.ne'], Real.exp_one_rpow]
  have hk_split : ((n : ℝ) / (2 * Real.exp 1 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) *
      (Real.exp 1) ^ ((k : ℝ) / 2) = ((n : ℝ) / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) he_pos.le]
    congr 1; field_simp [he_pos.ne', ha2.ne', ht₀_pos.ne']
  have hcore : P₁ * P₂ * P₃ ≤
      ((n : ℝ) / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) * (T₁ / t₀) ^ ((m : ℝ) / 2) := by
    rw [hcomb_n, mul_assoc, hcomb_m, ← hk_split]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnm_exp (by positivity))
      (by positivity)).trans (le_of_eq (by ring))
  exact hprod1.trans ((mul_le_mul_of_nonneg_left hcore (by positivity)).trans (le_of_eq (by ring)))

/-- Summability of the tail $m \mapsto M_{m + k + 1, k}(a, t_0, T_1, R, C)$ for $a \neq 0$ and
$0 < T_1 < t_0$. -/
theorem summable_widderDerivMajorant {a t₀ T₁ R C : ℝ} (ha : a ≠ 0) (hT₁ : 0 < T₁)
    (ht₀ : T₁ < t₀) (hR : 0 ≤ R) (hC : 0 ≤ C) (k : ℕ) :
    Summable (fun m : ℕ ↦ widderDerivMajorant a t₀ T₁ R C k (m + k + 1)) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ht₀_pos : 0 < t₀ := hT₁.trans ht₀
  have hquot_pos : 0 < T₁ / t₀ := div_pos hT₁ ht₀_pos
  have hquot_lt : T₁ / t₀ < 1 := (div_lt_one ht₀_pos).mpr ht₀
  set q : ℝ := Real.sqrt (T₁ / t₀) with hq_def
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hquot_pos
  have hq_lt : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hquot_pos.le hquot_lt
  set r : ℝ := (q + 1) / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  have hqr : q < r := by linarith
  have hr_lt : r < 1 := by linarith
  set δ : ℝ := Real.log (r / q)
  have hδ_pos : 0 < δ := Real.log_pos ((one_lt_div hq_pos).mpr hqr)
  set K₀ : ℝ := R ^ 2 / (8 * δ * a ^ 2 * T₁) with hK₀_def
  set A : ℝ := C * Real.exp 1 * (1 / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) * Real.exp K₀ *
      (r ^ k)⁻¹ with hA_def
  have hshifted : Summable
      (fun m : ℕ ↦ A * ((((m + k + 1 : ℕ) : ℝ) ^ (k + 1)) * r ^ (m + k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr ((summable_pow_mul_geometric_of_norm_lt_one (k + 1)
      (by rwa [Real.norm_of_nonneg hr_pos.le])).mul_left A)
  refine Summable.of_nonneg_of_le
    (fun m ↦ widderDerivMajorant_nonneg hC ha2 hT₁ ht₀_pos k (m + k + 1)) (fun m ↦ ?_) hshifted
  set n : ℕ := m + k + 1
  set j : ℕ := m + 1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_n : ((n : ℝ) / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) ≤
      (1 / (2 * a ^ 2 * t₀)) ^ ((k : ℝ) / 2) * (n : ℝ) ^ k := by
    rw [div_eq_mul_one_div (n : ℝ), mul_comm (n : ℝ),
      Real.mul_rpow (by positivity) (by positivity)]
    have hnk : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast (n : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    gcongr
  have hexp_q : (T₁ / t₀) ^ (((n - k : ℕ) : ℝ) / 2) *
      Real.exp (R * Real.sqrt (((n - k : ℕ) : ℝ) / (2 * a ^ 2 * T₁))) ≤
      Real.exp K₀ * r ^ j := by
    rw [show n - k = j by omega]
    have hqj : (T₁ / t₀) ^ ((j : ℝ) / 2) = q ^ j := by
      rw [← Real.rpow_natCast q j, hq_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hquot_pos.le]; ring_nf
    have hamgm : R * Real.sqrt ((j : ℝ) / (2 * a ^ 2 * T₁)) ≤ δ * (j : ℝ) + K₀ := by
      rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
      set w : ℝ := Real.sqrt (R ^ 2 * ((j : ℝ) / (2 * a ^ 2 * T₁)))
      have hrhs_nn : 0 ≤ δ * (j : ℝ) + K₀ := by positivity
      have hw_sq : w ^ 2 = 4 * (δ * (j : ℝ)) * K₀ := by
        rw [Real.sq_sqrt (by positivity), hK₀_def]; field_simp [hδ_pos.ne', ha2.ne', hT₁.ne']; ring
      nlinarith [sq_nonneg (δ * (j : ℝ) - K₀)]
    have hexp_le : Real.exp (R * Real.sqrt ((j : ℝ) / (2 * a ^ 2 * T₁))) ≤
        Real.exp K₀ * (r / q) ^ j :=
      (Real.exp_le_exp.mpr hamgm).trans (le_of_eq (by rw [add_comm, Real.exp_add, mul_comm δ,
        Real.exp_natCast_mul, Real.exp_log (div_pos hr_pos hq_pos)]))
    rw [hqj]
    exact (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hq_pos.le j)).trans
      (le_of_eq (by rw [← mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hq_pos.ne']))
  rw [widderDerivMajorant_def, mul_assoc (C * Real.exp 1 * (n : ℝ) * _)]
  have hr_split : r ^ j = (r ^ k)⁻¹ * r ^ n := by
    rw [show n = k + j by omega, pow_add r k j, inv_mul_cancel_left₀ (pow_ne_zero k hr_pos.ne')]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow_n (by positivity)) hexp_q
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [hr_split, hA_def, pow_succ (n : ℝ) k]; ring

private theorem exists_uniform_widder_majorant {a t₀ T₁ R C₀ C : ℝ}
    (ha : a ≠ 0) (hT₁ : 0 < T₁) (ht₀ : T₁ < t₀) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (k : ℕ) :
    ∃ W : ℕ → ℝ, Summable W ∧ (∀ n : ℕ, 0 ≤ W n) ∧
      ∀ (c : ℕ → ℝ), |c 0| ≤ C₀ → IsWidderStripSeq a t₀ C c →
        ∀ n : ℕ, ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁,
          |c n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1| ≤ W n := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ht₀_pos : 0 < t₀ := hT₁.trans ht₀
  let B : ℕ → ℝ := fun n ↦
    if n = 0 then C₀
    else C * (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2)
  let W : ℕ → ℝ := fun n ↦
    if n < k then 0
    else if n = k then B k * (k.factorial : ℝ)
    else widderDerivMajorant a t₀ T₁ R C k n
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [← summable_nat_add_iff (k + 1)]
    refine (summable_widderDerivMajorant ha hT₁ ht₀ hR hC k).congr fun m ↦ ?_
    dsimp [W]; rw [show m + (k + 1) = m + k + 1 by omega]
    have h1 : ¬ m + k + 1 < k := by omega
    have h2 : ¬ m + k + 1 = k := by omega
    simp only [h1, h2, ↓reduceIte]
  · intro n; dsimp [W]; split_ifs with hlt heq
    · exact le_rfl
    · refine mul_nonneg (by dsimp [B]; split_ifs; exacts [hC₀, mul_nonneg hC (Real.rpow_nonneg
        (by positivity) _)]) (Nat.cast_nonneg _)
    · exact widderDerivMajorant_nonneg hC ha2 hT₁ ht₀_pos k n
  · intro c hc0 hc n p hp; dsimp [W]; split_ifs with hlt heq
    · rw [iteratedDeriv_space_heatPolynomial_of_lt a hlt p.1 p.2, mul_zero, abs_zero]
    · rw [heq, iteratedDeriv_space_heatPolynomial_of_le a le_rfl p.1 p.2]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, heatPolynomial_zero,
        mul_one, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      dsimp [B]; split_ifs with hk0
      · rw [hk0]; exact hc0
      · exact (isWidderStripSeq_iff a t₀ C c).mp hc k (by omega)
    · exact abs_mul_iteratedDeriv_heatPolynomial_le_widderDerivMajorant ha hT₁ ht₀ hR hC hc
        (by omega) (abs_le.mpr hp.1) (abs_le.mpr hp.2)

/-- Existence of a summable uniform majorant on $[-R, R] \times [-T_1, T_1]$ for all terms
$n \mapsto b_n \partial_x^k v_n(x, t; a)$ of a Widder series. -/
theorem exists_summable_majorant_iteratedDeriv_heatPolynomial
    {a t₀ T₁ R C : ℝ} {b : ℕ → ℝ} (ha : a ≠ 0) (hT₁ : 0 < T₁) (ht₀ : T₁ < t₀)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b) (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ n : ℕ, ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-T₁) T₁,
        |b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x| ≤ M n := by
  obtain ⟨M, hM_sum, _, hM_le⟩ :=
    exists_uniform_widder_majorant ha hT₁ ht₀ hR (abs_nonneg (b 0)) hC k
  exact ⟨M, hM_sum, fun n x hx t ht ↦ hM_le b le_rfl hb n (x, t) ⟨hx, ht⟩⟩

/-! ### 2. Uniform Derivative Convergence, Caloric Regularity, and Initial Uniqueness -/

/-- Pointwise summability of the $k$-th differentiated Widder heat-polynomial series at every point
$(x, t) \in \mathbb{R} \times (-t_0, t_0)$. -/
theorem summable_heatPolySeries_iteratedDeriv {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) (k : ℕ) :
    Summable (fun n : ℕ ↦ b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x) := by
  have h_abs_t : |t| < t₀ := abs_lt.mpr ht
  set T₁ : ℝ := (|t| + t₀) / 2 with hT₁_def
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₁_lt : T₁ < t₀ := by linarith
  obtain ⟨M, hM_sum, hM_le⟩ :=
    exists_summable_majorant_iteratedDeriv_heatPolynomial ha hT₁_pos hT₁_lt (abs_nonneg x) hC hb k
  refine hM_sum.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact hM_le n x (abs_le.mp le_rfl) t (abs_le.mp (by linarith))

/-- Pointwise summability of the Widder heat-polynomial series $\sum_{n=0}^\infty b_n v_n(x, t; a)$
at every $(x, t) \in \mathbb{R} \times (-t_0, t_0)$. -/
theorem summable_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    Summable (fun n : ℕ ↦ b n * heatPolynomial a n x t) := by
  simpa using summable_heatPolySeries_iteratedDeriv ha ht₀ hC hb x ht 0

private theorem contDiff_iteratedDeriv_space_heatPolynomial (a : ℝ) (n k : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1) := by
  by_cases hkn : k ≤ n
  · have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1) =
        fun p : ℝ × ℝ ↦
          ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * heatPolynomial a (n - k) p.1 p.2 :=
      funext fun p ↦ iteratedDeriv_space_heatPolynomial_of_le a hkn p.1 p.2
    rw [heq]; exact contDiff_const.mul (contDiff_heatPolynomial a (n - k))
  · have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1) =
        fun _ ↦ 0 :=
      funext fun p ↦ iteratedDeriv_space_heatPolynomial_of_lt a (by omega) p.1 p.2
    rw [heq]; exact contDiff_const

private theorem hasDerivAt_iteratedDeriv_space_heatPolynomial (a : ℝ) (n k : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ iteratedDeriv k (fun z ↦ heatPolynomial a n z t) y)
      (iteratedDeriv (k + 1) (fun z ↦ heatPolynomial a n z t) x) x := by
  have hcd : ContDiff ℝ ⊤ (fun y ↦ heatPolynomial a n y t) :=
    (contDiff_heatPolynomial a n).comp (contDiff_prodMk_left t)
  rw [iteratedDeriv_succ]
  exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableAt.hasDerivAt

/-- Term-by-term spatial differentiation of `heatPolySeries` on $\mathbb{R} \times (-t_0, t_0)$:
$\partial_x^k U(x, t) = \sum_{n=0}^\infty b_n \, \partial_x^k v_n(x, t; a)$. -/
theorem iteratedDeriv_space_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) (k : ℕ) :
    iteratedDeriv k (fun y ↦ heatPolySeries a b y t) x =
      ∑' n : ℕ, b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x := by
  induction k generalizing x with
  | zero => simp [heatPolySeries_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y ↦ heatPolySeries a b y t) =
      fun y ↦ ∑' n : ℕ, b n * iteratedDeriv k (fun z ↦ heatPolynomial a n z t) y from
        funext fun y ↦ ih y]
    set R : ℝ := |x| + 1
    have hR_pos : 0 < R := by positivity
    have hx_mem : x ∈ Set.Ioo (-R) R :=
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h_abs_t : |t| < t₀ := abs_lt.mpr ht
    set T₁ : ℝ := (|t| + t₀) / 2 with hT₁_def
    have hT₁_pos : 0 < T₁ := by positivity
    have hT₁_lt : T₁ < t₀ := by linarith
    have ht_mem : t ∈ Set.Icc (-T₁) T₁ := abs_le.mp (by linarith)
    obtain ⟨M, hM_sum, hM_le⟩ :=
      exists_summable_majorant_iteratedDeriv_heatPolynomial ha hT₁_pos hT₁_lt hR_pos.le hC hb
        (k + 1)
    exact (hasDerivAt_tsum_of_isPreconnected hM_sum isOpen_Ioo isPreconnected_Ioo
      (g := fun n y ↦ b n * iteratedDeriv k (fun z ↦ heatPolynomial a n z t) y)
      (g' := fun n y ↦ b n * iteratedDeriv (k + 1) (fun z ↦ heatPolynomial a n z t) y)
      (fun n y _ ↦ (hasDerivAt_iteratedDeriv_space_heatPolynomial a n k y t).const_mul (b n))
      (fun n y hy ↦ by
        rw [Real.norm_eq_abs]; exact hM_le n y (Set.Ioo_subset_Icc_self hy) t ht_mem)
      hx_mem (summable_heatPolySeries_iteratedDeriv ha ht₀ hC hb x ht k) hx_mem).deriv

/-- **Uniform derivative convergence on compact sub-rectangles**: for $0 \le R$, $0 < T_1 < t_0$,
and $k \in \mathbb{N}$, $\partial_x^k P_N(x, t; a, b)$ converges uniformly on
$[-R, R] \times [-T_1, T_1]$ to $\partial_x^k U(x, t)$ as $N \to \infty$. -/
theorem tendstoUniformlyOn_heatPolyCombo_iteratedDeriv {a t₀ T₁ R C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (hR : 0 ≤ R) (hT₁ : 0 < T₁) (ht₀ : T₁ < t₀) (hC : 0 ≤ C)
    (hb : IsWidderStripSeq a t₀ C b) (k : ℕ) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ heatPolyCombo a N b y p.2) p.1)
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁) := by
  have ht₀_pos : 0 < t₀ := hT₁.trans ht₀
  obtain ⟨M, hM_sum, hM_le⟩ :=
    exists_summable_majorant_iteratedDeriv_heatPolynomial ha hT₁ ht₀ hR hC hb k
  have hunif_nat := tendstoUniformlyOn_tsum_nat hM_sum
    (f := fun n (p : ℝ × ℝ) ↦ b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1)
    (s := Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁)
    (fun n p hp ↦ by rw [Real.norm_eq_abs]; exact hM_le n p.1 hp.1 p.2 hp.2)
  have hunif_succ : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦
        ∑ n ∈ Finset.range (N + 1), b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1)
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1)
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁) :=
    fun u hu ↦ (Filter.tendsto_add_atTop_nat 1).eventually (hunif_nat u hu)
  rw [show (fun N (p : ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ heatPolyCombo a N b y p.2) p.1) =
    fun N (p : ℝ × ℝ) ↦
      ∑ n ∈ Finset.range (N + 1), b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1 from
        funext fun N ↦ funext fun p ↦ iteratedDeriv_space_heatPolyCombo a N b k p.1 p.2]
  exact hunif_succ.congr_right fun p hp ↦ (iteratedDeriv_space_heatPolySeries ha ht₀_pos hC hb p.1
    ⟨lt_of_lt_of_le (neg_lt_neg ht₀) hp.2.1, lt_of_le_of_lt hp.2.2 ht₀⟩ k).symm

private theorem hasFDerivAt_of_differentiableAt_prod {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    HasFDerivAt F (deriv (fun y ↦ F (y, p.2)) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv (fun τ ↦ F (p.1, τ)) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hf := hF.hasFDerivAt
  have hx : HasDerivAt (fun y ↦ F (y, p.2)) (fderiv ℝ F p (1, 0)) p.1 :=
    hf.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  have ht : HasDerivAt (fun τ ↦ F (p.1, τ)) (fderiv ℝ F p (0, 1)) p.2 :=
    hf.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  have hL : deriv (fun y ↦ F (y, p.2)) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv (fun τ ↦ F (p.1, τ)) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ = fderiv ℝ F p := by
    ext
    · simp [hx.deriv]
    · simp [ht.deriv]
  rwa [hL]

private theorem deriv_time_iteratedDeriv_space_heatPolynomial (a : ℝ) (n k : ℕ) (x t : ℝ) :
    deriv (fun τ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y τ) x) t =
      a ^ 2 * iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y t) x := by
  by_cases hkn : k ≤ n
  · have hsplit : iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y t) x =
        ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) *
          iteratedDeriv 2 (fun y ↦ heatPolynomial a (n - k) y t) x := by
      rw [show k + 2 = 2 + k by omega, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate,
        show iteratedDeriv k (fun y ↦ heatPolynomial a n y t) =
          fun y ↦ ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * heatPolynomial a (n - k) y t from
            funext fun y ↦ iteratedDeriv_space_heatPolynomial_of_le a hkn y t,
        iteratedDeriv_const_mul_field]
    rw [show (fun τ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y τ) x) =
      fun τ ↦ ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * heatPolynomial a (n - k) x τ from
        funext fun τ ↦ iteratedDeriv_space_heatPolynomial_of_le a hkn x τ,
      deriv_const_mul_field, deriv_time_heatPolynomial_eq, hsplit]; ring
  · rw [show (fun τ ↦ iteratedDeriv k (fun y ↦ heatPolynomial a n y τ) x) = fun _ ↦ 0 from
      funext fun τ ↦ iteratedDeriv_space_heatPolynomial_of_lt a (by omega) x τ,
      deriv_const, iteratedDeriv_space_heatPolynomial_of_lt a (by omega) x t, mul_zero]

private theorem hasFDerivAt_term_heatPolynomial (a : ℝ) (b : ℕ → ℝ) (n k : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y q.2) q.1)
      ((b n * iteratedDeriv (k + 1) (fun y ↦ heatPolynomial a n y p.2) p.1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a ^ 2 * (b n * iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y p.2) p.1)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hdiff : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y q.2) q.1) p :=
    ((contDiff_const.mul (contDiff_iteratedDeriv_space_heatPolynomial a n k)).differentiable
      (by simp)).differentiableAt
  have hf := hasFDerivAt_of_differentiableAt_prod hdiff
  rwa [((hasDerivAt_iteratedDeriv_space_heatPolynomial a n k p.1 p.2).const_mul (b n)).deriv,
    deriv_const_mul_field, deriv_time_iteratedDeriv_space_heatPolynomial,
    show b n * (a ^ 2 * iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y p.2) p.1) =
      a ^ 2 * (b n * iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y p.2) p.1) by ring] at hf

private theorem hasFDerivAt_iteratedDeriv_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ Set.univ ×ˢ Set.Ioo (-t₀) t₀) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y q.2) q.1)
      ((iteratedDeriv (k + 1) (fun y ↦ heatPolySeries a b y p.2) p.1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a ^ 2 * iteratedDeriv (k + 2) (fun y ↦ heatPolySeries a b y p.2) p.1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  set R : ℝ := |p.1| + 1
  have hR_pos : 0 < R := by positivity
  have h_abs_t : |p.2| < t₀ := abs_lt.mpr hp.2
  set T₁ : ℝ := (|p.2| + t₀) / 2 with hT₁_def
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₁_lt : T₁ < t₀ := by linarith
  have hp_mem : p ∈ Set.Ioo (-R) R ×ˢ Set.Ioo (-T₁) T₁ :=
    ⟨⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩, abs_lt.mp (by linarith)⟩
  obtain ⟨M₁, hM₁_sum, hM₁_le⟩ :=
    exists_summable_majorant_iteratedDeriv_heatPolynomial ha hT₁_pos hT₁_lt hR_pos.le hC hb (k + 1)
  obtain ⟨M₂, hM₂_sum, hM₂_le⟩ :=
    exists_summable_majorant_iteratedDeriv_heatPolynomial ha hT₁_pos hT₁_lt hR_pos.le hC hb (k + 2)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hbound_sum : Summable (fun n : ℕ ↦ M₁ n * ‖L₁‖ + a ^ 2 * M₂ n * ‖L₂‖) :=
    (hM₁_sum.mul_right ‖L₁‖).add ((hM₂_sum.mul_left (a ^ 2)).mul_right ‖L₂‖)
  have hf_tsum := hasFDerivAt_tsum_of_isPreconnected hbound_sum (isOpen_Ioo.prod isOpen_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (f := fun n (q : ℝ × ℝ) ↦ b n * iteratedDeriv k (fun y ↦ heatPolynomial a n y q.2) q.1)
    (f' := fun n (q : ℝ × ℝ) ↦
      (b n * iteratedDeriv (k + 1) (fun y ↦ heatPolynomial a n y q.2) q.1) • L₁ +
        (a ^ 2 * (b n * iteratedDeriv (k + 2) (fun y ↦ heatPolynomial a n y q.2) q.1)) • L₂)
    (fun n q _ ↦ hasFDerivAt_term_heatPolynomial a b n k q)
    (fun n q hq ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (a ^ 2),
        abs_of_nonneg (sq_nonneg a)]
      have h1 := mul_le_mul_of_nonneg_right
        (hM₁_le n q.1 (Set.Ioo_subset_Icc_self hq.1) q.2 (Set.Ioo_subset_Icc_self hq.2))
        (norm_nonneg L₁)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hM₂_le n q.1 (Set.Ioo_subset_Icc_self hq.1) q.2 (Set.Ioo_subset_Icc_self hq.2))
        (sq_nonneg a)) (norm_nonneg L₂)
      linarith)
    hp_mem (summable_heatPolySeries_iteratedDeriv ha ht₀ hC hb p.1 hp.2 k) hp_mem
  have hsum1 := summable_heatPolySeries_iteratedDeriv ha ht₀ hC hb p.1 hp.2 (k + 1)
  have hsum2 := (summable_heatPolySeries_iteratedDeriv ha ht₀ hC hb p.1 hp.2 (k + 2)).mul_left
    (a ^ 2)
  rw [(hsum1.smul_const L₁).tsum_add (hsum2.smul_const L₂), hsum1.tsum_smul_const L₁,
    hsum2.tsum_smul_const L₂, tsum_mul_left,
    ← iteratedDeriv_space_heatPolySeries ha ht₀ hC hb p.1 hp.2 (k + 1),
    ← iteratedDeriv_space_heatPolySeries ha ht₀ hC hb p.1 hp.2 (k + 2)] at hf_tsum
  refine hf_tsum.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hp] with q hq
  exact iteratedDeriv_space_heatPolySeries ha ht₀ hC hb q.1 hq.2 k

/-- Joint continuity on $\mathbb{R} \times (-t_0, t_0)$ of every iterated spatial derivative
$(x, t) \mapsto \partial_x^k U(x, t)$ of a Widder heat-polynomial series. -/
theorem continuousOn_iteratedDeriv_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
      (Set.univ ×ˢ Set.Ioo (-t₀) t₀) :=
  fun _ hp ↦
    (hasFDerivAt_iteratedDeriv_heatPolySeries ha ht₀ hC hb k hp).continuousAt.continuousWithinAt

/-- Joint $C^\infty$ smoothness on $\mathbb{R} \times (-t_0, t_0)$ of every iterated spatial
derivative $(x, t) \mapsto \partial_x^k U(x, t)$ of a Widder heat-polynomial series. -/
theorem contDiffOn_iteratedDeriv_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
      (Set.univ ×ˢ Set.Ioo (-t₀) t₀) := by
  set S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-t₀) t₀
  have hS_open : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hnat : ∀ (m k : ℕ), ContDiffOn ℝ m
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1) S := by
    intro m
    induction m with
    | zero =>
      exact fun j ↦ contDiffOn_zero.mpr (continuousOn_iteratedDeriv_heatPolySeries ha ht₀ hC hb j)
    | succ m ih =>
      intro j
      rw [show (((m + 1 : ℕ) : ℕ∞ω)) = (m : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_fderiv_of_isOpen hS_open]
      refine ⟨fun _ hp ↦ (hasFDerivAt_iteratedDeriv_heatPolySeries ha ht₀ hC hb j
        hp).differentiableAt.differentiableWithinAt, by simp, contDiffOn_clm_apply.mpr fun v ↦ ?_⟩
      refine (((ih (j + 1)).mul (contDiffOn_const (c := v.1))).add
        (((contDiffOn_const (c := a ^ 2)).mul (ih (j + 2))).mul
          (contDiffOn_const (c := v.2)))).congr fun p hp ↦ ?_
      rw [(hasFDerivAt_iteratedDeriv_heatPolySeries ha ht₀ hC hb j hp).fderiv]; simp [mul_comm]
  exact contDiffOn_infty.mpr fun m ↦ hnat m k

/-- **Joint $C^\infty$ smoothness** of `heatPolySeries` on $\mathbb{R} \times (-t_0, t_0)$. -/
theorem contDiffOn_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatPolySeries a b p.1 p.2)
      (Set.univ ×ˢ Set.Ioo (-t₀) t₀) := by
  simpa using contDiffOn_iteratedDeriv_heatPolySeries ha ht₀ hC hb 0

private theorem contDiff_space_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    ContDiff ℝ ∞ (fun y ↦ heatPolySeries a b y t) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_heatPolySeries ha ht₀ hC hb).comp
    (contDiff_prodMk_left (n := ∞) t).contDiffOn (fun y _ ↦ ⟨Set.mem_univ y, ht⟩)

/-- Time `HasDerivAt` of `heatPolySeries` on $\mathbb{R} \times (-t_0, t_0)$:
$\partial_t U(x, t) = a^2 \partial_{xx} U(x, t)$. -/
theorem hasDerivAt_time_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    HasDerivAt (fun τ ↦ heatPolySeries a b x τ)
      (a ^ 2 * iteratedDeriv 2 (fun y ↦ heatPolySeries a b y t) x) t := by
  have hf := hasFDerivAt_iteratedDeriv_heatPolySeries ha ht₀ hC hb 0
    (p := (x, t)) ⟨Set.mem_univ x, ht⟩
  have hcomp := hf.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
  exact hcomp.congr_deriv (by simp)

/-- Time differentiability of `heatPolySeries` at every
$(x, t) \in \mathbb{R} \times (-t_0, t_0)$. -/
theorem differentiableAt_time_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    DifferentiableAt ℝ (fun τ ↦ heatPolySeries a b x τ) t :=
  (hasDerivAt_time_heatPolySeries ha ht₀ hC hb x ht).differentiableAt

/-- Spatial $C^2$ regularity of `heatPolySeries` at every
$(x, t) \in \mathbb{R} \times (-t_0, t_0)$. -/
theorem contDiffAt_space_heatPolySeries {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    ContDiffAt ℝ 2 (fun y ↦ heatPolySeries a b y t) x :=
  ((contDiff_space_heatPolySeries ha ht₀ hC hb ht).of_le (by simp)).contDiffAt

/-- **Caloric PDE for Widder heat-polynomial series**: on $\mathbb{R} \times (-t_0, t_0)$,
$\partial_t U(x, t) = a^2 \, \partial_{xx} U(x, t)$. -/
theorem deriv_time_heatPolySeries_eq {a t₀ C : ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hb : IsWidderStripSeq a t₀ C b)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-t₀) t₀) :
    deriv (fun τ ↦ heatPolySeries a b x τ) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatPolySeries a b y t) x :=
  (hasDerivAt_time_heatPolySeries ha ht₀ hC hb x ht).deriv

/-- **Coefficient uniqueness from a non-degenerate initial interval**: if two Widder strip
sequences $b_1, b_2$ yield identical initial values $U_1(x, 0) = U_2(x, 0)$ on $[0, s_0]$ with
$s_0 > 0$, then $b_1 = b_2$. -/
theorem eq_of_isWidderStripSeq_of_eqOn_zero_time {a t₀ C₁ C₂ s₀ : ℝ} {b₁ b₂ : ℕ → ℝ}
    (ha : a ≠ 0) (ht₀ : 0 < t₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : IsWidderStripSeq a t₀ C₁ b₁) (hb₂ : IsWidderStripSeq a t₀ C₂ b₂)
    (hs₀ : 0 < s₀)
    (heq : ∀ x ∈ Set.Icc 0 s₀, heatPolySeries a b₁ x 0 = heatPolySeries a b₂ x 0) :
    b₁ = b₂ := by
  let d : ℕ → ℝ := fun n ↦ b₁ n - b₂ n
  have hC : 0 ≤ C₁ + C₂ := add_nonneg hC₁ hC₂
  have hd : IsWidderStripSeq a t₀ (C₁ + C₂) d := by
    rw [isWidderStripSeq_iff]; intro n hn
    have h1 := (isWidderStripSeq_iff a t₀ C₁ b₁).mp hb₁ n hn
    have h2 := (isWidderStripSeq_iff a t₀ C₂ b₂).mp hb₂ n hn
    refine (abs_sub _ _).trans ?_
    linarith [add_le_add h1 h2]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-t₀) t₀ := ⟨neg_lt_zero.mpr ht₀, ht₀⟩
  let f : ℝ → ℝ := fun x ↦ heatPolySeries a d x 0
  have hf_eq_zero : Set.EqOn f (fun _ ↦ 0) (Set.Icc 0 s₀) := by
    intro x hx; dsimp [f, d]; rw [heatPolySeries_def]
    have hs1 := summable_heatPolySeries ha ht₀ hC₁ hb₁ x h0_mem
    have hs2 := summable_heatPolySeries ha ht₀ hC₂ hb₂ x h0_mem
    rw [show (fun n : ℕ ↦ (b₁ n - b₂ n) * heatPolynomial a n x 0) =
      fun n : ℕ ↦ b₁ n * heatPolynomial a n x 0 - b₂ n * heatPolynomial a n x 0 from
        funext fun n ↦ sub_mul (b₁ n) (b₂ n) _,
      hs1.tsum_sub hs2, ← heatPolySeries_def, ← heatPolySeries_def, heq x hx, sub_self]
  ext k
  have hf_cd : ContDiffAt ℝ k f 0 :=
    ((contDiff_space_heatPolySeries ha ht₀ hC hd h0_mem).of_le (by simp)).contDiffAt
  have hderiv_zero : iteratedDeriv k f 0 = 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs₀) hf_cd
      (Set.left_mem_Icc.mpr hs₀.le),
      iteratedDerivWithin_congr hf_eq_zero (Set.left_mem_Icc.mpr hs₀.le),
      iteratedDerivWithin_fun_const_zero]
  have hderiv_eval : iteratedDeriv k f 0 = d k * (k.factorial : ℝ) := by
    dsimp [f]
    rw [iteratedDeriv_space_heatPolySeries ha ht₀ hC hd 0 h0_mem k, tsum_eq_single k]
    · rw [iteratedDeriv_space_heatPolynomial_of_le a le_rfl 0 0]; simp
    · intro n hnk
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · rw [iteratedDeriv_space_heatPolynomial_of_lt a hlt 0 0, mul_zero]
      · rw [iteratedDeriv_space_heatPolynomial_of_le a hgt.le 0 0, heatPolynomial_zero_time,
          zero_pow (by omega : n - k ≠ 0), mul_zero, mul_zero]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hderiv_eval.symm.trans hderiv_zero)).resolve_right hfac_ne)

/-! ### 3. Sequential Compactness and Convergence for Triangular Widder Arrays -/

/-- Deterministic coordinatewise-to-uniform convergence lemma: if uniformly bounded Widder
coefficient rows `coeff (ρ j)` converge coordinatewise to `b` along `ρ j → ∞`, then all iterated
spatial derivatives of `heatPolyCombo a (ρ j) (coeff (ρ j))` converge uniformly on
$[-R, R] \times [-T_1, T_1]$ to those of `heatPolySeries a b`. -/
theorem tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff {a t₀ C₀ C : ℝ} {coeff : ℕ → ℕ → ℝ}
    {b : ℕ → ℝ} {ρ : ℕ → ℕ}
    (ha : a ≠ 0) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hcoeff₀ : ∀ N : ℕ, |coeff N 0| ≤ C₀)
    (hcoeff : ∀ N : ℕ, IsWidderStripSeq a t₀ C (coeff N))
    (hb₀ : |b 0| ≤ C₀) (hb : IsWidderStripSeq a t₀ C b)
    (hρ : Filter.Tendsto ρ Filter.atTop Filter.atTop)
    (htend : ∀ n : ℕ, Filter.Tendsto (fun j ↦ coeff (ρ j) n) Filter.atTop (nhds (b n)))
    {R T₁ : ℝ} (hR : 0 ≤ R) (hT₁ : 0 < T₁) (ht₀ : T₁ < t₀) (k : ℕ) :
    TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦
        iteratedDeriv k (fun y ↦ heatPolyCombo a (ρ j) (coeff (ρ j)) y p.2) p.1)
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁) := by
  have ht₀_pos : 0 < t₀ := hT₁.trans ht₀
  set K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨W, hW_sum, hW_nonneg, hW_le⟩ :=
    exists_uniform_widder_majorant ha hT₁ ht₀ hR hC₀ hC k
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_zero : Filter.Tendsto (fun L : ℕ ↦ 2 * ∑' m : ℕ, W (m + L)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_sum_nat_add W).const_mul 2
  obtain ⟨L, hL_tail⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp htail_zero).2 (ε / 2) (half_pos hε))
  have hbasis_bdd : ∀ n : ℕ, ∃ S : ℝ,
      ∀ p ∈ K, |iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1| ≤ S := fun n ↦ by
    obtain ⟨S, hS⟩ := hK_compact.exists_bound_of_continuousOn
      (contDiff_iteratedDeriv_space_heatPolynomial a n k).continuous.abs.continuousOn
    exact ⟨S, fun p hp ↦ by simpa [Real.norm_eq_abs] using hS p hp⟩
  choose S hS_le using hbasis_bdd
  have hhead_zero := tendsto_finsetSum (Finset.range L) fun n _ ↦
    (((htend n).sub_const (b n)).abs).mul_const (S n)
  simp only [sub_self, abs_zero, zero_mul, Finset.sum_const_zero] at hhead_zero
  filter_upwards [(tendsto_order.mp hhead_zero).2 (ε / 2) (half_pos hε),
    hρ.eventually (Filter.eventually_ge_atTop L)] with j hj_err hj_le p hp
  have ht_oo : p.2 ∈ Set.Ioo (-t₀) t₀ :=
    ⟨lt_of_lt_of_le (neg_lt_neg ht₀) hp.2.1, lt_of_le_of_lt hp.2.2 ht₀⟩
  rw [Real.dist_eq, iteratedDeriv_space_heatPolyCombo,
    iteratedDeriv_space_heatPolySeries ha ht₀_pos hC hb p.1 ht_oo k]
  let term : (ℕ → ℝ) → ℕ → ℝ :=
    fun c n ↦ c n * iteratedDeriv k (fun y ↦ heatPolynomial a n y p.2) p.1
  let H₁ : ℝ := ∑ n ∈ Finset.range L, term b n
  let H₂ : ℝ := ∑ n ∈ Finset.range L, term (coeff (ρ j)) n
  let T_b : ℝ := ∑' m : ℕ, term b (m + L)
  let T_c : ℝ := ∑ m ∈ Finset.range (ρ j + 1 - L), term (coeff (ρ j)) (m + L)
  have hcombo_split : (∑ n ∈ Finset.range (ρ j + 1), term (coeff (ρ j)) n) = H₂ + T_c := by
    conv_lhs => rw [show ρ j + 1 = L + (ρ j + 1 - L) by omega, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by dsimp [term]; rw [add_comm L m])
  have hseries_split : (∑' n : ℕ, term b n) = H₁ + T_b :=
    ((summable_heatPolySeries_iteratedDeriv ha ht₀_pos hC hb p.1 ht_oo k).sum_add_tsum_nat_add
      L).symm
  change |(∑' n : ℕ, term b n) - (∑ n ∈ Finset.range (ρ j + 1), term (coeff (ρ j)) n)| < ε
  rw [hcombo_split, hseries_split, show (H₁ + T_b) - (H₂ + T_c) = (H₁ - H₂) + (T_b - T_c) by ring]
  have hhead_le : |H₁ - H₂| ≤ ∑ n ∈ Finset.range L, |coeff (ρ j) n - b n| * S n := by
    dsimp [H₁, H₂]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    dsimp [term]; rw [← sub_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hS_le n p hp) (abs_nonneg _)
  have hW_shift_sum : Summable (fun m : ℕ ↦ W (m + L)) := (summable_nat_add_iff L).mpr hW_sum
  have htail_combo_le : |T_c| ≤ ∑' m : ℕ, W (m + L) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
      hW_le (coeff (ρ j)) (hcoeff₀ (ρ j)) (hcoeff (ρ j)) (m + L) p hp)).trans
      (hW_shift_sum.sum_le_tsum (Finset.range (ρ j + 1 - L)) fun m _ ↦ hW_nonneg (m + L))
  have htail_b_norm : Summable (fun m : ℕ ↦ ‖term b (m + L)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [Real.norm_eq_abs]; exact hW_le b hb₀ hb (m + L) p hp) hW_shift_sum
  have htail_b_le : |T_b| ≤ ∑' m : ℕ, W (m + L) := by
    dsimp [T_b]; rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm htail_b_norm).trans (htail_b_norm.tsum_le_tsum
      (fun m ↦ by rw [Real.norm_eq_abs]; exact hW_le b hb₀ hb (m + L) p hp) hW_shift_sum)
  linarith [abs_add_le (H₁ - H₂) (T_b - T_c), abs_sub T_b T_c, hL_tail L le_rfl]

/-- **Sequential compactness for triangular Widder coefficient arrays**: for $a \neq 0$,
$C_0 \ge 0$, $C \ge 0$, and uniformly bounded Widder rows `coeff`, every strictly increasing
$\varphi : \mathbb{N} \to \mathbb{N}$ admits a strictly increasing subsequence
$\psi : \mathbb{N} \to \mathbb{N}$ and a Widder limit $b : \mathbb{N} \to \mathbb{R}$ such that
`coeff (φ (ψ j))` converges coordinatewise to $b$ and all spatial derivatives of
`heatPolyCombo a (φ (ψ j)) (coeff (φ (ψ j)))` converge uniformly on $[-R, R] \times [-T_1, T_1]$
($0 \le R$, $0 < T_1 < t_0$) to those of `heatPolySeries a b`. -/
theorem exists_subseq_tendsto_of_isWidderStripSeq {a t₀ C₀ C : ℝ} {coeff : ℕ → ℕ → ℝ}
    (ha : a ≠ 0) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hcoeff₀ : ∀ N : ℕ, |coeff N 0| ≤ C₀) (hcoeff : ∀ N : ℕ, IsWidderStripSeq a t₀ C (coeff N))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (b : ℕ → ℝ), StrictMono ψ ∧ (|b 0| ≤ C₀ ∧ IsWidderStripSeq a t₀ C b) ∧
      (∀ n : ℕ, Filter.Tendsto (fun j ↦ coeff (φ (ψ j)) n) Filter.atTop (nhds (b n))) ∧
      ∀ (R T₁ : ℝ), 0 ≤ R → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun j (p : ℝ × ℝ) ↦
            iteratedDeriv k (fun y ↦ heatPolyCombo a (φ (ψ j)) (coeff (φ (ψ j))) y p.2) p.1)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
          Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁) := by
  let B : ℕ → ℝ := fun n ↦
    if n = 0 then C₀ else C * (Real.exp 1 / (2 * (n : ℝ) * a ^ 2 * t₀)) ^ ((n : ℝ) / 2)
  have hK_compact : IsCompact (Set.pi Set.univ fun n ↦ Set.Icc (-B n) (B n)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ m : ℕ, coeff (φ m) ∈ Set.pi Set.univ fun n ↦ Set.Icc (-B n) (B n) := by
    intro m n _; dsimp [B]; split_ifs with hn0
    · subst hn0; exact abs_le.mp (hcoeff₀ (φ m))
    · exact abs_le.mp ((isWidderStripSeq_iff a t₀ C (coeff (φ m))).mp (hcoeff (φ m)) n (by omega))
  obtain ⟨b, hbK, ψ, hψ_mono, hψ_tendsto⟩ := hK_compact.tendsto_subseq hmem
  have hb0 : |b 0| ≤ C₀ := abs_le.mpr (by simpa [B] using hbK 0 (Set.mem_univ 0))
  have hb_widder : IsWidderStripSeq a t₀ C b := by
    rw [isWidderStripSeq_iff]; intro n hn
    have hn0 : n ≠ 0 := by omega
    exact abs_le.mpr (by simpa [B, hn0] using hbK n (Set.mem_univ n))
  have hcoord : ∀ n : ℕ, Filter.Tendsto (fun j ↦ coeff (φ (ψ j)) n) Filter.atTop (nhds (b n)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  exact ⟨ψ, b, hψ_mono, ⟨hb0, hb_widder⟩, hcoord, fun R T₁ hR hT₁ ht₀_lt k ↦
    tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff ha hC₀ hC hcoeff₀ hcoeff hb0 hb_widder
      (hφ.comp hψ_mono).tendsto_atTop hcoord hR hT₁ ht₀_lt k⟩

/-- **Full-sequence convergence from subsequential uniqueness**: for $a \neq 0$, $C_0 \ge 0$,
$C \ge 0$, and uniformly bounded Widder rows `coeff`, if $b$ is the unique Widder subsequential
limit of `coeff`, then `coeff N n → b n` for all $n \in \mathbb{N}$ and all spatial derivatives of
`heatPolyCombo a N (coeff N)` converge uniformly on $[-R, R] \times [-T_1, T_1]$ ($0 \le R$,
$0 < T_1 < t_0$) to those of `heatPolySeries a b`. -/
theorem tendsto_coeff_and_uniform_of_unique_limit {a t₀ C₀ C : ℝ} {coeff : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (ha : a ≠ 0) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hcoeff₀ : ∀ N : ℕ, |coeff N 0| ≤ C₀) (hcoeff : ∀ N : ℕ, IsWidderStripSeq a t₀ C (coeff N))
    (hb₀ : |b 0| ≤ C₀) (hb : IsWidderStripSeq a t₀ C b)
    (huniq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (b' : ℕ → ℝ),
      |b' 0| ≤ C₀ → IsWidderStripSeq a t₀ C b' →
      (∀ n : ℕ, Filter.Tendsto (fun j ↦ coeff (φ j) n) Filter.atTop (nhds (b' n))) →
      (∀ (R T₁ : ℝ), 0 ≤ R → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun j (p : ℝ × ℝ) ↦
            iteratedDeriv k (fun y ↦ heatPolyCombo a (φ j) (coeff (φ j)) y p.2) p.1)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b' y p.2) p.1)
          Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁)) →
      b' = b) :
    (∀ n : ℕ, Filter.Tendsto (fun N ↦ coeff N n) Filter.atTop (nhds (b n))) ∧
      ∀ (R T₁ : ℝ), 0 ≤ R → 0 < T₁ → T₁ < t₀ → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun N (p : ℝ × ℝ) ↦
            iteratedDeriv k (fun y ↦ heatPolyCombo a N (coeff N) y p.2) p.1)
          (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ heatPolySeries a b y p.2) p.1)
          Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-T₁) T₁) := by
  have hcoord : ∀ n : ℕ, Filter.Tendsto (fun N ↦ coeff N n) Filter.atTop (nhds (b n)) := fun n ↦
    Filter.tendsto_of_subseq_tendsto fun ns hns ↦ by
      obtain ⟨ms₁, _, hns_ms₁⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
      obtain ⟨ms₂, b', hms₂, ⟨hb'0, hb'_widder⟩, hb'_coord, hb'_unif⟩ :=
        exists_subseq_tendsto_of_isWidderStripSeq ha hC₀ hC hcoeff₀ hcoeff hns_ms₁
      have hbb' : b' = b :=
        huniq ((ns ∘ ms₁) ∘ ms₂) (hns_ms₁.comp hms₂) b' hb'0 hb'_widder hb'_coord hb'_unif
      subst hbb'; exact ⟨ms₁ ∘ ms₂, hb'_coord n⟩
  exact ⟨hcoord, fun R T₁ hR hT₁ ht₀_lt k ↦
    tendstoUniformlyOn_heatPolyCombo_of_tendsto_coeff ha hC₀ hC hcoeff₀ hcoeff hb₀ hb
      Filter.tendsto_id hcoord hR hT₁ ht₀_lt k⟩

end PaperLib.PDE
