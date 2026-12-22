/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.NumberTheory.RiemannHypothesis.ZetaCriticalRatio
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.Beurling.Bohr
import PaperLib.NumberTheory.LSeries.Beurling.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Quantitative Möbius Mollification under the Riemann Hypothesis

This module develops the quantitative Perron contour-shift approximation of $1/\zeta(s)$ by
truncated Möbius Dirichlet polynomials
$$M_N(s) = \sum_{k=1}^N \frac{\mu(k)}{k^s}$$
on the half-plane $\mathrm{Re}(s) > 1/2$ under `RiemannHypothesis`, and proves the resulting
$L^2\bigl(\mathbb{R}, \frac{dt}{2\pi}\bigr)$ convergence used in the Báez-Duarte–Bagchi–Noor
completeness theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pointwise convergence for $\mathrm{Re}(s) > 1$** (`RiemannHypothesis.moebiusPartialSum` and
   `RiemannHypothesis.tendsto_moebiusPartialSum_of_one_lt_re`): unconditionally,
   $M_N(s) \to \zeta(s)^{-1}$ as $N \to \infty$ whenever $\mathrm{Re}(s) > 1$.
2. **Quantitative vertical-line error bound under RH**
   (`RiemannHypothesis.exists_bound_moebiusPartialSum_sub_invZeta`): applying Gaussian-smoothed
   Perron contour shifting (`PaperLib.Beurling.vertical_integral_sub_residue_eq_of_neg_pos`) and
   the zero-order growth bound on `RiemannHypothesis.invZeta` yields, for any $\delta \in (0, 1/4]$,
   a constant $C > 0$ such that
   $$\|M_N(\tfrac{1}{2} + \delta + it) - \mathrm{invZeta}(\tfrac{1}{2} + \delta + it)\|
     \le C\,(1 + |t|)^{1/8}\,N^{-\delta / 8}$$
   uniformly for all $N \ge 1$ and $t \in \mathbb{R}$.
3. **Critical-line $L^2$ mollification convergence**
   (`RiemannHypothesis.memLp_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta` and
   `RiemannHypothesis.tendsto_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta_Lp`): for fixed
   $\delta \in (0, 1/4]$, the product
   $t \mapsto (\zeta(\frac{1}{2} + it)/(\frac{1}{2} + it))(M_N(\frac{1}{2} + \delta + it) -
   \mathrm{invZeta}(\frac{1}{2} + \delta + it))$ lies in $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ and
   converges to $0$ in $L^2$-norm as $N \to \infty$.

## References

* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

open Complex Filter Finset MeasureTheory PaperLib Real Set Topology
open scoped InnerProductSpace

namespace RiemannHypothesis

public section

/-- Truncated Möbius Dirichlet polynomial $M_N(s) = \sum_{k=1}^N \mu(k)\,k^{-s}$. -/
noncomputable def moebiusPartialSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ s

/-- Definitional unfolding of `RiemannHypothesis.moebiusPartialSum`. -/
theorem moebiusPartialSum_def (N : ℕ) (s : ℂ) :
    moebiusPartialSum N s =
      ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ s := by rfl

/-- At $N = 0$, the empty Möbius partial sum vanishes. -/
@[simp]
theorem moebiusPartialSum_zero (s : ℂ) : moebiusPartialSum 0 s = 0 := by
  simp [moebiusPartialSum_def]

end

private lemma moebiusPartialSum_eq_genDirichletPartialSum (N : ℕ) (s : ℂ) :
    moebiusPartialSum N s =
      Beurling.genDirichletPartialSum (fun n : ℕ ↦ Real.log (n + 1))
        (fun n : ℕ ↦ (ArithmeticFunction.moebius (n + 1) : ℂ)) s N := by
  rw [Beurling.genDirichletPartialSum_log_add_one
    (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s N,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), LSeries.term_zero,
    zero_add, show Finset.Ico (0 + 1) N.succ = Finset.Icc 1 N by ext k; simp,
    moebiusPartialSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  exact (LSeries.term_of_ne_zero hk0 (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s).symm

public section

/-- Unconditionally, for $\mathrm{Re}(s) > 1$, the truncated Möbius partial sums converge to
$\zeta(s)^{-1}$ as $N \to \infty$. -/
theorem tendsto_moebiusPartialSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ moebiusPartialSum N s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have hs_ne : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl 1 hs
  have hs_abs : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    simpa [ArithmeticFunction.abscissaOfAbsConv_moebius] using (EReal.coe_lt_coe_iff.mpr hs)
  have hL : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
      LSeries.term (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s k)
      atTop (𝓝 (LSeries (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s)) :=
    (tendsto_add_atTop_iff_nat
      (f := fun M ↦ ∑ k ∈ Finset.range M,
        LSeries.term (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s k) 1).mpr
      hs_abs.hasSum.tendsto_sum_nat
  rw [← invZeta_eq_LSeries_moebius hs, invZeta_eq_inv_riemannZeta hs_ne] at hL
  refine hL.congr fun N ↦ ?_
  rw [moebiusPartialSum_eq_genDirichletPartialSum,
    Beurling.genDirichletPartialSum_log_add_one (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ))]

end

private lemma continuous_one_add_abs_rpow (α : ℝ) : Continuous (fun t : ℝ ↦ (1 + |t|) ^ α) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
      (Continuous.continuousAt (by fun_prop))

private lemma integrable_one_add_abs_mul_exp_neg_div_sq {Ω : ℝ} (hΩ : 0 < Ω) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * Ω ^ 2))).const_mul
    ((1 + Ω) * Real.exp (1 / 2))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + |t| ≤ (1 + Ω) * (1 + |t| / Ω) := by
    have := mul_div_cancel₀ |t| hΩ.ne'; nlinarith [abs_nonneg t]
  have h2 : 1 + |t| / Ω ≤ Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) :=
    (add_comm (|t| / Ω) 1 ▸ Real.add_one_le_exp (|t| / Ω)).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|t| / Ω - 1)]))
  calc (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))
      ≤ (1 + Ω) * Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) * Real.exp (-(t ^ 2 / Ω ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.exp_nonneg _)
    _ = (1 + Ω) * Real.exp (1 / 2) * Real.exp (-(1 / (2 * Ω ^ 2)) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc (1 + Ω), ← Real.exp_add, div_pow, sq_abs]
        congr 2; ring

private lemma norm_exp_gaussPerron_le {y Ω a b : ℝ} (hΩ : 0 < Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Complex.exp ((y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
        (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)‖ ≤ C * Real.exp (-(t ^ 2 / Ω ^ 2)) := by
  let M : ℝ := max (|y| * max |a| |b| + (max |a| |b|) ^ 2 / Ω ^ 2) 0
  refine ⟨Real.exp M, Real.exp_nonneg M, fun σ hσ t ↦ ?_⟩
  have hσ_abs : |σ| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hσ.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hσ.2]⟩
  have hre : (((y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
      (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)).re =
      (y * σ + σ ^ 2 / Ω ^ 2) + -(t ^ 2 / Ω ^ 2) := by
    have hsq : (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2 =
        ((σ : ℂ) + (t : ℂ) * I) ^ 2 / ((Ω ^ 2 : ℝ) : ℂ) := by push_cast; rw [div_pow]
    have hw2 : (((σ : ℂ) + (t : ℂ) * I) ^ 2).re = σ ^ 2 - t ^ 2 := by rw [sq]; simp [sq]
    rw [hsq, Complex.add_re, Complex.div_ofReal_re, hw2]; simp; ring
  have h1 : y * σ ≤ |y| * max |a| |b| :=
    (le_abs_self _).trans ((abs_mul y σ).le.trans (mul_le_mul_of_nonneg_left hσ_abs (abs_nonneg y)))
  have h2 : σ ^ 2 / Ω ^ 2 ≤ (max |a| |b|) ^ 2 / Ω ^ 2 := by
    rw [← sq_abs σ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg σ) hσ_abs 2) (by positivity)
  rw [Complex.norm_exp, hre, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((add_le_add h1 h2).trans (le_max_left _ _))) (Real.exp_nonneg _)

private lemma hasSum_right_contour_gaussPerronKernel {lam : ℕ → ℝ} {a : ℕ → ℂ} {σ_a c ω Ω : ℝ}
    {s₀ : ℂ} {F : ℂ → ℂ} (hadm : Beurling.IsAdmissibleFreqSeq lam)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hc : 0 < c) (hΩ : 0 < Ω) (hs₀c : σ_a < s₀.re + c)
    (heq_line : ∀ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) =
      Beurling.genDirichletSum lam a (s₀ + ((c : ℂ) + (t : ℂ) * I))) :
    HasSum (fun n : ℕ ↦
        Beurling.genDirichletTerm lam a s₀ n * Beurling.gaussPerronKernel (ω - lam n) Ω c)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
          (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I)) := by
  let G : ℕ → ℝ → ℂ := fun n t ↦
    Beurling.genDirichletTerm lam a s₀ n * Beurling.gaussPerronIntegrand (ω - lam n) Ω c t
  have hG_int : ∀ n : ℕ, Integrable (G n) := fun _ ↦
    (Beurling.integrable_gaussPerronIntegrand hΩ hc.ne').const_mul _
  have hint_gauss := integrable_exp_neg_mul_sq (by positivity : 0 < Ω⁻¹ ^ 2)
  have hG_norm_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖G n t‖) := by
    let K : ℝ := Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * ∫ t : ℝ, Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)
    refine (habs.mul_right K).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    have hpt : ∀ t : ℝ, ‖G n t‖ ≤ (‖a n‖ * Real.exp (-lam n * σ_a)) *
        (Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := fun t ↦ by
      simp only [G, norm_mul, Beurling.norm_genDirichletTerm, Beurling.norm_gaussPerronIntegrand]
      have hden : c ≤ Real.sqrt (c ^ 2 + t ^ 2) :=
        (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
      have hexp_le : -lam n * s₀.re + ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2) ≤
          -lam n * σ_a + (ω * c + c ^ 2 / Ω ^ 2) + -(Ω⁻¹ ^ 2) * t ^ 2 := by
        rw [show (c ^ 2 - t ^ 2) / Ω ^ 2 = c ^ 2 / Ω ^ 2 + -(Ω⁻¹ ^ 2) * t ^ 2 by
          rw [inv_pow]; ring]
        nlinarith [hadm.nonneg n]
      calc ‖a n‖ * Real.exp (-lam n * s₀.re) *
            (Real.exp ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2) / Real.sqrt (c ^ 2 + t ^ 2))
          = ‖a n‖ * Real.exp (-lam n * s₀.re + ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2)) /
              Real.sqrt (c ^ 2 + t ^ 2) := by rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]
        _ ≤ ‖a n‖ * Real.exp (-lam n * σ_a + (ω * c + c ^ 2 / Ω ^ 2) + -(Ω⁻¹ ^ 2) * t ^ 2) / c :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (norm_nonneg _)) hc hden
        _ = (‖a n‖ * Real.exp (-lam n * σ_a)) *
              (Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    exact (integral_mono (hG_int n).norm (hint_gauss.const_mul _ |>.const_mul _) hpt).trans_eq
      (by simp only [K]; rw [integral_const_mul, integral_const_mul])
  have hFub := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
  have htsum_eq : ∀ t : ℝ, (∑' n : ℕ, G n t) =
      F (s₀ + ((c : ℂ) + (t : ℂ) * I)) * Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
        (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I) := fun t ↦ by
    set w : ℂ := (c : ℂ) + (t : ℂ) * I
    have habs_σ : Beurling.GenDirichletAbsConverges lam a (σ_a : ℂ) := by
      rw [Beurling.genDirichletAbsConverges_iff]; simpa using habs
    have habs_w : Beurling.GenDirichletAbsConverges lam a (s₀ + w) :=
      habs_σ.of_re_le_re (Eventually.of_forall hadm.nonneg) (by simpa [w] using hs₀c.le)
    have hterm : ∀ n : ℕ, G n t = Beurling.genDirichletTerm lam a (s₀ + w) n *
        (Complex.exp ((ω : ℂ) * w + (w / (Ω : ℂ)) ^ 2) / w) := fun n ↦ by
      simp only [G, Beurling.gaussPerronIntegrand_def, w]
      rw [Beurling.genDirichletTerm_add, mul_assoc]; congr 1
      rw [← mul_div_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    rw [tsum_mul_right, ← habs_w.genDirichletSum_eq_tsum, ← heq_line t, ← mul_div_assoc]
  have h1 : HasSum (fun n : ℕ ↦
      Beurling.genDirichletTerm lam a s₀ n * Beurling.gaussPerronKernel (ω - lam n) Ω c)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, G n t) := by
    refine (hFub.const_smul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, Beurling.gaussPerronKernel_def, G, integral_const_mul]; ring
  simpa only [htsum_eq] using h1

private lemma norm_right_contour_sub_partialSum_le {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {σ_a B₀ c δ ω K Ω : ℝ} {s₀ : ℂ} {F : ℂ → ℂ} (hadm : Beurling.IsAdmissibleFreqSeq lam)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hB₀ : 0 ≤ B₀) (hs₀B : σ_a - s₀.re ≤ B₀) (hc : 0 < c) (hs₀c : σ_a < s₀.re + c)
    (heq_line : ∀ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) =
      Beurling.genDirichletSum lam a (s₀ + ((c : ℂ) + (t : ℂ) * I))) (N : ℕ)
    (hδ : δ = min (lam (N + 1) - lam N) 1) (hω : ω = lam N + δ / 2)
    (hK : K = 2 * B₀ * ω + B₀ + lam N + 1) (hΩ : Ω = (8 / δ) * Real.sqrt K) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
          (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I)) -
      Beurling.genDirichletPartialSum lam a s₀ (N + 1)‖ ≤
      2 * (∑' n : ℕ, ‖a n‖ * Real.exp (-lam n * σ_a)) * Real.exp (-lam N) := by
  have hδ_pos : 0 < δ := by
    rw [hδ]; exact lt_min (sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self N))) zero_lt_one
  have hδ_le_one : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδ_le_gap : δ ≤ lam (N + 1) - lam N := by rw [hδ]; exact min_le_left _ _
  have hK_ge : 1 ≤ K := by rw [hK, hω]; nlinarith [hadm.nonneg N]
  have hsqrtK_ge : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK_ge
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  have hright := hasSum_right_contour_gaussPerronKernel (ω := ω) (Ω := Ω)
    hadm habs hc hΩ_pos hs₀c heq_line
  have hpart : HasSum (fun n : ℕ ↦
      Beurling.genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0))
      (Beurling.genDirichletPartialSum lam a s₀ (N + 1)) := by
    have hfin : HasSum
        (fun n : ℕ ↦
          Beurling.genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0))
        (∑ n ∈ Finset.range (N + 1),
          Beurling.genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hle : lam (N + 1) ≤ lam n := hadm.monotone (by simpa [Finset.mem_range] using hn)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), mul_zero]
    have hsum_eq : (∑ n ∈ Finset.range (N + 1),
        Beurling.genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)) =
        Beurling.genDirichletPartialSum lam a s₀ (N + 1) := by
      rw [Beurling.genDirichletPartialSum_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : lam n ≤ lam N := hadm.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 < ω - lam n) h, mul_one]
    rwa [hsum_eq] at hfin
  have hdiff := hright.sub hpart
  have hδΩ_sq : δ ^ 2 * Ω ^ 2 = 64 * K := by
    rw [hΩ, mul_pow, Real.sq_sqrt (by linarith)]; field_simp [hδ_pos.ne']; ring
  have hΩ_sq_ge : 64 * K ≤ Ω ^ 2 := by
    have : δ ^ 2 ≤ 1 := (pow_le_pow_left₀ hδ_pos.le hδ_le_one 2).trans_eq (one_pow 2)
    nlinarith [sq_nonneg Ω]
  have hterm_bd : ∀ n : ℕ,
      ‖Beurling.genDirichletTerm lam a s₀ n * Beurling.gaussPerronKernel (ω - lam n) Ω c -
        Beurling.genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)‖ ≤
        (2 * Real.exp (-lam N)) * (‖a n‖ * Real.exp (-lam n * σ_a)) := fun n ↦ by
    rw [← mul_sub, norm_mul, Beurling.norm_genDirichletTerm]
    have hy_gap : δ / 2 ≤ |ω - lam n| := by
      rcases le_or_gt n N with hn | hn
      · have := hadm.monotone hn; rw [abs_of_nonneg (by linarith)]; linarith
      · have := hadm.monotone (Nat.succ_le_of_lt hn); rw [abs_of_nonpos (by linarith)]; linarith
    have hy_ne : ω - lam n ≠ 0 := fun h ↦ by rw [h, abs_zero] at hy_gap; linarith
    have hprod : 2 ≤ |ω - lam n| * Ω :=
      (by linarith only [hsqrtK_ge] : (2 : ℝ) ≤ 4 * Real.sqrt K).trans
        ((by rw [hΩ]; field_simp [hδ_pos.ne']; ring : 4 * Real.sqrt K = (δ / 2) * Ω).trans_le
          (mul_le_mul_of_nonneg_right hy_gap hΩ_pos.le))
    have hk_bd := Beurling.norm_gaussPerronKernel_sub_indicator_le hy_ne hΩ_pos hc hprod
    have hexp_n : lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2 ≤ -lam N := by
      have hlam_nn := hadm.nonneg n
      have hlamN_nn := hadm.nonneg N
      have hlin_le : lam n * (σ_a - s₀.re) ≤ B₀ * lam n := by nlinarith only [hs₀B, hlam_nn]
      rcases le_or_gt (lam n) (2 * ω) with hlow | hhigh
      · have hsq_ge : K ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
          have h1 : (δ / 2) ^ 2 ≤ (ω - lam n) ^ 2 := by
            rw [← sq_abs (ω - lam n)]; exact pow_le_pow_left₀ (by positivity) hy_gap 2
          have h2 : (δ / 2) ^ 2 * (Ω ^ 2 / 4) ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
            rw [show ((ω - lam n) * Ω / 2) ^ 2 = (ω - lam n) ^ 2 * (Ω ^ 2 / 4) by ring]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          have h3 : (δ / 2) ^ 2 * (Ω ^ 2 / 4) = 4 * K := by linear_combination hδΩ_sq / 16
          linarith only [h2, h3, hK_ge]
        nlinarith only [hlin_le, hB₀, hlow, hsq_ge, hK]
      · have hsq_split : δ ^ 2 / 8 + lam n ^ 2 / 8 ≤ (ω - lam n) ^ 2 := by
          have hs1 := pow_le_pow_left₀ (by positivity)
            (by linarith only [hhigh, hω, hlamN_nn] : δ / 2 ≤ lam n - ω) 2
          have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ lam n / 2)
            (by linarith only [hhigh] : lam n / 2 ≤ lam n - ω) 2
          linarith only [hs1, hs2]
        have hprod_ge : (B₀ + lam N) + B₀ * lam n ^ 2 ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hsq_split (by positivity : 0 ≤ Ω ^ 2 / 4)
          rw [show (ω - lam n) ^ 2 * (Ω ^ 2 / 4) = ((ω - lam n) * Ω / 2) ^ 2 by ring,
            add_mul] at hmul
          have hω_nn : 0 ≤ ω := by linarith only [hω, hlamN_nn, hδ_pos]
          have hp1 : B₀ + lam N ≤ δ ^ 2 / 8 * (Ω ^ 2 / 4) := by
            have h3 : δ ^ 2 / 8 * (Ω ^ 2 / 4) = 2 * K := by linear_combination hδΩ_sq / 32
            nlinarith only [h3, hK, hB₀, hω_nn, hlamN_nn]
          have hp2 : B₀ * lam n ^ 2 ≤ lam n ^ 2 / 8 * (Ω ^ 2 / 4) := by
            have hB_Ω : B₀ ≤ Ω ^ 2 / 32 := by nlinarith only [hΩ_sq_ge, hK, hB₀, hω_nn, hlamN_nn]
            nlinarith only [hB_Ω, sq_nonneg (lam n)]
          linarith only [hmul, hp1, hp2]
        have hquad : B₀ * lam n - B₀ * lam n ^ 2 ≤ B₀ := by
          nlinarith only [hB₀, sq_nonneg (lam n - 1 / 2)]
        linarith only [hlin_le, hprod_ge, hquad]
    have hsplit_e : -lam n * s₀.re + (-(((ω - lam n) * Ω / 2) ^ 2)) =
        -lam n * σ_a + (lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2) := by ring
    calc ‖a n‖ * Real.exp (-lam n * s₀.re) *
          ‖Beurling.gaussPerronKernel (ω - lam n) Ω c -
            (if 0 < ω - lam n then (1 : ℂ) else 0)‖
        ≤ 2 * ‖a n‖ *
            (Real.exp (-lam n * s₀.re) * Real.exp (-(((ω - lam n) * Ω / 2) ^ 2))) :=
          (mul_le_mul_of_nonneg_left hk_bd (by positivity)).trans_eq (by ring)
      _ = 2 * (‖a n‖ * Real.exp (-lam n * σ_a)) *
            Real.exp (lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2) := by
          rw [← Real.exp_add, hsplit_e, Real.exp_add]; ring
      _ ≤ (2 * Real.exp (-lam N)) * (‖a n‖ * Real.exp (-lam n * σ_a)) := by
          have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_n)
            (by positivity : 0 ≤ 2 * (‖a n‖ * Real.exp (-lam n * σ_a)))
          linarith
  have hsum_norm := (habs.mul_left (2 * Real.exp (-lam N))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hterm_bd
  rw [← hdiff.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_bd (habs.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring))

private lemma norm_left_contour_le {F : ℂ → ℂ} {s₀ : ℂ} {c₂ η α M C_Ω C_log L ω Ω : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα_small : 2 * c₂ * α ≤ η / 4) (hM : 0 ≤ M) (hL : 0 ≤ L) (hC_Ω_ge : 1 ≤ C_Ω)
    (hC_log : C_log = (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (4 / η))
    (hω_ge : L ≤ ω) (hΩ_ge_one : 1 ≤ Ω) (hΩ_le : Ω ≤ C_Ω * Real.exp (2 * c₂ * L))
    (hF_eta : ∀ t : ℝ, ‖F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ α) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I)) *
      Complex.exp ((ω : ℂ) * (((-η : ℝ) : ℂ) + (t : ℂ) * I) +
        ((((-η : ℝ) : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
        Real.exp (-(η / 2) * L) := by
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ_ge_one
  have hC_Ω_pos : 0 < C_Ω := zero_lt_one.trans_le hC_Ω_ge
  have hC_log_nn : 0 ≤ C_log := by
    rw [hC_log]; have : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    positivity
  rw [norm_mul, show ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hrpow_t_le : ∀ t : ℝ, (1 + |t|) ^ α ≤ 1 + |t| := fun t ↦
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) hα1).trans_eq
      (Real.rpow_one _)
  have hcont_maj : Continuous (fun t : ℝ ↦ M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
      ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2))) :=
    continuous_const.mul (((continuous_one_add_abs_rpow α).mul (by fun_prop)).div (by fun_prop)
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hint_maj : Integrable (fun t : ℝ ↦ M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
      ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2))) := by
    refine ((integrable_one_add_abs_mul_exp_neg_div_sq hΩ_pos).const_mul
      (M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) / η)).mono'
      hcont_maj.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hden_η : η ≤ Real.sqrt (η ^ 2 + t ^ 2) :=
      (Real.sqrt_sq hη.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
    exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hrpow_t_le t) (Real.exp_nonneg _)) hη hden_η)
      (by positivity)).trans_eq (by ring)
  have hint_norm : ‖∫ t : ℝ, (F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I)) *
      Complex.exp ((ω : ℂ) * (((-η : ℝ) : ℂ) + (t : ℂ) * I) +
        ((((-η : ℝ) : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t : ℝ, M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
        ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2)) := by
    refine norm_integral_le_of_norm_le hint_maj (Eventually.of_forall fun t ↦ ?_)
    rw [norm_div, norm_mul, mul_div_assoc, ← norm_div, ← Beurling.gaussPerronIntegrand_def,
      Beurling.norm_gaussPerronIntegrand, neg_sq,
      show ω * -η + (η ^ 2 - t ^ 2) / Ω ^ 2 = (-η * ω + η ^ 2 / Ω ^ 2) + -(t ^ 2 / Ω ^ 2) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (hF_eta t) (by positivity)).trans_eq (by ring)
  rw [integral_const_mul] at hint_norm
  have hcore_int := Beurling.integral_rpow_exp_neg_div_sqrt_le hη hΩ_ge_one hα0 hα1
  have hexp_ω : Real.exp (-η * ω + η ^ 2 / Ω ^ 2) ≤ Real.exp (η ^ 2) * Real.exp (-η * L) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : η ^ 2 / Ω ^ 2 ≤ η ^ 2 := div_le_self (sq_nonneg η) (one_le_pow₀ hΩ_ge_one)
    nlinarith
  have hΩα_le : Ω ^ α ≤ C_Ω ^ α * Real.exp ((η / 4) * L) :=
    (Real.rpow_le_rpow hΩ_pos.le hΩ_le hα0).trans
      ((by rw [Real.mul_rpow hC_Ω_pos.le (Real.exp_nonneg _), ← Real.exp_mul]; congr 2; ring :
        (C_Ω * Real.exp (2 * c₂ * L)) ^ α = C_Ω ^ α * Real.exp ((2 * c₂ * α) * L)).trans_le
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_small hL)) (by positivity)))
  have hlog_le : 2 * Real.log (1 + Ω) + 2 ≤ C_log * Real.exp ((η / 4) * L) := by
    have hlog1 : Real.log (1 + Ω) ≤ Real.log (2 * C_Ω) + 2 * c₂ * L :=
      (Real.log_le_log (by positivity)
        (by linarith : 1 + Ω ≤ 2 * C_Ω * Real.exp (2 * c₂ * L))).trans_eq
        (by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp])
    have hlin : 1 + L ≤ (4 / η) * Real.exp ((η / 4) * L) := by
      have h1 : 1 + L ≤ (4 / η) * (1 + (η / 4) * L) := by
        have hle4 : 1 ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith only [hη1]
        have hmul4 : (4 / η) * ((η / 4) * L) = L := by field_simp [hη.ne']
        linarith only [hle4, hmul4]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((η / 4) * L)]) (by positivity))
    have hlog_nn : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    calc 2 * Real.log (1 + Ω) + 2
        ≤ (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (1 + L) := by
          nlinarith only [hlog1, hlog_nn, hc₂, hL]
      _ ≤ C_log * Real.exp ((η / 4) * L) :=
          (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq (by rw [hC_log]; ring)
  have hm_pos : 0 < min η 1 := lt_min hη zero_lt_one
  have hlog1Ω : 0 ≤ 2 * Real.log (1 + Ω) + 2 := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + Ω)]
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
          ((4 / min η 1) * Ω ^ α * (2 * Real.log (1 + Ω) + 2))) :=
        mul_le_mul_of_nonneg_left
          (hint_norm.trans (mul_le_mul_of_nonneg_left hcore_int (by positivity))) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (M * (Real.exp (η ^ 2) * Real.exp (-η * L)) *
          ((4 / min η 1) * (C_Ω ^ α * Real.exp ((η / 4) * L)) *
            (C_log * Real.exp ((η / 4) * L)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hexp_ω hM)
          (mul_le_mul (mul_le_mul_of_nonneg_left hΩα_le (by positivity)) hlog_le
            hlog1Ω (by positivity))
          (mul_nonneg (by positivity) hlog1Ω) (by positivity)) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
          (Real.exp (-η * L) * Real.exp ((η / 4) * L) * Real.exp ((η / 4) * L)) := by ring
    _ = ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
          Real.exp (-(η / 2) * L) := by
        congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma exists_norm_partialSum_succ_sub_le_linear {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {c₁ c₂ σ_a θ η α : ℝ} {F : ℂ → ℂ}
    (hadm : Beurling.IsAdmissibleFreqSeq lam)
    (hbohr : Beurling.SatisfiesBohrConditionWith lam c₁ c₂)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hθ_lt : θ < σ_a) (hη : 0 < η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα_small : 2 * c₂ * α ≤ η / 4)
    (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, σ_a < s.re → F s = Beurling.genDirichletSum lam a s) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (s₀ : ℂ) {M : ℝ}, 0 ≤ M → θ + 2 * η ≤ s₀.re →
      (∀ σ : ℝ, -η ≤ σ → ∀ t : ℝ, ‖F (s₀ + ((σ : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ α) →
      ∀ N : ℕ, ‖Beurling.genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖ ≤
        (K₁ + K₂ * M) * Real.exp (-(η / 2) * lam N) := by
  obtain ⟨hc₁, hc₂, hgap⟩ := (Beurling.satisfiesBohrConditionWith_def lam c₁ c₂).mp hbohr
  obtain ⟨B₀, hB₀_eq⟩ : ∃ x : ℝ, x = σ_a - θ := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by rw [hB₀_eq]; exact sub_nonneg.mpr hθ_lt.le
  obtain ⟨c₁', hc₁'_eq⟩ : ∃ x : ℝ, x = min 1 (c₁ * Real.exp (-c₂)) := ⟨_, rfl⟩
  have hc₁'_pos : 0 < c₁' := by rw [hc₁'_eq]; exact lt_min zero_lt_one (by positivity)
  obtain ⟨C_Ω, hC_Ω_eq⟩ : ∃ x : ℝ, x = max 1 ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) := ⟨_, rfl⟩
  have hC_Ω_ge : 1 ≤ C_Ω := by rw [hC_Ω_eq]; exact le_max_left _ _
  have hC_Ω_pos : 0 < C_Ω := zero_lt_one.trans_le hC_Ω_ge
  obtain ⟨C_log, hC_log_eq⟩ :
      ∃ x : ℝ, x = (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (4 / η) := ⟨_, rfl⟩
  have hC_log_nn : 0 ≤ C_log := by
    rw [hC_log_eq]; have : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    positivity
  obtain ⟨S_abs, hS_abs_eq⟩ : ∃ x : ℝ, x = ∑' n : ℕ, ‖a n‖ * Real.exp (-lam n * σ_a) := ⟨_, rfl⟩
  have hS_abs_nn : 0 ≤ S_abs := by rw [hS_abs_eq]; exact tsum_nonneg fun _ ↦ by positivity
  obtain ⟨K_left, hK_left_eq⟩ : ∃ x : ℝ, x =
      (2 * Real.pi)⁻¹ * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log := ⟨_, rfl⟩
  have hK_left_nn : 0 ≤ K_left := by rw [hK_left_eq]; positivity
  refine ⟨2 * S_abs, K_left, by positivity, hK_left_nn, fun s₀ {M} hM hs₀ hF_bd N ↦ ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = min (lam (N + 1) - lam N) 1 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ x : ℝ, x = lam N + δ / 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 2 * B₀ * ω + B₀ + lam N + 1 := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ x : ℝ, x = (8 / δ) * Real.sqrt K := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ]; exact lt_min (sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self N))) zero_lt_one
  have hδ_le_one : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hK_ge : 1 ≤ K := by
    have hlamN_nn := hadm.nonneg N; nlinarith only [hK, hω, hB₀, hδ_pos, hlamN_nn]
  have hΩ_ge_one : 1 ≤ Ω := by
    rw [hΩ]; have : 1 ≤ 8 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    exact (by linarith : (1 : ℝ) ≤ (8 / δ) * 1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hK_ge) (by positivity))
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ_ge_one
  have hδ_low : c₁' * Real.exp (-c₂ * lam N) ≤ δ := by
    rw [hδ, hc₁'_eq]
    rcases le_or_gt 1 (lam (N + 1) - lam N) with hbig | hsmall
    · rw [min_eq_right hbig]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)).trans
        (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith [hadm.nonneg N]))
    · rw [min_eq_left hsmall.le]
      calc min 1 (c₁ * Real.exp (-c₂)) * Real.exp (-c₂ * lam N)
          ≤ (c₁ * Real.exp (-c₂)) * Real.exp (-c₂ * lam N) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
        _ = c₁ * Real.exp (-c₂ * (lam N + 1)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ c₁ * Real.exp (-c₂ * lam (N + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₁.le
        _ ≤ lam (N + 1) - lam N := hgap N
  have hΩ_le : Ω ≤ C_Ω * Real.exp (2 * c₂ * lam N) := by
    have hinv_δ : 8 / δ ≤ (8 / c₁') * Real.exp (c₂ * lam N) := by
      rw [div_le_iff₀ hδ_pos]
      have h1 := mul_le_mul_of_nonneg_left hδ_low
        (by positivity : 0 ≤ (8 / c₁') * Real.exp (c₂ * lam N))
      have hcancel : (8 / c₁') * Real.exp (c₂ * lam N) * (c₁' * Real.exp (-c₂ * lam N)) = 8 := by
        calc (8 / c₁') * Real.exp (c₂ * lam N) * (c₁' * Real.exp (-c₂ * lam N))
            = ((8 / c₁') * c₁') * (Real.exp (c₂ * lam N) * Real.exp (-c₂ * lam N)) := by ring
          _ = 8 := by
              rw [div_mul_cancel₀ 8 hc₁'_pos.ne', ← Real.exp_add,
                show c₂ * lam N + -c₂ * lam N = 0 by ring, Real.exp_zero, mul_one]
      linarith only [h1, hcancel]
    have hsqrt_le : Real.sqrt K ≤ (3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N) := by
      have hK_self := Real.sqrt_le_iff.mpr ⟨by linarith only [hK_ge], by nlinarith only [hK_ge]⟩
      have hlamN_nn := hadm.nonneg N
      have hK_le : K ≤ (3 * B₀ + 2) * (1 + lam N) := by
        nlinarith only [hK, hω, hδ_le_one, hB₀, hlamN_nn]
      have h1lam : 1 + lam N ≤ (1 + c₂⁻¹) * Real.exp (c₂ * lam N) := by
        have hmul_c : c₂⁻¹ * (c₂ * lam N) = lam N := inv_mul_cancel_left₀ hc₂.ne' (lam N)
        have hc2_inv : 0 < c₂⁻¹ := inv_pos.mpr hc₂
        exact (by nlinarith only [hmul_c, hc2_inv, hlamN_nn] :
          1 + lam N ≤ (1 + c₂⁻¹) * (1 + c₂ * lam N)).trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c₂ * lam N)])
            (by positivity))
      exact hK_self.trans (hK_le.trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1lam (by positivity)))
    calc Ω = (8 / δ) * Real.sqrt K := hΩ
      _ ≤ ((8 / c₁') * Real.exp (c₂ * lam N)) *
            ((3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N)) :=
          mul_le_mul hinv_δ hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) * Real.exp (2 * c₂ * lam N) := by
          rw [show ((8 / c₁') * Real.exp (c₂ * lam N)) *
              ((3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N)) =
            ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) *
              (Real.exp (c₂ * lam N) * Real.exp (c₂ * lam N)) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ C_Ω * Real.exp (2 * c₂ * lam N) := by
          rw [hC_Ω_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  obtain ⟨c, hc_eq⟩ : ∃ x : ℝ, x = max 1 (σ_a + 1 - s₀.re) := ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc_eq]; exact zero_lt_one.trans_le (le_max_left _ _)
  have hs₀c : σ_a < s₀.re + c := by rw [hc_eq]; linarith [le_max_right 1 (σ_a + 1 - s₀.re)]
  let E : ℂ → ℂ := fun w ↦ F (s₀ + w) * Complex.exp ((ω : ℂ) * w + (w / (Ω : ℂ)) ^ 2)
  let U : Set ℂ := {w : ℂ | θ - s₀.re < w.re}
  have hstrip : {w : ℂ | -η ≤ w.re ∧ w.re ≤ c} ⊆ U := fun w hw ↦ by
    simp only [U, mem_ofPred_eq]; linarith [hw.1]
  have hE_diff : DifferentiableOn ℂ E U :=
    (hdiff.comp (differentiable_id.const_add s₀).differentiableOn fun w hw ↦ by
      simp only [U, mem_ofPred_eq, Complex.add_re, id_eq] at hw ⊢; linarith).mul (by fun_prop)
  obtain ⟨C_g, hC_g, hbd_g⟩ := norm_exp_gaussPerron_le (y := ω) (a := -η) (b := c) hΩ_pos
  have hrpow_t_le : ∀ t : ℝ, (1 + |t|) ^ α ≤ 1 + |t| := fun t ↦
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) hα1).trans_eq
      (Real.rpow_one _)
  have hE_bd : ∀ σ ∈ Set.Icc (-η) c, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (M * C_g) * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2)) := fun σ hσ t ↦ by
    simp only [E, norm_mul]
    exact (mul_le_mul ((hF_bd σ hσ.1 t).trans (mul_le_mul_of_nonneg_left (hrpow_t_le t) hM))
      (hbd_g σ hσ t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hshift := Beurling.vertical_integral_sub_residue_eq_of_neg_pos (neg_lt_zero.mpr hη) hc_pos
    (mul_nonneg hM hC_g) hΩ_pos (isOpen_lt continuous_const Complex.continuous_re) hstrip hE_diff
    hE_bd
  rw [show E 0 = F s₀ by simp [E]] at hshift
  have hright_bd := norm_right_contour_sub_partialSum_le hadm habs hB₀ (by linarith) hc_pos hs₀c
    (fun _ ↦ heq _ (by simpa using hs₀c)) N hδ hω hK hΩ
  rw [← hS_abs_eq] at hright_bd
  have hleft_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (K_left * M) * Real.exp (-(η / 2) * lam N) := by
    have hbd := norm_left_contour_le (L := lam N) (ω := ω) hc₂ hη hη1 hα0 hα1 hα_small hM
      (hadm.nonneg N) hC_Ω_ge hC_log_eq (by linarith) hΩ_ge_one hΩ_le (hF_bd (-η) le_rfl)
    refine hbd.trans_eq ?_
    rw [hK_left_eq]
    ring
  have htri : ‖Beurling.genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖ ≤
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
        Beurling.genDirichletPartialSum lam a s₀ (N + 1)‖ +
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I))‖ := by
    have hid : Beurling.genDirichletPartialSum lam a s₀ (N + 1) - F s₀ =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I))) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
          Beurling.genDirichletPartialSum lam a s₀ (N + 1)) := by linear_combination hshift
    rw [hid]; linarith [norm_sub_le
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
        Beurling.genDirichletPartialSum lam a s₀ (N + 1))]
  have h2S : 2 * S_abs * Real.exp (-lam N) ≤ 2 * S_abs * Real.exp (-(η / 2) * lam N) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hη1, hadm.nonneg N])) (by positivity)
  calc ‖Beurling.genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖
      ≤ 2 * S_abs * Real.exp (-lam N) + (K_left * M) * Real.exp (-(η / 2) * lam N) :=
        htri.trans (add_le_add hright_bd hleft_bd)
    _ ≤ 2 * S_abs * Real.exp (-(η / 2) * lam N) + (K_left * M) * Real.exp (-(η / 2) * lam N) := by
        linarith only [h2S]
    _ = (2 * S_abs + K_left * M) * Real.exp (-(η / 2) * lam N) := by ring

private lemma quarter_one_add_abs_le_norm_half_add (t : ℝ) :
    (1 + |t|) / 4 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
  have hre : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have h1 := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h1
  have him : |t| ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have h1 := Complex.abs_im_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I)
    simpa using h1
  linarith

private lemma half_add_im_ne_one {σ : ℝ} (hσ : σ < 1) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re] at this
  linarith

private lemma half_add_im_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, zero_re] at this
  linarith

private lemma memLp_one_add_abs_rpow_mellinVerticalMeasure {p : ℝ} (hp : p < -1 / 2) :
    MemLp (fun t : ℝ ↦ (1 + |t|) ^ p) 2 mellinVerticalMeasure := by
  rw [memLp_two_mellinVerticalMeasure_iff, MeasureTheory.memLp_two_iff_integrable_sq
    ((continuous_one_add_abs_rpow p).aestronglyMeasurable)]
  refine (integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
    (by simpa using (by linarith : (1 : ℝ) < -2 * p))).congr ?_
  filter_upwards with t
  rw [Real.norm_eq_abs t, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp only [Nat.cast_ofNat, neg_neg]
  congr 1; ring

private lemma norm_toLp_le_mul_of_le_mul {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : MemLp f 2 mellinVerticalMeasure) (hg : MemLp g 2 mellinVerticalMeasure)
    {c : ℝ} (hc : 0 ≤ c) (hbd : ∀ t : ℝ, ‖f t‖ ≤ c * g t) :
    ‖hf.toLp f‖ ≤ c * ‖hg.toLp g‖ := by
  rw [MeasureTheory.Lp.norm_toLp f hf, MeasureTheory.Lp.norm_toLp g hg]
  have he : eLpNorm f 2 mellinVerticalMeasure ≤ eLpNorm (c • g) 2 mellinVerticalMeasure :=
    eLpNorm_mono_ae_real hf.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
      simpa [smul_eq_mul] using hbd t)
  rw [eLpNorm_const_smul] at he
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hg.eLpNorm_lt_top.ne) he
  rwa [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c),
    abs_of_nonneg hc] at hle

public section

/-- Under `RiemannHypothesis`, for every $\delta \in (0, 1/4]$, there exists $C > 0$ such that
for every $N \ge 1$ and $t \in \mathbb{R}$,
$\|M_N(\frac{1}{2} + \delta + it) - \mathrm{invZeta}(\frac{1}{2} + \delta + it)\|
\le C (1 + |t|)^{1/8} N^{-\delta/8}$. -/
theorem exists_bound_moebiusPartialSum_sub_invZeta (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ,
      ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
        invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤
          C * (1 + |t|) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(δ / 8)) := by
  let lam : ℕ → ℝ := fun n ↦ Real.log (n + 1)
  let a : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius (n + 1) : ℂ)
  have hadm := Beurling.isAdmissibleFreqSeq_log_add_one
  have hbohr := Beurling.satisfiesBohrConditionWith_log_add_one
  have habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * 2)) := by
    rw [show (2 : ℝ) = (2 : ℂ).re by simp, ← Beurling.genDirichletAbsConverges_iff]
    dsimp only [lam, a]
    rw [Beurling.genDirichletAbsConverges_log_add_one_iff
      (f := fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℂ))]
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    simpa [ArithmeticFunction.abscissaOfAbsConv_moebius] using
      (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))
  let θ : ℝ := 1 / 2 + δ / 2
  let η : ℝ := δ / 4
  let α : ℝ := η / 8
  have hθ_lt : θ < 2 := by dsimp [θ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by dsimp [α, η]; linarith
  have hα_small : 2 * (1 : ℝ) * α ≤ η / 4 := by dsimp [α]; linarith
  have hdiff : DifferentiableOn ℂ invZeta {s : ℂ | θ < s.re} :=
    (differentiableOn_invZeta hRH).mono fun s hs ↦ by
      simp only [mem_ofPred_eq] at hs ⊢; dsimp [θ] at hs; linarith
  have heq : ∀ s : ℂ, (2 : ℝ) < s.re → invZeta s = Beurling.genDirichletSum lam a s := fun s hs ↦ by
    have hs1 : 1 < s.re := by linarith
    have hs_ls : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s := by
      refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
      simpa [ArithmeticFunction.abscissaOfAbsConv_moebius] using (EReal.coe_lt_coe_iff.mpr hs1)
    rw [invZeta_eq_LSeries_moebius hs1,
      ← Beurling.genDirichletSum_log_add_one_eq_LSeries hs_ls]
  obtain ⟨K₁, K₂, hK₁, hK₂, hcontour⟩ := exists_norm_partialSum_succ_sub_le_linear
    hadm hbohr habs hθ_lt hη hη1 hα_pos.le hα1 hα_small hdiff heq
  obtain ⟨C_inv, hC_inv, hinv_bd⟩ := exists_norm_invZeta_le_of_half_lt_re hRH
    (σ₀ := θ) (ε := α) (by dsimp [θ]; linarith) hα_pos
  refine ⟨K₁ + K₂ * C_inv + 1, by positivity, fun N hN t ↦ ?_⟩
  let s₀ : ℂ := (1 / 2 + (δ : ℂ)) + (t : ℂ) * I
  let M : ℝ := C_inv * (1 + |t|) ^ (1 / 8 : ℝ)
  have hM : 0 ≤ M := by positivity
  have hs₀_re : s₀.re = 1 / 2 + δ := by simp [s₀]
  have hs₀_ge : θ + 2 * η ≤ s₀.re := by rw [hs₀_re]; dsimp [θ, η]; linarith
  have hF_bd : ∀ σ : ℝ, -η ≤ σ → ∀ u : ℝ,
      ‖invZeta (s₀ + ((σ : ℂ) + (u : ℂ) * I))‖ ≤ M * (1 + |u|) ^ α := fun σ hσ u ↦ by
    have hw_re : θ ≤ (s₀ + ((σ : ℂ) + (u : ℂ) * I)).re := by
      have h12d : (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) := by push_cast; rfl
      simp only [s₀, h12d, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      dsimp [θ, η] at hσ ⊢
      linarith
    have hw_im : (s₀ + ((σ : ℂ) + (u : ℂ) * I)).im = t + u := by
      simp [s₀]
    have him_le : 1 + |t + u| ≤ (1 + |t|) * (1 + |u|) := by
      have htri : |t + u| ≤ |t| + |u| := abs_add_le t u
      nlinarith [abs_nonneg t, abs_nonneg u]
    have hpow_le : (1 + |t + u|) ^ α ≤ (1 + |t|) ^ (1 / 8 : ℝ) * (1 + |u|) ^ α := by
      have h1 : (1 + |t + u|) ^ α ≤ ((1 + |t|) * (1 + |u|)) ^ α :=
        Real.rpow_le_rpow (by positivity) him_le hα_pos.le
      have h2 : ((1 + |t|) * (1 + |u|)) ^ α = (1 + |t|) ^ α * (1 + |u|) ^ α :=
        Real.mul_rpow (by positivity) (by positivity)
      have h3 : (1 + |t|) ^ α ≤ (1 + |t|) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
          (by dsimp [α, η]; linarith)
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
    calc ‖invZeta (s₀ + ((σ : ℂ) + (u : ℂ) * I))‖
        ≤ C_inv * (1 + |(s₀ + ((σ : ℂ) + (u : ℂ) * I)).im|) ^ α :=
          hinv_bd _ hw_re
      _ = C_inv * (1 + |t + u|) ^ α := by rw [hw_im]
      _ ≤ C_inv * ((1 + |t|) ^ (1 / 8 : ℝ) * (1 + |u|) ^ α) :=
          mul_le_mul_of_nonneg_left hpow_le hC_inv.le
      _ = M * (1 + |u|) ^ α := by dsimp [M]; ring
  have hm := hcontour s₀ hM hs₀_ge hF_bd (N - 1)
  have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [hN_eq, ← moebiusPartialSum_eq_genDirichletPartialSum] at hm
  have hexp_eq : Real.exp (-(η / 2) * lam (N - 1)) = (N : ℝ) ^ (-(δ / 8)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hcast : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hN_eq
    have hlam_eq : lam (N - 1) = Real.log (N : ℝ) := by
      dsimp only [lam]; rw [hcast]
    rw [hlam_eq, Real.rpow_def_of_pos hN_pos]
    congr 1; dsimp [η]; ring
  rw [hexp_eq] at hm
  have hrpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hconst_le : K₁ + K₂ * M ≤ (K₁ + K₂ * C_inv + 1) * (1 + |t|) ^ (1 / 8 : ℝ) := by
    dsimp [M]
    nlinarith [mul_nonneg hK₂ hC_inv.le, hrpow1, hK₁]
  exact hm.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))

/-- For any $\delta \in (0, 1/4]$ and $N \in \mathbb{N}$, the critical-line weighted mollification
residual $t \mapsto (\zeta(1/2 + it)/(1/2 + it))(M_N(1/2 + \delta + it) -$
$\mathrm{invZeta}(1/2 + \delta + it))$ belongs to $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ under
`RiemannHypothesis`. -/
theorem memLp_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) (N : ℕ) :
    MemLp (fun t : ℝ ↦
      (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        (moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
          invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)))
      2 mellinVerticalMeasure := by
  obtain ⟨C₁, hC₁, hζ_bd⟩ :=
    exists_norm_riemannZeta_half_add_im_le hRH (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨C₂, hC₂, hinv_bd⟩ := exists_norm_invZeta_le_of_half_lt_re hRH
    (σ₀ := 1 / 2 + δ) (ε := 1 / 16) (by linarith) (by norm_num)
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h12d : (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) := by push_cast; rfl
  have hcont_ζ : Continuous (fun t : ℝ ↦
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) fun t ↦ by
      rw [h12]; exact half_add_im_ne_zero (by norm_num) t
    exact continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_riemannZeta (by
        rw [h12]; exact half_add_im_ne_one (by norm_num) t)).continuousAt.comp
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) t)
  have hcont_M : Continuous (fun t : ℝ ↦
      moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)) := by
    simp_rw [moebiusPartialSum_def]
    induction (Finset.Icc 1 N) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      refine Continuous.add ?_ ih
      by_cases hk0 : k = 0
      · subst hk0; simp [continuous_const]
      · have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        refine Continuous.div continuous_const ?_ fun _ ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl hkne)
        exact Continuous.cpow continuous_const (by fun_prop) fun _ ↦
          Or.inl (by
            simp only [Complex.natCast_re]
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
  have hcont_inv : Continuous (fun t : ℝ ↦ invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hmem : (1 / 2 + (δ : ℂ)) + (t : ℂ) * I ∈ {w : ℂ | 1 / 2 < w.re} := by
      simp only [mem_ofPred_eq]; rw [h12d]; simp; linarith
    have hd := (differentiableOn_invZeta hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)
    exact ContinuousAt.comp (g := invZeta)
      (f := fun x : ℝ ↦ (1 / 2 + (δ : ℂ)) + (x : ℂ) * I) hd.continuousAt (by fun_prop)
  have hcont : Continuous (fun t : ℝ ↦
      (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        (moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
          invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I))) :=
    hcont_ζ.mul (hcont_M.sub hcont_inv)
  refine ((memLp_one_add_abs_rpow_mellinVerticalMeasure (p := -7 / 8) (by norm_num)).const_mul
    (4 * C₁ * (N + C₂))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hM_bd : ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤ (N : ℝ) := by
    rw [moebiusPartialSum_def]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        ‖(ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤
          (1 : ℝ) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hμ : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or k with h0 | h1 | hm1 <;> simp [*]
      have hden_ge : (1 : ℝ) ≤ ‖(k : ℂ) ^ ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ := by
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) from rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
        exact Real.one_le_rpow (by exact_mod_cast hk1) (by rw [h12d]; simp; linarith)
      rw [norm_div]
      exact (div_le_one (by positivity)).mpr (hμ.trans hden_ge)
    exact (Finset.sum_le_sum hterm).trans (by simp)
  have hinv_t : ‖invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤ C₂ * (1 + |t|) ^ (1 / 16 : ℝ) := by
    have hw_re : 1 / 2 + δ ≤ ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I).re := by rw [h12d]; simp
    have h := hinv_bd _ hw_re
    simpa [h12d] using h
  have hdiff_bd : ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
      invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤ (N + C₂) * (1 + |t|) ^ (1 / 16 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    calc ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
            invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖
        ≤ ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ +
            ‖invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) + C₂ * (1 + |t|) ^ (1 / 16 : ℝ) := add_le_add hM_bd hinv_t
      _ ≤ (N : ℝ) * (1 + |t|) ^ (1 / 16 : ℝ) + C₂ * (1 + |t|) ^ (1 / 16 : ℝ) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg N) h1) le_rfl
      _ = (N + C₂) * (1 + |t|) ^ (1 / 16 : ℝ) := by ring
  have hζ_div_bd : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      4 * C₁ * (1 + |t|) ^ (-15 / 16 : ℝ) := by
    rw [norm_div]
    have hdiv := div_le_div₀ (by positivity) (hζ_bd t) (by positivity)
      (quarter_one_add_abs_le_norm_half_add t)
    refine hdiv.trans_eq ?_
    have hp : (0 : ℝ) < 1 + |t| := by positivity
    have hrp : (1 + |t|) ^ (1 / 16 : ℝ) / (1 + |t|) = (1 + |t|) ^ (-15 / 16 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; congr 1; norm_num
    calc C₁ * (1 + |t|) ^ (1 / 16 : ℝ) / ((1 + |t|) / 4)
        = 4 * C₁ * ((1 + |t|) ^ (1 / 16 : ℝ) / (1 + |t|)) := by field_simp
      _ = 4 * C₁ * (1 + |t|) ^ (-15 / 16 : ℝ) := by rw [hrp]
  rw [norm_mul]
  calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ *
        ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
          invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖
      ≤ (4 * C₁ * (1 + |t|) ^ (-15 / 16 : ℝ)) * ((N + C₂) * (1 + |t|) ^ (1 / 16 : ℝ)) :=
        mul_le_mul hζ_div_bd hdiff_bd (norm_nonneg _) (by positivity)
    _ = 4 * C₁ * (N + C₂) * ((1 + |t|) ^ (-15 / 16 : ℝ) * (1 + |t|) ^ (1 / 16 : ℝ)) := by ring
    _ = 4 * C₁ * (N + C₂) * (1 + |t|) ^ (-7 / 8 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; norm_num

/-- Under `RiemannHypothesis`, for fixed $\delta \in (0, 1/4]$, the
$L^2(\mathbb{R}, \nu_{\mathrm{M}})$ mollification residual vanishes as $N \to \infty$. -/
theorem tendsto_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta_Lp (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ hmem : MemLp (fun t : ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          (moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
            invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)))
        2 mellinVerticalMeasure,
        ‖hmem.toLp _‖ < ε := by
  obtain ⟨Cζ, hCζ, hζ_bd⟩ :=
    exists_norm_riemannZeta_half_add_im_le hRH (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨Cm, hCm, hm_bd⟩ := exists_bound_moebiusPartialSum_sub_invZeta hRH hδ hδ_le
  have hg : MemLp (fun t : ℝ ↦ (1 + |t|) ^ (-3 / 4 : ℝ)) 2 mellinVerticalMeasure :=
    memLp_one_add_abs_rpow_mellinVerticalMeasure (p := -3 / 4) (by norm_num)
  set K : ℝ := 4 * Cζ * Cm * (‖hg.toLp _‖ + 1)
  have hK_pos : 0 < K := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-(δ / 8))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max N₁ 1, le_max_right N₁ 1, fun N hN hmem ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_geN1 : N₁ ≤ N := (le_max_left N₁ 1).trans hN
  have hnorm_le := norm_toLp_le_mul_of_le_mul hmem hg (c := 4 * Cζ * Cm * (N : ℝ) ^ (-(δ / 8)))
    (by positivity) fun t ↦ by
      rw [norm_mul, norm_div]
      have h1 := div_le_div₀ (by positivity) (hζ_bd t) (by positivity)
        (quarter_one_add_abs_le_norm_half_add t)
      have h2 := hm_bd N hN_ge1 t
      have hp : (0 : ℝ) < 1 + |t| := by positivity
      have hrp1 : (1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|) = (1 + |t|) ^ (-7 / 8 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; congr 1; norm_num
      have hrp2 :
          (1 + |t|) ^ (-7 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ) = (1 + |t|) ^ (-3 / 4 : ℝ) := by
        rw [← Real.rpow_add hp]; congr 1; norm_num
      calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ *
            ‖moebiusPartialSum N ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) -
              invZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖
          ≤ (Cζ * (1 + |t|) ^ (1 / 8 : ℝ) / ((1 + |t|) / 4)) *
              (Cm * (1 + |t|) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(δ / 8))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 4 * Cζ * Cm * (N : ℝ) ^ (-(δ / 8)) *
              (((1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|)) * (1 + |t|) ^ (1 / 8 : ℝ)) := by
            field_simp [hp.ne']
        _ = 4 * Cζ * Cm * (N : ℝ) ^ (-(δ / 8)) * (1 + |t|) ^ (-3 / 4 : ℝ) := by
            rw [hrp1, hrp2]
  have hle_K : 4 * Cζ * Cm * (N : ℝ) ^ (-(δ / 8)) * ‖hg.toLp _‖ ≤ K * (N : ℝ) ^ (-(δ / 8)) := by
    have hle1 : ‖hg.toLp _‖ ≤ ‖hg.toLp _‖ + 1 := le_add_of_nonneg_right zero_le_one
    have hnrpow : 0 ≤ (N : ℝ) ^ (-(δ / 8)) := by positivity
    calc 4 * Cζ * Cm * (N : ℝ) ^ (-(δ / 8)) * ‖hg.toLp _‖
        = 4 * Cζ * Cm * ‖hg.toLp _‖ * (N : ℝ) ^ (-(δ / 8)) := by ring
      _ ≤ 4 * Cζ * Cm * (‖hg.toLp _‖ + 1) * (N : ℝ) ^ (-(δ / 8)) := by gcongr
      _ = K * (N : ℝ) ^ (-(δ / 8)) := rfl
  exact hnorm_le.trans_lt (hle_K.trans_lt (hN₁ N hN_geN1))

end

end RiemannHypothesis
