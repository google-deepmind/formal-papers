module

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Gaussian-Kernel Strip Analysis and Squared Dirichlet Series Infrastructure

This module supplies the complex-analytic and Dirichlet-series infrastructure behind
Ramachandra's Gaussian-kernel contour reflection for $L(s, \chi)^2$:

* Truncated divisor-weighted Dirichlet polynomials `DirichletCharacter.divisorDirichletPoly`
  and the exact identity $L(z, \chi)^2 = \sum_{n=1}^\infty \tau(n) \chi(n) n^{-z}$ on
  $\mathrm{Re}(z) > 1$.
* Exponential and Gaussian decay estimates on $\mathbb{R}$, vertical-strip Gaussian contour
  shifts (`Complex.vertical_integral_eq_of_gaussian_strip`), and the Gaussian-kernel Cauchy
  representation `Complex.cauchy_gaussian_strip`.
* The squared archimedean functional-equation factor `DirichletCharacter.archFactorSq` and
  uniform divisor-tail bounds `DirichletCharacter.norm_divisor_tail_mul_rpow_le`.

## Main declarations

* `DirichletCharacter.divisorDirichletPoly`, `DirichletCharacter.divisorDirichletPoly_def`,
  `DirichletCharacter.divisorDirichletPoly_zero`,
  `DirichletCharacter.differentiable_divisorDirichletPoly`,
  `DirichletCharacter.continuous_divisorDirichletPoly`,
  `DirichletCharacter.norm_divisorDirichletPoly_le_const`: truncated divisor Dirichlet
  polynomials $\sum_{1 \le n \le M} \tau(n) \chi(n) n^{-s}$, entirety, and half-plane bounds.
* `DirichletCharacter.LSeries_divisor_mul_char_eq_sq`,
  `DirichletCharacter.summable_divisor_mul_char_cpow_neg`,
  `DirichletCharacter.LFunction_sq_eq_tsum_divisor`,
  `DirichletCharacter.riemannZeta_sq_eq_tsum_divisor`,
  `DirichletCharacter.LFunction_sq_eq_divisorDirichletPoly_add_tail`: Dirichlet series
  representation of $L(z, \chi)^2$ and tail splitting on $\mathrm{Re}(z) > 1$.
* `Real.integrable_exp_neg_abs`, `Real.integral_exp_neg_abs_le`,
  `Real.integrable_abs_mul_exp_neg_abs`, `Real.integral_abs_mul_exp_neg_abs_le`,
  `Real.pow_one_add_abs_mul_exp_neg_sq_le`, `Real.sq_integral_exp_neg_abs_mul_le`:
  exponential kernel bounds and $L^1$/$L^2$ Cauchy–Schwarz inequality.
* `Complex.norm_cexp_sq_add_mul_I`, `Complex.integrable_vertical_of_gaussian_strip`,
  `Complex.vertical_integral_eq_of_gaussian_strip`, `Complex.cauchy_gaussian_strip`:
  vertical-strip Gaussian shift and Cauchy representation at the origin.
* `DirichletCharacter.archFactorSq`, `DirichletCharacter.archFactorSq_def`,
  `DirichletCharacter.differentiableOn_archFactorSq`,
  `DirichletCharacter.exists_norm_archFactorSq_le`,
  `DirichletCharacter.LFunction_one_sub_sq_eq_archFactorSq`,
  `DirichletCharacter.norm_divisor_tail_mul_rpow_le`: functional-equation factor estimates and
  divisor tail decay.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology Interval

/-! ### Section 1: Divisor Dirichlet polynomials and the Dirichlet series of $L(z, \chi)^2$ -/

namespace DirichletCharacter

/-- The truncated divisor-weighted Dirichlet polynomial
$\sum_{1 \le n \le M} \tau(n) \chi(n) n^{-s}$ approximating $L(s, \chi)^2$. -/
@[expose] noncomputable def divisorDirichletPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ)
    (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-s)

/-- Definitional expansion of `DirichletCharacter.divisorDirichletPoly`. -/
theorem divisorDirichletPoly_def {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) (s : ℂ) :
    divisorDirichletPoly χ M s =
      ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-s) :=
  rfl

/-- At cutoff $M = 0$, `divisorDirichletPoly` vanishes identically. -/
@[simp]
theorem divisorDirichletPoly_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    divisorDirichletPoly χ 0 s = 0 := by
  rw [divisorDirichletPoly_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Every truncated divisor Dirichlet polynomial is entire on $\mathbb{C}$. -/
theorem differentiable_divisorDirichletPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    Differentiable ℂ (divisorDirichletPoly χ M) := by
  intro s
  rw [funext (divisorDirichletPoly_def χ M)]
  refine DifferentiableAt.fun_sum fun n hn ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hn0))

/-- Continuity of `divisorDirichletPoly χ M` on $\mathbb{C}$. -/
theorem continuous_divisorDirichletPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    Continuous (divisorDirichletPoly χ M) :=
  (differentiable_divisorDirichletPoly χ M).continuous

/-- Uniform vertical half-plane bound on `divisorDirichletPoly χ M s` for $\mathrm{Re}(s) \ge a$. -/
theorem norm_divisorDirichletPoly_le_const {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M : ℕ) {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    ‖divisorDirichletPoly χ M s‖ ≤
      ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-a)) := by
  rw [divisorDirichletPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
  have hpow : (n : ℝ) ^ (-s.re) ≤ max 1 ((n : ℝ) ^ (-a)) :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans
      (le_max_right _ _)
  calc (n.divisors.card : ℝ) * ‖χ n‖ * (n : ℝ) ^ (-s.re)
      ≤ (n.divisors.card : ℝ) * 1 * max 1 ((n : ℝ) ^ (-a)) := by
        gcongr
        exact χ.norm_le_one n
    _ = (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-a)) := by ring

private lemma card_divisorsAntidiagonal_eq_card_divisors (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Nat.mem_divisors.mpr
        ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩, hn⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun d hd ↦ ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn⟩, rfl⟩)
    have hm₁ := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
    have hm₂ := (Nat.mem_divisorsAntidiagonal.mp hp₂).1
    have hp₁_ne : p₁.1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hm₁; exact hn hm₁.symm
    ext
    · exact heq
    · exact mul_left_cancel₀ hp₁_ne (hm₁.trans (heq ▸ hm₂.symm))

private lemma convolution_char_self {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (fun n : ℕ ↦ (χ n : ℂ)) (fun n : ℕ ↦ (χ n : ℂ)) =
      fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hterm : ∀ p ∈ n.divisorsAntidiagonal, (χ p.1 : ℂ) * χ p.2 = χ n := fun p hp ↦ by
      rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_divisorsAntidiagonal_eq_card_divisors,
      nsmul_eq_mul]

/-- On $\mathrm{Re}(z) > 1$, the `LSeries` of $n \mapsto \tau(n) \chi(n)$ equals
$L(z, \chi)^2$. -/
theorem LSeries_divisor_mul_char_eq_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n) z = χ.LFunction z ^ 2 := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ (χ n : ℂ)) z := χ.LSeriesSummable_of_one_lt_re hz
  rw [← convolution_char_self χ, LSeries_convolution' hsum hsum, ← χ.LFunction_eq_LSeries hz, sq]

private lemma summable_divisor_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)) := by
  set δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdom : Summable (fun n : ℕ ↦
      Nat.divisorRpowBoundConst δ * (n : ℝ) ^ (-(1 + δ))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hdom
  split_ifs with hn
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ n
    calc (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)
        ≤ (Nat.divisorRpowBoundConst δ * (n : ℝ) ^ δ) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right htau (by positivity)
      _ = Nat.divisorRpowBoundConst δ * ((n : ℝ) ^ δ * (n : ℝ) ^ (-σ)) := by ring
      _ = Nat.divisorRpowBoundConst δ * (n : ℝ) ^ (-(1 + δ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; dsimp [δ]; ring

/-- On $\mathrm{Re}(z) > 1$, the divisor-twisted Dirichlet series terms
$\tau(n) \chi(n) n^{-z}$ are summable. -/
theorem summable_divisor_mul_char_cpow_neg {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℂ) else ((n.divisors.card : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-z)) := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_divisor_rpow_neg hz)
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
    calc (n.divisors.card : ℝ) * ‖χ n‖ * (n : ℝ) ^ (-z.re)
        ≤ (n.divisors.card : ℝ) * 1 * (n : ℝ) ^ (-z.re) := by
          gcongr; exact χ.norm_le_one n
      _ = (n.divisors.card : ℝ) * (n : ℝ) ^ (-z.re) := by ring

/-- Exact Dirichlet series representation of $L(z, \chi)^2$ on $\mathrm{Re}(z) > 1$. -/
theorem LFunction_sq_eq_tsum_divisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) :
    χ.LFunction z ^ 2 =
      ∑' n : ℕ,
        if n = 0 then (0 : ℂ) else ((n.divisors.card : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-z) := by
  rw [← LSeries_divisor_mul_char_eq_sq χ hz, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, Complex.ofReal_natCast,
      div_eq_mul_inv, Complex.cpow_neg]

/-- Exact Dirichlet series representation of $\zeta(z)^2$ on $\mathrm{Re}(z) > 1$. -/
theorem riemannZeta_sq_eq_tsum_divisor {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z ^ 2 =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else ((n.divisors.card : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
  have h := LFunction_sq_eq_tsum_divisor (1 : DirichletCharacter ℂ 1) hz
  rw [LFunction_modOne_eq] at h
  refine h.trans (tsum_congr fun n ↦ ?_)
  split_ifs with hn
  · rfl
  · have h1 : (1 : DirichletCharacter ℂ 1) n = 1 := by
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    rw [h1, mul_one]

/-- Decomposition of $L(z, \chi)^2$ on $\mathrm{Re}(z) > 1$ into the truncated polynomial
`divisorDirichletPoly χ M z` and its convergent tail over $n > M$. -/
theorem LFunction_sq_eq_divisorDirichletPoly_add_tail {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M : ℕ) {z : ℂ} (hz : 1 < z.re) :
    χ.LFunction z ^ 2 =
      divisorDirichletPoly χ M z +
        ∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ (M + 1 + k) *
          ((M + 1 + k : ℕ) : ℂ) ^ (-z) := by
  let termFn : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ((n.divisors.card : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-z)
  have hsum : Summable termFn := summable_divisor_mul_char_cpow_neg χ hz
  rw [LFunction_sq_eq_tsum_divisor χ hz, ← hsum.sum_add_tsum_nat_add (M + 1)]
  congr 1
  · have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), show termFn 0 = 0 from rfl, zero_add,
      divisorDirichletPoly_def]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [termFn, hn0]
  · refine tsum_congr fun k ↦ ?_
    have hk_eq : k + (M + 1) = M + 1 + k := by omega
    simp [termFn, hk_eq]

end DirichletCharacter

/-! ### Section 2: Gaussian kernel decay, Cauchy–Schwarz, and vertical strip shifts -/

namespace Real

/-- Quantitative absorption of polynomial growth $(1 + |v|)^K$ into Gaussian decay
$\exp(-v^2)$ against the two-sided exponential $\exp(-|v|)$. -/
theorem pow_one_add_abs_mul_exp_neg_sq_le (K : ℕ) (v : ℝ) :
    (1 + |v|) ^ K * Real.exp (-(v ^ 2)) ≤
      (2 * ((K : ℝ) + 1)) ^ K * Real.exp 1 * Real.exp (-|v|) := by
  set m : ℝ := 2 * ((K : ℝ) + 1)
  have hm_pos : 0 < m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have h1 : 1 + |v| ≤ m * Real.exp (|v| / m) := by
    calc 1 + |v| ≤ m + |v| := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) K]
      _ = m * (|v| / m + 1) := by field_simp [hm_pos.ne']; ring
      _ ≤ m * Real.exp (|v| / m) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|v| / m)) hm_pos.le
  have hpow : (1 + |v|) ^ K ≤ m ^ K * Real.exp ((K : ℝ) / m * |v|) := by
    calc (1 + |v|) ^ K ≤ (m * Real.exp (|v| / m)) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = m ^ K * Real.exp ((K : ℝ) / m * |v|) := by
          rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
  have hKm : (K : ℝ) / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; dsimp [m]; linarith
  have hexp_le : (K : ℝ) / m * |v| - v ^ 2 ≤ 1 - |v| := by
    have := mul_le_mul_of_nonneg_right hKm (abs_nonneg v)
    nlinarith [sq_abs v, sq_nonneg (|v| - 3 / 4)]
  calc (1 + |v|) ^ K * Real.exp (-(v ^ 2))
      ≤ m ^ K * Real.exp ((K : ℝ) / m * |v| - v ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ m ^ K * Real.exp 1 * Real.exp (-|v|) := by
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

/-- Integrability of the two-sided exponential kernel $v \mapsto \exp(-|v|)$ on $\mathbb{R}$. -/
theorem integrable_exp_neg_abs : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact IntegrableOn.union
    ((integrableOn_exp_mul_Iic one_pos 0).congr_fun
      (fun v hv ↦ by rw [abs_of_nonpos hv]; ring_nf) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun v hv ↦ by rw [abs_of_pos hv]; ring_nf) measurableSet_Ioi)

/-- Upper bound $\int_{-\infty}^\infty \exp(-|v|)\,dv \le 2$. -/
theorem integral_exp_neg_abs_le : (∫ v : ℝ, Real.exp (-|v|)) ≤ 2 := by
  have hi_pos : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hi_neg : IntegrableOn (fun v : ℝ ↦ Real.exp v) (Set.Iic 0) volume := by
    simpa using integrableOn_exp_mul_Iic one_pos 0
  have hpos_le : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v)) ≤ 1 := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi_pos tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-x)) x := fun x _ ↦
      (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).neg).congr_deriv (by ring)
    dsimp only [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 R)]
    simp only [neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-R)]
  have hneg_le : (∫ v in Set.Iic (0 : ℝ), Real.exp v) ≤ 1 := by
    refine le_of_tendsto
      (intervalIntegral_tendsto_integral_Iic 0 hi_neg tendsto_neg_atTop_atBot) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
      (Real.continuous_exp.intervalIntegrable (-R) 0), Real.exp_zero]
    linarith [Real.exp_pos (-R)]
  have hsplit : (∫ v : ℝ, Real.exp (-|v|)) =
      (∫ v in Set.Iic (0 : ℝ), Real.exp (-|v|)) + ∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_exp_neg_abs.integrableOn integrable_exp_neg_abs.integrableOn]
  have heq_neg : (∫ v in Set.Iic (0 : ℝ), Real.exp (-|v|)) = ∫ v in Set.Iic (0 : ℝ), Real.exp v :=
    setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by rw [abs_of_nonpos hv, neg_neg]
  have heq_pos : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|)) =
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
  linarith

private lemma integral_exp_neg_abs_pos : 0 < ∫ v : ℝ, Real.exp (-|v|) := by
  refine (intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-|v|)).intervalIntegrable 0 1)
    (fun _ ↦ Real.exp_pos _) zero_lt_one).trans_le ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_le_integral integrable_exp_neg_abs
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma hasDerivAt_neg_add_one_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(u + 1) * Real.exp (-u)) (x * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
  have h2 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
  exact (h1.mul h2).congr_deriv (by dsimp; ring)

private lemma hasDerivAt_one_sub_mul_exp (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.exp u) ((-x) * Real.exp x) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  exact (h1.mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)

private lemma integrableOn_mul_exp_neg_Ioi :
    IntegrableOn (fun v : ℝ ↦ v * Real.exp (-v)) (Set.Ioi 0) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (ι := ℝ) (l := atTop)
    (b := fun R : ℝ ↦ R) 1 0
    (fun R ↦ ((by fun_prop : Continuous fun v : ℝ ↦ v * Real.exp (-v)).integrableOn_Ioc))
    tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hcongr : (∫ x in (0 : ℝ)..R, ‖x * Real.exp (-x)‖) = ∫ x in (0 : ℝ)..R, x * Real.exp (-x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hR] at hx
      exact Real.norm_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_neg_add_one_mul_exp_neg x)
    ((by fun_prop : Continuous fun v : ℝ ↦ v * Real.exp (-v)).intervalIntegrable 0 R)]
  simp only [zero_add, neg_zero, Real.exp_zero]
  have hnn : 0 ≤ (R + 1) * Real.exp (-R) := by positivity
  linarith

private lemma integrableOn_neg_mul_exp_Iic :
    IntegrableOn (fun v : ℝ ↦ (-v) * Real.exp v) (Set.Iic 0) volume := by
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (ι := ℝ) (l := atTop)
    (a := fun R : ℝ ↦ -R) 1 0
    (fun R ↦ ((by fun_prop : Continuous fun v : ℝ ↦ (-v) * Real.exp v).integrableOn_Ioc))
    tendsto_neg_atTop_atBot ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hcongr : (∫ x in (-R)..(0 : ℝ), ‖(-x) * Real.exp x‖) =
      ∫ x in (-R)..(0 : ℝ), (-x) * Real.exp x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact Real.norm_of_nonneg (mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_one_sub_mul_exp x)
    ((by fun_prop : Continuous fun v : ℝ ↦ (-v) * Real.exp v).intervalIntegrable (-R) 0)]
  simp only [sub_zero, one_mul, Real.exp_zero]
  have hnn : 0 ≤ (1 - (-R)) * Real.exp (-R) := mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- Integrability of $v \mapsto |v| \exp(-|v|)$ on $\mathbb{R}$. -/
theorem integrable_abs_mul_exp_neg_abs :
    Integrable (fun v : ℝ ↦ |v| * Real.exp (-|v|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact IntegrableOn.union
    (integrableOn_neg_mul_exp_Iic.congr_fun
      (fun v hv ↦ by rw [abs_of_nonpos hv, neg_neg]) measurableSet_Iic)
    (integrableOn_mul_exp_neg_Ioi.congr_fun
      (fun v hv ↦ by rw [abs_of_pos hv]) measurableSet_Ioi)

/-- Upper bound $\int_{-\infty}^\infty |v| \exp(-|v|)\,dv \le 2$. -/
theorem integral_abs_mul_exp_neg_abs_le : (∫ v : ℝ, |v| * Real.exp (-|v|)) ≤ 2 := by
  have hpos_le : (∫ v in Set.Ioi (0 : ℝ), v * Real.exp (-v)) ≤ 1 := by
    refine le_of_tendsto
      (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_mul_exp_neg_Ioi tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    dsimp only [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_add_one_mul_exp_neg x)
      ((by fun_prop : Continuous fun v : ℝ ↦ v * Real.exp (-v)).intervalIntegrable 0 R)]
    simp only [zero_add, neg_zero, Real.exp_zero]
    have hnn : 0 ≤ (R + 1) * Real.exp (-R) := by positivity
    linarith
  have hneg_le : (∫ v in Set.Iic (0 : ℝ), (-v) * Real.exp v) ≤ 1 := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Iic 0 integrableOn_neg_mul_exp_Iic
      tendsto_neg_atTop_atBot) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_one_sub_mul_exp x)
      ((by fun_prop : Continuous fun v : ℝ ↦ (-v) * Real.exp v).intervalIntegrable (-R) 0)]
    simp only [sub_zero, one_mul, Real.exp_zero]
    have hnn : 0 ≤ (1 - (-R)) * Real.exp (-R) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hsplit : (∫ v : ℝ, |v| * Real.exp (-|v|)) =
      (∫ v in Set.Iic (0 : ℝ), |v| * Real.exp (-|v|)) +
        ∫ v in Set.Ioi (0 : ℝ), |v| * Real.exp (-|v|) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_abs_mul_exp_neg_abs.integrableOn integrable_abs_mul_exp_neg_abs.integrableOn]
  have heq_neg : (∫ v in Set.Iic (0 : ℝ), |v| * Real.exp (-|v|)) =
      ∫ v in Set.Iic (0 : ℝ), (-v) * Real.exp v :=
    setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by rw [abs_of_nonpos hv, neg_neg]
  have heq_pos : (∫ v in Set.Ioi (0 : ℝ), |v| * Real.exp (-|v|)) =
      ∫ v in Set.Ioi (0 : ℝ), v * Real.exp (-v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
  linarith

/-- Weighted Cauchy–Schwarz inequality for the kernel $\exp(-|v|)$:
$(\int \exp(-|v|) g(v)\,dv)^2 \le 2 \int \exp(-|v|) g(v)^2\,dv$. -/
theorem sq_integral_exp_neg_abs_mul_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    {B : ℝ} (hg_nn : ∀ v : ℝ, 0 ≤ g v) (hg_bd : ∀ v : ℝ, g v ≤ B) :
    (∫ v : ℝ, Real.exp (-|v|) * g v) ^ 2 ≤ 2 * ∫ v : ℝ, Real.exp (-|v|) * (g v) ^ 2 := by
  have hint_w : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) volume := integrable_exp_neg_abs
  have hint_wg : Integrable (fun v : ℝ ↦ Real.exp (-|v|) * g v) volume :=
    (hint_w.const_mul B).mono'
      (by fun_prop : Continuous fun v ↦ Real.exp (-|v|) * g v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn v)), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hg_bd v) (Real.exp_pos _).le)
  have hint_wg2 : Integrable (fun v : ℝ ↦ Real.exp (-|v|) * (g v) ^ 2) volume :=
    (hint_w.const_mul (B ^ 2)).mono'
      (by fun_prop : Continuous fun v ↦ Real.exp (-|v|) * (g v) ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity), mul_comm (B ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg_nn v) (hg_bd v) 2)
          (Real.exp_pos _).le)
  set I₀ : ℝ := ∫ v : ℝ, Real.exp (-|v|)
  have hI₀_pos : 0 < I₀ := integral_exp_neg_abs_pos
  set μ : ℝ := (∫ v : ℝ, Real.exp (-|v|) * g v) / I₀
  have hnn : 0 ≤ ∫ v : ℝ, Real.exp (-|v|) * (g v - μ) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h1 := integral_sub hint_wg2 (hint_wg.const_mul (2 * μ))
  have h2 := integral_add (hint_wg2.sub (hint_wg.const_mul (2 * μ))) (hint_w.const_mul (μ ^ 2))
  simp only [Pi.sub_apply] at h1 h2
  have hcongr : (∫ v : ℝ, Real.exp (-|v|) * (g v - μ) ^ 2) =
      ∫ v : ℝ, (Real.exp (-|v|) * (g v) ^ 2 - 2 * μ * (Real.exp (-|v|) * g v)) +
        μ ^ 2 * Real.exp (-|v|) :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
  rw [hcongr, h2, h1, integral_const_mul, integral_const_mul] at hnn
  have hμ_eq : μ * I₀ = ∫ v : ℝ, Real.exp (-|v|) * g v := div_mul_cancel₀ _ hI₀_pos.ne'
  rw [← hμ_eq] at hnn ⊢
  have hquad : (μ * I₀) ^ 2 ≤ I₀ * ∫ v : ℝ, Real.exp (-|v|) * (g v) ^ 2 := by
    calc (μ * I₀) ^ 2 = I₀ * (μ ^ 2 * I₀) := by ring
      _ ≤ I₀ * ∫ v : ℝ, Real.exp (-|v|) * (g v) ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) hI₀_pos.le
  exact hquad.trans (mul_le_mul_of_nonneg_right integral_exp_neg_abs_le
    (integral_nonneg fun v ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))

end Real

namespace Complex

/-- Norm of the Gaussian kernel along a vertical line:
$\|\exp((u + i v)^2)\| = \exp(u^2) \exp(-v^2)$. -/
theorem norm_cexp_sq_add_mul_I (u v : ℝ) :
    ‖Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2)‖ = Real.exp (u ^ 2) * Real.exp (-(v ^ 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1; simp [sq, Complex.mul_re]; ring

/-- Vertical integrability of functions with Gaussian decay on a vertical strip
$a \le \mathrm{Re}(z) \le b$. -/
theorem integrable_vertical_of_gaussian_strip {a b : ℝ} {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f {z : ℂ | a ≤ z.re ∧ z.re ≤ b}) {C : ℝ} (hC : 0 ≤ C) {K : ℕ}
    (hf_bd : ∀ u ∈ Set.Icc a b, ∀ v : ℝ,
      ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + |v|) ^ K * Real.exp (-(v ^ 2)))
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    Integrable (fun v : ℝ ↦ f ((u : ℂ) + (v : ℂ) * I)) volume := by
  have hcont : Continuous (fun v : ℝ ↦ f ((u : ℂ) + (v : ℂ) * I)) :=
    hf_cont.comp_continuous (by fun_prop) fun v ↦ by simp [hu.1, hu.2]
  set B_K : ℝ := C * ((2 * ((K : ℝ) + 1)) ^ K * Real.exp 1)
  refine (Real.integrable_exp_neg_abs.const_mul B_K).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  exact (hf_bd u hu v).trans <| by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left
      (Real.pow_one_add_abs_mul_exp_neg_sq_le K v) hC).trans_eq (by dsimp [B_K]; ring)

private lemma tendsto_horiz_of_gaussian_bound {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    {C V₀ : ℝ} (hC : 0 ≤ C) {K : ℕ}
    (hf_bd : ∀ V : ℝ, V₀ ≤ V → ∀ u ∈ Set.Icc a b,
      ‖f ((u : ℂ) + (V : ℂ) * I)‖ ≤ C * (1 + |V|) ^ K * Real.exp (-(V ^ 2)) ∧
      ‖f ((u : ℂ) + ((-V : ℝ) : ℂ) * I)‖ ≤ C * (1 + |V|) ^ K * Real.exp (-(V ^ 2))) :
    Tendsto (fun V : ℝ ↦ ∫ u in a..b, f ((u : ℂ) + (V : ℂ) * I)) atTop (𝓝 0) ∧
    Tendsto (fun V : ℝ ↦ ∫ u in a..b, f ((u : ℂ) + ((-V : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  set B_K : ℝ := C * ((2 * ((K : ℝ) + 1)) ^ K * Real.exp 1) * |b - a|
  have htend_rhs : Tendsto (fun V : ℝ ↦ B_K * Real.exp (-V)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul B_K
  have hpoint : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      Tendsto (fun V : ℝ ↦ ∫ u in a..b, f ((u : ℂ) + ((σ * V : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    fun σ hσ ↦ squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop (max 0 V₀)] with V hV
      have hV0 : 0 ≤ V := (le_max_left 0 V₀).trans hV
      have hVV₀ : V₀ ≤ V := (le_max_right 0 V₀).trans hV
      set C_V : ℝ := C * ((2 * ((K : ℝ) + 1)) ^ K * Real.exp 1) * Real.exp (-V)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_V) fun u hu ↦ ?_).trans_eq
        (by dsimp [C_V, B_K]; ring)
      rw [Set.uIoc_of_le hab] at hu
      have hbd_u : ‖f ((u : ℂ) + ((σ * V : ℝ) : ℂ) * I)‖ ≤
          C * (1 + |V|) ^ K * Real.exp (-(V ^ 2)) := by
        rcases hσ with rfl | rfl
        · simpa using (hf_bd V hVV₀ u ⟨hu.1.le, hu.2⟩).1
        · simpa using (hf_bd V hVV₀ u ⟨hu.1.le, hu.2⟩).2
      exact hbd_u.trans <| by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (Real.pow_one_add_abs_mul_exp_neg_sq_le K V)
          hC).trans_eq (by dsimp [C_V]; rw [abs_of_nonneg hV0]; ring)) htend_rhs
  exact ⟨by simpa using hpoint 1 (Or.inl rfl), by simpa using hpoint (-1) (Or.inr rfl)⟩

/-- Vertical-strip Cauchy contour shift for holomorphic functions with Gaussian decay on
$a \le \mathrm{Re}(z) \le b$. -/
theorem vertical_integral_eq_of_gaussian_strip {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    {C : ℝ} (hC : 0 ≤ C) {K : ℕ}
    (hf_bd : ∀ u ∈ Set.Icc a b, ∀ v : ℝ,
      ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + |v|) ^ K * Real.exp (-(v ^ 2))) :
    (∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * I)) = ∫ v : ℝ, f ((b : ℂ) + (v : ℂ) * I) := by
  have hint_a := integrable_vertical_of_gaussian_strip hf_diff.continuousOn hC hf_bd ⟨le_rfl, hab⟩
  have hint_b := integrable_vertical_of_gaussian_strip hf_diff.continuousOn hC hf_bd ⟨hab, le_rfl⟩
  obtain ⟨htop, hbot⟩ := tendsto_horiz_of_gaussian_bound hab hC (V₀ := 0) fun V _ u hu ↦
    ⟨hf_bd u hu V, by simpa using hf_bd u hu (-V)⟩
  have hrect : ∀ V : ℝ, 0 ≤ V →
      (∫ u in a..b, f ((u : ℂ) + ((-V : ℝ) : ℂ) * I)) -
        (∫ u in a..b, f ((u : ℂ) + (V : ℂ) * I)) +
        I * (∫ v in (-V)..V, f ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-V)..V, f ((a : ℂ) + (v : ℂ) * I)) = 0 := fun V _ ↦ by
    set z_bl : ℂ := (a : ℂ) + ((-V : ℝ) : ℂ) * I
    set w_tr : ℂ := (b : ℂ) + (V : ℂ) * I
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z_bl w_tr
      (hf_diff.mono fun z hz ↦ by
        have hre := hz.1
        simp only [z_bl, w_tr, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] at hre
        rwa [Set.uIcc_of_le hab] at hre)
    simpa [z_bl, w_tr, smul_eq_mul] using hcauchy
  have hvert_a := intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hvert_b := intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hvert_b.const_mul I)).sub (hvert_a.const_mul I)
  have heq0 := tendsto_nhds_unique (hlim.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with V hV using hrect V hV)) tendsto_const_nhds
  simp only [sub_zero, zero_add] at heq0
  have hsub : I * ((∫ v : ℝ, f ((b : ℂ) + (v : ℂ) * I)) -
      ∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * I)) = 0 := by linear_combination heq0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero)).symm

private lemma integrable_exp_sq_div_line {u : ℝ} (hu : u ≠ 0) :
    Integrable (fun v : ℝ ↦
      Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2) / ((u : ℂ) + (v : ℂ) * I)) volume := by
  have hne : ∀ v : ℝ, ((u : ℂ) + (v : ℂ) * I) ≠ 0 := fun v h ↦
    hu (by simpa using congrArg Complex.re h)
  have hcont : Continuous (fun v : ℝ ↦
      Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2) / ((u : ℂ) + (v : ℂ) * I)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2)).div
      (by fun_prop) hne
  set B : ℝ := Real.exp (u ^ 2) / |u| * Real.exp 1
  refine (Real.integrable_exp_neg_abs.const_mul B).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hnorm_ge : |u| ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
    simpa using Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * I)
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hgauss := Real.pow_one_add_abs_mul_exp_neg_sq_le 0 v
  simp only [pow_zero, Nat.cast_zero, zero_add, one_mul] at hgauss
  rw [norm_div, norm_cexp_sq_add_mul_I]
  calc Real.exp (u ^ 2) * Real.exp (-(v ^ 2)) / ‖(u : ℂ) + (v : ℂ) * I‖
      ≤ Real.exp (u ^ 2) * Real.exp (-(v ^ 2)) / |u| :=
        div_le_div_of_nonneg_left (by positivity) hu_pos hnorm_ge
    _ = Real.exp (u ^ 2) / |u| * Real.exp (-(v ^ 2)) := by ring
    _ ≤ Real.exp (u ^ 2) / |u| * (Real.exp 1 * Real.exp (-|v|)) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = B * Real.exp (-|v|) := by dsimp [B]; ring

private lemma vertical_integral_exp_sq_div_sub {A : ℝ} (hA : 0 < A) :
    (∫ v : ℝ, Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I)) -
      (∫ v : ℝ, Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
        (((-A : ℝ) : ℂ) + (v : ℂ) * I)) =
      2 * (Real.pi : ℂ) := by
  set E : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  set g₀ : ℂ → ℂ := dslope E 0
  have hE : Differentiable ℂ E := fun z ↦ (differentiableAt_id.pow 2).cexp
  have hg₀ : Differentiable ℂ g₀ := fun z ↦ ((hE.analyticAt z).dslope 0).differentiableAt
  have hne_pos : ∀ v : ℝ, ((A : ℂ) + (v : ℂ) * I) ≠ 0 := fun v h ↦ by
    have : A = 0 := by simpa using congrArg Complex.re h
    linarith
  have hne_neg : ∀ v : ℝ, (((-A : ℝ) : ℂ) + (v : ℂ) * I) ≠ 0 := fun v h ↦ by
    have : -A = 0 := by simpa using congrArg Complex.re h
    linarith
  have hE_split : ∀ {z : ℂ}, z ≠ 0 → E z / z = g₀ z + z⁻¹ := fun {z} hz ↦ by
    have hsmul := sub_smul_dslope E 0 z
    simp only [sub_zero, smul_eq_mul, E, zero_pow two_ne_zero, Complex.exp_zero] at hsmul
    have hEq : E z = z * g₀ z + 1 := by dsimp [E, g₀]; linear_combination -hsmul
    rw [hEq, add_div, mul_div_cancel_left₀ _ hz, one_div]
  have hint_pos := integrable_exp_sq_div_line hA.ne'
  have hint_neg := integrable_exp_sq_div_line (neg_ne_zero.mpr hA.ne')
  have htend_lhs : Tendsto (fun V : ℝ ↦
      (∫ v in (-V)..V, E ((A : ℂ) + (v : ℂ) * I) / ((A : ℂ) + (v : ℂ) * I)) -
        ∫ v in (-V)..V, E (((-A : ℝ) : ℂ) + (v : ℂ) * I) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 ((∫ v : ℝ, E ((A : ℂ) + (v : ℂ) * I) / ((A : ℂ) + (v : ℂ) * I)) -
        ∫ v : ℝ, E (((-A : ℝ) : ℂ) + (v : ℂ) * I) / (((-A : ℝ) : ℂ) + (v : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id)
  have hhoriz : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Tendsto (fun V : ℝ ↦ ∫ u in (-A)..A, g₀ ((u : ℂ) + ((σ * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    set C₀ : ℝ := (Real.exp (A ^ 2) + 1) * |A - -A|
    have ht0 : Tendsto (fun V : ℝ ↦ C₀ / V) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
    have hV_pos : 0 < V := by linarith
    have hpt : ∀ u ∈ Set.uIoc (-A) A,
        ‖g₀ ((u : ℂ) + ((σ * V : ℝ) : ℂ) * I)‖ ≤ (Real.exp (A ^ 2) + 1) / V := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      set z : ℂ := (u : ℂ) + ((σ * V : ℝ) : ℂ) * I
      have hz_im : |z.im| = V := by
        rcases hσ with rfl | rfl <;> simp [z, abs_of_pos hV_pos]
      have hz_norm : V ≤ ‖z‖ := hz_im ▸ Complex.abs_im_le_norm z
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; linarith
      have hg₀_eq : g₀ z = (E z - 1) / z := by
        dsimp [g₀]
        rw [dslope_of_ne E hz_ne, slope_def_field, sub_zero]
        simp [E]
      have hu_sq : u ^ 2 ≤ A ^ 2 := by
        rw [sq_le_sq, abs_of_pos hA]
        exact abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hEz : ‖E z‖ ≤ Real.exp (A ^ 2) := by
        dsimp [E, z]
        rw [norm_cexp_sq_add_mul_I]
        calc Real.exp (u ^ 2) * Real.exp (-((σ * V) ^ 2))
            ≤ Real.exp (A ^ 2) * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by nlinarith)
          _ = Real.exp (A ^ 2) := mul_one _
      rw [hg₀_eq, norm_div]
      calc ‖E z - 1‖ / ‖z‖ ≤ (‖E z‖ + 1) / ‖z‖ := by
            gcongr; simpa using norm_sub_le (E z) 1
        _ ≤ (Real.exp (A ^ 2) + 1) / V :=
            div_le_div₀ (by positivity) (by linarith) hV_pos hz_norm
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
    dsimp [C₀]; ring
  have hg₀_diff_tend : Tendsto (fun V : ℝ ↦
      (∫ v in (-V)..V, g₀ ((A : ℂ) + (v : ℂ) * I)) -
        ∫ v in (-V)..V, g₀ (((-A : ℝ) : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
    have htop := hhoriz 1 (Or.inl rfl)
    have hbot := hhoriz (-1) (Or.inr rfl)
    have hcomb : Tendsto (fun V : ℝ ↦
        (-I) * ((∫ u in (-A)..A, g₀ ((u : ℂ) + ((1 * V : ℝ) : ℂ) * I)) -
          ∫ u in (-A)..A, g₀ ((u : ℂ) + ((-1 * V : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
      simpa using (htop.sub hbot).const_mul (-I)
    refine hcomb.congr fun V ↦ ?_
    set z_bl : ℂ := ((-A : ℝ) : ℂ) + ((-V : ℝ) : ℂ) * I
    set w_tr : ℂ := (A : ℂ) + (V : ℂ) * I
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g₀ z_bl w_tr
      hg₀.differentiableOn
    have hz_re : z_bl.re = -A := by simp [z_bl]
    have hw_re : w_tr.re = A := by simp [w_tr]
    have hz_im : z_bl.im = -V := by simp [z_bl]
    have hw_im : w_tr.im = V := by simp [w_tr]
    rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
    simp only [smul_eq_mul, one_mul, neg_one_mul] at hcauchy ⊢
    calc (-I) * ((∫ u in (-A)..A, g₀ ((u : ℂ) + (V : ℂ) * I)) -
            ∫ u in (-A)..A, g₀ ((u : ℂ) + ((-V : ℝ) : ℂ) * I))
        = (-I) * (I * ((∫ v in (-V)..V, g₀ ((A : ℂ) + (v : ℂ) * I)) -
            ∫ v in (-V)..V, g₀ (((-A : ℝ) : ℂ) + (v : ℂ) * I))) := by
          congr 1; linear_combination -hcauchy
      _ = (∫ v in (-V)..V, g₀ ((A : ℂ) + (v : ℂ) * I)) -
            ∫ v in (-V)..V, g₀ (((-A : ℝ) : ℂ) + (v : ℂ) * I) := by
          rw [← mul_assoc, show (-I) * I = (1 : ℂ) by simp, one_mul]
  have hinv_tend : Tendsto (fun V : ℝ ↦
      (∫ v in (-V)..V, ((A : ℂ) + (v : ℂ) * I)⁻¹) -
        ∫ v in (-V)..V, (((-A : ℝ) : ℂ) + (v : ℂ) * I)⁻¹) atTop
      (𝓝 (2 * (Real.pi : ℂ))) := by
    have hreal_tend : Tendsto (fun V : ℝ ↦ ((4 * Real.arctan (V / A) : ℝ) : ℂ)) atTop
        (𝓝 (2 * (Real.pi : ℂ))) := by
      have hdiv : Tendsto (fun V : ℝ ↦ V / A) atTop atTop :=
        tendsto_id.atTop_div_const hA
      have harc : Tendsto (fun V : ℝ ↦ 4 * Real.arctan (V / A)) atTop
          (𝓝 (4 * (Real.pi / 2))) :=
        ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hdiv).const_mul 4
      rw [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring] at harc
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.continuous_ofReal.tendsto (2 * Real.pi)).comp harc
    refine hreal_tend.congr fun V ↦ ?_
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ ((A : ℂ) + (v : ℂ) * I)⁻¹) volume (-V) V :=
      ((by fun_prop : Continuous fun v : ℝ ↦ (A : ℂ) + (v : ℂ) * I).inv₀ hne_pos)
        |>.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun v : ℝ ↦ (((-A : ℝ) : ℂ) + (v : ℂ) * I)⁻¹)
        volume (-V) V :=
      ((by fun_prop : Continuous fun v : ℝ ↦ ((-A : ℝ) : ℂ) + (v : ℂ) * I).inv₀ hne_neg)
        |>.intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt_eq : ∀ v : ℝ, ((A : ℂ) + (v : ℂ) * I)⁻¹ - (((-A : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ =
        ((2 * A / (A ^ 2 + v ^ 2) : ℝ) : ℂ) := fun v ↦ by
      have hden : ((A ^ 2 + v ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hz1 := hne_pos v
      have hz2 := hne_neg v
      push_cast at hz2 hden ⊢
      field_simp [hz1, hz2, hden]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hpt_eq]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have hderiv : ∀ x ∈ Set.uIcc (-V) V,
        HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (u / A)) (2 * A / (A ^ 2 + x ^ 2)) x :=
      fun x _ ↦ by
        have hd := (((Real.hasDerivAt_arctan (x / A)).comp x
          ((hasDerivAt_id x).div_const A)).const_mul 2)
        refine hd.congr_deriv ?_
        have hA_ne : A ≠ 0 := hA.ne'
        field_simp [hA_ne]
    have hcont_r : IntervalIntegrable (fun x : ℝ ↦ 2 * A / (A ^ 2 + x ^ 2)) volume (-V) V :=
      ((continuous_const.div (by fun_prop) fun x ↦ by positivity).intervalIntegrable _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r, neg_div,
      Real.arctan_neg]
    ring
  have htend_rhs : Tendsto (fun V : ℝ ↦
      (∫ v in (-V)..V, E ((A : ℂ) + (v : ℂ) * I) / ((A : ℂ) + (v : ℂ) * I)) -
        ∫ v in (-V)..V, E (((-A : ℝ) : ℂ) + (v : ℂ) * I) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)) atTop (𝓝 (2 * (Real.pi : ℂ))) := by
    have hsum := hg₀_diff_tend.add hinv_tend
    rw [zero_add] at hsum
    refine hsum.congr fun V ↦ ?_
    have hg₀_pos : IntervalIntegrable (fun v : ℝ ↦ g₀ ((A : ℂ) + (v : ℂ) * I))
        volume (-V) V :=
      (hg₀.continuous.comp (by fun_prop)).intervalIntegrable _ _
    have hg₀_neg : IntervalIntegrable (fun v : ℝ ↦ g₀ (((-A : ℝ) : ℂ) + (v : ℂ) * I))
        volume (-V) V :=
      (hg₀.continuous.comp (by fun_prop)).intervalIntegrable _ _
    have hi_pos : IntervalIntegrable (fun v : ℝ ↦ ((A : ℂ) + (v : ℂ) * I)⁻¹) volume (-V) V :=
      ((by fun_prop : Continuous fun v : ℝ ↦ (A : ℂ) + (v : ℂ) * I).inv₀ hne_pos)
        |>.intervalIntegrable _ _
    have hi_neg : IntervalIntegrable (fun v : ℝ ↦ (((-A : ℝ) : ℂ) + (v : ℂ) * I)⁻¹)
        volume (-V) V :=
      ((by fun_prop : Continuous fun v : ℝ ↦ ((-A : ℝ) : ℂ) + (v : ℂ) * I).inv₀ hne_neg)
        |>.intervalIntegrable _ _
    have hsp1 : (∫ v in (-V)..V, E ((A : ℂ) + (v : ℂ) * I) / ((A : ℂ) + (v : ℂ) * I)) =
        (∫ v in (-V)..V, g₀ ((A : ℂ) + (v : ℂ) * I)) +
          ∫ v in (-V)..V, ((A : ℂ) + (v : ℂ) * I)⁻¹ := by
      simp_rw [hE_split (hne_pos _)]
      exact intervalIntegral.integral_add hg₀_pos hi_pos
    have hsp2 : (∫ v in (-V)..V, E (((-A : ℝ) : ℂ) + (v : ℂ) * I) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)) =
        (∫ v in (-V)..V, g₀ (((-A : ℝ) : ℂ) + (v : ℂ) * I)) +
          ∫ v in (-V)..V, (((-A : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
      simp_rw [hE_split (hne_neg _)]
      exact intervalIntegral.integral_add hg₀_neg hi_neg
    rw [hsp1, hsp2]
    ring
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Gaussian-kernel Cauchy residue identity at $0$ on a symmetric vertical strip
$|\mathrm{Re}(z)| \le A$ for entire functions of polynomial vertical growth. -/
theorem cauchy_gaussian_strip {A : ℝ} (hA : 0 < A) {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) {C : ℝ} (hC : 0 ≤ C) {K : ℕ}
    (hH_bd : ∀ u ∈ Set.Icc (-A) A, ∀ v : ℝ,
      ‖H ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + |v|) ^ K) :
    2 * (Real.pi : ℂ) * H 0 =
      (∫ v : ℝ, H ((A : ℂ) + (v : ℂ) * I) * Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) /
          ((A : ℂ) + (v : ℂ) * I)) -
        (∫ v : ℝ, H (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)) := by
  set g₁ : ℂ → ℂ := fun z ↦ dslope H 0 z * Complex.exp (z ^ 2)
  have hdH : Differentiable ℂ (dslope H 0) :=
    fun z ↦ ((hH.analyticAt z).dslope 0).differentiableAt
  have hg₁ : Differentiable ℂ g₁ :=
    fun z ↦ (hdH z).mul ((differentiableAt_id.pow 2).cexp)
  have hcomp : IsCompact (Set.Icc (-A) A ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hdH.continuous.continuousOn
  set C₁ : ℝ := (max 0 M₁ + C + ‖H 0‖) * Real.exp (A ^ 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hg₁_bd : ∀ u ∈ Set.Icc (-A) A, ∀ v : ℝ,
      ‖g₁ ((u : ℂ) + (v : ℂ) * I)‖ ≤ C₁ * (1 + |v|) ^ K * Real.exp (-(v ^ 2)) := by
    intro u hu v
    set z : ℂ := (u : ℂ) + (v : ℂ) * I
    have hpow_ge1 : (1 : ℝ) ≤ (1 + |v|) ^ K := one_le_pow₀ (by linarith [abs_nonneg v])
    have hd_bd : ‖dslope H 0 z‖ ≤ (max 0 M₁ + C + ‖H 0‖) * (1 + |v|) ^ K := by
      by_cases hv1 : |v| ≤ 1
      · have hz_mem : z ∈ Set.Icc (-A) A ×ℂ Set.Icc (-1 : ℝ) 1 := by
          rw [Complex.mem_reProdIm]
          refine ⟨?_, ?_⟩
          · simpa [z] using hu
          · simpa [z] using abs_le.mp hv1
        calc ‖dslope H 0 z‖ ≤ M₁ := hM₁ z hz_mem
          _ ≤ max 0 M₁ + C + ‖H 0‖ := by linarith [le_max_right 0 M₁, norm_nonneg (H 0)]
          _ = (max 0 M₁ + C + ‖H 0‖) * 1 := (mul_one _).symm
          _ ≤ (max 0 M₁ + C + ‖H 0‖) * (1 + |v|) ^ K :=
              mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
      · push Not at hv1
        have hz_im : 1 < ‖z‖ := by
          have : |v| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
          linarith
        have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_im; linarith
        rw [dslope_of_ne H hz_ne, slope_def_field, sub_zero, norm_div]
        calc ‖H z - H 0‖ / ‖z‖ ≤ (‖H z‖ + ‖H 0‖) / 1 :=
              div_le_div₀ (by positivity) (norm_sub_le _ _) zero_lt_one hz_im.le
          _ ≤ C * (1 + |v|) ^ K + ‖H 0‖ * (1 + |v|) ^ K := by
              rw [div_one]
              linarith [hH_bd u hu v, le_mul_of_one_le_right (norm_nonneg (H 0)) hpow_ge1]
          _ ≤ (max 0 M₁ + C + ‖H 0‖) * (1 + |v|) ^ K := by
              have : 0 ≤ max 0 M₁ * (1 + |v|) ^ K := by positivity
              linarith
    have hu_sq : u ^ 2 ≤ A ^ 2 := by
      rw [sq_le_sq, abs_of_pos hA]
      exact abs_le.mpr ⟨hu.1, hu.2⟩
    dsimp [g₁, z]
    rw [norm_mul, norm_cexp_sq_add_mul_I]
    calc ‖dslope H 0 ((u : ℂ) + (v : ℂ) * I)‖ * (Real.exp (u ^ 2) * Real.exp (-(v ^ 2)))
        ≤ ((max 0 M₁ + C + ‖H 0‖) * (1 + |v|) ^ K) *
            (Real.exp (A ^ 2) * Real.exp (-(v ^ 2))) := by
          gcongr
      _ = C₁ * (1 + |v|) ^ K * Real.exp (-(v ^ 2)) := by dsimp [C₁]; ring
  have hg₁_eq := vertical_integral_eq_of_gaussian_strip (by linarith : -A ≤ A)
    hg₁.differentiableOn hC₁ hg₁_bd
  have hg₁_int_pos := integrable_vertical_of_gaussian_strip hg₁.continuous.continuousOn hC₁
    hg₁_bd ⟨by linarith, le_rfl⟩
  have hg₁_int_neg := integrable_vertical_of_gaussian_strip hg₁.continuous.continuousOn hC₁
    hg₁_bd ⟨le_rfl, by linarith⟩
  have hE_int_pos := integrable_exp_sq_div_line hA.ne'
  have hE_int_neg := integrable_exp_sq_div_line (neg_ne_zero.mpr hA.ne')
  have hsplit : ∀ {z : ℂ}, z ≠ 0 →
      H z * Complex.exp (z ^ 2) / z = g₁ z + H 0 * (Complex.exp (z ^ 2) / z) := fun {z} hz ↦ by
    have hsmul := sub_smul_dslope H 0 z
    simp only [sub_zero, smul_eq_mul] at hsmul
    have hHz : H z = z * dslope H 0 z + H 0 := by linear_combination -hsmul
    dsimp [g₁]
    rw [hHz]
    field_simp [hz]
  have hne_pos : ∀ v : ℝ, ((A : ℂ) + (v : ℂ) * I) ≠ 0 := fun v h ↦ by
    have : A = 0 := by simpa using congrArg Complex.re h
    linarith
  have hne_neg : ∀ v : ℝ, (((-A : ℝ) : ℂ) + (v : ℂ) * I) ≠ 0 := fun v h ↦ by
    have : -A = 0 := by simpa using congrArg Complex.re h
    linarith
  have hint_split_pos :
      (∫ v : ℝ, H ((A : ℂ) + (v : ℂ) * I) * Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) /
          ((A : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ, g₁ ((A : ℂ) + (v : ℂ) * I)) +
          H 0 * ∫ v : ℝ,
            Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I) := by
    simp_rw [hsplit (hne_pos _)]
    rw [integral_add hg₁_int_pos (hE_int_pos.const_mul (H 0)), integral_const_mul]
  have hint_split_neg :
      (∫ v : ℝ, H (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ, g₁ (((-A : ℝ) : ℂ) + (v : ℂ) * I)) +
          H 0 * ∫ v : ℝ, Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
            (((-A : ℝ) : ℂ) + (v : ℂ) * I) := by
    simp_rw [hsplit (hne_neg _)]
    rw [integral_add hg₁_int_neg (hE_int_neg.const_mul (H 0)), integral_const_mul]
  rw [hint_split_pos, hint_split_neg, hg₁_eq]
  have hsub := vertical_integral_exp_sq_div_sub hA
  linear_combination -(H 0 * hsub)

end Complex

/-! ### Section 3: Archimedean functional-equation factor and divisor tail estimates -/

namespace DirichletCharacter

/-- Squared archimedean factor relating $L(1 - u, \chi)^2$ and $L(u, \chi^{-1})^2$ in the
asymmetric functional equation for primitive Dirichlet characters. -/
@[expose] noncomputable def archFactorSq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : ℂ) : ℂ :=
  let _ : Decidable χ.Even := Classical.propDecidable _
  if q = 1 then (Complex.Gammaℂ u * Complex.cos (π * u / 2)) ^ 2
  else if χ.Even then
    (χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * Complex.Gammaℂ u * Complex.cos (π * u / 2)) ^ 2
  else (χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * Complex.Gammaℂ u * Complex.sin (π * u / 2)) ^ 2

/-- Definitional expansion of `DirichletCharacter.archFactorSq`. -/
theorem archFactorSq_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℂ) :
    archFactorSq χ u =
      let _ : Decidable χ.Even := Classical.propDecidable _
      if q = 1 then (Complex.Gammaℂ u * Complex.cos (π * u / 2)) ^ 2
      else if χ.Even then
        (χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * Complex.Gammaℂ u * Complex.cos (π * u / 2)) ^ 2
      else
        (χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * Complex.Gammaℂ u * Complex.sin (π * u / 2)) ^ 2 :=
  rfl

/-- Holomorphicity of `archFactorSq χ` on the right half-plane $\mathrm{Re}(u) > 0$. -/
theorem differentiableOn_archFactorSq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (archFactorSq χ) {u : ℂ | 0 < u.re} := fun u hu ↦ by
  have hu_pos : 0 < u.re := hu
  have hGammaℂ : DifferentiableAt ℂ Complex.Gammaℂ u := by
    have hnot_neg : ∀ m : ℕ, u ≠ -(m : ℂ) := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show Complex.Gammaℂ = fun z : ℂ ↦ 2 * (2 * (π : ℂ)) ^ (-z) * Complex.Gamma z from
      funext Complex.Gammaℂ_def]
    exact ((differentiableAt_const _).mul
      (differentiableAt_id.neg.const_cpow (Or.inl h2pi))).mul
      (Complex.differentiableAt_Gamma u hnot_neg)
  have hqpow : DifferentiableAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (z - 1 / 2)) u :=
    (differentiableAt_id.sub_const _).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hcos : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cos (π * z / 2)) u :=
    Complex.differentiable_cos.differentiableAt.comp u
      (((differentiableAt_const _).mul differentiableAt_id).div_const _)
  have hsin : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin (π * z / 2)) u :=
    Complex.differentiable_sin.differentiableAt.comp u
      (((differentiableAt_const _).mul differentiableAt_id).div_const _)
  rw [funext (archFactorSq_def χ)]; dsimp only; split_ifs
  · exact ((hGammaℂ.mul hcos).pow 2).differentiableWithinAt
  · exact ((((differentiableAt_const _).mul hqpow).mul hGammaℂ).mul hcos |>.pow 2)
      |>.differentiableWithinAt
  · exact ((((differentiableAt_const _).mul hqpow).mul hGammaℂ).mul hsin |>.pow 2)
      |>.differentiableWithinAt

private lemma norm_sin_pi_mul_div_two_le' (s : ℂ) :
    ‖Complex.sin (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
  rw [Complex.sin]
  have him1 : (-(π * s / 2) * I).re = π * s.im / 2 := by simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (π * s / 2 * I).re = -(π * s.im / 2) := by simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖((Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)) * I) / 2‖
      ≤ (‖Complex.exp (-(π * s / 2) * I)‖ + ‖Complex.exp (π * s / 2 * I)‖) / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
          gcongr; exact norm_sub_le _ _
    _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
          gcongr <;> nlinarith [le_abs_self s.im, neg_le_abs s.im, Real.pi_pos]
    _ = Real.exp (π * |s.im| / 2) := by ring

/-- Uniform Stirling-type upper bound on `archFactorSq χ u` across all primitive characters
and vertical strips $1 / 2 \le \mathrm{Re}(u) \le B$. -/
theorem exists_norm_archFactorSq_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ B →
        ‖archFactorSq χ u‖ ≤ C * ((q : ℝ) * (1 + |u.im|)) ^ (2 * (u.re - 1 / 2)) := by
  obtain ⟨C_even, hC_even, hfe_even⟩ := RiemannZeta.exists_norm_chi_factor_le hB
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  set C₀ : ℝ := max C_even (2 * c₂)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC_even (le_max_left _ _)
  refine ⟨C₀ ^ 2, by positivity, fun {q} _ χ hχ u hu_lo hu_hi ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcos_bd : ‖Complex.Gammaℂ u * Complex.cos (π * u / 2)‖ ≤
      C₀ * (1 + |u.im|) ^ (u.re - 1 / 2) := by
    rw [Complex.Gammaℂ_def]
    exact (hfe_even u hu_lo hu_hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsin_bd : ‖Complex.Gammaℂ u * Complex.sin (π * u / 2)‖ ≤
      C₀ * (1 + |u.im|) ^ (u.re - 1 / 2) := by
    have hGamma := (hst u (by linarith) hu_hi).2
    have h2pi : ‖(2 * (π : ℂ)) ^ (-u)‖ ≤ 1 := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
    rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖(2 * (π : ℂ)) ^ (-u)‖ * ‖Complex.Gamma u‖ * ‖Complex.sin (π * u / 2)‖
        ≤ 2 * 1 * (c₂ * (1 + |u.im|) ^ (u.re - 1 / 2) * Real.exp (-π * |u.im| / 2)) *
            Real.exp (π * |u.im| / 2) := by gcongr; exact norm_sin_pi_mul_div_two_le' u
      _ = 2 * c₂ * (1 + |u.im|) ^ (u.re - 1 / 2) *
            (Real.exp (-π * |u.im| / 2) * Real.exp (π * |u.im| / 2)) := by ring
      _ = 2 * c₂ * (1 + |u.im|) ^ (u.re - 1 / 2) := by
            rw [← Real.exp_add, show -π * |u.im| / 2 + π * |u.im| / 2 = 0 by ring,
              Real.exp_zero, mul_one]
      _ ≤ C₀ * (1 + |u.im|) ^ (u.re - 1 / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsq_combine : ∀ F : ℂ, ‖F‖ ≤ C₀ * ((q : ℝ) * (1 + |u.im|)) ^ (u.re - 1 / 2) →
      ‖F ^ 2‖ ≤ C₀ ^ 2 * ((q : ℝ) * (1 + |u.im|)) ^ (2 * (u.re - 1 / 2)) := fun F hF ↦ by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hF 2).trans_eq ?_
    rw [mul_pow, sq (((q : ℝ) * (1 + |u.im|)) ^ (u.re - 1 / 2)), ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hmul_q : ∀ G : ℂ, ‖G‖ ≤ C₀ * (1 + |u.im|) ^ (u.re - 1 / 2) →
      ‖χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * G‖ ≤
        C₀ * ((q : ℝ) * (1 + |u.im|)) ^ (u.re - 1 / 2) := fun G hG ↦ by
    rw [norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hχ, one_mul,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos,
      show (u - 1 / 2).re = u.re - 1 / 2 by simp]
    exact (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq
      (by rw [← mul_left_comm, ← Real.mul_rpow hq_pos.le (by positivity)])
  rw [archFactorSq_def]; dsimp only; split_ifs with hq1
  · subst hq1; exact hsq_combine _ (by simpa only [Nat.cast_one, one_mul] using hcos_bd)
  · exact hsq_combine _ (by rw [mul_assoc (_ * _)]; exact hmul_q _ hcos_bd)
  · exact hsq_combine _ (by rw [mul_assoc (_ * _)]; exact hmul_q _ hsin_bd)

/-- Functional equation for the square of a primitive Dirichlet $L$-function on
$\mathrm{Re}(u) > 1$. -/
theorem LFunction_one_sub_sq_eq_archFactorSq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {u : ℂ} (hu : 1 < u.re) :
    χ.LFunction (1 - u) ^ 2 = archFactorSq χ u * χ⁻¹.LFunction u ^ 2 := by
  have hu_pos : 0 < u.re := by linarith
  by_cases hq1 : q = 1
  · subst hq1
    rw [Subsingleton.elim χ 1, Subsingleton.elim (1 : DirichletCharacter ℂ 1)⁻¹ 1,
      LFunction_modOne_eq, archFactorSq_def]
    simp only [↓reduceIte]
    have hnot_neg : ∀ n : ℕ, u ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : u ≠ 1 := fun h ↦ by rw [h, one_re] at hu; exact lt_irrefl 1 hu
    rw [riemannZeta_one_sub hnot_neg hne1, ← Complex.Gammaℂ_def]; ring
  · have hne : χ ≠ 1 := fun h1 ↦ hq1 <| by
      have hc : χ.conductor = q := hχ; rw [h1, conductor_one] at hc; exact hc.symm
    rcases χ.even_or_odd with he | ho
    · rw [LFunction_one_sub_eq_of_even hχ hne he hu_pos, archFactorSq_def]
      simp only [hq1, he, ↓reduceIte]; ring
    · rw [LFunction_one_sub_eq_of_odd hχ hne ho hu_pos, archFactorSq_def]
      simp only [hq1, Odd.not_even χ ho, ↓reduceIte]; ring

private lemma tsum_divisor_tail_rpow_le {η : ℝ} (hη0 : 0 < η) {X : ℝ} (hX : 2 ≤ X) :
    let M : ℕ := ⌊X ^ (1 + η)⌋₊
    let A : ℝ := ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)
    (∑' k : ℕ, ((M + 1 + k).divisors.card : ℝ) *
        ((M + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (X / ((M + 1 + k : ℕ) : ℝ)) ^ A) ≤
      Nat.divisorRpowBoundConst (1 / 2) * (2 : ℝ) ^ (A - 1) := by
  intro M A
  have hA_ge2 : (2 : ℝ) ≤ A := by dsimp [A]; exact_mod_cast Nat.le_add_left 2 ⌈2 / η⌉₊
  have hX_pos : 0 < X := by linarith
  have hXpow_ge2 : 2 ≤ X ^ (1 + η) :=
    (Real.rpow_one 2).symm.le.trans ((Real.rpow_le_rpow (by norm_num) hX zero_le_one).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  have hM_ge2 : 2 ≤ M := Nat.le_floor hXpow_ge2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_half : (1 / 2 : ℝ) * X ^ (1 + η) ≤ (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith [Nat.lt_floor_add_one (X ^ (1 + η))]
  have hsum_rpow : Summable (fun k : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) ^ (-A)) :=
    ((summable_nat_add_iff (M + 1)).mpr ((Real.summable_nat_rpow (p := -A)).mpr
      (by linarith))).congr fun k ↦ by congr 2; omega
  have htail_rpow : (∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-A)) ≤ (M : ℝ) ^ (1 - A) := by
    have hcont_seg : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-A)) volume a b := fun a b ha hab ↦
      ContinuousOn.intervalIntegrable fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        exact (Real.continuousAt_rpow_const u (-A) (Or.inl (by linarith [hu.1]))).continuousWithinAt
    have hle_int : ∀ k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-A) ≤
        ∫ u in ((M : ℝ) + k)..((M : ℝ) + (k + 1 : ℕ)), u ^ (-A) := fun k ↦ by
      have hk_pos : (0 : ℝ) < (M : ℝ) + k := by positivity
      have hk_le : (M : ℝ) + k ≤ (M : ℝ) + (k + 1 : ℕ) := by push_cast; linarith
      calc ((M + 1 + k : ℕ) : ℝ) ^ (-A)
          = ∫ _ in ((M : ℝ) + k)..((M : ℝ) + (k + 1 : ℕ)), ((M + 1 + k : ℕ) : ℝ) ^ (-A) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ u in ((M : ℝ) + k)..((M : ℝ) + (k + 1 : ℕ)), u ^ (-A) :=
            intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
              (hcont_seg _ _ hk_pos hk_le) fun u hu ↦ Real.rpow_le_rpow_of_nonpos
                (lt_of_lt_of_le hk_pos hu.1) (by have := hu.2; push_cast at this ⊢; linarith)
                (by linarith)
    refine hsum_rpow.tsum_le_of_sum_range_le fun K ↦ ?_
    have hadj : ∑ k ∈ Finset.range K,
          (∫ u in ((M : ℝ) + k)..((M : ℝ) + (k + 1 : ℕ)), u ^ (-A)) =
        ∫ u in (M : ℝ)..((M : ℝ) + K), u ^ (-A) := by
      induction K with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_seg _ _ hM_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]))
          (hcont_seg _ _ (by positivity) (by push_cast; linarith))
    calc ∑ k ∈ Finset.range K, ((M + 1 + k : ℕ) : ℝ) ^ (-A)
        ≤ ∫ u in (M : ℝ)..((M : ℝ) + K), u ^ (-A) :=
          (Finset.sum_le_sum fun k _ ↦ hle_int k).trans_eq hadj
      _ = (((M : ℝ) + K) ^ (1 - A) - (M : ℝ) ^ (1 - A)) / (1 - A) := by
          have h0 : (0 : ℝ) ∉ Set.uIcc (M : ℝ) ((M : ℝ) + K) :=
            Set.notMem_uIcc_of_lt hM_pos (by positivity)
          rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -A + 1 = 1 - A by ring]
      _ ≤ (M : ℝ) ^ (1 - A) := by
          have hnn : 0 ≤ ((M : ℝ) + K) ^ (1 - A) := Real.rpow_nonneg (by positivity) _
          have hnum : (((M : ℝ) + K) ^ (1 - A) - (M : ℝ) ^ (1 - A)) / (1 - A) =
              ((M : ℝ) ^ (1 - A) - ((M : ℝ) + K) ^ (1 - A)) / (A - 1) := by
            field_simp [show 1 - A ≠ 0 by linarith, show A - 1 ≠ 0 by linarith]; ring
          rw [hnum]
          exact (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
            (div_le_self (Real.rpow_nonneg hM_pos.le _) (by linarith))
  set C_div : ℝ := Nat.divisorRpowBoundConst (1 / 2)
  have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos (by norm_num)
  have hterm_le : ∀ k : ℕ,
      ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (X / ((M + 1 + k : ℕ) : ℝ)) ^ A ≤
        C_div * X ^ A * ((M + 1 + k : ℕ) : ℝ) ^ (-A) := fun k ↦ by
    set n : ℕ := M + 1 + k
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by norm_num : (0 : ℝ) < 1 / 2) n
    have hprod1 : (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_div :=
      (mul_le_mul_of_nonneg_right htau (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one])
    calc (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (X / (n : ℝ)) ^ A
        ≤ C_div * (X / (n : ℝ)) ^ A :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ = C_div * X ^ A * (n : ℝ) ^ (-A) := by
          rw [Real.div_rpow hX_pos.le hn_pos.le, div_eq_mul_inv, Real.rpow_neg hn_pos.le]; ring
  have hsum_lhs : Summable (fun k : ℕ ↦
      ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (X / ((M + 1 + k : ℕ) : ℝ)) ^ A) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      (hsum_rpow.mul_left (C_div * X ^ A))
  have hMA : (M : ℝ) ^ (1 - A) ≤ (2 : ℝ) ^ (A - 1) * X ^ ((1 + η) * (1 - A)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM_half (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le, one_div,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    congr 2; ring
  have hXA_le : X ^ A * X ^ ((1 + η) * (1 - A)) ≤ 1 := by
    rw [← Real.rpow_add hX_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    have h1 : 2 ≤ η * (⌈2 / η⌉₊ : ℝ) := by
      simpa [mul_div_cancel₀ _ hη0.ne'] using
        mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / η)) hη0.le
    dsimp [A]; push_cast; linarith
  calc (∑' k : ℕ, ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (X / ((M + 1 + k : ℕ) : ℝ)) ^ A)
      ≤ C_div * X ^ A * ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-A) :=
        (hsum_lhs.tsum_le_tsum hterm_le (hsum_rpow.mul_left _)).trans_eq tsum_mul_left
    _ ≤ C_div * X ^ A * ((2 : ℝ) ^ (A - 1) * X ^ ((1 + η) * (1 - A))) :=
        mul_le_mul_of_nonneg_left (htail_rpow.trans hMA) (by positivity)
    _ ≤ C_div * (2 : ℝ) ^ (A - 1) := by
        rw [show C_div * X ^ A * ((2 : ℝ) ^ (A - 1) * X ^ ((1 + η) * (1 - A))) =
          C_div * (2 : ℝ) ^ (A - 1) * (X ^ A * X ^ ((1 + η) * (1 - A))) by ring]
        exact mul_le_of_le_one_right (by positivity) hXA_le

/-- Uniform tail estimate for the truncated divisor series $\sum_{n > M} \tau(n) \psi(n) n^{-w}$
weighted by $X^A$ on the vertical line $\mathrm{Re}(w) = 1 / 2 + A$ with
$M = \lfloor X^{1 + \eta} \rfloor_+$ and $A = \lceil 2 / \eta \rceil_+ + 2$. -/
theorem norm_divisor_tail_mul_rpow_le {η : ℝ} (hη : 0 < η) {X : ℝ} (hX : 2 ≤ X)
    {q : ℕ} (ψ : DirichletCharacter ℂ q) {w : ℂ}
    (hw : w.re = 1 / 2 + ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)) :
    let M : ℕ := ⌊X ^ (1 + η)⌋₊
    let A : ℝ := ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)
    ‖∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * ψ (M + 1 + k) *
        ((M + 1 + k : ℕ) : ℂ) ^ (-w)‖ * X ^ A ≤
      Nat.divisorRpowBoundConst (1 / 2) * (2 : ℝ) ^ (A - 1) := by
  have htail_main := tsum_divisor_tail_rpow_le hη hX
  dsimp only at htail_main ⊢
  set M : ℕ := ⌊X ^ (1 + η)⌋₊
  set A : ℝ := ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)
  have hX_pos : 0 < X := by linarith
  have hA_ge2 : (2 : ℝ) ≤ A := by dsimp [A]; exact_mod_cast Nat.le_add_left 2 ⌈2 / η⌉₊
  have hsum_dom : Summable (fun k : ℕ ↦
      ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-w.re)) :=
    ((summable_nat_add_iff (M + 1)).mpr
      (summable_divisor_rpow_neg (σ := w.re) (by linarith))).congr fun k ↦ by
      have hk : k + (M + 1) = M + 1 + k := by omega
      simp [hk]
  have hnorm_le : ∀ k : ℕ,
      ‖(((M + 1 + k).divisors.card : ℝ) : ℂ) * ψ (M + 1 + k) *
          ((M + 1 + k : ℕ) : ℂ) ^ (-w)‖ ≤
        ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-w.re) := fun k ↦ by
    have hn_pos : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hψ : ‖(ψ (M + 1 + k : ℕ) : ℂ)‖ ≤ 1 := ψ.norm_le_one ((M + 1 + k : ℕ) : ZMod q)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hψ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      show ((M + 1 + k : ℕ) : ℂ) = (((M + 1 + k : ℕ) : ℝ) : ℂ) from
        (Complex.ofReal_natCast _).symm,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hψ) (by positivity)
  have hsum_c : Summable (fun k : ℕ ↦ (((M + 1 + k).divisors.card : ℝ) : ℂ) * ψ (M + 1 + k) *
      ((M + 1 + k : ℕ) : ℂ) ^ (-w)) := Summable.of_norm_bounded hsum_dom hnorm_le
  have htsum_le : ‖∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * ψ (M + 1 + k) *
      ((M + 1 + k : ℕ) : ℂ) ^ (-w)‖ ≤
      ∑' k : ℕ, ((M + 1 + k).divisors.card : ℝ) * ((M + 1 + k : ℕ) : ℝ) ^ (-w.re) :=
    (norm_tsum_le_tsum_norm hsum_c.norm).trans (hsum_c.norm.tsum_le_tsum hnorm_le hsum_dom)
  refine (mul_le_mul_of_nonneg_right htsum_le (by positivity)).trans (le_trans (le_of_eq ?_)
    htail_main)
  rw [← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hn_pos : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_eq : -w.re = -(1 / 2 : ℝ) + (-A) := by rw [hw]; dsimp [A]; ring
  rw [hw_eq, Real.rpow_add hn_pos]
  simp_rw [Real.rpow_neg hn_pos.le, Real.div_rpow hX_pos.le hn_pos.le, div_eq_mul_inv]
  ring

end DirichletCharacter
