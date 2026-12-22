module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exterior Growth Bounds for Chebyshev Polynomials

This module establishes the hyperbolic representation and exterior monotonicity of first-kind
Chebyshev polynomials $T_n$ outside $(-1, 1)$, proves the Rivlin--Chebyshev exterior polynomial
growth inequality on $\{x \in \mathbb{R} : |x| \ge 1\}$ together with its rescaled symmetric
interval and trigonometric $\cos\rho$-subinterval forms, derives uniform hyperbolic upper bounds
on $|T_n(1 / \cos\rho)|$, and records concrete sharpness and degree-minimality witnesses.

## Main declarations

* `Polynomial.Chebyshev.T_eval_eq_cosh_mul_arcosh`: hyperbolic identity
  $T_n(x) = \cosh(n\,\mathrm{arcosh}(x))$ for $x \ge 1$.
* `Polynomial.Chebyshev.one_le_T_eval`, `Polynomial.Chebyshev.one_le_abs_T_eval`: exterior lower
  bounds $1 \le T_n(x)$ for $x \ge 1$ and $1 \le |T_n(x)|$ for $|x| \ge 1$.
* `Polynomial.Chebyshev.monotoneOn_T_eval`, `Polynomial.Chebyshev.strictMonoOn_T_eval`,
  `Polynomial.Chebyshev.abs_T_eval_mono`: exterior monotonicity of $T_n$ on $[1, \infty)$ and of
  $|T_n|$ in $|x|$ on $\{x : |x| \ge 1\}$.
* `Polynomial.Chebyshev.abs_eval_le_mul_T_of_abs_le`: Rivlin--Chebyshev exterior polynomial
  growth bound $|p(x)| \le M |T_n(x)|$ for $\deg p \le n$, $|p| \le M$ on $[-1, 1]$, and
  $1 \le |x|$.
* `Polynomial.Chebyshev.abs_eval_le_mul_T_on_Icc`,
  `Polynomial.Chebyshev.abs_eval_le_mul_T_inv_cos`: rescaled symmetric interval amplification on
  $[-a, a]$ from $[-c, c]$ and its specialization to $[-\cos\rho, \cos\rho] \subseteq [-1, 1]$.
* `Polynomial.Chebyshev.arcosh_inv_cos_eq_log`,
  `Polynomial.Chebyshev.arcosh_inv_cos_le_div_cos`: logarithmic identity and upper bound
  $\mathrm{arcosh}(1 / \cos\rho) \le \rho / \cos\rho$ for $0 \le \rho < \pi / 2$.
* `Polynomial.Chebyshev.abs_T_eval_inv_cos_le_cosh`,
  `Polynomial.Chebyshev.abs_T_eval_inv_cos_le_cosh_mul`,
  `Polynomial.Chebyshev.abs_T_eval_inv_cos_le_cosh_succ`: uniform hyperbolic upper bounds on
  $|T_n(1 / \cos\rho)|$.
* `Polynomial.Chebyshev.T_two_eval_two`,
  `Polynomial.Chebyshev.exists_poly_abs_eval_eq_T_exterior`,
  `Polynomial.Chebyshev.exists_poly_counterexample_degree_lt`: concrete sharpness and
  degree-minimality witnesses at $x = 2$.

## References

* Ludovico Bruni Bruno, Wolfgang Erb, *The Fekete problem in segmental polynomial
  interpolation*, arXiv:2403.09378 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial.Chebyshev

/-! ### Hyperbolic representation and exterior monotonicity -/

/-- Hyperbolic evaluation identity on $[1, \infty)$: for every $n \in \mathbb{N}$ and $x \ge 1$,
$T_n(x) = \cosh(n\,\mathrm{arcosh}(x))$. -/
theorem T_eval_eq_cosh_mul_arcosh {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ n).eval x = Real.cosh ((n : ℝ) * Real.arcosh x) := by
  nth_rw 1 [← Real.cosh_arcosh hx]
  rw [T_real_cosh, Int.cast_natCast]

/-- Lower bound on $[1, \infty)$: for every $n \in \mathbb{N}$ and $x \ge 1$,
$1 \le T_n(x)$. -/
theorem one_le_T_eval {n : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ (T ℝ n).eval x := by
  rw [T_eval_eq_cosh_mul_arcosh hx]
  exact Real.one_le_cosh _

private lemma abs_T_eval_eq_eval_abs {n : ℕ} {x : ℝ} (hx : 1 ≤ |x|) :
    |(T ℝ n).eval x| = (T ℝ n).eval |x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact abs_of_nonneg (zero_le_one.trans (one_le_T_eval hx))
  · have hx_neg : 1 ≤ -x := by rwa [abs_of_neg hx0] at hx
    have hneg : (T ℝ n).eval (-x) = (-1 : ℝ) ^ n * (T ℝ n).eval x := by
      rw [T_eval_neg, Int.cast_negOnePow_natCast]
    have habs : |(T ℝ n).eval x| = |(T ℝ n).eval (-x)| := by
      rw [hneg, abs_mul, abs_neg_one_pow, one_mul]
    rw [habs, abs_of_neg hx0, abs_of_nonneg (zero_le_one.trans (one_le_T_eval hx_neg))]

/-- Two-sided exterior lower bound: for every $n \in \mathbb{N}$ and $x \in \mathbb{R}$ with
$1 \le |x|$, we have $1 \le |T_n(x)|$. -/
theorem one_le_abs_T_eval {n : ℕ} {x : ℝ} (hx : 1 ≤ |x|) : 1 ≤ |(T ℝ n).eval x| := by
  rw [abs_T_eval_eq_eval_abs hx]
  exact one_le_T_eval hx

/-- Monotonicity of $T_n$ on $[1, \infty)$: for every $n \in \mathbb{N}$, the map
$x \mapsto T_n(x)$ is nondecreasing on $[1, \infty)$. -/
theorem monotoneOn_T_eval (n : ℕ) : MonotoneOn (fun x : ℝ ↦ (T ℝ n).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [T_eval_eq_cosh_mul_arcosh hx, T_eval_eq_cosh_mul_arcosh hy, Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.arcosh_nonneg hx)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.arcosh_nonneg hy))]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)).mpr hxy)
    (Nat.cast_nonneg n)

/-- Strict monotonicity of $T_n$ on $[1, \infty)$: for every $n \ge 1$, the map
$x \mapsto T_n(x)$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_T_eval {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ n).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [T_eval_eq_cosh_mul_arcosh hx, T_eval_eq_cosh_mul_arcosh hy, Real.cosh_lt_cosh,
    abs_of_nonneg (mul_nonneg hn_pos.le (Real.arcosh_nonneg hx)),
    abs_of_nonneg (mul_nonneg hn_pos.le (Real.arcosh_nonneg hy))]
  exact mul_lt_mul_of_pos_left
    ((Real.arcosh_lt_arcosh (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)).mpr hxy)
    hn_pos

/-- Radial monotonicity of $|T_n|$ outside $(-1, 1)$: for every $n \in \mathbb{N}$ and all
$x, y \in \mathbb{R}$ with $1 \le |x| \le |y|$, we have $|T_n(x)| \le |T_n(y)|$. -/
theorem abs_T_eval_mono {n : ℕ} {x y : ℝ} (hx : 1 ≤ |x|) (hxy : |x| ≤ |y|) :
    |(T ℝ n).eval x| ≤ |(T ℝ n).eval y| := by
  have hy : 1 ≤ |y| := hx.trans hxy
  rw [abs_T_eval_eq_eval_abs hx, abs_T_eval_eq_eval_abs hy]
  exact monotoneOn_T_eval n hx hy hxy

/-! ### Exterior polynomial growth bounds -/

private lemma abs_eval_le_T_of_abs_le_one {n : ℕ} {q : ℝ[X]} (hdeg : q.degree ≤ n)
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    |q.eval y| ≤ (T ℝ n).eval y := by
  have hpos := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy hdeg hq
  have hneg := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy
    (Polynomial.degree_neg q ▸ hdeg)
    (fun t ht ↦ by rw [Polynomial.eval_neg, abs_neg]; exact hq t ht)
  simp only [Function.iterate_zero, id_eq, Polynomial.eval_neg] at hpos hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- **Rivlin--Chebyshev exterior polynomial growth bound**: if $p \in \mathbb{R}[X]$ satisfies
$\deg(p) \le n$ and $|p(t)| \le M$ for all $t \in [-1, 1]$ with $M \ge 0$, then
$|p(x)| \le M |T_n(x)|$ for every $x \in \mathbb{R}$ with $1 \le |x|$. -/
theorem abs_eval_le_mul_T_of_abs_le {n : ℕ} {p : ℝ[X]} (hdeg : p.degree ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M) {x : ℝ} (hx : 1 ≤ |x|) :
    |p.eval x| ≤ M * |(T ℝ n).eval x| := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦
        abs_nonpos_iff.mp (hp t ht))
    simp [hp0]
  · let q : ℝ[X] := Polynomial.C M⁻¹ * p
    have hq_deg : q.degree ≤ n :=
      (Polynomial.degree_mul_le _ _).trans (by grw [Polynomial.degree_C_le, zero_add, hdeg])
    have hq_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ 1 := fun t ht ↦ by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (inv_pos.mpr hM_pos)]
      exact inv_mul_le_one_of_le₀ (hp t ht) hM_pos.le
    have hq_ext : |q.eval x| ≤ |(T ℝ n).eval x| := by
      rw [abs_T_eval_eq_eval_abs hx]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx ⊢
        exact abs_eval_le_T_of_abs_le_one hq_deg hq_bnd hx
      · have hx_neg : 1 ≤ -x := by rwa [abs_of_neg hx0] at hx
        have hcomp_deg : (q.comp (-Polynomial.X)).degree ≤ n := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · rw [Polynomial.degree_eq_natDegree hq0] at hq_deg
            refine Polynomial.degree_le_natDegree.trans ?_
            exact (WithBot.coe_le_coe.mpr (by simp [Polynomial.natDegree_comp])).trans hq_deg
        have hcomp_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(q.comp (-Polynomial.X)).eval t| ≤ 1 :=
          fun t ht ↦ by
            simpa [Polynomial.eval_comp] using hq_bnd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hbd := abs_eval_le_T_of_abs_le_one hcomp_deg hcomp_bnd hx_neg
        simpa [Polynomial.eval_comp, abs_of_neg hx0] using hbd
    have hmul := mul_le_mul_of_nonneg_left hq_ext hM_pos.le
    have hlhs : M * |q.eval x| = |p.eval x| := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (inv_pos.mpr hM_pos)]
      field_simp [hM_pos.ne']
    rwa [hlhs] at hmul

/-- **Rescaled symmetric interval growth bound**: if $p \in \mathbb{R}[X]$ satisfies
`p.natDegree ≤ n`, $0 < c \le a$, $M \ge 0$, and $|p(t)| \le M$ on $[-c, c]$, then
$|p(y)| \le M |T_n(a / c)|$ for all $y \in [-a, a]$. -/
theorem abs_eval_le_mul_T_on_Icc {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ n) {c a M : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hM : 0 ≤ M)
    (hp : ∀ t ∈ Set.Icc (-c) c, |p.eval t| ≤ M) {y : ℝ} (hy : y ∈ Set.Icc (-a) a) :
    |p.eval y| ≤ M * |(T ℝ n).eval (a / c)| := by
  have h1ac : 1 ≤ a / c := (one_le_div hc).mpr hca
  have h1_abs_ac : 1 ≤ |a / c| := h1ac.trans (le_abs_self _)
  by_cases hyc : |y| ≤ c
  · exact (hp y (abs_le.mp hyc)).trans
      (le_mul_of_one_le_right hM (one_le_abs_T_eval h1_abs_ac))
  · push Not at hyc
    let q : ℝ[X] := p.comp (Polynomial.C c * Polynomial.X)
    have hq_natDeg : q.natDegree ≤ n := by
      have hlin : (Polynomial.C c * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X c hc.ne'
      exact Polynomial.natDegree_comp_le.trans (by rw [hlin, mul_one]; exact hdeg)
    have hq_deg : q.degree ≤ n :=
      Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq_natDeg)
    have hq_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M := fun t ht ↦ by
      simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact hp (c * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have h1yc : 1 ≤ |y / c| := by
      rw [abs_div, abs_of_pos hc]
      exact (one_le_div hc).mpr hyc.le
    have hyc_le_ac : |y / c| ≤ |a / c| := by
      rw [abs_div, abs_of_pos hc, abs_of_nonneg (zero_le_one.trans h1ac)]
      exact div_le_div_of_nonneg_right (abs_le.mpr hy) hc.le
    have hq_eval : q.eval (y / c) = p.eval y := by
      simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel₀ y hc.ne']
    calc |p.eval y| = |q.eval (y / c)| := by rw [hq_eval]
      _ ≤ M * |(T ℝ n).eval (y / c)| := abs_eval_le_mul_T_of_abs_le hq_deg hM hq_bnd h1yc
      _ ≤ M * |(T ℝ n).eval (a / c)| :=
        mul_le_mul_of_nonneg_left (abs_T_eval_mono h1yc hyc_le_ac) hM

/-- **Trigonometric subinterval growth bound**: if $p \in \mathbb{R}[X]$ satisfies
`p.natDegree ≤ n`, $0 \le \rho < \pi / 2$, $M \ge 0$, and $|p(t)| \le M$ on
$[-\cos\rho, \cos\rho]$, then $|p(y)| \le M |T_n(1 / \cos\rho)|$ for all $y \in [-1, 1]$. -/
theorem abs_eval_le_mul_T_inv_cos {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ n) {ρ M : ℝ}
    (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi / 2) (hM : 0 ≤ M)
    (hp : ∀ t ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ), |p.eval t| ≤ M)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval y| ≤ M * |(T ℝ n).eval (1 / Real.cos ρ)| := by
  have hcos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le hρ0, hρpi⟩
  exact abs_eval_le_mul_T_on_Icc hdeg hcos (Real.cos_le_one ρ) hM hp hy

/-! ### Uniform hyperbolic upper bounds on $|T_n(1 / \cos \rho)|$ -/

/-- Logarithmic identity for $\mathrm{arcosh}(1 / \cos\rho)$: for every $0 \le \rho < \pi / 2$,
$\mathrm{arcosh}(1 / \cos\rho) = \log\bigl((1 + \sin\rho) / \cos\rho\bigr)$. -/
theorem arcosh_inv_cos_eq_log {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi / 2) :
    Real.arcosh (1 / Real.cos ρ) = Real.log ((1 + Real.sin ρ) / Real.cos ρ) := by
  have hcos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le hρ0, hρpi⟩
  have hsin : 0 ≤ Real.sin ρ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hρ0 (by linarith [Real.pi_pos])
  set u : ℝ := (1 + Real.sin ρ) / Real.cos ρ
  have hu1 : 1 ≤ u := (one_le_div hcos).mpr (by linarith [Real.cos_le_one ρ])
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have h1s_ne : 1 + Real.sin ρ ≠ 0 := by linarith
  have hcosh : Real.cosh (Real.log u) = 1 / Real.cos ρ := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hu_pos]
    dsimp [u]
    field_simp [hcos.ne', h1s_ne]
    nlinarith [Real.sin_sq_add_cos_sq ρ]
  rw [← hcosh, Real.arcosh_cosh (Real.log_nonneg hu1)]

private lemma hasDerivAt_log_one_add_sin_div_cos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t < Real.pi / 2) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + Real.sin s) / Real.cos s)) (1 / Real.cos t) t := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le ht0, htpi⟩
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have h1s_pos : 0 < 1 + Real.sin t := by linarith
  have hq_ne : (1 + Real.sin t) / Real.cos t ≠ 0 := (div_pos h1s_pos hcos).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 + Real.sin s) (Real.cos t) t := by
    simpa using (Real.hasDerivAt_sin t).const_add 1
  have hdiv := hnum.div (Real.hasDerivAt_cos t) hcos.ne'
  have hlog := hdiv.log hq_ne
  convert hlog using 1
  dsimp only [Pi.div_apply]
  field_simp [hcos.ne', h1s_pos.ne']
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Mean-value upper bound on $\mathrm{arcosh}(1 / \cos\rho)$: for every $0 \le \rho < \pi / 2$,
$\mathrm{arcosh}(1 / \cos\rho) \le \rho / \cos\rho$. -/
theorem arcosh_inv_cos_le_div_cos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi / 2) :
    Real.arcosh (1 / Real.cos ρ) ≤ ρ / Real.cos ρ := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp [Real.cos_zero, Real.arcosh_zero]
  · let f : ℝ → ℝ := fun t ↦ Real.log ((1 + Real.sin t) / Real.cos t)
    have hf_cont : ContinuousOn f (Set.Icc 0 ρ) := fun t ht ↦
      (hasDerivAt_log_one_add_sin_div_cos ht.1 (ht.2.trans_lt hρpi)).continuousAt.continuousWithinAt
    have hf_deriv : ∀ t ∈ Set.Ioo 0 ρ, HasDerivAt f (1 / Real.cos t) t := fun t ht ↦
      hasDerivAt_log_one_add_sin_div_cos ht.1.le (ht.2.trans hρpi)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ 1 / Real.cos t) hρ_pos
      hf_cont hf_deriv
    have hf0 : f 0 = 0 := by simp [f]
    have hfρ : f ρ = ρ / Real.cos c := by
      rw [hf0, sub_zero, sub_zero] at hslope
      have hmul := congrArg (· * ρ) hslope
      rw [div_mul_cancel₀ _ hρ_pos.ne'] at hmul
      rw [← hmul]
      ring
    have hcos_ρ : 0 < Real.cos ρ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ_pos, hρpi⟩
    have hcos_le : Real.cos ρ ≤ Real.cos c :=
      Real.cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [Real.pi_pos]) hc.2.le
    rw [arcosh_inv_cos_eq_log hρ_pos.le hρpi]
    change f ρ ≤ ρ / Real.cos ρ
    rw [hfρ]
    exact div_le_div_of_nonneg_left hρ_pos.le hcos_ρ hcos_le

/-- Hyperbolic upper bound on $|T_n(1 / \cos\rho)|$: for every $n \in \mathbb{N}$ and all
$0 \le \rho \le \alpha < \pi / 2$, $|T_n(1 / \cos\rho)| \le \cosh(n \rho / \cos\alpha)$. -/
theorem abs_T_eval_inv_cos_le_cosh {n : ℕ} {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρα : ρ ≤ α)
    (hα : α < Real.pi / 2) :
    |(T ℝ n).eval (1 / Real.cos ρ)| ≤ Real.cosh ((n : ℝ) * ρ / Real.cos α) := by
  have hρpi : ρ < Real.pi / 2 := hρα.trans_lt hα
  have hcos_ρ : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le hρ0, hρpi⟩
  have hcos_α : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le (hρ0.trans hρα), hα⟩
  have h1_inv : 1 ≤ 1 / Real.cos ρ := (one_le_div hcos_ρ).mpr (Real.cos_le_one ρ)
  have hcos_le : Real.cos α ≤ Real.cos ρ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hρ0 (by linarith [Real.pi_pos]) hρα
  have harg_le : (n : ℝ) * Real.arcosh (1 / Real.cos ρ) ≤ (n : ℝ) * ρ / Real.cos α := by
    calc (n : ℝ) * Real.arcosh (1 / Real.cos ρ)
        ≤ (n : ℝ) * (ρ / Real.cos ρ) :=
          mul_le_mul_of_nonneg_left (arcosh_inv_cos_le_div_cos hρ0 hρpi) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (ρ / Real.cos α) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hρ0 hcos_α hcos_le) (Nat.cast_nonneg n)
      _ = (n : ℝ) * ρ / Real.cos α := by ring
  rw [abs_of_nonneg (zero_le_one.trans (one_le_T_eval h1_inv)),
    T_eval_eq_cosh_mul_arcosh h1_inv, Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.arcosh_nonneg h1_inv)),
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hρ0) hcos_α.le)]
  exact harg_le

/-- Uniform hyperbolic upper bound on $|T_n(1 / \cos\rho)|$ under a linear angular budget: for
every $n \in \mathbb{N}$, $0 < \lambda < 1$, and $0 \le \rho \le \lambda \pi / 2$ with
$n \rho \le \lambda \pi$, we have
$|T_n(1 / \cos\rho)| \le \cosh\bigl(\lambda \pi / \cos(\lambda \pi / 2)\bigr)$. -/
theorem abs_T_eval_inv_cos_le_cosh_mul {n : ℕ} {lam ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ lam * Real.pi / 2) (hnρ : (n : ℝ) * ρ ≤ lam * Real.pi) :
    |(T ℝ n).eval (1 / Real.cos ρ)| ≤ Real.cosh (lam * Real.pi / Real.cos (lam * Real.pi / 2)) := by
  have hα_pos : 0 < lam * Real.pi / 2 := half_pos (mul_pos hlam0 Real.pi_pos)
  have hα_lt : lam * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_α : 0 < Real.cos (lam * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hα_pos, hα_lt⟩
  refine (abs_T_eval_inv_cos_le_cosh hρ0 hρ_half hα_lt).trans ?_
  rw [Real.cosh_le_cosh,
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hρ0) hcos_α.le),
    abs_of_nonneg (div_nonneg (mul_pos hlam0 Real.pi_pos).le hcos_α.le)]
  exact div_le_div_of_nonneg_right hnρ hcos_α.le

/-- Uniform hyperbolic upper bound on $|T_n(1 / \cos\rho)|$ under an $(n + 1)\rho \le \lambda\pi$
angular budget: for $n \ge 1$, $0 < \lambda < 1$, and $\rho \ge 0$ with
$(n + 1)\rho \le \lambda\pi$, we have
$|T_n(1 / \cos\rho)| \le \cosh\bigl(\lambda \pi / \cos(\lambda \pi / 2)\bigr)$. -/
theorem abs_T_eval_inv_cos_le_cosh_succ {n : ℕ} (hn : 1 ≤ n) {lam ρ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hρ0 : 0 ≤ ρ) (hnρ : ((n : ℝ) + 1) * ρ ≤ lam * Real.pi) :
    |(T ℝ n).eval (1 / Real.cos ρ)| ≤ Real.cosh (lam * Real.pi / Real.cos (lam * Real.pi / 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2ρ : 2 * ρ ≤ ((n : ℝ) + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0
  have hρ_half : ρ ≤ lam * Real.pi / 2 := by linarith
  have hnρ' : (n : ℝ) * ρ ≤ lam * Real.pi := by nlinarith
  exact abs_T_eval_inv_cos_le_cosh_mul hlam0 hlam1 hρ0 hρ_half hnρ'

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Exact exterior evaluation of $T_2$ at $x = 2$: $T_2(2) = 7$. -/
theorem T_two_eval_two : (T ℝ 2).eval 2 = 7 := by
  rw [T_two]
  norm_num

/-- **Sharpness witness**: the degree-$2$ polynomial $T_2$ satisfies $|T_2(t)| \le 1$ on $[-1, 1]$
and attains equality $|T_2(2)| = 7$ in `abs_eval_le_mul_T_of_abs_le` at $n = 2$, $M = 1$, and
$x = 2$. -/
theorem exists_poly_abs_eval_eq_T_exterior :
    ∃ p : ℝ[X], p.degree ≤ (2 : ℕ) ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) ∧
      |p.eval 2| = |(T ℝ 2).eval 2| ∧ |p.eval 2| = 7 := by
  refine ⟨T ℝ 2, ?_, fun t ht ↦ abs_eval_T_real_le_one 2 (abs_le.mpr ht), rfl, ?_⟩
  · rw [degree_T]
    simp
  · rw [T_two_eval_two]
    norm_num

/-- **Degree-minimality counterexample**: relaxing `p.natDegree ≤ 2` to degree $3$ breaks the
exterior bound, as witnessed by $T_3$, which satisfies $|T_3(t)| \le 1$ on $[-1, 1]$ while
$|T_2(2)| = 7 < 26 = |T_3(2)|$. -/
theorem exists_poly_counterexample_degree_lt :
    ∃ p : ℝ[X], p.natDegree = 3 ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) ∧
      |(T ℝ 2).eval 2| < |p.eval 2| := by
  refine ⟨T ℝ 3, by simp [natDegree_T], fun t ht ↦ abs_eval_T_real_le_one 3 (abs_le.mpr ht), ?_⟩
  have hT3 : (T ℝ 3).eval 2 = 26 := by
    have hrec := T_add_two ℝ 1
    norm_num at hrec
    rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, T_two_eval_two]
    norm_num
  rw [T_two_eval_two, hT3]
  norm_num

end Polynomial.Chebyshev

end
