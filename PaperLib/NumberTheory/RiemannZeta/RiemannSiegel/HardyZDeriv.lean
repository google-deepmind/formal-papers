module

public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.ApproxFuncEq

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cauchy Derivative Bound and Moser's Derivative Approximation for Hardy's $Z$-Function

Using the unsmoothed Hardy–Littlewood approximate functional equation
(`PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.ApproxFuncEq`) together with the critical-line
phase and derivative identities (`PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.Basic`), this
module proves:

1. **Cauchy derivative bound for `approxFuncEqRem N`**
   (`PaperLib.RiemannSiegel.exists_norm_deriv_approxFuncEqRem_le`): on the critical line
   $s = \frac{1}{2} + it$ with $t \ge T_0$ and $|N - \sqrt{t / (2\pi)}| \le \frac{3}{2}$,
   Cauchy's derivative estimate on a disc of radius $r = (\log t)^{-1}$ yields
   $\|R_N'(\frac{1}{2} + it)\| \le C\,t^{-1/4}\log t$.
2. **Exact decomposition of `deriv hardyZ t`**
   (`PaperLib.RiemannSiegel.deriv_hardyZ_eq_sum_sin_add_rem`): differentiates the polar identity
   $e^{i\vartheta(t)}\zeta(\frac{1}{2} + it) = Z(t)$ and substitutes the approximate functional
   equation to express $Z'(t)$ as the weighted sine sum
   $-2 \sum_{n=1}^{N} n^{-1/2}(\vartheta'(t) - \log n)\sin(\vartheta(t) - t\log n)$ plus the
   explicit remainder in terms of $R_N(\frac{1}{2} + it)$ and $R_N'(\frac{1}{2} + it)$.
3. **Moser's Riemann–Siegel derivative approximation formula**
   (`PaperLib.RiemannSiegel.exists_abs_deriv_hardyZ_sub_sum_sin_le`, J. Moser, *Acta Arith.*
   **40** (1981), 97–107): uniformly for $T \ge T_0$ and $t \in [T, T + \sqrt{T}]$, with
   $P = \sqrt{T / (2\pi)}$,
   $$Z'(t) = -2 \sum_{1 \le n < P} \frac{1}{\sqrt{n}}\log\!\left(\frac{P}{n}\right)
     \sin(\vartheta(t) - t\log n) + O(T^{-1/4}\log T).$$

## Main results

* `PaperLib.RiemannSiegel.exists_norm_deriv_approxFuncEqRem_le`
* `PaperLib.RiemannSiegel.deriv_hardyZ_eq_sum_sin_add_rem`
* `PaperLib.RiemannSiegel.exists_abs_deriv_hardyZ_sub_sum_sin_le`

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Oxford University Press, 1987.
* Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
* G. H. Hardy and J. E. Littlewood, *The Approximate Functional Equation in the Theory of the
  Zeta-Function, with Applications to the Divisor-Problems of Dirichlet and Piltz*, *Proc. London
  Math. Soc.* s2-21 (1923), 39–74, doi:10.1112/plms/s2-21.1.39.
* J. Brian Conrey, *More than two fifths of the zeros of the Riemann zeta function are on the
  critical line*, *J. Reine Angew. Math.* 399 (1989), 1–26, doi:10.1515/crll.1989.399.1.
* J. Moser, *Acta Arith.* 40 (1981), 97–107.
* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

open Complex Real Set Topology

open RiemannSiegel

namespace PaperLib.RiemannSiegel

/-! ### 1. Cauchy Derivative Bound for `approxFuncEqRem` -/

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hsb
  have hmul : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb.le]
  have habs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
  rw [le_div_iff₀ hsb]
  nlinarith [abs_nonneg (Real.sqrt a - Real.sqrt b), Real.sqrt_nonneg a]

/-- **Cauchy derivative bound for `approxFuncEqRem`**: there exist constants `C > 0` and
`T₀ ≥ 16` such that for all `t ≥ T₀` and `N : ℕ` with `|(N : ℝ) - √(t / (2π))| ≤ 3 / 2`,
`‖deriv (approxFuncEqRem N) (1 / 2 + t * I)‖ ≤ C * t ^ (-(1 / 4 : ℝ)) * Real.log t`. -/
theorem exists_norm_deriv_approxFuncEqRem_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ (t : ℝ) (N : ℕ), T₀ ≤ t →
      |(N : ℝ) - Real.sqrt (t / (2 * Real.pi))| ≤ 3 / 2 →
      ‖deriv (approxFuncEqRem N) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (-(1 / 4 : ℝ)) * Real.log t := by
  obtain ⟨C₁, hC₁, T₁, hT₁, hAFE⟩ := exists_norm_approxFuncEqRem_le
  let C : ℝ := C₁ * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 2)
  let T₀ : ℝ := max (T₁ + 1) (Real.exp 4)
  refine ⟨C, by dsimp [C]; positivity, T₀, le_trans (by linarith) (le_max_left _ _),
    fun t N ht hN ↦ ?_⟩
  have ht1 : T₁ + 1 ≤ t := (le_max_left _ _).trans ht
  have ht_exp : Real.exp 4 ≤ t := (le_max_right _ _).trans ht
  have ht65 : 65 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog_ge : 4 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) ht_exp
  have hlog_pos : 0 < Real.log t := by linarith
  let r : ℝ := 1 / Real.log t
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog_ge
  let c : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hc_re : c.re = 1 / 2 := by simp [c]
  have hc_im : c.im = t := by simp [c]
  have hre_of_closed : ∀ w ∈ Metric.closedBall c r,
      1 / 2 - r ≤ w.re ∧ w.re ≤ 1 / 2 + r ∧ |w.im - t| ≤ r := by
    intro w hw
    have hnorm : ‖w - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hre : |w.re - 1 / 2| ≤ r := by
      simpa [Complex.sub_re, hc_re] using (Complex.abs_re_le_norm (w - c)).trans hnorm
    have him : |w.im - t| ≤ r := by
      simpa [Complex.sub_im, hc_im] using (Complex.abs_im_le_norm (w - c)).trans hnorm
    exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2], him⟩
  have hdiff_closed : ∀ w ∈ Metric.closedBall c r, DifferentiableAt ℂ (approxFuncEqRem N) w := by
    intro w hw
    obtain ⟨hlo, hhi, _⟩ := hre_of_closed w hw
    exact differentiableAt_approxFuncEqRem N (by linarith) (by linarith)
  have hdiff : DiffContOnCl ℂ (approxFuncEqRem N) (Metric.ball c r) :=
    ⟨fun w hw ↦ (hdiff_closed w (Metric.ball_subset_closedBall hw)).differentiableWithinAt,
      fun w hw ↦ (hdiff_closed w (Metric.closure_ball_subset_closedBall hw)).continuousAt
        |>.continuousWithinAt⟩
  let M : ℝ := C * t ^ (-(1 / 4 : ℝ))
  have hbound : ∀ w ∈ Metric.sphere c r, ‖approxFuncEqRem N w‖ ≤ M := by
    intro w hw
    obtain ⟨hre_lo', hre_hi', him_diff⟩ := hre_of_closed w (Metric.sphere_subset_closedBall hw)
    have hre_lo : 1 / 4 ≤ w.re := by linarith
    have hre_hi : w.re ≤ 3 / 4 := by linarith
    have him_ge_T1 : T₁ ≤ w.im := by linarith [(abs_le.mp him_diff).1]
    have him_ge_half : t / 2 ≤ w.im := by linarith [(abs_le.mp him_diff).1]
    have him_pos : 0 < w.im := by linarith
    have h2pi_gt1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2pi_lt8 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hsqrt_t_ge1 : 1 ≤ Real.sqrt (t / (2 * Real.pi)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ (by positivity)]
      linarith
    have hsqrt_diff :
        |Real.sqrt (w.im / (2 * Real.pi)) - Real.sqrt (t / (2 * Real.pi))| ≤ 1 / 2 := by
      have h1 := abs_sqrt_sub_sqrt_le (a := w.im / (2 * Real.pi)) (b := t / (2 * Real.pi))
        (by positivity) (by positivity)
      have h2 : |w.im / (2 * Real.pi) - t / (2 * Real.pi)| ≤ 1 / 4 := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h2pi_gt1).trans
          (by rw [div_one]; linarith)
      exact h1.trans ((div_le_div₀ (by positivity) h2 zero_lt_one hsqrt_t_ge1).trans (by norm_num))
    have hN_w : |(N : ℝ) - Real.sqrt (w.im / (2 * Real.pi))| ≤ 2 := by
      have hsub := abs_sub ((N : ℝ) - Real.sqrt (t / (2 * Real.pi)))
        (Real.sqrt (w.im / (2 * Real.pi)) - Real.sqrt (t / (2 * Real.pi)))
      rw [show (N : ℝ) - Real.sqrt (t / (2 * Real.pi)) -
          (Real.sqrt (w.im / (2 * Real.pi)) - Real.sqrt (t / (2 * Real.pi))) =
          (N : ℝ) - Real.sqrt (w.im / (2 * Real.pi)) by ring] at hsub
      linarith
    have hbase := hAFE w N hre_lo hre_hi him_ge_T1 hN_w
    have hrpow_bd : w.im ^ (-w.re / 2) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 2) * t ^ (-(1 / 4 : ℝ)) := by
      have hstep1 : w.im ^ (-w.re / 2) ≤ (t / 2) ^ (-w.re / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) him_ge_half (by linarith)
      have hstep2 : (t / 2) ^ (-w.re / 2) ≤ (t / 2) ^ (-(1 / 4 : ℝ) + r / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hfac1 : (t / 2) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
        rw [Real.div_rpow ht_pos.le (by norm_num),
          Real.rpow_neg (x := (2 : ℝ)) (by norm_num), div_inv_eq_mul, mul_comm]
      have hfac2 : (t / 2) ^ (r / 2) ≤ Real.exp (1 / 2) := by
        refine (Real.rpow_le_rpow (by positivity) (by linarith : t / 2 ≤ t)
          (by positivity)).trans_eq ?_
        rw [Real.rpow_def_of_pos ht_pos]
        congr 1
        dsimp [r]
        field_simp [hlog_pos.ne']
      calc
        w.im ^ (-w.re / 2) ≤ (t / 2) ^ (-(1 / 4 : ℝ)) * (t / 2) ^ (r / 2) :=
          hstep1.trans (hstep2.trans_eq (Real.rpow_add (by positivity) _ _))
        _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) * (t / 2) ^ (r / 2) := by rw [hfac1]
        _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) * Real.exp (1 / 2) := by gcongr
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 2) * t ^ (-(1 / 4 : ℝ)) := by ring
    calc
      ‖approxFuncEqRem N w‖ ≤ C₁ * w.im ^ (-w.re / 2) := hbase
      _ ≤ C₁ * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (1 / 2) * t ^ (-(1 / 4 : ℝ))) := by gcongr
      _ = M := by dsimp [M, C]; ring
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hbound).trans_eq ?_
  dsimp [M, r]
  field_simp [hlog_pos.ne']

/-! ### 2. Exact Derivative Decomposition of Hardy's `Z`-Function -/

private lemma hasDerivAt_criticalLine (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
  simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (1 / 2 : ℂ)

private lemma hasDerivAt_riemannZeta_criticalLine (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ riemannZeta (1 / 2 + (u : ℂ) * Complex.I))
      (Complex.I * deriv riemannZeta (1 / 2 + (t : ℂ) * Complex.I)) t := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 := fun h ↦ by have hre := congrArg Complex.re h; simp [s] at hre
  simpa [Function.comp_def, smul_eq_mul, s] using
    (differentiableAt_riemannZeta hs_ne).hasDerivAt.scomp t (hasDerivAt_criticalLine t)

private lemma ofReal_deriv_hardyZ_eq (t : ℝ) :
    ((deriv hardyZ t : ℝ) : ℂ) =
      Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
        (((deriv theta t : ℝ) : ℂ) * riemannZeta (1 / 2 + (t : ℂ) * Complex.I) +
          deriv riemannZeta (1 / 2 + (t : ℂ) * Complex.I)) := by
  have hθr : HasDerivAt (fun u : ℝ ↦ (theta u : ℂ)) ((deriv theta t : ℝ) : ℂ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_theta t)
    rwa [← deriv_theta_eq t] at h
  have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (theta u : ℂ)))
      ((Complex.I * ((deriv theta t : ℝ) : ℂ)) * Complex.exp (Complex.I * (theta t : ℂ))) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp _).scomp t (hθr.const_mul Complex.I)
  have hL : HasDerivAt
      (fun u : ℝ ↦ Complex.exp (Complex.I * (theta u : ℂ)) *
        riemannZeta (1 / 2 + (u : ℂ) * Complex.I))
      (Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
        (((deriv theta t : ℝ) : ℂ) * riemannZeta (1 / 2 + (t : ℂ) * Complex.I) +
          deriv riemannZeta (1 / 2 + (t : ℂ) * Complex.I))) t :=
    (hexp.mul (hasDerivAt_riemannZeta_criticalLine t)).congr_deriv (by ring)
  have hR : HasDerivAt (fun u : ℝ ↦ (hardyZ u : ℂ)) ((deriv hardyZ t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (differentiable_hardyZ t).hasDerivAt
  rw [show (fun u : ℝ ↦ Complex.exp (Complex.I * (theta u : ℂ)) *
      riemannZeta (1 / 2 + (u : ℂ) * Complex.I)) = fun u : ℝ ↦ (hardyZ u : ℂ) from
    funext exp_I_theta_mul_riemannZeta] at hL
  exact hR.unique hL

private lemma hasDerivAt_dirichletSum (N : ℕ) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w))
      (-∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hn; omega)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  refine ((hasDerivAt_id s).fun_neg.const_cpow (Or.inl hn_ne)).congr_deriv ?_
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog, id_eq]
  ring

private lemma hasDerivAt_dualDirichletSum (N : ℕ) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - w)))
      (∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s))) s := by
  refine HasDerivAt.fun_sum fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hn; omega)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have h1 : HasDerivAt (fun w : ℂ ↦ -(1 - w)) 1 s :=
    (((hasDerivAt_const s (1 : ℂ)).fun_sub (hasDerivAt_id s)).fun_neg).congr_deriv (by ring)
  refine (h1.const_cpow (Or.inl hn_ne)).congr_deriv ?_
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hlog]
  ring

private lemma exp_I_theta_mul_cpow_critical {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Complex.exp (Complex.I * (theta t : ℂ)) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_sqrt : (1 / Real.sqrt (n : ℝ) : ℝ) = Real.exp (-(1 / 2) * Real.log (n : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [hinv_sqrt, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma exp_I_theta_mul_zetaChi_mul_cpow_dual {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Complex.exp (Complex.I * (theta t : ℂ)) * zetaChi (1 / 2 + (t : ℂ) * Complex.I) *
        (n : ℂ) ^ (-(1 - (1 / 2 + (t : ℂ) * Complex.I))) =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_sqrt : (1 / Real.sqrt (n : ℝ) : ℝ) = Real.exp (-(1 / 2) * Real.log (n : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [zetaChi_half_add_mul_I, ← Complex.exp_add, hinv_sqrt, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma I_mul_exp_sub_exp_neg (α : ℝ) :
    Complex.I * (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (α : ℂ))) =
      ((-2 * Real.sin α : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sin,
    Complex.sin, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
    show -Complex.I * (α : ℂ) = -(α : ℂ) * Complex.I by ring]
  field_simp [two_ne_zero]
  ring

/-- **Exact derivative decomposition of Hardy's `Z`-function**: for every truncation `N : ℕ`
and every `t : ℝ`, `deriv hardyZ t` decomposes into the main weighted sine sum plus the real
part of the `approxFuncEqRem N` remainder term. -/
theorem deriv_hardyZ_eq_sum_sin_add_rem (N : ℕ) (t : ℝ) :
    deriv hardyZ t =
      -2 * ∑ n ∈ Finset.Icc 1 N,
        (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log (n : ℝ)) *
          Real.sin (theta t - t * Real.log (n : ℝ)) +
        (Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
          (((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N (1 / 2 + (t : ℂ) * Complex.I) +
            deriv (approxFuncEqRem N) (1 / 2 + (t : ℂ) * Complex.I))).re := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have hzeta_eq : riemannZeta = fun w : ℂ ↦
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
        zetaChi w * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - w))) + approxFuncEqRem N w := by
    ext w; rw [approxFuncEqRem_def]; ring
  have hzeta_deriv : HasDerivAt riemannZeta
      ((-∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
        (deriv zetaChi s * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s))) +
          zetaChi s * (∑ n ∈ Finset.Icc 1 N,
            ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s)))) +
        deriv (approxFuncEqRem N) s) s := by
    rw [hzeta_eq]
    exact ((hasDerivAt_dirichletSum N s).add
      ((differentiableAt_zetaChi hs0 hs1).hasDerivAt.mul (hasDerivAt_dualDirichletSum N s))).add
      (differentiableAt_approxFuncEqRem N hs0 hs1).hasDerivAt
  have hcomb : ((deriv theta t : ℝ) : ℂ) * riemannZeta s + deriv riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s))) -
        zetaChi s * (∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s)))) +
        (((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s + deriv (approxFuncEqRem N) s) := by
    rw [hzeta_deriv.deriv, congrFun hzeta_eq s, deriv_zetaChi_half_add_mul_I t]
    have h1 : ((deriv theta t : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) -
        (∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    have h2 : ((deriv theta t : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s))) -
        (∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s))) =
        ∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    linear_combination h1 - zetaChi s * h2
  have hmain : Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
      ((∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s))) -
        zetaChi s * (∑ n ∈ Finset.Icc 1 N,
          (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s))))) =
      ((-2 * ∑ n ∈ Finset.Icc 1 N,
        (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log (n : ℝ)) *
          Real.sin (theta t - t * Real.log (n : ℝ)) : ℝ) : ℂ) := by
    rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hstep : Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
        (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
      Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) * zetaChi s *
        (((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 - s))) =
      ((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (Complex.I * (Complex.exp (Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ)))) := by
      dsimp only [s]
      calc
        _ = Complex.I * ((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (theta t : ℂ)) *
                  (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) -
                Complex.exp (Complex.I * (theta t : ℂ)) *
                  zetaChi (1 / 2 + (t : ℂ) * Complex.I) *
                  (n : ℂ) ^ (-(1 - (1 / 2 + (t : ℂ) * Complex.I)))) := by ring
        _ = Complex.I * ((deriv theta t - Real.log (n : ℝ) : ℝ) : ℂ) *
              (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ)) -
                ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * ((theta t - t * Real.log (n : ℝ) : ℝ) : ℂ))) := by
              rw [exp_I_theta_mul_cpow_critical hn1 t, exp_I_theta_mul_zetaChi_mul_cpow_dual hn1 t]
        _ = _ := by ring
    rw [hstep, I_mul_exp_sub_exp_neg (theta t - t * Real.log (n : ℝ))]
    push_cast
    ring
  have hall := ofReal_deriv_hardyZ_eq t
  change ((deriv hardyZ t : ℝ) : ℂ) =
    Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
      (((deriv theta t : ℝ) : ℂ) * riemannZeta s + deriv riemannZeta s) at hall
  rw [hcomb, mul_add, hmain] at hall
  have hre := congrArg Complex.re hall
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  exact hre

/-! ### 3. Moser's Riemann–Siegel Derivative Approximation Formula -/

private lemma sum_Icc_inv_sqrt_le :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (N : ℝ)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
    have ih := sum_Icc_inv_sqrt_le N
    have hpos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hmono : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hstep : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      rw [div_le_iff₀ hpos]
      have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    linarith

private lemma sqrt_div_two_pi_sub_le {T t : ℝ} (hT : 0 < T) (hTt : T ≤ t)
    (ht : t ≤ T + Real.sqrt T) :
    0 ≤ Real.sqrt (t / (2 * Real.pi)) - Real.sqrt (T / (2 * Real.pi)) ∧
      Real.sqrt (t / (2 * Real.pi)) - Real.sqrt (T / (2 * Real.pi)) ≤ 1 / 2 := by
  have ht_pos : 0 < t := hT.trans_le hTt
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  let Q : ℝ := Real.sqrt (t / (2 * Real.pi))
  have hP_pos : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hPQ : P ≤ Q := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hTt (by positivity))
  refine ⟨sub_nonneg.mpr hPQ, ?_⟩
  have hmul : (Q - P) * (Q + P) = (t - T) / (2 * Real.pi) := by
    have hQ2 : Q ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt (by positivity)
    have hP2 : P ^ 2 = T / (2 * Real.pi) := Real.sq_sqrt (by positivity)
    nlinarith [sub_div t T (2 * Real.pi)]
  have hsqrtT_le : Real.sqrt T ≤ 2 * Real.pi * P := by
    have hsq : (Real.sqrt T) ^ 2 ≤ (2 * Real.pi * P) ^ 2 := by
      rw [Real.sq_sqrt hT.le, mul_pow, Real.sq_sqrt (by positivity)]
      have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [show (2 * Real.pi) ^ 2 * (T / (2 * Real.pi)) = (2 * Real.pi) * T by
        field_simp [Real.pi_ne_zero]]
      nlinarith
    have h2piP_pos : 0 < 2 * Real.pi * P := by positivity
    nlinarith [Real.sqrt_nonneg T]
  have hprod : (Q - P) * (2 * P) ≤ (1 / 2) * (2 * P) := by
    calc
      (Q - P) * (2 * P) ≤ (Q - P) * (Q + P) := by nlinarith
      _ = (t - T) / (2 * Real.pi) := hmul
      _ ≤ Real.sqrt T / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * Real.pi * P) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hsqrtT_le (by positivity)
      _ = (1 / 2) * (2 * P) := by field_simp [Real.pi_ne_zero]
  nlinarith

private lemma abs_deriv_theta_sub_log_sqrt_le {Cθ T t : ℝ} (hCθ : 0 < Cθ)
    (hθ : |deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi))| ≤ Cθ / t ^ 2)
    (hT : 1 ≤ T) (hTt : T ≤ t) (ht : t ≤ T + Real.sqrt T) :
    |deriv theta t - Real.log (Real.sqrt (T / (2 * Real.pi)))| ≤ (Cθ + 1 / 2) / Real.sqrt T := by
  have hT_pos : 0 < T := by linarith
  have ht_pos : 0 < t := by linarith
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_le_T : Real.sqrt T ≤ T := by nlinarith [Real.sq_sqrt hT_pos.le, Real.sqrt_nonneg T]
  have hsplit : deriv theta t - Real.log (Real.sqrt (T / (2 * Real.pi))) =
      (deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi))) + (1 / 2) * Real.log (t / T) := by
    rw [Real.log_sqrt (by positivity), Real.log_div ht_pos.ne' hT_pos.ne',
      Real.log_div ht_pos.ne' (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Real.log_div hT_pos.ne' (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    ring
  have h1 : Cθ / t ^ 2 ≤ Cθ / Real.sqrt T :=
    div_le_div_of_nonneg_left hCθ.le hsqrtT_pos (by nlinarith)
  have hlog_bd : Real.log (t / T) ≤ 1 / Real.sqrt T := by
    calc
      Real.log (t / T) ≤ t / T - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (t - T) / T := by field_simp [hT_pos.ne']
      _ ≤ Real.sqrt T / T := div_le_div_of_nonneg_right (by linarith) hT_pos.le
      _ = 1 / Real.sqrt T := by
        rw [div_eq_div_iff hT_pos.ne' hsqrtT_pos.ne', Real.mul_self_sqrt hT_pos.le, one_mul]
  have h2 : |(1 / 2 : ℝ) * Real.log (t / T)| ≤ (1 / 2) / Real.sqrt T := by
    have hnn : 0 ≤ Real.log (t / T) := Real.log_nonneg ((one_le_div hT_pos).mpr hTt)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hnn)]
    calc
      (1 / 2 : ℝ) * Real.log (t / T) ≤ (1 / 2) * (1 / Real.sqrt T) := by gcongr
      _ = (1 / 2) / Real.sqrt T := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add (hθ.trans h1) h2).trans_eq (by ring))

private lemma abs_deriv_theta_le_of_log_le {Cθ T t : ℝ} (hCθ : 0 < Cθ)
    (hθ : |deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi))| ≤ Cθ / t ^ 2)
    (ht : 8 ≤ t) (hlogT : 1 ≤ Real.log T) (hlog_le : Real.log t ≤ 2 * Real.log T) :
    |deriv theta t| ≤ (1 + Cθ) * Real.log T := by
  have ht_pos : 0 < t := by linarith
  have hlog_ge0 : 0 ≤ Real.log (t / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hlog_le_t : Real.log (t / (2 * Real.pi)) ≤ Real.log t :=
    Real.log_le_log (by positivity) (div_le_self ht_pos.le (by linarith [Real.pi_gt_three]))
  have h1 : Cθ / t ^ 2 ≤ Cθ * Real.log T :=
    (div_le_self hCθ.le (by nlinarith)).trans (le_mul_of_one_le_right hCθ.le hlogT)
  have htri : |deriv theta t| ≤
      |deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi))| +
        |(1 / 2) * Real.log (t / (2 * Real.pi))| := by
    simpa [sub_add_cancel] using
      abs_add_le (deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi)))
        ((1 / 2) * Real.log (t / (2 * Real.pi)))
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog_ge0)] at htri
  linarith

/-- **Moser's Riemann–Siegel derivative approximation formula** (J. Moser, *Acta Arith.* **40**
(1981), 97–107): there exist constants `C > 0` and `T₀ ≥ 16` such that for all `T ≥ T₀` and
`t ∈ [T, T + √T]`, with `P = √(T / (2π))`,
`|deriv hardyZ t - (-2 * ∑_{1 ≤ n < P} (1 / √n) * log (P / n) * sin (theta t - t * log n))| ≤
  C * T ^ (-(1 / 4 : ℝ)) * Real.log T`. -/
theorem exists_abs_deriv_hardyZ_sub_sum_sin_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T t : ℝ, T₀ ≤ T → T ≤ t → t ≤ T + Real.sqrt T →
      |deriv hardyZ t -
        (-2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
          (1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
            Real.sin (theta t - t * Real.log n))| ≤
        C * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
  obtain ⟨Cθ, hCθ, hθ⟩ := exists_abs_deriv_theta_sub_le
  obtain ⟨C₁, hC₁, T₁, hT₁, hAFE⟩ := exists_norm_approxFuncEqRem_le
  obtain ⟨C₂, hC₂, T₂, _hT₂, hAFE'⟩ := exists_norm_deriv_approxFuncEqRem_le
  let C : ℝ := (4 * Cθ + 2) + (1 + Cθ) * C₁ + 2 * C₂
  let T₀ : ℝ := max (max T₁ T₂) (max 64 (Real.exp 1))
  refine ⟨C, by dsimp [C]; positivity, T₀,
    le_trans (by norm_num : (16 : ℝ) ≤ 64) (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun T t hT hTt ht ↦ ?_⟩
  have hT_T1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_T2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT64 : 64 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT_exp : Real.exp 1 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT_pos : 0 < T := by linarith
  have ht_pos : 0 < t := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_exp
  have hlog_t_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hsqrtT_le : Real.sqrt T ≤ T := by nlinarith [Real.sq_sqrt hT_pos.le, Real.sqrt_nonneg T]
  have hlog_t_le : Real.log t ≤ 2 * Real.log T := by
    calc
      Real.log t ≤ Real.log (T ^ 2) := Real.log_le_log ht_pos (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  let Q : ℝ := Real.sqrt (t / (2 * Real.pi))
  let N : ℕ := ⌈P⌉₊ - 1
  have hP_ge2 : 2 ≤ P := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hP_pos : 0 < P := by linarith
  have hsqrtP_le : Real.sqrt P ≤ T ^ (1 / 4 : ℝ) := by
    calc
      Real.sqrt P ≤ Real.sqrt (Real.sqrt T) :=
        Real.sqrt_le_sqrt
          (Real.sqrt_le_sqrt (div_le_self hT_pos.le (by linarith [Real.pi_gt_three])))
      _ = (T ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      _ = T ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hceil_ge2 : 2 ≤ ⌈P⌉₊ := by
    exact_mod_cast hP_ge2.trans (Nat.le_ceil P)
  have hN_cast : (N : ℝ) = (⌈P⌉₊ : ℝ) - 1 := by
    dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ ⌈P⌉₊), Nat.cast_one]
  have hN_lt_P : (N : ℝ) < P := by linarith [Nat.ceil_lt_add_one hP_pos.le]
  have hP_sub_N : P - (N : ℝ) ≤ 1 := by linarith [Nat.le_ceil P]
  have hIcc_eq_Ico : Finset.Icc 1 N = Finset.Ico 1 ⌈P⌉₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico, N]; omega
  obtain ⟨hQP_nn, hQP_le⟩ := sqrt_div_two_pi_sub_le hT_pos hTt ht
  have hNQ_le : |(N : ℝ) - Q| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hdiff_eq :
      deriv hardyZ t -
        (-2 * ∑ n ∈ Finset.Ico 1 ⌈P⌉₊,
          (1 / Real.sqrt (n : ℝ)) * Real.log (P / n) *
            Real.sin (theta t - t * Real.log n)) =
      (-2 * ∑ n ∈ Finset.Icc 1 N,
        (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log P) *
          Real.sin (theta t - t * Real.log n)) +
        (Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
          (((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s +
            deriv (approxFuncEqRem N) s)).re := by
    rw [deriv_hardyZ_eq_sum_sin_add_rem N t, ← hIcc_eq_Ico]
    have hsum :
        (-2 * ∑ n ∈ Finset.Icc 1 N,
            (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log (n : ℝ)) *
              Real.sin (theta t - t * Real.log (n : ℝ))) -
          (-2 * ∑ n ∈ Finset.Icc 1 N,
            (1 / Real.sqrt (n : ℝ)) * Real.log (P / n) *
              Real.sin (theta t - t * Real.log n)) =
        -2 * ∑ n ∈ Finset.Icc 1 N,
          (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log P) *
            Real.sin (theta t - t * Real.log n) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hn; omega)
      rw [Real.log_div hP_pos.ne' hn_pos.ne']; ring
    dsimp only [s]; linarith
  have hθ_t := hθ t (by linarith)
  have hθ_sub_logP := abs_deriv_theta_sub_log_sqrt_le hCθ hθ_t (by linarith) hTt ht
  have hθ_abs := abs_deriv_theta_le_of_log_le hCθ hθ_t (by linarith) hlogT_ge1 hlog_t_le
  have hmain_bd :
      |-2 * ∑ n ∈ Finset.Icc 1 N,
          (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log P) *
            Real.sin (theta t - t * Real.log n)| ≤
        (4 * Cθ + 2) * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
    have hsum_abs :
        |∑ n ∈ Finset.Icc 1 N,
            (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log P) *
              Real.sin (theta t - t * Real.log n)| ≤
          |deriv theta t - Real.log P| * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ))]
      calc
        1 / Real.sqrt (n : ℝ) * |deriv theta t - Real.log P| *
            |Real.sin (theta t - t * Real.log n)|
            ≤ 1 / Real.sqrt (n : ℝ) * |deriv theta t - Real.log P| * 1 := by
              gcongr; exact Real.abs_sin_le_one _
        _ = |deriv theta t - Real.log P| * (1 / Real.sqrt (n : ℝ)) := by ring
    have hinv_sum : ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt (n : ℝ)) ≤ 2 * T ^ (1 / 4 : ℝ) :=
      (sum_Icc_inv_sqrt_le N).trans (by gcongr; exact hsqrtP_le.trans' (by gcongr))
    have hrpow_div : T ^ (1 / 4 : ℝ) / Real.sqrt T = T ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT_pos]; norm_num
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      2 * |∑ n ∈ Finset.Icc 1 N,
            (1 / Real.sqrt (n : ℝ)) * (deriv theta t - Real.log P) *
              Real.sin (theta t - t * Real.log n)|
          ≤ 2 * (|deriv theta t - Real.log P| * ∑ n ∈ Finset.Icc 1 N, (1 / Real.sqrt (n : ℝ))) := by
            gcongr
      _ ≤ 2 * (((Cθ + 1 / 2) / Real.sqrt T) * (2 * T ^ (1 / 4 : ℝ))) := by gcongr
      _ = (4 * Cθ + 2) * (T ^ (1 / 4 : ℝ) / Real.sqrt T) := by ring
      _ = (4 * Cθ + 2) * T ^ (-(1 / 4 : ℝ)) := by rw [hrpow_div]
      _ ≤ (4 * Cθ + 2) * T ^ (-(1 / 4 : ℝ)) * Real.log T :=
            le_mul_of_one_le_right (by positivity) hlogT_ge1
  have hrpow_t_le : t ^ (-(1 / 4 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hT_pos hTt (by norm_num)
  have hR_bd : ‖approxFuncEqRem N s‖ ≤ C₁ * T ^ (-(1 / 4 : ℝ)) := by
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have h := hAFE s N (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num)
      (by rw [hs_im]; linarith) (by rw [hs_im]; exact hNQ_le.trans (by norm_num))
    rw [show -s.re / 2 = -(1 / 4 : ℝ) by rw [hs_re]; norm_num, hs_im] at h
    exact h.trans (by gcongr)
  have hR'_bd : ‖deriv (approxFuncEqRem N) s‖ ≤ 2 * C₂ * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
    calc
      ‖deriv (approxFuncEqRem N) s‖ ≤ C₂ * t ^ (-(1 / 4 : ℝ)) * Real.log t :=
        hAFE' t N (by linarith) hNQ_le
      _ ≤ C₂ * T ^ (-(1 / 4 : ℝ)) * (2 * Real.log T) := by gcongr
      _ = 2 * C₂ * T ^ (-(1 / 4 : ℝ)) * Real.log T := by ring
  have hrem_bd :
      |(Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
          (((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s +
            deriv (approxFuncEqRem N) s)).re| ≤
        ((1 + Cθ) * C₁ + 2 * C₂) * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
    have hphase_norm : ‖Complex.I * Complex.exp (Complex.I * (theta t : ℂ))‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    calc
      _ ≤ ‖Complex.I * Complex.exp (Complex.I * (theta t : ℂ)) *
            (((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s + deriv (approxFuncEqRem N) s)‖ :=
            Complex.abs_re_le_norm _
      _ = ‖((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s + deriv (approxFuncEqRem N) s‖ := by
            rw [norm_mul, hphase_norm, one_mul]
      _ ≤ ‖((deriv theta t : ℝ) : ℂ) * approxFuncEqRem N s‖ + ‖deriv (approxFuncEqRem N) s‖ :=
            norm_add_le _ _
      _ = |deriv theta t| * ‖approxFuncEqRem N s‖ + ‖deriv (approxFuncEqRem N) s‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ((1 + Cθ) * Real.log T) * (C₁ * T ^ (-(1 / 4 : ℝ))) +
            2 * C₂ * T ^ (-(1 / 4 : ℝ)) * Real.log T := by gcongr
      _ = ((1 + Cθ) * C₁ + 2 * C₂) * T ^ (-(1 / 4 : ℝ)) * Real.log T := by ring
  rw [hdiff_eq]
  exact (abs_add_le _ _).trans ((add_le_add hmain_bd hrem_bd).trans_eq (by dsimp [C]; ring))

end PaperLib.RiemannSiegel
