module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Real Riemann Zeta Function: Values, Derivatives, Analyticity, and Asymptotics

This module develops the foundational real-variable theory of the Riemann zeta function on
$\mathbb{R}$ and $(1, \infty)$:

1. **Real restriction `RiemannZeta.riemannZetaReal` and special values**: defined globally as
   `(riemannZeta (s : ℂ)).re`, with exact evaluations at $0$, $-2(n+1)$, $2$, and $4$,
   real-to-complex cast consistency on $(1, \infty)$, the real $p$-series representation
   $\sum_{n=0}^{\infty} n^{-s}$, strict positivity, and $1 < \zeta(s)$ for $s > 1$.
2. **Termwise higher derivatives, analyticity, monotonicity, and limits on $(1, \infty)$**:
   identification of `iteratedDeriv m riemannZetaReal s` with the real part of
   `iteratedDeriv m riemannZeta (s : ℂ)` and hence with
   $(-1)^m \sum_{n=1}^\infty (\log n)^m n^{-s}$, yielding real-analyticity (`AnalyticOnNhd`),
   smoothness (`ContDiffOn ℝ ⊤`), negative first derivative, strict anti-monotonicity on
   $(1, \infty)$, and boundary limits at $1^+$ and $+\infty$.

## Main declarations

- `RiemannZeta.riemannZetaReal`, `RiemannZeta.riemannZetaReal_def`
- `RiemannZeta.riemannZetaReal_zero`, `RiemannZeta.riemannZetaReal_neg_two_mul_nat_add_one`,
  `RiemannZeta.riemannZetaReal_two`, `RiemannZeta.riemannZetaReal_four`
- `RiemannZeta.ofReal_riemannZetaReal`, `RiemannZeta.hasSum_nat_rpow_neg_riemannZetaReal`,
  `RiemannZeta.riemannZetaReal_eq_tsum`, `RiemannZeta.riemannZetaReal_pos`,
  `RiemannZeta.riemannZetaReal_ne_zero`, `RiemannZeta.one_lt_riemannZetaReal`
- `RiemannZeta.hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal`,
  `RiemannZeta.hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le`,
  `RiemannZeta.iteratedDeriv_riemannZetaReal_eq_tsum`,
  `RiemannZeta.iteratedDeriv_riemannZetaReal_eq_tsum_of_one_le`
- `RiemannZeta.analyticOnNhd_riemannZetaReal`, `RiemannZeta.contDiffOn_riemannZetaReal`,
  `RiemannZeta.hasDerivAt_riemannZetaReal`, `RiemannZeta.deriv_riemannZetaReal_neg`,
  `RiemannZeta.strictAntiOn_riemannZetaReal`
- `RiemannZeta.tendsto_riemannZetaReal_nhdsGT_one`, `RiemannZeta.tendsto_riemannZetaReal_atTop`

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace RiemannZeta

/-! ### 1. Real Riemann Zeta Function and Special Values -/

/-- The real Riemann zeta function $\zeta(s) = \mathrm{Re}\,\zeta_{\mathbb{C}}(s)$ for
$s \in \mathbb{R}$. -/
noncomputable def riemannZetaReal (s : ℝ) : ℝ :=
  (riemannZeta (s : ℂ)).re

/-- Definitional unfolding of `RiemannZeta.riemannZetaReal`. -/
theorem riemannZetaReal_def (s : ℝ) :
    riemannZetaReal s = (riemannZeta (s : ℂ)).re := by
  rfl

/-- At $s = 0$, the real Riemann zeta function takes value $-1 / 2$. -/
@[simp, grind =]
theorem riemannZetaReal_zero : riemannZetaReal 0 = -1 / 2 := by
  simp [riemannZetaReal_def, riemannZeta_zero]

/-- Trivial zeros of `RiemannZeta.riemannZetaReal` at negative even integers. -/
@[simp, grind =]
theorem riemannZetaReal_neg_two_mul_nat_add_one (n : ℕ) :
    riemannZetaReal (-(2 * ((n : ℝ) + 1))) = 0 := by
  rw [riemannZetaReal_def, ← neg_mul]
  push_cast
  rw [riemannZeta_neg_two_mul_nat_add_one, Complex.zero_re]

/-- Special value $\zeta(2) = \pi^2 / 6$. -/
@[simp, grind =]
theorem riemannZetaReal_two : riemannZetaReal 2 = Real.pi ^ 2 / 6 := by
  rw [riemannZetaReal_def]
  have h : riemannZeta ((2 : ℝ) : ℂ) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    push_cast
    exact riemannZeta_two
  rw [h, Complex.ofReal_re]

/-- Special value $\zeta(4) = \pi^4 / 90$. -/
@[simp, grind =]
theorem riemannZetaReal_four : riemannZetaReal 4 = Real.pi ^ 4 / 90 := by
  rw [riemannZetaReal_def]
  have h : riemannZeta ((4 : ℝ) : ℂ) = (((Real.pi ^ 4 / 90 : ℝ) : ℂ)) := by
    push_cast
    exact riemannZeta_four
  rw [h, Complex.ofReal_re]

/-- For $1 < s$, casting `RiemannZeta.riemannZetaReal s` to $\mathbb{C}$ recovers
`riemannZeta (s : ℂ)`. -/
@[simp]
theorem ofReal_riemannZetaReal {s : ℝ} (hs : 1 < s) :
    (riemannZetaReal s : ℂ) = riemannZeta (s : ℂ) :=
  Complex.ext rfl (riemannZeta_im_eq_zero_of_one_lt hs).symm

/-- For real $s > 1$, the real $p$-series $\sum_{n=0}^{\infty} n^{-s}$ has sum
`RiemannZeta.riemannZetaReal s`. -/
theorem hasSum_nat_rpow_neg_riemannZetaReal {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ (-s)) (riemannZetaReal s) :=
  TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs

/-- For real $s > 1$, `RiemannZeta.riemannZetaReal s` equals $\sum'_{n=0}^{\infty} n^{-s}$. -/
theorem riemannZetaReal_eq_tsum {s : ℝ} (hs : 1 < s) :
    riemannZetaReal s = ∑' n : ℕ, (n : ℝ) ^ (-s) :=
  (hasSum_nat_rpow_neg_riemannZetaReal hs).tsum_eq.symm

/-- For real $s > 1$, `RiemannZeta.riemannZetaReal s` is strictly positive. -/
theorem riemannZetaReal_pos {s : ℝ} (hs : 1 < s) : 0 < riemannZetaReal s :=
  riemannZeta_re_pos_of_one_lt hs

/-- For real $s > 1$, `RiemannZeta.riemannZetaReal s` is nonzero. -/
theorem riemannZetaReal_ne_zero {s : ℝ} (hs : 1 < s) : riemannZetaReal s ≠ 0 :=
  (riemannZetaReal_pos hs).ne'

/-- For real $s > 1$, `1 < RiemannZeta.riemannZetaReal s`. -/
theorem one_lt_riemannZetaReal {s : ℝ} (hs : 1 < s) : 1 < riemannZetaReal s := by
  have hsum := (hasSum_nat_rpow_neg_riemannZetaReal hs).summable
  have hle : ∑ n ∈ ({1, 2} : Finset ℕ), (n : ℝ) ^ (-s) ≤ riemannZetaReal s := by
    rw [riemannZetaReal_eq_tsum hs]
    exact hsum.sum_le_tsum ({1, 2} : Finset ℕ) fun n _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
  have h2 : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos zero_lt_two (-s)
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Nat.cast_one, Real.one_rpow, Finset.sum_singleton, Nat.cast_ofNat] at hle
  linarith

/-! ### 2. Real Derivatives, Analyticity, Monotonicity, and Limits -/

private lemma iteratedDeriv_re_ofReal_eq {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    ∀ (m : ℕ) {s : ℝ}, (s : ℂ) ∈ U →
      iteratedDeriv m (fun x : ℝ ↦ (f (x : ℂ)).re) s = (iteratedDeriv m f (s : ℂ)).re
  | 0, _, _ => by simp
  | m + 1, s, hs => by
    have hpre : {x : ℝ | (x : ℂ) ∈ U} ∈ 𝓝 s :=
      (hU.preimage Complex.continuous_ofReal).mem_nhds hs
    have hev : iteratedDeriv m (fun x : ℝ ↦ (f (x : ℂ)).re) =ᶠ[𝓝 s]
        fun x : ℝ ↦ (iteratedDeriv m f (x : ℂ)).re :=
      Filter.eventually_of_mem hpre fun x hx ↦ iteratedDeriv_re_ofReal_eq hU hf m hx
    have hf_m : AnalyticOnNhd ℂ (iteratedDeriv m f) U := by
      simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv m
    have hderivC : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (s : ℂ)) (s : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hf_m (s : ℂ) hs).differentiableAt.hasDerivAt
    have hderivR : HasDerivAt (fun x : ℝ ↦ (iteratedDeriv m f (x : ℂ)).re)
        (iteratedDeriv (m + 1) f (s : ℂ)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hderivC.comp_ofReal
    rw [iteratedDeriv_succ, hev.deriv_eq, hderivR.deriv]

private lemma logMul_iterate_one (m n : ℕ) :
    (LSeries.logMul^[m] 1) n = (Complex.log n) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']

private lemma LSeriesSummable_logPowMul_one {s : ℝ} (hs : 1 < s) (m : ℕ) :
    LSeriesSummable (LSeries.logMul^[m] 1) (s : ℂ) := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
  rw [LSeries.abscissaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

private lemma term_logPowMul_one_ofReal (m : ℕ) (s : ℝ) (n : ℕ) :
    LSeries.term (LSeries.logMul^[m] 1) (s : ℂ) n =
      ((if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, logMul_iterate_one, div_eq_mul_inv,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Real.rpow_neg (Nat.cast_nonneg n)]
    simp [hn]

/-- For $1 < s$ and every $m \in \mathbb{N}$, the series
$\sum_{n=1}^\infty (\log n)^m n^{-s}$ sums to $(-1)^m \zeta^{(m)}(s)$. -/
theorem hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal {s : ℝ} (hs : 1 < s) (m : ℕ) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s))
      ((-1 : ℝ) ^ m * iteratedDeriv m riemannZetaReal s) := by
  have hzeta : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := analyticOn_riemannZeta
  have hs1 : (s : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp [Complex.ofReal_eq_one, hs.ne']
  have hre : iteratedDeriv m riemannZetaReal s = (iteratedDeriv m riemannZeta (s : ℂ)).re :=
    iteratedDeriv_re_ofReal_eq isOpen_compl_singleton hzeta m hs1
  have hev : riemannZeta =ᶠ[𝓝 (s : ℂ)] LSeries 1 := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hs)) fun z hz ↦ ?_
    exact (LSeries_one_eq_riemannZeta hz).symm
  have hiter : iteratedDeriv m riemannZeta (s : ℂ) =
      (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] 1) (s : ℂ) := by
    rw [hev.iteratedDeriv_eq]
    refine LSeries_iteratedDeriv m ?_
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hLsum : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul^[m] 1) (s : ℂ) n)
      (LSeries (LSeries.logMul^[m] 1) (s : ℂ)) :=
    (LSeriesSummable_logPowMul_one hs m).LSeriesHasSum
  have hRsum : HasSum (fun n : ℕ ↦ if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s))
      (LSeries (LSeries.logMul^[m] 1) (s : ℂ)).re := by
    simpa only [term_logPowMul_one_ofReal, Complex.ofReal_re] using Complex.hasSum_re hLsum
  have hval : (-1 : ℝ) ^ m * iteratedDeriv m riemannZetaReal s =
      (LSeries (LSeries.logMul^[m] 1) (s : ℂ)).re := by
    rw [hre, hiter]
    have hm : ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] 1) (s : ℂ)).re =
        (-1 : ℝ) ^ m * (LSeries (LSeries.logMul^[m] 1) (s : ℂ)).re := by
      have hcast : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [hm, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rwa [hval]

/-- Without the `n = 0` guard, $(\log n)^m n^{-s}$ has sum $(-1)^m \zeta^{(m)}(s)$ for
$1 \le m$ and $1 < s$ (as `Real.log 0 = 0`). -/
theorem hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le {s : ℝ} (hs : 1 < s)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun n : ℕ ↦ Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s))
      ((-1 : ℝ) ^ m * iteratedDeriv m riemannZetaReal s) := by
  refine (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hs m).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hm0 : m ≠ 0 := by omega
    simp [hm0]
  · simp [hn]

private lemma summable_nat_log_pow_mul_rpow_neg_of_one_le {s : ℝ} (hs : 1 < s)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℕ ↦ Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s)) :=
  (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le hs hm).summable

/-- For $1 < s$ and $m \in \mathbb{N}$, the $m$-th real derivative of `RiemannZeta.riemannZetaReal`
equals $(-1)^m \sum'_{n=1}^\infty (\log n)^m n^{-s}$. -/
theorem iteratedDeriv_riemannZetaReal_eq_tsum {s : ℝ} (hs : 1 < s) (m : ℕ) :
    iteratedDeriv m riemannZetaReal s =
      (-1 : ℝ) ^ m *
        ∑' n : ℕ, if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s) := by
  rw [(hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hs m).tsum_eq,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- For $1 < s$ and $1 \le m$, `iteratedDeriv m riemannZetaReal s` without the `n = 0` guard. -/
theorem iteratedDeriv_riemannZetaReal_eq_tsum_of_one_le {s : ℝ} (hs : 1 < s)
    {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m riemannZetaReal s =
      (-1 : ℝ) ^ m * ∑' n : ℕ, Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s) := by
  rw [(hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le hs hm).tsum_eq,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `RiemannZeta.riemannZetaReal` is real-analytic on $(1, \infty)$. -/
theorem analyticOnNhd_riemannZetaReal :
    AnalyticOnNhd ℝ riemannZetaReal (Set.Ioi 1) := by
  have hsub : Complex.ofReal '' Set.Ioi (1 : ℝ) ⊆ ({1}ᶜ : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    simp [Complex.ofReal_eq_one, ne_of_gt hx]
  exact (analyticOn_riemannZeta.mono hsub).re_ofReal

/-- `RiemannZeta.riemannZetaReal` is smooth ($C^\omega$, hence $C^\infty$) on $(1, \infty)$. -/
theorem contDiffOn_riemannZetaReal :
    ContDiffOn ℝ ⊤ riemannZetaReal (Set.Ioi 1) :=
  analyticOnNhd_riemannZetaReal.contDiffOn_of_completeSpace

/-- For $1 < s$, `RiemannZeta.riemannZetaReal` has derivative
$-\sum'_{n=1}^\infty (\log n) n^{-s}$. -/
theorem hasDerivAt_riemannZetaReal {s : ℝ} (hs : 1 < s) :
    HasDerivAt riemannZetaReal (-(∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s))) s := by
  have hdiff : DifferentiableAt ℝ riemannZetaReal s :=
    (analyticOnNhd_riemannZetaReal s hs).differentiableAt
  have hd : deriv riemannZetaReal s = -(∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
    have h1 := iteratedDeriv_riemannZetaReal_eq_tsum_of_one_le hs le_rfl
    simpa [iteratedDeriv_one] using h1
  rw [← hd]
  exact hdiff.hasDerivAt

/-- For $1 < s$, the derivative of `RiemannZeta.riemannZetaReal` is strictly negative. -/
theorem deriv_riemannZetaReal_neg {s : ℝ} (hs : 1 < s) :
    deriv riemannZetaReal s < 0 := by
  rw [(hasDerivAt_riemannZetaReal hs).deriv, neg_lt_zero]
  have hsum : Summable (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
    simpa using summable_nat_log_pow_mul_rpow_neg_of_one_le hs le_rfl
  refine hsum.tsum_pos (fun n ↦ ?_) 2 ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
  · exact mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos zero_lt_two (-s))

/-- `RiemannZeta.riemannZetaReal` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_riemannZetaReal :
    StrictAntiOn riemannZetaReal (Set.Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) contDiffOn_riemannZetaReal.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact deriv_riemannZetaReal_neg hx

private lemma tendsto_two_rpow_neg_sub_two_atTop :
    Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ (-(s - 2))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))))

private lemma tendsto_sub_one_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact sub_pos.mpr hs

/-- As $s \to 1^+$, `RiemannZeta.riemannZetaReal s` tends to $+\infty$. -/
theorem tendsto_riemannZetaReal_nhdsGT_one :
    Tendsto riemannZetaReal (𝓝[>] 1) atTop := by
  have hres : Tendsto (fun s : ℝ ↦ (s - 1) * riemannZetaReal s) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_sub_mul_tsum_nat_rpow.congr' (f₂ := fun s : ℝ ↦ (s - 1) * riemannZetaReal s) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    simp only [one_div, ← Real.rpow_neg (Nat.cast_nonneg _), ← riemannZetaReal_eq_tsum hs]
  have hinv : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹ * (1 / 2 : ℝ)) (𝓝[>] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp tendsto_sub_one_nhdsGT_one).atTop_mul_const (by norm_num)
  have hge : ∀ᶠ s in 𝓝[>] (1 : ℝ), (1 / 2 : ℝ) ≤ (s - 1) * riemannZetaReal s :=
    (hres.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
  have hle : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (s - 1)⁻¹ * (1 / 2 : ℝ) ≤ riemannZetaReal s := by
    filter_upwards [self_mem_nhdsWithin, hge] with s (hs : 1 < s) hres_s
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    calc (s - 1)⁻¹ * (1 / 2 : ℝ)
        ≤ (s - 1)⁻¹ * ((s - 1) * riemannZetaReal s) :=
          mul_le_mul_of_nonneg_left hres_s (inv_nonneg.mpr hs1.le)
      _ = riemannZetaReal s := by field_simp
  exact tendsto_atTop_mono' _ hle hinv

private lemma tsum_rpow_neg_le_two_rpow_mul {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (h2 : Summable fun n : ℕ ↦ w n * (n : ℝ) ^ (-2 : ℝ))
    {s : ℝ} (hs : 2 ≤ s) (hs_sum : Summable fun n : ℕ ↦ w n * (n : ℝ) ^ (-s)) :
    ∑' n : ℕ, w n * (n : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ (-(s - 2)) * ∑' n : ℕ, w n * (n : ℝ) ^ (-2 : ℝ) := by
  have hterm : ∀ n : ℕ, w n * (n : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ (-(s - 2)) * (w n * (n : ℝ) ^ (-2 : ℝ)) := fun n ↦ by
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp [hw0, hw1]
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hrpow : (n : ℝ) ^ (-s) = (n : ℝ) ^ (-(s - 2)) * (n : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      have hle : (n : ℝ) ^ (-(s - 2)) ≤ (2 : ℝ) ^ (-(s - 2)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hn2 (by linarith)
      calc w n * (n : ℝ) ^ (-s)
          = (n : ℝ) ^ (-(s - 2)) * (w n * (n : ℝ) ^ (-2 : ℝ)) := by rw [hrpow]; ring
        _ ≤ (2 : ℝ) ^ (-(s - 2)) * (w n * (n : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg (hw n) (Real.rpow_nonneg hn0.le _))
  simpa only [tsum_mul_left] using hs_sum.tsum_le_tsum hterm (h2.mul_left _)

/-- As $s \to +\infty$, `RiemannZeta.riemannZetaReal s` tends to $1$. -/
theorem tendsto_riemannZetaReal_atTop :
    Tendsto riemannZetaReal atTop (𝓝 1) := by
  let w : ℕ → ℝ := fun n ↦ if n < 2 then 0 else 1
  let C : ℝ := ∑' n : ℕ, w n * (n : ℝ) ^ (-2 : ℝ)
  have hCsum : Summable fun n : ℕ ↦ w n * (n : ℝ) ^ (-2 : ℝ) :=
    (hasSum_nat_rpow_neg_riemannZetaReal one_lt_two).summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [w]; split_ifs <;> positivity)
      (fun n ↦ by dsimp only [w]; split_ifs <;> [ (rw [zero_mul]; positivity); simp ])
  have hbound : ∀ᶠ s in atTop,
      1 ≤ riemannZetaReal s ∧ riemannZetaReal s ≤ 1 + (2 : ℝ) ^ (-(s - 2)) * C := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hs1 : 1 < s := lt_of_lt_of_le one_lt_two hs
    refine ⟨(one_lt_riemannZetaReal hs1).le, ?_⟩
    have hsum := (hasSum_nat_rpow_neg_riemannZetaReal hs1).summable
    have hw_sum : Summable fun n : ℕ ↦ w n * (n : ℝ) ^ (-s) :=
      hsum.of_nonneg_of_le (fun n ↦ by dsimp only [w]; split_ifs <;> positivity)
        (fun n ↦ by dsimp only [w]; split_ifs <;> [ (rw [zero_mul]; positivity); simp ])
    have hsplit : riemannZetaReal s = 1 + ∑' n : ℕ, w n * (n : ℝ) ^ (-s) := by
      have hsub : (fun n : ℕ ↦ w n * (n : ℝ) ^ (-s)) =
          fun n : ℕ ↦ (n : ℝ) ^ (-s) - if n = 1 then 1 else 0 := by
        ext n
        rcases le_or_gt n 1 with hn | hn
        · interval_cases n <;> simp [w, Real.zero_rpow (by linarith : -s ≠ 0)]
        · have hnot : ¬n < 2 := by omega
          have hne : n ≠ 1 := by omega
          simp only [w, hnot, ↓reduceIte, hne, one_mul, sub_zero]
      rw [hsub, hsum.tsum_sub (hasSum_ite_eq 1 (1 : ℝ)).summable, tsum_ite_eq,
        ← riemannZetaReal_eq_tsum hs1]
      ring
    have htsum := tsum_rpow_neg_le_two_rpow_mul
      (fun n ↦ by dsimp only [w]; split_ifs <;> positivity)
      (by simp [w]) (by simp [w]) hCsum hs hw_sum
    linarith [hsplit, htsum]
  have hlim_exp : Tendsto (fun s : ℝ ↦ 1 + (2 : ℝ) ^ (-(s - 2)) * C) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_two_rpow_neg_sub_two_atTop.mul_const C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end RiemannZeta
