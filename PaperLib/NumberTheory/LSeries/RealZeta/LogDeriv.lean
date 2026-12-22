module

public import PaperLib.NumberTheory.LSeries.RealZeta.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Real Logarithmic Derivative of the Riemann Zeta Function and Zipf Fisher Information

This module develops the real logarithmic derivative $-\zeta'(s)/\zeta(s)$ and the Zipf Fisher
information $I(s) = \zeta''(s)/\zeta(s) - (\zeta'(s)/\zeta(s))^2$ on $(1, \infty)$:

1. **Definitions `RiemannZeta.negLogDerivZeta` and `RiemannZeta.zetaFisherInfo`**: first and
   second cumulants of $\log N$ under the Zipf exponential family $P_s(N = n) = n^{-s}/\zeta(s)$.
2. **Series representations, analyticity, and higher cumulant derivatives**: Dirichlet series
   formula for `RiemannZeta.negLogDerivZeta`, central-moment series formula for
   `RiemannZeta.zetaFisherInfo`, real-to-complex cast consistency on $(1, \infty)$,
   real-analyticity (`AnalyticOnNhd`), smoothness (`ContDiffOn ℝ ⊤`), and the negative third
   central moment derivative formula for `RiemannZeta.zetaFisherInfo` with strict negativity
   witness `deriv zetaFisherInfo 4 < 0`.
3. **Strict anti-monotonicity and boundary limits**: strict positivity of
   `RiemannZeta.zetaFisherInfo` on $(1, \infty)$, strict anti-monotonicity of
   `RiemannZeta.negLogDerivZeta` on $(1, \infty)$, and asymptotic limits $+\infty$ as $s \to 1^+$
   (via `TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le`) and $0$ as
   $s \to +\infty$.

## Main declarations

- `RiemannZeta.negLogDerivZeta`, `RiemannZeta.negLogDerivZeta_def`
- `RiemannZeta.zetaFisherInfo`, `RiemannZeta.zetaFisherInfo_def`
- `RiemannZeta.negLogDerivZeta_eq_tsum`, `RiemannZeta.negLogDerivZeta_pos`,
  `RiemannZeta.ofReal_negLogDerivZeta`
- `RiemannZeta.analyticOnNhd_negLogDerivZeta`, `RiemannZeta.contDiffOn_negLogDerivZeta`,
  `RiemannZeta.hasDerivAt_negLogDerivZeta`
- `RiemannZeta.zetaFisherInfo_eq_tsum`, `RiemannZeta.zetaFisherInfo_pos`,
  `RiemannZeta.analyticOnNhd_zetaFisherInfo`, `RiemannZeta.contDiffOn_zetaFisherInfo`,
  `RiemannZeta.hasDerivAt_zetaFisherInfo`, `RiemannZeta.deriv_zetaFisherInfo_eq_tsum`,
  `RiemannZeta.deriv_zetaFisherInfo_four_neg`
- `RiemannZeta.strictAntiOn_negLogDerivZeta`, `RiemannZeta.tendsto_negLogDerivZeta_nhdsGT_one`,
  `RiemannZeta.tendsto_negLogDerivZeta_atTop`

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace RiemannZeta

/-! ### 1. Definitions and Basic Series Identities -/

/-- The negative logarithmic derivative $-\zeta'(s) / \zeta(s)$ of
`RiemannZeta.riemannZetaReal`. -/
noncomputable def negLogDerivZeta (s : ℝ) : ℝ :=
  -deriv riemannZetaReal s / riemannZetaReal s

/-- Definitional unfolding of `RiemannZeta.negLogDerivZeta`. -/
theorem negLogDerivZeta_def (s : ℝ) :
    negLogDerivZeta s = -deriv riemannZetaReal s / riemannZetaReal s := by
  rfl

/-- The Zipf Fisher information $\zeta''(s) / \zeta(s) - (\zeta'(s) / \zeta(s))^2$
(the variance of $\log N$ under the Zipf law at exponent $s > 1$). -/
noncomputable def zetaFisherInfo (s : ℝ) : ℝ :=
  iteratedDeriv 2 riemannZetaReal s / riemannZetaReal s -
    (deriv riemannZetaReal s / riemannZetaReal s) ^ 2

/-- Definitional unfolding of `RiemannZeta.zetaFisherInfo`. -/
theorem zetaFisherInfo_def (s : ℝ) :
    zetaFisherInfo s =
      iteratedDeriv 2 riemannZetaReal s / riemannZetaReal s -
        (deriv riemannZetaReal s / riemannZetaReal s) ^ 2 := by
  rfl

/-- Series formula for `RiemannZeta.negLogDerivZeta` on $(1, \infty)$:
$-\zeta'(s)/\zeta(s) = (\sum'_{n=1}^\infty (\log n) n^{-s}) / \zeta(s)$. -/
theorem negLogDerivZeta_eq_tsum {s : ℝ} (hs : 1 < s) :
    negLogDerivZeta s =
      (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s)) / riemannZetaReal s := by
  rw [negLogDerivZeta_def, (hasDerivAt_riemannZetaReal hs).deriv, neg_neg]

/-- For $1 < s$, `RiemannZeta.negLogDerivZeta s` is strictly positive. -/
theorem negLogDerivZeta_pos {s : ℝ} (hs : 1 < s) :
    0 < negLogDerivZeta s := by
  rw [negLogDerivZeta_def]
  exact div_pos (neg_pos.mpr (deriv_riemannZetaReal_neg hs)) (riemannZetaReal_pos hs)

/-- For $1 < s$, casting `RiemannZeta.negLogDerivZeta s` to $\mathbb{C}$ recovers
$-\zeta'(s) / \zeta(s)$. -/
theorem ofReal_negLogDerivZeta {s : ℝ} (hs : 1 < s) :
    (negLogDerivZeta s : ℂ) = -logDeriv riemannZeta (s : ℂ) := by
  have hev : riemannZeta =ᶠ[𝓝 (s : ℂ)] LSeries 1 := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hs)) fun z hz ↦ (LSeries_one_eq_riemannZeta hz).symm
  have hL : deriv riemannZeta (s : ℂ) = -LSeries (LSeries.logMul 1) (s : ℂ) := by
    rw [hev.deriv_eq]
    refine LSeries_deriv ?_
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hLsummable : LSeriesSummable (LSeries.logMul 1) (s : ℂ) := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hterm : ∀ n : ℕ, LSeries.term (LSeries.logMul 1) (s : ℂ) n =
      ((Real.log (n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.logMul, Pi.one_apply, mul_one, div_eq_mul_inv,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hRsum : HasSum (fun n : ℕ ↦ ((Real.log (n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ))
      (((∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ)) := by
    have h1 : HasSum (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-s))
        (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
      simpa using
        (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le hs le_rfl).summable.hasSum
    exact Complex.hasSum_ofReal.mpr h1
  have hLsum0 : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul 1) (s : ℂ) n)
      (LSeries (LSeries.logMul 1) (s : ℂ)) :=
    hLsummable.LSeriesHasSum
  have hLsum : HasSum (fun n : ℕ ↦ ((Real.log (n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ))
      (LSeries (LSeries.logMul 1) (s : ℂ)) := by
    simpa only [hterm] using hLsum0
  have hd : ((deriv riemannZetaReal s : ℝ) : ℂ) = deriv riemannZeta (s : ℂ) := by
    rw [(hasDerivAt_riemannZetaReal hs).deriv, Complex.ofReal_neg, hL, hLsum.unique hRsum]
  rw [negLogDerivZeta_def, Complex.ofReal_div, Complex.ofReal_neg, hd, ofReal_riemannZetaReal hs,
    logDeriv_apply, neg_div]

/-! ### 2. Analyticity and Derivatives of `negLogDerivZeta` and `zetaFisherInfo` -/

/-- `RiemannZeta.negLogDerivZeta` is real-analytic on $(1, \infty)$. -/
theorem analyticOnNhd_negLogDerivZeta :
    AnalyticOnNhd ℝ negLogDerivZeta (Set.Ioi 1) := by
  have hfn : negLogDerivZeta = fun s ↦ -deriv riemannZetaReal s / riemannZetaReal s :=
    funext fun s ↦ negLogDerivZeta_def s
  rw [hfn]
  exact (analyticOnNhd_riemannZetaReal.deriv.neg).div analyticOnNhd_riemannZetaReal
    fun _ hs ↦ riemannZetaReal_ne_zero hs

/-- `RiemannZeta.negLogDerivZeta` is smooth ($C^\omega$, hence $C^\infty$) on $(1, \infty)$. -/
theorem contDiffOn_negLogDerivZeta :
    ContDiffOn ℝ ⊤ negLogDerivZeta (Set.Ioi 1) :=
  analyticOnNhd_negLogDerivZeta.contDiffOn_of_completeSpace

/-- For $1 < s$, `RiemannZeta.negLogDerivZeta` has derivative `-zetaFisherInfo s`. -/
theorem hasDerivAt_negLogDerivZeta {s : ℝ} (hs : 1 < s) :
    HasDerivAt negLogDerivZeta (-zetaFisherInfo s) s := by
  have h0 : HasDerivAt riemannZetaReal (deriv riemannZetaReal s) s :=
    (analyticOnNhd_riemannZetaReal s hs).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (deriv riemannZetaReal) (iteratedDeriv 2 riemannZetaReal s) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticOnNhd_riemannZetaReal.deriv s hs).differentiableAt.hasDerivAt
  have hne : riemannZetaReal s ≠ 0 := riemannZetaReal_ne_zero hs
  have hdiv := h1.neg.div h0 hne
  have hfn : (-deriv riemannZetaReal) / riemannZetaReal = negLogDerivZeta := by
    ext x; simp [negLogDerivZeta_def]
  rw [hfn] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [Pi.neg_apply, zetaFisherInfo_def]
  field_simp
  ring

private lemma summable_nat_log_pow_mul_rpow_neg {s : ℝ} (hs : 1 < s) (m : ℕ) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else Real.log (n : ℝ) ^ m * (n : ℝ) ^ (-s)) :=
  (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal hs m).summable

private lemma summable_log_sub_pow_mul_rpow_neg {s : ℝ} (hs : 1 < s) (μ : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦
      if n = 0 then 0 else (Real.log (n : ℝ) - μ) ^ k * (n : ℝ) ^ (-s)) := by
  have hle : ∀ n : ℕ,
      ‖if n = 0 then 0 else (Real.log (n : ℝ) - μ) ^ k * (n : ℝ) ^ (-s)‖ ≤
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |μ| ^ (k - j) *
          (if n = 0 then 0 else Real.log (n : ℝ) ^ j * (n : ℝ) ^ (-s)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ le_rfl
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))]
      have hpow : |Real.log (n : ℝ) - μ| ^ k ≤ (Real.log (n : ℝ) + |μ|) ^ k := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
        calc |Real.log (n : ℝ) - μ|
            ≤ |Real.log (n : ℝ)| + |μ| := abs_sub _ _
          _ = Real.log (n : ℝ) + |μ| := by
              rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      rw [add_pow] at hpow
      calc |Real.log (n : ℝ) - μ| ^ k * (n : ℝ) ^ (-s)
          ≤ (∑ j ∈ Finset.range (k + 1), Real.log (n : ℝ) ^ j * |μ| ^ (k - j) *
              (Nat.choose k j : ℝ)) * (n : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
        _ = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |μ| ^ (k - j) *
              (Real.log (n : ℝ) ^ j * (n : ℝ) ^ (-s)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |μ| ^ (k - j) *
        (if n = 0 then 0 else Real.log (n : ℝ) ^ j * (n : ℝ) ^ (-s))) ?_ hle
  refine summable_sum fun j _ ↦ ?_
  exact (summable_nat_log_pow_mul_rpow_neg hs j).mul_left _

private lemma tsum_ite_rpow_neg_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n = 0 then 0 else (n : ℝ) ^ (-s)) = riemannZetaReal s := by
  simpa [iteratedDeriv_zero] using (iteratedDeriv_riemannZetaReal_eq_tsum hs 0).symm

private lemma tsum_ite_log_mul_rpow_neg_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) =
      -deriv riemannZetaReal s := by
  have h1 := iteratedDeriv_riemannZetaReal_eq_tsum hs 1
  simp only [iteratedDeriv_one, pow_one, neg_mul, one_mul] at h1
  linarith

private lemma tsum_ite_log_sq_mul_rpow_neg_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n = 0 then 0 else Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-s)) =
      iteratedDeriv 2 riemannZetaReal s := by
  have h2 := iteratedDeriv_riemannZetaReal_eq_tsum hs 2
  norm_num at h2
  exact h2.symm

/-- Central-moment series formula for `RiemannZeta.zetaFisherInfo` on $(1, \infty)$:
$$I(s) = \frac{1}{\zeta(s)} \sum_{n=1}^{\infty} (\log n - \mu(s))^2 n^{-s},$$
where $\mu(s) = -\zeta'(s)/\zeta(s)$. -/
theorem zetaFisherInfo_eq_tsum {s : ℝ} (hs : 1 < s) :
    zetaFisherInfo s =
      (∑' n : ℕ, if n = 0 then 0 else
        (Real.log (n : ℝ) - negLogDerivZeta s) ^ 2 * (n : ℝ) ^ (-s)) /
        riemannZetaReal s := by
  let μ := negLogDerivZeta s
  have hs0 : Summable (fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) ^ (-s)) := by
    simpa using summable_nat_log_pow_mul_rpow_neg hs 0
  have hs1 : Summable (fun n : ℕ ↦ if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
    simpa using summable_nat_log_pow_mul_rpow_neg hs 1
  have hs2 := summable_nat_log_pow_mul_rpow_neg hs 2
  have hexp : (fun n : ℕ ↦ if n = 0 then 0 else (Real.log (n : ℝ) - μ) ^ 2 * (n : ℝ) ^ (-s)) =
      (fun n : ℕ ↦ (if n = 0 then 0 else Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-s)) -
        2 * μ * (if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) +
        μ ^ 2 * (if n = 0 then 0 else (n : ℝ) ^ (-s))) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp only [hn, ↓reduceIte]; ring)]
  rw [hexp, (hs2.sub (hs1.mul_left (2 * μ))).tsum_add (hs0.mul_left (μ ^ 2)),
    hs2.tsum_sub (hs1.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left,
    tsum_ite_rpow_neg_eq hs, tsum_ite_log_mul_rpow_neg_eq hs, tsum_ite_log_sq_mul_rpow_neg_eq hs,
    zetaFisherInfo_def]
  have hne : riemannZetaReal s ≠ 0 := riemannZetaReal_ne_zero hs
  dsimp only [μ]
  rw [negLogDerivZeta_def]
  field_simp
  ring

/-- For $1 < s$, the Zipf Fisher information `RiemannZeta.zetaFisherInfo s` is strictly
positive. -/
theorem zetaFisherInfo_pos {s : ℝ} (hs : 1 < s) :
    0 < zetaFisherInfo s := by
  rw [zetaFisherInfo_eq_tsum hs]
  refine div_pos ?_ (riemannZetaReal_pos hs)
  refine (summable_log_sub_pow_mul_rpow_neg hs (negLogDerivZeta s) 2).tsum_pos (fun n ↦ ?_) 1 ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
  · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Real.log_one, zero_sub,
      neg_sq, Real.one_rpow, mul_one]
    exact sq_pos_of_pos (negLogDerivZeta_pos hs)

/-- `RiemannZeta.zetaFisherInfo` is real-analytic on $(1, \infty)$. -/
theorem analyticOnNhd_zetaFisherInfo :
    AnalyticOnNhd ℝ zetaFisherInfo (Set.Ioi 1) := by
  have hfn : zetaFisherInfo = fun s ↦
      iteratedDeriv 2 riemannZetaReal s / riemannZetaReal s -
        (deriv riemannZetaReal s / riemannZetaReal s) ^ 2 :=
    funext fun s ↦ zetaFisherInfo_def s
  rw [hfn]
  have h2 : AnalyticOnNhd ℝ (iteratedDeriv 2 riemannZetaReal) (Set.Ioi 1) := by
    simpa only [iteratedDeriv_eq_iterate] using analyticOnNhd_riemannZetaReal.iterated_deriv 2
  exact (h2.div analyticOnNhd_riemannZetaReal fun _ hs ↦ riemannZetaReal_ne_zero hs).sub
    ((analyticOnNhd_riemannZetaReal.deriv.div analyticOnNhd_riemannZetaReal
      fun _ hs ↦ riemannZetaReal_ne_zero hs).pow 2)

/-- `RiemannZeta.zetaFisherInfo` is smooth ($C^\omega$, hence $C^\infty$) on $(1, \infty)$. -/
theorem contDiffOn_zetaFisherInfo :
    ContDiffOn ℝ ⊤ zetaFisherInfo (Set.Ioi 1) :=
  analyticOnNhd_zetaFisherInfo.contDiffOn_of_completeSpace

/-- For $1 < s$, `RiemannZeta.zetaFisherInfo` has derivative equal to minus the third central
moment of $\log N$ under the Zipf law at exponent $s$. -/
theorem hasDerivAt_zetaFisherInfo {s : ℝ} (hs : 1 < s) :
    HasDerivAt zetaFisherInfo
      (-(∑' n : ℕ, if n = 0 then 0 else
        (Real.log (n : ℝ) - negLogDerivZeta s) ^ 3 * (n : ℝ) ^ (-s)) /
        riemannZetaReal s) s := by
  have h0 : HasDerivAt riemannZetaReal (deriv riemannZetaReal s) s :=
    (analyticOnNhd_riemannZetaReal s hs).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (deriv riemannZetaReal) (iteratedDeriv 2 riemannZetaReal s) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticOnNhd_riemannZetaReal.deriv s hs).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (iteratedDeriv 2 riemannZetaReal) (iteratedDeriv 3 riemannZetaReal s) s := by
    have h2a : AnalyticOnNhd ℝ (iteratedDeriv 2 riemannZetaReal) (Set.Ioi 1) := by
      simpa only [iteratedDeriv_eq_iterate] using analyticOnNhd_riemannZetaReal.iterated_deriv 2
    have hd := (h2a s hs).differentiableAt.hasDerivAt
    simpa only [← iteratedDeriv_succ] using hd
  have hne : riemannZetaReal s ≠ 0 := riemannZetaReal_ne_zero hs
  have hderiv := (h2.div h0 hne).sub ((h1.div h0 hne).pow 2)
  have hfn : iteratedDeriv 2 riemannZetaReal / riemannZetaReal -
      (deriv riemannZetaReal / riemannZetaReal) ^ 2 = zetaFisherInfo := by
    ext x; simp [zetaFisherInfo_def]
  rw [hfn] at hderiv
  refine hderiv.congr_deriv ?_
  let μ := negLogDerivZeta s
  have hs0 : Summable (fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) ^ (-s)) := by
    simpa using summable_nat_log_pow_mul_rpow_neg hs 0
  have hs1 : Summable (fun n : ℕ ↦ if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
    simpa using summable_nat_log_pow_mul_rpow_neg hs 1
  have hs2 := summable_nat_log_pow_mul_rpow_neg hs 2
  have hs3 := summable_nat_log_pow_mul_rpow_neg hs 3
  have hexp : (fun n : ℕ ↦ if n = 0 then 0 else (Real.log (n : ℝ) - μ) ^ 3 * (n : ℝ) ^ (-s)) =
      (fun n : ℕ ↦ (if n = 0 then 0 else Real.log (n : ℝ) ^ 3 * (n : ℝ) ^ (-s)) -
        3 * μ * (if n = 0 then 0 else Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-s)) +
        3 * μ ^ 2 * (if n = 0 then 0 else Real.log (n : ℝ) * (n : ℝ) ^ (-s)) -
        μ ^ 3 * (if n = 0 then 0 else (n : ℝ) ^ (-s))) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      ring
  rw [hexp, (((hs3.sub (hs2.mul_left (3 * μ))).add (hs1.mul_left (3 * μ ^ 2))).tsum_sub
      (hs0.mul_left (μ ^ 3))),
    ((hs3.sub (hs2.mul_left (3 * μ))).tsum_add (hs1.mul_left (3 * μ ^ 2))),
    hs3.tsum_sub (hs2.mul_left (3 * μ)), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have ht3 : (∑' n : ℕ, if n = 0 then 0 else Real.log (n : ℝ) ^ 3 * (n : ℝ) ^ (-s)) =
      -iteratedDeriv 3 riemannZetaReal s := by
    have h := iteratedDeriv_riemannZetaReal_eq_tsum hs 3
    norm_num at h
    linarith
  rw [tsum_ite_rpow_neg_eq hs, tsum_ite_log_mul_rpow_neg_eq hs,
    tsum_ite_log_sq_mul_rpow_neg_eq hs, ht3]
  dsimp only [μ]
  rw [negLogDerivZeta_def]
  simp only [Pi.div_apply, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- For $1 < s$, the derivative of `RiemannZeta.zetaFisherInfo` is the negative third central
moment of $\log N$ under the Zipf law at exponent $s$. -/
theorem deriv_zetaFisherInfo_eq_tsum {s : ℝ} (hs : 1 < s) :
    deriv zetaFisherInfo s =
      -(∑' n : ℕ, if n = 0 then 0 else
        (Real.log (n : ℝ) - negLogDerivZeta s) ^ 3 * (n : ℝ) ^ (-s)) /
        riemannZetaReal s :=
  (hasDerivAt_zetaFisherInfo hs).deriv

private lemma half_lt_log_two_and_log_two_lt_one :
    (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_lt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two hexp_gt2
  have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num; exact hexp_lt4
  have hexp_half : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact ⟨by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half,
    hlog2_lt1⟩

private lemma tsum_le_sum_range_add_of_le_sub {a g : ℕ → ℝ} {k₀ : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (hg : ∀ k, 0 ≤ g k)
    (htele : ∀ n, k₀ ≤ n → a n ≤ C * (g (n - 1) - g n)) :
    ∑' n : ℕ, a n ≤ ∑ n ∈ Finset.range k₀, a n + C * g (k₀ - 1) := by
  refine Real.tsum_le_of_sum_range_le ha fun N ↦ ?_
  rcases le_or_gt N k₀ with hN | hN
  · calc ∑ n ∈ Finset.range N, a n
        ≤ ∑ n ∈ Finset.range k₀, a n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ ↦ ha n
      _ ≤ ∑ n ∈ Finset.range k₀, a n + C * g (k₀ - 1) :=
          le_add_of_nonneg_right (mul_nonneg hC (hg _))
  · rw [← Finset.sum_range_add_sum_Ico _ hN.le]
    have hsub := Finset.sum_Ico_sub (fun k : ℕ ↦ g (k - 1)) hN.le
    simp only [Nat.add_sub_cancel] at hsub
    rw [Finset.sum_sub_distrib] at hsub
    have htail : ∑ n ∈ Finset.Ico k₀ N, a n ≤ C * (g (k₀ - 1) - g (N - 1)) := by
      calc ∑ n ∈ Finset.Ico k₀ N, a n
          ≤ ∑ n ∈ Finset.Ico k₀ N, C * (g (n - 1) - g n) :=
            Finset.sum_le_sum fun n hn ↦ htele n (Finset.mem_Ico.mp hn).1
        _ = C * (∑ n ∈ Finset.Ico k₀ N, g (n - 1) - ∑ n ∈ Finset.Ico k₀ N, g n) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = C * (g (k₀ - 1) - g (N - 1)) := by congr 1; linarith [hsub]
    have hgN : 0 ≤ C * g (N - 1) := mul_nonneg hC (hg _)
    linarith [htail, hgN]

private lemma negLogDerivZeta_four_le_one_eighth : negLogDerivZeta 4 ≤ 1 / 8 := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hlog2_lt1 : Real.log 2 < 1 := half_lt_log_two_and_log_two_lt_one.2
  have hteles : ∀ n : ℕ, 2 ≤ n →
      Real.log (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) ≤
        (1 / 4 : ℝ) * ((((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ -
          ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) := fun n hn ↦ by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn0 zero_lt_two)
      rw [Real.log_div hn0.ne' two_ne_zero] at h1
      linarith [hlog2_lt1]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hdiff : ((((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ - ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) =
        2 / (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [hcast, hcast2]; field_simp; ring
    have hcube : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hinv : ((n : ℝ) ^ 3)⁻¹ ≤ (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))⁻¹ :=
      inv_anti₀ (mul_pos (mul_pos hn1_pos hn0) (by linarith)) hcube
    have hrpow : (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hn0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp
    calc Real.log (n : ℝ) * (n : ℝ) ^ (-4 : ℝ)
        ≤ ((n : ℝ) / 2) * (n : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hn0.le _)
      _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 3)⁻¹ := by rw [← hrpow]; ring
      _ ≤ (1 / 2 : ℝ) * (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (1 / 4 : ℝ) * ((((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ -
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) := by rw [hdiff]; ring
  have htsum_le := tsum_le_sum_range_add_of_le_sub (k₀ := 2) (C := 1 / 4)
    (g := fun k : ℕ ↦ (((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹)) (by norm_num)
    (fun n ↦ mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) (-4)))
    (fun _ ↦ by positivity)
    fun n hn ↦ by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hteles n hn
  have hhead : ∑ n ∈ Finset.range 2, Real.log (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) = 0 := by
    simp [Finset.sum_range_succ]
  have hrhs : (1 / 4 : ℝ) * (((((2 - 1 : ℕ) : ℝ) * ((2 - 1 + 1 : ℕ) : ℝ)))⁻¹) = 1 / 8 := by
    norm_num
  have hle_eigth : ∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) ≤ 1 / 8 := by
    linarith [htsum_le, hhead, hrhs]
  rw [negLogDerivZeta_eq_tsum h4]
  exact div_le_of_le_mul₀ (riemannZetaReal_pos h4).le (by norm_num)
    (by nlinarith [one_lt_riemannZetaReal h4, hle_eigth])

/-- Witness proving that `RiemannZeta.zetaFisherInfo` has strictly negative (hence nonzero)
derivative at $s = 4$. -/
theorem deriv_zetaFisherInfo_four_neg :
    deriv zetaFisherInfo 4 < 0 := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  rw [deriv_zetaFisherInfo_eq_tsum h4]
  refine div_neg_of_neg_of_pos (neg_lt_zero.mpr ?_) (riemannZetaReal_pos h4)
  let μ := negLogDerivZeta 4
  have hμ_nonneg : 0 ≤ μ := (negLogDerivZeta_pos h4).le
  have hμ_lt : μ < (1 / 4 : ℝ) * Real.log 2 :=
    lt_of_le_of_lt negLogDerivZeta_four_le_one_eighth
      (by linarith [half_lt_log_two_and_log_two_lt_one.1])
  have hsum3 := summable_log_sub_pow_mul_rpow_neg h4 μ 3
  rw [← hsum3.sum_add_tsum_nat_add 3]
  have hhead : ∑ i ∈ Finset.range 3,
      (if i = 0 then 0 else (Real.log (i : ℝ) - μ) ^ 3 * (i : ℝ) ^ (-4 : ℝ)) =
      -μ ^ 3 + (Real.log 2 - μ) ^ 3 * (2 : ℝ) ^ (-4 : ℝ) := by
    simp [Finset.sum_range_succ]
    ring
  have hpow2 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by norm_num
  have hhead_pos : 0 < -μ ^ 3 + (Real.log 2 - μ) ^ 3 * (2 : ℝ) ^ (-4 : ℝ) := by
    rw [hpow2]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : μ ^ 3 < ((1 / 4 : ℝ) * Real.log 2) ^ 3 :=
      pow_lt_pow_left₀ hμ_lt hμ_nonneg (by norm_num)
    have h2 : ((3 / 4 : ℝ) * Real.log 2) ^ 3 < (Real.log 2 - μ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith [show ((3 / 4 : ℝ) * Real.log 2) ^ 3 * (1 / 16 : ℝ) -
      ((1 / 4 : ℝ) * Real.log 2) ^ 3 = (11 / 1024 : ℝ) * Real.log 2 ^ 3 by ring,
      mul_pos (by norm_num : (0 : ℝ) < 11 / 1024) (pow_pos hlog2_pos 3)]
  have htail_nonneg : 0 ≤ ∑' k : ℕ,
      (if k + 3 = 0 then 0 else (Real.log ((k + 3 : ℕ) : ℝ) - μ) ^ 3 *
        ((k + 3 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    refine tsum_nonneg fun k ↦ ?_
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hk2 : (2 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 (k + 1)
    have hlogk : Real.log 2 ≤ Real.log ((k + 3 : ℕ) : ℝ) :=
      Real.log_le_log zero_lt_two hk2
    have hsub : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) - μ := by
      linarith [hlogk, hμ_lt, Real.log_pos one_lt_two]
    exact mul_nonneg (pow_nonneg hsub 3) (Real.rpow_nonneg (Nat.cast_nonneg (k + 3)) (-4))
  linarith [hhead, hhead_pos, htail_nonneg]

/-! ### 3. Monotonicity and Boundary Limits of `negLogDerivZeta` -/

/-- `RiemannZeta.negLogDerivZeta` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_negLogDerivZeta :
    StrictAntiOn negLogDerivZeta (Set.Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) contDiffOn_negLogDerivZeta.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_negLogDerivZeta hx).deriv]
  exact neg_lt_zero.mpr (zetaFisherInfo_pos hx)

private lemma tendsto_sub_one_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact sub_pos.mpr hs

/-- As $s \to 1^+$, `RiemannZeta.negLogDerivZeta s` tends to $+\infty$. -/
theorem tendsto_negLogDerivZeta_nhdsGT_one :
    Tendsto negLogDerivZeta (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hbound : ∀ᶠ s in 𝓝[>] (1 : ℝ), (s - 1)⁻¹ - C ≤ negLogDerivZeta s := by
    have hmem : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioc_mem_nhdsGT one_lt_two
    filter_upwards [hmem] with s hs
    have hη0 : 0 < s - 1 := sub_pos.mpr hs.1
    have hη1 : s - 1 ≤ 1 := by linarith [hs.2]
    have hnorm := hC (s - 1) hη0 hη1
    have hadd : (1 : ℂ) + ((s - 1 : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
    rw [hadd, ← ofReal_negLogDerivZeta hs.1, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    linarith [neg_le_abs (negLogDerivZeta s - (s - 1)⁻¹)]
  have hlim : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹ - C) (𝓝[>] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp tendsto_sub_one_nhdsGT_one).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' _ hbound hlim

private lemma tendsto_two_rpow_neg_sub_two_atTop :
    Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ (-(s - 2))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))))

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

/-- As $s \to +\infty$, `RiemannZeta.negLogDerivZeta s` tends to $0$. -/
theorem tendsto_negLogDerivZeta_atTop :
    Tendsto negLogDerivZeta atTop (𝓝 0) := by
  let M : ℝ := ∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ)
  have hMsum : Summable (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by
    simpa using
      (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le one_lt_two le_rfl).summable
  have hbound : ∀ᶠ s in atTop,
      0 ≤ negLogDerivZeta s ∧ negLogDerivZeta s ≤ (2 : ℝ) ^ (-(s - 2)) * M := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hs1 : 1 < s := lt_of_lt_of_le one_lt_two hs
    refine ⟨(negLogDerivZeta_pos hs1).le, ?_⟩
    rw [negLogDerivZeta_eq_tsum hs1]
    have hsum_s : Summable (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-s)) := by
      simpa using
        (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal_of_one_le hs1 le_rfl).summable
    have htsum := tsum_rpow_neg_le_two_rpow_mul Real.log_natCast_nonneg
      (by simp) (by simp) hMsum hs hsum_s
    exact div_le_of_le_mul₀ (riemannZetaReal_pos hs1).le (by positivity)
      (by nlinarith [one_lt_riemannZetaReal hs1, htsum,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(s - 2)) * M by positivity])
  have hlim : Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ (-(s - 2)) * M) atTop (𝓝 0) := by
    simpa using tendsto_two_rpow_neg_sub_two_atTop.mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end RiemannZeta
