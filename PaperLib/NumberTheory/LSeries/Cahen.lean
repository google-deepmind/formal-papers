module

public import PaperLib.NumberTheory.LSeries.Conditional

import PaperLib.NumberTheory.LSeries.Continuation
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Cahen's Abscissa Formulas and Separating Alternating Witnesses

This module establishes Cahen's partial-sum and tail-remainder formulas for the abscissa of
ordinary convergence $\sigma_c(f)$ (`TauCeti.LSeries.abscissaOfConv`) and evaluates them on the
canonical alternating and alternating-harmonic Dirichlet series:
* the extended-real logarithmic growth ratio `LSeries.cahenTerm` (guarded at $S(N) = 0$ and
  $N < 2$ by taking value $\bot = -\infty$), Cahen's partial-sum growth exponent
  `LSeries.cahenAbscissa`, and Cahen's tail-remainder growth exponent `LSeries.cahenTailAbscissa`;
* the unconditional bound $\sigma_c(f) \le \alpha(f)$, the summation-by-parts bound
  $\sum_{k=1}^N f(k) = O(N^{\mathrm{Re}(s)})$ for ordinarily convergent $L(f, s)$ with
  $\mathrm{Re}(s) > 0$, the identity $\max(0, \sigma_c(f)) = \max(0, \alpha(f))$, and exact
  equality $\sigma_c(f) = \alpha(f)$ whenever $\sigma_c(f) \ge 0$ (in particular when $L(f, 0)$
  fails to converge ordinarily);
* the negative-abscissa tail formula $\sigma_c(f) = \beta(f) \le 0$ whenever $L(f, 0)$ converges
  ordinarily;
* explicit separating evaluations on $f_0(n) = (-1)^{n+1}$ ($\sigma_c = 0 < 1 = \sigma_a$,
  $\alpha(f_0) = 0$, $\neg \mathrm{Converges}(f_0, 0)$) and on $f_1(n) = (-1)^{n+1} / n$
  ($\sigma_c = -1 < 0 = \sigma_a$, $L_{\mathrm{ord}}(f_1, 0) = \log 2$, $\beta(f_1) = -1$).

## Main declarations

- `LSeries.cahenTerm`, `LSeries.cahenAbscissa`, `LSeries.cahenTailAbscissa`: extended-real
  logarithmic growth ratios and partial-sum / tail-remainder growth exponents.
- `TauCeti.LSeries.abscissaOfConv_le_cahenAbscissa`,
  `TauCeti.LSeriesConverges.sum_Icc_isBigO_rpow`,
  `TauCeti.LSeries.max_zero_abscissaOfConv_eq_max_zero_cahenAbscissa`,
  `TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_nonneg`,
  `TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_not_converges_zero`: Cahen's partial-sum
  abscissa theorem.
- `TauCeti.LSeriesConverges.cahenTailAbscissa_nonpos`,
  `TauCeti.LSeriesConverges.abscissaOfConv_eq_cahenTailAbscissa`: negative-abscissa tail formula.
- `TauCeti.not_LSeriesConverges_neg_one_pow_add_one_zero`,
  `LSeries.cahenAbscissa_neg_one_pow_add_one`,
  `TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one`,
  `LSeries.abscissaOfAbsConv_neg_one_pow_add_one`: separating abscissa witnesses for
  $f_0(n) = (-1)^{n+1}$.
- `TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one_div`,
  `LSeries.abscissaOfAbsConv_neg_one_pow_add_one_div`,
  `TauCeti.LSeriesConverges_neg_one_pow_add_one_div_zero`,
  `LSeries.orderedSum_neg_one_pow_add_one_div_zero`,
  `LSeries.cahenTailAbscissa_neg_one_pow_add_one_div`,
  `LSeries.limsup_cahenTerm_log_two_sub_sum_neg_one_pow_add_one_div`: separating abscissa, special
  value $\log 2$, and tail growth exponent $-1$ for $f_1(n) = (-1)^{n+1} / n$.

## References

* Shai Haran, *Meditations on the Farey Fractal*, arXiv:2105.14537 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Complex Filter Finset Set Asymptotics
open scoped Topology

/-! ### Cahen's partial-sum abscissa formula and negative-abscissa tail formula -/

namespace LSeries

/-- Extended-real logarithmic growth ratio $\frac{\log \lvert S(N) \rvert}{\log N} \in
[-\infty, +\infty]$ guarded at $S(N) = 0$ and $N < 2$ by taking value $\bot = -\infty$. -/
noncomputable def cahenTerm (S : ℕ → ℂ) (N : ℕ) : EReal :=
  if S N = 0 ∨ N < 2 then ⊥ else ((Real.log ‖S N‖ / Real.log N : ℝ) : EReal)

/-- Definitional unfolding of `LSeries.cahenTerm`. -/
theorem cahenTerm_def (S : ℕ → ℂ) (N : ℕ) :
    cahenTerm S N =
      if S N = 0 ∨ N < 2 then ⊥ else ((Real.log ‖S N‖ / Real.log N : ℝ) : EReal) := by
  rfl

/-- `LSeries.cahenTerm` evaluates to $\bot$ whenever $S(N) = 0$. -/
@[simp, grind =]
theorem cahenTerm_of_eq_zero {S : ℕ → ℂ} {N : ℕ} (hS : S N = 0) : cahenTerm S N = ⊥ := by
  simp [cahenTerm_def, hS]

/-- `LSeries.cahenTerm` evaluates to $\bot$ for $N < 2$. -/
@[simp, grind =]
theorem cahenTerm_of_lt_two {S : ℕ → ℂ} {N : ℕ} (hN : N < 2) : cahenTerm S N = ⊥ := by
  simp [cahenTerm_def, hN]

/-- At index $0$, `LSeries.cahenTerm` takes the guard value $\bot$. -/
theorem cahenTerm_zero (S : ℕ → ℂ) : cahenTerm S 0 = ⊥ := cahenTerm_of_lt_two (by decide)

/-- At index $1$, `LSeries.cahenTerm` takes the guard value $\bot$. -/
theorem cahenTerm_one (S : ℕ → ℂ) : cahenTerm S 1 = ⊥ := cahenTerm_of_lt_two (by decide)

/-- For $S(N) \ne 0$ and $N \ge 2$, `LSeries.cahenTerm` equals
$(\log \lVert S(N) \rVert) / \log N$. -/
@[simp, grind =]
theorem cahenTerm_of_ne_zero {S : ℕ → ℂ} {N : ℕ} (hS : S N ≠ 0) (hN : 2 ≤ N) :
    cahenTerm S N = ((Real.log ‖S N‖ / Real.log N : ℝ) : EReal) := by
  rw [cahenTerm_def, ite_eq_right_iff]
  rintro (h | h)
  · exact absurd h hS
  · exact absurd h (not_lt.mpr hN)

/-- Cahen's partial-sum growth exponent
$\alpha(f) := \limsup_{N \to \infty} \frac{\log \lvert \sum_{k=1}^N f(k) \rvert}{\log N} \in
[-\infty, +\infty]$. -/
noncomputable def cahenAbscissa (f : ℕ → ℂ) : EReal :=
  Filter.limsup (cahenTerm (fun N ↦ ∑ k ∈ Finset.Icc 1 N, f k)) atTop

/-- Definitional unfolding of `LSeries.cahenAbscissa`. -/
theorem cahenAbscissa_def (f : ℕ → ℂ) :
    cahenAbscissa f = Filter.limsup (cahenTerm (fun N ↦ ∑ k ∈ Finset.Icc 1 N, f k)) atTop := by
  rfl

/-- `LSeries.cahenAbscissa` depends only on coefficients away from $0$. -/
theorem cahenAbscissa_congr {f g : ℕ → ℂ} (h : ∀ {n}, n ≠ 0 → f n = g n) :
    cahenAbscissa f = cahenAbscissa g := by
  have hsum : (fun N ↦ ∑ k ∈ Finset.Icc 1 N, f k) = fun N ↦ ∑ k ∈ Finset.Icc 1 N, g k := by
    ext N; exact Finset.sum_congr rfl fun k hk ↦ h (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [cahenAbscissa_def, cahenAbscissa_def, hsum]

/-- Cahen's tail-remainder growth exponent
$\beta(f) := \limsup_{N \to \infty}
\frac{\log \lvert L_{\mathrm{ord}}(f, 0) - \sum_{k=1}^N f(k) \rvert}{\log N} \in
[-\infty, +\infty]$. -/
noncomputable def cahenTailAbscissa (f : ℕ → ℂ) : EReal :=
  Filter.limsup (cahenTerm (fun N ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k)) atTop

/-- Definitional unfolding of `LSeries.cahenTailAbscissa`. -/
theorem cahenTailAbscissa_def (f : ℕ → ℂ) :
    cahenTailAbscissa f =
      Filter.limsup
        (cahenTerm (fun N ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k)) atTop := by
  rfl

/-- `LSeries.cahenTailAbscissa` depends only on coefficients away from $0$. -/
theorem cahenTailAbscissa_congr {f g : ℕ → ℂ} (h : ∀ {n}, n ≠ 0 → f n = g n) :
    cahenTailAbscissa f = cahenTailAbscissa g := by
  have htail : (fun N ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k) =
      fun N ↦ LSeries.orderedSum g 0 - ∑ k ∈ Finset.Icc 1 N, g k := by
    ext N
    rw [orderedSum_congr h 0]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦
      h (by have := (Finset.mem_Icc.mp hk).1; omega))
  rw [cahenTailAbscissa_def, cahenTailAbscissa_def, htail]

private lemma isBigO_rpow_of_limsup_cahenTerm_lt {S : ℕ → ℂ} {r : ℝ}
    (h : Filter.limsup (cahenTerm S) atTop < (r : EReal)) :
    S =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ r := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt h, eventually_ge_atTop 2] with N hlt hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le r)]
  rcases eq_or_ne (S N) 0 with hS0 | hSne
  · simp [hS0, Real.rpow_nonneg hN_pos.le r]
  · rw [cahenTerm_of_ne_zero hSne hN2, EReal.coe_lt_coe_iff] at hlt
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_lt : Real.log ‖S N‖ < Real.log ((N : ℝ) ^ r) := by
      rw [Real.log_rpow hN_pos]; exact (div_lt_iff₀ hlogN).mp hlt
    exact ((Real.log_lt_log_iff (norm_pos_iff.mpr hSne)
      (Real.rpow_pos_of_pos hN_pos r)).mp hlog_lt).le

private lemma limsup_cahenTerm_le_of_isBigO_rpow {S : ℕ → ℂ} {r : ℝ}
    (hO : S =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ r) :
    Filter.limsup (cahenTerm S) atTop ≤ (r : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r', hrr', hr'c⟩ := EReal.exists_between_coe_real hc
  have hlt : r < r' := EReal.coe_lt_coe_iff.mp hrr'
  obtain ⟨C, -, hC⟩ := hO.exists_pos
  have hgrow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (r' - r)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N in atTop, cahenTerm S N ≤ (r' : EReal) := by
    filter_upwards [hC.bound, tendsto_atTop.mp hgrow C, eventually_ge_atTop 2] with N hSN hNC hN2
    rcases eq_or_ne (S N) 0 with hS0 | hSne
    · simp [hS0]
    · rw [cahenTerm_of_ne_zero hSne hN2, EReal.coe_le_coe_iff]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [div_le_iff₀ hlogN, ← Real.log_rpow hN_pos]
      refine Real.log_le_log (norm_pos_iff.mpr hSne) ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le r)] at hSN
      calc ‖S N‖ ≤ C * (N : ℝ) ^ r := hSN
        _ ≤ (N : ℝ) ^ (r' - r) * (N : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hNC (Real.rpow_nonneg hN_pos.le r)
        _ = (N : ℝ) ^ r' := by rw [← Real.rpow_add hN_pos, sub_add_cancel]
  have hlim_le : Filter.limsup (cahenTerm S) atTop ≤ (r' : EReal) := by
    rw [Filter.limsup_eq]
    exact sInf_le hev
  exact hlim_le.trans hr'c.le

end LSeries

/-- **Cahen's upper bound.** Unconditionally, $\sigma_c(f) \le \alpha(f)$. -/
theorem TauCeti.LSeries.abscissaOfConv_le_cahenAbscissa (f : ℕ → ℂ) :
    TauCeti.LSeries.abscissaOfConv f ≤ LSeries.cahenAbscissa f := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr, hrc⟩ := EReal.exists_between_coe_real hc
  rw [LSeries.cahenAbscissa_def] at hr
  exact (TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO
    (LSeries.isBigO_rpow_of_limsup_cahenTerm_lt hr)).trans hrc.le

/-- If $L(f, s)$ converges ordinarily at $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, then
$\sum_{k=1}^N f(k) = O(N^{\mathrm{Re}(s)})$ as $N \to \infty$. -/
theorem TauCeti.LSeriesConverges.sum_Icc_isBigO_rpow {f : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hs : 0 < s.re) :
    (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, f k) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ s.re := by
  set A : ℕ → ℂ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, LSeries.term f s k
  have hA_lim : Tendsto A atTop (𝓝 (LSeries.orderedSum f s)) := by
    simp only [A, LSeries.sum_Icc_one_term_eq_sum_range_succ]
    exact hf.tendsto_sum_term_orderedSum.comp (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := hA_lim.norm.bddAbove_range
  have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM ⟨0, rfl⟩)
  refine Asymptotics.IsBigO.of_bound (M * (1 + ‖s‖ / s.re)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le s.re)]
  have hfk : ∑ k ∈ Finset.Icc 1 N, f k =
      ∑ k ∈ Finset.Ico 1 (N + 1), LSeries.term f s k * (k : ℂ) ^ s := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [LSeries.term_of_ne_zero (by omega),
      div_mul_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega))))]
  rw [hfk]
  have hvar : ∑ k ∈ Finset.Ico 1 N, ‖(k : ℂ) ^ s - ((k + 1 : ℕ) : ℂ) ^ s‖ ≤
      (‖s‖ / s.re) * (N : ℝ) ^ s.re := by
    calc
      ∑ k ∈ Finset.Ico 1 N, ‖(k : ℂ) ^ s - ((k + 1 : ℕ) : ℂ) ^ s‖
        ≤ ∑ k ∈ Finset.Ico 1 N, (‖s‖ / s.re) * (((k + 1 : ℕ) : ℝ) ^ s.re - (k : ℝ) ^ s.re) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [norm_sub_rev]
            exact LSeries.norm_succ_cpow_sub_cpow_le hs.ne' (Finset.mem_Ico.mp hk).1
      _ = (‖s‖ / s.re) * ((N : ℝ) ^ s.re - (1 : ℝ) ^ s.re) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ s.re) hN1, Nat.cast_one]
      _ ≤ (‖s‖ / s.re) * (N : ℝ) ^ s.re :=
          mul_le_mul_of_nonneg_left (by rw [Real.one_rpow]; linarith)
            (div_nonneg (norm_nonneg s) hs.le)
  have hN_sub : N + 1 - 1 = N := by omega
  calc
    ‖∑ k ∈ Finset.Ico 1 (N + 1), LSeries.term f s k * (k : ℂ) ^ s‖
      ≤ M * (‖((N + 1 - 1 : ℕ) : ℂ) ^ s‖ +
          ∑ k ∈ Finset.Ico 1 (N + 1 - 1), ‖(k : ℂ) ^ s - ((k + 1 : ℕ) : ℂ) ^ s‖) :=
        LSeries.norm_sum_Ico_mul_le_of_partial_bound (LSeries.term f s) (fun k : ℕ ↦ (k : ℂ) ^ s)
          (Nat.lt_succ_of_le hN1) fun P h1P _ ↦ by
            have hP_eq : Finset.Ico 1 P = Finset.Icc 1 (P - 1) := by
              rw [← Finset.Ico_add_one_right_eq_Icc, show P - 1 + 1 = P by omega]
            rw [hP_eq]; exact hM ⟨P - 1, rfl⟩
    _ ≤ M * ((N : ℝ) ^ s.re + (‖s‖ / s.re) * (N : ℝ) ^ s.re) := by
        rw [hN_sub, Complex.norm_natCast_cpow_of_pos hN1]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hvar) hM0
    _ = M * (1 + ‖s‖ / s.re) * (N : ℝ) ^ s.re := by ring

/-- **Cahen's nonnegative maximum formula:**
$\max(0, \sigma_c(f)) = \max(0, \alpha(f))$. -/
theorem TauCeti.LSeries.max_zero_abscissaOfConv_eq_max_zero_cahenAbscissa (f : ℕ → ℂ) :
    max 0 (TauCeti.LSeries.abscissaOfConv f) = max 0 (LSeries.cahenAbscissa f) := by
  apply le_antisymm
  · exact max_le_max le_rfl (TauCeti.LSeries.abscissaOfConv_le_cahenAbscissa f)
  · refine max_le (le_max_left _ _) (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    obtain ⟨σ, hσ_gt, hσc⟩ := EReal.exists_between_coe_real hc
    have hσ_pos : 0 < σ := EReal.coe_pos.mp ((le_max_left 0 _).trans_lt hσ_gt)
    have hconv : TauCeti.LSeriesConverges f σ :=
      TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
        ((le_max_right 0 _).trans_lt (by simpa using hσ_gt))
    rw [LSeries.cahenAbscissa_def]
    exact (LSeries.limsup_cahenTerm_le_of_isBigO_rpow
      (hconv.sum_Icc_isBigO_rpow (by simpa using hσ_pos))).trans hσc.le

/-- **Cahen's formula for nonnegative abscissa.** Whenever $0 \le \sigma_c(f)$,
$\sigma_c(f) = \alpha(f)$. -/
theorem TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_nonneg {f : ℕ → ℂ}
    (hf : 0 ≤ TauCeti.LSeries.abscissaOfConv f) :
    TauCeti.LSeries.abscissaOfConv f = LSeries.cahenAbscissa f := by
  have hα : 0 ≤ LSeries.cahenAbscissa f :=
    hf.trans (TauCeti.LSeries.abscissaOfConv_le_cahenAbscissa f)
  have hmax := TauCeti.LSeries.max_zero_abscissaOfConv_eq_max_zero_cahenAbscissa f
  rwa [max_eq_right hf, max_eq_right hα] at hmax

/-- **Cahen's formula when $L(f, 0)$ does not converge ordinarily.** If $L(f, 0)$ fails to converge
ordinarily, then $\sigma_c(f) = \alpha(f)$. -/
theorem TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_not_converges_zero {f : ℕ → ℂ}
    (hf : ¬ TauCeti.LSeriesConverges f 0) :
    TauCeti.LSeries.abscissaOfConv f = LSeries.cahenAbscissa f := by
  refine TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_nonneg ?_
  by_contra! hlt
  exact hf (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := 0) (by simpa using hlt))

namespace TauCeti.LSeriesConverges

private lemma tendsto_sum_Icc_zero_orderedSum {f : ℕ → ℂ} (hf : TauCeti.LSeriesConverges f 0) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, f k) atTop (𝓝 (LSeries.orderedSum f 0)) := by
  have hcongr : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range (N + 1), LSeries.term f 0 k := fun N ↦ by
    rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)]
  simp_rw [hcongr]
  exact hf.tendsto_sum_term_orderedSum.comp (tendsto_add_atTop_nat 1)

/-- When $L(f, 0)$ converges ordinarily, the tail growth exponent $\beta(f)$ satisfies
$\beta(f) \le 0$. -/
theorem cahenTailAbscissa_nonpos {f : ℕ → ℂ} (hf : TauCeti.LSeriesConverges f 0) :
    LSeries.cahenTailAbscissa f ≤ 0 := by
  have hR_zero : Tendsto (fun N : ℕ ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := LSeries.orderedSum f 0)).sub hf.tendsto_sum_Icc_zero_orderedSum
  have hO : (fun N : ℕ ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero] using hR_zero.isBigO_one ℝ
  rw [LSeries.cahenTailAbscissa_def]
  exact_mod_cast LSeries.limsup_cahenTerm_le_of_isBigO_rpow hO

private lemma rpow_succ_sub_le_of_pos {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p ≤ p * max 1 ((2 : ℝ) ^ (p - 1)) * (k : ℝ) ^ (p - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun x hx ↦ (Real.continuousAt_rpow_const x p
      (Or.inl (hk_pos.trans_le hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) _ hk_lt hcont hderiv
  have hdiff : ((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p = p * c ^ (p - 1) := by
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    exact hslope.symm
  rw [hdiff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  have hc_pos : (0 : ℝ) < c := hk_pos.trans hc.1
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_le : c ≤ 2 * (k : ℝ) := by have hc2 := hc.2; push_cast at hc2; linarith
  rcases le_or_gt 0 (p - 1) with hexp | hexp
  · calc c ^ (p - 1) ≤ (2 * (k : ℝ)) ^ (p - 1) := Real.rpow_le_rpow hc_pos.le hc_le hexp
      _ = (2 : ℝ) ^ (p - 1) * (k : ℝ) ^ (p - 1) := Real.mul_rpow zero_le_two hk_pos.le
      _ ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (k : ℝ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hk_pos.le _)
  · calc c ^ (p - 1) ≤ (k : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le hexp.le
      _ = 1 * (k : ℝ) ^ (p - 1) := (one_mul _).symm
      _ ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (k : ℝ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg hk_pos.le _)

private lemma abscissaOfConv_le_cahenTailAbscissa {f : ℕ → ℂ}
    (hf : TauCeti.LSeriesConverges f 0) :
    TauCeti.LSeries.abscissaOfConv f ≤ LSeries.cahenTailAbscissa f := by
  have hσ_nonpos : TauCeti.LSeries.abscissaOfConv f ≤ 0 := by simpa using hf.abscissaOfConv_le
  set R : ℕ → ℂ := fun N ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases le_or_gt 0 c with hc0 | hc_neg
  · exact hσ_nonpos.trans hc0
  obtain ⟨r, hβr, hrc⟩ := EReal.exists_between_coe_real hc
  rw [LSeries.cahenTailAbscissa_def] at hβr
  have hR_O : R =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ r :=
    LSeries.isBigO_rpow_of_limsup_cahenTerm_lt hβr
  refine (TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦ ?_).trans
    hrc.le
  rcases le_or_gt 0 y with hy0 | hy_neg
  · rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · exact hf
    · exact hf.of_re_lt_re (by simpa using hy_pos)
  · have hry : r < y := by exact_mod_cast hy
    set u : ℕ → ℂ := fun k ↦ (k : ℂ) ^ (-(y : ℂ))
    have hterm_eq : ∀ k : ℕ, 1 ≤ k → LSeries.term f y k = (R (k - 1) - R k) * u k := fun k hk1 ↦ by
      have hk_sub : R (k - 1) - R k = f k := by
        simp only [R]
        have hsum_succ := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (f := f) (by omega)
        rw [show k - 1 + 1 = k by omega] at hsum_succ
        rw [hsum_succ]; ring
      rw [hk_sub, LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, ← Complex.cpow_neg]
    have hsum_diff : Summable (fun k : ℕ ↦ R k * (u (k + 1) - u k)) := by
      refine .of_norm ?_
      obtain ⟨C, hC_pos, hCR⟩ := hR_O.exists_pos
      set B : ℝ := max 1 ((2 : ℝ) ^ (-y - 1))
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hsum_p : Summable (fun k : ℕ ↦ C * (-y) * B * (k : ℝ) ^ (r - y - 1)) :=
        (Real.summable_nat_rpow.mpr (by linarith : r - y - 1 < -1)).mul_left _
      refine Summable.of_norm_bounded_eventually_nat hsum_p ?_
      filter_upwards [hCR.bound, eventually_ge_atTop 1] with k hkR hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [norm_norm, norm_mul]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le r)] at hkR
      have hu_norm : ‖u (k + 1) - u k‖ ≤ (-y) * B * (k : ℝ) ^ (-y - 1) := by
        have hcast : ∀ m : ℕ, u m = (((m : ℝ) ^ (-y) : ℝ) : ℂ) := fun m ↦ by
          simp [u, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg m)]
        have hmono : (k : ℝ) ^ (-y) ≤ ((k + 1 : ℕ) : ℝ) ^ (-y) :=
          Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ k) (by linarith)
        rw [hcast (k + 1), hcast k, ← ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hmono)]
        exact rpow_succ_sub_le_of_pos (neg_pos.mpr hy_neg) hk1
      calc ‖R k‖ * ‖u (k + 1) - u k‖
          ≤ (C * (k : ℝ) ^ r) * ((-y) * B * (k : ℝ) ^ (-y - 1)) :=
            mul_le_mul hkR hu_norm (norm_nonneg _) (by positivity)
        _ = C * (-y) * B * ((k : ℝ) ^ r * (k : ℝ) ^ (-y - 1)) := by ring
        _ = C * (-y) * B * (k : ℝ) ^ (r - y - 1) := by rw [← Real.rpow_add hk_pos]; ring_nf
    have hRN_zero : Tendsto (fun N : ℕ ↦ R N * u N) atTop (𝓝 0) := by
      obtain ⟨C, -, hCR⟩ := hR_O.exists_pos
      have hO_prod : (fun N : ℕ ↦ R N * u N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (r - y) := by
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [hCR.bound, eventually_ge_atTop 1] with N hNR hN1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN1, neg_re, ofReal_re,
          Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le (r - y))]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le r)] at hNR
        calc ‖R N‖ * (N : ℝ) ^ (-y) ≤ C * (N : ℝ) ^ r * (N : ℝ) ^ (-y) :=
              mul_le_mul_of_nonneg_right hNR (Real.rpow_nonneg hN_pos.le _)
          _ = C * (N : ℝ) ^ (r - y) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
      exact hO_prod.trans_tendsto
        (((tendsto_rpow_neg_atTop (by linarith : 0 < y - r)).comp
          tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp [neg_sub])
    have hsum_Ico : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 1 N, R k * (u (k + 1) - u k))
        atTop (𝓝 ((∑' k : ℕ, R k * (u (k + 1) - u k)) - R 0 * (u 1 - u 0))) := by
      refine (hsum_diff.hasSum.tendsto_sum_nat.sub_const (R 0 * (u 1 - u 0))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN1]; ring
    have hconv_succ : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), LSeries.term f y k)
        atTop (𝓝 (R 0 * u 1 - 0 +
          ((∑' k : ℕ, R k * (u (k + 1) - u k)) - R 0 * (u 1 - u 0)))) := by
      refine ((tendsto_const_nhds.sub hRN_zero).add hsum_Ico).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ,
        Finset.sum_congr rfl fun k hk ↦ hterm_eq k (Finset.mem_Icc.mp hk).1,
        LSeries.sum_Icc_sub_pred_mul R u hN1]
    exact TauCeti.LSeriesConverges_iff_tendsto.mpr ⟨_, (tendsto_add_atTop_iff_nat 1).mp hconv_succ⟩

private lemma cahenTailAbscissa_le_abscissaOfConv {f : ℕ → ℂ}
    (hf : TauCeti.LSeriesConverges f 0) :
    LSeries.cahenTailAbscissa f ≤ TauCeti.LSeries.abscissaOfConv f := by
  have hβ_nonpos : LSeries.cahenTailAbscissa f ≤ 0 := hf.cahenTailAbscissa_nonpos
  set R : ℕ → ℂ := fun N ↦ LSeries.orderedSum f 0 - ∑ k ∈ Finset.Icc 1 N, f k
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases le_or_gt 0 c with hc0 | hc_neg
  · exact hβ_nonpos.trans hc0
  obtain ⟨σ, hσσc, hσc⟩ := EReal.exists_between_coe_real hc
  have hσ_neg : σ < 0 := EReal.coe_lt_coe_iff.mp (hσc.trans hc_neg)
  have hconv_σ : TauCeti.LSeriesConverges f σ :=
    TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := σ) (by simpa using hσσc)
  set A : ℕ → ℂ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, LSeries.term f σ k
  have hA_lim : Tendsto A atTop (𝓝 (LSeries.orderedSum f σ)) := by
    simp only [A, LSeries.sum_Icc_one_term_eq_sum_range_succ]
    exact hconv_σ.tendsto_sum_term_orderedSum.comp (tendsto_add_atTop_nat 1)
  set E : ℕ → ℂ := fun k ↦ LSeries.orderedSum f σ - A k
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    simpa only [E, sub_self] using (tendsto_const_nhds (x := LSeries.orderedSum f σ)).sub hA_lim
  obtain ⟨M, hM⟩ := hE_zero.norm.bddAbove_range
  have hM_nonneg : 0 ≤ M := (norm_nonneg (E 0)).trans (hM ⟨0, rfl⟩)
  have hR_O : R =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ σ := by
    refine Asymptotics.IsBigO.of_bound (2 * M) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le σ)]
    have hlim_sub : Tendsto (fun K : ℕ ↦ ‖∑ k ∈ Finset.Icc (N + 1) K, f k‖) atTop (𝓝 ‖R N‖) := by
      refine (hf.tendsto_sum_Icc_zero_orderedSum.sub_const
        (∑ k ∈ Finset.Icc 1 N, f k)).norm.congr' ?_
      filter_upwards [eventually_ge_atTop (N + 1)] with K hK
      have hsplit := Finset.sum_Ico_consecutive f (by omega : 1 ≤ N + 1)
        (by omega : N + 1 ≤ K + 1)
      simp only [Finset.Ico_add_one_right_eq_Icc] at hsplit
      exact congrArg norm (by rw [← hsplit]; ring)
    have hlim_rhs : Tendsto (fun K : ℕ ↦ 2 * M * (N : ℝ) ^ σ + ‖E K‖ * (K : ℝ) ^ σ)
        atTop (𝓝 (2 * M * (N : ℝ) ^ σ)) := by
      have hEK_zero : Tendsto (fun K : ℕ ↦ ‖E K‖ * (K : ℝ) ^ σ) atTop (𝓝 0) := by
        simpa using hE_zero.norm.mul
          (((tendsto_rpow_neg_atTop (neg_pos.mpr hσ_neg)).comp
            tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp)
      simpa using tendsto_const_nhds.add hEK_zero
    refine le_of_tendsto_of_tendsto hlim_sub hlim_rhs ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with K hK
    set w : ℕ → ℂ := fun k ↦ (k : ℂ) ^ (σ : ℂ)
    have hfk_eq : ∀ k ∈ Finset.Icc (N + 1) K, f k = (E (k - 1) - E k) * w k := fun k hk ↦ by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hE_diff : E (k - 1) - E k = LSeries.term f σ k := by
        simp only [E, A]
        have hsum_succ := Finset.sum_Icc_succ_top (a := 1) (b := k - 1)
          (f := LSeries.term f σ) (by omega)
        rw [show k - 1 + 1 = k by omega] at hsum_succ
        rw [hsum_succ]; ring
      rw [hE_diff, LSeries.term_of_ne_zero (by omega),
        div_mul_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega))))]
    rw [Finset.sum_congr rfl hfk_eq, LSeries.sum_Icc_sub_pred_mul E w hK, Nat.add_sub_cancel]
    have hw_norm : ∀ k : ℕ, 1 ≤ k → ‖w k‖ = (k : ℝ) ^ σ := fun k hk ↦ by
      simp [w, Complex.norm_natCast_cpow_of_pos hk]
    have hw_diff : ∀ k ∈ Finset.Ico (N + 1) K,
        ‖w (k + 1) - w k‖ = (k : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
      have hcast : ∀ m : ℕ, w m = (((m : ℝ) ^ σ : ℝ) : ℂ) := fun m ↦ by
        simp [w, Complex.ofReal_cpow (Nat.cast_nonneg m)]
      have hanti : ((k + 1 : ℕ) : ℝ) ^ σ ≤ (k : ℝ) ^ σ :=
        Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Nat.le_succ k) hσ_neg.le
      rw [hcast (k + 1), hcast k, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hanti)]
    have hN1_le_N : ((N + 1 : ℕ) : ℝ) ^ σ ≤ (N : ℝ) ^ σ :=
      Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) hσ_neg.le
    calc
      ‖E N * w (N + 1) - E K * w K + ∑ k ∈ Finset.Ico (N + 1) K, E k * (w (k + 1) - w k)‖
        ≤ ‖E N * w (N + 1)‖ + ‖E K * w K‖ +
            ∑ k ∈ Finset.Ico (N + 1) K, ‖E k * (w (k + 1) - w k)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
      _ ≤ M * ((N + 1 : ℕ) : ℝ) ^ σ + ‖E K‖ * (K : ℝ) ^ σ +
            ∑ k ∈ Finset.Ico (N + 1) K, M * ((k : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ) := by
          refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun k hk ↦ ?_)
          · rw [norm_mul, hw_norm (N + 1) (by omega)]
            exact mul_le_mul_of_nonneg_right (hM ⟨N, rfl⟩) (by positivity)
          · rw [norm_mul, hw_norm K (by omega)]
          · rw [norm_mul, hw_diff k hk]
            have hk_pos : (0 : ℝ) < (k : ℝ) :=
              Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
            exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (sub_nonneg.mpr <|
              Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Nat.le_succ k) hσ_neg.le)
      _ = M * ((N + 1 : ℕ) : ℝ) ^ σ + ‖E K‖ * (K : ℝ) ^ σ +
            M * (((N + 1 : ℕ) : ℝ) ^ σ - (K : ℝ) ^ σ) := by
          rw [← Finset.mul_sum]
          congr 2
          simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun k : ℕ ↦ -(k : ℝ) ^ σ) hK
      _ ≤ 2 * M * (N : ℝ) ^ σ + ‖E K‖ * (K : ℝ) ^ σ := by
          have hK_rpow : 0 ≤ (K : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg K) σ
          nlinarith
  rw [LSeries.cahenTailAbscissa_def]
  exact (LSeries.limsup_cahenTerm_le_of_isBigO_rpow hR_O).trans hσc.le

/-- **Negative-abscissa tail formula.** When $L(f, 0)$ converges ordinarily,
$\sigma_c(f) = \limsup_{N \to \infty}
\frac{\log \lvert L_{\mathrm{ord}}(f, 0) - \sum_{k=1}^N f(k) \rvert}{\log N}$. -/
theorem abscissaOfConv_eq_cahenTailAbscissa {f : ℕ → ℂ} (hf : TauCeti.LSeriesConverges f 0) :
    TauCeti.LSeries.abscissaOfConv f = LSeries.cahenTailAbscissa f :=
  le_antisymm (abscissaOfConv_le_cahenTailAbscissa hf) (cahenTailAbscissa_le_abscissaOfConv hf)

end TauCeti.LSeriesConverges

/-! ### Separating alternating and alternating-harmonic witnesses -/

section AlternatingWitnesses

/-- At $s = 0$, the alternating sequence $f_0(n) = (-1)^{n+1}$ does not converge ordinarily,
because its partial sums alternate between $1$ and $0$. -/
theorem TauCeti.not_LSeriesConverges_neg_one_pow_add_one_zero :
    ¬ TauCeti.LSeriesConverges (fun n ↦ (-1 : ℂ) ^ (n + 1)) 0 := by
  intro h
  have hlim := h.tendsto_sum_Icc_zero_orderedSum
  have heven : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℂ) ^ (k + 1))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hm_even : Even (2 * m) := ⟨m, by ring⟩
    rw [Finset.sum_Icc_neg_one_pow_add_one, ite_eq_left_iff.mpr fun hnot ↦ absurd hm_even hnot]
  have hodd : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℂ) ^ (k + 1))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hm_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [Finset.sum_Icc_neg_one_pow_add_one, ite_eq_right_iff.mpr fun hm_even ↦
      absurd hm_even (Nat.not_even_iff_odd.mpr hm_odd)]
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h0 : LSeries.orderedSum (fun n ↦ (-1 : ℂ) ^ (n + 1)) 0 = 0 :=
    tendsto_nhds_unique (hlim.comp h2m) heven
  have h1 : LSeries.orderedSum (fun n ↦ (-1 : ℂ) ^ (n + 1)) 0 = 1 :=
    tendsto_nhds_unique (hlim.comp h2m1) hodd
  exact zero_ne_one (h0.symm.trans h1)

/-- Cahen's partial-sum growth exponent for $f_0(n) = (-1)^{n+1}$ is $\alpha(f_0) = 0$. -/
@[simp]
theorem LSeries.cahenAbscissa_neg_one_pow_add_one :
    LSeries.cahenAbscissa (fun n ↦ (-1 : ℂ) ^ (n + 1)) = 0 := by
  apply le_antisymm
  · have hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k + 1)) =O[atTop]
        fun N : ℕ ↦ (N : ℝ) ^ (0 : ℝ) :=
      Asymptotics.IsBigO.of_bound 1 (.of_forall fun N ↦ by
        simpa using TauCeti.LSeries.norm_sum_Icc_neg_one_pow_add_one_le (R := ℂ) N)
    rw [LSeries.cahenAbscissa_def]
    exact_mod_cast LSeries.limsup_cahenTerm_le_of_isBigO_rpow hO
  · rw [LSeries.cahenAbscissa_def]
    refine Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr fun M ↦ ?_)
    refine ⟨2 * M + 3, by omega, ?_⟩
    have hsum1 : ∑ k ∈ Finset.Icc 1 (2 * M + 3), (-1 : ℂ) ^ (k + 1) = 1 := by
      have hodd : Odd (2 * M + 3) := ⟨M + 1, by ring⟩
      rw [Finset.sum_Icc_neg_one_pow_add_one, ite_eq_right_iff.mpr fun heven ↦
        absurd heven (Nat.not_even_iff_odd.mpr hodd)]
    rw [LSeries.cahenTerm_of_ne_zero (by rw [hsum1]; exact one_ne_zero) (by omega), hsum1,
      norm_one, Real.log_one, zero_div, EReal.coe_zero]

/-- Exact abscissa of ordinary convergence for the alternating sequence:
$\sigma_c((-1)^{\bullet + 1}) = 0$, sharpening `TauCeti`'s $\le 0$ bound via Cahen's formula. -/
@[simp]
theorem TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (-1 : ℂ) ^ (n + 1)) = 0 := by
  rw [TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_not_converges_zero
    TauCeti.not_LSeriesConverges_neg_one_pow_add_one_zero,
    LSeries.cahenAbscissa_neg_one_pow_add_one]

/-- Exact abscissa of ordinary convergence for `fun n ↦ (-1 : ℂ) ^ n`: $\sigma_c = 0$. -/
@[simp]
theorem TauCeti.LSeries.abscissaOfConv_neg_one_pow :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (-1 : ℂ) ^ n) = 0 := by
  have heq : (fun n ↦ (-1 : ℂ) ^ (n + 1)) = -(fun n ↦ (-1 : ℂ) ^ n) := by
    ext n; simp [pow_succ]
  have hcongr : TauCeti.LSeries.abscissaOfConv (fun n ↦ (-1 : ℂ) ^ (n + 1)) =
      TauCeti.LSeries.abscissaOfConv (fun n ↦ (-1 : ℂ) ^ n) := by
    rw [heq]
    refine le_antisymm
      (TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦
        TauCeti.LSeriesConverges.neg_iff.mpr
          (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := y) (by simpa using hy)))
      (TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦
        TauCeti.LSeriesConverges.neg_iff.mp
          (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := y) (by simpa using hy)))
  exact hcongr.symm.trans TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one

/-- Exact abscissa of absolute convergence for $f_0(n) = (-1)^{n+1}$: $\sigma_a(f_0) = 1$. -/
@[simp]
theorem LSeries.abscissaOfAbsConv_neg_one_pow_add_one :
    LSeries.abscissaOfAbsConv (fun n ↦ (-1 : ℂ) ^ (n + 1)) = 1 := by
  have heq : (fun n ↦ (-1 : ℂ) ^ (n + 1)) = -(fun n ↦ (-1 : ℂ) ^ n) := by
    ext n; simp [pow_succ]
  have hcongr : LSeries.abscissaOfAbsConv (fun n ↦ (-1 : ℂ) ^ (n + 1)) =
      LSeries.abscissaOfAbsConv (fun n ↦ (-1 : ℂ) ^ n) := by
    rw [heq]
    exact congrArg sInf (congrArg _ (Set.ext fun x ↦ LSeriesSummable.neg_iff))
  exact hcongr.trans TauCeti.LSeries.abscissaOfAbsConv_neg_one_pow

private lemma neg_one_pow_add_one_div_eq_twist :
    (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) =
      fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-1 : ℂ) := by
  ext n
  rw [Complex.cpow_neg_one, div_eq_mul_inv]

/-- Exact abscissa of ordinary convergence for the alternating harmonic sequence
$f_1(n) = (-1)^{n+1} / n$: $\sigma_c(f_1) = -1$. -/
@[simp]
theorem TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one_div :
    TauCeti.LSeries.abscissaOfConv (fun n ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) = -1 := by
  rw [neg_one_pow_add_one_div_eq_twist,
    TauCeti.LSeries.abscissaOfConv_mul_natCast_cpow_neg,
    TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one]
  norm_num

/-- Exact abscissa of absolute convergence for the alternating harmonic sequence
$f_1(n) = (-1)^{n+1} / n$: $\sigma_a(f_1) = 0$. -/
@[simp]
theorem LSeries.abscissaOfAbsConv_neg_one_pow_add_one_div :
    LSeries.abscissaOfAbsConv (fun n ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) = 0 := by
  rw [neg_one_pow_add_one_div_eq_twist,
    TauCeti.LSeries.abscissaOfAbsConv_mul_natCast_cpow_neg,
    LSeries.abscissaOfAbsConv_neg_one_pow_add_one, Complex.one_re, EReal.coe_one]
  exact EReal.sub_self (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)

/-- The alternating harmonic sequence $f_1(n) = (-1)^{n+1} / n$ converges ordinarily at $s = 0$. -/
theorem TauCeti.LSeriesConverges_neg_one_pow_add_one_div_zero :
    TauCeti.LSeriesConverges (fun n ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) 0 :=
  TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
    (by rw [TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one_div]; norm_num)

/-- At $s = 1$, the ordered Dirichlet sum of $f_0(n) = (-1)^{n+1}$ equals $\log 2$. -/
theorem LSeries.orderedSum_neg_one_pow_add_one_one :
    LSeries.orderedSum (fun n ↦ (-1 : ℂ) ^ (n + 1)) 1 = Real.log 2 := by
  set f₀ : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1)
  have hconv1 : TauCeti.LSeriesConverges f₀ 1 :=
    TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
      (by rw [TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one]; norm_num)
  have habel := hconv1.tendsto_orderedSum_add_ofReal_nhdsGT
  have hent_cont : Continuous (LSeries.entireExtension f₀) :=
    LSeries.hasEntireExtension_neg_one_pow_add_one.differentiable_entireExtension.continuous
  have hcont_add : Continuous (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ)) := by fun_prop
  have hent_lim : Tendsto (fun t : ℝ ↦ LSeries.entireExtension f₀ (1 + t)) (𝓝[>] 0)
      (𝓝 (Real.log 2)) := by
    have h0 : Tendsto (fun t : ℝ ↦ LSeries.entireExtension f₀ (1 + t)) (𝓝 0)
        (𝓝 (LSeries.entireExtension f₀ (1 + (0 : ℝ)))) :=
      (hent_cont.comp hcont_add).tendsto 0
    simpa [f₀, LSeries.entireExtension_neg_one_pow_add_one_one] using
      h0.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (habel.congr' ?_) hent_lim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have habs_lt : LSeries.abscissaOfAbsConv f₀ < ((1 : ℂ) + (t : ℂ)).re := by
    rw [LSeries.abscissaOfAbsConv_neg_one_pow_add_one]
    exact EReal.coe_lt_coe_iff.mpr (by simp [ht])
  rw [(LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_lt).orderedSum_eq_LSeries,
    ← LSeries.hasEntireExtension_neg_one_pow_add_one.entireExtension_eq_LSeries habs_lt]

/-- At $s = 0$, the ordered Dirichlet sum of the alternating harmonic sequence
$f_1(n) = (-1)^{n+1} / n$ equals $\log 2$. -/
@[simp]
theorem LSeries.orderedSum_neg_one_pow_add_one_div_zero :
    LSeries.orderedSum (fun n ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) 0 = Real.log 2 := by
  rw [neg_one_pow_add_one_div_eq_twist,
    LSeries.orderedSum_mul_natCast_cpow_neg, zero_add,
    LSeries.orderedSum_neg_one_pow_add_one_one]

/-- The tail growth exponent of the alternating harmonic sequence $f_1(n) = (-1)^{n+1} / n$ is
$\beta(f_1) = -1$. -/
@[simp]
theorem LSeries.cahenTailAbscissa_neg_one_pow_add_one_div :
    LSeries.cahenTailAbscissa (fun n ↦ (-1 : ℂ) ^ (n + 1) / (n : ℂ)) = -1 := by
  rw [← TauCeti.LSeriesConverges_neg_one_pow_add_one_div_zero.abscissaOfConv_eq_cahenTailAbscissa,
    TauCeti.LSeries.abscissaOfConv_neg_one_pow_add_one_div]

/-- Explicit logarithmic tail-remainder growth formula for the alternating harmonic series:
$\limsup_{N \to \infty} \frac{\log \lvert \log 2 - \sum_{k=1}^N (-1)^{k+1} / k \rvert}{\log N}
= -1$. -/
theorem LSeries.limsup_cahenTerm_log_two_sub_sum_neg_one_pow_add_one_div :
    Filter.limsup
      (LSeries.cahenTerm
        (fun N ↦ (Real.log 2 : ℂ) - ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k + 1) / (k : ℂ)))
      atTop = -1 := by
  simpa only [LSeries.cahenTailAbscissa_def,
    LSeries.orderedSum_neg_one_pow_add_one_div_zero] using
    LSeries.cahenTailAbscissa_neg_one_pow_add_one_div

end AlternatingWitnesses
