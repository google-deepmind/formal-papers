module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import TauCeti.NumberTheory.LSeries.Continuation
public import TauCeti.NumberTheory.LSeries.Convergence

import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Normed.Group.Tannery
import PaperLib.NumberTheory.LSeries.Dilate
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Conditional Convergence, Stolz Sectors, Abel Limits, and Mertens Convolution

This module develops the analytic and algebraic theory of ordinarily (conditionally) convergent
Dirichlet series on top of `TauCeti.LSeriesConverges` and `TauCeti.LSeries.abscissaOfConv`:
* the ordered Dirichlet sum `LSeries.orderedSum`, agreeing with `LSeries` under unconditional
  summability, together with off-zero congruence, linearity, index-power twisting, closed Stolz
  sectors `LSeries.stolzSector`, and concrete non-vacuity and non-tautology witnesses;
* the telescoping total-variation bound for Dirichlet multipliers $n^{-z}$ across integer intervals;
* uniform Cauchy convergence of Dirichlet partial sums on closed Stolz sectors, continuity and
  Abel angular and radial limit theorems, holomorphy and analytic continuation on the conditional
  right half-plane $\{\sigma_c(f) < \mathrm{Re}(s)\}$, invariance of $\sigma_c$ under logarithmic
  multiplication, and termwise higher derivatives of `LSeries.orderedSum`;
* Mertens's theorem for Dirichlet convolution of an unconditionally summable series with an
  ordinarily convergent series.

## Main declarations

- `LSeries.orderedSum`, `LSeries.stolzSector`, `LSeries.mem_stolzSector_iff`,
  `TauCeti.LSeriesConverges.tendsto_sum_term_orderedSum`,
  `LSeriesSummable.orderedSum_eq_LSeries`, `LSeries.sum_Icc_one_term_eq_sum_range_succ`
- `LSeries.norm_succ_cpow_sub_cpow_le`, `LSeries.norm_cpow_neg_sub_succ_le`,
  `LSeries.sum_Ico_norm_cpow_neg_sub_succ_le_sub`, `LSeries.sum_Ico_norm_cpow_neg_sub_succ_le`,
  `LSeries.sum_Icc_sub_pred_mul`, `LSeries.norm_sum_Ico_mul_le_of_partial_bound`
- `TauCeti.LSeriesConverges.tendstoUniformlyOn_stolzSector`,
  `TauCeti.LSeriesConverges.of_mem_stolzSector`,
  `TauCeti.LSeriesConverges.continuousOn_orderedSum_stolzSector`,
  `TauCeti.LSeriesConverges.tendsto_orderedSum_nhdsWithin_stolzSector`,
  `TauCeti.LSeriesConverges.tendsto_orderedSum_add_ofReal_nhdsGT`,
  `TauCeti.LSeriesConverges.tendsto_orderedSum_add_ofReal_nhdsGE`
- `LSeries.differentiableOn_orderedSum`, `LSeries.analyticOnNhd_orderedSum`,
  `LSeries.isContinuationOn_orderedSum`, `TauCeti.LSeries.abscissaOfConv_logMul`,
  `TauCeti.LSeries.abscissaOfConv_logPowMul`, `LSeries.deriv_orderedSum`,
  `LSeries.iteratedDeriv_orderedSum`
- `LSeries.tendsto_sum_term_convolution_of_summable_of_converges`,
  `TauCeti.LSeriesConverges.convolution_of_LSeriesSummable`,
  `LSeries.orderedSum_convolution_of_summable_of_converges`,
  `TauCeti.LSeries.abscissaOfConv_convolution_le_max_abscissaOfAbsConv_left`,
  `TauCeti.LSeries.abscissaOfConv_convolution_le_max_abscissaOfAbsConv_right`

## References

* Marco Aymone, Winston Heap, Jing Zhao, *Sign changes of the partial sums of a random
  multiplicative function*, arXiv:2103.05413 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace LSeries

/-! ### Ordered Dirichlet sum, linearity, closed Stolz sectors, and witnesses -/

/-- The ordered Dirichlet sum $L_{\mathrm{ord}}(f, s)$ of $f : \mathbb{N} \to \mathbb{C}$ at
$s \in \mathbb{C}$: the conditional sum $\sum_{n = 0}^{\infty} t_f(s, n)$ (limit of the
natural-order partial sums $\sum_{n < N} t_f(s, n)$ when $L(f, s)$ converges ordinarily, and $0$
otherwise). -/
noncomputable def orderedSum (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑'[SummationFilter.conditional ℕ] n, LSeries.term f s n

/-- Definitional unfolding of `LSeries.orderedSum`. -/
theorem orderedSum_def (f : ℕ → ℂ) (s : ℂ) :
    orderedSum f s = ∑'[SummationFilter.conditional ℕ] n, LSeries.term f s n := by
  rfl

/-- When $L(f, s)$ converges ordinarily, its partial sums tend to `LSeries.orderedSum f s`. -/
theorem _root_.TauCeti.LSeriesConverges.tendsto_sum_term_orderedSum {f : ℕ → ℂ} {s : ℂ}
    (h : TauCeti.LSeriesConverges f s) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, LSeries.term f s n) atTop
      (𝓝 (LSeries.orderedSum f s)) :=
  TauCeti.hasSum_conditional_nat_iff.mp (TauCeti.LSeriesConverges_iff_summable.mp h).hasSum

/-- If the ordered partial sums of $L(f, s)$ tend to $L$, then `LSeries.orderedSum f s = L`. -/
theorem orderedSum_eq_of_tendsto {f : ℕ → ℂ} {s L : ℂ}
    (h : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, LSeries.term f s n) atTop (𝓝 L)) :
    LSeries.orderedSum f s = L :=
  (TauCeti.hasSum_conditional_nat_iff.mpr h).tsum_eq

/-- Outside the domain of ordinary convergence, `LSeries.orderedSum` takes value $0$. -/
theorem orderedSum_of_not_converges {f : ℕ → ℂ} {s : ℂ}
    (h : ¬ TauCeti.LSeriesConverges f s) :
    LSeries.orderedSum f s = 0 :=
  tsum_eq_zero_of_not_summable (mt TauCeti.LSeriesConverges_iff_summable.mpr h)

/-- Wherever $L(f, s)$ is unconditionally summable, `LSeries.orderedSum f s` agrees with
`LSeries f s`. -/
theorem _root_.LSeriesSummable.orderedSum_eq_LSeries {f : ℕ → ℂ} {s : ℂ}
    (h : LSeriesSummable f s) :
    LSeries.orderedSum f s = LSeries f s :=
  orderedSum_eq_of_tendsto h.LSeriesHasSum.tendsto_sum_nat

/-- `LSeries.orderedSum` depends only on the coefficients away from index $0$. -/
theorem orderedSum_congr {f g : ℕ → ℂ} (h : ∀ {n}, n ≠ 0 → f n = g n) (s : ℂ) :
    LSeries.orderedSum f s = LSeries.orderedSum g s := by
  by_cases hf : TauCeti.LSeriesConverges f s
  · refine (orderedSum_eq_of_tendsto ?_).symm
    simpa only [LSeries.term_congr h s] using hf.tendsto_sum_term_orderedSum
  · have hg : ¬ TauCeti.LSeriesConverges g s :=
      fun hg ↦ hf ((TauCeti.LSeriesConverges_congr s h).mpr hg)
    rw [orderedSum_of_not_converges hf, orderedSum_of_not_converges hg]

/-- The zero coefficient sequence converges ordinarily everywhere. -/
@[simp]
theorem _root_.TauCeti.LSeriesConverges_zero (s : ℂ) : TauCeti.LSeriesConverges 0 s :=
  LSeriesSummable_zero.LSeriesConverges

/-- The unit impulse `LSeries.delta` converges ordinarily everywhere. -/
theorem _root_.TauCeti.LSeriesConverges_delta (s : ℂ) : TauCeti.LSeriesConverges delta s := by
  refine LSeriesSummable.LSeriesConverges (summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_)
  rw [Finset.mem_singleton] at hn
  simp [LSeries.term_delta, hn]

/-- Ordinary convergence is closed under addition of coefficient sequences. -/
theorem _root_.TauCeti.LSeriesConverges.add {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : TauCeti.LSeriesConverges g s) :
    TauCeti.LSeriesConverges (f + g) s :=
  TauCeti.LSeriesConverges_iff_tendsto.mpr ⟨orderedSum f s + orderedSum g s, by
    simpa only [LSeries.term_add_apply, Finset.sum_add_distrib] using
      hf.tendsto_sum_term_orderedSum.add hg.tendsto_sum_term_orderedSum⟩

/-- Ordinary convergence is preserved under negation of coefficient sequences. -/
theorem _root_.TauCeti.LSeriesConverges.neg {f : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) :
    TauCeti.LSeriesConverges (-f) s :=
  TauCeti.LSeriesConverges_iff_tendsto.mpr ⟨-orderedSum f s, by
    simpa only [LSeries.term_neg_apply, Finset.sum_neg_distrib] using
      hf.tendsto_sum_term_orderedSum.neg⟩

/-- Negating the coefficient sequence preserves ordinary convergence. -/
@[simp]
theorem _root_.TauCeti.LSeriesConverges.neg_iff {f : ℕ → ℂ} {s : ℂ} :
    TauCeti.LSeriesConverges (-f) s ↔ TauCeti.LSeriesConverges f s :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, TauCeti.LSeriesConverges.neg⟩

/-- Ordinary convergence is closed under subtraction of coefficient sequences. -/
theorem _root_.TauCeti.LSeriesConverges.sub {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : TauCeti.LSeriesConverges g s) :
    TauCeti.LSeriesConverges (f - g) s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Ordinary convergence is preserved under scalar multiplication of coefficients. -/
theorem _root_.TauCeti.LSeriesConverges.smul {f : ℕ → ℂ} (c : ℂ) {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) :
    TauCeti.LSeriesConverges (c • f) s :=
  TauCeti.LSeriesConverges_iff_tendsto.mpr ⟨c * orderedSum f s, by
    simpa only [LSeries.term_smul_apply, ← Finset.mul_sum] using
      hf.tendsto_sum_term_orderedSum.const_mul c⟩

/-- Scaling coefficients by a nonzero complex constant preserves ordinary convergence. -/
theorem _root_.TauCeti.LSeriesConverges.smul_iff {f : ℕ → ℂ} {c s : ℂ} (hc : c ≠ 0) :
    TauCeti.LSeriesConverges (c • f) s ↔ TauCeti.LSeriesConverges f s :=
  ⟨fun h ↦ by simpa [hc] using h.smul c⁻¹, TauCeti.LSeriesConverges.smul c⟩

/-- The ordered Dirichlet sum of the zero sequence vanishes identically. -/
@[simp]
theorem orderedSum_zero (s : ℂ) : orderedSum 0 s = 0 := by
  rw [LSeriesSummable_zero.orderedSum_eq_LSeries, LSeries_zero, Pi.zero_apply]

/-- The ordered Dirichlet sum of `LSeries.delta` is identically $1$. -/
@[simp]
theorem orderedSum_delta (s : ℂ) : orderedSum delta s = 1 := by
  have hsum : LSeriesSummable delta s :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [LSeries.term_delta, hn]
  rw [hsum.orderedSum_eq_LSeries, LSeries_delta, Pi.one_apply]

/-- Additivity of `LSeries.orderedSum` on ordinarily convergent series. -/
theorem orderedSum_add {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : TauCeti.LSeriesConverges g s) :
    orderedSum (f + g) s = orderedSum f s + orderedSum g s :=
  orderedSum_eq_of_tendsto <| by
    simpa only [LSeries.term_add_apply, Finset.sum_add_distrib] using
      hf.tendsto_sum_term_orderedSum.add hg.tendsto_sum_term_orderedSum

/-- `LSeries.orderedSum` commutes with negation unconditionally. -/
@[simp]
theorem orderedSum_neg (f : ℕ → ℂ) (s : ℂ) : orderedSum (-f) s = -orderedSum f s := by
  by_cases hf : TauCeti.LSeriesConverges f s
  · refine orderedSum_eq_of_tendsto ?_
    simpa only [LSeries.term_neg_apply, Finset.sum_neg_distrib] using
      hf.tendsto_sum_term_orderedSum.neg
  · rw [orderedSum_of_not_converges (mt TauCeti.LSeriesConverges.neg_iff.mp hf),
      orderedSum_of_not_converges hf, neg_zero]

/-- Subtractivity of `LSeries.orderedSum` on ordinarily convergent series. -/
theorem orderedSum_sub {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : TauCeti.LSeriesConverges g s) :
    orderedSum (f - g) s = orderedSum f s - orderedSum g s := by
  rw [sub_eq_add_neg, orderedSum_add hf hg.neg, orderedSum_neg, sub_eq_add_neg]

/-- `LSeries.orderedSum` is homogeneous under complex scalar multiplication. -/
@[simp]
theorem orderedSum_smul (c : ℂ) (f : ℕ → ℂ) (s : ℂ) :
    orderedSum (c • f) s = c * orderedSum f s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : TauCeti.LSeriesConverges f s
    · refine orderedSum_eq_of_tendsto ?_
      simpa only [LSeries.term_smul_apply, ← Finset.mul_sum] using
        hf.tendsto_sum_term_orderedSum.const_mul c
    · rw [orderedSum_of_not_converges (mt (TauCeti.LSeriesConverges.smul_iff hc).mp hf),
        orderedSum_of_not_converges hf, mul_zero]

/-- Twisting coefficients by $n^{-z}$ translates `LSeries.orderedSum` from $s$ to $s + z$. -/
theorem orderedSum_mul_natCast_cpow_neg (f : ℕ → ℂ) (z s : ℂ) :
    orderedSum (fun n ↦ f n * (n : ℂ) ^ (-z)) s = orderedSum f (s + z) := by
  by_cases hf : TauCeti.LSeriesConverges f (s + z)
  · refine orderedSum_eq_of_tendsto ?_
    simpa only [TauCeti.LSeries.term_mul_natCast_cpow_neg] using hf.tendsto_sum_term_orderedSum
  · rw [orderedSum_of_not_converges (by simpa using hf), orderedSum_of_not_converges hf]

/-- The closed Stolz sector $\mathcal{S}(s_0, K)$ anchored at $s_0 \in \mathbb{C}$ with aperture
$K \in \mathbb{R}$:
$\{s \in \mathbb{C} : \mathrm{Re}(s_0) \le \mathrm{Re}(s) \text{ and }
\lvert s - s_0 \rvert \le K\,\mathrm{Re}(s - s_0)\}$. -/
def stolzSector (s₀ : ℂ) (K : ℝ) : Set ℂ :=
  {s : ℂ | s₀.re ≤ s.re ∧ ‖s - s₀‖ ≤ K * (s - s₀).re}

/-- Definitional unfolding of `LSeries.stolzSector`. -/
theorem stolzSector_def (s₀ : ℂ) (K : ℝ) :
    stolzSector s₀ K = {s : ℂ | s₀.re ≤ s.re ∧ ‖s - s₀‖ ≤ K * (s - s₀).re} := by
  rfl

/-- Membership criterion for `LSeries.stolzSector`. -/
@[simp, grind =]
theorem mem_stolzSector_iff {s s₀ : ℂ} {K : ℝ} :
    s ∈ stolzSector s₀ K ↔ s₀.re ≤ s.re ∧ ‖s - s₀‖ ≤ K * (s - s₀).re := by
  rfl

/-- Every Stolz sector contains its anchor point $s_0$. -/
theorem self_mem_stolzSector (s₀ : ℂ) (K : ℝ) : s₀ ∈ stolzSector s₀ K := by simp

/-- Increasing the aperture $K$ enlarges the closed Stolz sector. -/
theorem stolzSector_mono {s₀ : ℂ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    stolzSector s₀ K₁ ⊆ stolzSector s₀ K₂ := fun _ hs ↦
  ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_right hK (by simpa using sub_nonneg.mpr hs.1))⟩

/-- Horizontal rays $(t : \mathbb{C}) + s_0$ ($t \ge 0$) lie in $\mathcal{S}(s_0, K)$ whenever
$1 \le K$. -/
theorem ofReal_add_mem_stolzSector {s₀ : ℂ} {K t : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K) :
    (t : ℂ) + s₀ ∈ stolzSector s₀ K := by
  rw [mem_stolzSector_iff, add_sub_cancel_right]
  refine ⟨by simpa using ht, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg ht, ofReal_re]
  nlinarith

/-- Horizontal rays $s_0 + (t : \mathbb{C})$ ($t \ge 0$) lie in $\mathcal{S}(s_0, K)$ whenever
$1 \le K$. -/
theorem add_ofReal_mem_stolzSector {s₀ : ℂ} {K t : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K) :
    s₀ + (t : ℂ) ∈ stolzSector s₀ K := by
  simpa only [add_comm] using ofReal_add_mem_stolzSector ht hK

/-- Concrete interior witness: $1 + i \in \mathcal{S}(0, 2)$. -/
theorem one_add_I_mem_stolzSector : 1 + Complex.I ∈ stolzSector 0 2 := by
  rw [mem_stolzSector_iff]
  refine ⟨by simp, ?_⟩
  have hnorm : ‖(1 : ℂ) + Complex.I‖ ≤ 2 :=
    (norm_add_le 1 Complex.I).trans_eq (by norm_num)
  simpa using hnorm

/-- Concrete exterior witness: $1 + 3i \notin \mathcal{S}(0, 2)$. -/
theorem one_add_three_mul_I_notMem_stolzSector : 1 + 3 * Complex.I ∉ stolzSector 0 2 := by
  rw [mem_stolzSector_iff]
  rintro ⟨-, hle⟩
  have him : (3 : ℝ) ≤ ‖(1 : ℂ) + 3 * Complex.I - 0‖ := by
    calc (3 : ℝ) = |(1 + 3 * Complex.I - 0 : ℂ).im| := by norm_num
      _ ≤ ‖(1 : ℂ) + 3 * Complex.I - 0‖ := Complex.abs_im_le_norm _
  have hre : (2 : ℝ) * (1 + 3 * Complex.I - 0 : ℂ).re = 2 := by simp
  linarith

/-- Positive witness for `TauCeti.LSeriesConverges`: the alternating Dirichlet series
$\sum (-1)^n n^{-s}$ converges ordinarily at $s = 1$. -/
theorem _root_.TauCeti.LSeriesConverges_neg_one_pow_one :
    TauCeti.LSeriesConverges (fun n ↦ (-1 : ℂ) ^ n) 1 :=
  TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
    (TauCeti.LSeries.abscissaOfConv_neg_one_pow_le_zero.trans_lt (by norm_num))

open scoped ComplexOrder in
/-- Negative witness for `TauCeti.LSeriesConverges`: the harmonic series $\zeta(1)$ does not
converge ordinarily at $s = 1$. -/
theorem _root_.TauCeti.not_LSeriesConverges_one_one : ¬ TauCeti.LSeriesConverges 1 1 := by
  intro h
  have hconv : TauCeti.LSeriesConverges 1 ((1 : ℝ) : ℂ) := by simpa using h
  have hsum : LSeriesSummable 1 ((1 : ℝ) : ℂ) :=
    (TauCeti.LSeriesConverges_iff_LSeriesSummable_of_nonneg (f := 1)
      (fun _ _ ↦ zero_le_one) 1).mp hconv
  have hlt : 1 < ((1 : ℝ) : ℂ).re := LSeriesSummable_one_iff.mp hsum
  norm_num at hlt

/-! ### Telescoping Dirichlet-multiplier variation bound -/

/-- Unified fundamental-theorem-of-calculus increment bound for $t^w$ across $[n, n + 1]$ when
$w \in \mathbb{C}$ has nonzero real part and $n \ge 1$. -/
theorem norm_succ_cpow_sub_cpow_le {w : ℂ} (hw : w.re ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) ^ w - (n : ℂ) ^ w‖ ≤
      (‖w‖ / w.re) * (((n + 1 : ℕ) : ℝ) ^ w.re - (n : ℝ) ^ w.re) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hmem_pos : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), (0 : ℝ) < t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht; exact hn_pos.trans_le ht.1
  have hderiv_c : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const (hmem_pos t ht).ne' hw0
  have hcont_c : ContinuousOn (fun t : ℝ ↦ w * (t : ℂ) ^ (w - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
    (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (w - 1)
      (Or.inr (hmem_pos t ht).ne'))).continuousWithinAt
  have hint_c : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), w * (t : ℂ) ^ (w - 1) =
      ((n + 1 : ℕ) : ℂ) ^ w - (n : ℂ) ^ w := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_c hcont_c.intervalIntegrable
  have hderiv_r : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ (‖w‖ / w.re) * x ^ w.re) (‖w‖ * t ^ (w.re - 1)) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (p := w.re) (Or.inl (hmem_pos t ht).ne')).const_mul
      (‖w‖ / w.re)).congr_deriv (by field_simp [hw])
  have hcont_r : ContinuousOn (fun t : ℝ ↦ ‖w‖ * t ^ (w.re - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht ↦
    (continuousAt_const.mul (Real.continuousAt_rpow_const t (w.re - 1)
      (Or.inl (hmem_pos t ht).ne'))).continuousWithinAt
  have hint_r : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖w‖ * t ^ (w.re - 1) =
      (‖w‖ / w.re) * (((n + 1 : ℕ) : ℝ) ^ w.re - (n : ℝ) ^ w.re) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hcont_r.intervalIntegrable]; ring
  rw [← hint_c, ← hint_r]
  refine intervalIntegral.norm_integral_le_of_norm_le (by exact_mod_cast Nat.le_succ n) ?_
    hcont_r.intervalIntegrable
  filter_upwards with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hn_pos.trans ht.1)]
  simp

/-- Single-step Dirichlet-multiplier variation bound: for $\mathrm{Re}(z) > 0$ and $n \ge 1$,
$\lvert n^{-z} - (n + 1)^{-z} \rvert \le \frac{\lvert z \rvert}{\mathrm{Re}(z)}
(n^{-\mathrm{Re}(z)} - (n + 1)^{-\mathrm{Re}(z)})$. -/
theorem norm_cpow_neg_sub_succ_le {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖ ≤
      (‖z‖ / z.re) * ((n : ℝ) ^ (-z.re) - ((n + 1 : ℕ) : ℝ) ^ (-z.re)) := by
  rw [norm_sub_rev]
  have h := norm_succ_cpow_sub_cpow_le (w := -z) (by simp [hz.ne']) hn
  rw [neg_re, norm_neg] at h
  exact h.trans_eq (by ring)

/-- Telescoping Dirichlet-multiplier variation bound over $M \le n < N$ ($1 \le M \le N$) when
$\mathrm{Re}(z) > 0$:
$\sum_{n = M}^{N - 1} \lvert n^{-z} - (n + 1)^{-z} \rvert \le
\frac{\lvert z \rvert}{\mathrm{Re}(z)} (M^{-\mathrm{Re}(z)} - N^{-\mathrm{Re}(z)})$. -/
theorem sum_Ico_norm_cpow_neg_sub_succ_le_sub {z : ℂ} (hz : 0 < z.re) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖ ≤
      (‖z‖ / z.re) * ((M : ℝ) ^ (-z.re) - (N : ℝ) ^ (-z.re)) := by
  calc
    ∑ n ∈ Finset.Ico M N, ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖
      ≤ ∑ n ∈ Finset.Ico M N,
          (‖z‖ / z.re) * ((n : ℝ) ^ (-z.re) - ((n + 1 : ℕ) : ℝ) ^ (-z.re)) :=
        Finset.sum_le_sum fun n hn ↦
          norm_cpow_neg_sub_succ_le hz (hM.trans (Finset.mem_Ico.mp hn).1)
    _ = (‖z‖ / z.re) * ((M : ℝ) ^ (-z.re) - (N : ℝ) ^ (-z.re)) := by
        rw [← Finset.mul_sum]
        congr 1
        simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun n : ℕ ↦ -(n : ℝ) ^ (-z.re)) hMN

/-- Telescoping Dirichlet-multiplier variation bound dropping the nonpositive $-N^{-\mathrm{Re}(z)}$
term for $\mathrm{Re}(z) > 0$ and $1 \le M \le N$. -/
theorem sum_Ico_norm_cpow_neg_sub_succ_le {z : ℂ} (hz : 0 < z.re) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖ ≤
      (‖z‖ / z.re) * (M : ℝ) ^ (-z.re) :=
  (sum_Ico_norm_cpow_neg_sub_succ_le_sub hz hM hMN).trans <|
    mul_le_mul_of_nonneg_left
      (by linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-z.re)])
      (div_nonneg (norm_nonneg z) hz.le)

/-- Because `LSeries.term f s 0 = 0`, summing `LSeries.term f s` over `Finset.Icc 1 N` agrees with
summing over `Finset.range (N + 1)`. -/
theorem sum_Icc_one_term_eq_sum_range_succ (f : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, LSeries.term f s k =
      ∑ k ∈ Finset.range (N + 1), LSeries.term f s k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N.succ_pos, LSeries.term_zero, zero_add,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

/-- Discrete summation-by-parts identity on `Finset.Icc m n` ($m \le n$) for backward differences
$R(k - 1) - R(k)$ against weights $u(k)$. -/
theorem sum_Icc_sub_pred_mul {α : Type*} [CommRing α] (R u : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, (R (k - 1) - R k) * u k =
      R (m - 1) * u m - R n * u n + ∑ k ∈ Finset.Ico m n, R k * (u (k + 1) - u k) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [sub_mul]
  | succ k hmk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hmk), ih, Finset.sum_Ico_succ_top hmk,
      Nat.add_sub_cancel]
    ring

private lemma sum_Ico_mul_by_parts {α : Type*} [CommRing α] (a u : ℕ → α) {M N : ℕ}
    (hMN : M < N) :
    ∑ k ∈ Finset.Ico M N, a k * u k =
      (∑ j ∈ Finset.Ico M N, a j) * u (N - 1) +
        ∑ k ∈ Finset.Ico M (N - 1), (∑ j ∈ Finset.Ico M (k + 1), a j) * (u k - u (k + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hMN
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : M ≤ M + d + 1 := by omega
    rw [show M + (d + 1) + 1 = (M + d + 1) + 1 by omega, Finset.sum_Ico_succ_top hle,
      ih (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.sum_Ico_succ_top (f := a) hle,
      Finset.sum_Ico_succ_top (f := fun k ↦ (∑ j ∈ Finset.Ico M (k + 1), a j) * (u k - u (k + 1)))
        (by omega : M ≤ M + d)]
    ring

/-- Quantitative Abel summation-by-parts norm bound on `Finset.Ico M N` ($M < N$). -/
theorem norm_sum_Ico_mul_le_of_partial_bound (a u : ℕ → ℂ) {M N : ℕ} {B : ℝ}
    (hMN : M < N)
    (hR : ∀ P, M ≤ P → P ≤ N → ‖∑ j ∈ Finset.Ico M P, a j‖ ≤ B) :
    ‖∑ k ∈ Finset.Ico M N, a k * u k‖ ≤
      B * (‖u (N - 1)‖ + ∑ k ∈ Finset.Ico M (N - 1), ‖u k - u (k + 1)‖) := by
  rw [sum_Ico_mul_by_parts a u hMN]
  calc
    ‖(∑ j ∈ Finset.Ico M N, a j) * u (N - 1) +
        ∑ k ∈ Finset.Ico M (N - 1), (∑ j ∈ Finset.Ico M (k + 1), a j) * (u k - u (k + 1))‖
      ≤ ‖(∑ j ∈ Finset.Ico M N, a j) * u (N - 1)‖ +
          ‖∑ k ∈ Finset.Ico M (N - 1),
            (∑ j ∈ Finset.Ico M (k + 1), a j) * (u k - u (k + 1))‖ := norm_add_le _ _
    _ ≤ ‖∑ j ∈ Finset.Ico M N, a j‖ * ‖u (N - 1)‖ +
          ∑ k ∈ Finset.Ico M (N - 1), ‖∑ j ∈ Finset.Ico M (k + 1), a j‖ * ‖u k - u (k + 1)‖ := by
        rw [norm_mul]
        exact add_le_add le_rfl ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))
    _ ≤ B * ‖u (N - 1)‖ + ∑ k ∈ Finset.Ico M (N - 1), B * ‖u k - u (k + 1)‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hR N hMN.le le_rfl) (norm_nonneg _))
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have hkI := Finset.mem_Ico.mp hk
        exact hR (k + 1) (by omega) (by omega)
    _ = B * (‖u (N - 1)‖ + ∑ k ∈ Finset.Ico M (N - 1), ‖u k - u (k + 1)‖) := by
        rw [← Finset.mul_sum, mul_add]

end LSeries

/-! ### Uniform convergence on Stolz sectors, Abel limits, and conditional holomorphy -/

namespace TauCeti.LSeriesConverges

/-- Ordinary convergence at $s_0$ implies ordinary convergence at every point of any Stolz sector
$\mathcal{S}(s_0, K)$. -/
theorem of_mem_stolzSector {f : ℕ → ℂ} {s₀ s : ℂ} {K : ℝ}
    (hf : TauCeti.LSeriesConverges f s₀) (hs : s ∈ LSeries.stolzSector s₀ K) :
    TauCeti.LSeriesConverges f s := by
  rw [LSeries.mem_stolzSector_iff] at hs
  rcases lt_or_eq_of_le hs.1 with hlt | heq
  · exact hf.of_re_lt_re hlt
  · have hre : (s - s₀).re = 0 := by simp [heq]
    have hnorm : ‖s - s₀‖ ≤ 0 := by simpa [hre] using hs.2
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)) ▸ hf

/-- **Uniform convergence on closed Stolz sectors.** If $L(f, s_0)$ converges ordinarily and
$0 \le K$, then the Dirichlet partial sums $\sum_{n < N} t_f(s, n)$ converge uniformly on
$\mathcal{S}(s_0, K)$ to `LSeries.orderedSum f`. -/
theorem tendstoUniformlyOn_stolzSector {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : TauCeti.LSeriesConverges f s₀) {K : ℝ} (hK : 0 ≤ K) :
    TendstoUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, LSeries.term f s n)
      (LSeries.orderedSum f) atTop (LSeries.stolzSector s₀ K) := by
  set S : ℕ → ℂ → ℂ := fun N s ↦ ∑ n ∈ Finset.range N, LSeries.term f s n
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_
    fun s hs ↦ (hf.of_mem_stolzSector hs).tendsto_sum_term_orderedSum
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hKpos : 0 < 2 * (1 + K) := by linarith
  let δ : ℝ := ε / (2 * (1 + K))
  have hδ_def : δ = ε / (2 * (1 + K)) := rfl
  have hδ : 0 < δ := div_pos hε hKpos
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf.tendsto_sum_term_orderedSum.cauchySeq δ hδ
  refine ⟨max 1 N₀, ?_⟩
  have hrec : ∀ {M N : ℕ}, max 1 N₀ ≤ M → M ≤ N → ∀ s ∈ LSeries.stolzSector s₀ K,
      ‖S N s - S M s‖ < ε := by
    intro M N hM hMN s hs
    have hM1 : 1 ≤ M := (le_max_left 1 N₀).trans hM
    have hMN₀ : N₀ ≤ M := (le_max_right 1 N₀).trans hM
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simpa [S] using hε
    have hR : ∀ P, M ≤ P → ‖∑ j ∈ Finset.Ico M P, LSeries.term f s₀ j‖ ≤ δ := fun P hMP ↦ by
      rw [Finset.sum_Ico_eq_sub _ hMP, ← dist_eq_norm]
      exact (hN₀ P (hMN₀.trans hMP) M hMN₀).le
    rw [LSeries.mem_stolzSector_iff] at hs
    set z : ℂ := s - s₀
    have hz_nonneg : 0 ≤ z.re := by simpa [z] using sub_nonneg.mpr hs.1
    rcases eq_or_lt_of_le hz_nonneg with hz0 | hz_pos
    · have hss₀ : s = s₀ :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [z, ← hz0] using hs.2))
      subst hss₀
      rw [← Finset.sum_Ico_eq_sub _ hMN]
      refine (hR N hMN).trans_lt ?_
      have : δ ≤ ε / 2 := by rw [hδ_def, div_le_div_iff₀ hKpos two_pos]; nlinarith
      linarith
    · have hSNM : S N s - S M s =
          ∑ k ∈ Finset.Ico M N, LSeries.term f s₀ k * (k : ℂ) ^ (-z) := by
        rw [← Finset.sum_Ico_eq_sub _ hMN]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by have := hM1.trans (Finset.mem_Ico.mp hk).1; omega
        rw [show s = s₀ + z by simp [z], ← TauCeti.LSeries.term_term,
          LSeries.term_of_ne_zero hk0, div_eq_mul_inv, ← Complex.cpow_neg]
      rw [hSNM]
      have hN1_pos : 0 < N - 1 := by omega
      have hnorm_end : ‖((N - 1 : ℕ) : ℂ) ^ (-z)‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hN1_pos, neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1_pos) (by linarith)
      have hsum_var :
          ∑ k ∈ Finset.Ico M (N - 1), ‖(k : ℂ) ^ (-z) - ((k + 1 : ℕ) : ℂ) ^ (-z)‖ ≤ K :=
        (LSeries.sum_Ico_norm_cpow_neg_sub_succ_le hz_pos hM1 (by omega)).trans <|
          (mul_le_mul ((div_le_iff₀ hz_pos).mpr hs.2)
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM1) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg M) _) hK).trans_eq (mul_one K)
      calc
        ‖∑ k ∈ Finset.Ico M N, LSeries.term f s₀ k * (k : ℂ) ^ (-z)‖
          ≤ δ * (‖((N - 1 : ℕ) : ℂ) ^ (-z)‖ +
              ∑ k ∈ Finset.Ico M (N - 1), ‖(k : ℂ) ^ (-z) - ((k + 1 : ℕ) : ℂ) ^ (-z)‖) :=
            LSeries.norm_sum_Ico_mul_le_of_partial_bound _ _ hlt fun P hMP _ ↦ hR P hMP
        _ ≤ δ * (1 + K) := mul_le_mul_of_nonneg_left (add_le_add hnorm_end hsum_var) hδ.le
        _ = ε / 2 := by rw [hδ_def]; field_simp [hKpos.ne']
        _ < ε := half_lt_self hε
  intro m hm n hn s hs
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]; exact hrec hm hmn s hs
  · exact hrec hn hnm s hs

/-- **Continuity on Stolz sectors.** If $L(f, s_0)$ converges ordinarily and $0 \le K$, then
`LSeries.orderedSum f` is continuous on $\mathcal{S}(s_0, K)$. -/
theorem continuousOn_orderedSum_stolzSector {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : TauCeti.LSeriesConverges f s₀) {K : ℝ} (hK : 0 ≤ K) :
    ContinuousOn (LSeries.orderedSum f) (LSeries.stolzSector s₀ K) :=
  (hf.tendstoUniformlyOn_stolzSector hK).continuousOn
    (Eventually.frequently (.of_forall fun N ↦
      (LSeries.differentiable_sum_term f (Finset.range N)).continuous.continuousOn))

/-- **Abel's angular limit theorem for Dirichlet series.** If $L(f, s_0)$ converges ordinarily
and $0 \le K$, then `LSeries.orderedSum f s` tends to `LSeries.orderedSum f s₀` as $s \to s_0$
within $\mathcal{S}(s_0, K)$. -/
theorem tendsto_orderedSum_nhdsWithin_stolzSector {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : TauCeti.LSeriesConverges f s₀) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (LSeries.orderedSum f) (𝓝[LSeries.stolzSector s₀ K] s₀)
      (𝓝 (LSeries.orderedSum f s₀)) :=
  hf.continuousOn_orderedSum_stolzSector hK s₀ (LSeries.self_mem_stolzSector s₀ K)

/-- Horizontal right-hand continuity of `LSeries.orderedSum` along $s_0 + t$ ($t \ge 0$) at an
ordinarily convergent anchor point $s_0$. -/
theorem tendsto_orderedSum_add_ofReal_nhdsGE {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : TauCeti.LSeriesConverges f s₀) :
    Tendsto (fun t : ℝ ↦ LSeries.orderedSum f (s₀ + t)) (𝓝[≥] 0)
      (𝓝 (LSeries.orderedSum f s₀)) := by
  have hcont : Continuous (fun t : ℝ ↦ s₀ + (t : ℂ)) := by fun_prop
  have hmap : Tendsto (fun t : ℝ ↦ s₀ + (t : ℂ)) (𝓝[≥] 0) (𝓝[LSeries.stolzSector s₀ 1] s₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      exact LSeries.add_ofReal_mem_stolzSector ht le_rfl
  exact (hf.tendsto_orderedSum_nhdsWithin_stolzSector zero_le_one).comp hmap

/-- **Abel's radial limit theorem for Dirichlet series.** If $L(f, s_0)$ converges ordinarily, then
$\lim_{t \to 0^+} L_{\mathrm{ord}}(f, s_0 + t) = L_{\mathrm{ord}}(f, s_0)$. -/
theorem tendsto_orderedSum_add_ofReal_nhdsGT {f : ℕ → ℂ} {s₀ : ℂ}
    (hf : TauCeti.LSeriesConverges f s₀) :
    Tendsto (fun t : ℝ ↦ LSeries.orderedSum f (s₀ + t)) (𝓝[>] 0)
      (𝓝 (LSeries.orderedSum f s₀)) :=
  hf.tendsto_orderedSum_add_ofReal_nhdsGE.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

end TauCeti.LSeriesConverges

namespace LSeries

/-- On the open conditional half-plane $\{\sigma_c(f) < \mathrm{Re}(s)\}$, the Dirichlet partial
sums converge locally uniformly to `LSeries.orderedSum f`. -/
theorem tendstoLocallyUniformlyOn_sum_term_orderedSum (f : ℕ → ℂ) :
    TendstoLocallyUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, LSeries.term f s n)
      (LSeries.orderedSum f) atTop {s : ℂ | TauCeti.LSeries.abscissaOfConv f < s.re} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun s₀ hs₀ ↦ ?_
  obtain ⟨x₀, hx₀_conv, hx₀_lt⟩ := EReal.exists_between_coe_real hs₀
  have hx₀_s₀ : x₀ < s₀.re := by exact_mod_cast hx₀_lt
  have hf_x₀ : TauCeti.LSeriesConverges f x₀ :=
    TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (by simpa using hx₀_conv)
  let r : ℝ := (s₀.re - x₀) / 2
  have hr_def : r = (s₀.re - x₀) / 2 := rfl
  have hr : 0 < r := by positivity
  let K : ℝ := (‖s₀ - (x₀ : ℂ)‖ + r) / r
  have hK_def : K = (‖s₀ - (x₀ : ℂ)‖ + r) / r := rfl
  have hK : 0 ≤ K := by positivity
  refine ⟨Metric.ball s₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hr), ?_⟩
  refine (hf_x₀.tendstoUniformlyOn_stolzSector hK).mono fun s hs ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hs
  rw [mem_stolzSector_iff]
  have hre_diff : s₀.re - s.re ≤ ‖s - s₀‖ := by
    calc s₀.re - s.re = (s₀ - s).re := (sub_re s₀ s).symm
      _ ≤ ‖s₀ - s‖ := Complex.re_le_norm (s₀ - s)
      _ = ‖s - s₀‖ := norm_sub_rev s₀ s
  have hr_le : r ≤ (s - (x₀ : ℂ)).re := by simp only [sub_re, ofReal_re]; linarith [hr_def]
  refine ⟨by simp only [ofReal_re]; linarith [hr_def], ?_⟩
  calc ‖s - (x₀ : ℂ)‖ = ‖(s - s₀) + (s₀ - (x₀ : ℂ))‖ := by ring_nf
    _ ≤ ‖s - s₀‖ + ‖s₀ - (x₀ : ℂ)‖ := norm_add_le _ _
    _ ≤ r + ‖s₀ - (x₀ : ℂ)‖ := by linarith
    _ = K * r := by rw [hK_def, div_mul_cancel₀ _ hr.ne']; ring
    _ ≤ K * (s - (x₀ : ℂ)).re := mul_le_mul_of_nonneg_left hr_le hK

/-- `LSeries.orderedSum f` is complex-differentiable on the open conditional half-plane
$\{s \in \mathbb{C} : \sigma_c(f) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_orderedSum (f : ℕ → ℂ) :
    DifferentiableOn ℂ (LSeries.orderedSum f)
      {s : ℂ | TauCeti.LSeries.abscissaOfConv f < s.re} :=
  (tendstoLocallyUniformlyOn_sum_term_orderedSum f).differentiableOn
    (.of_forall fun N ↦ (LSeries.differentiable_sum_term f (Finset.range N)).differentiableOn)
    (Complex.isOpen_re_gt_EReal _)

/-- `LSeries.orderedSum f` is holomorphic (`AnalyticOnNhd`) on the open conditional half-plane
$\{s \in \mathbb{C} : \sigma_c(f) < \mathrm{Re}(s)\}$. -/
theorem analyticOnNhd_orderedSum (f : ℕ → ℂ) :
    AnalyticOnNhd ℂ (LSeries.orderedSum f)
      {s : ℂ | TauCeti.LSeries.abscissaOfConv f < s.re} :=
  (differentiableOn_orderedSum f).analyticOnNhd (Complex.isOpen_re_gt_EReal _)

/-- Whenever $\sigma_c(f) < \top$, `LSeries.orderedSum f` is a genuine analytic continuation
(`LSeries.IsContinuationOn`) of `LSeries f` to the open conditional half-plane
$\{s \in \mathbb{C} : \sigma_c(f) < \mathrm{Re}(s)\}$. -/
theorem isContinuationOn_orderedSum {f : ℕ → ℂ} (hf : TauCeti.LSeries.abscissaOfConv f < ⊤) :
    LSeries.IsContinuationOn f (LSeries.orderedSum f)
      {s : ℂ | TauCeti.LSeries.abscissaOfConv f < s.re} := by
  obtain ⟨r, hr, -⟩ := EReal.exists_between_coe_real hf
  have habs_le : LSeries.abscissaOfAbsConv f ≤ ((r + 1 : ℝ) : EReal) := by
    calc LSeries.abscissaOfAbsConv f ≤ TauCeti.LSeries.abscissaOfConv f + 1 :=
          TauCeti.LSeries.abscissaOfAbsConv_le_abscissaOfConv_add_one f
      _ ≤ (r : EReal) + 1 := add_le_add_left hr.le 1
      _ = ((r + 1 : ℝ) : EReal) := by norm_cast
  refine
    { isOpen := Complex.isOpen_re_gt_EReal _
      isPreconnected := ?_
      analyticOnNhd := analyticOnNhd_orderedSum f
      exists_mem_abscissaOfAbsConv_lt_re := ⟨((r + 2 : ℝ) : ℂ),
        hr.trans (by exact_mod_cast (by linarith : r < r + 2)),
        habs_le.trans_lt (by exact_mod_cast (by linarith : r + 1 < r + 2))⟩
      eq_LSeries := fun _ _ hsa ↦
        (LSeriesSummable_of_abscissaOfAbsConv_lt_re hsa).orderedSum_eq_LSeries }
  induction h : TauCeti.LSeries.abscissaOfConv f with
  | bot => simpa using isPreconnected_univ
  | coe x => simpa using (convex_halfSpace_re_gt x).isPreconnected
  | top => exact absurd h hf.ne

private lemma tendsto_sum_term_logMul_and_deriv {f : ℕ → ℂ} {s : ℂ}
    (hs : TauCeti.LSeries.abscissaOfConv f < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul f) s n) atTop
      (𝓝 (-deriv (LSeries.orderedSum f) s)) := by
  have hderiv :=
    ((tendstoLocallyUniformlyOn_sum_term_orderedSum f).deriv
      (.of_forall fun N ↦ (LSeries.differentiable_sum_term f (Finset.range N)).differentiableOn)
      (Complex.isOpen_re_gt_EReal _)).tendsto_at hs
  have hN : ∀ N : ℕ, deriv (fun z ↦ ∑ n ∈ Finset.range N, LSeries.term f z n) s =
      -∑ n ∈ Finset.range N, LSeries.term (LSeries.logMul f) s n := fun N ↦ by
    rw [(HasDerivAt.fun_sum fun n _ ↦ LSeries.hasDerivAt_term f n s).deriv, Finset.sum_neg_distrib]
  simpa only [Function.comp_def, hN, neg_neg] using hderiv.neg

/-- On the open conditional half-plane $\{\sigma_c(f) < \mathrm{Re}(s)\}$, the derivative of
`LSeries.orderedSum f` is minus `LSeries.orderedSum (LSeries.logMul f)`. -/
theorem deriv_orderedSum {f : ℕ → ℂ} {s : ℂ} (hs : TauCeti.LSeries.abscissaOfConv f < s.re) :
    deriv (LSeries.orderedSum f) s = -LSeries.orderedSum (LSeries.logMul f) s := by
  rw [orderedSum_eq_of_tendsto (tendsto_sum_term_logMul_and_deriv hs), neg_neg]

end LSeries

namespace TauCeti.LSeries

/-- Multiplying coefficients by $\log n$ preserves the abscissa of ordinary convergence. -/
@[simp]
theorem abscissaOfConv_logMul (f : ℕ → ℂ) :
    abscissaOfConv (LSeries.logMul f) = abscissaOfConv f := by
  apply le_antisymm
  · exact abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦
      TauCeti.LSeriesConverges_iff_tendsto.mpr
        ⟨_, LSeries.tendsto_sum_term_logMul_and_deriv (s := y) (by simpa using hy)⟩
  · refine abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦ ?_
    have hlog : TauCeti.LSeriesConverges (LSeries.logMul f) y :=
      TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := y) (by simpa using hy)
    set b : ℕ → ℂ := LSeries.term (LSeries.logMul f) y
    set u : ℕ → ℝ := fun n ↦ (Real.log n)⁻¹
    have hcauchy_tail : CauchySeq (fun N ↦ ∑ n ∈ Finset.Ico 2 N, (u n : ℂ) * b n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      let δ : ℝ := ε * Real.log 2 / 2
      have hδ_def : δ = ε * Real.log 2 / 2 := rfl
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hlog.tendsto_sum_term_orderedSum.cauchySeq δ hδ
      refine ⟨max 2 N₀, ?_⟩
      have hrec : ∀ {M N : ℕ}, max 2 N₀ ≤ M → M ≤ N →
          ‖(∑ n ∈ Finset.Ico 2 N, (u n : ℂ) * b n) -
            (∑ n ∈ Finset.Ico 2 M, (u n : ℂ) * b n)‖ < ε := by
        intro M N hM hMN
        have hM2 : 2 ≤ M := (le_max_left 2 N₀).trans hM
        have hMN₀ : N₀ ≤ M := (le_max_right 2 N₀).trans hM
        rcases eq_or_lt_of_le hMN with rfl | hlt
        · simpa using hε
        have hsub : (∑ n ∈ Finset.Ico 2 N, (u n : ℂ) * b n) -
            (∑ n ∈ Finset.Ico 2 M, (u n : ℂ) * b n) = ∑ n ∈ Finset.Ico M N, b n * (u n : ℂ) := by
          rw [← Finset.sum_Ico_consecutive _ hM2 hMN, add_sub_cancel_left]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hsub]
        have hu_nonneg : ∀ k, 2 ≤ k → 0 ≤ u k := fun k hk ↦
          inv_nonneg.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).le
        have hN1_norm : ‖(u (N - 1) : ℂ)‖ = u (N - 1) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hu_nonneg _ (by omega))]
        have hvar_eq : ∑ k ∈ Finset.Ico M (N - 1), ‖(u k : ℂ) - (u (k + 1) : ℂ)‖ =
            u M - u (N - 1) := by
          have htel : ∑ k ∈ Finset.Ico M (N - 1), (u k - u (k + 1)) = u M - u (N - 1) := by
            simpa only [neg_sub_neg] using
              Finset.sum_Ico_sub (fun k ↦ -u k) (by omega : M ≤ N - 1)
          rw [← htel]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : 2 ≤ k := hM2.trans (Finset.mem_Ico.mp hk).1
          have hanti : u (k + 1) ≤ u k :=
            inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
                (by exact_mod_cast Nat.le_succ k))
          rw [← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hanti)]
        calc
          ‖∑ n ∈ Finset.Ico M N, b n * (u n : ℂ)‖
            ≤ δ * (‖(u (N - 1) : ℂ)‖ +
                ∑ k ∈ Finset.Ico M (N - 1), ‖(u k : ℂ) - (u (k + 1) : ℂ)‖) :=
              LSeries.norm_sum_Ico_mul_le_of_partial_bound b (fun k ↦ (u k : ℂ)) hlt
                fun P hMP _ ↦ by
                  rw [Finset.sum_Ico_eq_sub _ hMP, ← dist_eq_norm]
                  exact (hN₀ P (hMN₀.trans hMP) M hMN₀).le
          _ = δ * u M := by rw [hN1_norm, hvar_eq]; ring
          _ ≤ δ * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_left
              (inv_anti₀ hlog2 (Real.log_le_log zero_lt_two (by exact_mod_cast hM2))) hδ.le
          _ = ε / 2 := by rw [hδ_def]; field_simp [hlog2.ne']
          _ < ε := half_lt_self hε
      intro m hm n hn
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]; exact hrec hm hmn
      · exact hrec hn hnm
    obtain ⟨L_tail, hL_tail⟩ := cauchySeq_tendsto_of_complete hcauchy_tail
    refine TauCeti.LSeriesConverges_iff_tendsto.mpr
      ⟨LSeries.term f y 1 + L_tail, (tendsto_const_nhds.add hL_tail).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) hN,
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair zero_ne_one, LSeries.term_zero,
      zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hlog_ne : (Real.log n : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [u, b, LSeries.term_of_ne_zero (by omega : n ≠ 0), LSeries.logMul,
      ← Complex.natCast_log, ofReal_inv]
    field_simp [hlog_ne]

/-- Iterated multiplication by $\log n$ preserves the abscissa of ordinary convergence. -/
@[simp]
theorem abscissaOfConv_logPowMul (f : ℕ → ℂ) (m : ℕ) :
    abscissaOfConv (LSeries.logMul^[m] f) = abscissaOfConv f := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp [ih, Function.iterate_succ', Function.comp_def, -Function.comp_apply,
      -Function.iterate_succ]

end TauCeti.LSeries

namespace LSeries

/-- On the open conditional half-plane $\{\sigma_c(f) < \mathrm{Re}(s)\}$, the $m$-th derivative of
`LSeries.orderedSum f` is $(-1)^m$ times `LSeries.orderedSum (LSeries.logMul^[m] f)`. -/
theorem iteratedDeriv_orderedSum {f : ℕ → ℂ} (m : ℕ) {s : ℂ}
    (hs : TauCeti.LSeries.abscissaOfConv f < s.re) :
    iteratedDeriv m (LSeries.orderedSum f) s =
      (-1) ^ m * LSeries.orderedSum (LSeries.logMul^[m] f) s := by
  induction m generalizing s with
  | zero => simp
  | succ k ih =>
    have ih' : {z : ℂ | TauCeti.LSeries.abscissaOfConv f < z.re}.EqOn
        (iteratedDeriv k (LSeries.orderedSum f))
        (fun z ↦ (-1) ^ k * LSeries.orderedSum (LSeries.logMul^[k] f) z) := fun _ hz ↦ ih hz
    have hcongr := derivWithin_congr ih' (ih hs)
    rw [derivWithin_of_isOpen (Complex.isOpen_re_gt_EReal _) hs,
      derivWithin_of_isOpen (Complex.isOpen_re_gt_EReal _) hs] at hcongr
    rw [iteratedDeriv_succ, hcongr, deriv_const_mul _
      ((differentiableOn_orderedSum (LSeries.logMul^[k] f)).differentiableAt
        ((Complex.isOpen_re_gt_EReal _).mem_nhds
          (by simpa [TauCeti.LSeries.abscissaOfConv_logPowMul] using hs))),
      deriv_orderedSum (by simpa [TauCeti.LSeries.abscissaOfConv_logPowMul] using hs),
      Function.iterate_succ_apply', pow_succ]
    ring

end LSeries

/-! ### Mertens's theorem for Dirichlet convolution -/

section Convolution

open scoped LSeries.notation

private lemma convolution_comm_complex (f g : ℕ → ℂ) : f ⍟ g = g ⍟ f := by
  simp only [LSeries.convolution, mul_comm]

private lemma sum_range_succ_term_convolution (f g : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), LSeries.term (f ⍟ g) s n =
      ∑ d ∈ Finset.Icc 1 N,
        LSeries.term f s d * ∑ m ∈ Finset.Icc 1 (N / d), LSeries.term g s m := by
  rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ]
  simp_rw [LSeries.term_convolution, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2.1, x.2.2⟩) (fun y ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨d, m⟩⟩ hx
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨hn1, hnN⟩, hdm, hn0⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd ↦ hn0 (by rw [← hdm, hd, zero_mul])
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm ↦ hn0 (by rw [← hdm, hm, mul_zero])
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hd_pos, (Nat.le_mul_of_pos_right d hm_pos).trans (hdm.trans_le hnN)⟩,
      ⟨hm_pos, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hdm]; exact hnN)⟩⟩
  · rintro ⟨d, m⟩ hy
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hy
    rcases hy with ⟨⟨hd_pos, -⟩, ⟨hm_pos, hmN⟩⟩
    have hprod_pos : 0 < d * m := Nat.mul_pos hd_pos hm_pos
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hprod_pos, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmN⟩,
      rfl, hprod_pos.ne'⟩
  · rintro ⟨n, ⟨d, m⟩⟩ hx
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    exact Sigma.ext hx.2.1 HEq.rfl
  · rintro ⟨d, m⟩ _; rfl
  · rintro ⟨n, ⟨d, m⟩⟩ _; rfl

/-- **Mertens's theorem for Dirichlet convolution (partial-sum limit).** If $L(f, s)$ is
unconditionally summable and $L(g, s)$ converges ordinarily, then the partial sums of
$L(f \ast g, s)$ tend to `LSeries f s * LSeries.orderedSum g s`. -/
theorem LSeries.tendsto_sum_term_convolution_of_summable_of_converges {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : TauCeti.LSeriesConverges g s) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, LSeries.term (f ⍟ g) s n) atTop
      (𝓝 (LSeries f s * LSeries.orderedSum g s)) := by
  set a : ℕ → ℂ := LSeries.term f s
  set B : ℕ → ℂ := fun M ↦ ∑ m ∈ Finset.Icc 1 M, LSeries.term g s m
  set Lg : ℂ := LSeries.orderedSum g s
  have hB_lim : Tendsto B atTop (𝓝 Lg) := by
    simp only [B, LSeries.sum_Icc_one_term_eq_sum_range_succ]
    exact hg.tendsto_sum_term_orderedSum.comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := hB_lim.norm.bddAbove_range
  have htsum_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), LSeries.term (f ⍟ g) s n = ∑' d : ℕ, a d * B (N / d) := by
    intro N
    rw [sum_range_succ_term_convolution]
    refine (tsum_eq_sum (s := Finset.Icc 1 N) fun d hd ↦ ?_).symm
    rw [Finset.mem_Icc, not_and_or] at hd
    rcases hd with hd0 | hdN
    · have hd_zero : d = 0 := by omega
      simp [hd_zero]
    · simp [Nat.div_eq_of_lt (not_le.mp hdN)]
  have hdom : Tendsto (fun N : ℕ ↦ ∑' d : ℕ, a d * B (N / d)) atTop (𝓝 (∑' d : ℕ, a d * Lg)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun d ↦ ‖a d‖ * C)
      ((summable_norm_iff.mpr hf).mul_right C) (fun d ↦ ?_) (.of_forall fun N d ↦ ?_)
    · rcases eq_or_ne d 0 with rfl | hd
      · simp [a]
      · have hdiv : Tendsto (fun N : ℕ ↦ N / d) atTop atTop :=
          tendsto_atTop_atTop.mpr fun K ↦
            ⟨K * d, fun N hN ↦ (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr hN⟩
        exact (hB_lim.comp hdiv).const_mul (a d)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC ⟨N / d, rfl⟩) (norm_nonneg (a d))
  rw [tsum_mul_right, hf.LSeriesHasSum.tsum_eq] at hdom
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [htsum_eq] using hdom)

/-- **Mertens's theorem for Dirichlet convolution (ordinary convergence).** The Dirichlet
convolution of an unconditionally summable series with an ordinarily convergent series converges
ordinarily. -/
theorem TauCeti.LSeriesConverges.convolution_of_LSeriesSummable {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : TauCeti.LSeriesConverges g s) :
    TauCeti.LSeriesConverges (f ⍟ g) s :=
  TauCeti.LSeriesConverges_iff_tendsto.mpr
    ⟨_, LSeries.tendsto_sum_term_convolution_of_summable_of_converges hf hg⟩

/-- Symmetric form of Mertens's theorem when the right factor is unconditionally summable. -/
theorem TauCeti.LSeriesConverges.convolution_of_LSeriesSummable_right {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : LSeriesSummable g s) :
    TauCeti.LSeriesConverges (f ⍟ g) s := by
  rw [convolution_comm_complex f g]
  exact TauCeti.LSeriesConverges.convolution_of_LSeriesSummable hg hf

/-- **Mertens's theorem for `LSeries.orderedSum`.** When $L(f, s)$ is unconditionally summable and
$L(g, s)$ converges ordinarily,
`LSeries.orderedSum (f ⍟ g) s = LSeries f s * LSeries.orderedSum g s`. -/
theorem LSeries.orderedSum_convolution_of_summable_of_converges {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : TauCeti.LSeriesConverges g s) :
    LSeries.orderedSum (f ⍟ g) s = LSeries f s * LSeries.orderedSum g s :=
  LSeries.orderedSum_eq_of_tendsto
    (LSeries.tendsto_sum_term_convolution_of_summable_of_converges hf hg)

/-- Symmetric form of Mertens's convolution formula when the right factor is unconditionally
summable. -/
theorem LSeries.orderedSum_convolution_of_converges_of_summable {f g : ℕ → ℂ} {s : ℂ}
    (hf : TauCeti.LSeriesConverges f s) (hg : LSeriesSummable g s) :
    LSeries.orderedSum (f ⍟ g) s = LSeries.orderedSum f s * LSeries g s := by
  rw [convolution_comm_complex f g, LSeries.orderedSum_convolution_of_summable_of_converges hg hf,
    mul_comm]

/-- Mertens abscissa bound: $\sigma_c(f \ast g) \le \max(\sigma_a(f), \sigma_c(g))$. -/
theorem TauCeti.LSeries.abscissaOfConv_convolution_le_max_abscissaOfAbsConv_left (f g : ℕ → ℂ) :
    TauCeti.LSeries.abscissaOfConv (f ⍟ g) ≤
      max (LSeries.abscissaOfAbsConv f) (TauCeti.LSeries.abscissaOfConv g) :=
  TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun y hy ↦
    TauCeti.LSeriesConverges.convolution_of_LSeriesSummable
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re ((le_max_left _ _).trans_lt (by simpa using hy)))
      (TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re
        ((le_max_right _ _).trans_lt (by simpa using hy)))

/-- Symmetric Mertens abscissa bound: $\sigma_c(f \ast g) \le \max(\sigma_c(f), \sigma_a(g))$. -/
theorem TauCeti.LSeries.abscissaOfConv_convolution_le_max_abscissaOfAbsConv_right (f g : ℕ → ℂ) :
    TauCeti.LSeries.abscissaOfConv (f ⍟ g) ≤
      max (TauCeti.LSeries.abscissaOfConv f) (LSeries.abscissaOfAbsConv g) := by
  rw [convolution_comm_complex f g, max_comm]
  exact TauCeti.LSeries.abscissaOfConv_convolution_le_max_abscissaOfAbsConv_left g f

end Convolution
