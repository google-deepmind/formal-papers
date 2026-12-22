module

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inverse of the Unit Logarithmic Mean and Chatzigeorgiou Bounds

This module defines the inverse `Real.logMeanOneInv` of the unit logarithmic mean
$x \mapsto \theta(x, 1)$ on $[1, \infty)$ in closed form via the lower real branch
`Real.lambertWLower` ($W_{-1}$) of the Lambert $W$ function:
\[
  \theta_1^{-1}(y) = -y \, W_{-1}\!\left(-\frac{e^{-1/y}}{y}\right) \qquad (y > 1),
\]
extended by $1$ on $(-\infty, 1]$. We establish its characterizing functional equations, two-sided
inverse relations with `Real.logMean x 1` on $[1, \infty)$, strict monotonicity, order
characterizations, continuity on $[1, \infty)$, strict differentiability on $(1, \infty)$,
divergence to $+\infty$, Chatzigeorgiou's (2013) sharp two-sided algebraic--logarithmic enclosures
`Real.chatzigeorgiouApprox (2 / 3) y ≤ Real.logMeanOneInv y ≤ Real.chatzigeorgiouApprox 1 y`, and
concrete benchmark and parameter-sharpness witnesses at $y = 2$.

## Main declarations

* `Real.logMeanOneInv`, `Real.logMeanOneInv_def`, `Real.logMeanOneInv_of_le_one`,
  `Real.logMeanOneInv_one`, `Real.logMeanOneInv_eq_neg_mul_lambertWLower`: definition of the
  unit logarithmic mean inverse $\theta_1^{-1}(y)$ and its branch-reduction API.
* `Real.neg_exp_neg_one_div_div_mem_Ioo`,
  `Real.lambertWLower_neg_exp_neg_one_div_div_lt_neg_one`,
  `Real.lambertWLower_neg_exp_neg_one_div_div_mul_exp`: range membership
  $-e^{-1/y} / y \in (-e^{-1}, 0)$ for $y > 1$ and the resulting $W_{-1}$ functional equation.
* `Real.one_lt_logMeanOneInv`, `Real.one_le_logMeanOneInv`, `Real.logMeanOneInv_pos`,
  `Real.logMean_logMeanOneInv`, `Real.logMeanOneInv_logMean`, `Real.logMeanOneInv_eq_iff`: range
  bounds, two-sided inverse laws with `Real.logMean · 1`, and relational equivalence on
  $[1, \infty)$.
* `Real.strictMonoOn_logMeanOneInv`, `Real.monotoneOn_logMeanOneInv`,
  `Real.logMeanOneInv_le_iff`, `Real.logMeanOneInv_lt_iff`, `Real.continuousOn_logMeanOneInv`,
  `Real.continuousAt_logMeanOneInv`, `Real.two_mul_sub_one_le_logMeanOneInv`,
  `Real.two_mul_sub_one_lt_logMeanOneInv`, `Real.id_lt_logMeanOneInv`,
  `Real.tendsto_logMeanOneInv_atTop`: strict monotonicity, order equivalences, continuity on
  $[1, \infty)$, linear lower bounds, and divergence to $+\infty$.
* `Real.hasStrictDerivAt_logMeanOneInv`, `Real.hasDerivAt_logMeanOneInv`,
  `Real.differentiableOn_logMeanOneInv`, `Real.deriv_logMeanOneInv`,
  `Real.deriv_logMeanOneInv_pos`: strict differentiability and explicit positive derivative on
  $(1, \infty)$.
* `Real.chatzigeorgiouApprox`, `Real.chatzigeorgiouApprox_def`, `Real.chatzigeorgiouApprox_one`,
  `Real.chatzigeorgiouApprox_lt_chatzigeorgiouApprox`, `Real.chatzigeorgiouApprox_le_logMeanOneInv`,
  `Real.logMeanOneInv_le_chatzigeorgiouApprox`,
  `Real.chatzigeorgiouApprox_le_logMeanOneInv_of_one_le`,
  `Real.logMeanOneInv_le_chatzigeorgiouApprox_of_one_le`,
  `Real.chatzigeorgiouApprox_lt_logMeanOneInv_of_lt`,
  `Real.logMeanOneInv_lt_chatzigeorgiouApprox_of_one_lt`: Chatzigeorgiou's parametric
  approximation family, sharp two-sided bounds for $c = 2/3$ and $c = 1$, and strict separation
  for $c < 2/3$ and $c > 1$.
* `Real.chatzigeorgiouApprox_two_thirds_le_logMeanOneInv_two`,
  `Real.logMeanOneInv_two_le_chatzigeorgiouApprox_one_two`,
  `Real.chatzigeorgiouApprox_zero_two_lt_logMeanOneInv_two`,
  `Real.logMeanOneInv_two_lt_chatzigeorgiouApprox_two_two`, `Real.logMeanOneInv_two_bounds`:
  concrete benchmark enclosures and sharpness witnesses at $y = 2$.

## References

* Yanlin Qu, Ravi Kant, Yan Chen, Brendan Kitts, San Gultekin, et al., *Double Distributionally
  Robust Bid Shading for First Price Auctions*, arXiv:2410.14864 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition and Lambert $W_{-1}$ branch reduction -/

/-- The inverse of the unit logarithmic mean `x ↦ Real.logMean x 1` on `[1, ∞)`, given for
`1 < y` by `-y * Real.lambertWLower (-Real.exp (-1 / y) / y)` and extended by `1` for `y ≤ 1`. -/
noncomputable def logMeanOneInv (y : ℝ) : ℝ :=
  if 1 < y then -y * Real.lambertWLower (-Real.exp (-1 / y) / y) else 1

/-- Definitional unfolding of `Real.logMeanOneInv`. -/
theorem logMeanOneInv_def (y : ℝ) :
    logMeanOneInv y =
      if 1 < y then -y * Real.lambertWLower (-Real.exp (-1 / y) / y) else 1 :=
  rfl

@[simp]
theorem logMeanOneInv_of_le_one {y : ℝ} (hy : y ≤ 1) : logMeanOneInv y = 1 := by
  simp [logMeanOneInv, not_lt.mpr hy]

/-- Evaluating `Real.logMeanOneInv` at `1` yields `1`. -/
theorem logMeanOneInv_one : logMeanOneInv 1 = 1 :=
  logMeanOneInv_of_le_one le_rfl

/-- For `1 < y`, `Real.logMeanOneInv y` is expressed in terms of `Real.lambertWLower` by
`-y * Real.lambertWLower (-Real.exp (-1 / y) / y)`. -/
theorem logMeanOneInv_eq_neg_mul_lambertWLower {y : ℝ} (hy : 1 < y) :
    logMeanOneInv y = -y * Real.lambertWLower (-Real.exp (-1 / y) / y) := by
  simp [logMeanOneInv, hy]

private lemma one_sub_one_div_lt_log_of_one_lt {y : ℝ} (hy : 1 < y) :
    1 - 1 / y < log y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlt : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have hexp : 1 / y < exp (1 / y - 1) := by
    simpa using add_one_lt_exp (sub_ne_zero.mpr hlt.ne)
  have hlog : log (1 / y) < 1 / y - 1 := by
    rw [← log_exp (1 / y - 1)]
    exact log_lt_log (div_pos zero_lt_one hy0) hexp
  rw [one_div, log_inv] at hlog
  rw [one_div]
  linarith

/-- For every `1 < y`, the argument `-Real.exp (-1 / y) / y` lies in the open principal lower
Lambert $W$ interval `(-Real.exp (-1), 0)`. -/
theorem neg_exp_neg_one_div_div_mem_Ioo {y : ℝ} (hy : 1 < y) :
    -Real.exp (-1 / y) / y ∈ Set.Ioo (-Real.exp (-1)) 0 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog : 1 - 1 / y < log y := one_sub_one_div_lt_log_of_one_lt hy
  have hsub : -1 / y - log y < -1 := by
    rw [neg_div]
    linarith
  have hexp_lt : exp (-1 / y - log y) < exp (-1) := exp_lt_exp.mpr hsub
  have hdiv_lt : exp (-1 / y) / y < exp (-1) := by
    simpa [exp_sub, exp_log hy0] using hexp_lt
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) hy0⟩
  rw [neg_div]
  linarith

/-- For every `1 < y`, `Real.lambertWLower (-Real.exp (-1 / y) / y) < -1`. -/
theorem lambertWLower_neg_exp_neg_one_div_div_lt_neg_one {y : ℝ} (hy : 1 < y) :
    Real.lambertWLower (-Real.exp (-1 / y) / y) < -1 :=
  lambertWLower_lt_neg_one (neg_exp_neg_one_div_div_mem_Ioo hy)

/-- For every `1 < y`, `w = Real.lambertWLower (-Real.exp (-1 / y) / y)` satisfies the defining
functional equation `w * Real.exp w = -Real.exp (-1 / y) / y`. -/
theorem lambertWLower_neg_exp_neg_one_div_div_mul_exp {y : ℝ} (hy : 1 < y) :
    Real.lambertWLower (-Real.exp (-1 / y) / y) *
        Real.exp (Real.lambertWLower (-Real.exp (-1 / y) / y)) =
      -Real.exp (-1 / y) / y := by
  have hmem := neg_exp_neg_one_div_div_mem_Ioo hy
  exact lambertWLower_mul_exp ⟨hmem.1.le, hmem.2⟩

/-! ### Inverse laws, order properties, continuity, differentiability, and asymptotics -/

/-- For every `1 < y`, `1 < Real.logMeanOneInv y`. -/
theorem one_lt_logMeanOneInv {y : ℝ} (hy : 1 < y) : 1 < logMeanOneInv y := by
  rw [logMeanOneInv_eq_neg_mul_lambertWLower hy]
  have hw : 1 < -lambertWLower (-exp (-1 / y) / y) := by
    linarith [lambertWLower_neg_exp_neg_one_div_div_lt_neg_one hy]
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hmul : 1 * 1 < y * (-lambertWLower (-exp (-1 / y) / y)) :=
    mul_lt_mul' hy.le hw zero_le_one hy0
  linarith

/-- For every `1 ≤ y`, `1 ≤ Real.logMeanOneInv y`. -/
theorem one_le_logMeanOneInv {y : ℝ} (hy : 1 ≤ y) : 1 ≤ logMeanOneInv y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · exact (one_lt_logMeanOneInv hlt).le

/-- Global positivity `0 < Real.logMeanOneInv y` for all `y : ℝ`. -/
theorem logMeanOneInv_pos (y : ℝ) : 0 < logMeanOneInv y := by
  rcases le_or_gt y 1 with hy | hy
  · rw [logMeanOneInv_of_le_one hy]
    exact zero_lt_one
  · exact zero_lt_one.trans (one_lt_logMeanOneInv hy)

/-- Right inverse identity: `Real.logMean (Real.logMeanOneInv y) 1 = y` for every `1 ≤ y`. -/
theorem logMean_logMeanOneInv {y : ℝ} (hy : 1 ≤ y) :
    Real.logMean (logMeanOneInv y) 1 = y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · set w : ℝ := lambertWLower (-exp (-1 / y) / y)
    have hy0 : 0 < y := zero_lt_one.trans hlt
    have hx_eq : logMeanOneInv y = -y * w := logMeanOneInv_eq_neg_mul_lambertWLower hlt
    have hx_gt : 1 < logMeanOneInv y := one_lt_logMeanOneInv hlt
    have hw_mul : w * exp w = -exp (-1 / y) / y :=
      lambertWLower_neg_exp_neg_one_div_div_mul_exp hlt
    have hexp_eq : logMeanOneInv y = exp (-1 / y - w) := by
      rw [hx_eq, exp_sub, eq_div_iff (exp_ne_zero w)]
      calc
        -y * w * exp w = -y * (w * exp w) := by ring
        _ = -y * (-exp (-1 / y) / y) := by rw [hw_mul]
        _ = exp (-1 / y) := by field_simp [hy0.ne']
    have hlog_eq : log (logMeanOneInv y) = -1 / y - w := by
      rw [hexp_eq, log_exp]
    have hsub_eq : logMeanOneInv y - 1 = y * (-1 / y - w) := by
      rw [hx_eq]
      field_simp [hy0.ne']
      ring
    have hlog_ne : log (logMeanOneInv y) ≠ 0 := (log_pos hx_gt).ne'
    rw [logMean_one_left hx_gt.ne', hsub_eq, hlog_eq, ← hlog_eq]
    exact mul_div_cancel_right₀ y hlog_ne

/-- Left inverse identity: `Real.logMeanOneInv (Real.logMean x 1) = x` for every `1 ≤ x`. -/
theorem logMeanOneInv_logMean {x : ℝ} (hx : 1 ≤ x) :
    logMeanOneInv (Real.logMean x 1) = x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · set y : ℝ := logMean x 1
    have hx0 : 0 < x := zero_lt_one.trans hlt
    have hy_gt : 1 < y := by
      have h := strictMonoOn_logMean_left zero_lt_one zero_lt_one hx0 hlt
      simpa [y] using h
    have hy0 : 0 < y := zero_lt_one.trans hy_gt
    have hy_lt_x : y < x := by
      have ham := logMean_lt_arithMean hx0 zero_lt_one hlt.ne'
      linarith
    rw [logMeanOneInv_eq_neg_mul_lambertWLower hy_gt]
    have hmem := neg_exp_neg_one_div_div_mem_Ioo hy_gt
    have hw_le : -x / y ≤ -1 := (div_le_iff₀ hy0).mpr (by linarith)
    have hlogx_pos : 0 < log x := log_pos hlt
    have hy_mul_log : y * log x = x - 1 := by
      rw [show y = (x - 1) / log x from logMean_one_left hlt.ne']
      exact div_mul_cancel₀ (x - 1) hlogx_pos.ne'
    have hw_eq : -x / y = -log x - 1 / y := by
      field_simp [hy0.ne']
      linarith
    have hexp_eq : exp (-x / y) = x⁻¹ * exp (-1 / y) := by
      rw [hw_eq, sub_eq_add_neg, exp_add, exp_neg, exp_log hx0, neg_div]
    have hmul_exp : (-x / y) * exp (-x / y) = -exp (-1 / y) / y := by
      rw [hexp_eq]
      field_simp [hx0.ne', hy0.ne']
    have hW : lambertWLower (-exp (-1 / y) / y) = -x / y :=
      (lambertWLower_eq_iff ⟨hmem.1.le, hmem.2⟩ hw_le).mpr hmul_exp
    rw [hW]
    field_simp [hy0.ne']

/-- Relational characterization of `Real.logMeanOneInv` on `[1, ∞)`: for `1 ≤ x` and `1 ≤ y`,
`Real.logMeanOneInv y = x ↔ Real.logMean x 1 = y`. -/
theorem logMeanOneInv_eq_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    logMeanOneInv y = x ↔ Real.logMean x 1 = y := by
  constructor
  · rintro rfl
    exact logMean_logMeanOneInv hy
  · rintro rfl
    exact logMeanOneInv_logMean hx

/-- `Real.logMeanOneInv` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_logMeanOneInv : StrictMonoOn logMeanOneInv (Set.Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hx₁ : 0 < logMeanOneInv y₁ := logMeanOneInv_pos y₁
  have hx₂ : 0 < logMeanOneInv y₂ := logMeanOneInv_pos y₂
  have hmono := monotoneOn_logMean_left zero_lt_one hx₂ hx₁ hle
  dsimp only at hmono
  rw [logMean_logMeanOneInv hy₂, logMean_logMeanOneInv hy₁] at hmono
  linarith

/-- `Real.logMeanOneInv` is monotone on `[1, ∞)`. -/
theorem monotoneOn_logMeanOneInv : MonotoneOn logMeanOneInv (Set.Ici 1) :=
  strictMonoOn_logMeanOneInv.monotoneOn

/-- Order equivalence for `Real.logMeanOneInv` on `[1, ∞)`:
`Real.logMeanOneInv y₁ ≤ Real.logMeanOneInv y₂ ↔ y₁ ≤ y₂`. -/
theorem logMeanOneInv_le_iff {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    logMeanOneInv y₁ ≤ logMeanOneInv y₂ ↔ y₁ ≤ y₂ :=
  strictMonoOn_logMeanOneInv.le_iff_le hy₁ hy₂

/-- Strict order equivalence for `Real.logMeanOneInv` on `[1, ∞)`:
`Real.logMeanOneInv y₁ < Real.logMeanOneInv y₂ ↔ y₁ < y₂`. -/
theorem logMeanOneInv_lt_iff {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    logMeanOneInv y₁ < logMeanOneInv y₂ ↔ y₁ < y₂ :=
  strictMonoOn_logMeanOneInv.lt_iff_lt hy₁ hy₂

private noncomputable def logMeanOneOrderIso : Set.Ici (1 : ℝ) ≃o Set.Ici (1 : ℝ) where
  toFun x := ⟨logMean x.val 1, by
    have hx1 : (1 : ℝ) ≤ x.val := x.property
    have h := monotoneOn_logMean_left zero_lt_one zero_lt_one (zero_lt_one.trans_le hx1) hx1
    simpa using h⟩
  invFun y := ⟨logMeanOneInv y.val, one_le_logMeanOneInv y.property⟩
  left_inv x := Subtype.ext (logMeanOneInv_logMean x.property)
  right_inv y := Subtype.ext (logMean_logMeanOneInv y.property)
  map_rel_iff' {u v} := by
    change logMean u.val 1 ≤ logMean v.val 1 ↔ u.val ≤ v.val
    exact (strictMonoOn_logMean_left zero_lt_one).le_iff_le
      (zero_lt_one.trans_le u.property) (zero_lt_one.trans_le v.property)

/-- `Real.logMeanOneInv` is continuous on `[1, ∞)`. -/
theorem continuousOn_logMeanOneInv : ContinuousOn logMeanOneInv (Set.Ici 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp logMeanOneOrderIso.toHomeomorph.symm.continuous

/-- `Real.logMeanOneInv` is continuous at every `1 < y`. -/
theorem continuousAt_logMeanOneInv {y : ℝ} (hy : 1 < y) : ContinuousAt logMeanOneInv y :=
  continuousOn_logMeanOneInv.continuousAt (Ici_mem_nhds hy)

/-- Linear lower bound `2 * y - 1 ≤ Real.logMeanOneInv y` for all `1 ≤ y`. -/
theorem two_mul_sub_one_le_logMeanOneInv {y : ℝ} (hy : 1 ≤ y) :
    2 * y - 1 ≤ logMeanOneInv y := by
  have ham := logMean_le_arithMean (logMeanOneInv_pos y) zero_lt_one
  rw [logMean_logMeanOneInv hy] at ham
  linarith

/-- Strict linear lower bound `2 * y - 1 < Real.logMeanOneInv y` for all `1 < y`. -/
theorem two_mul_sub_one_lt_logMeanOneInv {y : ℝ} (hy : 1 < y) :
    2 * y - 1 < logMeanOneInv y := by
  have hx_gt : 1 < logMeanOneInv y := one_lt_logMeanOneInv hy
  have ham := logMean_lt_arithMean (logMeanOneInv_pos y) zero_lt_one hx_gt.ne'
  rw [logMean_logMeanOneInv hy.le] at ham
  linarith

/-- Strict super-identity lower bound `y < Real.logMeanOneInv y` for all `1 < y`. -/
theorem id_lt_logMeanOneInv {y : ℝ} (hy : 1 < y) : y < logMeanOneInv y := by
  linarith [two_mul_sub_one_lt_logMeanOneInv hy]

private lemma hasStrictDerivAt_logMean_one {x : ℝ} (hx : 1 < x) :
    HasStrictDerivAt (fun t ↦ logMean t 1) ((log x - 1 + 1 / x) / (log x) ^ 2) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_ne : log x ≠ 0 := (log_pos hx).ne'
  have heq : (fun t ↦ logMean t 1) =ᶠ[𝓝 x] fun t ↦ (t - 1) / log t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact logMean_one_left ht.ne'
  have hdiv : HasStrictDerivAt (fun t : ℝ ↦ (t - 1) / log t)
      ((1 * log x - (x - 1) * x⁻¹) / (log x) ^ 2) x :=
    HasStrictDerivAt.div ((hasStrictDerivAt_id x).sub_const 1) (hasStrictDerivAt_log hx0.ne')
      hlog_ne
  refine (hdiv.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp [hx0.ne', hlog_ne]
  ring

/-- Strict differentiability of `Real.logMeanOneInv` on `(1, ∞)`:
`(logMeanOneInv)'(y) = (x * (x - 1)) / (y * (x - y))` where `x = logMeanOneInv y`. -/
theorem hasStrictDerivAt_logMeanOneInv {y : ℝ} (hy : 1 < y) :
    HasStrictDerivAt logMeanOneInv
      ((logMeanOneInv y * (logMeanOneInv y - 1)) / (y * (logMeanOneInv y - y))) y := by
  set x : ℝ := logMeanOneInv y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hx : 1 < x := one_lt_logMeanOneInv hy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hyx : y < x := id_lt_logMeanOneInv hy
  have hlogx_pos : 0 < log x := log_pos hx
  have hlogx_eq : log x = (x - 1) / y := by
    have hlm : (x - 1) / log x = y := by
      simpa [x, logMean_one_left hx.ne'] using logMean_logMeanOneInv hy.le
    have hmul : x - 1 = y * log x := (div_eq_iff hlogx_pos.ne').mp hlm
    exact (eq_div_iff hy0.ne').mpr (by linarith)
  have hf' : (log x - 1 + 1 / x) / (log x) ^ 2 ≠ 0 := by
    have h1 : 1 - 1 / x < log x := one_sub_one_div_lt_log_of_one_lt hx
    exact div_ne_zero (by linarith) (sq_pos_of_ne_zero hlogx_pos.ne').ne'
  have hfg : ∀ᶠ z in 𝓝 y, logMean (logMeanOneInv z) 1 = z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact logMean_logMeanOneInv hz.le
  have hinv := (hasStrictDerivAt_logMean_one hx).of_local_left_inverse
    (continuousAt_logMeanOneInv hy) hf' hfg
  refine hinv.congr_deriv ?_
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
  have hnum : log x - 1 + 1 / x = ((x - 1) * (x - y)) / (x * y) := by
    rw [hlogx_eq]
    field_simp [hx0.ne', hy0.ne']
    ring
  rw [hnum, hlogx_eq]
  field_simp [hx0.ne', hy0.ne', hx1, hxy]

/-- Differentiability of `Real.logMeanOneInv` at every `1 < y`. -/
theorem hasDerivAt_logMeanOneInv {y : ℝ} (hy : 1 < y) :
    HasDerivAt logMeanOneInv
      ((logMeanOneInv y * (logMeanOneInv y - 1)) / (y * (logMeanOneInv y - y))) y :=
  (hasStrictDerivAt_logMeanOneInv hy).hasDerivAt

/-- `Real.logMeanOneInv` is differentiable on `(1, ∞)`. -/
theorem differentiableOn_logMeanOneInv : DifferentiableOn ℝ logMeanOneInv (Set.Ioi 1) :=
  fun _ hy ↦ (hasDerivAt_logMeanOneInv hy).differentiableAt.differentiableWithinAt

/-- Derivative formula for `Real.logMeanOneInv` on `(1, ∞)`. -/
theorem deriv_logMeanOneInv {y : ℝ} (hy : 1 < y) :
    deriv logMeanOneInv y =
      (logMeanOneInv y * (logMeanOneInv y - 1)) / (y * (logMeanOneInv y - y)) :=
  (hasDerivAt_logMeanOneInv hy).deriv

/-- Strict positivity of the derivative of `Real.logMeanOneInv` on `(1, ∞)`. -/
theorem deriv_logMeanOneInv_pos {y : ℝ} (hy : 1 < y) : 0 < deriv logMeanOneInv y := by
  rw [deriv_logMeanOneInv hy]
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hx0 : 0 < logMeanOneInv y := logMeanOneInv_pos y
  have hx1 : 0 < logMeanOneInv y - 1 := sub_pos.mpr (one_lt_logMeanOneInv hy)
  have hxy : 0 < logMeanOneInv y - y := sub_pos.mpr (id_lt_logMeanOneInv hy)
  exact div_pos (mul_pos hx0 hx1) (mul_pos hy0 hxy)

/-- Divergence to `+∞`: `Real.logMeanOneInv y → +∞` as `y → +∞`. -/
theorem tendsto_logMeanOneInv_atTop :
    Filter.Tendsto logMeanOneInv Filter.atTop Filter.atTop := by
  have hlin : Tendsto (fun y : ℝ ↦ 2 * y + (-1)) atTop atTop :=
    (tendsto_id.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  linarith [two_mul_sub_one_le_logMeanOneInv hy]

/-! ### Chatzigeorgiou's (2013) two-sided approximations and benchmark witnesses -/

/-- Chatzigeorgiou's parametric approximation family for the unit logarithmic mean inverse:
`chatzigeorgiouApprox c y = y * (1 + √2 * √(1 / y + log y - 1) + c * (1 / y + log y - 1))`. -/
noncomputable def chatzigeorgiouApprox (c y : ℝ) : ℝ :=
  y * (1 + √2 * √(1 / y + Real.log y - 1) + c * (1 / y + Real.log y - 1))

/-- Definitional unfolding of `Real.chatzigeorgiouApprox`. -/
theorem chatzigeorgiouApprox_def (c y : ℝ) :
    chatzigeorgiouApprox c y =
      y * (1 + √2 * √(1 / y + Real.log y - 1) + c * (1 / y + Real.log y - 1)) :=
  rfl

@[simp]
theorem chatzigeorgiouApprox_one (c : ℝ) : chatzigeorgiouApprox c 1 = 1 := by
  simp [chatzigeorgiouApprox]

/-- Strict monotonicity of `Real.chatzigeorgiouApprox c y` in the parameter `c` for `1 < y`. -/
theorem chatzigeorgiouApprox_lt_chatzigeorgiouApprox {c₁ c₂ y : ℝ} (hc : c₁ < c₂) (hy : 1 < y) :
    chatzigeorgiouApprox c₁ y < chatzigeorgiouApprox c₂ y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hdelta : 0 < 1 / y + log y - 1 := by
    linarith [one_sub_one_div_lt_log_of_one_lt hy]
  have hdiff : chatzigeorgiouApprox c₂ y - chatzigeorgiouApprox c₁ y =
      y * (c₂ - c₁) * (1 / y + log y - 1) := by
    simp only [chatzigeorgiouApprox]
    ring
  have hpos : 0 < chatzigeorgiouApprox c₂ y - chatzigeorgiouApprox c₁ y := by
    rw [hdiff]
    exact mul_pos (mul_pos hy0 (sub_pos.mpr hc)) hdelta
  linarith

private lemma zero_le_log_add_sqrt_two_mul_add_two_thirds_sq {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ log (1 + √2 * u + (2 / 3) * u ^ 2) - √2 * u + (1 / 3) * u ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ log (1 + √2 * t + (2 / 3) * t ^ 2) - √2 * t + (1 / 3) * t ^ 2
  have hsqrt2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g (((4 / 9) * t ^ 3) / (1 + √2 * t + (2 / 3) * t ^ 2)) t := by
    intro t ht
    have hq_pos : 0 < 1 + √2 * t + (2 / 3) * t ^ 2 := by positivity
    have hq : HasDerivAt (fun s : ℝ ↦ 1 + √2 * s + (2 / 3) * s ^ 2)
        (√2 + (4 / 3) * t) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (√2))).add
        ((hasDerivAt_pow 2 t).const_mul (2 / 3))
      refine h1.congr_deriv ?_
      ring
    have hg0 : HasDerivAt g
        ((√2 + (4 / 3) * t) / (1 + √2 * t + (2 / 3) * t ^ 2) - √2 + (2 / 3) * t) t := by
      have h1 := ((hq.log hq_pos.ne').sub ((hasDerivAt_id t).const_mul (√2))).add
        ((hasDerivAt_pow 2 t).const_mul (1 / 3))
      refine h1.congr_deriv ?_
      ring
    refine hg0.congr_deriv ?_
    set q : ℝ := 1 + √2 * t + (2 / 3) * t ^ 2
    have hq0 : q ≠ 0 := hq_pos.ne'
    have hid1 : ((√2 + (4 / 3) * t) + (-√2 + (2 / 3) * t) * q) / q =
        (√2 + (4 / 3) * t) / q - √2 + (2 / 3) * t := by
      rw [add_div, mul_div_cancel_right₀ _ hq0]
      ring
    rw [← hid1]
    congr 1
    dsimp [q]
    calc
      (√2 + (4 / 3) * t) + (-√2 + (2 / 3) * t) * (1 + √2 * t + (2 / 3) * t ^ 2)
        = (4 / 9) * t ^ 3 + t * (2 - √2 * √2) := by ring
      _ = (4 / 9) * t ^ 3 := by rw [hsqrt2]; ring
  have hcont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.add
      (ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn)
      (continuous_const.mul (continuous_pow 2)).continuousOn
    refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (hg_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hg_deriv t ht.le).deriv]
      positivity
  have h0 : g 0 ≤ g u := hmono self_mem_Ici hu hu
  simpa [g] using h0

private lemma log_add_sqrt_two_mul_add_sq_le {u : ℝ} (hu : 0 ≤ u) :
    log (1 + √2 * u + u ^ 2) ≤ √2 * u := by
  have hpos : 0 < 1 + √2 * u + u ^ 2 := by positivity
  rw [log_le_iff_le_exp hpos]
  have hsum := sum_le_exp_of_nonneg (mul_nonneg (sqrt_nonneg 2) hu) 3
  have hsqrt2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hexpand : ∑ i ∈ Finset.range 3, (√2 * u) ^ i / (i.factorial : ℝ) =
      1 + √2 * u + u ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
    rw [mul_pow, hsqrt2]
    ring
  linarith

private lemma one_lt_chatzigeorgiouApprox_of_nonneg {c y : ℝ} (hc : 0 ≤ c) (hy : 1 < y) :
    1 < chatzigeorgiouApprox c y := by
  set u : ℝ := √(1 / y + log y - 1)
  have hdelta : 0 < 1 / y + log y - 1 := by linarith [one_sub_one_div_lt_log_of_one_lt hy]
  have hu_pos : 0 < u := sqrt_pos.mpr hdelta
  have hu_sq : u ^ 2 = 1 / y + log y - 1 := sq_sqrt hdelta.le
  have hP_gt : 1 < 1 + √2 * u + c * u ^ 2 := by
    have h1 : 0 < √2 * u := mul_pos (sqrt_pos.mpr zero_lt_two) hu_pos
    have h2 : 0 ≤ c * u ^ 2 := mul_nonneg hc (sq_nonneg u)
    linarith
  have hX_eq : chatzigeorgiouApprox c y = y * (1 + √2 * u + c * u ^ 2) := by
    simp only [chatzigeorgiouApprox, u, hu_sq]
  rw [hX_eq]
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hmul : 1 * 1 < y * (1 + √2 * u + c * u ^ 2) :=
    mul_lt_mul' hy.le hP_gt zero_le_one hy0
  linarith

private lemma mul_log_chatzigeorgiouApprox_sub_eq {c y : ℝ} (hc : 0 ≤ c) (hy : 1 < y) :
    let u := √(1 / y + log y - 1)
    y * log (chatzigeorgiouApprox c y) - (chatzigeorgiouApprox c y - 1) =
      y * (log (1 + √2 * u + c * u ^ 2) - √2 * u + (1 - c) * u ^ 2) := by
  intro u
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hdelta : 0 < 1 / y + log y - 1 := by linarith [one_sub_one_div_lt_log_of_one_lt hy]
  have hu_pos : 0 < u := sqrt_pos.mpr hdelta
  have hu_sq : u ^ 2 = 1 / y + log y - 1 := sq_sqrt hdelta.le
  have hP_pos : 0 < 1 + √2 * u + c * u ^ 2 := by positivity
  have hy_log : y * log y = y - 1 + y * u ^ 2 := by
    rw [hu_sq]
    field_simp [hy0.ne']
    ring
  have hX_eq : chatzigeorgiouApprox c y = y * (1 + √2 * u + c * u ^ 2) := by
    simp only [chatzigeorgiouApprox, u, hu_sq]
  rw [hX_eq, log_mul hy0.ne' hP_pos.ne']
  linarith

/-- Chatzigeorgiou's lower bound (`c = 2 / 3`): for every `1 < y`,
`Real.chatzigeorgiouApprox (2 / 3) y ≤ Real.logMeanOneInv y`. -/
theorem chatzigeorgiouApprox_le_logMeanOneInv {y : ℝ} (hy : 1 < y) :
    chatzigeorgiouApprox (2 / 3) y ≤ logMeanOneInv y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  set X : ℝ := chatzigeorgiouApprox (2 / 3) y
  have hX_gt : 1 < X := one_lt_chatzigeorgiouApprox_of_nonneg (by norm_num) hy
  have hX0 : 0 < X := zero_lt_one.trans hX_gt
  have hlogX_pos : 0 < log X := log_pos hX_gt
  set u : ℝ := √(1 / y + log y - 1)
  have hu_nonneg : 0 ≤ u := sqrt_nonneg _
  have hid := mul_log_chatzigeorgiouApprox_sub_eq (c := 2 / 3) (by norm_num) hy
  dsimp only at hid
  have hineq : 0 ≤ log (1 + √2 * u + (2 / 3) * u ^ 2) - √2 * u + (1 / 3) * u ^ 2 :=
    zero_le_log_add_sqrt_two_mul_add_two_thirds_sq hu_nonneg
  have hsub_nonneg : 0 ≤ y * log X - (X - 1) := by
    rw [hid]
    have hcoeff : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [hcoeff]
    exact mul_nonneg hy0.le hineq
  have hlm_le : logMean X 1 ≤ y := by
    rw [logMean_one_left hX_gt.ne', div_le_iff₀ hlogX_pos]
    linarith
  rw [← logMean_logMeanOneInv hy.le] at hlm_le
  exact (strictMonoOn_logMean_left zero_lt_one).le_iff_le hX0 (logMeanOneInv_pos y) |>.mp hlm_le

/-- Chatzigeorgiou's upper bound (`c = 1`): for every `1 < y`,
`Real.logMeanOneInv y ≤ Real.chatzigeorgiouApprox 1 y`. -/
theorem logMeanOneInv_le_chatzigeorgiouApprox {y : ℝ} (hy : 1 < y) :
    logMeanOneInv y ≤ chatzigeorgiouApprox 1 y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  set X : ℝ := chatzigeorgiouApprox 1 y
  have hX_gt : 1 < X := one_lt_chatzigeorgiouApprox_of_nonneg zero_le_one hy
  have hX0 : 0 < X := zero_lt_one.trans hX_gt
  have hlogX_pos : 0 < log X := log_pos hX_gt
  set u : ℝ := √(1 / y + log y - 1)
  have hu_nonneg : 0 ≤ u := sqrt_nonneg _
  have hid := mul_log_chatzigeorgiouApprox_sub_eq (c := 1) zero_le_one hy
  dsimp only at hid
  have hineq : log (1 + √2 * u + 1 * u ^ 2) - √2 * u + (1 - 1) * u ^ 2 ≤ 0 := by
    simpa using sub_nonpos.mpr (log_add_sqrt_two_mul_add_sq_le hu_nonneg)
  have hsub_nonpos : y * log X - (X - 1) ≤ 0 := by
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hy0.le hineq
  have hle_lm : y ≤ logMean X 1 := by
    rw [logMean_one_left hX_gt.ne', le_div_iff₀ hlogX_pos]
    linarith
  rw [← logMean_logMeanOneInv hy.le] at hle_lm
  exact (strictMonoOn_logMean_left zero_lt_one).le_iff_le (logMeanOneInv_pos y) hX0 |>.mp hle_lm

/-- Chatzigeorgiou's lower bound (`c = 2 / 3`) extended to `[1, ∞)`: for every `1 ≤ y`,
`Real.chatzigeorgiouApprox (2 / 3) y ≤ Real.logMeanOneInv y`. -/
theorem chatzigeorgiouApprox_le_logMeanOneInv_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    chatzigeorgiouApprox (2 / 3) y ≤ logMeanOneInv y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · exact chatzigeorgiouApprox_le_logMeanOneInv hlt

/-- Chatzigeorgiou's upper bound (`c = 1`) extended to `[1, ∞)`: for every `1 ≤ y`,
`Real.logMeanOneInv y ≤ Real.chatzigeorgiouApprox 1 y`. -/
theorem logMeanOneInv_le_chatzigeorgiouApprox_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    logMeanOneInv y ≤ chatzigeorgiouApprox 1 y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · exact logMeanOneInv_le_chatzigeorgiouApprox hlt

/-- Strict lower-parameter separation for `1 < y`: for every `c < 2 / 3`,
`Real.chatzigeorgiouApprox c y < Real.logMeanOneInv y`. -/
theorem chatzigeorgiouApprox_lt_logMeanOneInv_of_lt {c y : ℝ} (hc : c < 2 / 3) (hy : 1 < y) :
    chatzigeorgiouApprox c y < logMeanOneInv y :=
  (chatzigeorgiouApprox_lt_chatzigeorgiouApprox hc hy).trans_le
    (chatzigeorgiouApprox_le_logMeanOneInv hy)

/-- Strict upper-parameter separation for `1 < y`: for every `1 < c`,
`Real.logMeanOneInv y < Real.chatzigeorgiouApprox c y`. -/
theorem logMeanOneInv_lt_chatzigeorgiouApprox_of_one_lt {c y : ℝ} (hc : 1 < c) (hy : 1 < y) :
    logMeanOneInv y < chatzigeorgiouApprox c y :=
  (logMeanOneInv_le_chatzigeorgiouApprox hy).trans_lt
    (chatzigeorgiouApprox_lt_chatzigeorgiouApprox hc hy)

/-! ### Benchmark evaluations and parameter sharpness at `y = 2` -/

/-- Benchmark lower bound at `y = 2`: `chatzigeorgiouApprox (2 / 3) 2 ≤ logMeanOneInv 2`. -/
theorem chatzigeorgiouApprox_two_thirds_le_logMeanOneInv_two :
    chatzigeorgiouApprox (2 / 3) 2 ≤ logMeanOneInv 2 :=
  chatzigeorgiouApprox_le_logMeanOneInv one_lt_two

/-- Benchmark upper bound at `y = 2`: `logMeanOneInv 2 ≤ chatzigeorgiouApprox 1 2`. -/
theorem logMeanOneInv_two_le_chatzigeorgiouApprox_one_two :
    logMeanOneInv 2 ≤ chatzigeorgiouApprox 1 2 :=
  logMeanOneInv_le_chatzigeorgiouApprox one_lt_two

/-- Parameter sharpness witness at `y = 2` for `c = 0 < 2 / 3`:
`chatzigeorgiouApprox 0 2 < logMeanOneInv 2`. -/
theorem chatzigeorgiouApprox_zero_two_lt_logMeanOneInv_two :
    chatzigeorgiouApprox 0 2 < logMeanOneInv 2 :=
  chatzigeorgiouApprox_lt_logMeanOneInv_of_lt (by norm_num) one_lt_two

/-- Parameter sharpness witness at `y = 2` for `c = 2 > 1`:
`logMeanOneInv 2 < chatzigeorgiouApprox 2 2`. -/
theorem logMeanOneInv_two_lt_chatzigeorgiouApprox_two_two :
    logMeanOneInv 2 < chatzigeorgiouApprox 2 2 :=
  logMeanOneInv_lt_chatzigeorgiouApprox_of_one_lt one_lt_two one_lt_two

/-- Quantitative numerical enclosure at `y = 2`: `7 / 2 < logMeanOneInv 2 < 91 / 25`. -/
theorem logMeanOneInv_two_bounds :
    (7 / 2 : ℝ) < logMeanOneInv 2 ∧ logMeanOneInv 2 < 91 / 25 := by
  set d : ℝ := (1 : ℝ) / 2 + log 2 - 1
  have hlog1 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hlog2 : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9
  norm_num at hlog1 hlog2
  have hd_gt : (1931471803 / 10000000000 : ℝ) < d := by
    dsimp [d]
    linarith
  have hd_lt : d < 1931471808 / 10000000000 := by
    dsimp [d]
    linarith
  have hu_gt : (439485 / 1000000 : ℝ) < √d :=
    lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hu_lt : √d < 4395 / 10000 :=
    (sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)
  have hsqrt2_gt : (14142135 / 10000000 : ℝ) < √2 :=
    lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : √2 < 1414214 / 1000000 :=
    (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hprod_gt : (14142135 / 10000000 : ℝ) * (439485 / 1000000) < √2 * √d :=
    mul_lt_mul' hsqrt2_gt.le hu_gt (by norm_num) (sqrt_pos.mpr zero_lt_two)
  have hprod_lt : √2 * √d < (1414214 / 1000000) * (4395 / 10000) :=
    mul_lt_mul'' hsqrt2_lt hu_lt (sqrt_nonneg 2) (sqrt_nonneg d)
  have hlower : (7 / 2 : ℝ) < chatzigeorgiouApprox (2 / 3) 2 := by
    rw [chatzigeorgiouApprox_def]
    change (7 / 2 : ℝ) < 2 * (1 + √2 * √d + 2 / 3 * d)
    linarith
  have hupper : chatzigeorgiouApprox 1 2 < 91 / 25 := by
    rw [chatzigeorgiouApprox_def]
    change 2 * (1 + √2 * √d + 1 * d) < 91 / 25
    linarith
  exact ⟨hlower.trans_le chatzigeorgiouApprox_two_thirds_le_logMeanOneInv_two,
    logMeanOneInv_two_le_chatzigeorgiouApprox_one_two.trans_lt hupper⟩

end Real
