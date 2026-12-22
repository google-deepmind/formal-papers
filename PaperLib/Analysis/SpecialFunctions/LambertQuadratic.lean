module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic-Quadratic Lambert Roots and Weighted Log-Integral Bounds

This module extends the lower real Lambert $W$ branch `Real.lambertWNeg` (from
`PaperLib.Analysis.SpecialFunctions.LambertWBranches`) and principal branch `Real.lambertW`
with:

1. Small-argument asymptotics $W_{-1}(-x) / \ln x \to 1$ as $x \to 0^+$ and
   $W_0(x) = x + o(x)$ as $x \to 0$.
2. Complete classification, strict ordering, and asymptotic expansions of the three positive
   solutions $\theta_1(\varepsilon), \theta_2(\varepsilon), \theta_3(\varepsilon)$ to
   $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$.
3. The weighted logarithmic integral estimate
   $\int_0^a u^{-p} \sqrt{-\ln u}\,du \le c(p, a_0) a^{1 - p} \sqrt{-\ln a}$ for $p < 1$ and
   $0 < a \le a_0 < 1$, together with a sharpness witness showing uniformity fails over $(0, 1)$.

## Main declarations

* `Real.lambertWNeg_neg_add_log_eq_log`, `Real.tendsto_lambertWNeg_neg_div_log`,
  `Real.tendsto_lambertW_div_id_nhds_zero`, `Real.isLittleO_lambertW_sub_id_nhds_zero`:
  small-argument asymptotics of $W_{-1}$ and $W_0$.
* `Real.lambertThetaSmall`, `Real.lambertThetaMid`, `Real.lambertThetaLarge`,
  `Real.lambertThetaSmall_def`, `Real.lambertThetaMid_def`, `Real.lambertThetaLarge_def`,
  `Real.lambertThetaSmall_pos`, `Real.lambertThetaMid_pos`, `Real.lambertThetaLarge_pos`,
  `Real.lambertThetaMid_zero`, `Real.lambertThetaLarge_zero`,
  `Real.lambertThetaSmall_order`, `Real.lambertThetaSmall_sq_mul_abs_log`,
  `Real.lambertThetaMid_sq_mul_abs_log`, `Real.lambertThetaLarge_sq_mul_abs_log`,
  `Real.eq_lambertTheta_of_sq_mul_abs_log_eq`, `Real.isLittleO_lambertThetaSmall_sq_sub`,
  `Real.isLittleO_lambertThetaMid_sub`, `Real.isLittleO_lambertThetaLarge_sub`,
  `Real.lambertThetaSmall_one_fourth_lt`: complete root classification, asymptotics, and concrete
  witness for $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$.
* `Real.intervalIntegrable_rpow_mul_sqrt_neg_log`, `Real.integral_rpow_mul_sqrt_neg_log_le`,
  `Real.not_exists_uniform_integral_rpow_mul_sqrt_neg_log`: weighted logarithmic integral bound on
  $(0, a_0]$ and sharpness witness on $(0, 1)$.

## References

* Marco Carfagnini, *A note on small probabilities for spherical random fields at a critical
  regime*, arXiv:2508.08562 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Real

/-! ### Small-argument asymptotics of `lambertWNeg` and `lambertW` -/

private lemma exp_lambertWNeg_eq {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    exp (lambertWNeg x) = x / lambertWNeg x := by
  have hW : lambertWNeg x ≠ 0 := by linarith [lambertWNeg_le_neg_one hx₁ hx₂]
  exact eq_div_of_mul_eq hW (by rw [mul_comm]; exact lambertWNeg_mul_exp hx₁ hx₂)

/-- Logarithmic identity for $W_{-1}$: for every $x \in (0, e^{-1}]$,
$W_{-1}(-x) + \ln(-W_{-1}(-x)) = \ln x$. -/
theorem lambertWNeg_neg_add_log_eq_log {x : ℝ} (hx0 : 0 < x) (hxe : x ≤ exp (-1)) :
    lambertWNeg (-x) + log (-lambertWNeg (-x)) = log x := by
  have hx₁ : -exp (-1) ≤ -x := neg_le_neg hxe
  have hx₂ : -x < 0 := neg_lt_zero.mpr hx0
  have hW_neg : lambertWNeg (-x) ≤ -1 := lambertWNeg_le_neg_one hx₁ hx₂
  have hpos : 0 < -lambertWNeg (-x) := by linarith
  have hexp : exp (lambertWNeg (-x)) = (-x) / lambertWNeg (-x) :=
    exp_lambertWNeg_eq hx₁ hx₂
  have hdiv : (-x) / lambertWNeg (-x) = x / (-lambertWNeg (-x)) := by ring
  rw [hdiv] at hexp
  have hlog := congrArg log hexp
  rw [log_exp, log_div hx0.ne' hpos.ne'] at hlog
  linarith

/-- Small-argument logarithmic asymptotic for $W_{-1}$:
$\lim_{x \to 0^+} \frac{W_{-1}(-x)}{\ln x} = 1$. -/
theorem tendsto_lambertWNeg_neg_div_log :
    Tendsto (fun x : ℝ ↦ lambertWNeg (-x) / log x) (𝓝[>] 0) (𝓝 1) := by
  have hU_atTop : Tendsto (fun x : ℝ ↦ -lambertWNeg (-x)) (𝓝[>] 0) atTop := by
    have hneg_map : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun x : ℝ ↦ -x) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
          (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
        rw [neg_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact neg_lt_zero.mpr hx
    exact tendsto_neg_atBot_atTop.comp (tendsto_lambertWNeg_nhdsLT_zero.comp hneg_map)
  have hlog_div : Tendsto (fun x : ℝ ↦ log (-lambertWNeg (-x)) / (-lambertWNeg (-x)))
      (𝓝[>] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hU_atTop
  have hinv_tendsto : Tendsto
      (fun x : ℝ ↦ (1 - log (-lambertWNeg (-x)) / (-lambertWNeg (-x)))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - log (-lambertWNeg (-x)) / (-lambertWNeg (-x)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlog_div
    simpa using h1.inv₀ one_ne_zero
  refine hinv_tendsto.congr' ?_
  have hev_mem : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 (exp (-1)) :=
    Ioo_mem_nhdsGT (exp_pos (-1))
  filter_upwards [hev_mem] with x hx
  have hW_lt : lambertWNeg (-x) ≤ -1 :=
    lambertWNeg_le_neg_one (neg_le_neg hx.2.le) (neg_lt_zero.mpr hx.1)
  have hW_ne : lambertWNeg (-x) ≠ 0 := by linarith
  have hlogx : log x =
      lambertWNeg (-x) * (1 - log (-lambertWNeg (-x)) / (-lambertWNeg (-x))) := by
    rw [← lambertWNeg_neg_add_log_eq_log hx.1 hx.2.le]
    field_simp [hW_ne]
    ring
  rw [hlogx, div_mul_cancel_left₀ hW_ne]

/-- Small-argument linear ratio limit for the principal branch $W_0$:
$\lim_{x \to 0, x \ne 0} W_0(x) / x = 1$. -/
theorem tendsto_lambertW_div_id_nhds_zero :
    Tendsto (fun x : ℝ ↦ lambertW x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv := hasDerivAt_lambertW (x := (0 : ℝ)) (neg_lt_zero.mpr (exp_pos (-1)))
  rw [lambertW_zero, neg_zero, exp_zero, add_zero, div_one] at hderiv
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [slope_def_field, lambertW_zero]

/-- Small-argument linear asymptotic expansion for $W_0$: $W_0(x) - x = o(x)$ as $x \to 0$. -/
theorem isLittleO_lambertW_sub_id_nhds_zero :
    (fun x : ℝ ↦ lambertW x - x) =o[𝓝 0] id := by
  have h := hasDerivAt_lambertW (x := (0 : ℝ)) (neg_lt_zero.mpr (exp_pos (-1)))
  rw [lambertW_zero, neg_zero, exp_zero, add_zero, div_one] at h
  simpa [Function.id_def] using h.isLittleO

/-! ### Exact roots of `θ ^ 2 * |log θ| = ε ^ 2` -/

/-- Smallest positive solution $\theta_1(\varepsilon) = \exp(\frac{1}{2} W_{-1}(-2\varepsilon^2))$
to $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$. -/
def lambertThetaSmall (ε : ℝ) : ℝ :=
  exp (lambertWNeg (-2 * ε ^ 2) / 2)

/-- Definitional unfolding of `Real.lambertThetaSmall`. -/
theorem lambertThetaSmall_def (ε : ℝ) :
    lambertThetaSmall ε = exp (lambertWNeg (-2 * ε ^ 2) / 2) := by rfl

/-- Middle positive solution $\theta_2(\varepsilon) = \exp(\frac{1}{2} W_0(-2\varepsilon^2))$
to $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$. -/
def lambertThetaMid (ε : ℝ) : ℝ :=
  exp (lambertW (-2 * ε ^ 2) / 2)

/-- Definitional unfolding of `Real.lambertThetaMid`. -/
theorem lambertThetaMid_def (ε : ℝ) :
    lambertThetaMid ε = exp (lambertW (-2 * ε ^ 2) / 2) := by rfl

/-- Largest positive solution $\theta_3(\varepsilon) = \exp(\frac{1}{2} W_0(2\varepsilon^2))$
to $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$. -/
def lambertThetaLarge (ε : ℝ) : ℝ :=
  exp (lambertW (2 * ε ^ 2) / 2)

/-- Definitional unfolding of `Real.lambertThetaLarge`. -/
theorem lambertThetaLarge_def (ε : ℝ) :
    lambertThetaLarge ε = exp (lambertW (2 * ε ^ 2) / 2) := by rfl

/-- Positivity of $\theta_1(\varepsilon)$. -/
@[simp] theorem lambertThetaSmall_pos (ε : ℝ) : 0 < lambertThetaSmall ε := by
  rw [lambertThetaSmall_def]; exact exp_pos _

/-- Positivity of $\theta_2(\varepsilon)$. -/
@[simp] theorem lambertThetaMid_pos (ε : ℝ) : 0 < lambertThetaMid ε := by
  rw [lambertThetaMid_def]; exact exp_pos _

/-- Positivity of $\theta_3(\varepsilon)$. -/
@[simp] theorem lambertThetaLarge_pos (ε : ℝ) : 0 < lambertThetaLarge ε := by
  rw [lambertThetaLarge_def]; exact exp_pos _

/-- Value of $\theta_2$ at $\varepsilon = 0$: $\theta_2(0) = 1$. -/
@[simp] theorem lambertThetaMid_zero : lambertThetaMid 0 = 1 := by
  simp [lambertThetaMid_def, lambertW_zero]

/-- Value of $\theta_3$ at $\varepsilon = 0$: $\theta_3(0) = 1$. -/
@[simp] theorem lambertThetaLarge_zero : lambertThetaLarge 0 = 1 := by
  simp [lambertThetaLarge_def, lambertW_zero]

/-- Ordering of the three roots for $0 < 2\varepsilon^2 < e^{-1}$:
$0 < \theta_1(\varepsilon) < e^{-1/2} < \theta_2(\varepsilon) < 1 < \theta_3(\varepsilon)$. -/
theorem lambertThetaSmall_order {ε : ℝ} (hε : 0 < ε) (hbd : 2 * ε ^ 2 < exp (-1)) :
    0 < lambertThetaSmall ε ∧ lambertThetaSmall ε < exp (-1 / 2) ∧
      exp (-1 / 2) < lambertThetaMid ε ∧ lambertThetaMid ε < 1 ∧
      1 < lambertThetaLarge ε := by
  have h2ε : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε)
  have hx₁ : -exp (-1) < -2 * ε ^ 2 := by linarith
  have hx₂ : -2 * ε ^ 2 < 0 := by linarith
  have h1 : lambertWNeg (-2 * ε ^ 2) < -1 := lambertWNeg_lt_neg_one hx₁ hx₂
  have h2_lo : -1 < lambertW (-2 * ε ^ 2) := lambertW_neg_one_lt hx₁
  have h2_hi : lambertW (-2 * ε ^ 2) < 0 := by
    rw [← lambertW_zero]
    exact lambertW_strictMonoOn hx₁.le (neg_lt_zero.mpr (exp_pos (-1))).le hx₂
  have h3 : 0 < lambertW (2 * ε ^ 2) := lambertW_pos h2ε
  refine ⟨exp_pos _, ?_, ?_, ?_, ?_⟩
  · rw [lambertThetaSmall_def, show (-1 / 2 : ℝ) = (-1) / 2 by ring, exp_lt_exp]
    linarith
  · rw [lambertThetaMid_def, show (-1 / 2 : ℝ) = (-1) / 2 by ring, exp_lt_exp]
    linarith
  · rw [lambertThetaMid_def, exp_lt_one_iff]
    linarith
  · rw [lambertThetaLarge_def, one_lt_exp_iff]
    linarith

private lemma sq_mul_abs_log_eq_iff_branch {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    θ ^ 2 * |log θ| = ε ^ 2 ↔
      (θ < 1 ∧ (2 * log θ) * exp (2 * log θ) = -2 * ε ^ 2) ∨
      (1 < θ ∧ (2 * log θ) * exp (2 * log θ) = 2 * ε ^ 2) := by
  have hexp : exp (2 * log θ) = θ ^ 2 := by
    rw [mul_comm, exp_mul, exp_log hθ, rpow_two]
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hlog_neg : log θ < 0 := log_neg hθ hlt
    have habs : |log θ| = -log θ := abs_of_neg hlog_neg
    refine ⟨fun h ↦ Or.inl ⟨hlt, ?_⟩, fun h ↦ ?_⟩
    · rw [habs] at h
      rw [hexp]
      linarith
    · rcases h with ⟨_, heq⟩ | ⟨hgt, _⟩
      · rw [hexp] at heq
        rw [habs]
        linarith
      · linarith
  · simp [eq_comm, (pow_pos hε 2).ne']
  · have hlog_pos : 0 < log θ := log_pos hgt
    have habs : |log θ| = log θ := abs_of_pos hlog_pos
    refine ⟨fun h ↦ Or.inr ⟨hgt, ?_⟩, fun h ↦ ?_⟩
    · rw [habs] at h
      rw [hexp]
      linarith
    · rcases h with ⟨hlt, _⟩ | ⟨_, heq⟩
      · linarith
      · rw [hexp] at heq
        rw [habs]
        linarith

/-- The smallest root $\theta_1(\varepsilon)$ satisfies
$\theta_1(\varepsilon)^2 \lvert\ln \theta_1(\varepsilon)\rvert = \varepsilon^2$. -/
theorem lambertThetaSmall_sq_mul_abs_log {ε : ℝ} (hε : 0 < ε) (hbd : 2 * ε ^ 2 ≤ exp (-1)) :
    lambertThetaSmall ε ^ 2 * |log (lambertThetaSmall ε)| = ε ^ 2 := by
  have h2ε : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε)
  have hx₁ : -exp (-1) ≤ -2 * ε ^ 2 := by linarith
  have hx₂ : -2 * ε ^ 2 < 0 := by linarith
  have hθ : 0 < lambertThetaSmall ε := exp_pos _
  have hlt1 : lambertThetaSmall ε < 1 := by
    rw [lambertThetaSmall_def, exp_lt_one_iff]
    linarith [lambertWNeg_le_neg_one hx₁ hx₂]
  refine (sq_mul_abs_log_eq_iff_branch hθ hε).mpr (Or.inl ⟨hlt1, ?_⟩)
  rw [lambertThetaSmall_def, log_exp, show 2 * (lambertWNeg (-2 * ε ^ 2) / 2) =
    lambertWNeg (-2 * ε ^ 2) by ring]
  exact lambertWNeg_mul_exp hx₁ hx₂

/-- The middle root $\theta_2(\varepsilon)$ satisfies
$\theta_2(\varepsilon)^2 \lvert\ln \theta_2(\varepsilon)\rvert = \varepsilon^2$. -/
theorem lambertThetaMid_sq_mul_abs_log {ε : ℝ} (hε : 0 < ε) (hbd : 2 * ε ^ 2 ≤ exp (-1)) :
    lambertThetaMid ε ^ 2 * |log (lambertThetaMid ε)| = ε ^ 2 := by
  have h2ε : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε)
  have hge : -exp (-1) ≤ -2 * ε ^ 2 := by linarith
  have hneg : -2 * ε ^ 2 < 0 := by linarith
  have hθ : 0 < lambertThetaMid ε := exp_pos _
  have hW_neg : lambertW (-2 * ε ^ 2) < 0 := by
    rw [← lambertW_zero]
    exact lambertW_strictMonoOn hge (neg_lt_zero.mpr (exp_pos (-1))).le hneg
  have hlt1 : lambertThetaMid ε < 1 := by
    rw [lambertThetaMid_def, exp_lt_one_iff]
    linarith
  refine (sq_mul_abs_log_eq_iff_branch hθ hε).mpr (Or.inl ⟨hlt1, ?_⟩)
  rw [lambertThetaMid_def, log_exp, show 2 * (lambertW (-2 * ε ^ 2) / 2) =
    lambertW (-2 * ε ^ 2) by ring]
  exact lambertW_mul_exp hge

/-- The largest root $\theta_3(\varepsilon)$ satisfies
$\theta_3(\varepsilon)^2 \lvert\ln \theta_3(\varepsilon)\rvert = \varepsilon^2$. -/
theorem lambertThetaLarge_sq_mul_abs_log {ε : ℝ} (hε : 0 < ε) :
    lambertThetaLarge ε ^ 2 * |log (lambertThetaLarge ε)| = ε ^ 2 := by
  have hpos : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε)
  have hge : -exp (-1) ≤ 2 * ε ^ 2 := (neg_lt_zero.mpr (exp_pos (-1))).le.trans hpos.le
  have hθ : 0 < lambertThetaLarge ε := exp_pos _
  have hW_pos : 0 < lambertW (2 * ε ^ 2) := lambertW_pos hpos
  have hgt1 : 1 < lambertThetaLarge ε := by
    rw [lambertThetaLarge_def, one_lt_exp_iff]
    linarith
  refine (sq_mul_abs_log_eq_iff_branch hθ hε).mpr (Or.inr ⟨hgt1, ?_⟩)
  rw [lambertThetaLarge_def, log_exp, show 2 * (lambertW (2 * ε ^ 2) / 2) =
    lambertW (2 * ε ^ 2) by ring]
  exact lambertW_mul_exp hge

/-- Exhaustive 3-root classification for $\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$ on
$(0, \infty)$: for $0 < 2\varepsilon^2 \le e^{-1}$, any $\theta > 0$ solving
$\theta^2 \lvert\ln \theta\rvert = \varepsilon^2$ equals $\theta_1(\varepsilon)$,
$\theta_2(\varepsilon)$, or $\theta_3(\varepsilon)$. -/
theorem eq_lambertTheta_of_sq_mul_abs_log_eq {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hbd : 2 * ε ^ 2 ≤ exp (-1)) (heq : θ ^ 2 * |log θ| = ε ^ 2) :
    θ = lambertThetaSmall ε ∨ θ = lambertThetaMid ε ∨ θ = lambertThetaLarge ε := by
  have h2ε : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε)
  rcases (sq_mul_abs_log_eq_iff_branch hθ hε).mp heq with ⟨_, hw⟩ | ⟨_, hw⟩
  · have hx₁ : -exp (-1) ≤ -2 * ε ^ 2 := by linarith
    have hx₂ : -2 * ε ^ 2 < 0 := by linarith
    rcases le_or_gt (2 * log θ) (-1) with hle | hgt
    · left
      have hW := (lambertWNeg_eq_iff hx₁ hx₂ hle).mpr hw
      rw [lambertThetaSmall_def, hW, mul_div_cancel_left₀ _ two_ne_zero, exp_log hθ]
    · right; left
      have hW := (lambertW_eq_iff hx₁ hgt.le).mpr hw
      rw [lambertThetaMid_def, hW, mul_div_cancel_left₀ _ two_ne_zero, exp_log hθ]
  · right; right
    have hge : -exp (-1) ≤ 2 * ε ^ 2 :=
      (neg_lt_zero.mpr (exp_pos (-1))).le.trans h2ε.le
    have hpos_w : -1 ≤ 2 * log θ := by
      have h2 : 0 ≤ 2 * log θ := by
        by_contra hneg
        push Not at hneg
        have : (2 * log θ) * exp (2 * log θ) < 0 := mul_neg_of_neg_of_pos hneg (exp_pos _)
        linarith
      linarith
    have hW := (lambertW_eq_iff hge hpos_w).mpr hw
    rw [lambertThetaLarge_def, hW, mul_div_cancel_left₀ _ two_ne_zero, exp_log hθ]

private lemma thetaSmall_ratio_alg {e W L1 L2 : ℝ} (he : e ≠ 0) (hW : W ≠ 0)
    (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0) :
    (((-2 * e ^ 2) / W) - 2 * e ^ 2 / (-L2)) / (e ^ 2 / (-L1)) =
      (2 * (-L1) / (-L2)) * (L2 / W - 1) := by
  field_simp [he, hW, hL1, hL2]
  ring

/-- Asymptotic expansion of $\theta_1(\varepsilon)^2$ as $\varepsilon \to 0^+$:
$\theta_1(\varepsilon)^2 - \frac{2\varepsilon^2}{\lvert\ln(2\varepsilon^2)\rvert} =
o\bigl(\frac{\varepsilon^2}{\lvert\ln \varepsilon\rvert}\bigr)$. -/
theorem isLittleO_lambertThetaSmall_sq_sub :
    (fun ε : ℝ ↦ lambertThetaSmall ε ^ 2 - 2 * ε ^ 2 / |log (2 * ε ^ 2)|) =o[𝓝[>] 0]
      (fun ε : ℝ ↦ ε ^ 2 / |log ε|) := by
  have h2eps : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun ε : ℝ ↦ 2 * ε ^ 2 := by fun_prop
      have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (2 * (0 : ℝ) ^ 2)) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [sq, mul_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos zero_lt_two (sq_pos_of_pos hε)
  have hratio_W : Tendsto (fun ε : ℝ ↦ log (2 * ε ^ 2) / lambertWNeg (-2 * ε ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_lambertWNeg_neg_div_log.comp h2eps).inv₀ one_ne_zero
    simpa [inv_div] using h1
  have hratio_log : Tendsto (fun ε : ℝ ↦ 2 * |log ε| / |log (2 * ε ^ 2)|) (𝓝[>] 0) (𝓝 1) := by
    have hlog_neg : Tendsto log (𝓝[>] 0) atBot := tendsto_log_nhdsGT_zero
    have hlog_inv : Tendsto (fun ε : ℝ ↦ (log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp hlog_neg
    have hsum : Tendsto (fun ε : ℝ ↦ 2 + log 2 * (log ε)⁻¹) (𝓝[>] 0) (𝓝 2) := by
      simpa using tendsto_const_nhds.add (hlog_inv.const_mul (log 2))
    have hinv : Tendsto (fun ε : ℝ ↦ 2 / (2 + log 2 * (log ε)⁻¹)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ε : ℝ ↦ 2 * (2 + log 2 * (log ε)⁻¹)⁻¹)
          (𝓝[>] 0) (𝓝 (2 * (2 : ℝ)⁻¹)) :=
        (hsum.inv₀ (by norm_num)).const_mul 2
      rw [show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num] at h1
      simpa [div_eq_mul_inv] using h1
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith [hε.2]
    have h2ε0 : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε0)
    have h2ε1 : 2 * ε ^ 2 < 1 := by nlinarith [hε0, hε.2]
    have hlog1 : log ε < 0 := log_neg hε0 hε1
    have hlog2 : log (2 * ε ^ 2) < 0 := log_neg h2ε0 h2ε1
    have hlog2_eq : log (2 * ε ^ 2) = log 2 + 2 * log ε := by
      rw [log_mul two_ne_zero (sq_pos_of_pos hε0).ne', log_pow]; norm_num
    have hlog2_add : log 2 + 2 * log ε ≠ 0 := hlog2_eq ▸ hlog2.ne
    have heq : 2 + log 2 * (log ε)⁻¹ = (log 2 + 2 * log ε) / log ε := by
      rw [add_div, mul_div_cancel_right₀ _ hlog1.ne, div_eq_mul_inv]
      ring
    rw [abs_of_neg hlog1, abs_of_neg hlog2, hlog2_eq, heq]
    field_simp [hlog1.ne, hlog2_add]
  have hquot_zero : Tendsto
      (fun ε : ℝ ↦ (lambertThetaSmall ε ^ 2 - 2 * ε ^ 2 / |log (2 * ε ^ 2)|) /
        (ε ^ 2 / |log ε|))
      (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun ε : ℝ ↦
        (2 * |log ε| / |log (2 * ε ^ 2)|) *
          (log (2 * ε ^ 2) / lambertWNeg (-2 * ε ^ 2) - 1)) (𝓝[>] 0) (𝓝 (1 * (1 - 1))) :=
      hratio_log.mul (hratio_W.sub tendsto_const_nhds)
    rw [sub_self, mul_zero] at hprod
    refine hprod.congr' ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (Real.sqrt (exp (-1) / 2)) :=
      Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (by positivity))
    filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε hε_half
    have hε0 : 0 < ε := hε.1
    have h2ε0 : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε0)
    have h2ε2 : 2 * ε ^ 2 < exp (-1) := by
      have hsq : ε ^ 2 < (Real.sqrt (exp (-1) / 2)) ^ 2 :=
        pow_lt_pow_left₀ hε.2 hε0.le (by norm_num)
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hx₁ : -exp (-1) ≤ -2 * ε ^ 2 := by linarith
    have hx₂ : -2 * ε ^ 2 < 0 := by linarith
    have hW_neg : lambertWNeg (-2 * ε ^ 2) ≤ -1 := lambertWNeg_le_neg_one hx₁ hx₂
    have hW_ne : lambertWNeg (-2 * ε ^ 2) ≠ 0 := by linarith
    have h2ε1 : 2 * ε ^ 2 < 1 := by nlinarith [hε_half.1, hε_half.2]
    have hlog2 : log (2 * ε ^ 2) < 0 := log_neg h2ε0 h2ε1
    have hlog1 : log ε < 0 := log_neg hε0 (by linarith [hε_half.2])
    have hthsq : lambertThetaSmall ε ^ 2 = (-2 * ε ^ 2) / lambertWNeg (-2 * ε ^ 2) := by
      rw [lambertThetaSmall_def, ← exp_natCast_mul]
      simp only [Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact exp_lambertWNeg_eq hx₁ hx₂
    rw [hthsq, abs_of_neg hlog2, abs_of_neg hlog1]
    exact (thetaSmall_ratio_alg hε0.ne' hW_ne hlog1.ne hlog2.ne).symm
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa using hquot_zero
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε hzero
    exfalso
    have hlog_ne : log ε ≠ 0 := (log_neg hε.1 hε.2).ne
    have : ε ^ 2 / |log ε| ≠ 0 := div_ne_zero (pow_ne_zero 2 hε.1.ne') (abs_ne_zero.mpr hlog_ne)
    exact this hzero

private lemma isLittleO_exp_sub_one_add_nhds_zero :
    (fun y : ℝ ↦ exp y - (1 + y)) =o[𝓝 0] (fun y : ℝ ↦ y) := by
  have h := (hasDerivAt_exp (0 : ℝ)).isLittleO
  simp only [exp_zero, sub_zero, smul_eq_mul, mul_one] at h
  simpa [sub_add_eq_sub_sub] using h

private lemma isLittleO_lambertTheta_exp_aux {c : ℝ} :
    (fun ε : ℝ ↦ exp (lambertW (c * ε ^ 2) / 2) - (1 + (c / 2) * ε ^ 2)) =o[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hsq : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ ↦ c * ε ^ 2 := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ c * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 (c * (0 : ℝ) ^ 2)) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto
    simpa using h0
  have hW_o : (fun ε : ℝ ↦ lambertW (c * ε ^ 2) - c * ε ^ 2) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have h1 := isLittleO_lambertW_sub_id_nhds_zero.comp_tendsto hsq
    have h2 : (fun ε : ℝ ↦ c * ε ^ 2) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
      Asymptotics.isBigO_const_mul_self c _ (𝓝 0)
    exact h1.trans_isBigO h2
  have hhalf_o : (fun ε : ℝ ↦ lambertW (c * ε ^ 2) / 2 - (c / 2) * ε ^ 2) =o[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
    have h1 := hW_o.const_mul_left (1 / 2 : ℝ)
    convert h1 using 1
    ext ε; ring
  have hW_half_tendsto : Tendsto (fun ε : ℝ ↦ lambertW (c * ε ^ 2) / 2) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt lambertW 0 :=
      continuousAt_lambertW (neg_lt_zero.mpr (exp_pos (-1)))
    have hcomp := (hcont.tendsto.comp hsq).div_const 2
    simpa [lambertW_zero] using hcomp
  have hexp_o : (fun ε : ℝ ↦ exp (lambertW (c * ε ^ 2) / 2) -
      (1 + lambertW (c * ε ^ 2) / 2)) =o[𝓝 0] (fun ε : ℝ ↦ lambertW (c * ε ^ 2) / 2) :=
    isLittleO_exp_sub_one_add_nhds_zero.comp_tendsto hW_half_tendsto
  have hW_half_O : (fun ε : ℝ ↦ lambertW (c * ε ^ 2) / 2) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hadd := hhalf_o.isBigO.add (Asymptotics.isBigO_const_mul_self (c / 2) _ (𝓝 0))
    simpa [sub_add_cancel] using hadd
  have h1 := hexp_o.trans_isBigO hW_half_O
  have hsum := h1.add hhalf_o
  convert hsum using 1
  ext ε; ring

/-- Asymptotic expansion of $\theta_2(\varepsilon)$ as $\varepsilon \to 0^+$:
$\theta_2(\varepsilon) = 1 - \varepsilon^2 + o(\varepsilon^2)$. -/
theorem isLittleO_lambertThetaMid_sub :
    (fun ε : ℝ ↦ lambertThetaMid ε - (1 - ε ^ 2)) =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have h := (isLittleO_lambertTheta_exp_aux (c := -2)).mono (nhdsWithin_le_nhds (s := Ioi 0))
  convert h using 1
  ext ε; simp [lambertThetaMid_def]; ring

/-- Asymptotic expansion of $\theta_3(\varepsilon)$ as $\varepsilon \to 0^+$:
$\theta_3(\varepsilon) = 1 + \varepsilon^2 + o(\varepsilon^2)$. -/
theorem isLittleO_lambertThetaLarge_sub :
    (fun ε : ℝ ↦ lambertThetaLarge ε - (1 + ε ^ 2)) =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have h := (isLittleO_lambertTheta_exp_aux (c := 2)).mono (nhdsWithin_le_nhds (s := Ioi 0))
  convert h using 1
  ext ε; simp [lambertThetaLarge_def]

/-- Non-vacuity and separation witness at $\varepsilon = 1/4$:
$0 < \theta_1(1/4) < e^{-1/2} < \theta_2(1/4) < 1 < \theta_3(1/4)$ and
$\theta_1(1/4)^2 \lvert\ln \theta_1(1/4)\rvert = 1/16$. -/
theorem lambertThetaSmall_one_fourth_lt :
    0 < lambertThetaSmall (1 / 4) ∧ lambertThetaSmall (1 / 4) < exp (-1 / 2) ∧
      exp (-1 / 2) < lambertThetaMid (1 / 4) ∧ lambertThetaMid (1 / 4) < 1 ∧
      1 < lambertThetaLarge (1 / 4) ∧
      lambertThetaSmall (1 / 4) ^ 2 * |log (lambertThetaSmall (1 / 4))| = (1 / 4 : ℝ) ^ 2 := by
  have hbd : 2 * (1 / 4 : ℝ) ^ 2 < exp (-1) := by
    have hexp1 : exp 1 < 4 := lt_trans exp_one_lt_d9 (by norm_num)
    rw [exp_neg, inv_eq_one_div, lt_div_iff₀ (exp_pos 1)]
    linarith
  have hord := lambertThetaSmall_order (by norm_num : (0 : ℝ) < 1 / 4) hbd
  exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2,
    lambertThetaSmall_sq_mul_abs_log (by norm_num : (0 : ℝ) < 1 / 4) hbd.le⟩

/-! ### Weighted logarithmic integral bound on `(0, a₀]` and sharpness on `(0, 1)` -/

private lemma sqrt_neg_log_le_rpow {p u : ℝ} (hp : p < 1) (hu0 : 0 < u) :
    Real.sqrt (-log u) ≤ (1 - p) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 - p) / 2) := by
  have h1mp : 0 < 1 - p := by linarith
  have hlog : -log u ≤ (1 - p)⁻¹ * u ^ (-(1 - p)) := by
    have hy : 0 < u ^ (-(1 - p)) := rpow_pos_of_pos hu0 _
    have hlog_le := log_le_sub_one_of_pos hy
    rw [log_rpow hu0] at hlog_le
    have hle : -(1 - p) * log u ≤ u ^ (-(1 - p)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle h1mp.le
    rw [show -(1 - p) * log u / (1 - p) = -log u by field_simp [h1mp.ne'],
      div_eq_inv_mul] at hdiv
    exact hdiv
  calc Real.sqrt (-log u)
      ≤ Real.sqrt ((1 - p)⁻¹ * u ^ (-(1 - p))) := Real.sqrt_le_sqrt hlog
    _ = Real.sqrt (1 - p)⁻¹ * Real.sqrt (u ^ (-(1 - p))) := by
        rw [Real.sqrt_mul (inv_nonneg.mpr h1mp.le)]
    _ = (1 - p) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 - p) / 2) := by
        rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg h1mp.le,
          ← Real.rpow_mul hu0.le]
        ring_nf

/-- Integrability of $u \mapsto u^{-p} \sqrt{-\ln u}$ on $[0, a]$ for $p < 1$ and
$a > 0$. -/
theorem intervalIntegrable_rpow_mul_sqrt_neg_log {p a : ℝ} (hp : p < 1)
    (ha0 : 0 < a) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-log u)) volume 0 a := by
  have hq : -1 < -(1 + p) / 2 := by linarith
  have hpow : IntervalIntegrable (fun u : ℝ ↦ (1 - p) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 + p) / 2))
      volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' hq).const_mul _
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-log u))
      (volume.restrict (uIoc 0 a)) :=
    ((measurable_id.pow_const (-p)).mul (measurable_log.neg.sqrt)).aestronglyMeasurable
  refine hpow.mono_fun hm ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le ha0.le] at hu
  have hu0 : 0 < u := hu.1
  have hbd := sqrt_neg_log_le_rpow hp hu0
  have hnn : 0 ≤ u ^ (-p) * Real.sqrt (-log u) :=
    mul_nonneg (rpow_nonneg hu0.le _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  calc u ^ (-p) * Real.sqrt (-log u)
      ≤ u ^ (-p) * ((1 - p) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 - p) / 2)) :=
        mul_le_mul_of_nonneg_left hbd (rpow_nonneg hu0.le _)
    _ = (1 - p) ^ (-(1 / 2 : ℝ)) * (u ^ (-p) * u ^ (-(1 - p) / 2)) := by ring
    _ = (1 - p) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 + p) / 2) := by
        rw [← Real.rpow_add hu0]; congr 2; ring

/-- Weighted logarithmic integral bound on $(0, a_0]$ ($0 < a_0 < 1$, $p < 1$):
$\int_0^a u^{-p} \sqrt{-\ln u}\,du \le c(p, a_0) a^{1-p} \sqrt{-\ln a}$ with explicit constant
$c(p, a_0) = \frac{1}{1 - p} + \frac{1}{2(1 - p)^2 \lvert\ln a_0\rvert}$. -/
theorem integral_rpow_mul_sqrt_neg_log_le {p a a₀ : ℝ} (hp : p < 1)
    (ha0 : 0 < a) (haa₀ : a ≤ a₀) (ha₀1 : a₀ < 1) :
    ∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-log u) ≤
      (1 / (1 - p) + 1 / (2 * (1 - p) ^ 2 * |log a₀|)) *
        a ^ (1 - p) * Real.sqrt (-log a) := by
  have ha1 : a < 1 := lt_of_le_of_lt haa₀ ha₀1
  have hint := intervalIntegrable_rpow_mul_sqrt_neg_log hp ha0
  have h1mp : 0 < 1 - p := by linarith
  have hlog_a0_neg : log a₀ < 0 := log_neg (ha0.trans_le haa₀) ha₀1
  have hlog_a_pos : 0 < -log a := neg_pos.mpr (log_neg ha0 ha1)
  have hlog_a_ge : -log a₀ ≤ -log a := neg_le_neg (log_le_log ha0 haa₀)
  have hIeps : ∀ ε ∈ Ioo 0 a,
      ∫ u in ε..a, u ^ (-p) * Real.sqrt (-log u) ≤
        (1 / (1 - p) + 1 / (2 * (1 - p) ^ 2 * |log a₀|)) *
          a ^ (1 - p) * Real.sqrt (-log a) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεa : ε ≤ a := hε.2.le
    let G : ℝ → ℝ := fun u ↦ (u ^ (1 - p) / (1 - p)) * Real.sqrt (-log u)
    have hG_deriv : ∀ u ∈ Icc ε a,
        HasDerivAt G (u ^ (-p) * Real.sqrt (-log u) -
          (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log u))⁻¹) u := fun u hu ↦ by
      have hu0 : 0 < u := hε0.trans_le hu.1
      have hu1 : u < 1 := hu.2.trans_lt ha1
      have hlog_u_pos : 0 < -log u := neg_pos.mpr (log_neg hu0 hu1)
      have h1 : HasDerivAt (fun t ↦ t ^ (1 - p) / (1 - p)) (u ^ (-p)) u := by
        have hp' := hasDerivAt_rpow_const (p := 1 - p) (x := u) (Or.inl hu0.ne')
        convert hp'.div_const (1 - p) using 1
        rw [show (1 - p) - 1 = -p by ring]
        field_simp [h1mp.ne']
      have h2 : HasDerivAt (fun t ↦ Real.sqrt (-log t))
          (-(1 / u) / (2 * Real.sqrt (-log u))) u := by
        have hneg : HasDerivAt (fun t ↦ -log t) (-(u⁻¹)) u := (hasDerivAt_log hu0.ne').neg
        exact ((hasDerivAt_sqrt hlog_u_pos.ne').comp u hneg).congr_deriv (by ring)
      have hmul := h1.mul h2
      refine hmul.congr_deriv ?_
      have hpow_eq : u ^ (1 - p) * u⁻¹ = u ^ (-p) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]
        congr 1; ring
      rw [← hpow_eq]
      field_simp [h1mp.ne', hu0.ne', (Real.sqrt_pos.mpr hlog_u_pos).ne']
      ring
    have hint_ea : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-log u)) volume ε a :=
      hint.mono_set (by
        rw [uIcc_of_le hεa, uIcc_of_le ha0.le]
        exact Icc_subset_Icc hε0.le le_rfl)
    have hG_int_rem : IntervalIntegrable
        (fun u ↦ (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log u))⁻¹) volume ε a := by
      refine ContinuousOn.intervalIntegrable_of_Icc hεa fun u hu ↦ ?_
      have hu0 : 0 < u := hε0.trans_le hu.1
      have hu1 : u < 1 := hu.2.trans_lt ha1
      have hlog_u_pos : 0 < -log u := neg_pos.mpr (log_neg hu0 hu1)
      have hc1 : ContinuousAt (fun t ↦ t ^ (-p)) u :=
        continuousAt_rpow_const _ _ (Or.inl hu0.ne')
      have hc2 : ContinuousAt (fun t ↦ (Real.sqrt (-log t))⁻¹) u :=
        ((continuousAt_log hu0.ne').neg.sqrt).inv₀ (Real.sqrt_pos.mpr hlog_u_pos).ne'
      exact ((continuousAt_const.mul hc1).mul hc2).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεa
      (fun u hu ↦ (hG_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hG_deriv u (Ioo_subset_Icc_self hu)) (hint_ea.sub hG_int_rem)
    have hGε : 0 ≤ G ε := by
      dsimp [G]
      exact mul_nonneg (div_nonneg (rpow_nonneg hε0.le _) h1mp.le) (Real.sqrt_nonneg _)
    have hrem_le : ∫ u in ε..a, (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log u))⁻¹ ≤
        (1 / (2 * (1 - p) ^ 2 * Real.sqrt (-log a))) * a ^ (1 - p) := by
      have hpow_int : IntervalIntegrable
          (fun u ↦ (1 / (2 * (1 - p) * Real.sqrt (-log a))) * u ^ (-p)) volume ε a := by
        refine ContinuousOn.intervalIntegrable_of_Icc hεa fun u hu ↦ ?_
        have hu0 : 0 < u := hε0.trans_le hu.1
        exact (continuousAt_const.mul (continuousAt_rpow_const _ _
          (Or.inl hu0.ne'))).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hεa hG_int_rem hpow_int fun u hu ↦ ?_
      · have hpow_val : ∫ u in ε..a, u ^ (-p) = (a ^ (1 - p) - ε ^ (1 - p)) / (1 - p) := by
          rw [integral_rpow (Or.inl (by linarith)), show -p + 1 = 1 - p by ring]
        rw [intervalIntegral.integral_const_mul, hpow_val] at hmono
        have hnum_le : (a ^ (1 - p) - ε ^ (1 - p)) / (1 - p) ≤ a ^ (1 - p) / (1 - p) :=
          div_le_div_of_nonneg_right (by linarith [rpow_nonneg hε0.le (1 - p)]) h1mp.le
        have hle_a := hmono.trans (mul_le_mul_of_nonneg_left hnum_le (by positivity))
        convert hle_a using 1
        field_simp [h1mp.ne', (Real.sqrt_pos.mpr hlog_a_pos).ne']
      · have hu0 : 0 < u := hε0.trans_le hu.1
        have hsqrt_ge : Real.sqrt (-log a) ≤ Real.sqrt (-log u) :=
          Real.sqrt_le_sqrt (neg_le_neg (log_le_log hu0 hu.2))
        have hinv_le : (Real.sqrt (-log u))⁻¹ ≤ (Real.sqrt (-log a))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hlog_a_pos) hsqrt_ge
        calc (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log u))⁻¹
            ≤ (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log a))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le
                (mul_nonneg (by positivity) (rpow_nonneg hu0.le _))
          _ = (1 / (2 * (1 - p) * Real.sqrt (-log a))) * u ^ (-p) := by
              field_simp [h1mp.ne', (Real.sqrt_pos.mpr hlog_a_pos).ne']
    have hsplit : ∫ u in ε..a, u ^ (-p) * Real.sqrt (-log u) =
        (G a - G ε) + ∫ u in ε..a, (1 / (2 * (1 - p))) * u ^ (-p) * (Real.sqrt (-log u))⁻¹ := by
      rw [intervalIntegral.integral_sub hint_ea hG_int_rem] at hftc
      linarith
    have hGa : G a = (1 / (1 - p)) * a ^ (1 - p) * Real.sqrt (-log a) := by
      dsimp [G]; ring
    have hcomb : (1 / (1 - p)) * a ^ (1 - p) * Real.sqrt (-log a) +
        (1 / (2 * (1 - p) ^ 2 * Real.sqrt (-log a))) * a ^ (1 - p) ≤
        (1 / (1 - p) + 1 / (2 * (1 - p) ^ 2 * |log a₀|)) *
          a ^ (1 - p) * Real.sqrt (-log a) := by
      have hsq_a : Real.sqrt (-log a) * Real.sqrt (-log a) = -log a :=
        Real.mul_self_sqrt hlog_a_pos.le
      have hlog_a0_abs : 0 < |log a₀| := abs_pos.mpr hlog_a0_neg.ne
      have h1_le : (Real.sqrt (-log a))⁻¹ ≤ Real.sqrt (-log a) / |log a₀| := by
        rw [abs_of_neg hlog_a0_neg, le_div_iff₀ (neg_pos.mpr hlog_a0_neg),
          inv_mul_le_iff₀ (Real.sqrt_pos.mpr hlog_a_pos), hsq_a]
        nlinarith [hlog_a_ge]
      set K : ℝ := (1 / (2 * (1 - p) ^ 2)) * a ^ (1 - p)
      have hK_nn : 0 ≤ K := mul_nonneg (div_nonneg zero_le_one
        (mul_nonneg zero_le_two (sq_nonneg _))) (rpow_nonneg ha0.le (1 - p))
      have hterm : (1 / (2 * (1 - p) ^ 2 * Real.sqrt (-log a))) * a ^ (1 - p) =
          K * (Real.sqrt (-log a))⁻¹ := by
        dsimp [K]
        field_simp [h1mp.ne', (Real.sqrt_pos.mpr hlog_a_pos).ne']
      have hterm2 : K * (Real.sqrt (-log a))⁻¹ ≤ K * (Real.sqrt (-log a) / |log a₀|) :=
        mul_le_mul_of_nonneg_left h1_le hK_nn
      have hcoef : K * (Real.sqrt (-log a) / |log a₀|) =
          (1 / (2 * (1 - p) ^ 2 * |log a₀|)) * a ^ (1 - p) * Real.sqrt (-log a) := by
        dsimp [K]
        field_simp [h1mp.ne', hlog_a0_abs.ne']
      have hdist : (1 / (1 - p) + 1 / (2 * (1 - p) ^ 2 * |log a₀|)) *
            a ^ (1 - p) * Real.sqrt (-log a) =
          (1 / (1 - p)) * a ^ (1 - p) * Real.sqrt (-log a) +
            (1 / (2 * (1 - p) ^ 2 * |log a₀|)) * a ^ (1 - p) * Real.sqrt (-log a) := by ring
      linarith [hterm, hterm2, hcoef, hdist]
    linarith [hsplit, hGa, hGε, hrem_le, hcomb]
  have hint_Icc : IntegrableOn (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-log u)) (uIcc 0 a) volume := by
    rw [uIcc_of_le ha0.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha0.le).mp hint
  have hcont_left : ContinuousOn (fun x : ℝ ↦ ∫ u in x..a, u ^ (-p) * Real.sqrt (-log u))
      (Icc 0 a) := by
    simpa [uIcc_of_le ha0.le] using intervalIntegral.continuousOn_primitive_interval_left hint_Icc
  have htend' : Tendsto (fun ε : ℝ ↦ ∫ u in ε..a, u ^ (-p) * Real.sqrt (-log u)) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-log u))) := by
    refine (hcont_left.continuousWithinAt ⟨le_rfl, ha0.le⟩).tendsto.mono_left ?_
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT ha0)
        fun _ hx ↦ Ioo_subset_Icc_self hx))
  refine le_of_tendsto htend' ?_
  filter_upwards [Ioo_mem_nhdsGT ha0] with ε hε
  exact hIeps ε hε

/-- Sharpness witness for `Real.integral_rpow_mul_sqrt_neg_log_le`: no single constant $c$
works uniformly over all $a \in (0, 1)$ (at $p = 0$, the right-hand side vanishes as $a \to 1^-$
while the integral stays bounded below by $\int_0^{1/2} \sqrt{-\ln u}\,du > 0$). -/
theorem not_exists_uniform_integral_rpow_mul_sqrt_neg_log :
    ¬ ∃ c : ℝ, ∀ a ∈ Ioo (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..a, u ^ (-(0 : ℝ)) * Real.sqrt (-log u) ≤
        c * a ^ (1 - (0 : ℝ)) * Real.sqrt (-log a) := by
  rintro ⟨c, hc⟩
  set I₀ : ℝ := ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.sqrt (-log u)
  have hint_half : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (-log u)) volume 0 (1 / 2) := by
    simpa using intervalIntegrable_rpow_mul_sqrt_neg_log (p := 0) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hI₀_pos : 0 < I₀ := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.sqrt (-log u)) (Icc (1 / 4 : ℝ) (1 / 2)) := by
      refine ContinuousOn.sqrt (ContinuousOn.neg ?_)
      exact continuousOn_log.mono fun u hu ↦ (by linarith [hu.1] : u ≠ 0)
    have hpos_sub : ∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2), 0 < Real.sqrt (-log u) := fun u hu ↦
      Real.sqrt_pos.mpr (neg_pos.mpr (log_neg (by linarith [hu.1]) (by linarith [hu.2])))
    have hsub_pos : 0 < ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.sqrt (-log u) :=
      intervalIntegral.integral_pos (by norm_num) hcont
        (fun u hu ↦ (hpos_sub u ⟨hu.1.le, hu.2⟩).le)
        ⟨1 / 4, ⟨le_rfl, by norm_num⟩, hpos_sub _ ⟨le_rfl, by norm_num⟩⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_half.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Icc_subset_Icc le_rfl (by norm_num)))
      (hint_half.mono_set (by
        rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Icc_subset_Icc (by norm_num) le_rfl))
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ), Real.sqrt (-log u) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.sqrt_nonneg _
    dsimp [I₀]
    linarith [hsplit, hnn1, hsub_pos]
  have hmono : ∀ a ∈ Ioo (1 / 2 : ℝ) 1, I₀ ≤ c * a * Real.sqrt (-log a) := fun a ha ↦ by
    have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    have hint_a : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (-log u)) volume 0 a := by
      simpa using intervalIntegrable_rpow_mul_sqrt_neg_log (p := 0) (by norm_num) ha01.1
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hint_a.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le ha01.1.le]
        exact Icc_subset_Icc le_rfl ha.1.le))
      (hint_a.mono_set (by
        rw [uIcc_of_le ha.1.le, uIcc_of_le ha01.1.le]
        exact Icc_subset_Icc (by norm_num) le_rfl))
    have hnn2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..a, Real.sqrt (-log u) :=
      intervalIntegral.integral_nonneg ha.1.le fun _ _ ↦ Real.sqrt_nonneg _
    have hca := hc a ha01
    simp only [neg_zero, rpow_zero, one_mul, sub_zero, rpow_one] at hca
    dsimp [I₀]
    linarith
  have htend : Tendsto (fun a : ℝ ↦ c * a * Real.sqrt (-log a)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ c * a) (𝓝[<] 1) (𝓝 c) := by
      have hcont : Continuous fun a : ℝ ↦ c * a := by fun_prop
      have h0 : Tendsto (fun a : ℝ ↦ c * a) (𝓝 (1 : ℝ)) (𝓝 (c * (1 : ℝ))) :=
        (hcont.continuousAt (x := (1 : ℝ))).tendsto
      rw [mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun a : ℝ ↦ Real.sqrt (-log a)) (𝓝[<] 1) (𝓝 0) := by
      simpa [log_one] using (((continuousAt_log one_ne_zero).neg.sqrt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1)))
    simpa using h1.mul h2
  have hge : I₀ ≤ 0 := ge_of_tendsto htend <| by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
    exact hmono a ha
  linarith

end Real
