module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpIncrements
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Sample-Path Continuity, Oscillation Estimates, and Expectation Continuity for Jump SDEs

This module establishes regularity properties needed for Dynkin's formula on multi-channel
Poisson jump-driven stochastic differential equations on real Banach spaces:

1. **Right-interval oscillation modulus and $C^1$ single-jump estimates**
   (`ProbabilityTheory.rightOscModulus`,
   `ProbabilityTheory.abs_sub_le_of_fderiv_linear_growth`,
   `ProbabilityTheory.abs_single_jump_lyapunov_sub_le`,
   `ProbabilityTheory.integrable_one_add_norm_sq_flow`): measurable supremum modulus of
   time-oscillation over rational grid points and pathwise $C^1$ error bounds across a single
   jump.
2. **Two-sided almost-sure continuity at positive offsets**
   (`ProbabilityTheory.ae_tendsto_multiPoissonJumpSDEFlow_nhds`): at any $t > t_0$, almost every
   sample path of `ProbabilityTheory.multiPoissonJumpSDEFlow` has no jump in a neighborhood of $t$
   and is therefore two-sided continuous at $t$.
3. **Uniform $L^1(P)$ Lyapunov domination and two-sided expectation continuity**
   (`ProbabilityTheory.lyapunov_uniform_ae_dom_on_Icc`,
   `ProbabilityTheory.continuousAt_expectation_lyapunov`,
   `ProbabilityTheory.continuousAt_expectation_generator`): compact-interval $L^1(P)$ domination
   for $V(X_s)$ and two-sided continuity of both $u \mapsto \mathbb{E}[V(X_u)]$ and
   $u \mapsto \mathbb{E}[(\mathcal{L}V)(u, X_u)]$ at every $t > t_0$.

## Main declarations

* `ProbabilityTheory.rightOscModulus`, `ProbabilityTheory.rightOscModulus_nonneg`,
  `ProbabilityTheory.measurable_rightOscModulus`, `ProbabilityTheory.rightOscModulus_le`,
  `ProbabilityTheory.norm_sub_le_rightOscModulus`, `ProbabilityTheory.tendsto_rightOscModulus`.
* `ProbabilityTheory.abs_sub_le_of_fderiv_linear_growth`,
  `ProbabilityTheory.abs_single_jump_lyapunov_sub_le`,
  `ProbabilityTheory.integrable_one_add_norm_sq_flow`.
* `ProbabilityTheory.ae_tendsto_multiPoissonJumpSDEFlow_nhds`.
* `ProbabilityTheory.lyapunov_uniform_ae_dom_on_Icc`,
  `ProbabilityTheory.continuousAt_expectation_lyapunov`,
  `ProbabilityTheory.continuousAt_expectation_generator`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Time-oscillation modulus and $C^1$ single-jump estimates -/

section OscillationAndSingleJump

/-- Measurable rational-supremum time-oscillation modulus of $s \mapsto H(s, y)$ on $[t, u]$
relative to $s = t$. -/
def rightOscModulus {E F : Type*} [NormedAddCommGroup F] (H : ℝ → E → F) (t u : ℝ) (y : E) :
    ℝ :=
  (⨆ q : ℚ, if t ≤ (q : ℝ) ∧ (q : ℝ) ≤ u then (‖H (q : ℝ) y - H t y‖₊ : ENNReal) else 0).toReal

/-- Nonnegativity of `ProbabilityTheory.rightOscModulus`. -/
theorem rightOscModulus_nonneg {E F : Type*} [NormedAddCommGroup F] (H : ℝ → E → F)
    (t u : ℝ) (y : E) : 0 ≤ rightOscModulus H t u y :=
  ENNReal.toReal_nonneg

/-- Borel measurability of `ProbabilityTheory.rightOscModulus H t u` in the spatial variable
for jointly continuous $H$. -/
theorem measurable_rightOscModulus {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {H : ℝ → E → F}
    (hH : Continuous (Function.uncurry H)) (t u : ℝ) :
    Measurable (rightOscModulus H t u) := by
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q ↦ ?_)
  by_cases hq : t ≤ (q : ℝ) ∧ (q : ℝ) ≤ u
  · simp only [hq]
    have hcont : Continuous (fun y : E ↦ H (q : ℝ) y - H t y) :=
      (hH.comp (continuous_const.prodMk continuous_id)).sub
        (hH.comp (continuous_const.prodMk continuous_id))
    exact (ENNReal.continuous_coe.comp hcont.nnNorm).measurable
  · simp only [hq, ite_false]; exact measurable_const

/-- Pointwise upper bound on `ProbabilityTheory.rightOscModulus H t u y` from a uniform spatial
increment bound on $[t, u]$. -/
theorem rightOscModulus_le {E F : Type*} [NormedAddCommGroup F] {H : ℝ → E → F}
    {t u : ℝ} {M : E → ℝ} (hM : ∀ s ∈ Set.Icc t u, ∀ y, ‖H s y - H t y‖ ≤ M y) (y : E) :
    rightOscModulus H t u y ≤ max (M y) 0 := by
  unfold rightOscModulus
  have hsup : (⨆ q : ℚ, if t ≤ (q : ℝ) ∧ (q : ℝ) ≤ u
      then (‖H (q : ℝ) y - H t y‖₊ : ENNReal) else 0) ≤ ENNReal.ofReal (max (M y) 0) := by
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal ((hM (q : ℝ) hq y).trans (le_max_left _ _))
    · exact bot_le
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hsup

/-- Every time increment $\|H(s, y) - H(t, y)\|$ for $s \in [t, u]$ is bounded by
`ProbabilityTheory.rightOscModulus H t u y`. -/
theorem norm_sub_le_rightOscModulus {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {H : ℝ → E → F} (hH : Continuous (Function.uncurry H)) {t u : ℝ} {y : E}
    {M : ℝ} (hM : ∀ s ∈ Set.Icc t u, ‖H s y - H t y‖ ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc t u) :
    ‖H s y - H t y‖ ≤ rightOscModulus H t u y := by
  rcases eq_or_lt_of_le hs.1 with rfl | hts
  · simpa using rightOscModulus_nonneg H t u y
  · have hsup_ne : (⨆ q : ℚ, if t ≤ (q : ℝ) ∧ (q : ℝ) ≤ u
        then (‖H (q : ℝ) y - H t y‖₊ : ENNReal) else 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup_le fun q ↦ ?_)
      split_ifs with hq
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hM (q : ℝ) hq)
      · exact bot_le
    have hq_seq : ∀ n : ℕ, ∃ q : ℚ,
        max t (s - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < s := fun n ↦
      exists_rat_btwn (max_lt hts (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    choose q hq_left hq_right using hq_seq
    have htend_q : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ s - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ s) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards with n; exact ((le_max_right _ _).trans_lt (hq_left n)).le
      · filter_upwards with n; exact (hq_right n).le
    have hcont_t : Continuous (fun τ : ℝ ↦ ‖H τ y - H t y‖) :=
      ((hH.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
    refine le_of_tendsto (hcont_t.continuousAt.tendsto.comp htend_q) ?_
    filter_upwards with n
    have hmem : t ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ u :=
      ⟨(le_max_left _ _).trans (hq_left n).le, (hq_right n).le.trans hs.2⟩
    have hle_enn : (‖H (q n : ℝ) y - H t y‖₊ : ENNReal) ≤
        ⨆ r : ℚ, if t ≤ (r : ℝ) ∧ (r : ℝ) ≤ u
          then (‖H (r : ℝ) y - H t y‖₊ : ENNReal) else 0 :=
      le_iSup_of_le (q n) (by simp [hmem])
    have hle_real := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hsup_ne).mpr hle_enn
    simpa [rightOscModulus] using hle_real

/-- As $u \downarrow t$, `ProbabilityTheory.rightOscModulus H t u y` tends to $0$. -/
theorem tendsto_rightOscModulus {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {H : ℝ → E → F} (hH : Continuous (Function.uncurry H)) (t : ℝ) (y : E) :
    Tendsto (fun u ↦ rightOscModulus H t u y) (𝓝[Set.Ioi t] t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_y : ContinuousAt (fun τ : ℝ ↦ H τ y) t :=
    (hH.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_y (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun u hu (htu : t < u) ↦ ?_⟩
  have hsup_le : (⨆ q : ℚ, if t ≤ (q : ℝ) ∧ (q : ℝ) ≤ u
      then (‖H (q : ℝ) y - H t y‖₊ : ENNReal) else 0) ≤ ENNReal.ofReal (ε / 2) := by
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · have hdist : dist (q : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu.le)] at hu
        linarith
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (by simpa [dist_eq_norm] using hball hdist))
    · exact bot_le
  have hos_le : rightOscModulus H t u y ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hsup_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightOscModulus_nonneg H t u y)]
  linarith

/-- Mean-value Lipschitz increment bound for $C^1$ functions with linear Fréchet-derivative
growth $\|\mathrm{D}V(x)\| \le K_D (1 + \|x\|)$. -/
theorem abs_sub_le_of_fderiv_linear_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KD : ℝ≥0}
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) (x y : E) :
    |V y - V x| ≤ (KD : ℝ) * (1 + ‖x‖ + ‖y‖) * ‖y - x‖ := by
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := V) (f' := fderiv ℝ V) (s := segment ℝ x y) (x := x) (y := y)
    (C := (KD : ℝ) * (1 + ‖x‖ + ‖y‖))
    (fun z _ ↦ (hV_diff z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hzn : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := add_le_add
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
          _ = ‖x‖ + ‖y‖ := by ring
      exact (hV_grad _).trans (mul_le_mul_of_nonneg_left (by linarith) KD.val_nonneg))
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [Real.norm_eq_abs] using hmvt

/-- Quantitative single-jump error estimate comparing $V$ along a jump trajectory at time
$\tau \in [t, s]$ ($s - t \le 1$) with the left-endpoint jump state $V(x + g_k(t, x))$. -/
theorem abs_single_jump_lyapunov_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {f : ℝ → E → E} (hfc : ∀ x, Continuous fun s ↦ f s x)
    {Lf Bf : ℝ≥0} (hf_lip : ∀ s, LipschitzWith Lf (f s))
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {gk : ℝ → E → E} {Lg Bg : ℝ≥0}
    (hgk_cont : Continuous (Function.uncurry gk))
    (hgk_lip : ∀ t x y, ‖gk t x - gk t y‖ ≤ Lg * ‖x - y‖)
    (hgk_zero : ∀ t, ‖gk t 0‖ ≤ Bg)
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KD : ℝ≥0}
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {t τ s : ℝ} (htτ : t ≤ τ) (hτs : τ ≤ s) (hs1 : s - t ≤ 1) (x : E) :
    let y := ODE.nonautonomousSolution f hfc hf_lip t x τ
    let z := y + gk τ y
    let w := ODE.nonautonomousSolution f hfc hf_lip τ z s
    let C_d : ℝ := ((Lf : ℝ) + 1) * ((Bf : ℝ) + 1) * Real.exp (Lf : ℝ)
    let C_y : ℝ := (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ)
    let C_z : ℝ := (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + C_y)
    let C_w : ℝ := (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ) * C_z
    let C_err : ℝ := 2 * (KD : ℝ) * (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) *
      (C_d * (C_z + 1 + (Lg : ℝ)))
    let C_osc : ℝ := (KD : ℝ) * (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ)))
    |V w - V (x + gk t x)| ≤
      C_err * (1 + ‖x‖ ^ 2) * (s - t) + C_osc * (1 + ‖x‖) * rightOscModulus gk t s x := by
  intro y z w C_d C_y C_z C_w C_err C_osc
  have hts : t ≤ s := htτ.trans hτs
  have hτt_le : |τ - t| ≤ s - t := by rw [abs_of_nonneg (sub_nonneg.mpr htτ)]; linarith
  have hsτ_le : |s - τ| ≤ s - t := by rw [abs_of_nonneg (sub_nonneg.mpr hτs)]; linarith
  have hτt_1 : |τ - t| ≤ 1 := hτt_le.trans hs1
  have hsτ_1 : |s - τ| ≤ 1 := hsτ_le.trans hs1
  have hode_diff_bnd : ∀ (u : ℝ) (hu : |u| ≤ 1) (v : E),
      ((Lf : ℝ) * (‖v‖ + (Bf : ℝ) * |u|) + (Bf : ℝ)) * Real.exp ((Lf : ℝ) * |u|) ≤
        C_d * (1 + ‖v‖) := by
    intro u hu v
    have h1 : (Lf : ℝ) * (‖v‖ + (Bf : ℝ) * |u|) + (Bf : ℝ) ≤
        ((Lf : ℝ) + 1) * ((Bf : ℝ) + 1) * (1 + ‖v‖) := by
      have hu' : (Bf : ℝ) * |u| ≤ (Bf : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hu (NNReal.coe_nonneg Bf)
      have hlin : (Lf : ℝ) * (‖v‖ + (Bf : ℝ) * |u|) + (Bf : ℝ) ≤
          (Lf : ℝ) * ‖v‖ + (Lf : ℝ) * (Bf : ℝ) + (Bf : ℝ) := by
        have hmul : (Lf : ℝ) * ((Bf : ℝ) * |u|) ≤ (Lf : ℝ) * ((Bf : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left hu' (NNReal.coe_nonneg Lf)
        linarith only [hmul]
      have hrest : 0 ≤ (Lf : ℝ) * (Bf : ℝ) * ‖v‖ + (Bf : ℝ) * ‖v‖ + (Lf : ℝ) + ‖v‖ + 1 := by
        positivity
      linarith only [hlin, hrest, show ((Lf : ℝ) + 1) * ((Bf : ℝ) + 1) * (1 + ‖v‖) =
        ((Lf : ℝ) * ‖v‖ + (Lf : ℝ) * (Bf : ℝ) + (Bf : ℝ)) +
          ((Lf : ℝ) * (Bf : ℝ) * ‖v‖ + (Bf : ℝ) * ‖v‖ + (Lf : ℝ) + ‖v‖ + 1) by ring]
    have h2 : Real.exp ((Lf : ℝ) * |u|) ≤ Real.exp (Lf : ℝ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (NNReal.coe_nonneg Lf) |>.trans_eq
        (mul_one _))
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [C_d]; ring)
  have hy_norm : ‖y‖ ≤ C_y * (1 + ‖x‖) := by
    have h1 := norm_nonautonomousSolution_le hfc hf_lip hf_zero t τ x
    have h2 : ‖x‖ + (Bf : ℝ) * |τ - t| ≤ (1 + (Bf : ℝ)) * (1 + ‖x‖) := by
      have hbf : (Bf : ℝ) * |τ - t| ≤ (Bf : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hτt_1 (NNReal.coe_nonneg Bf)
      have hrest : 0 ≤ 1 + (Bf : ℝ) * ‖x‖ := by positivity
      linarith only [hbf, hrest, show (1 + (Bf : ℝ)) * (1 + ‖x‖) =
        (‖x‖ + (Bf : ℝ)) + (1 + (Bf : ℝ) * ‖x‖) by ring]
    have h3 : Real.exp ((Lf : ℝ) * |τ - t|) ≤ Real.exp (Lf : ℝ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτt_1 (NNReal.coe_nonneg Lf) |>.trans_eq
        (mul_one _))
    calc ‖y‖ ≤ (‖x‖ + (Bf : ℝ) * |τ - t|) * Real.exp ((Lf : ℝ) * |τ - t|) := h1
      _ ≤ (1 + (Bf : ℝ)) * (1 + ‖x‖) * Real.exp (Lf : ℝ) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      _ = C_y * (1 + ‖x‖) := by dsimp [C_y]; ring
  have hy_sub : ‖y - x‖ ≤ C_d * (1 + ‖x‖) * (s - t) := by
    have h1 := norm_nonautonomousSolution_sub_self_le hfc hf_lip hf_zero t τ x
    have h23 := hode_diff_bnd (τ - t) hτt_1 x
    calc ‖y - x‖
        ≤ ((Lf : ℝ) * (‖x‖ + (Bf : ℝ) * |τ - t|) + (Bf : ℝ)) * |τ - t| *
            Real.exp ((Lf : ℝ) * |τ - t|) := h1
      _ = ((Lf : ℝ) * (‖x‖ + (Bf : ℝ) * |τ - t|) + (Bf : ℝ)) *
            Real.exp ((Lf : ℝ) * |τ - t|) * |τ - t| := by ring
      _ ≤ C_d * (1 + ‖x‖) * (s - t) := mul_le_mul h23 hτt_le (abs_nonneg _) (by positivity)
  have hgk_norm : ∀ u v, ‖gk u v‖ ≤ (Lg : ℝ) * ‖v‖ + (Bg : ℝ) := fun u v ↦
    (norm_le_norm_sub_add _ _).trans
      (add_le_add (by simpa only [sub_zero] using hgk_lip u v 0) (hgk_zero u))
  have hz_norm : 1 + ‖z‖ ≤ C_z * (1 + ‖x‖) := by
    have h1 : ‖z‖ ≤ ‖y‖ + ‖gk τ y‖ := norm_add_le _ _
    have h2 : 1 + ‖z‖ ≤ 1 + (1 + (Lg : ℝ)) * ‖y‖ + (Bg : ℝ) := by
      linarith only [h1, hgk_norm τ y]
    have h3 : 1 + (1 + (Lg : ℝ)) * ‖y‖ + (Bg : ℝ) ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖y‖) := by
      have hbg : 0 ≤ (Lg : ℝ) + (Bg : ℝ) * ‖y‖ := by positivity
      linarith only [hbg, show (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖y‖) =
        (1 + (1 + (Lg : ℝ)) * ‖y‖ + (Bg : ℝ)) + ((Lg : ℝ) + (Bg : ℝ) * ‖y‖) by ring]
    have h4 : 1 + ‖y‖ ≤ (1 + C_y) * (1 + ‖x‖) := by
      have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
      linarith only [h1x, hy_norm,
        show (1 + C_y) * (1 + ‖x‖) = (1 + ‖x‖) + C_y * (1 + ‖x‖) by ring]
    calc 1 + ‖z‖ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖y‖) := h2.trans h3
      _ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * ((1 + C_y) * (1 + ‖x‖)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C_z * (1 + ‖x‖) := by dsimp [C_z]; ring
  have hw_sub : ‖w - z‖ ≤ C_d * (1 + ‖z‖) * (s - t) := by
    have h1 := norm_nonautonomousSolution_sub_self_le hfc hf_lip hf_zero τ s z
    have h23 := hode_diff_bnd (s - τ) hsτ_1 z
    calc ‖w - z‖
        ≤ ((Lf : ℝ) * (‖z‖ + (Bf : ℝ) * |s - τ|) + (Bf : ℝ)) * |s - τ| *
            Real.exp ((Lf : ℝ) * |s - τ|) := h1
      _ = ((Lf : ℝ) * (‖z‖ + (Bf : ℝ) * |s - τ|) + (Bf : ℝ)) *
            Real.exp ((Lf : ℝ) * |s - τ|) * |s - τ| := by ring
      _ ≤ C_d * (1 + ‖z‖) * (s - t) := mul_le_mul h23 hsτ_le (abs_nonneg _) (by positivity)
  have hw_sub' : ‖w - z‖ ≤ C_d * C_z * (1 + ‖x‖) * (s - t) := by
    calc ‖w - z‖ ≤ C_d * (1 + ‖z‖) * (s - t) := hw_sub
      _ ≤ C_d * (C_z * (1 + ‖x‖)) * (s - t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_norm (by positivity)) (sub_nonneg.mpr hts)
      _ = C_d * C_z * (1 + ‖x‖) * (s - t) := by ring
  have hw_norm : ‖w‖ ≤ C_w * (1 + ‖x‖) := by
    have h1 := norm_nonautonomousSolution_le hfc hf_lip hf_zero τ s z
    have h2 : ‖z‖ + (Bf : ℝ) * |s - τ| ≤ (1 + (Bf : ℝ)) * (1 + ‖z‖) := by
      have hbf : (Bf : ℝ) * |s - τ| ≤ (Bf : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hsτ_1 (NNReal.coe_nonneg Bf)
      have hrest : 0 ≤ 1 + (Bf : ℝ) * ‖z‖ := by positivity
      linarith only [hbf, hrest, show (1 + (Bf : ℝ)) * (1 + ‖z‖) =
        (‖z‖ + (Bf : ℝ)) + (1 + (Bf : ℝ) * ‖z‖) by ring]
    have h3 : Real.exp ((Lf : ℝ) * |s - τ|) ≤ Real.exp (Lf : ℝ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsτ_1 (NNReal.coe_nonneg Lf) |>.trans_eq
        (mul_one _))
    have h4 : ‖w‖ ≤ (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ) * (1 + ‖z‖) :=
      h1.trans ((mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
    have h5 : ‖w‖ ≤ (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ) * (C_z * (1 + ‖x‖)) :=
      h4.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
    exact h5.trans_eq (by dsimp [C_w]; ring)
  have hz₀_norm : ‖x + gk t x‖ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) := by
    have hbg : 0 ≤ 1 + (Lg : ℝ) + (Bg : ℝ) * ‖x‖ := by positivity
    calc ‖x + gk t x‖ ≤ ‖x‖ + ‖gk t x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + (Lg : ℝ) * ‖x‖ + (Bg : ℝ) := by linarith only [hgk_norm t x]
      _ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) := by
          linarith only [hbg, show (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) =
            (‖x‖ + (Lg : ℝ) * ‖x‖ + (Bg : ℝ)) + (1 + (Lg : ℝ) + (Bg : ℝ) * ‖x‖) by ring]
  have hosc_bnd : ∀ u ∈ Set.Icc t s, ‖gk u x - gk t x‖ ≤ 2 * ((Lg : ℝ) * ‖x‖ + (Bg : ℝ)) :=
    fun u _ ↦ (norm_sub_le _ _).trans (by linarith only [hgk_norm u x, hgk_norm t x])
  have hgk_osc : ‖gk τ x - gk t x‖ ≤ rightOscModulus gk t s x :=
    norm_sub_le_rightOscModulus hgk_cont hosc_bnd ⟨htτ, hτs⟩
  have hdiff_wz₀ : ‖w - (x + gk t x)‖ ≤
      C_d * (C_z + 1 + (Lg : ℝ)) * (1 + ‖x‖) * (s - t) + rightOscModulus gk t s x := by
    have hdec : w - (x + gk t x) =
        (w - z) + ((y - x) + ((gk τ y - gk τ x) + (gk τ x - gk t x))) := by
      dsimp [z]; abel
    have htri : ‖w - (x + gk t x)‖ ≤
        ‖w - z‖ + ‖y - x‖ + ‖gk τ y - gk τ x‖ + ‖gk τ x - gk t x‖ := by
      have ha := norm_add_le (w - z) ((y - x) + ((gk τ y - gk τ x) + (gk τ x - gk t x)))
      have hb := norm_add_le (y - x) ((gk τ y - gk τ x) + (gk τ x - gk t x))
      have hc := norm_add_le (gk τ y - gk τ x) (gk τ x - gk t x)
      rw [hdec]
      linarith only [ha, hb, hc]
    have hlip_τ : ‖gk τ y - gk τ x‖ ≤ (Lg : ℝ) * ‖y - x‖ := hgk_lip τ y x
    have h12 : ‖w - z‖ + (‖y - x‖ + (Lg : ℝ) * ‖y - x‖) ≤
        C_d * (C_z + 1 + (Lg : ℝ)) * (1 + ‖x‖) * (s - t) := by
      calc ‖w - z‖ + (‖y - x‖ + (Lg : ℝ) * ‖y - x‖)
          = ‖w - z‖ + (1 + (Lg : ℝ)) * ‖y - x‖ := by ring
        _ ≤ C_d * C_z * (1 + ‖x‖) * (s - t) +
              (1 + (Lg : ℝ)) * (C_d * (1 + ‖x‖) * (s - t)) :=
            add_le_add hw_sub' (mul_le_mul_of_nonneg_left hy_sub (by positivity))
        _ = C_d * (C_z + 1 + (Lg : ℝ)) * (1 + ‖x‖) * (s - t) := by ring
    calc ‖w - (x + gk t x)‖
        ≤ ‖w - z‖ + ‖y - x‖ + ‖gk τ y - gk τ x‖ + ‖gk τ x - gk t x‖ := htri
      _ ≤ (‖w - z‖ + (‖y - x‖ + (Lg : ℝ) * ‖y - x‖)) + rightOscModulus gk t s x := by
          linarith only [hlip_τ, hgk_osc]
      _ ≤ C_d * (C_z + 1 + (Lg : ℝ)) * (1 + ‖x‖) * (s - t) + rightOscModulus gk t s x :=
          add_le_add h12 le_rfl
  have hCd_nn : 0 ≤ C_d := by dsimp [C_d]; positivity
  have hCy_nn : 0 ≤ C_y := by dsimp [C_y]; positivity
  have hCz_nn : 0 ≤ C_z := by dsimp [C_z]; positivity
  have hCw_nn : 0 ≤ C_w := by dsimp [C_w]; positivity
  have hCosc_nn : 0 ≤ C_osc := by dsimp [C_osc]; positivity
  have hmvt := abs_sub_le_of_fderiv_linear_growth V hV hV_grad (x + gk t x) w
  have hsum_norm : 1 + ‖x + gk t x‖ + ‖w‖ ≤
      (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) * (1 + ‖x‖) := by
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    calc 1 + ‖x + gk t x‖ + ‖w‖
        ≤ (1 + ‖x‖) + (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) + C_w * (1 + ‖x‖) :=
            add_le_add (add_le_add h1 hz₀_norm) hw_norm
      _ = (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) * (1 + ‖x‖) := by ring
  have h1sq : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
    calc (1 + ‖x‖) ^ 2 = 2 * (1 + ‖x‖ ^ 2) - (1 - ‖x‖) ^ 2 := by ring
      _ ≤ 2 * (1 + ‖x‖ ^ 2) := sub_le_self _ (sq_nonneg _)
  have hmul_nn : 0 ≤ (KD : ℝ) * ((1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) * (1 + ‖x‖)) := by
    positivity
  have hcoef_nn : 0 ≤ C_osc * (C_d * (C_z + 1 + (Lg : ℝ))) := by positivity
  calc |V w - V (x + gk t x)|
      ≤ (KD : ℝ) * (1 + ‖x + gk t x‖ + ‖w‖) * ‖w - (x + gk t x)‖ := hmvt
    _ ≤ (KD : ℝ) * ((1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) * (1 + ‖x‖)) *
          (C_d * (C_z + 1 + (Lg : ℝ)) * (1 + ‖x‖) * (s - t) + rightOscModulus gk t s x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_norm KD.val_nonneg) hdiff_wz₀
            (norm_nonneg _) hmul_nn
    _ = C_osc * (C_d * (C_z + 1 + (Lg : ℝ))) * (1 + ‖x‖) ^ 2 * (s - t) +
          C_osc * (1 + ‖x‖) * rightOscModulus gk t s x := by dsimp [C_osc]; ring
    _ ≤ C_osc * (C_d * (C_z + 1 + (Lg : ℝ))) * (2 * (1 + ‖x‖ ^ 2)) * (s - t) +
          C_osc * (1 + ‖x‖) * rightOscModulus gk t s x :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1sq hcoef_nn) (sub_nonneg.mpr hts))
          le_rfl
    _ = C_err * (1 + ‖x‖ ^ 2) * (s - t) + C_osc * (1 + ‖x‖) * rightOscModulus gk t s x := by
        dsimp [C_err, C_osc]; ring

/-- $P$-integrability of $1 + \|X(t_0, x_0, t)\|^2$ under global Lipschitz and linear-growth
bounds on $f$ and $(g_k)_{k \in \kappa}$. -/
theorem integrable_one_add_norm_sq_flow {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0) :
    Integrable (fun ω ↦ 1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω‖ ^ 2) P :=
  (integrable_const (1 : ℝ)).add ((memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ t)).mp
      (memLp_two_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ t))

end OscillationAndSingleJump

/-! ### Two-sided sample-path continuity and expectation continuity for $t > t_0$ -/

section NeighborhoodContinuity

/-- At every strictly positive offset $t > t_0$, sample paths of
`ProbabilityTheory.multiPoissonJumpSDEFlow` are almost surely two-sided continuous at $t$. -/
theorem ae_tendsto_multiPoissonJumpSDEFlow_nhds {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (_hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    (g : κ → ℝ → E → E)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    {t₀ t : ℝ≥0} (ht₀t : t₀ < t) (x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 ↦ multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)
      (𝓝 t) (𝓝 (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let R : ℝ := ∑ k : κ, (r k : ℝ)
  let ε : ℕ → ℝ≥0 := fun n ↦ (t - t₀) / ((n : ℝ≥0) + 2)
  let s : ℕ → ℝ≥0 := fun n ↦ t - ε n
  have ht_sub_pos : (0 : ℝ) < (t : ℝ) - (t₀ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht₀t)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦
    div_pos (tsub_pos_of_lt ht₀t) (by positivity)
  have hε_lt : ∀ n, ε n < t - t₀ := fun n ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub ht₀t.le]
    dsimp [ε]
    rw [NNReal.coe_natCast, NNReal.coe_sub ht₀t.le]
    exact div_lt_self ht_sub_pos (by linarith)
  have hs_gt : ∀ n, t₀ < s n := fun n ↦ by
    rw [← NNReal.coe_lt_coe]
    have hlt := hε_lt n
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub ht₀t.le] at hlt
    have hle : ε n ≤ t := (hε_lt n).le.trans tsub_le_self
    rw [NNReal.coe_sub hle]
    linarith
  have hs_lt : ∀ n, s n < t := fun n ↦ tsub_lt_self (ht₀t.trans_le le_rfl |>.trans_le' bot_le)
    (hε_pos n)
  let B : ℕ → Set Ω := fun n ↦ ⋂ m ≤ n, {ω | 1 ≤ ∑ k : κ, (N k t ω - N k (s m) ω)}
  have hB_anti : Antitone B := fun a b hab ω hω ↦ by
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    exact fun m hm ↦ hω m (hm.trans hab)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (((hN.coord k).adapted t).mono (ℱ.le t) le_rfl).sub
          (((hN.coord k).adapted (s m)).mono (ℱ.le (s m)) le_rfl)) measurableSet_Ici
  have htend_ε : Tendsto (fun n : ℕ ↦ (ε n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (ε n : ℝ)) = fun n : ℕ ↦ ((t : ℝ) - (t₀ : ℝ)) / ((n : ℝ) + 2) := by
      ext n
      dsimp [ε]
      rw [NNReal.coe_natCast, NNReal.coe_sub ht₀t.le]
    rw [heq]
    exact (tendsto_const_nhds (x := (t : ℝ) - (t₀ : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have htend_B : Tendsto (fun n ↦ P (B n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun n ↦ ENNReal.ofReal (1 - Real.exp (-(R * (ε n : ℝ)))))
      tendsto_const_nhds ?_ (fun _ ↦ bot_le) (fun n ↦ ?_)
    · have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(R * x)))) :=
        ENNReal.continuous_ofReal.comp (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      have hc := (hcont.continuousAt (x := 0)).tendsto.comp htend_ε
      simpa [Function.comp_def] using hc
    · have hsub : B n ⊆ {ω | 1 ≤ ∑ k : κ, (N k t ω - N k (s n) ω)} := fun ω hω ↦ by
        simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hω
        exact hω n le_rfl
      calc P (B n) ≤ P {ω | 1 ≤ ∑ k : κ, (N k t ω - N k (s n) ω)} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | 1 ≤ ∑ k : κ, (N k t ω - N k (s n) ω)}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ = ENNReal.ofReal (1 - Real.exp (-(R * (ε n : ℝ)))) := by
            rw [measureReal_sum_sub_ge_one hN (hs_lt n).le]
            congr 2
            have hle : ε n ≤ t := (hε_lt n).le.trans tsub_le_self
            have hcoe : (t : ℝ) - (s n : ℝ) = (ε n : ℝ) := by
              dsimp [s]; rw [NNReal.coe_sub hle]; ring
            rw [hcoe]
  have hP_inter : P (⋂ n, B n) = 0 :=
    tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top P _⟩) htend_B
  have hae_not_inter : ∀ᵐ ω ∂P, ω ∉ ⋂ n, B n := by
    rw [ae_iff]
    convert hP_inter using 2
    ext ω
    simp
  filter_upwards [ae_isSimpleDisjointCounting hN, hae_not_inter] with ω hpath hnotB
  have hpath' := hpath
  rw [isSimpleDisjointCounting_iff] at hpath'
  obtain ⟨_, hm_path, hrc_path, _, _⟩ := hpath'
  simp only [Set.mem_iInter, not_forall] at hnotB
  obtain ⟨n, hnotBn⟩ := hnotB
  simp only [B, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hnotBn
  obtain ⟨m, _, hm0⟩ := hnotBn
  have hleft_const : ∑ k : κ, N k t ω = ∑ k : κ, N k (s m) ω := by
    have hsum0 : ∑ k : κ, (N k t ω - N k (s m) ω) = 0 := by omega
    have h1 : ∀ k ∈ Finset.univ, N k t ω - N k (s m) ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hsum0
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle1 : N k (s m) ω ≤ N k t ω := hm_path k (hs_lt m).le
    have hle2 := h1 k (Finset.mem_univ k)
    omega
  have hrc_sum : IsRightContinuous (fun u ↦ ∑ k : κ, N k u ω) := fun u ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [eventually_all.mpr fun k ↦ by
      have hk := hrc_path k u
      rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hk] with v hv
    exact Finset.sum_congr rfl fun k _ ↦ hv k
  have hev_eq : ∀ᶠ u in 𝓝[>] t, ∑ k : κ, N k u ω = ∑ k : κ, N k t ω := by
    have htend := hrc_sum t
    rwa [ContinuousWithinAt, nhds_discrete, tendsto_pure] at htend
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_eq
  obtain ⟨δ, hδ, hball⟩ := hev_eq
  let v₂ : ℝ≥0 := t + Real.toNNReal (δ / 2)
  have ht_lt_v₂ : t < v₂ := lt_add_of_pos_right t (Real.toNNReal_pos.mpr (half_pos hδ))
  have hv₂_dist : dist v₂ t < δ := by
    change |(v₂ : ℝ) - (t : ℝ)| < δ
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity), add_sub_cancel_left,
      abs_of_pos (half_pos hδ)]
    linarith
  have hconst_sv : ∑ k : κ, N k v₂ ω = ∑ k : κ, N k (s m) ω :=
    (hball hv₂_dist ht_lt_v₂).trans hleft_const
  have hfc : ∀ x, Continuous fun u ↦ f u x := fun x ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hf_lip' : ∀ u, LipschitzWith Lf (f u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip u x y
  have hode_cont : Continuous (fun u : ℝ≥0 ↦
      ODE.nonautonomousSolution f hfc hf_lip' (s m : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (s m) ω) (u : ℝ)) :=
    (ODE.continuous_nonautonomousSolution_apply f hfc hf_lip' (s m : ℝ)
      (multiPoissonJumpSDEFlow f g N t₀ x₀ (s m) ω)).comp NNReal.continuous_coe
  have ht_eq : multiPoissonJumpSDEFlow f g N t₀ x₀ t ω =
      ODE.nonautonomousSolution f hfc hf_lip' (s m : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (s m) ω) (t : ℝ) :=
    multiPoissonJumpSDEFlow_eq_on_const_count hfc hf_lip' g N hpath
      (hs_gt m).le ((hs_lt m).le.trans ht_lt_v₂.le) x₀ hconst_sv t
      ⟨(hs_lt m).le, ht_lt_v₂.le⟩
  have htend_ode : Tendsto (fun u : ℝ≥0 ↦
      ODE.nonautonomousSolution f hfc hf_lip' (s m : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (s m) ω) (u : ℝ))
      (𝓝 t) (𝓝 (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
    rw [ht_eq]
    exact hode_cont.continuousAt.tendsto
  refine htend_ode.congr' ?_
  filter_upwards [Ioo_mem_nhds (hs_lt m) ht_lt_v₂] with u hu
  exact (multiPoissonJumpSDEFlow_eq_on_const_count hfc hf_lip' g N hpath
    (hs_gt m).le ((hs_lt m).le.trans ht_lt_v₂.le) x₀ hconst_sv u
    ⟨hu.1.le, hu.2.le⟩).symm

/-- Uniform $L^1(P)$ envelope dominating $|V(X(t_0, x_0, s, \omega))|$ almost surely across all
$s \in [t_0, T]$. -/
theorem lyapunov_uniform_ae_dom_on_Icc {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (x₀ : E) (V : E → ℝ)
    {KV : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2)) :
    ∃ (G : Ω → ℝ), Integrable G P ∧ ∀ᵐ ω ∂P, ∀ {s : ℝ≥0}, t₀ ≤ s → s ≤ T →
      |V (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)| ≤ G ω := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let M₀ : ℝ := (1 + ‖x₀‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((T : ℝ) - (t₀ : ℝ)))
  let b : ℝ := 1 + (Lg : ℝ) + (Bg : ℝ)
  let c : ℝ := 2 * Real.log b
  let A : ℝ := (KV : ℝ) * (1 + M₀ ^ 2)
  have hb_ge_one : 1 ≤ b := by
    dsimp [b]; linarith [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg]
  have hb_pos : 0 < b := by linarith
  have hlaw := hasLaw_sum_sub_poissonMeasure hN ht₀T
  have hint_exp :
      Integrable (fun ω ↦ Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ))) P := by
    refine hlaw.integrable_comp (f := fun n : ℕ ↦ Real.exp (c * (n : ℝ))) ?_
    exact (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
      ((∑ k : κ, r k) * (T - t₀)) c).comp_measurable (measurable_of_countable Nat.cast)
  refine ⟨fun ω ↦ A * Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)),
    hint_exp.const_mul A, ?_⟩
  filter_upwards [ae_isSimpleDisjointCounting hN] with ω hpath s ht₀s hsT
  have hm_path : ∀ k, Monotone (fun u ↦ N k u ω) := (isSimpleDisjointCounting_iff _).mp hpath |>.2.1
  have hfc : ∀ x, Continuous fun u ↦ f u x := fun x ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hf_lip' : ∀ u, LipschitzWith Lf (f u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip u x y
  have hnorm := norm_multiPoissonJumpSDEFlow_le hfc hf_lip' hf_zero hg_lip hg_zero N ht₀s x₀ ω
  have hexp_le : Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((s : ℝ) - (t₀ : ℝ))) ≤
      Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((T : ℝ) - (t₀ : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [NNReal.coe_le_coe.mpr hsT])
      (by positivity))
  have hsum_le : ∑ k : κ, N k s ω - ∑ k : κ, N k t₀ ω ≤ ∑ k : κ, (N k T ω - N k t₀ ω) := by
    rw [Finset.sum_tsub_distrib _ (fun k _ ↦ hm_path k ht₀T)]
    exact Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ ↦ hm_path k hsT) _
  have hpow : b ^ (∑ k : κ, N k s ω - ∑ k : κ, N k t₀ ω) ≤
      b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := pow_le_pow_right₀ hb_ge_one hsum_le
  have hnx : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ≤
      M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := by
    have h0 : 1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ≤
        M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) :=
      hnorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hpow
        (pow_nonneg hb_pos.le _) (by positivity))
    linarith
  have hb_ge1 : 1 ≤ b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) := one_le_pow₀ hb_ge_one
  have hsq : 1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2 ≤
      (1 + M₀ ^ 2) * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := by
    have h1 : 1 ≤ (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := one_le_pow₀ hb_ge1
    have h2 : ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2 ≤
        M₀ ^ 2 * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 := by
      nlinarith [norm_nonneg (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω),
        show 0 ≤ M₀ * b ^ (∑ k : κ, (N k T ω - N k t₀ ω)) by positivity]
    linarith
  have hexp_eq : (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2 =
      Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1; dsimp [c]; ring
  calc |V (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω)|
      ≤ (KV : ℝ) * (1 + ‖multiPoissonJumpSDEFlow f g N t₀ x₀ s ω‖ ^ 2) := hV_quad _
    _ ≤ (KV : ℝ) * ((1 + M₀ ^ 2) * (b ^ (∑ k : κ, (N k T ω - N k t₀ ω))) ^ 2) := by gcongr
    _ = A * Real.exp (c * ((∑ k : κ, (N k T ω - N k t₀ ω) : ℕ) : ℝ)) := by
        rw [hexp_eq]; dsimp [A]; ring

/-- Two-sided continuity of $u \mapsto \mathbb{E}[V(X(t_0, x_0, u_+))]$ at every $t > t_0$. -/
theorem continuousAt_expectation_lyapunov {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KV : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    {t : ℝ≥0} (ht₀t : t₀ < t) :
    ContinuousAt (fun u : ℝ ↦
      ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P) (t : ℝ) := by
  have hV_cont : Continuous V := hV.continuous
  obtain ⟨G, hG_int, hG_bound⟩ := lyapunov_uniform_ae_dom_on_Icc hf_cont hf_lip hf_zero
    hg_lip hg_zero hN (ht₀t.le.trans (le_add_of_nonneg_right zero_le_one : t ≤ t + 1))
    x₀ V hV_quad
  let mid : ℝ := ((t₀ : ℝ) + (t : ℝ)) / 2
  have hmid_mem : (t : ℝ) ∈ Set.Ioo mid ((t : ℝ) + 1) := by
    have hlt : (t₀ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht₀t
    exact ⟨by dsimp [mid]; linarith, by linarith⟩
  have hnhds : Set.Ioo mid ((t : ℝ) + 1) ∈ 𝓝 (t : ℝ) := Ioo_mem_nhds hmid_mem.1 hmid_mem.2
  refine continuousAt_of_dominated (bound := G) ?_ ?_ hG_int ?_
  · filter_upwards with u
    have hasm := aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ (Real.toNNReal u)
    exact hV_cont.comp_aestronglyMeasurable hasm
  · filter_upwards [hnhds] with u hu
    have hu_nn : (0 : ℝ) ≤ u :=
      le_trans (by dsimp [mid]; linarith [NNReal.coe_nonneg t₀, NNReal.coe_nonneg t]) hu.1.le
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu_nn
    have ht₀_le : t₀ ≤ Real.toNNReal u := by
      rw [← NNReal.coe_le_coe, hu_coe]
      have hlt : (t₀ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht₀t
      have := hu.1
      dsimp [mid] at this
      linarith
    have hu_le : Real.toNNReal u ≤ t + 1 := by
      rw [← NNReal.coe_le_coe, hu_coe, NNReal.coe_add, NNReal.coe_one]
      exact hu.2.le
    filter_upwards [hG_bound] with ω hω
    simpa only [Real.norm_eq_abs] using hω ht₀_le hu_le
  · have ht_coe : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
    filter_upwards [ae_tendsto_multiPoissonJumpSDEFlow_nhds hf_cont hf_lip hf_zero g hN ht₀t x₀]
      with ω hω
    have htend_nn : Tendsto (fun u : ℝ ↦ Real.toNNReal u) (𝓝 (t : ℝ)) (𝓝 t) := by
      simpa [ht_coe] using (continuous_real_toNNReal.continuousAt (x := (t : ℝ))).tendsto
    have hcomp := hV_cont.continuousAt.tendsto.comp (hω.comp htend_nn)
    dsimp only [ContinuousAt]
    rw [ht_coe]
    exact hcomp

/-- Two-sided continuity of $u \mapsto \mathbb{E}[(\mathcal{L}V)(u, X(t_0, x_0, u_+))]$ at every
$t > t_0$. -/
theorem continuousAt_expectation_generator {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {t : ℝ≥0} (ht₀t : t₀ < t) :
    ContinuousAt (fun u : ℝ ↦ ∫ ω, multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P) (t : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfderiv_cont : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by decide)
  have hV_cont : Continuous V := hV.continuous
  have hcont_joint : Continuous (fun p : ℝ × E ↦ multiPoissonJumpGenerator f g r V p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ multiPoissonJumpGenerator f g r V p.1 p.2) =
        fun p : ℝ × E ↦ fderiv ℝ V p.2 (f p.1 p.2) +
          ∑ k : κ, (r k : ℝ) * (V (p.2 + g k p.1 p.2) - V p.2) := by
      ext p; exact multiPoissonJumpGenerator_def f g r V p.1 p.2
    rw [heq]
    refine ((hfderiv_cont.comp continuous_snd).clm_apply hf_cont).add
      (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul ((hV_cont.comp (continuous_snd.add (hg_cont k))).sub
      (hV_cont.comp continuous_snd))
  obtain ⟨G, hG_int, hG_bound⟩ := generator_uniform_ae_dom_on_Icc hf_cont hf_lip hf_zero
    hg_lip hg_zero hN (ht₀t.le.trans (le_add_of_nonneg_right zero_le_one : t ≤ t + 1))
    x₀ V hV_quad hV_grad
  let mid : ℝ := ((t₀ : ℝ) + (t : ℝ)) / 2
  have hmid_mem : (t : ℝ) ∈ Set.Ioo mid ((t : ℝ) + 1) := by
    have hlt : (t₀ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht₀t
    exact ⟨by dsimp [mid]; linarith, by linarith⟩
  have hnhds : Set.Ioo mid ((t : ℝ) + 1) ∈ 𝓝 (t : ℝ) := Ioo_mem_nhds hmid_mem.1 hmid_mem.2
  refine continuousAt_of_dominated (bound := G) ?_ ?_ hG_int ?_
  · filter_upwards with u
    have hasm := aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ (Real.toNNReal u)
    exact (hcont_joint.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hasm
  · filter_upwards [hnhds] with u hu
    have hu_nn : (0 : ℝ) ≤ u :=
      le_trans (by dsimp [mid]; linarith [NNReal.coe_nonneg t₀, NNReal.coe_nonneg t]) hu.1.le
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu_nn
    have ht₀_le : t₀ ≤ Real.toNNReal u := by
      rw [← NNReal.coe_le_coe, hu_coe]
      have hlt : (t₀ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht₀t
      have := hu.1
      dsimp [mid] at this
      linarith
    have hu_le : Real.toNNReal u ≤ t + 1 := by
      rw [← NNReal.coe_le_coe, hu_coe, NNReal.coe_add, NNReal.coe_one]
      exact hu.2.le
    filter_upwards [hG_bound] with ω hω
    simpa only [Real.norm_eq_abs, hu_coe] using hω ht₀_le hu_le
  · have ht_coe : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
    filter_upwards [ae_tendsto_multiPoissonJumpSDEFlow_nhds hf_cont hf_lip hf_zero g hN ht₀t x₀]
      with ω hω
    have htend : Tendsto (fun u : ℝ ↦
        (u, multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω))
        (𝓝 (t : ℝ)) (𝓝 ((t : ℝ), multiPoissonJumpSDEFlow f g N t₀ x₀ t ω)) := by
      refine Tendsto.prodMk_nhds continuousAt_id.tendsto ?_
      have hsub : Tendsto (fun u : ℝ ↦ Real.toNNReal u) (𝓝 (t : ℝ)) (𝓝 t) := by
        simpa [ht_coe] using (continuous_real_toNNReal.continuousAt (x := (t : ℝ))).tendsto
      exact hω.comp hsub
    have hcomp := hcont_joint.continuousAt.tendsto.comp htend
    dsimp only [ContinuousAt]
    rw [ht_coe]
    exact hcomp

end NeighborhoodContinuity

end ProbabilityTheory
