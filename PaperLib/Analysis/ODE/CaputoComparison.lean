module

public import PaperLib.Analysis.ODE.CaputoIVP
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Order.Compact

/-!
# Caputo Fractional Differential Equations: Comparison, Maximum Principles, and Stability

Develops comparison, extremum, convex Lyapunov chain inequalities, and positive invariance theory
for scalar Caputo fractional initial value problems of order $0 < \alpha \le 1$ (and linear
solvability for $\alpha > 0$) under standard Lean axioms, building on `ODE.SolvesCaputoIVP`.

## Main declarations

- `ODE.mittagLefflerConvolution`, `ODE.continuousOn_mittagLefflerConvolution`,
  `ODE.mittagLefflerConvolution_eq_riemannLiouvilleIntegral`,
  `ODE.solvesCaputoIVP_mul_mittagLefflerOne`, `ODE.caputoIVPSolution_linear`,
  `ODE.eq_mittagLeffler_add_convolution_of_volterra`: linear Caputo variation of constants.
- `ODE.mittagLefflerOne_neg_pos`, `ODE.mittagLefflerOne_neg_mul_rpow_pos`,
  `ODE.mittagLefflerOne_neg_mul_rpow_le_one`, `ODE.tendsto_mittagLefflerOne_neg_rpow_atTop`,
  `ODE.one_add_div_gamma_le_mittagLefflerOne`, `ODE.tendsto_mittagLefflerOne_pos_rpow_atTop`:
  positivity, boundedness, decay, and growth asymptotics of $E_\alpha(w t^\alpha)$.
- `ODE.rpow_neg_div_gamma_mul_sub_le_caputoDeriv_of_max`, `ODE.caputoDeriv_nonneg_of_max`,
  `ODE.caputoDeriv_pos_of_max_of_exists_lt`, `ODE.caputoDeriv_pos_of_max_of_lt`,
  `ODE.caputoDeriv_le_rpow_neg_div_gamma_mul_sub_of_min`, `ODE.caputoDeriv_nonpos_of_min`,
  `ODE.caputoDeriv_neg_of_min_of_exists_lt`, `ODE.caputoDeriv_neg_of_min_of_lt`: quantitative,
  weak, and strong Caputo maximum and minimum principles for $0 < \alpha < 1$.
- `ODE.caputoDeriv_comp_le_of_tangent_le`, `ODE.caputoDeriv_comp_convex_le`,
  `ODE.caputoDeriv_sub_sq_le`: $C^1$ convex and quadratic Caputo Lyapunov chain inequalities.
- `ODE.mittagLeffler_kernel_nonneg`, `ODE.SolvesCaputoIVPOn.sub_le_mul_mittagLefflerOne`,
  `ODE.SolvesCaputoIVPOn.mul_mittagLefflerOne_le_sub`,
  `ODE.SolvesCaputoIVP.sub_le_mul_mittagLefflerOne`,
  `ODE.SolvesCaputoIVP.mul_mittagLefflerOne_le_sub`,
  `ODE.SolvesCaputoIVPOn.mem_Ioo_and_barrier_of_lipschitzOn`,
  `ODE.SolvesCaputoIVP.mem_Ioo_and_barrier_of_lipschitzOn`,
  `ODE.SolvesCaputoIVP.mem_Ioo_of_lipschitzOn`,
  `ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn`: Volterra barrier comparison and
  global positive invariance of open intervals $(a, b)$.
- `ODE.existsUnique_solvesCaputoIVP_logistic_mem_Ioo`,
  `ODE.not_exists_solvesCaputoIVP_const_one_mem_Ioo`: logistic and boundary-sharpness witnesses.

## References

* Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia, *A comparative study of three
  mathematical approaches applied to the reversal of AMR*, arXiv:2411.05235 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Linear Caputo IVPs, Variation of Constants, and Mittag-Leffler Asymptotics -/

section LinearCaputoAndMittagLeffler

/-- Mittag-Leffler resolvent convolution operator
`(S_{α, w} g)(t) = ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * E_{α, α}(w * (t - s) ^ α) * g s`
for linear inhomogeneous Caputo Volterra equations. -/
noncomputable def mittagLefflerConvolution (α w : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) * g s

/-- Unapplied definitional equality for `ODE.mittagLefflerConvolution`. -/
lemma mittagLefflerConvolution_def (α w : ℝ) (g : ℝ → ℝ) :
    mittagLefflerConvolution α w g = fun t ↦
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) * g s := by rfl

/-- Pointwise evaluation formula for `ODE.mittagLefflerConvolution`. -/
@[simp, grind =]
theorem mittagLefflerConvolution_apply (α w : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    mittagLefflerConvolution α w g t =
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) * g s := by rfl

/-- `ODE.mittagLefflerConvolution` vanishes for `t ≤ 0`. -/
theorem mittagLefflerConvolution_of_nonpos (α w : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerConvolution α w g t = 0 := by
  rw [mittagLefflerConvolution_apply, Ioo_eq_empty_of_le ht, Measure.restrict_empty,
    integral_zero_measure]

/-- `ODE.mittagLefflerConvolution` vanishes at `t = 0`. -/
@[grind =]
theorem mittagLefflerConvolution_zero_right (α w : ℝ) (g : ℝ → ℝ) :
    mittagLefflerConvolution α w g 0 = 0 := mittagLefflerConvolution_of_nonpos α w g le_rfl

/-- `ODE.mittagLefflerConvolution` of the zero function vanishes identically. -/
@[grind =]
theorem mittagLefflerConvolution_zero_func (α w t : ℝ) : mittagLefflerConvolution α w 0 t = 0 := by
  simp [mittagLefflerConvolution_apply]

/-- Congruence of `ODE.mittagLefflerConvolution` for functions agreeing on `Set.Ioo 0 t`. -/
theorem mittagLefflerConvolution_congr {α w t : ℝ} {g₁ g₂ : ℝ → ℝ} (h : EqOn g₁ g₂ (Ioo 0 t)) :
    mittagLefflerConvolution α w g₁ t = mittagLefflerConvolution α w g₂ t := by
  rw [mittagLefflerConvolution_apply, mittagLefflerConvolution_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

private lemma hasSum_mittagLefflerConvolution_series {α w T : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasSum (fun n : ℕ ↦ w ^ n * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t)
      (mittagLefflerConvolution α w g t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [mittagLefflerConvolution_zero_right]
    convert hasSum_zero using 1; ext n; rw [riemannLiouvilleIntegral_same, mul_zero]
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let M' : ℝ := max M 0
    have hM'_bd : ∀ s ∈ Icc 0 T, |g s| ≤ M' := fun s hs ↦
      (Real.norm_eq_abs (g s) ▸ hM s hs).trans (le_max_left _ _)
    let F : ℕ → ℝ → ℝ := fun n s ↦
      w ^ n * (((t - s) ^ (α * ((n : ℝ) + 1) - 1) / Real.Gamma (α * ((n : ℝ) + 1))) * g s)
    have hαn : ∀ n : ℕ, 0 < α * ((n : ℝ) + 1) := fun n ↦ mul_pos hα (by positivity)
    have hg_t : ContinuousOn g (Icc 0 t) := hg.mono (Icc_subset_Icc_right ht.2)
    have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioo 0 t)) := fun n ↦ by
      have hrl := ContinuousOn.riemannLiouvilleIntegrable (hαn n) hg_t
      rw [riemannLiouvilleIntegrable_iff] at hrl
      simpa [F, smul_eq_mul, IntegrableOn] using hrl.const_mul (w ^ n)
    have hF_norm_le : ∀ n : ℕ, ∫ s in Ioo 0 t, ‖F n s‖ ≤
        (M' * t ^ α) * ((|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1))) := fun n ↦ by
      have hG : 0 < Real.Gamma (α * ((n : ℝ) + 1)) := Real.Gamma_pos_of_pos (hαn n)
      have hnorm_eq : ∫ s in Ioo 0 t, ‖F n s‖ =
          |w| ^ n * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 (fun s ↦ |g s|) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hk : 0 ≤ (t - s) ^ (α * ((n : ℝ) + 1) - 1) / Real.Gamma (α * ((n : ℝ) + 1)) :=
          div_nonneg (Real.rpow_nonneg hts.le _) hG.le
        simp only [F, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_pow, abs_of_nonneg hk]
      have hrl_le : ‖riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 (fun s ↦ |g s|) t‖ ≤
          M' * (t - 0) ^ (α * ((n : ℝ) + 1)) / Real.Gamma (α * ((n : ℝ) + 1) + 1) :=
        norm_riemannLiouvilleIntegral_le (hαn n) ht_pos.le fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact hM'_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hrl_nn : 0 ≤ riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 (fun s ↦ |g s|) t :=
        riemannLiouvilleIntegral_nonneg (hαn n) fun s _ ↦ abs_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hrl_nn, sub_zero] at hrl_le
      have hpow_eq : |w| ^ n * (M' * t ^ (α * ((n : ℝ) + 1)) /
            Real.Gamma (α * ((n : ℝ) + 1) + 1)) =
          (M' * t ^ α) * ((|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1))) := by
        have ht_pow : t ^ (α * ((n : ℝ) + 1)) = t ^ α * (t ^ α) ^ n := by
          rw [show α * ((n : ℝ) + 1) = α + α * (n : ℝ) by ring,
            Real.rpow_add ht_pos, Real.rpow_mul ht_pos.le, Real.rpow_natCast]
        rw [ht_pow, mul_pow, show α * ((n : ℝ) + 1) + 1 = α * (n : ℝ) + (α + 1) by ring]
        ring
      rw [hnorm_eq, ← hpow_eq]
      exact mul_le_mul_of_nonneg_left hrl_le (pow_nonneg (abs_nonneg w) n)
    have hF_sum : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖F n s‖ :=
      Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
        ((Real.hasSum_mittagLeffler hα (α + 1) (|w| * t ^ α)).summable.mul_left (M' * t ^ α))
    have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hint_term : (fun n : ℕ ↦ ∫ s in Ioo 0 t, F n s) =
        fun n : ℕ ↦ w ^ n * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t := by
      ext n
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [F, smul_eq_mul]
    have hsum_pt : ∫ s in Ioo 0 t, (∑' n : ℕ, F n s) = mittagLefflerConvolution α w g t := by
      rw [mittagLefflerConvolution_apply]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hml := (Real.hasSum_mittagLeffler hα α (w * (t - s) ^ α)).tsum_eq
      calc (∑' n : ℕ, F n s)
          = ((t - s) ^ (α - 1) * g s) *
              ∑' n : ℕ, (w * (t - s) ^ α) ^ n / Real.Gamma (α * (n : ℝ) + α) := by
            rw [← tsum_mul_left]
            congr 1; ext n
            have hrp : (t - s) ^ (α - 1) * ((t - s) ^ α) ^ n =
                (t - s) ^ (α * ((n : ℝ) + 1) - 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hts.le, ← Real.rpow_add hts]
              congr 1; ring
            dsimp only [F]
            rw [mul_pow, ← hrp, show α * ((n : ℝ) + 1) = α * (n : ℝ) + α by ring]
            ring
        _ = (t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) * g s := by
            rw [hml]; ring
    rwa [hint_term, hsum_pt] at hhas

/-- For `α > 0`, `T ≥ 0`, and `g` continuous on `[0, T]`, `ODE.mittagLefflerConvolution α w g`
is continuous on `[0, T]`. -/
theorem continuousOn_mittagLefflerConvolution {α w T : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (mittagLefflerConvolution α w g) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hM'_bd : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ M' := fun s hs ↦ (hM s hs).trans (le_max_left _ _)
  let u : ℕ → ℝ := fun n ↦
    (M' * T ^ α) * ((|w| * T ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1)))
  have hu_sum : Summable u :=
    (Real.hasSum_mittagLeffler hα (α + 1) (|w| * T ^ α)).summable.mul_left (M' * T ^ α)
  have hterm_cont : ∀ n : ℕ, ContinuousOn
      (fun t ↦ w ^ n * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t) (Icc 0 T) := fun n ↦
    continuousOn_const.mul
      (continuousOn_riemannLiouvilleIntegral (mul_pos hα (by positivity)) hT hg)
  have hterm_bd : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T →
      ‖w ^ n * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t‖ ≤ u n := by
    intro n t ht
    have hαn : 0 < α * ((n : ℝ) + 1) := mul_pos hα (by positivity)
    have hG : 0 < Real.Gamma (α * ((n : ℝ) + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, Real.norm_eq_abs (w ^ n), abs_pow]
    have hrl_le : ‖riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t‖ ≤
        M' * (t - 0) ^ (α * ((n : ℝ) + 1)) / Real.Gamma (α * ((n : ℝ) + 1) + 1) :=
      norm_riemannLiouvilleIntegral_le hαn ht.1 fun s hs ↦
        hM'_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have htT : t ^ (α * ((n : ℝ) + 1)) ≤ T ^ (α * ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow ht.1 ht.2 hαn.le
    have hT_pow : T ^ (α * ((n : ℝ) + 1)) = T ^ α * (T ^ α) ^ n := by
      rcases eq_or_lt_of_le hT with rfl | hT_pos
      · rw [Real.zero_rpow hαn.ne', Real.zero_rpow hα.ne', zero_mul]
      · rw [show α * ((n : ℝ) + 1) = α + α * (n : ℝ) by ring,
          Real.rpow_add hT_pos, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
    rw [sub_zero] at hrl_le
    calc |w| ^ n * ‖riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g t‖
        ≤ |w| ^ n * (M' * T ^ (α * ((n : ℝ) + 1)) / Real.Gamma (α * ((n : ℝ) + 1) + 1)) := by
          gcongr
          exact hrl_le.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htT hM'_nn) hG.le)
      _ = u n := by
          dsimp only [u]
          rw [hT_pow, mul_pow, show α * ((n : ℝ) + 1) + 1 = α * (n : ℝ) + (α + 1) by ring]
          ring
  exact (continuousOn_tsum hterm_cont hu_sum hterm_bd).congr fun t ht ↦
    (hasSum_mittagLefflerConvolution_series hα hg ht).tsum_eq.symm

/-- Fixed-point Volterra identity for `ODE.mittagLefflerConvolution`: for `α > 0`, `T ≥ 0`,
and `g` continuous on `[0, T]`,
`mittagLefflerConvolution α w g t = I_{0^+}^α (w * mittagLefflerConvolution α w g + g)(t)`
for every `t ∈ [0, T]`. -/
theorem mittagLefflerConvolution_eq_riemannLiouvilleIntegral {α w T : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mittagLefflerConvolution α w g t =
      riemannLiouvilleIntegral α 0 (fun s ↦ w * mittagLefflerConvolution α w g s + g s) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [mittagLefflerConvolution_zero_right, riemannLiouvilleIntegral_same]
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right _ _
    have hM'_bd : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ M' := fun s hs ↦ (hM s hs).trans (le_max_left _ _)
    let H : ℕ → ℝ → ℝ := fun n s ↦
      ((t - s) ^ (α - 1) / Real.Gamma α) *
        (w ^ (n + 1) * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g s)
    have hαn : ∀ n : ℕ, 0 < α * ((n : ℝ) + 1) := fun n ↦ mul_pos hα (by positivity)
    have hH_int : ∀ n : ℕ, Integrable (H n) (volume.restrict (Ioo 0 t)) := fun n ↦ by
      have hc : ContinuousOn
          (fun s ↦ w ^ (n + 1) * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g s)
          (Icc 0 t) :=
        continuousOn_const.mul ((continuousOn_riemannLiouvilleIntegral (hαn n) hT hg).mono
          (Icc_subset_Icc_right ht.2))
      have hrl := ContinuousOn.riemannLiouvilleIntegrable hα hc
      rw [riemannLiouvilleIntegrable_iff] at hrl
      simpa [H, smul_eq_mul, IntegrableOn] using hrl
    let C_term : ℕ → ℝ := fun n ↦
      (|w| * M' * t ^ α) * ((|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1)))
    have hH_norm_le : ∀ n : ℕ, ∫ s in Ioo 0 t, ‖H n s‖ ≤
        (t ^ α / Real.Gamma (α + 1)) * C_term n := fun n ↦ by
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hc_bd : ∀ s ∈ Ioo 0 t,
          ‖w ^ (n + 1) * riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g s‖ ≤ C_term n := by
        intro s hs
        rw [norm_mul, Real.norm_eq_abs (w ^ (n + 1)), abs_pow]
        have h1 := norm_riemannLiouvilleIntegral_le (hαn n) hs.1.le fun r hr ↦
          hM'_bd r ⟨hr.1.le, (hr.2.trans hs.2).le.trans ht.2⟩
        have hGn : 0 < Real.Gamma (α * ((n : ℝ) + 1) + 1) :=
          Real.Gamma_pos_of_pos (by positivity)
        rw [sub_zero] at h1
        have h2 : ‖riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g s‖ ≤
            M' * t ^ (α * ((n : ℝ) + 1)) / Real.Gamma (α * ((n : ℝ) + 1) + 1) :=
          h1.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2.le (hαn n).le) hM'_nn)
            hGn.le)
        have ht_pow : t ^ (α * ((n : ℝ) + 1)) = t ^ α * (t ^ α) ^ n := by
          rw [show α * ((n : ℝ) + 1) = α + α * (n : ℝ) by ring,
            Real.rpow_add ht_pos, Real.rpow_mul ht_pos.le, Real.rpow_natCast]
        calc |w| ^ (n + 1) * ‖riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g s‖
            ≤ |w| ^ (n + 1) *
                (M' * t ^ (α * ((n : ℝ) + 1)) / Real.Gamma (α * ((n : ℝ) + 1) + 1)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg w) _)
          _ = C_term n := by
              dsimp only [C_term]
              rw [ht_pow, pow_succ, mul_pow,
                show α * ((n : ℝ) + 1) + 1 = α * (n : ℝ) + (α + 1) by ring]
              ring
      have hdom : IntegrableOn
          (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * C_term n) (Ioo 0 t) := by
        have hrl := ContinuousOn.riemannLiouvilleIntegrable hα
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ C_term n) (Icc 0 t))
        rw [riemannLiouvilleIntegrable_iff] at hrl
        simpa [smul_eq_mul] using hrl
      have hint_le : ∫ s in Ioo 0 t, ‖H n s‖ ≤
          ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * C_term n := by
        refine integral_mono_ae (hH_int n).norm hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hk : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (Real.rpow_nonneg hts.le _) hGα.le
        dsimp only [H]
        rw [norm_mul, Real.norm_eq_abs ((t - s) ^ (α - 1) / Real.Gamma α), abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left (hc_bd s hs) hk
      have hrhs_c : ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * C_term n =
          riemannLiouvilleIntegral α 0 (fun _ ↦ C_term n) t := by
        rw [riemannLiouvilleIntegral_def]
        simp [smul_eq_mul]
      rw [hrhs_c, riemannLiouvilleIntegral_const hα ht_pos.le (C_term n), sub_zero,
        smul_eq_mul] at hint_le
      exact hint_le
    have hH_sum : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖H n s‖ :=
      Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hH_norm_le
        (((Real.hasSum_mittagLeffler hα (α + 1) (|w| * t ^ α)).summable.mul_left
          (|w| * M' * t ^ α)).mul_left (t ^ α / Real.Gamma (α + 1)))
    have hhas := hasSum_integral_of_summable_integral_norm hH_int hH_sum
    have hint_term : (fun n : ℕ ↦ ∫ s in Ioo 0 t, H n s) =
        fun n : ℕ ↦ w ^ (n + 1) * riemannLiouvilleIntegral (α * (((n + 1 : ℕ) : ℝ) + 1)) 0 g t := by
      ext n
      have hpull : ∫ s in Ioo 0 t, H n s =
          w ^ (n + 1) * riemannLiouvilleIntegral α 0
            (riemannLiouvilleIntegral (α * ((n : ℝ) + 1)) 0 g) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp only [H]; rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα (hαn n) hg ht,
        show α + α * ((n : ℝ) + 1) = α * (((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring]
    have hsum_pt : ∫ s in Ioo 0 t, (∑' n : ℕ, H n s) =
        riemannLiouvilleIntegral α 0 (fun s ↦ w * mittagLefflerConvolution α w g s) t := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hconv_s := (hasSum_mittagLefflerConvolution_series (w := w) hα hg
        ⟨hs.1.le, hs.2.le.trans ht.2⟩).tsum_eq
      dsimp only [H]
      rw [smul_eq_mul, ← hconv_s, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; ext n; rw [pow_succ']; ring
    rw [hint_term, hsum_pt] at hhas
    have hfull := hasSum_mittagLefflerConvolution_series (w := w) hα hg ht
    have hzero_add := hfull.summable.tsum_eq_zero_add
    rw [hfull.tsum_eq, hhas.tsum_eq] at hzero_add
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one] at hzero_add
    have hrl_w : RiemannLiouvilleIntegrable α 0
        (fun s ↦ w * mittagLefflerConvolution α w g s) t :=
      ContinuousOn.riemannLiouvilleIntegrable hα
        (continuousOn_const.mul ((continuousOn_mittagLefflerConvolution hα hT hg).mono
          (Icc_subset_Icc_right ht.2)))
    have hrl_g : RiemannLiouvilleIntegrable α 0 g t :=
      ContinuousOn.riemannLiouvilleIntegrable hα (hg.mono (Icc_subset_Icc_right ht.2))
    change _ = riemannLiouvilleIntegral α 0 ((fun s ↦ w * mittagLefflerConvolution α w g s) + g) t
    linarith [hzero_add, riemannLiouvilleIntegral_add hrl_w hrl_g]

/-- Evaluation of `ODE.mittagLefflerConvolution` on the constant drift `fun _ ↦ w`:
for `α > 0`, `w : ℝ`, and `t ≥ 0`,
`1 + mittagLefflerConvolution α w (fun _ ↦ w) t = Real.mittagLefflerOne α (w * t ^ α)`. -/
theorem one_add_mittagLefflerConvolution_const {α w t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    1 + mittagLefflerConvolution α w (fun _ ↦ w) t = Real.mittagLefflerOne α (w * t ^ α) := by
  have hconv := (hasSum_mittagLefflerConvolution_series (w := w) hα
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ w) (Icc 0 t)) ⟨ht, le_rfl⟩).tsum_eq
  have hml := (Real.hasSum_mittagLeffler hα 1 (w * t ^ α)).summable.tsum_eq_zero_add
  rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 (w * t ^ α)).tsum_eq, hml,
    ← hconv]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one]
  congr 1
  congr 1; ext n
  have hαn : 0 < α * ((n : ℝ) + 1) := mul_pos hα (by positivity)
  rw [riemannLiouvilleIntegral_const hαn ht w, sub_zero, smul_eq_mul]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow hαn.ne', Real.zero_rpow hα.ne', mul_zero, zero_pow (Nat.succ_ne_zero n)]
    ring
  · have ht_pow : t ^ (α * ((n : ℝ) + 1)) = (t ^ α) ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1; push_cast; ring
    rw [ht_pow, mul_pow, pow_succ]
    push_cast
    ring

/-- **Riemann–Liouville integral of `s ↦ w * E_α(w * s ^ α)`**: for `α > 0`, `w : ℝ`, and
`t ∈ Set.Ici 0`, `I_{0^+}^α (s ↦ w * Real.mittagLefflerOne α (w * s ^ α))(t) =
Real.mittagLefflerOne α (w * t ^ α) - 1`. -/
theorem riemannLiouvilleIntegral_mul_mittagLefflerOne {α w t : ℝ} (hα : 0 < α)
    (ht : t ∈ Ici 0) :
    riemannLiouvilleIntegral α 0 (fun s ↦ w * Real.mittagLefflerOne α (w * s ^ α)) t =
      Real.mittagLefflerOne α (w * t ^ α) - 1 := by
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hfixed := mittagLefflerConvolution_eq_riemannLiouvilleIntegral (w := w) hα ht0
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ w) (Icc 0 t)) ⟨ht0, le_rfl⟩
  have hcongr : riemannLiouvilleIntegral α 0
        (fun s ↦ w * mittagLefflerConvolution α w (fun _ ↦ w) s + w) t =
      riemannLiouvilleIntegral α 0 (fun s ↦ w * Real.mittagLefflerOne α (w * s ^ α)) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [← one_add_mittagLefflerConvolution_const hα hs.1.le]
    ring
  linarith [one_add_mittagLefflerConvolution_const (w := w) hα ht0, hfixed, hcongr]

/-- **Linear homogeneous Caputo IVP solution**: for `α > 0` and any `w, x₀ : ℝ`, the Mittag-Leffler
curve `t ↦ x₀ * Real.mittagLefflerOne α (w * t ^ α)` solves
`ODE.SolvesCaputoIVP α (fun y ↦ w * y) x₀` globally on `[0, ∞)`. -/
theorem solvesCaputoIVP_mul_mittagLefflerOne {α : ℝ} (hα : 0 < α) (w x₀ : ℝ) :
    SolvesCaputoIVP α (fun y ↦ w * y) x₀
      (fun t ↦ x₀ * Real.mittagLefflerOne α (w * t ^ α)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine continuousOn_const.mul ?_
    exact (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le))
  · simp [Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero]
  · intro t ht
    have hcomp : ((fun y : ℝ ↦ w * y) ∘ fun s ↦ x₀ * Real.mittagLefflerOne α (w * s ^ α)) =
        x₀ • fun s ↦ w * Real.mittagLefflerOne α (w * s ^ α) := by
      ext s; simp [smul_eq_mul]; ring
    rw [hcomp, riemannLiouvilleIntegral_const_smul,
      riemannLiouvilleIntegral_mul_mittagLefflerOne hα ht, smul_eq_mul]
    ring

/-- **Evaluation of `ODE.caputoIVPSolution` on linear drifts**: for `α > 0`, `w, x₀ : ℝ`, and
`t ∈ Set.Ici 0`,
`caputoIVPSolution α (fun y ↦ w * y) x₀ t = x₀ * Real.mittagLefflerOne α (w * t ^ α)`. -/
theorem caputoIVPSolution_linear {α : ℝ} (hα : 0 < α) (w x₀ : ℝ) {t : ℝ} (ht : t ∈ Ici 0) :
    caputoIVPSolution α (fun y ↦ w * y) x₀ t = x₀ * Real.mittagLefflerOne α (w * t ^ α) := by
  have hlip : ∀ u v : ℝ, |w * u - w * v| ≤ |w| * |u - v| := fun u v ↦ by
    rw [← mul_sub, abs_mul]
  exact ((eqOn_caputoIVPSolution_of_solvesCaputoIVP hα hlip
    (solvesCaputoIVP_mul_mittagLefflerOne hα w x₀)) ht).symm

/-- **Pointwise Caputo derivative of `s ↦ x₀ * E_α(w * s ^ α)` on `(0, ∞)`**: for `0 < α < 1`,
`w, x₀ : ℝ`, and `t > 0`, `caputoDeriv α 0 (fun s ↦ x₀ * Real.mittagLefflerOne α (w * s ^ α)) t =
w * (x₀ * Real.mittagLefflerOne α (w * t ^ α))`. -/
theorem caputoDeriv_mul_mittagLefflerOne_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s ↦ x₀ * Real.mittagLefflerOne α (w * s ^ α)) t =
      w * (x₀ * Real.mittagLefflerOne α (w * t ^ α)) := by
  rw [caputoDeriv_def]
  have hderiv_eq : riemannLiouvilleIntegral (1 - α) 0
        (deriv (fun s ↦ x₀ * Real.mittagLefflerOne α (w * s ^ α))) t =
      (x₀ * w) * riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (w * s ^ α)) t := by
    rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hd := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1).const_mul x₀
    rw [hd.deriv]
    simp [smul_eq_mul]; ring
  rw [hderiv_eq]
  have h1α : 0 < 1 - α := by linarith
  let K : ℕ → ℝ → ℝ := fun n s ↦
    (w ^ n / Real.Gamma (α * (n : ℝ) + α)) *
      (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (s - 0) ^ (α * (n : ℝ) + α - 1))
  have hβ_gt : ∀ n : ℕ, -1 < α * (n : ℝ) + α - 1 := fun n ↦ by
    have : 0 ≤ α * (n : ℝ) := mul_nonneg hα0.le (Nat.cast_nonneg n)
    linarith
  have hrl_pow : ∀ n : ℕ, IntegrableOn
      (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        (s - 0) ^ (α * (n : ℝ) + α - 1)) (Ioo 0 t) := fun n ↦ by
    by_contra hnot
    have hval := riemannLiouvilleIntegral_sub_rpow h1α (hβ_gt n) ht
    rw [riemannLiouvilleIntegral_def] at hval
    have hzero : ∫ s in Ioo 0 t,
        ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • (s - 0) ^ (α * (n : ℝ) + α - 1) = 0 :=
      integral_undef (by simpa [smul_eq_mul, IntegrableOn] using hnot)
    rw [hzero, sub_zero] at hval
    have hpos : 0 < Real.Gamma (α * (n : ℝ) + α - 1 + 1) /
        Real.Gamma (1 - α + (α * (n : ℝ) + α - 1) + 1) *
          t ^ (1 - α + (α * (n : ℝ) + α - 1)) := by
      refine mul_pos (div_pos (Real.Gamma_pos_of_pos ?_) (Real.Gamma_pos_of_pos ?_))
        (Real.rpow_pos_of_pos ht _) <;> linarith [hβ_gt n]
    linarith
  have hK_int : ∀ n : ℕ, Integrable (K n) (volume.restrict (Ioo 0 t)) := fun n ↦
    (hrl_pow n).const_mul _
  have hK_int_eval : ∀ (u : ℝ) (n : ℕ),
      ∫ s in Ioo 0 t, (u ^ n / Real.Gamma (α * (n : ℝ) + α)) *
          (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (s - 0) ^ (α * (n : ℝ) + α - 1)) =
        (u * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1) := fun u n ↦ by
    have hpull : ∫ s in Ioo 0 t, (u ^ n / Real.Gamma (α * (n : ℝ) + α)) *
          (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (s - 0) ^ (α * (n : ℝ) + α - 1)) =
        (u ^ n / Real.Gamma (α * (n : ℝ) + α)) *
          riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ (s - 0) ^ (α * (n : ℝ) + α - 1)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [smul_eq_mul]
    have hG : 0 < Real.Gamma (α * (n : ℝ) + α) := Real.Gamma_pos_of_pos (by linarith [hβ_gt n])
    have ht_pow : t ^ (α * (n : ℝ)) = (t ^ α) ^ n := by
      rw [Real.rpow_mul ht.le, Real.rpow_natCast]
    rw [hpull, riemannLiouvilleIntegral_sub_rpow h1α (hβ_gt n) ht, sub_zero,
      show α * (n : ℝ) + α - 1 + 1 = α * (n : ℝ) + α by ring,
      show 1 - α + (α * (n : ℝ) + α - 1) + 1 = α * (n : ℝ) + 1 by ring,
      show 1 - α + (α * (n : ℝ) + α - 1) = α * (n : ℝ) by ring,
      ht_pow, mul_pow]
    field_simp [hG.ne']
  have hK_norm : (fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖K n s‖) =
      fun n : ℕ ↦ (|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1) := by
    ext n
    rw [← hK_int_eval |w| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    have hG2 : 0 < Real.Gamma (α * (n : ℝ) + α) := Real.Gamma_pos_of_pos (by linarith [hβ_gt n])
    have hk1 : 0 ≤ (t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α) :=
      div_nonneg (Real.rpow_nonneg hts.le _) hG1.le
    have hk2 : 0 ≤ (s - 0) ^ (α * (n : ℝ) + α - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _
    simp only [K, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hG2,
      abs_of_nonneg hk1, abs_of_nonneg hk2]
  have hK_sum : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖K n s‖ := by
    rw [hK_norm]
    exact (Real.hasSum_mittagLeffler hα0 1 (|w| * t ^ α)).summable
  have hhas := hasSum_integral_of_summable_integral_norm hK_int hK_sum
  have hint_w : (fun n : ℕ ↦ ∫ s in Ioo 0 t, K n s) =
      fun n : ℕ ↦ (w * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1) := by
    ext n; exact hK_int_eval w n
  have hsum_pt : ∫ s in Ioo 0 t, (∑' n : ℕ, K n s) =
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (w * s ^ α)) t := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hml := (Real.hasSum_mittagLeffler hα0 α (w * s ^ α)).tsum_eq
    rw [smul_eq_mul, ← hml, ← mul_assoc, ← tsum_mul_left]
    congr 1; ext n
    have hsp : (s ^ α) ^ n * s ^ (α - 1) = (s - 0) ^ (α * (n : ℝ) + α - 1) := by
      rw [sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
      congr 1; ring
    dsimp only [K]
    rw [← hsp, mul_pow]
    ring
  rw [hint_w, hsum_pt] at hhas
  have hml_one := (Real.hasSum_mittagLeffler hα0 1 (w * t ^ α)).unique hhas
  rw [← Real.mittagLefflerOne_def] at hml_one
  rw [← hml_one]
  ring

/-- **Variation-of-constants formula for linear inhomogeneous Caputo Volterra equations**:
if `α > 0`, `v` and `g` are continuous on `Set.Ico 0 T`, and
`v t = x₀ + I_{0^+}^α (w * v + g)(t)` for every `t ∈ Set.Ico 0 T`, then
`v t = x₀ * Real.mittagLefflerOne α (w * t ^ α) + mittagLefflerConvolution α w g t`
for every `t ∈ Set.Ico 0 T`. -/
theorem eq_mittagLeffler_add_convolution_of_volterra {α w x₀ T : ℝ} {g v : ℝ → ℝ}
    (hα : 0 < α) (hv : ContinuousOn v (Ico 0 T)) (hg : ContinuousOn g (Ico 0 T))
    (hvol : ∀ t ∈ Ico 0 T, v t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ w * v s + g s) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    v t = x₀ * Real.mittagLefflerOne α (w * t ^ α) + mittagLefflerConvolution α w g t := by
  let S : ℝ := (t + T) / 2
  have htS : t < S := by dsimp [S]; linarith [ht.2]
  have hST : S < T := by dsimp [S]; linarith [ht.2]
  have hS0 : 0 ≤ S := ht.1.trans htS.le
  have hcc : Icc 0 S ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hST⟩
  have hg_cc : ContinuousOn g (Icc 0 S) := hg.mono hcc
  let y : ℝ → ℝ := fun s ↦
    x₀ * Real.mittagLefflerOne α (w * s ^ α) + mittagLefflerConvolution α w g s
  have hy_cont : ContinuousOn y (Icc 0 S) :=
    ((solvesCaputoIVP_mul_mittagLefflerOne hα w x₀).continuousOn_Icc S).add
      (continuousOn_mittagLefflerConvolution hα hS0 hg_cc)
  have hy_vol : ∀ s ∈ Ico 0 S,
      y s = x₀ + riemannLiouvilleIntegral α 0 (fun r ↦ w * y r + g r) s := by
    intro s hs
    have hs_cc : s ∈ Icc 0 S := Ico_subset_Icc_self hs
    have hhom := (solvesCaputoIVP_mul_mittagLefflerOne hα w x₀).eq_at hs.1
    have hinhom := mittagLefflerConvolution_eq_riemannLiouvilleIntegral (w := w) hα hS0 hg_cc hs_cc
    have hrl1 : RiemannLiouvilleIntegrable α 0
        (fun r ↦ w * (x₀ * Real.mittagLefflerOne α (w * r ^ α))) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα (continuousOn_const.mul
        (((solvesCaputoIVP_mul_mittagLefflerOne hα w x₀).continuousOn_Icc S).mono
          (Icc_subset_Icc_right hs_cc.2)))
    have hrl2 : RiemannLiouvilleIntegrable α 0
        (fun r ↦ w * mittagLefflerConvolution α w g r + g r) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα
        ((continuousOn_const.mul ((continuousOn_mittagLefflerConvolution hα hS0 hg_cc).mono
          (Icc_subset_Icc_right hs_cc.2))).add (hg_cc.mono (Icc_subset_Icc_right hs_cc.2)))
    have hadd := riemannLiouvilleIntegral_add hrl1 hrl2
    have hcongr : riemannLiouvilleIntegral α 0
          ((fun r ↦ w * (x₀ * Real.mittagLefflerOne α (w * r ^ α))) +
            fun r ↦ w * mittagLefflerConvolution α w g r + g r) s =
        riemannLiouvilleIntegral α 0 (fun r ↦ w * y r + g r) s :=
      riemannLiouvilleIntegral_congr fun r _ ↦ by dsimp [y, Pi.add_apply]; ring
    dsimp only [Function.comp_def] at hhom
    dsimp only [y]
    linarith [hhom, hinhom, hadd, hcongr]
  have hdiff_sol : SolvesCaputoIVPOn α (fun z ↦ w * z) 0 S (fun s ↦ v s - y s) := by
    refine ⟨(hv.mono (Ico_subset_Ico_right hST.le)).sub (hy_cont.mono Ico_subset_Icc_self),
      ?_, fun s hs ↦ ?_⟩
    · have hv0 := hvol 0 ⟨le_rfl, hS0.trans_lt hST⟩
      have hy0 := hy_vol 0 ⟨le_rfl, ht.1.trans_lt htS⟩
      rw [riemannLiouvilleIntegral_same, add_zero] at hv0 hy0
      linarith
    · have hvs := hvol s (Ico_subset_Ico_right hST.le hs)
      have hys := hy_vol s hs
      have hrl_v : RiemannLiouvilleIntegrable α 0 (fun r ↦ w * v r + g r) s :=
        ContinuousOn.riemannLiouvilleIntegrable hα
          ((continuousOn_const.mul
            (hv.mono fun r (hr : r ∈ Icc 0 s) ↦ ⟨hr.1, hr.2.trans_lt (hs.2.trans hST)⟩)).add
            (hg_cc.mono (Icc_subset_Icc_right hs.2.le)))
      have hrl_y : RiemannLiouvilleIntegrable α 0 (fun r ↦ w * y r + g r) s :=
        ContinuousOn.riemannLiouvilleIntegrable hα
          ((continuousOn_const.mul (hy_cont.mono (Icc_subset_Icc_right hs.2.le))).add
            (hg_cc.mono (Icc_subset_Icc_right hs.2.le)))
      have hsub := riemannLiouvilleIntegral_sub hrl_v hrl_y
      have hcongr : riemannLiouvilleIntegral α 0
            ((fun r ↦ w * v r + g r) - fun r ↦ w * y r + g r) s =
          riemannLiouvilleIntegral α 0 ((fun z ↦ w * z) ∘ fun r ↦ v r - y r) s :=
        riemannLiouvilleIntegral_congr fun r _ ↦ by dsimp [Pi.sub_apply, Function.comp_def]; ring
      rw [zero_add, ← hcongr, hsub]
      linarith
  have hzero_sol : SolvesCaputoIVPOn α (fun z ↦ w * z) 0 S (fun _ ↦ 0) :=
    (solvesCaputoIVP_const_of_eq_zero (mul_zero w)).solvesCaputoIVPOn S
  have heq := hdiff_sol.eqOn_Ico_of_lipschitz hα hzero_sol
    ⟨|w|, fun s _ ↦ by rw [← mul_sub, abs_mul]⟩ ⟨ht.1, htS⟩
  dsimp only [y] at heq
  linarith

/-- **Strict positivity of `E_α(-x)` on `[0, ∞)` for `0 < α ≤ 1`**:
for `α ∈ Set.Ioc 0 1` and `x ≥ 0`, `0 < Real.mittagLefflerOne α (-x)`. -/
theorem mittagLefflerOne_neg_pos {α x : ℝ} (hα : α ∈ Ioc 0 1) (hx : 0 ≤ x) :
    0 < Real.mittagLefflerOne α (-x) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [Real.mittagLefflerOne_one]
    exact Real.exp_pos (-x)
  · obtain ⟨C₁, hC₁_pos, hbd⟩ :=
      Real.exists_div_Gamma_mul_le_mittagLefflerOne_neg hα.1 le_rfl hα1
    have hlow := hbd α ⟨le_rfl, le_rfl⟩ x hx
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    exact lt_of_lt_of_le (div_pos hC₁_pos (mul_pos hG (by linarith))) hlow

/-- For `α ∈ Set.Ioc 0 1`, `c ≥ 0`, and `t ≥ 0`,
`0 < Real.mittagLefflerOne α (-c * t ^ α)`. -/
theorem mittagLefflerOne_neg_mul_rpow_pos {α c t : ℝ} (hα : α ∈ Ioc 0 1) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    0 < Real.mittagLefflerOne α (-c * t ^ α) := by
  rw [neg_mul]
  exact mittagLefflerOne_neg_pos hα (mul_nonneg hc (Real.rpow_nonneg ht α))

/-- For `α ∈ Set.Ioc 0 1`, `c ≥ 0`, and `t ≥ 0`,
`Real.mittagLefflerOne α (-c * t ^ α) ≤ 1`. -/
theorem mittagLefflerOne_neg_mul_rpow_le_one {α c t : ℝ} (hα : α ∈ Ioc 0 1) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    Real.mittagLefflerOne α (-c * t ^ α) ≤ 1 := by
  rw [neg_mul]
  exact ProbabilityTheory.mittagLefflerOne_neg_le_one hα (mul_nonneg hc (Real.rpow_nonneg ht α))

/-- **Mittag-Leffler decay at infinity**: for `0 < α ≤ 1` and `c > 0`,
`Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α)) atTop (𝓝 0)`. -/
theorem tendsto_mittagLefflerOne_neg_rpow_atTop {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α)) atTop (𝓝 0) := by
  have hcomp : (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α)) =
      (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) ∘ fun t : ℝ ↦ c * t ^ α := by
    ext t; simp [neg_mul]
  rw [hcomp]
  exact (ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop ⟨hα0, hα1⟩).comp
    (Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hα0))

/-- Lower bound `1 + x / Γ(α + 1) ≤ E_α(x)` for `α > 0` and `x ≥ 0`. -/
theorem one_add_div_gamma_le_mittagLefflerOne {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    1 + x / Real.Gamma (α + 1) ≤ Real.mittagLefflerOne α x := by
  have hsum := Real.hasSum_mittagLeffler hα 1 x
  have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦
    div_nonneg (pow_nonneg hx n)
      (Real.Gamma_pos_of_pos (by have := mul_nonneg hα.le (Nat.cast_nonneg n); linarith)).le
  rw [Finset.sum_pair zero_ne_one, hsum.tsum_eq, ← Real.mittagLefflerOne_def] at hle
  simpa [Real.Gamma_one] using hle

/-- **Mittag-Leffler divergence for positive rate**: for `α > 0` and `c > 0`,
`Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (c * t ^ α)) atTop atTop`. -/
theorem tendsto_mittagLefflerOne_pos_rpow_atTop {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (c * t ^ α)) atTop atTop := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop 1
    (Tendsto.const_mul_atTop (div_pos hc hG) (tendsto_rpow_atTop hα)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [mul_div_right_comm] using
    one_add_div_gamma_le_mittagLefflerOne hα (mul_nonneg hc.le (Real.rpow_nonneg ht α))

end LinearCaputoAndMittagLeffler

/-! ### 2. Caputo Maximum/Minimum Principles and Quadratic Lyapunov Inequality (`0 < α < 1`) -/

section CaputoExtremumPrinciple

private lemma caputoDeriv_le_neg_rpow_div_gamma_of_nonneg_of_eq_zero {α T : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 T))
    (hφ_nn : ∀ s ∈ Icc 0 T, 0 ≤ φ s) (hφT : φ T = 0) :
    caputoDeriv α 0 φ T ≤ -(T ^ (-α) / Real.Gamma (1 - α)) * φ 0 ∧
      ((∃ s₀ ∈ Icc 0 T, 0 < φ s₀) → caputoDeriv α 0 φ T < 0) := by
  have h1α : 0 < 1 - α := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let dφ : ℝ → ℝ := derivWithin φ (Icc 0 T)
  have hdφ_cont : ContinuousOn dφ (Icc 0 T) :=
    hφ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hdφ_eq : ∀ s ∈ Ioo 0 T, dφ s = deriv φ s := fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_cont
  let M' : ℝ := max M 0
  have hM'_bd : ∀ s ∈ Icc 0 T, |dφ s| ≤ M' := fun s hs ↦
    (Real.norm_eq_abs (dφ s) ▸ hM s hs).trans (le_max_left _ _)
  have hφ_lipT : ∀ δ ∈ Ioo 0 T, |φ (T - δ)| ≤ M' * δ := by
    intro δ hδ
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hφ_c1.mono fun s hs ↦ ⟨by linarith [hδ.2, hs.1], hs.2⟩) (by linarith [hδ.1] : T - δ ≤ T)
    rw [hφT, zero_sub, intervalIntegral.integral_of_le (by linarith [hδ.1]),
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (hdφ_eq s ⟨by linarith [hδ.2, hs.1], hs.2⟩).symm] at hftc
    have hint : IntegrableOn (fun _ : ℝ ↦ M') (Ioo (T - δ) T) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hbd_int : ‖∫ s in Ioo (T - δ) T, dφ s‖ ≤ M' * δ := by
      refine (norm_integral_le_of_norm_le hint ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.norm_eq_abs _ ▸ hM'_bd s ⟨by linarith [hδ.2, hs.1], hs.2.le⟩
      · rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, show T - (T - δ) = δ by ring,
          ENNReal.toReal_ofReal hδ.1.le, smul_eq_mul]
        linarith
    have habs : |φ (T - δ)| = ‖∫ s in Ioo (T - δ) T, dφ s‖ := by
      rw [Real.norm_eq_abs, hftc, abs_neg]
    linarith
  have hcap_eq : caputoDeriv α 0 φ T =
      ∫ s in Ioo 0 T, ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [show 1 - α - 1 = -α by ring, smul_eq_mul, hdφ_eq s hs]
  have hdom_int : IntegrableOn
      (fun s ↦ ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s) (Ioo 0 T) := by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable h1α hdφ_cont
    rw [riemannLiouvilleIntegrable_iff] at hrl
    simpa [show 1 - α - 1 = -α by ring, smul_eq_mul] using hrl
  have htend_int : Tendsto
      (fun δ : ℝ ↦ ∫ s in Ioo 0 (T - δ), ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s)
      (𝓝[>] 0) (𝓝 (caputoDeriv α 0 φ T)) := by
    rw [hcap_eq]
    have hrew : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫ s in Ioo 0 (T - δ), ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s) =
          ∫ s in Ioo 0 T, (Ioo 0 (T - δ)).indicator
            (fun u ↦ ((T - u) ^ (-α) / Real.Gamma (1 - α)) * dφ u) s := by
      filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
      have hsub : Ioo 0 (T - δ) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith [hδ.1])
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖((T - u) ^ (-α) / Real.Gamma (1 - α)) * dφ u‖) ?_ ?_ hdom_int.norm ?_).congr'
      (hrew.mono fun _ h ↦ h.symm)
    · refine Eventually.of_forall fun δ ↦ ?_
      exact (hdom_int.aestronglyMeasurable.indicator measurableSet_Ioo)
    · refine Eventually.of_forall fun δ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact norm_indicator_le_norm_self _ u
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu.2)] with δ hδ
      have hmem : u ∈ Ioo 0 (T - δ) := ⟨hu.1, by linarith [hδ.2]⟩
      rw [indicator_of_mem hmem]
  have hibp : ∀ δ ∈ Ioo 0 T,
      (∫ s in Ioo 0 (T - δ), ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s) +
        (∫ s in Ioo 0 (T - δ), (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) =
      (δ ^ (-α) * φ (T - δ) - T ^ (-α) * φ 0) / Real.Gamma (1 - α) := by
    intro δ hδ
    let g : ℝ → ℝ := fun s ↦ ((T - s) ^ (-α) / Real.Gamma (1 - α)) * φ s
    have hsub_cc : Icc 0 (T - δ) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith [hδ.1])
    have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 (T - δ)) := by
      refine (((contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun s hs ↦ ?_).div_const
        _).mul (hφ_c1.mono hsub_cc)
      dsimp; linarith [hs.2, hδ.1]
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_c1 (by linarith [hδ.2])
    rw [intervalIntegral.integral_of_le (by linarith [hδ.2]),
      integral_Ioc_eq_integral_Ioo] at hftc
    have hder_pt : ∀ s ∈ Ioo 0 (T - δ), deriv g s =
        ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s +
          (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
      intro s hs
      have hts : 0 < T - s := by linarith [hs.2, hδ.1]
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, by linarith [hs.2, hδ.1]⟩
      have hd1 : HasDerivAt (fun u ↦ (T - u) ^ (-α) / Real.Gamma (1 - α))
          (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) s := by
        have hp := (((hasDerivAt_const s T).sub (hasDerivAt_id s)).rpow_const
          (p := -α) (Or.inl hts.ne')).div_const (Real.Gamma (1 - α))
        exact hp.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt φ (dφ s) s := by
        rw [hdφ_eq s hs_oo]
        exact ((hφ_c1 s (Ioo_subset_Icc_self hs_oo)).contDiffAt
          (Icc_mem_nhds hs_oo.1 hs_oo.2)).differentiableAt one_ne_zero |>.hasDerivAt
      exact ((hd1.mul hd2).congr_deriv (by ring)).deriv
    have hint1 : IntegrableOn
        (fun s ↦ ((T - s) ^ (-α) / Real.Gamma (1 - α)) * dφ s) (Ioo 0 (T - δ)) :=
      hdom_int.mono_set (Ioo_subset_Ioo_right (by linarith [hδ.1]))
    have hint2 : IntegrableOn
        (fun s ↦ (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Ioo 0 (T - δ)) := by
      have hc : ContinuousOn
          (fun s ↦ (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Icc 0 (T - δ)) :=
        (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by dsimp; linarith [hs.2, hδ.1]))).div_const _).mul
          (hφ_c1.continuousOn.mono hsub_cc))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [setIntegral_congr_fun measurableSet_Ioo hder_pt, integral_add hint1 hint2] at hftc
    dsimp only [g] at hftc
    rw [sub_zero, show T - (T - δ) = δ by ring] at hftc
    linarith [show (δ ^ (-α) / Real.Gamma (1 - α)) * φ (T - δ) -
        (T ^ (-α) / Real.Gamma (1 - α)) * φ 0 =
      (δ ^ (-α) * φ (T - δ) - T ^ (-α) * φ 0) / Real.Gamma (1 - α) by ring]
  have htend_rhs : Tendsto
      (fun δ : ℝ ↦ (δ ^ (-α) * φ (T - δ) - T ^ (-α) * φ 0) / Real.Gamma (1 - α))
      (𝓝[>] 0) (𝓝 (-(T ^ (-α) / Real.Gamma (1 - α)) * φ 0)) := by
    have htend_err : Tendsto (fun δ : ℝ ↦ δ ^ (-α) * φ (T - δ)) (𝓝[>] 0) (𝓝 0) := by
      have htend_rpow : Tendsto (fun δ : ℝ ↦ M' * δ ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ M' * δ ^ (1 - α)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1α.le))
        simpa [Real.zero_rpow h1α.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ htend_rpow
      filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _)]
      calc δ ^ (-α) * |φ (T - δ)|
          ≤ δ ^ (-α) * (M' * δ) :=
            mul_le_mul_of_nonneg_left (hφ_lipT δ hδ) (Real.rpow_pos_of_pos hδ.1 _).le
        _ = M' * (δ ^ (-α) * δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M' * δ ^ (1 - α) := by
            rw [← Real.rpow_add hδ.1, show -α + 1 = 1 - α by ring]
    have hlim :=
      (htend_err.sub (tendsto_const_nhds (x := T ^ (-α) * φ 0))).div_const (Real.Gamma (1 - α))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlim
  have hmain_le : caputoDeriv α 0 φ T ≤ -(T ^ (-α) / Real.Gamma (1 - α)) * φ 0 := by
    refine le_of_tendsto_of_tendsto htend_int htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
    have hpos_int : 0 ≤ ∫ s in Ioo 0 (T - δ),
        (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < T - s := by linarith [hs.2, hδ.1]
      exact mul_nonneg (div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos hts _).le) hG.le)
        (hφ_nn s ⟨hs.1.le, by linarith [hs.2, hδ.1]⟩)
    linarith [hibp δ hδ]
  refine ⟨hmain_le, fun ⟨s₀, hs₀_mem, hs₀_pos⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le (hφ_nn 0 ⟨le_rfl, hT.le⟩) with hφ0_pos | hφ0_zero
  · have hstrict : -(T ^ (-α) / Real.Gamma (1 - α)) * φ 0 < 0 := by
      have : 0 < (T ^ (-α) / Real.Gamma (1 - α)) * φ 0 :=
        mul_pos (div_pos (Real.rpow_pos_of_pos hT _) hG) hφ0_pos
      linarith
    exact hmain_le.trans_lt hstrict
  · have hs₀_ne_T : s₀ < T := lt_of_le_of_ne hs₀_mem.2 fun heq ↦ by
      rw [heq, hφT] at hs₀_pos; exact lt_irrefl 0 hs₀_pos
    have hs₀_ne_0 : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun heq ↦ by
      rw [← heq, ← hφ0_zero] at hs₀_pos; exact lt_irrefl 0 hs₀_pos
    have hcont_at : ContinuousAt φ s₀ :=
      (hφ_c1.continuousOn s₀ hs₀_mem).continuousAt (Icc_mem_nhds hs₀_ne_0 hs₀_ne_T)
    obtain ⟨η, hη_pos, hball⟩ := Metric.continuousAt_iff.mp hcont_at (φ s₀ / 2) (by linarith)
    let c : ℝ := max (s₀ - η / 2) (s₀ / 2)
    let d : ℝ := min (s₀ + η / 2) ((s₀ + T) / 2)
    have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hcs₀ : c < s₀ := max_lt (by linarith) (by linarith)
    have hs₀d : s₀ < d := lt_min (by linarith) (by linarith)
    have hdT : d < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hcd : c < d := hcs₀.trans hs₀d
    have hφ_ge : ∀ s ∈ Ioo c d, φ s₀ / 2 ≤ φ s := fun s hs ↦ by
      have hdist : dist s s₀ < η := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, le_max_left (s₀ - η / 2) (s₀ / 2)],
          by linarith [hs.2, min_le_left (s₀ + η / 2) ((s₀ + T) / 2)]⟩
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    let κ : ℝ := (α * T ^ (-α - 1) / Real.Gamma (1 - α)) * (φ s₀ / 2) * (d - c)
    have hκ_pos : 0 < κ := by
      dsimp only [κ]
      exact mul_pos (mul_pos (div_pos (mul_pos hα0 (Real.rpow_pos_of_pos hT _)) hG) (by linarith))
        (sub_pos.mpr hcd)
    have hle_neg_κ : caputoDeriv α 0 φ T ≤ -κ := by
      have htend_rhs' : Tendsto
          (fun δ : ℝ ↦ (δ ^ (-α) * φ (T - δ) - T ^ (-α) * φ 0) / Real.Gamma (1 - α) - κ)
          (𝓝[>] 0) (𝓝 (-κ)) := by
        simpa [← hφ0_zero] using htend_rhs.sub tendsto_const_nhds
      refine le_of_tendsto_of_tendsto htend_int htend_rhs' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hdT)] with δ hδ
      have hδ_T : δ ∈ Ioo 0 T := ⟨hδ.1, by linarith [hδ.2, hc_pos, hcd]⟩
      have hsub_cd : Ioo c d ⊆ Ioo 0 (T - δ) := fun s hs ↦
        ⟨hc_pos.trans hs.1, by linarith [hs.2, hδ.2]⟩
      have hint_big : IntegrableOn
          (fun s ↦ (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Ioo 0 (T - δ)) := by
        have hc_on : ContinuousOn
            (fun s ↦ (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Icc 0 (T - δ)) :=
          (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (by dsimp; linarith [hs.2, hδ_T.1]))).div_const _).mul
            (hφ_c1.continuousOn.mono (Icc_subset_Icc_right (by linarith [hδ_T.1]))))
        exact hc_on.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hmono_set : ∫ s in Ioo c d, (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s ≤
          ∫ s in Ioo 0 (T - δ), (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
        refine setIntegral_mono_set hint_big ?_ (Eventually.of_forall hsub_cd)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < T - s := by linarith [hs.2, hδ_T.1]
        exact mul_nonneg (div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos hts _).le) hG.le)
          (hφ_nn s ⟨hs.1.le, by linarith [hs.2, hδ_T.1]⟩)
      have hlow_cd : κ ≤ ∫ s in Ioo c d,
          (α * (T - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
        have hconst_int : ∫ _ in Ioo c d,
            (α * T ^ (-α - 1) / Real.Gamma (1 - α)) * (φ s₀ / 2) = κ := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hcd).le, smul_eq_mul]
          dsimp [κ]; ring
        rw [← hconst_int]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hint_big.mono_set hsub_cd) measurableSet_Ioo fun s hs ↦ ?_
        have hts_pos : 0 < T - s := by linarith [hs.2, hdT]
        have hts_le : T - s ≤ T := by linarith [hs.1, hc_pos]
        have hrp_ge : T ^ (-α - 1) ≤ (T - s) ^ (-α - 1) :=
          Real.rpow_le_rpow_of_nonpos hts_pos hts_le (by linarith)
        exact mul_le_mul
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_ge hα0.le) hG.le)
          (hφ_ge s hs) (by linarith)
          (div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos hts_pos _).le) hG.le)
      linarith [hibp δ hδ_T, hmono_set, hlow_cd]
    linarith

/-- **Quantitative Caputo maximum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`, and
`x` attains its maximum on `[0, T]` at `T` (`∀ s ∈ Icc 0 T, x s ≤ x T`), then
`(T ^ (-α) / Real.Gamma (1 - α)) * (x T - x 0) ≤ caputoDeriv α 0 x T`. -/
theorem rpow_neg_div_gamma_mul_sub_le_caputoDeriv_of_max {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmax : ∀ s ∈ Icc 0 T, x s ≤ x T) :
    (T ^ (-α) / Real.Gamma (1 - α)) * (x T - x 0) ≤ caputoDeriv α 0 x T := by
  let φ : ℝ → ℝ := fun s ↦ x T - x s
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 T) := contDiffOn_const.sub hx
  have hcap_φ : caputoDeriv α 0 φ T = -caputoDeriv α 0 x T := by
    rw [caputoDeriv_def, caputoDeriv_def, ← riemannLiouvilleIntegral_neg]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    dsimp only [φ, Pi.neg_apply]
    rw [deriv_const_sub]
  have hres := (caputoDeriv_le_neg_rpow_div_gamma_of_nonneg_of_eq_zero hα0 hα1 hT hφ_c1
    (fun s hs ↦ sub_nonneg.mpr (hmax s hs)) (sub_self (x T))).1
  rw [hcap_φ] at hres
  dsimp only [φ] at hres
  linarith

/-- **Weak Caputo maximum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`, and
`∀ s ∈ Icc 0 T, x s ≤ x T`, then `0 ≤ caputoDeriv α 0 x T`. -/
theorem caputoDeriv_nonneg_of_max {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmax : ∀ s ∈ Icc 0 T, x s ≤ x T) :
    0 ≤ caputoDeriv α 0 x T := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hsub : 0 ≤ x T - x 0 := sub_nonneg.mpr (hmax 0 ⟨le_rfl, hT.le⟩)
  exact (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hT _).le hG.le) hsub).trans
    (rpow_neg_div_gamma_mul_sub_le_caputoDeriv_of_max hα0 hα1 hT hx hmax)

/-- **Strong Caputo maximum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`,
`∀ s ∈ Icc 0 T, x s ≤ x T`, and `∃ s ∈ Icc 0 T, x s < x T`, then
`0 < caputoDeriv α 0 x T`. -/
theorem caputoDeriv_pos_of_max_of_exists_lt {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmax : ∀ s ∈ Icc 0 T, x s ≤ x T) (hlt : ∃ s ∈ Icc 0 T, x s < x T) :
    0 < caputoDeriv α 0 x T := by
  let φ : ℝ → ℝ := fun s ↦ x T - x s
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 T) := contDiffOn_const.sub hx
  have hcap_φ : caputoDeriv α 0 φ T = -caputoDeriv α 0 x T := by
    rw [caputoDeriv_def, caputoDeriv_def, ← riemannLiouvilleIntegral_neg]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    dsimp only [φ, Pi.neg_apply]
    rw [deriv_const_sub]
  obtain ⟨s₀, hs₀_mem, hs₀_lt⟩ := hlt
  have hneg := (caputoDeriv_le_neg_rpow_div_gamma_of_nonneg_of_eq_zero hα0 hα1 hT hφ_c1
    (fun s hs ↦ sub_nonneg.mpr (hmax s hs)) (sub_self (x T))).2
    ⟨s₀, hs₀_mem, sub_pos.mpr hs₀_lt⟩
  linarith

/-- **Strict Caputo maximum principle from initial value**: if `0 < α < 1`, `T > 0`,
`x ∈ C¹([0, T])`, `∀ s ∈ Icc 0 T, x s ≤ x T`, and `x 0 < x T`, then
`0 < caputoDeriv α 0 x T`. -/
theorem caputoDeriv_pos_of_max_of_lt {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmax : ∀ s ∈ Icc 0 T, x s ≤ x T) (hlt : x 0 < x T) :
    0 < caputoDeriv α 0 x T :=
  caputoDeriv_pos_of_max_of_exists_lt hα0 hα1 hT hx hmax ⟨0, ⟨le_rfl, hT.le⟩, hlt⟩

/-- **Quantitative Caputo minimum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`, and
`∀ s ∈ Icc 0 T, x T ≤ x s`, then
`caputoDeriv α 0 x T ≤ (T ^ (-α) / Real.Gamma (1 - α)) * (x T - x 0)`. -/
theorem caputoDeriv_le_rpow_neg_div_gamma_mul_sub_of_min {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmin : ∀ s ∈ Icc 0 T, x T ≤ x s) :
    caputoDeriv α 0 x T ≤ (T ^ (-α) / Real.Gamma (1 - α)) * (x T - x 0) := by
  have hcap_neg : caputoDeriv α 0 (fun s ↦ -x s) T = -caputoDeriv α 0 x T := by
    rw [caputoDeriv_def, caputoDeriv_def, ← riemannLiouvilleIntegral_neg]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv.neg
  have h := rpow_neg_div_gamma_mul_sub_le_caputoDeriv_of_max hα0 hα1 hT hx.neg
    (fun s hs ↦ neg_le_neg (hmin s hs))
  linarith

/-- **Weak Caputo minimum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`, and
`∀ s ∈ Icc 0 T, x T ≤ x s`, then `caputoDeriv α 0 x T ≤ 0`. -/
theorem caputoDeriv_nonpos_of_min {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmin : ∀ s ∈ Icc 0 T, x T ≤ x s) :
    caputoDeriv α 0 x T ≤ 0 := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hsub : x T - x 0 ≤ 0 := sub_nonpos.mpr (hmin 0 ⟨le_rfl, hT.le⟩)
  exact (caputoDeriv_le_rpow_neg_div_gamma_mul_sub_of_min hα0 hα1 hT hx hmin).trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.rpow_pos_of_pos hT _).le hG.le) hsub)

/-- **Strong Caputo minimum principle**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`,
`∀ s ∈ Icc 0 T, x T ≤ x s`, and `∃ s ∈ Icc 0 T, x T < x s`, then
`caputoDeriv α 0 x T < 0`. -/
theorem caputoDeriv_neg_of_min_of_exists_lt {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmin : ∀ s ∈ Icc 0 T, x T ≤ x s) (hlt : ∃ s ∈ Icc 0 T, x T < x s) :
    caputoDeriv α 0 x T < 0 := by
  obtain ⟨s₀, hs₀, hlt₀⟩ := hlt
  have hcap_neg : caputoDeriv α 0 (fun s ↦ -x s) T = -caputoDeriv α 0 x T := by
    rw [caputoDeriv_def, caputoDeriv_def, ← riemannLiouvilleIntegral_neg]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv.neg
  have h := caputoDeriv_pos_of_max_of_exists_lt hα0 hα1 hT hx.neg
    (fun s hs ↦ neg_le_neg (hmin s hs)) ⟨s₀, hs₀, neg_lt_neg hlt₀⟩
  linarith

/-- **Strict Caputo minimum principle from initial value**: if `0 < α < 1`, `T > 0`,
`x ∈ C¹([0, T])`, `∀ s ∈ Icc 0 T, x T ≤ x s`, and `x T < x 0`, then
`caputoDeriv α 0 x T < 0`. -/
theorem caputoDeriv_neg_of_min_of_lt {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hmin : ∀ s ∈ Icc 0 T, x T ≤ x s) (hlt : x T < x 0) :
    caputoDeriv α 0 x T < 0 :=
  caputoDeriv_neg_of_min_of_exists_lt hα0 hα1 hT hx hmin ⟨0, ⟨le_rfl, hT.le⟩, hlt⟩

/-- **Tangent-line Caputo Lyapunov inequality**: if `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`,
`V ∘ x ∈ C¹([0, T])`, and `V` lies above the supporting line `u ↦ V (x T) + v' * (u - x T)` along
`x([0, T])`, then `caputoDeriv α 0 (V ∘ x) T ≤ v' * caputoDeriv α 0 x T`. -/
theorem caputoDeriv_comp_le_of_tangent_le {α T v' : ℝ} {V x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hVx : ContDiffOn ℝ 1 (V ∘ x) (Icc 0 T))
    (htan : ∀ s ∈ Icc 0 T, V (x T) + v' * (x s - x T) ≤ V (x s)) :
    caputoDeriv α 0 (V ∘ x) T ≤ v' * caputoDeriv α 0 x T := by
  let φ : ℝ → ℝ := fun s ↦ (V ∘ x) s - V (x T) - v' * (x s - x T)
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 T) :=
    (hVx.sub contDiffOn_const).sub (contDiffOn_const.mul (hx.sub contDiffOn_const))
  have h1α : 0 < 1 - α := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hres := (caputoDeriv_le_neg_rpow_div_gamma_of_nonneg_of_eq_zero hα0 hα1 hT hφ_c1
    (fun s hs ↦ by dsimp only [φ, Function.comp_apply]; linarith [htan s hs])
    (by simp [φ])).1
  have hrl_of_c1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Icc 0 T) →
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) T := fun hg ↦ by
    have h1 := ContinuousOn.riemannLiouvilleIntegrable h1α
      (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)
    rw [riemannLiouvilleIntegrable_iff] at h1 ⊢
    refine h1.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  have hcap_φ : caputoDeriv α 0 φ T =
      caputoDeriv α 0 (V ∘ x) T - v' * caputoDeriv α 0 x T := by
    rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def, ← smul_eq_mul,
      ← riemannLiouvilleIntegral_const_smul,
      ← riemannLiouvilleIntegral_sub (hrl_of_c1 hVx) ((hrl_of_c1 hx).smul v')]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hdx : DifferentiableAt ℝ x s :=
      ((hx s (Ioo_subset_Icc_self hs)).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt
        one_ne_zero
    have hdVx : DifferentiableAt ℝ (V ∘ x) s :=
      ((hVx s (Ioo_subset_Icc_self hs)).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt
        one_ne_zero
    have hdφ : HasDerivAt φ (deriv (V ∘ x) s - v' * deriv x s) s := by
      have hp := (hdVx.hasDerivAt.sub_const (V (x T))).sub
        ((hdx.hasDerivAt.sub_const (x T)).const_mul v')
      exact hp.congr_deriv (by ring)
    rw [hdφ.deriv]
    simp [smul_eq_mul]
  have hnonpos : -(T ^ (-α) / Real.Gamma (1 - α)) * φ 0 ≤ 0 := by
    have hφ0 : 0 ≤ φ 0 := by
      dsimp only [φ, Function.comp_apply]; linarith [htan 0 ⟨le_rfl, hT.le⟩]
    have : 0 ≤ (T ^ (-α) / Real.Gamma (1 - α)) * φ 0 :=
      mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hT _).le hG.le) hφ0
    linarith
  linarith

/-- **Convex Caputo Lyapunov chain inequality**: for `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])` taking
values in `I`, and a convex function `V` on `I` with `V ∘ x ∈ C¹([0, T])` and
`HasDerivAt V v' (x T)`, `caputoDeriv α 0 (V ∘ x) T ≤ v' * caputoDeriv α 0 x T`. -/
theorem caputoDeriv_comp_convex_le {α T v' : ℝ} {I : Set ℝ} {V x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T))
    (hxI : MapsTo x (Icc 0 T) I) (hconv : ConvexOn ℝ I V)
    (hVx : ContDiffOn ℝ 1 (V ∘ x) (Icc 0 T)) (hv' : HasDerivAt V v' (x T)) :
    caputoDeriv α 0 (V ∘ x) T ≤ v' * caputoDeriv α 0 x T := by
  refine caputoDeriv_comp_le_of_tangent_le hα0 hα1 hT hx hVx fun s hs ↦ ?_
  have hxT : x T ∈ I := hxI ⟨hT.le, le_rfl⟩
  have hxs : x s ∈ I := hxI hs
  rcases lt_trichotomy (x T) (x s) with hlt | heq | hgt
  · have hsl := hconv.le_slope_of_hasDerivAt hxT hxs hlt hv'
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp [heq]
  · have hsl := hconv.slope_le_of_hasDerivAt hxs hxT hgt hv'
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- **Quadratic Caputo Lyapunov inequality**: for `0 < α < 1`, `T > 0`, `x ∈ C¹([0, T])`, and
any equilibrium shift `ξ : ℝ`,
`caputoDeriv α 0 (fun s ↦ (x s - ξ) ^ 2) T ≤ 2 * (x T - ξ) * caputoDeriv α 0 x T`. -/
theorem caputoDeriv_sub_sq_le {α T : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ξ : ℝ) :
    caputoDeriv α 0 (fun s ↦ (x s - ξ) ^ 2) T ≤ 2 * (x T - ξ) * caputoDeriv α 0 x T :=
  caputoDeriv_comp_le_of_tangent_le (V := fun u ↦ (u - ξ) ^ 2) hα0 hα1 hT hx
    ((hx.sub contDiffOn_const).pow 2) fun s _ ↦ by nlinarith [sq_nonneg (x s - x T)]

end CaputoExtremumPrinciple

/-! ### 3. Volterra Linear Comparison & Positive Invariance of Open Intervals `(a, b)` -/

section VolterraComparisonAndInvariance

/-- Nonnegativity of the Mittag-Leffler resolvent kernel
`(t - s) ^ (α - 1) * E_{α, α}(w * (t - s) ^ α)` for **every** real rate `w : ℝ` (both negative and
nonnegative) when `0 < α ≤ 1` and `s < t`. -/
theorem mittagLeffler_kernel_nonneg {α w t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hst : s < t) :
    0 ≤ (t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  refine mul_nonneg (Real.rpow_nonneg hts.le _) ?_
  rcases le_or_gt 0 w with hw | hw
  · exact (Real.mittagLeffler_pos hα0 hα0 (mul_nonneg hw (Real.rpow_nonneg hts.le _))).le
  · have hrew : w * (t - s) ^ α = -((-w) * (t - s) ^ α) := by ring
    rw [hrew]
    exact ProbabilityTheory.mittagLeffler_neg_nonneg ⟨hα0, hα1⟩
      (mul_nonneg (by linarith) (Real.rpow_nonneg hts.le _))

/-- **Upper Volterra linear barrier comparison on `[0, T)`**: if `0 < α ≤ 1`, `x` solves
`SolvesCaputoIVPOn α f x₀ T`, `f ∘ x` is continuous on `Set.Ico 0 T`, and
`f (x t) ≤ w * (x t - ξ)` for all `t ∈ Set.Ico 0 T`, then
`x t - ξ ≤ (x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α)` for all `t ∈ Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.sub_le_mul_mittagLefflerOne {α w ξ x₀ T : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hfx : ContinuousOn (f ∘ x) (Ico 0 T))
    (hle : ∀ t ∈ Ico 0 T, f (x t) ≤ w * (x t - ξ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    x t - ξ ≤ (x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α) := by
  let v : ℝ → ℝ := fun s ↦ x s - ξ
  let g : ℝ → ℝ := fun s ↦ f (x s) - w * v s
  have hv_cont : ContinuousOn v (Ico 0 T) := hx.continuousOn.sub continuousOn_const
  have hg_cont : ContinuousOn g (Ico 0 T) := hfx.sub (continuousOn_const.mul hv_cont)
  have hvol : ∀ s ∈ Ico 0 T, v s = (x₀ - ξ) +
      riemannLiouvilleIntegral α 0 (fun r ↦ w * v r + g r) s := by
    intro s hs
    have hcongr : riemannLiouvilleIntegral α 0 (fun r ↦ w * v r + g r) s =
        riemannLiouvilleIntegral α 0 (f ∘ x) s :=
      riemannLiouvilleIntegral_congr fun r _ ↦ by dsimp [g, v, Function.comp_def]; ring
    rw [hcongr]; dsimp [v]; linarith [hx.eq_at hs]
  have hvoc := eq_mittagLeffler_add_convolution_of_volterra hα0 hv_cont hg_cont hvol ht
  have hconv_nonpos : mittagLefflerConvolution α w g t ≤ 0 := by
    rw [mittagLefflerConvolution_apply]
    have hneg_nn : 0 ≤ ∫ s in Ioo 0 t,
        -((t - s) ^ (α - 1) * Real.mittagLeffler α α (w * (t - s) ^ α) * g s) := by
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hk := mittagLeffler_kernel_nonneg (w := w) hα0 hα1 hs.2
      have hgs : g s ≤ 0 := sub_nonpos.mpr (hle s ⟨hs.1.le, hs.2.trans ht.2⟩)
      have := mul_nonpos_of_nonneg_of_nonpos hk hgs
      linarith
    rw [integral_neg] at hneg_nn
    linarith
  dsimp only [v] at hvoc
  linarith

/-- **Lower Volterra linear barrier comparison on `[0, T)`**: if `0 < α ≤ 1`, `x` solves
`SolvesCaputoIVPOn α f x₀ T`, `f ∘ x` is continuous on `Set.Ico 0 T`, and
`w * (x t - ξ) ≤ f (x t)` for all `t ∈ Set.Ico 0 T`, then
`(x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α) ≤ x t - ξ` for all `t ∈ Set.Ico 0 T`. -/
theorem SolvesCaputoIVPOn.mul_mittagLefflerOne_le_sub {α w ξ x₀ T : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : SolvesCaputoIVPOn α f x₀ T x)
    (hfx : ContinuousOn (f ∘ x) (Ico 0 T))
    (hge : ∀ t ∈ Ico 0 T, w * (x t - ξ) ≤ f (x t)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α) ≤ x t - ξ := by
  let v : ℝ → ℝ := fun s ↦ x s - ξ
  let g : ℝ → ℝ := fun s ↦ f (x s) - w * v s
  have hv_cont : ContinuousOn v (Ico 0 T) := hx.continuousOn.sub continuousOn_const
  have hg_cont : ContinuousOn g (Ico 0 T) := hfx.sub (continuousOn_const.mul hv_cont)
  have hvol : ∀ s ∈ Ico 0 T, v s = (x₀ - ξ) +
      riemannLiouvilleIntegral α 0 (fun r ↦ w * v r + g r) s := by
    intro s hs
    have hcongr : riemannLiouvilleIntegral α 0 (fun r ↦ w * v r + g r) s =
        riemannLiouvilleIntegral α 0 (f ∘ x) s :=
      riemannLiouvilleIntegral_congr fun r _ ↦ by dsimp [g, v, Function.comp_def]; ring
    rw [hcongr]; dsimp [v]; linarith [hx.eq_at hs]
  have hvoc := eq_mittagLeffler_add_convolution_of_volterra hα0 hv_cont hg_cont hvol ht
  have hconv_nonneg : 0 ≤ mittagLefflerConvolution α w g t := by
    rw [mittagLefflerConvolution_apply]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    exact mul_nonneg (mittagLeffler_kernel_nonneg hα0 hα1 hs.2)
      (sub_nonneg.mpr (hge s ⟨hs.1.le, hs.2.trans ht.2⟩))
  dsimp only [v] at hvoc
  linarith

/-- **Global upper Volterra linear barrier comparison on `[0, ∞)`** for `0 < α ≤ 1`. -/
theorem SolvesCaputoIVP.sub_le_mul_mittagLefflerOne {α w ξ x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : SolvesCaputoIVP α f x₀ x)
    (hfx : ContinuousOn (f ∘ x) (Ici 0))
    (hle : ∀ t ∈ Ici 0, f (x t) ≤ w * (x t - ξ)) {t : ℝ} (ht : t ∈ Ici 0) :
    x t - ξ ≤ (x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α) :=
  (hx.solvesCaputoIVPOn (t + 1)).sub_le_mul_mittagLefflerOne hα0 hα1
    (hfx.mono Ico_subset_Ici_self) (fun s hs ↦ hle s hs.1) ⟨mem_Ici.mp ht, by linarith⟩

/-- **Global lower Volterra linear barrier comparison on `[0, ∞)`** for `0 < α ≤ 1`. -/
theorem SolvesCaputoIVP.mul_mittagLefflerOne_le_sub {α w ξ x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : SolvesCaputoIVP α f x₀ x)
    (hfx : ContinuousOn (f ∘ x) (Ici 0))
    (hge : ∀ t ∈ Ici 0, w * (x t - ξ) ≤ f (x t)) {t : ℝ} (ht : t ∈ Ici 0) :
    (x₀ - ξ) * Real.mittagLefflerOne α (w * t ^ α) ≤ x t - ξ :=
  (hx.solvesCaputoIVPOn (t + 1)).mul_mittagLefflerOne_le_sub hα0 hα1
    (hfx.mono Ico_subset_Ici_self) (fun s hs ↦ hge s hs.1) ⟨mem_Ici.mp ht, by linarith⟩

private lemma continuousOn_of_lipschitzOn_Icc {a b L : ℝ} {f : ℝ → ℝ}
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|) :
    ContinuousOn f (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let K : ℝ := max L 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / K, div_pos hε hK, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f y - f x| ≤ L * |y - x| := hf y hy x hx
    _ ≤ K * |y - x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- **Positive invariance and Mittag-Leffler barrier bounds on `(a, b)` over `[0, T)`**:
if `0 < α ≤ 1`, `a < b`, `f` is `L`-Lipschitz on `[a, b]` with `0 ≤ f a` and `f b ≤ 0`,
`x₀ ∈ Set.Ioo a b`, and `x` solves `SolvesCaputoIVPOn α f x₀ T`, then for every `t ∈ Set.Ico 0 T`,
`x t ∈ Set.Ioo a b` and
`a + (x₀ - a) * E_α(-max L 1 * t ^ α) ≤ x t ≤ b - (b - x₀) * E_α(-max L 1 * t ^ α)`. -/
theorem SolvesCaputoIVPOn.mem_Ioo_and_barrier_of_lipschitzOn {α a b L x₀ T : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b)
    (hf_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b)
    (hx : SolvesCaputoIVPOn α f x₀ T x) :
    (∀ t ∈ Ico 0 T, x t ∈ Ioo a b) ∧
      ∀ t ∈ Ico 0 T,
        a + (x₀ - a) * Real.mittagLefflerOne α (-max L 1 * t ^ α) ≤ x t ∧
          x t ≤ b - (b - x₀) * Real.mittagLefflerOne α (-max L 1 * t ^ α) := by
  let c : ℝ := max L 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_cont : ContinuousOn f (Icc a b) := continuousOn_of_lipschitzOn_Icc hf_lip
  have hsec_a : ∀ y ∈ Icc a b, -c * (y - a) ≤ f y := fun y hy ↦ by
    have h1 := hf_lip y hy a ⟨le_rfl, hab.le⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)] at h1
    have h2 : |f y - f a| ≤ c * (y - a) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hy.1))
    linarith [(abs_le.mp h2).1]
  have hsec_b : ∀ y ∈ Icc a b, f y ≤ -c * (y - b) := fun y hy ↦ by
    have h1 := hf_lip y hy b ⟨hab.le, le_rfl⟩
    have habs : |y - b| = b - y := by rw [← neg_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    rw [habs] at h1
    have h2 : |f y - f b| ≤ c * (b - y) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hy.2))
    linarith [(abs_le.mp h2).2]
  have hbar_of_Icc : ∀ {S : ℝ}, S ≤ T → (∀ s ∈ Ico 0 S, x s ∈ Icc a b) →
      ∀ s ∈ Ico 0 S,
        a + (x₀ - a) * Real.mittagLefflerOne α (-c * s ^ α) ≤ x s ∧
          x s ≤ b - (b - x₀) * Real.mittagLefflerOne α (-c * s ^ α) := by
    intro S hST hmem s hs
    have hx_S : SolvesCaputoIVPOn α f x₀ S x := hx.mono_right hST
    have hfx_S : ContinuousOn (f ∘ x) (Ico 0 S) :=
      hf_cont.comp hx_S.continuousOn hmem
    have hlow := hx_S.mul_mittagLefflerOne_le_sub (w := -c) (ξ := a) hα0 hα1 hfx_S
      (fun r hr ↦ hsec_a (x r) (hmem r hr)) hs
    have hhigh := hx_S.sub_le_mul_mittagLefflerOne (w := -c) (ξ := b) hα0 hα1 hfx_S
      (fun r hr ↦ hsec_b (x r) (hmem r hr)) hs
    exact ⟨by linarith, by linarith⟩
  have hmem_all : ∀ t ∈ Ico 0 T, x t ∈ Ioo a b := by
    rcases le_or_gt T 0 with hT | hT
    · rw [Ico_eq_empty_of_le hT]; intro _ ht; exact ht.elim
    · let E : Set ℝ := {t ∈ Ico 0 T | x t ∉ Ioo a b}
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨tw, htw_ico, htw_out⟩ := hnot_all
      have hE_ne : E.Nonempty := ⟨tw, htw_ico, htw_out⟩
      have hE_bdd : BddBelow E := ⟨0, fun s hs ↦ hs.1.1⟩
      let t_star : ℝ := sInf E
      have h0_mem : 0 ∈ Ico 0 T := ⟨le_rfl, hT⟩
      have hnhds0 : {s : ℝ | x s ∈ Ioo a b} ∈ 𝓝[Ico 0 T] 0 :=
        (hx.continuousOn 0 h0_mem).tendsto (Ioo_mem_nhds (hx.apply_zero.symm ▸ hx₀.1)
          (hx.apply_zero.symm ▸ hx₀.2))
      obtain ⟨U₀, hU₀_open, h0U₀, hU₀_sub⟩ := mem_nhdsWithin.mp hnhds0
      obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0U₀
      let δ₁ : ℝ := min (δ₀ / 2) (T / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
      have ht_star_ge : δ₁ ≤ t_star := le_csInf hE_ne fun s hs ↦ by
        by_contra hslt
        push Not at hslt
        have hs_in : x s ∈ Ioo a b := hU₀_sub ⟨hball₀ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
          linarith [min_le_left (δ₀ / 2) (T / 2)]), hs.1⟩
        exact hs.2 hs_in
      have ht_star_pos : 0 < t_star := hδ₁_pos.trans_le ht_star_ge
      have ht_star_lt : t_star < T := (csInf_le hE_bdd ⟨htw_ico, htw_out⟩).trans_lt htw_ico.2
      have hbefore : ∀ s ∈ Ico 0 t_star, x s ∈ Ioo a b := fun s hs ↦ by
        by_contra hs_out
        have hsE : s ∈ E := ⟨⟨hs.1, hs.2.trans ht_star_lt⟩, hs_out⟩
        linarith [csInf_le hE_bdd hsE, hs.2]
      have hxt_star_out : x t_star ∉ Ioo a b := by
        intro h_in
        have hnhds : {s : ℝ | x s ∈ Ioo a b} ∈ 𝓝[Ico 0 T] t_star :=
          (hx.continuousOn t_star ⟨ht_star_pos.le, ht_star_lt⟩).tendsto
            (Ioo_mem_nhds h_in.1 h_in.2)
        obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp hnhds
        obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t_star htU
        let η₁ : ℝ := min (η / 2) ((T - t_star) / 2)
        have hη₁_pos : 0 < η₁ := lt_min (by linarith) (by linarith)
        obtain ⟨s', hs'E, hs'_lt⟩ :=
          (csInf_lt_iff hE_bdd hE_ne).mp (lt_add_of_pos_right t_star hη₁_pos)
        rcases lt_or_ge s' t_star with hlt | hge
        · exact hs'E.2 (hbefore s' ⟨hs'E.1.1, hlt⟩)
        · have hdist : s' ∈ Metric.ball t_star η := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [min_le_left (η / 2) ((T - t_star) / 2)]
          exact hs'E.2 (hU_sub ⟨hball hdist, hs'E.1⟩)
      have hbar_before := hbar_of_Icc ht_star_lt.le (fun s hs ↦ Ioo_subset_Icc_self (hbefore s hs))
      have : (𝓝[<] t_star).NeBot := nhdsLT_neBot t_star
      have htend_x : Tendsto x (𝓝[<] t_star) (𝓝 (x t_star)) := by
        have hcont_at := hx.continuousOn t_star ⟨ht_star_pos.le, ht_star_lt⟩
        refine hcont_at.mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht_star_pos,
          fun s hs ↦ ⟨hs.1.le, hs.2.trans ht_star_lt⟩⟩
      have hml_cont : Continuous fun s : ℝ ↦ Real.mittagLefflerOne α (-c * max s 0 ^ α) :=
        (Real.contDiff_mittagLefflerOne hα0).continuous.comp
          (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
            fun _ ↦ Or.inr hα0.le))
      have htend_low : Tendsto
          (fun s : ℝ ↦ a + (x₀ - a) * Real.mittagLefflerOne α (-c * max s 0 ^ α)) (𝓝[<] t_star)
          (𝓝 (a + (x₀ - a) * Real.mittagLefflerOne α (-c * t_star ^ α))) := by
        have hc_at : ContinuousAt
            (fun s : ℝ ↦ a + (x₀ - a) * Real.mittagLefflerOne α (-c * max s 0 ^ α)) t_star :=
          (continuous_const.add (continuous_const.mul hml_cont)).continuousAt
        simpa [max_eq_left ht_star_pos.le] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
      have htend_high : Tendsto
          (fun s : ℝ ↦ b - (b - x₀) * Real.mittagLefflerOne α (-c * max s 0 ^ α)) (𝓝[<] t_star)
          (𝓝 (b - (b - x₀) * Real.mittagLefflerOne α (-c * t_star ^ α))) := by
        have hc_at : ContinuousAt
            (fun s : ℝ ↦ b - (b - x₀) * Real.mittagLefflerOne α (-c * max s 0 ^ α)) t_star :=
          (continuous_const.sub (continuous_const.mul hml_cont)).continuousAt
        simpa [max_eq_left ht_star_pos.le] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
      have hlow_star : a + (x₀ - a) * Real.mittagLefflerOne α (-c * t_star ^ α) ≤ x t_star := by
        refine le_of_tendsto_of_tendsto htend_low htend_x ?_
        filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs
        simpa [max_eq_left hs.1.le] using (hbar_before s ⟨hs.1.le, hs.2⟩).1
      have hhigh_star : x t_star ≤ b - (b - x₀) * Real.mittagLefflerOne α (-c * t_star ^ α) := by
        refine le_of_tendsto_of_tendsto htend_x htend_high ?_
        filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs
        simpa [max_eq_left hs.1.le] using (hbar_before s ⟨hs.1.le, hs.2⟩).2
      have hml_pos : 0 < Real.mittagLefflerOne α (-c * t_star ^ α) :=
        mittagLefflerOne_neg_mul_rpow_pos ⟨hα0, hα1⟩ hc_pos.le ht_star_pos.le
      exact hxt_star_out ⟨by linarith [mul_pos (sub_pos.mpr hx₀.1) hml_pos],
        by linarith [mul_pos (sub_pos.mpr hx₀.2) hml_pos]⟩
  exact ⟨hmem_all, hbar_of_Icc le_rfl fun t ht ↦ Ioo_subset_Icc_self (hmem_all t ht)⟩

/-- **Global positive invariance of open intervals `(a, b)`**: if `0 < α ≤ 1`, `a < b`,
`f` is `L`-Lipschitz on `[a, b]` with `0 ≤ f a` and `f b ≤ 0`, `x₀ ∈ Set.Ioo a b`, and `x` solves
`SolvesCaputoIVP α f x₀`, then `x t ∈ Set.Ioo a b` and
`a + (x₀ - a) * E_α(-max L 1 * t ^ α) ≤ x t ≤ b - (b - x₀) * E_α(-max L 1 * t ^ α)` for all
`t ∈ Set.Ici 0`. -/
theorem SolvesCaputoIVP.mem_Ioo_and_barrier_of_lipschitzOn {α a b L x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b)
    (hf_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b) (hx : SolvesCaputoIVP α f x₀ x) :
    (∀ t ∈ Ici 0, x t ∈ Ioo a b) ∧ ∀ t ∈ Ici 0,
      a + (x₀ - a) * Real.mittagLefflerOne α (-max L 1 * t ^ α) ≤ x t ∧
        x t ≤ b - (b - x₀) * Real.mittagLefflerOne α (-max L 1 * t ^ α) :=
  ⟨fun t ht ↦ ((hx.solvesCaputoIVPOn (t + 1)).mem_Ioo_and_barrier_of_lipschitzOn hα0 hα1 hab
      hf_lip hfa hfb hx₀).1 t ⟨mem_Ici.mp ht, by linarith⟩,
    fun t ht ↦ ((hx.solvesCaputoIVPOn (t + 1)).mem_Ioo_and_barrier_of_lipschitzOn hα0 hα1 hab
      hf_lip hfa hfb hx₀).2 t ⟨mem_Ici.mp ht, by linarith⟩⟩

/-- **Global positive invariance of `(a, b)`** for Lipschitz-on-`[a, b]` drifts (`0 < α ≤ 1`). -/
theorem SolvesCaputoIVP.mem_Ioo_of_lipschitzOn {α a b L x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b)
    (hf_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b)
    (hx : SolvesCaputoIVP α f x₀ x) {t : ℝ} (ht : t ∈ Ici 0) : x t ∈ Ioo a b :=
  (hx.mem_Ioo_and_barrier_of_lipschitzOn hα0 hα1 hab hf_lip hfa hfb hx₀).1 t ht

/-- **Global positive invariance of `(a, b)`** for locally Lipschitz drifts on `ℝ`. -/
theorem SolvesCaputoIVP.mem_Ioo_of_locallyLipschitz {α a b x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b)
    (hf_loc : ∀ M : ℝ, 0 < M → ∃ L : ℝ, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      |f u - f v| ≤ L * |u - v|)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b)
    (hx : SolvesCaputoIVP α f x₀ x) {t : ℝ} (ht : t ∈ Ici 0) : x t ∈ Ioo a b := by
  let M : ℝ := max (max |a| |b|) 1
  obtain ⟨L, hL⟩ := hf_loc M (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hsub : Icc a b ⊆ Icc (-M) M := fun u hu ↦
    ⟨by linarith [neg_abs_le a, hu.1, (le_max_left |a| |b|).trans (le_max_left _ 1)],
      by linarith [le_abs_self b, hu.2, (le_max_right |a| |b|).trans (le_max_left _ 1)]⟩
  exact hx.mem_Ioo_of_lipschitzOn hα0 hα1 hab (fun u hu v hv ↦ hL u (hsub hu) v (hsub hv))
    hfa hfb hx₀ ht

/-- Every `C¹([a, b])` scalar function (`a ≤ b`) is Lipschitz on `[a, b]`. -/
theorem exists_lipschitzOn_Icc_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v| := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨0, le_rfl, fun u hu v hv ↦ ?_⟩
    rw [Icc_self, mem_singleton_iff] at hu hv; simp [hu, hv]
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl)
    let L : ℝ := max C 0
    have hL : 0 ≤ L := le_max_right _ _
    refine ⟨L, hL, fun u hu v hv ↦ ?_⟩
    have hlip := Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (C := Real.toNNReal L)
      (convex_Icc a b) (hf.differentiableOn one_ne_zero) fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]
        exact (hC z hz).trans (le_max_left _ _)
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hlip.dist_le_mul u hu v hv

/-- **Global positive invariance of `(a, b)`** for `C¹([a, b])` drifts (`0 < α ≤ 1`). -/
theorem SolvesCaputoIVP.mem_Ioo_of_contDiffOn {α a b x₀ : ℝ} {f x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b)
    (hx : SolvesCaputoIVP α f x₀ x) {t : ℝ} (ht : t ∈ Ici 0) : x t ∈ Ioo a b := by
  obtain ⟨L, _, hL⟩ := exists_lipschitzOn_Icc_of_contDiffOn hab.le hf
  exact hx.mem_Ioo_of_lipschitzOn hα0 hα1 hab hL hfa hfb hx₀ ht

/-- **Global existence, uniqueness, and `(a, b)` invariance** for drifts Lipschitz on `[a, b]`
with inward-pointing or equilibrium boundary conditions `0 ≤ f a` and `f b ≤ 0` (`0 < α ≤ 1`):
for every `x₀ ∈ Set.Ioo a b`, there exists a global `SolvesCaputoIVP α f x₀` solution `x`
remaining in `Set.Ioo a b` on `[0, ∞)`, and every global `SolvesCaputoIVP α f x₀` solution
agrees with `x` on `Set.Ici 0`. -/
theorem existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn {α a b L x₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a < b)
    (hf_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hx₀ : x₀ ∈ Ioo a b) :
    ∃ x : ℝ → ℝ, SolvesCaputoIVP α f x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ Ioo a b) ∧
      ∀ y : ℝ → ℝ, SolvesCaputoIVP α f x₀ y → EqOn y x (Ici 0) := by
  let x : ℝ → ℝ := caputoIVPSolution α (f ∘ clampIcc a b) x₀
  have hx_clamp : SolvesCaputoIVP α (f ∘ clampIcc a b) x₀ x :=
    solvesCaputoIVP_comp_clampIcc hα0 hab.le hf_lip x₀
  have hclamp_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |(f ∘ clampIcc a b) u - (f ∘ clampIcc a b) v| ≤ L * |u - v| := fun u hu v hv ↦ by
    rw [Function.comp_apply, Function.comp_apply, clampIcc_of_mem hu, clampIcc_of_mem hv]
    exact hf_lip u hu v hv
  have hclamp_a : 0 ≤ (f ∘ clampIcc a b) a := by
    rw [Function.comp_apply, clampIcc_of_mem (left_mem_Icc.mpr hab.le)]; exact hfa
  have hclamp_b : (f ∘ clampIcc a b) b ≤ 0 := by
    rw [Function.comp_apply, clampIcc_of_mem (right_mem_Icc.mpr hab.le)]; exact hfb
  have hx_ioo : ∀ t ∈ Ici 0, x t ∈ Ioo a b := fun t ht ↦
    hx_clamp.mem_Ioo_of_lipschitzOn hα0 hα1 hab hclamp_lip hclamp_a hclamp_b hx₀ ht
  refine ⟨x, solvesCaputoIVP_clampIcc_of_mem_Icc hα0 hab.le hf_lip x₀ fun t ht ↦
      Ioo_subset_Icc_self (hx_ioo t ht), hx_ioo, fun y hy ↦ ?_⟩
  exact eqOn_Ici_caputoIVPSolution_clampIcc_of_mem_Icc hα0 hab.le hf_lip hy fun t ht ↦
    Ioo_subset_Icc_self (hy.mem_Ioo_of_lipschitzOn hα0 hα1 hab hf_lip hfa hfb hx₀ ht)

end VolterraComparisonAndInvariance

/-! ### 4. Domain-Authentic Invariance and Boundary-Sharpness Witnesses -/

section Witnesses

/-- **Positive invariance witness (fractional logistic equation on `(0, 2)`)**: for `0 < α ≤ 1`
and `x₀ ∈ Set.Ioo 0 2`, the Caputo logistic equation with drift `x ↦ x * (1 - x)` admits a
globally unique `SolvesCaputoIVP` trajectory remaining strictly inside `Set.Ioo 0 2` on `[0, ∞)`. -/
theorem existsUnique_solvesCaputoIVP_logistic_mem_Ioo {α x₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx₀ : x₀ ∈ Ioo 0 2) :
    ∃ x : ℝ → ℝ, SolvesCaputoIVP α (fun u ↦ u * (1 - u)) x₀ x ∧ (∀ t ∈ Ici 0, x t ∈ Ioo 0 2) ∧
      ∀ y : ℝ → ℝ, SolvesCaputoIVP α (fun u ↦ u * (1 - u)) x₀ y → EqOn y x (Ici 0) := by
  have hlip : ∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2,
      |u * (1 - u) - v * (1 - v)| ≤ 3 * |u - v| := fun u hu v hv ↦ by
    rw [show u * (1 - u) - v * (1 - v) = (1 - (u + v)) * (u - v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [hu.2, hv.2], by linarith [hu.1, hv.1]⟩) (abs_nonneg _)
  exact existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn hα0 hα1 (by norm_num) hlip
    (by norm_num) (by norm_num) hx₀

/-- **Sharpness of the upper boundary sign condition `f b ≤ 0`**: when `f ≡ 1` on `(0, 1/2)`
(`f 0 = 1 ≥ 0` holds, while `f (1/2) = 1 > 0` violates `f b ≤ 0`), no global `SolvesCaputoIVP`
trajectory starting at `1 / 4 ∈ Set.Ioo 0 (1 / 2)` remains inside `Set.Ioo 0 (1 / 2)` on
`[0, ∞)`. -/
theorem not_exists_solvesCaputoIVP_const_one_mem_Ioo {α : ℝ} (hα : 0 < α) :
    ¬ ∃ x : ℝ → ℝ, SolvesCaputoIVP α (fun _ ↦ 1) (1 / 4) x ∧
        ∀ t ∈ Ici 0, x t ∈ Ioo 0 (1 / 2) := by
  rintro ⟨x, hx, hmem⟩
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let t : ℝ := Real.Gamma (α + 1) ^ (1 / α)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hG _
  have hxt := hx.eq_at (mem_Ici.mpr ht_pos.le)
  rw [show ((fun _ : ℝ ↦ (1 : ℝ)) ∘ x) = fun _ ↦ (1 : ℝ) from rfl,
    riemannLiouvilleIntegral_const hα ht_pos.le 1, sub_zero, smul_eq_mul, mul_one,
    show t ^ α = Real.Gamma (α + 1) by
      dsimp only [t]; rw [← Real.rpow_mul hG.le, one_div_mul_cancel hα.ne', Real.rpow_one],
    div_self hG.ne'] at hxt
  linarith [(hmem t (mem_Ici.mpr ht_pos.le)).2, hxt]

end Witnesses

end ODE
